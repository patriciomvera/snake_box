import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2526287 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 100066027552796) (lf 141838208024582) (lf 141838208024582)) (lf 11879686315) (lf 5436416017) (lf 132506990739632)) (node (node (lf 9731956875) (lf 131956025983066) (lf 9731956875) (lf 9731956875)) (lf 63225878470707) (lf 999917878962176198) (lf 1135045111048782010)) (node (lf 14429642899) (lf 33539064487963) (lf 53332555816989) (lf 3309867)) (node (lf 53328528744465) (lf 12953551024) (lf 23757471843) (lf 3211625))) (node (node (node (lf 13355835527) (lf 119858445107246) (lf 13355835527) (lf 13355835527)) (lf 11142112670088899674126) (lf 1008921229187940496) (lf 134706483585203)) (node (node (lf 7674638247921714299016) (lf 1982578) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 53332287332377) (lf 1139548161054572732)) (node (lf 1269787) (lf 1126003273486385306) (lf 139103053766869) (lf 3522875)) (node (lf 10846928735012546469894) (lf 5436416071) (lf 1044962122311188646) (lf 3342709))) (node (node (node (lf 1138699) (lf 136351656640566) (lf 1138699) (lf 1138699)) (lf 62125695688745) (lf 1089990970954121427) (lf 68727597867061)) (node (lf 12013723795) (lf 1396149973036711958) (lf 136904298930377) (lf 8657969217)) (node (lf 14698111115) (lf 106115557187757) (lf 6510338139) (lf 3162443)) (node (lf 7046766631) (lf 15638012041) (lf 132506789404841) (lf 3506559))) (node (node (node (lf 86321394720907) (lf 1572928) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849681) (lf 16443449557) (lf 66528306077785)) (node (lf 1237015) (lf 16711606425) (lf 12765570287955624935450) (lf 3375377)) (node (lf 14966546583) (lf 9298023808194401697964) (lf 53332287299617) (lf 3244381)) (node (lf 1342104577746755594) (lf 14832771277) (lf 139104127393965) (lf 138548129792016)))) (node (node (node (node (lf 9799024774) (lf 119857237147676) (lf 9799024774) (lf 9799024774)) (lf 12685025453) (lf 62128917192781) (lf 1085497268139327664)) (node (node (lf 11745239183) (lf 126458870415456) (lf 11745239183) (lf 11745239183)) (lf 11289920815357093109778) (lf 999917328870719638) (lf 14020102025498824900700)) (node (lf 14429905047) (lf 11584834534455804051482) (lf 68725718605853) (lf 3277107)) (node (lf 1417385) (lf 1745101) (lf 57731273482279) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 131953073193006) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510351) (lf 63228026216531) (lf 133605898215603)) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (lf 11363716799950764785684) (lf 123709622509781) (lf 778303)) (node (lf 50031738707979) (lf 35738222026797) (lf 123709890928797) (lf 3408193)) (node (lf 127005338443943) (lf 5973286921) (lf 66528037642343) (lf 3449251))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 62126769446957) (lf 1744981) (lf 136905641320661)) (node (lf 14161436819) (lf 12282388631) (lf 9150593986187843240136) (lf 3219847)) (node (lf 8043618171440365453450) (lf 139100906021045) (lf 778331) (lf 3490127)) (node (lf 1384615) (lf 120410282221707) (lf 136905372803241) (lf 95667175669776))) (node (node (node (lf 112710479093899) (lf 138551351017536) (lf 112710479093899) (lf 112710479093899)) (lf 106114751733905) (lf 16443416725) (lf 1693423836756508760)) (node (lf 47830433718279) (lf 12953395353) (lf 121510733439131) (lf 3490073)) (node (lf 122056126677134) (lf 4362592311) (lf 106390194929471083827036192) (lf 3440993)) (node (lf 102816082649227) (lf 14832738445) (lf 138554371571884) (lf 102264782405656)))) (node (node (node (node (lf 2617434119) (lf 131951865233436) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 132506252353741) (lf 1666395641519816786)) (node (node (lf 82209907429036952849072140) (lf 136354475212896) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133603213615283) (lf 48934106603545) (lf 139105067180253)) (node (lf 48930482233367) (lf 103916399583387) (lf 53332555702301) (lf 3359031)) (node (lf 1368103) (lf 6912925767) (lf 1612345848116068390) (lf 3482023))) (node (node (node (lf 9740205152083657170950) (lf 102266795671606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96768768688294) (lf 12470512453668838203410) (lf 1099011914909499570)) (node (node (lf 3422773267) (lf 138555109113976) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 136904298930391) (lf 8658067577)) (node (lf 14698127515) (lf 68723570860077) (lf 139103053717661) (lf 3522881)) (node (lf 127005338427527) (lf 14564270279) (lf 66528037642313) (lf 3391869))) (node (node (node (lf 10403045515) (lf 131953878499386) (lf 10403045515) (lf 10403045515)) (lf 106114751783085) (lf 6241853525) (lf 139104933028053)) (node (lf 46731190542357) (lf 12953510069) (lf 9150593986187843141784) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 1843423) (lf 3359063)) (node (lf 11879653513) (lf 5436448843) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 918828891648401546) (lf 1753174) (lf 918828891648401546) (lf 918828891648401546)) (lf 7084346957107568115856) (lf 48934106488855) (lf 16712016089)) (node (lf 10268893331) (lf 864791196094234776) (lf 8191345281055680184474) (lf 3178789)) (node (lf 122056126677134) (lf 4228309039) (lf 123709890961617) (lf 3539297)) (node (lf 102266125508746) (lf 1504253957957566534) (lf 13577380161132188991536) (lf 123155503644696)))) (node (node (node (node (lf 11208302727) (lf 100067235512366) (lf 11208302727) (lf 11208302727)) (lf 26941189349415) (lf 123709085524113) (lf 138005152948451)) (node (node (lf 114910844559503) (lf 133056342933606) (lf 114910844559503) (lf 114910844559503)) (lf 133603213598867) (lf 66526426882121) (lf 139104664395965)) (node (lf 10268893321) (lf 138001260044443) (lf 123709890978005) (lf 3522871)) (node (lf 30239724199943) (lf 126458200129735) (lf 127008828350631) (lf 3424627))) (node (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 133605361377491) (lf 66528306159701)) (node (lf 10403094675) (lf 12685058197) (lf 136903762043033) (lf 8658034801)) (node (lf 120409073885339) (lf 68723839311917) (lf 9298167940976811344028) (lf 3260741)) (node (lf 1035927981128999046) (lf 15638077641) (lf 13282196222757367775272) (lf 3383707))) (node (node (node (lf 13624369291) (lf 117660629778496) (lf 13624369291) (lf 13624369291)) (lf 97318524493969) (lf 14832804051) (lf 1117027414004367540)) (node (lf 99516339658901) (lf 12953510041) (lf 51133398212635) (lf 3547567)) (node (lf 990895282651873428) (lf 139101174472861) (lf 1843297) (lf 3539287)) (node (lf 15637749897) (lf 100344827939109294114947084) (lf 1639371844329504812) (lf 1179664))) (node (node (node (lf 1140973575) (lf 138552827412566) (lf 1140973575) (lf 1140973575)) (lf 32439284441139) (lf 12617996332616565440534) (lf 16980598971)) (node (lf 100615582834823) (lf 1116998272919339160) (lf 1810525) (lf 3309861)) (node (lf 35736342732817) (lf 11806492703664705601568) (lf 123709958062288) (lf 3342691)) (node (lf 3020251149) (lf 1712209) (lf 132507057856689) (lf 133051108442136))))) (node (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 7584096337) (lf 1085497268139327664)) (node (node (lf 96216999387275) (lf 133055537627226) (lf 96216999387275) (lf 96216999387275)) (lf 63225610002451) (lf 8191327264458147414166) (lf 2072701)) (node (lf 118209782145171) (lf 33539064422427) (lf 68725718605909) (lf 3457327)) (node (lf 53330676293657) (lf 178126521466952) (lf 1884387) (lf 3309929))) (node (node (node (lf 11208417415) (lf 123156980039726) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899641358) (lf 1080978823225868432) (lf 138005018599635)) (node (node (lf 936845489248256140) (lf 2031736) (lf 936845489248256140) (lf 936845489248256140)) (lf 4094074931) (lf 66526963769417) (lf 1139548160517701820)) (node (lf 32437539397643) (lf 1126002723126591642) (lf 139103053766861) (lf 3277117)) (node (lf 10847144907794660253702) (lf 5973352521) (lf 127558852591782) (lf 3252619))) (node (node (node (lf 1812045835) (lf 138550679928886) (lf 1812045835) (lf 1812045835)) (lf 35737416622097) (lf 981902380739747986) (lf 13724918087124272185396)) (node (lf 14161207443) (lf 1396149973036613654) (lf 123709622395033) (lf 8657838145)) (node (lf 14698373275) (lf 106115557187741) (lf 6510338135) (lf 3391821)) (node (lf 7046832169) (lf 6107537483) (lf 136904835915977) (lf 3539327))) (node (node (node (lf 95117487743115) (lf 131954281152576) (lf 95117487743115) (lf 95117487743115)) (lf 106114751766673) (lf 14564368533) (lf 13872528070710125199448)) (node (lf 30238247673875) (lf 12953493657) (lf 12765570287405265141786) (lf 3490065)) (node (lf 14966546575) (lf 9298010295745849426076) (lf 106390194929471084095537232) (lf 3318163)) (node (lf 102816082665643) (lf 15906513101) (lf 138554573168844) (lf 85772107743256)))) (node (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 62127843418129) (lf 1990771)) (node (node (lf 11745222795) (lf 1835104) (lf 11745222795) (lf 11745222795)) (lf 102816619602099) (lf 1777753) (lf 14020102025498824769596)) (node (lf 118209782145159) (lf 11584834534455803985946) (lf 68725987057749) (lf 3309875)) (node (lf 1482921) (lf 14228750536) (lf 56631493189671) (lf 3285391))) (node (node (node (lf 13745036271623) (lf 133052584837166) (lf 13745036271623) (lf 13745036271623)) (lf 97318524477583) (lf 50033618214931) (lf 1126034063570518226)) (node (node (lf 1812127763) (lf 138554572243056) (lf 1812127763) (lf 1812127763)) (lf 1482931) (lf 136903762043093) (lf 210015311609918)) (node (lf 10537361555) (lf 35738222026781) (lf 139103322218701) (lf 3440961)) (node (lf 127005875314855) (lf 7047028745) (lf 62129454243881) (lf 3506553))) (node (node (node (lf 9597722763) (lf 123157785346106) (lf 9597722763) (lf 9597722763)) (lf 35737416572945) (lf 5973385299) (lf 136905641320629)) (node (lf 7748434236364146507923) (lf 12282290327) (lf 8265118743802991411352) (lf 3285391)) (node (lf 1286173) (lf 103916399599773) (lf 778327) (lf 3162451)) (node (lf 11342766217) (lf 14631403723) (lf 1080992019110232232) (lf 100065222246416))) (node (node (node (lf 95118293082253) (lf 119861129461846) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607913) (lf 1761367) (lf 136905641238745)) (node (lf 47832447000599) (lf 16711688361) (lf 122610245066907) (lf 3522841)) (node (lf 14899429526) (lf 4362592303) (lf 123710025212121) (lf 3473761)) (node (lf 837765199746654346) (lf 15906480269) (lf 1974385) (lf 105563317338136)))) (node (node (node (node (lf 4764917767) (lf 133051376877596) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 123709085556881) (lf 1666395641519816754)) (node (node (lf 82209907429036952849072136) (lf 138553498501216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 102816619585683) (lf 53332287348809) (lf 139105067049149)) (node (lf 10330573015638421454868) (lf 138001394393259) (lf 68725987057693) (lf 3408183)) (node (lf 30239724216359) (lf 5839052807) (lf 1612345298024710182) (lf 3506545))) (node (node (node (lf 84122371432583) (lf 105565330604086) (lf 84122371432583) (lf 84122371432583)) (lf 96768768688270) (lf 120410953392339) (lf 1126033512673722546)) (node (lf 5570256915) (lf 1548469) (lf 123709622509721) (lf 8658067569)) (node (lf 102814874558611) (lf 68723570860061) (lf 139103053652125) (lf 3547567)) (node (lf 127005875298439) (lf 15638012103) (lf 66528037642281) (lf 3416479))) (node (node (node (lf 11476787339) (lf 133053390143546) (lf 11476787339) (lf 11476787339)) (lf 97318524526737) (lf 7852499029) (lf 139104933028021)) (node (lf 10182981059645553156114) (lf 12282405017) (lf 9150593986187708924056) (lf 3449251)) (node (lf 121506572230805) (lf 139101174472885) (lf 14967070935) (lf 3408215)) (node (lf 15637815465) (lf 6241755211) (lf 68727060930637) (lf 119856431841296))) (node (node (node (lf 918828892453707914) (lf 131955757547606) (lf 918828892453707914) (lf 918828892453707914)) (lf 8855234388183685070992) (lf 12617996333166656897094) (lf 136905574121688)) (node (lf 10268893319) (lf 1116998272919437480) (lf 9224371956933029675162) (lf 3195173)) (node (lf 18143888220177) (lf 1581121) (lf 1013431976714764496) (lf 3162467)) (node (lf 102266259726474) (lf 1504253957957566478) (lf 13577380161132188794928) (lf 126454038577176)))) (node (node (node (node (lf 13355786375) (lf 102266258800686) (lf 13355786375) (lf 13355786375)) (lf 26941189316623) (lf 132505178546321) (lf 138005152948435)) (node (node (lf 114910844559501) (lf 136354877866086) (lf 114910844559501) (lf 114910844559501)) (lf 837769598330101906) (lf 48934106505241) (lf 139104127525053)) (node (lf 14563877013) (lf 846779546229620890) (lf 123709890977997) (lf 3359035)) (node (lf 56628540203047) (lf 117661167575174) (lf 127558852821190) (lf 3539315))) (node (node (node (lf 900812294115631238) (lf 126456051843126) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622125) (lf 120410953375891) (lf 66528306159669)) (node (lf 12013707411) (lf 16443220149) (lf 136904298930389) (lf 8658034785)) (node (lf 12550627475) (lf 68723839311901) (lf 9298167940976811278492) (lf 3293509)) (node (lf 1035927981531652230) (lf 14027399305) (lf 13282196226605859799080) (lf 3408255))) (node (node (node (lf 13624500363) (lf 119859653066816) (lf 13624500363) (lf 13624500363)) (lf 132503030849705) (lf 16443416787) (lf 1135041812513849524)) (node (lf 117108525703317) (lf 16711688375) (lf 12765570287955625001034) (lf 3383707)) (node (lf 990895282651873420) (lf 139100905971869) (lf 53332555800657) (lf 3359067)) (node (lf 1400875) (lf 14027432139) (lf 139104396091597) (lf 131951059927056))) (node (node (node (lf 3154255887) (lf 123159932829786) (lf 3154255887) (lf 3154255887)) (lf 63225610018867) (lf 119311441748119) (lf 16846315739)) (node (lf 118207768879239) (lf 1116998272785121432) (lf 53332555817045) (lf 3326245)) (node (lf 53328528777233) (lf 96718788228421268288176160) (lf 123709823844560) (lf 3359079)) (node (lf 7315234859) (lf 6510223437) (lf 132507057660081) (lf 136349643374616))))) (node (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 11611234445) (lf 6510223377) (lf 132506990543024)) (node (node (lf 9731956871) (lf 136354072559706) (lf 9731956871) (lf 9731956871)) (lf 63225878437907) (lf 999917878962176150) (lf 68727329235005)) (node (lf 12282159239) (lf 32439015923739) (lf 51133398294557) (lf 3506479)) (node (lf 53330676293649) (lf 1679561) (lf 1982691) (lf 3342697))) (node (node (node (lf 13355901063) (lf 126455514972206) (lf 13355901063) (lf 13355901063)) (lf 11142112669538808283150) (lf 1728595) (lf 138005018599603)) (node (node (lf 936845489248256136) (lf 2064508) (lf 936845489248256136) (lf 936845489248256136)) (lf 7852171315) (lf 53332287234073) (lf 1139544861982818492)) (node (lf 50031738724379) (lf 1548349) (lf 139103053766813) (lf 3350935)) (node (lf 100617059377319) (lf 7047094345) (lf 127008761233574) (lf 3375481))) (node (node (node (lf 2885804043) (lf 105565599039546) (lf 2885804043) (lf 2885804043)) (lf 62126769446959) (lf 1089988771796639890) (lf 13724936101522781667380)) (node (lf 12013756563) (lf 11437260579116744491030) (lf 136904298930329) (lf 3162371)) (node (lf 120409073868947) (lf 139101174472891) (lf 794719) (lf 3359055)) (node (lf 7046766601) (lf 6107521035) (lf 136904835915945) (lf 83572547584016))) (node (node (node (lf 112709673787531) (lf 133053792796736) (lf 112709673787531) (lf 112709673787531)) (lf 132504104607917) (lf 16443482325) (lf 1693423836756607080)) (node (lf 47830433718291) (lf 16711688373) (lf 122610379350227) (lf 3277077)) (node (lf 14966513807) (lf 9298023808193998979228) (lf 106390194929471084095537184) (lf 3375457)) (node (lf 96218878664843) (lf 14027432077) (lf 138554573168812) (lf 95667712540696)))) (node (node (node (node (lf 2617319431) (lf 126454307012636) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 62128917192777) (lf 64329148555315)) (node (node (lf 11745222791) (lf 131956428636256) (lf 11745222791) (lf 11745222791)) (lf 133602945179827) (lf 53332287348821) (lf 14020102025498287898684)) (node (lf 7896026202252887867526) (lf 11584834533905444192282) (lf 53332555767837) (lf 3326259)) (node (lf 1482925) (lf 1630279) (lf 1612345848116297798) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 136351119769646) (lf 40133852274697) (lf 40133852274697)) (lf 96218744414351) (lf 12470404365078758055954) (lf 1126034063570518194)) (node (node (lf 3422740499) (lf 136355683172466) (lf 3422740499) (lf 3422740499)) (lf 12685058227) (lf 119311441764505) (lf 2056415)) (node (lf 10537361547) (lf 68723839311931) (lf 123709890863261) (lf 3473729)) (node (lf 100617059360903) (lf 99135754527527676485877768) (lf 66527500755017) (lf 3187075))) (node (node (node (lf 10403029131) (lf 126456320278586) (lf 10403029131) (lf 10403029131)) (lf 62126769446953) (lf 6241820755) (lf 139104664576213)) (node (lf 15944596496403) (lf 100617327796375) (lf 9150593986187843240088) (lf 3293443)) (node (lf 51129237069845) (lf 139100906021037) (lf 15101321435) (lf 3293523)) (node (lf 15637749927) (lf 13691871370) (lf 1117020816129196200) (lf 102264245534736))) (node (node (node (lf 112711552868493) (lf 123159664394326) (lf 112711552868493) (lf 112711552868493)) (lf 132503030800529) (lf 48934106587207) (lf 16712114409)) (node (lf 47832446984211) (lf 16711688345) (lf 138003407855771) (lf 3375389)) (node (lf 14899429518) (lf 4228341815) (lf 123710025212113) (lf 3490145)) (node (lf 102266259734699) (lf 5436432455) (lf 62129454063665) (lf 117657945423896)))) (node (node (node (node (lf 9597689991) (lf 136349911810076) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488486540) (lf 132505178579089) (lf 1666395641519685682)) (node (node (lf 114908697059469) (lf 1884262) (lf 114908697059469) (lf 114908697059469)) (lf 133603213631667) (lf 66526963769431) (lf 139104664527069)) (node (lf 10330573015638421454856) (lf 102816351084699) (lf 68725718491165) (lf 3424567)) (node (lf 56628003282983) (lf 127008023060679) (lf 128108608643271) (lf 3359091))) (node (node (node (lf 92918464454791) (lf 117659958689846) (lf 92918464454791) (lf 92918464454791)) (lf 96768768655502) (lf 133605092925651) (lf 2007157)) (node (lf 5570453523) (lf 1482901) (lf 136903762043081) (lf 8658067553)) (node (lf 120407060603027) (lf 35738221977629) (lf 9298167940976811344076) (lf 3178821)) (node (lf 819750800968704134) (lf 13490512009) (lf 66527500509225) (lf 3441021))) (node (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (lf 132503030849709) (lf 7852433429) (lf 139104664330421)) (node (lf 86321931657363) (lf 16711606453) (lf 1794139) (lf 3482023)) (node (lf 846763051944411276) (lf 106115557073053) (lf 1827035) (lf 3424599)) (node (lf 1384585) (lf 6241787981) (lf 68727060930605) (lf 123154966773776))) (node (node (node (lf 1171471) (lf 133055269191766) (lf 1171471) (lf 1171471)) (lf 8855301943827363070096) (lf 12617996333166656897046) (lf 16980599027)) (node (lf 12282175639) (lf 1116998272919437464) (lf 9224371956933029609626) (lf 3227941)) (node (lf 35736342732825) (lf 35738221944865) (lf 123709958095064) (lf 3260771)) (node (lf 1417261) (lf 1504253957957533710) (lf 13577380161131920359472) (lf 1245208)))) (node (node (node (node (lf 10134610055) (lf 105564793733166) (lf 10134610055) (lf 10134610055)) (lf 25841409253391) (lf 132506252353681) (lf 134706483716307)) (node (node (lf 792713258540826760) (lf 138553901154406) (lf 792713258540826760) (lf 792713258540826760)) (lf 1089971177462849682) (lf 66526426882073) (lf 1139548161054703836)) (node (lf 14563877001) (lf 1126003273486450858) (lf 139103322218715) (lf 3391803)) (node (lf 56628003266567) (lf 126457260597382) (lf 127558852821158) (lf 3277173))) (node (node (node (lf 900812294652502150) (lf 1490998) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688749) (lf 133605092909203) (lf 68727329415253)) (node (lf 14161191059) (lf 1499191) (lf 123709622493337) (lf 8658034753)) (node (lf 14698111123) (lf 95509714816837451367415836) (lf 9298154428528259072156) (lf 3342661)) (node (lf 1384489) (lf 15638143177) (lf 136905372803303) (lf 3441023))) (node (node (node (lf 7453250302387237781643) (lf 123158187999296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751783057) (lf 14295916693) (lf 1135043461982617780)) (node (lf 954862087250813074) (lf 12282306713) (lf 104575551798932480008470554) (lf 3293449)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 53332555800609) (lf 3391835)) (node (lf 32438747504683) (lf 14832738507) (lf 139104396091565) (lf 133050571571216))) (node (node (node (lf 3154239499) (lf 126458467762266) (lf 3154239499) (lf 3154239499)) (lf 63225878454323) (lf 119311441649815) (lf 16846315707)) (node (lf 118209782161559) (lf 1531963) (lf 53332555817037) (lf 3162407)) (node (lf 53330676293661) (lf 11806492703664705503264) (lf 1859683) (lf 3424615)) (node (lf 4094042157) (lf 7583965261) (lf 132506789224625) (lf 138548666662936))))) (node (node (node (node (node (lf 1204363) (lf 117658213859356) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 7583965201) (lf 132506722107568)) (node (node (lf 96216999387271) (lf 138553095848026) (lf 96216999387271) (lf 96216999387271)) (lf 11289920813158069854226) (lf 999917878962077846) (lf 68726792364093)) (node (lf 14429642887) (lf 11584834534455804051498) (lf 68725718605901) (lf 3522863)) (node (lf 160532187676712) (lf 1745097) (lf 1892455) (lf 3244397))) (node (node (node (lf 13356032135) (lf 1425454) (lf 13356032135) (lf 13356032135)) (lf 97318524510375) (lf 50033618231379) (lf 138005018468531)) (node (node (lf 936845489248239752) (lf 133057014022256) (lf 936845489248239752) (lf 936845489248239752)) (lf 7852236853) (lf 66526963769369) (lf 1056831)) (node (lf 50031738707987) (lf 35738222026805) (lf 139103322218709) (lf 3375425)) (node (lf 96218610196615) (lf 5436416009) (lf 1908841) (lf 3424633))) (node (node (node (lf 5033287691) (lf 117660227125306) (lf 5033287691) (lf 5033287691)) (lf 62125695688721) (lf 1089990970819895442) (lf 139104933028083)) (node (lf 14161240211) (lf 12282388647) (lf 136903761928345) (lf 3187075)) (node (lf 120409073868939) (lf 103916399665309) (lf 6376087639) (lf 3457359)) (node (lf 11879653543) (lf 1486237360156401674) (lf 136905372803273) (lf 85771570872336))) (node (node (node (lf 95118293049483) (lf 136352327729216) (lf 95118293049483) (lf 95118293049483)) (lf 132503030833297) (lf 14832803989) (lf 1693423836756607064)) (node (lf 30238247673863) (lf 16711590041) (lf 138003542139091) (lf 3375385)) (node (lf 10335993998) (lf 4362592315) (lf 106390194929471084095471648) (lf 3408225)) (node (lf 102815948431499) (lf 15906611405) (lf 131957301805228) (lf 100065759117336)))) (node (node (node (node (lf 1543626759) (lf 1277980) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 62128917192721) (lf 64329148424243)) (node (node (lf 783705509597364358) (lf 133055940280416) (lf 783705509597364358) (lf 783705509597364358)) (lf 102816485367955) (lf 66526426882133) (lf 139105067245789)) (node (lf 1253401) (lf 103916399648923) (lf 68725987057741) (lf 3391797)) (node (lf 12081004712) (lf 5839069255) (lf 1612345848116297766) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 138550143057966) (lf 40134926016521) (lf 40134926016521)) (lf 792729753094504590) (lf 12470512451469814947858) (lf 1126034063570387122)) (node (node (lf 5570224147) (lf 138554706460786) (lf 5570224147) (lf 5570224147)) (lf 12148170901) (lf 123709622509769) (lf 2048222)) (node (lf 12550643867) (lf 33539064504349) (lf 139103322218653) (lf 3506497)) (node (lf 127005875364007) (lf 14027399367) (lf 66527500754985) (lf 3375485))) (node (node (node (lf 11476770955) (lf 1523770) (lf 11476770955) (lf 11476770955)) (lf 62126769446929) (lf 7852433491) (lf 139104664576181)) (node (lf 29139004497941) (lf 100617260679318) (lf 9150562459341049888920) (lf 3326211)) (node (lf 51131384569877) (lf 139100906021021) (lf 15101321431) (lf 3342675)) (node (lf 1450153) (lf 1679437) (lf 1117024664621220008) (lf 105562780467216))) (node (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607889) (lf 48934106587159) (lf 16712114393)) (node (lf 47832446984199) (lf 16711491737) (lf 9224371956933029675210) (lf 3391773)) (node (lf 14899396750) (lf 4228341807) (lf 123710025179345) (lf 3514795)) (node (lf 95669055742090) (lf 5436432399) (lf 13577380161132188991568) (lf 119856968712216)))) (node (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 132506252353737) (lf 1666395090623021106)) (node (node (lf 114908697059465) (lf 131956831289446) (lf 114908697059465) (lf 114908697059465)) (lf 133602945163411) (lf 53332287348761) (lf 139104664527037)) (node (lf 84122774184073) (lf 138001260109979) (lf 105181121517887267174711324) (lf 3506487)) (node (lf 56628540153895) (lf 127008023044231) (lf 128108608413863) (lf 3391859))) (node (node (node (lf 92919001391241) (lf 119858981978166) (lf 92919001391241) (lf 92919001391241)) (lf 96218677297294) (lf 118211795902611) (lf 68727597867123)) (node (lf 10134659219) (lf 2007221) (lf 119311441666201) (lf 8658067521)) (node (lf 102814874558603) (lf 68723839311925) (lf 8265136760400524181660) (lf 3227973)) (node (lf 1035923583082487942) (lf 14564335817) (lf 13282160193960348811304) (lf 3359103))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 106114751783081) (lf 14564368595) (lf 1135043461982863540)) (node (lf 99516339626131) (lf 12953510057) (lf 51133398278219) (lf 3514795)) (node (lf 990878240020267148) (lf 139101174472877) (lf 1827031) (lf 3490135)) (node (lf 1908905) (lf 7315529805) (lf 1639378441600868396) (lf 126453501706256))) (node (node (node (lf 1140973579) (lf 136353804124246) (lf 1140973579) (lf 1140973579)) (lf 1466419) (lf 12617996333166656798742) (lf 16980599003)) (node (lf 14429659287) (lf 1116992775226982552) (lf 9224371956382669815962) (lf 3260709)) (node (lf 53328528777241) (lf 11806492703664705601584) (lf 123709958095056) (lf 3309923)) (node (lf 4094009387) (lf 1504253957554880526) (lf 132507057856721) (lf 131951596797976)))) (node (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (lf 11142112670088899674150) (lf 1080987069898653896) (lf 134706483716275)) (node (node (lf 936828446616682632) (lf 1966192) (lf 936828446616682632) (lf 936828446616682632)) (lf 1089973376486105234) (lf 66526963769429) (lf 1139548161054703804)) (node (lf 972861642219094152) (lf 1126003273486450842) (lf 123709890977949) (lf 3506491)) (node (lf 56628540137479) (lf 1646665) (lf 1044962122311188646) (lf 3309941))) (node (node (node (lf 900812294652559497) (lf 131953610063926) (lf 900812294652559497) (lf 900812294652559497)) (lf 35737416622121) (lf 133605361344659) (lf 68727597867093)) (node (lf 10403111059) (lf 1396149973036711974) (lf 136903762026649) (lf 8657969249)) (node (lf 12550627467) (lf 106115557187765) (lf 1826911) (lf 3424585)) (node (lf 3288670247) (lf 14564270217) (lf 132506789404873) (lf 3473791))) (node (node (node (lf 9887652997286160605194) (lf 126456722931776) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 132504104607919) (lf 14832836821) (lf 2039929)) (node (lf 954862087519248530) (lf 16711606441) (lf 12765570287955625000986) (lf 3244301)) (node (lf 990895282651824268) (lf 7084401006900703232156) (lf 53332555735073) (lf 3490139)) (node (lf 32438747488267) (lf 15906480331) (lf 132507057627309) (lf 136349106503696))) (node (node (node (lf 3154239495) (lf 1785946) (lf 3154239495) (lf 3154239495)) (lf 32439284424723) (lf 118211661586583) (lf 16846119099)) (node (lf 12282159251) (lf 33539064487979) (lf 68725987057755) (lf 3326247)) (node (lf 35736342700049) (lf 12953559217) (lf 23757373539) (lf 3457383)) (node (lf 7315365933) (lf 6510223433) (lf 132506990739664) (lf 95667980976156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ce3ea82471045 0x22d6123824f1039 0x22d43e482450f9d 0x22de1db838a916b) (w 0x22423bdc7b90ef5 0x1fca45cc8890b52 0x1ee439348bb894e 0x223425387f6917b)) (q (w 0x1b6439848bf9152 0x226c45d88888e63 0x23063d487a69177 0xdf433288c38e56) (w 0x231e25b838a918b 0x23261b583691031 0x1e9c465c7a90ed1 0x199c467c569119b))) (q (q (w 0x1b6c3db86aa91a3 0x1b4c3d3866691a7 0x23563dc87648f4f 0x1d9446bc7b90f6d) (w 0x236e2b488d98d56 0x1c6a46ec77b0f49 0x1b543bf471b8f72 0x235e46b87a48eff)) (q (w 0xee42e748df8d56 0x238e0e685ce91c3 0x22da472c0550011 0x1ee43c643db87b6) (w 0x1dbc37148e78f6e 0x23a60cd821e8dc7 0x2042475c24506f9 0x1aaa476c8810a02)))) (q (q (q (w 0xcac40848ef8f82 0x103c0c0856891e3 0x23d61b7881c91e7 0x20c207dc0fb090d) (w 0x206a47bc36706d2 0xdf240dc36b06ce 0xa6400448f98e4e 0x23f6084817091f7)) (q (w 0x23fe1d985970b99 0x1972480c32d06ed 0x6401e4903856e 0xebc1db8486920b) (w 0x24261d7839c920f 0x1a7a485c2ab0535 0x1c9a486c203040e 0x15440b7490f8e36))) (q (q (w 0x1b2c37b81869223 0x15dc22b83da9227 0x153427a84f30aea 0x245e0d7859c922b) (w 0xe0a48cc6470c5d 0x63a39cc6cb0e72 0xba4128891b85c6 0x247e2618578923b)) (q (w 0xa4c490c1e90011 0x1d9a491c31f0642 0x5ba3b3c7b10f66 0x3dc0b5492581ee) (w 0x24a60458008924f 0x24a441748199032 0x1b6e36d87ae905f 0x24a607b84b7023d))))) (q (q (q (q (w 0x1db2495c36706f5 0x24be397892d8ede 0x1e443a349318ace 0x15e2499c7bf0e8f) (w 0x1dbc3a44935882e 0x63a382c7050e93 0x1b4c38a493786a6 0x1ec43d987288da7)) (q (w 0x1d6e3dc875a8e2b 0x1b5c38f49398eca 0x1c763d9871c8e3f 0x1eba38fc71f0ebd) (w 0x4b4004493b8eb6 0x1cf249fc12b127b 0x250637d83830da2 0xe2a3dec7bd0d55))) (q (q (w 0xe024a1c52b0a4e 0x25161ab86a3041a 0x231a4a3c2e91235 0x6bc11844ad895a) (w 0x252621c8480918f 0x88c4a5c6d50e05 0x504004494d8e5a 0x1c424a8c13d129f)) (q (w 0x254e39387118f72 0x1d524aac6d70e2d 0x1ee43a849578f52 0x1efa4acc7a50ea3) (w 0x1c0e35587030f22 0x1b6438347918446 0x256e12883808e0f 0x6bc167495d86ae)))) (q (q (q (w 0x2586291838a92bf 0x20e441a84951081 0x25963a8876492c7 0x159a4b3c7b30f61) (w 0x63a36bc6d70eda 0x9440c7496984ae 0x25b609f800892d7 0x1b2c384496f82da)) (q (w 0xe0a365c6f70512 0x154435746f78e6a 0x25c61ab83808e13 0x1b460c386d10df5) (w 0x4fc37dc13b0011 0x25d6045816c92e7 0x4ec4bbc0f102d5 0x25ae12b896a92f3))) (q (q (w 0x61a4bdc33f031d 0xc72364c6c90de6 0xa72379c31f00ae 0x25f6190831b0cfa) (w 0x12124bfc92f06f5 0xf741e649818876 0x261604581709307 0xdc440e4987827e)) (q (w 0x262e38e87129313 0x224c6c2c50612 0xa4c004498f80ae 0x264e33b86ae9323) (w 0x224cac13d02d5 0x1ee43a24997827a 0x1ee61fa87650e8b 0x1d724ccc4171285)))))) (q (q (q (q (q (w 0x26763a9899b8f66 0x1ac4433499f89be 0x16f445549a18d6e 0x10a426f49a3913a) (w 0x269e3238672934b 0x26a635a86b11121 0x26ae35c86bf1121 0x168a4d6c5db0c09)) (q (w 0x25c24d7c1a90b82 0xe024d8c18f12d6 0x26d61ab89b384ca 0xb5c16889b7831e) (w 0x23fe0e688fe9373 0x8da4ddc1af0b45 0xcac40b49bd835e 0x22f43db49bf865a))) (q (q (w 0xcec1bdc6ab06f6 0x2134195880c917b 0x203c19d88a49383 0x27162d485909387) (w 0x2e4233815301bd 0x54e0f482328173 0x12124e3c5df0bfd 0xee42e649c9886e)) (q (w 0x1f024e5c6050c02 0x1aec45447c18ede 0xc724d5c9ab111a 0x181a4e6c33f0516) (w 0x1e3a4e7c3b7077a 0x125441649d18daa 0x142443d49d3903e 0xbd24eac80b1126)))) (q (q (q (w 0xbda17ac2f90316 0xdf217cc189031a 0x31414e49d78486 0x276e18e89d98642) (w 0x2723ccc7a90f31 0x17a24eec04f00a6 0x277e303860107c6 0x173430349e183ae)) (q (w 0x17a41c283e313c7 0x63417949e59396 0x13da4f4c18913cf 0x9c24c1c4f31306) (w 0x1c541bc49eb839e 0x27b63d987128e2b 0xd8a36dc6db0f29 0x1e9433447958566))) (q (q (w 0x27c6080800893df 0xacc18f49f3820e 0x41c4b949f58556 0x63a4fbc16f02da) (w 0x8dc0f189f9839e 0x80c0f749fb846a 0x1b124fec31f0646 0x437889ff8f5a)) (q (w 0x18e43334a01830e 0x281625386669407 0x23cbc7b30f2d 0x22362c6c70d8a) (w 0x281e08286c781fe 0x18523d3c7a70f69 0x8040f84a098c6e 0x222a505c237046a))))) (q (q (q (q (w 0x66c1614a0d8a8a 0x1b6636c8720941f 0x212a390c19b0b25 0x284613b82810646) (w 0x180430283b90841 0x1e3c36a872c9427 0x18d419286a08dab 0x1e3e4c582be8e5b)) (q (w 0x5b24c5c0750441 0x258250ac05700a6 0x30c0b545218a42 0x285e230865892c3) (w 0x1a824a9c9530581 0x8ca50cc4f90c6a 0x8ca50dc2030412 0xaec32c4a1d838e))) (q (q (w 0xc2250fc6a30d3a 0x8cc4134a218502 0x17ee2fd85e69447 0xc1a512c5d10d45) (w 0x16fc2ff4a278db2 0x28ae0cd82be9453 0x1a8a516c2390c0d 0x1eb43a54a2f88ca)) (q (w 0x1d02518c7350e97 0x265c44247418f5a 0x28d604680089467 0x29a51bc5a70cd1) (w 0xd143504a39877e 0x20a412187da9477 0x28fe10b8245147b 0xe7251ec8b51479)))) (q (q (q (w 0x12242428a418762 0x19ec21c84f69487 0x1df63d4877c948b 0x5b2523c51b0715) (w 0x117c1c54a4980ae 0xf8448384851497 0x293e1c283cc949b 0x173213ac18d04e9)) (q (w 0x29462ff860503a6 0xe2a529c4610715 0xd7a52ac4a9095e 0x13041c54a578412) (w 0x1d764f6875c94b3 0xe2a4f6c18905f5 0xadc32d4a5b88b2 0x14c0044a5d8ce6))) (q (q (w 0x298628c8a4694bf 0x179a531c49d0ccd 0x299e3508a658422 0x75c2e54a698d3a) (w 0x7240db4a6b8ce6 0x21fa537c2cf14db 0xacc1c04a718a92 0x62c0c6827314e7)) (q (w 0x9a401e809e94eb 0x1cd253bc0810146 0x1cd61c1800113fe 0x344066802d0056) (w 0xb60b98113022a 0x33613c827f1401 0xbda4ffc4590ae9 0xe2a53cc381039e))))))) (q (q (q (q (q (q (w 0x2040b64a7b882e 0x29fe1aa815e94fb 0x15d2540c295059d 0x133c541c57907c2) (w 0x2442542c3850712 0x22543c16d017e 0xa541914a89803a 0x2a361a083209517)) (q (w 0x21c24a0c941030d 0xedc2ba4a8f8a96 0x118434e4a918aee 0x1ad436188689527) (w 0x2a5e1d8839a952b 0x14ea4bfc97f0ac9 0x15a229cc5390712 0x1dbc3c9453b881e))) (q (q (w 0x3ee25680fa8f27 0x25e254cc4650c55 0x14743504a9b8aa2 0x2a7e0eb8672953b) (w 0x13ca365c6cb030d 0x18ca550c4f707ba 0x25aa551c67d052a 0x104c2bb4aa585a2)) (q (w 0x1aac46b8666954f 0x1592554c63711af 0x266c3dd4aab91b2 0x13fc35584db155b) (w 0xb02557c5410d6a 0x10a414084df0eba 0xf1439a475d86da 0x12c42424ab18786)))) (q (q (q (w 0x13bc02c83cc9567 0xcec1bc405989e6 0x188432c4ab58d6e 0xf9c2f446218562) (w 0x20dc2148834956f 0xf241ac5550aae 0x2ae60ea801b076a 0x15a255dc5bd0c0d)) (q (w 0x1cd255ec47712ca 0xe2a55fc42b084e 0x181a560c4c3097a 0xdf433482390b4e) (w 0x296625d8a589587 0x2ada53dc41114f5 0x2b1630385ff041a 0x6a400481e5031d))) (q (q (w 0x233c3344ac78362 0x1aba467c5a9094e 0x19d434e4ac98cfa 0x28c00a803c9597) (w 0x13fc2704acd814e 0x287650e8236959f 0x24e626f89390ac9 0x1db2568c1d50075)) (q (w 0xa54316476d8f26 0x2b4e1ba868c8f27 0x59a56ac13102d9 0x25543ab4ad78102) (w 0x159256cc2c112ab 0x16723aac7551196 0x15a2465c1ab0b82 0x1f043ab4adb87fe))))) (q (q (q (q (w 0x1eec35547c18d56 0x2b7e2898aaa95bb 0x1eea570c4ff1555 0x1ec635587b10f66) (w 0x1cf41c147bb8d12 0x272571c3fb0e7b 0x23542b14ae58232 0x1dbc3ab47b78f6e)) (q (w 0x235636c87c28eaf 0x2ad2186c6ab061a 0x1c62573c7710e62 0xb043e187198e66) (w 0x2bae0758ae98d56 0x2bb624080250909 0xc22577c1831555 0x5408f4af18666))) (q (q (w 0xb12579c0f302de 0xe742404af58e32 0x100c2f94af795da 0x2bee2588a6a95f3) (w 0x15ca57ec4b10ae5 0x1aaa57fc3e707c6 0x1d8c3cf48e791ce 0x2c061c186450e76)) (q (w 0x11d2581c5a90b19 0x1672582c76912ae 0x17162e28b078392 0xe0a584c1ab0b39) (w 0x9c1cd47378e6e 0x1692585c59b0b3a 0x19ca471c59b11c6 0x191c5654b0d8b7a)))) (q (q (q (w 0x11dc4b28562961f 0x1cee39d83829623 0x16ea589c8cd0cc5 0x2c562c685930382) (w 0x1aaa58bc4b115ed 0x21400447b78f6e 0xe0e51883829633 0x1d7a518c7b90ad1)) (q (w 0x51c27b475f8ede 0x235646a86aa9637 0xc22573cae70ac9 0x149c56548d591aa) (w 0x137a58fc64d163b 0x15e2556c6ab155a 0xc7a590c57708be 0x2c960978b238686))) (q (q (w 0x158a593c5a70c01 0x16f42ff4b2989f2 0x2cb6028816e9657 0xfd2499c9330d55) (w 0x72c4824b2f871a 0x24162a98a448397 0x2a0a51ec3731479 0x153c57e4a458aa2)) (q (w 0x281635d8a0495fb 0x2a72598c55114f9 0x15045674a9d8cee 0x23ce35f88f2959f) (w 0xafa480c3671201 0x1afc29d4b3386d2 0x26361b6898c8a77 0x25fa55ec5431579)))))) (q (q (q (q (q (w 0x1504570497f8d86 0x2c462a18b1095c3 0x22f249cc5411271 0x1aec4674b358d6e) (w 0x2cde35e88f8919f 0x2366c6cd0001 0x1bc40c340018d9e 0x1bc637a81868d9f)) (q (w 0xaa20c3c6f9030d 0x1cfc1d642a98e1e 0xf663a183d8875b 0x1aaa37ac7c30d55) (w 0x1ecc37746ab8f7e 0xaa63d982a88ddf 0xeb21ecc7b307b1 0x1dbc37443ad8f52))) (q (q (w 0x1bae39986ea8dd3 0x1bf237cc7ad0ee5 0x1e8c37846fd8f5a 0x1c3e3d187368de3) (w 0x1b72399c78b0ee9 0x1d8c3a646dd8ec6 0x1b363b186cc8e6f 0x1bfa39dc7630e75)) (q (w 0x1c9438646ff8e4a 0x639280008e1b 0x17ea310c45b0c41 0x1adc48045fb87c6) (w 0x1cfe35a8ae08e4b 0x1cea3a1c5470eb9 0x16023a6c499091e 0x6244f1475d8eee)))) (q (q (q (w 0x1d8e52885e9041a 0x242a3b7c12515e1 0x841ce47738592 0x1e2e19583788eeb) (w 0x25023d1c3e70c09 0x4323d4c5ad0b5e 0x15c0f747ad803a 0x140618a6e8f67)) (q (w 0x1c06389fc8f7f 0x240646987268f87 0x11d2385c6cd0e15 0x2a624acc66712b2) (w 0x116c31949e388b2 0x26742714a518c5a 0x181c10685e8933b 0x299c58e4a998bfe))) (q (q (w 0x2b86097831e94cf 0x2c32578c3390da1 0xe3c39a4b1d8c92 0x12c0ab47358726) (w 0xe0259cc12d02da 0x266c56e4b3b86aa 0x2cfe0648442967b 0x56c05b82b901b9)) (q (w 0x1de215cc16b02ae 0x14b45534b418002 0x2d1602981ee9687 0x19a25a3c90106f9) (w 0x63a5a4c37d1186 0x10943174b4b84ca 0x168a5a7c277169b 0x2d461c685a70322))))) (q (q (q (q (w 0x2b125a9c0050291 0x10942794b558b7a 0xe5c2444b578242 0x2d6e25d8b1c96b3) (w 0x137a5aec73106f1 0x1ebc345493b9276 0x2566075895896bf 0xb945b0c2eb031d)) (q (w 0x2d96480837896c7 0xccc092893b0d15 0x1dbc30784de9277 0x3ac23a4b678d16) (w 0x2dae00f800896d3 0x2ac25b6c26b031d 0x2dc61c98b6f871e 0x199a5b9c2d7031d))) (q (q (w 0x1cc43d283790e5a 0x1e225bac7590ea2 0x7fc3c4c5d90e76 0x2de63c085b696ef) (w 0x2d042bf4b7b8d92 0x2df6042816e9683 0x24ea02cc54d00b1 0xd440c7493b8a12)) (q (w 0x2e06132826b16ff 0x17562ea85d31281 0x9945c1c3410701 0x29a63288a68970b) (w 0x2c2a5c3c6510d39 0x10942424b898b7a 0x14240928b669717 0xdf436a85f496cf)))) (q (q (q (w 0x2e3e16b8272971b 0x12223dfc0c90f7d 0x8240c74b918042 0x2e5620187b69727) (w 0x2e5e2ab80f70909 0x2e6629885330715 0x15f430b4b9b8d46 0x121c3ba816e973b)) (q (w 0x2a4e22f8a928eeb 0x2e7e1368267031d 0xde2549ca93143d 0x4ac0044ba18306) (w 0x120406184469747 0x1e1c2ec4ba5890e 0xe542df859a8bb3 0x2ea62be8612974f))) (q (q (w 0x18025d5c26f0701 0x181a5d6c6050772 0x193c3164baf84de 0xf541e983f09763) (w 0x11c00780009767 0x2a625dac3f507e2 0x10c25dbc3850b7e 0x2be2398477015e)) (q (w 0x22218c3df0799 0x9a40c74bb98186 0x1c3c3b085169777 0x184405a842c8a2f) (w 0x1ddc2bf442d8c26 0xfc402383c68c23 0x42c5ac404787ea 0x184e1c68486878f)))))))) (q (q (q (q (q (q (q (w 0x1592387c6d10f09 0x15923b0c68b0ece 0x16723b3c379125e 0x7ba3c2c5a50766) (w 0xc825acc323069a 0x2c142b24bbd868a 0x2efe1cb8486960b 0xc8c19082ad0539)) (q (w 0x2f0e0e4818e9783 0x11125e2c1370641 0x15da5e3c4f5018e 0x24044954bc994f6) (w 0xe442394bcb865a 0x1f0e06487c2979b 0x17ba5e7c2010f65 0xff61fe85d38ba6))) (q (q (w 0x153c5e484a90ae9 0xe1c1d78ba497a3 0x2e2e0708b8a97a7 0x13d25eac3931561) (w 0x18d446b4bd7879a 0x2f6e1598bc297b3 0xde25eec34d031d 0x2efa5efc8d70e5a)) (q (w 0x1d0437b4be1820e 0x1b5c4774047808e 0x2f8e03a816c8e83 0x1a725f2c0270369) (w 0x2f942cd4be78bb6 0xaac14f4be58b3a 0x4140d98be9859e 0xe5425a848697d7)))) (q (q (q (w 0x121c03a8b2e872b 0x171c1c54bed82e2 0x12d4255838a97df 0x142c246856297e3) (w 0x166c1d88b0a97e7 0x131c25f838a97eb 0x2c342328a5c97ef 0xf8445b4bf98b7a)) (q (w 0x171c52e48b788be 0x2f1c2774bfb870e 0x2f1e196837889df 0x24aa09ac13509e5) (w 0xee452e4bfd865a 0xa4c1674bff870e 0xd1c145831e9803 0x30161ae86a29807))) (q (q (w 0x1b5a603c2df031d 0xd740c746d787f2 0xcb44bf4c0986b6 0x302e1fc860692ff) (w 0xe3c606c0ed1561 0x30462148bcc981f 0x1c5434547c18f82 0x304e13386088e2b)) (q (w 0x24bc2b44c158bbe 0x306610886a0982f 0xc7a60dc20b02bd 0x1ac04e4c1d852a) (w 0x30862ee869e983f 0x308e1c585db161d 0x2cfe3158b3f0c59 0x28025b3c33316cd))))) (q (q (q (q (w 0x6fc4a04c258672 0x30a60358154984f 0xe2a5b4c49716d1 0x2e1c1c54a6994d2) (w 0x103c0bd8566970f 0x30b6060831e9857 0x11ca617c2bb063d 0x18dc3454c318ea2)) (q (w 0x233646685649867 0x14da49bc357126d 0x9343684c35870e 0x183c1604c378492) (w 0x1cec3cf86429873 0x30f61fc85629877 0x138261fc5a70b45 0x1212620c8ef0ebe))) (q (q (w 0x18aa621c43d0206 0xf7c2ff4c458c92 0x311e106818e87bf 0x1212624c2c90c61) (w 0x160c4f14c4b887a 0x1a342e88602989b 0x313e10883808c07 0xc8a1efc3df1531)) (q (w 0x98c48d4c518532 0x315624a856898a7 0x4d633d843f0269 0x238a62bc457088d) (w 0x15a2471c59b077a 0x176c50f4b139626 0xf8c5324a1f8712 0x179a532c6a10d3a)))) (q (q (q (w 0x17b41be4c598712 0x230439385690cd2 0x23bc3de88d3125a 0x14ec3b685f498b7) (w 0xd540c7453b881e 0x317621484748edb 0xc7a62fc42908e5 0x3fc0b54c6191f6)) (q (w 0x319633c86ae98c7 0x15e42bb84c11285 0x31a632786a098cf 0xc2a635c64f0d3d) (w 0xf9c2ff4c6d8db2 0x3ac3a14c6f8716 0x31c633585fe8e87 0x1d82639c5db0d3a))) (q (q (w 0x5ba63ac51302f6 0x1e9c3454c7781ea 0x17523d3c6a70c6e 0x199a63cc6410c7e) (w 0x1da446086a70c6e 0x31f610081ee98f7 0x207a63fc12509bd 0x31e43464c81892e)) (q (w 0x8c5dc4c838d16 0x321604080089773 0x2b9a4bfc4ff12fd 0x1ee42b14ae78a26) (w 0x129c07b87e68f73 0x321e2ac884112c6 0x1a32644c9010e49 0x16cc2ea4c8b8666)))))) (q (q (q (q (q (w 0x129c3b345d58b62 0x323e1a3818e991b 0xcdc1bc4c918696 0x8ec11f86ce9927) (w 0x14b4294838a992b 0x32661938378992f 0x61a4d6c4151359 0xc8a64dc23b047e)) (q (w 0x327e1908c9d855a 0x24e2650c4430c5d 0x115c3154ca38a02 0x21c11a4ca588c2) (w 0x32a612a8232994f 0x8da655c4570885 0x1a82656ca1d0372 0x10a44cf4caf855a))) (q (q (w 0x117c523499f98be 0x32c6097816c948f 0x26746084cb38aa2 0xe1c268499d8852) (w 0x7452f44cd899a 0x5b418f83210182 0xd545bf44d182d6 0x2dfe131818e94bf)) (q (w 0x2cea65acc530701 0xa6418f4cb784c6 0x9142d48b489973 0x19a446e85909693) (w 0x7641e08acc91bb 0x7340dc41d9814e 0xa44325862c8783 0x5bc01084869977)))) (q (q (q (w 0x32fe0d48230997b 0xc724bdc34112f5 0x1812660c321018a 0x83c0384cc38412) (w 0x22662c15702b2 0x332605f8cc780a2 0x121a01fc1d5007d 0x28da0eac4811772)) (q (w 0x3045444ccb8f4a 0x62412a89ca9513 0x2c6e33f8b1a999b 0xd92667c7070441) (w 0x121a668c209055a 0x41c0044cd398ae 0x335e060800899ab 0x18cc31582b10535))) (q (q (w 0x336e103818e99b3 0x265266ec0571415 0x10ec52149958202 0x338621c863299bf) (w 0x10e431582b10c65 0x338c14d863299c7 0x7a45e04ce38872 0x339e0d68a0a99cb)) (q (w 0x6d2674c2070c01 0x33ae2cd85a5039a 0x5ba676c1830fdd 0x33c60048cef820e) (w 0x33ce19581791255 0xa7a3c7c78f0611 0x5aa14fc2cf05a2 0xef42d14cf58202))))) (q (q (q (q (w 0x33e60a0816c99ef 0x2fa2671c67b19c5 0x334c2444cfb94da 0x33fe33a86ae99fb) (w 0x6560ce81951401 0x1852680c2470f99 0x1e5c30a4d038502 0x87e383821e9a0b)) (q (w 0x121a683c281057d 0xc1a684c3bd0766 0x88a685c2bf0432 0x845204d0d80f6) (w 0x2fa2520c489090a 0x184a687ccfb003e 0x842d246138916 0x18dc3324d11803e))) (q (q (w 0x10dc22f84849a27 0x4c429284f49a2b 0x2d6418f4d178cee 0x111422c84f496b3) (w 0x1c0864b1b9636 0x77c5004d198006 0x262a68dc1dd1403 0x1164222498b83b6)) (q (w 0x347e0cd88889a3b 0x1672690c62f111d 0x14fc3574d238b7a 0x349e2f086a29a4b) (w 0x1a32694c211031d 0x182c2c24d2b8baa 0x34be0c8859d1a5b 0x34c633c86470f25)))) (q (q (q (w 0xfd2699c5c70bfd 0x101c2fa4d358722 0x23244c488329a6f 0x347e68f88389313) (w 0x5aa515ca2b104d 0x144c2b24d39825e 0xcb451386f49a77 0x1c063668700944f)) (q (w 0x34f6118820303e1 0x34fe0a1867f0645 0x3cc6a0c08d02dd 0x21241b688369a87) (w 0x351e09e89769a8b 0x213a6a4c2d91079 0x2daa6a4cd4906da 0x2dae119823100a2))) (q (q (w 0x63a6a5c4291271 0x2e0e17482e31706 0x35226a6c08b1469 0x20f248ec91d1706) (w 0x24746a4c82706e2 0x78c0c7491d85b2 0x354649083209a9f 0x33061908cc116d5)) (q (w 0x11642234d5383c6 0x24744304d5589d2 0x6b407c82ce923b 0x18b4528890281f3) (w 0x5c4356831e9aaf 0x8d40f28a349ab3 0x5ba51ac2550462 0x23343334d5b8aae))))))) (q (q (q (q (q (q (w 0xc8c101831e9abb 0x25cc1b788449abf 0x20760d781b3103a 0x6c41b689731089) (w 0x207640e89891066 0xe6a47ac8f51089 0xe4442c4d618f0a 0x10a449d4d6390be)) (q (w 0x3596159831c9277 0x359e0e781c90461 0x8da6b4c38d0b49 0xd344ed4cdd99ba) (w 0x35b622c84429ad7 0x35be2ab86a10c5e 0xb3a517ca2f0cb1 0x280c5b84d71818a))) (q (q (w 0x1d1446083f507e6 0x10142b487650ed2 0x1d404487cd030a 0x212c42484951416) (w 0x155c2a88555108e 0x215440d885302d6 0x1aa43538293052e 0x1c170891d06ce)) (q (w 0x353c1914d738152 0x35ce6b982ce9aeb 0x357c6bbc6ad02d5 0xb4c48e881b031e) (w 0x35e66b982c705ba 0x30c26bacd771ae9 0x17746664c318722 0x24741b3884e9aef)))) (q (q (q (w 0x35cc1638d791aea 0x59a6b9c2dd05a6 0x2345054d758116 0x35d400481ad1af3) (w 0x78c50d83209aeb 0x5c4356818f1af7 0x35d46a682dd05a6 0x16142d04d739ae6)) (q (w 0x35f633f84f49aeb 0x209a6bfcad71631 0x35ce48e836b1ae6 0x360648e83691079) (w 0xbbc0c74d739ae6 0x27d46bd89f89b07 0x5b40f486ad0466 0x232441888190012))) (q (q (w 0x35cc07a80f301e2 0x24741b4836b06ce 0x23261558d649033 0x205a32bca2f0cad) (w 0x8da517c4ff0a02 0x213a6b2cd81035a 0x4ec4274d73827e 0x35ce6b980091b0b)) (q (w 0x35ca6c3c9731095 0x206448e83671aca 0xd9c6c288189acb 0x2340458009123a) (w 0xf1c52048199aca 0x36161b588269acb 0x63a40cc819123a 0x362e16e8d8985a6))))) (q (q (q (q (w 0xdac6c6c1e3104d 0xb4c16e8819031e 0xd9c427891d1b02 0x7c0b74819923a) (w 0x363e21c8148923b 0x356a6c8c5571a85 0xdbc6c34d5b8212 0x6bc0474d939046)) (q (w 0x181c4284d959482 0x1d141fa83f90806 0x212428085650eca 0x1d435486a71006) (w 0x100c30388289b2f 0x1d943a283f507f2 0x20843ff85010aca 0x1aa43538d9706de))) (q (q (w 0x5dc3f24d9780ea 0x5dc4014d998ffe 0x36641b78d9b8fd2 0x122c0c782631b2e) (w 0x104c03680a69b2f 0x36760c78a5504c6 0x364a6cfc36f104d 0xb4447f8d971b3a)) (q (w 0x121409e812b05b6 0x365440c8ab9071a 0x356c0e48a41035e 0x31c24480c5059e) (w 0x2ae608485570012 0x6bc55c881b1039 0x31c1678d5b1482 0x4242ab8009018a)))) (q (q (q (w 0x2ae63538ca2903b 0x356e40a84a70fc5 0x364e44284a70fdd 0x207240dc81b11e9) (w 0x20760848557165a 0x181a47acd090b99 0x16142ce4b2d94f6 0x1a9c2028a309b2b)) (q (w 0x1dfc2c84a318d52 0x155c40e816a9b2f 0x103c467481d8212 0x6b415582ce9b3b) (w 0x368640c881b05f6 0x206c04681f1045d 0x62416b81cf0392 0x6046ce4da38006))) (q (q (w 0x209441188291b3b 0x1f2641687e50f92 0x1aba416cb3b031d 0xa7c0b78d650c4e) (w 0x36840028557059e 0x2474084881d1b46 0xa7e40e81090aae 0x2476242866f0c55)) (q (w 0xa7c16d8d411035 0xa7e2ab8109103a 0x20ca40ecd790011 0x2cee47b884506da) (w 0x213c1b6c36d1079 0x14044014d79853e 0x7240dc4da19096 0x368e1198231011a)))))) (q (q (q (q (q (w 0x7c26d2c12b19e9 0x369e0b68a1d00ae 0x27da6d4c43d1485 0x33d26d5cd790aae) (w 0x36aa67ac5570276 0x36ae6bc8cf51a9a 0x20f46d6c36910c1 0x36c6129818e9b5f)) (q (w 0x5c26d9c34b031d 0x155c6dac107011a 0x1d1455883f29b6f 0x36ee0d682ce9b73) (w 0x27da6dec4050ad1 0x27de67a85571a9a 0x218258cc0811631 0x37066d58dbf9b0a))) (q (q (w 0x240108cd31ac9 0x21826e1c13f0286 0x840044dc586d6 0x3726172818e9b8f) (w 0x36ac6e082db1a91 0x41c01081709b97 0xb440c74dcd8aae 0x32e26e8c2d71b9f)) (q (w 0x6cc2c14cb98cfa 0x19f414a8a811aae 0x202428988869ba7 0x18dc4504dd5945e) (w 0x1f8431b87dc9baf 0x1aa43538d5c8fbb 0x5b402983209bb3 0x155c6324ddb827e)))) (q (q (q (w 0x374c62b4ddd9af2 0x232453c8489090e 0x33d46e58dc11032 0x50c0b780211bba) (w 0x35e42ab810702d6 0x372c63e83809b97 0x31f60018dc11b56 0x352267ec67d19f9)) (q (w 0x33f463e830f059e 0x5ac010801f0286 0x36ac2ab810702de 0x14f2187cd7919ea) (w 0x352263ec5751506 0x2409f816b0212 0x36ac187855719ea 0xaac18d430f9af2))) (q (q (w 0x5b4544831a99fb 0x35e6100818e9513 0x191c34f4dab839e 0xc6c060897c9b83) (w 0x1d563aa8c5c9b97 0x27405283e500e5 0xe0410083209ba7 0x1aa43538b049bbb)) (q (w 0x377e22f853c960b 0x37861c08311045d 0x378e1e283c3157d 0x379611981e316c5) (w 0x379e3578319046d 0x1a8434f83e70bcd 0xc726f5c2b71bd3 0x25cc0b64ded8692))))) (q (q (q (q (w 0x4ec07881669bdf 0x37ce6a68d489be3 0x63c19f828f0635 0x37d6114825104ae) (w 0x1fd26fbc3131acd 0x72411a4d819b02 0x35ec19f818f04ae 0x59c35680c1063e)) (q (w 0x25a26fcc13b02da 0x1ab41c08d7b13ea 0x28c24b4cd4902da 0xfa40384dfb8722) (w 0x25a26fec15502b2 0x4bc6d783431a9a 0x25ac11a4dff9a92 0x155c19f810d0046))) (q (q (w 0x37cc0b6816712d2 0x36bc6c0810f1a92 0x25ac35688c892d3 0x89c1c04df396d6) (w 0x18ba188cdf30622 0x228418a896b056e 0x1ab41888de1046e 0x125c49c84250852)) (q (w 0x21fc280812102ee 0x58c445880f10e2 0xc460a185510aae 0x2d326f0c08d046d) (w 0xc643574b4d8c6a 0x2340b780231bc2 0x352435383110012 0x25a409f8dff1b02)))) (q (q (q (w 0xcfc5e140239b5e 0x35246fc80228623 0xda442149699b5e 0x25844c14bc390d2) (w 0x14f24b0c0070aaa 0xe026f0c385070e 0xd145de82298452 0x4ec11483209be7)) (q (w 0x27566ea89d49bf3 0x1d941c783931b71 0x2c142b28a31084e 0x21c40758497080a) (w 0x1aa43538181107a 0x28c643f87d90152 0x222a6dccde11521 0x33d46c08a310e12))) (q (q (w 0x4ec4b0808900ea 0x28c66a489690046 0x2584518870913a9 0x37e41a1813b1be6) (w 0x36bc6a4802312d2 0x37d418882309463 0x25a40038a890682 0x1ab40b58daf1a92)) (q (w 0x8e011813b1462 0x28c401183130451 0x8e6a489691b5e 0x32e433e80c70c5d) (w 0xcfc33c8dea8623 0x28c633c8de892d3 0x8d2544c4e91ad9 0x329a6c0cd110362))))))))) (q (q (q (q (q (q (q (q (w 0x19f46ca4deb834e 0x104c20c838a9b2b 0xee42fb841e9be7 0x9540c7441f87c6) (w 0x14da6fcc25b0bef 0x2e641f089430a42 0x340184dff88ca 0x1b740c3400d8752)) (q (w 0x24404981f9001a 0xc61c48420801b 0x246103820d0461 0x7c20fcc4030acd) (w 0x359c1d4c23500a6 0x1b760e781c90312 0x17c612285a90be1 0x2ede1c38a7b176d))) (q (q (w 0x359e34f8dff0d45 0x1a7a6ffc5bd0c01 0x380633c86530692 0x15ca701c3f90e81) (w 0x106c1c54e0594f6 0x15d42328c7c9c0f 0x153c58b4e098d5a 0x2e94002839c962f)) (q (w 0x28344bf4ba5888e 0xd6c350497f8ab2 0x38361de85ce9c17 0x88a707c67103ae) (w 0x12744ac47058e0a 0x38462e1838a92b3 0x26a444986bb1161 0x2e641ae86a49353)))) (q (q (q (w 0x60c3618b469c27 0xdbc0928c409c2b 0x274e4e988229883 0x385e42a849d0fd1) (w 0x297c70cc95b031d 0xc01381d49c37 0x3876165822e83ab 0x387e12f825d0845)) (q (w 0x5b450380571c3a 0x122c54185791222 0x6bc10889ca9c43 0x31409582cf0f2a) (w 0x1a4c00480ff18c6 0x108c12f86af05b6 0x3884046808b0112 0x122c2ba8a830af2))) (q (q (w 0x388470f83809c43 0x2a0c2bc836d05fa 0x79470e4e1f8916 0x4140d680289c3b) (w 0x25c46dc4029811a 0x63c095813d04a2 0x94470e497198c6 0x24045818f1222)) (q (w 0xeec168802912e2 0x122c2bc8e1f075e 0x1fc270ec55106da 0x224270fc495093a) (w 0x387e70f87fb092e 0x1fb2710c29f10ed 0xa7c711c86d094e 0x387416d8e1f1c42))))) (q (q (q (q (w 0xdb416b836d05fa 0x3fc6b88c62853f 0xd9c14f88609ae3 0x38761b38860853f) (w 0x38961c383890845 0x388e70f8e2310ed 0x13c2713c1030011 0x2bda1e4c51b0792)) (q (w 0x1fd21d9c4810766 0x21c4714c88b092e 0x38b602982309c57 0xe2429385e70d49) (w 0x8c40d789ca9c5f 0x38c60c482030422 0x20641b7829f104d 0x38ce2ea85f2853f))) (q (q (w 0x24d2716ce2d0469 0x8d271ac3851582 0x23f271bc1d3039a 0x17244ef4e3992e6) (w 0x370633a8dc09c77 0x27d271ec08b02a5 0x356271fc1710d5a 0x2af26acc13b051e)) (q (w 0x6a40c74abd8722 0x25cc0b34e418b06 0x39162ad84da9c87 0xc7c19081e919ad) (w 0x13e451285f29c8f 0x100c4698b950f1a 0x2eee1318bba944b 0x15e248ac51f1229)))) (q (q (q (w 0x38cc2fa4e4994aa 0x195632a838a9c67 0x132a523c4af148d 0x17ea725c3850712) (w 0x31c6aa45fb841a 0x25262a989489aab 0x345a47ec55711f9 0x19ec6704d178aaa)) (q (w 0x24962ab892499c3 0x30525fec6b717f9 0x155456a4c15882a 0x314633e8c5095ab) (w 0x32ea4cac5571329 0x1ac46194cbb8cfa 0x31762a38c5c9867 0x351a726c0f316f9))) (q (q (w 0x15341e44d478aaa 0x393e0858dba8793 0x2f4a5f9c54317e5 0x15246084bd3876e) (w 0x39463588c929823 0x7e264cc3671931 0x1ae42f841f98d7e 0x2e863618ba08be3)) (q (w 0x1f025f5c00517d5 0xda447547c18a92 0x25a60c689689ca7 0x25826b2c01d1ac9) (w 0x62471d4961827a 0x29de0018a769c77 0x2e52554c6b11551 0x1adc38a4b958d7e)))))) (q (q (q (q (q (w 0x26762a4899c8e2b 0x324a646c6bb1919 0x1ad463a4c938d6e 0x2f2e1b38bca98eb) (w 0x1f22513c367144d 0x19d46b747c9941a 0x2c4e35d8b129adf 0x299a70ac3691c29)) (q (w 0xdac5a44a678cea 0x2bbe3618aee9693 0x2dd272ac6b913dd 0x155c5f64b758d7a) (w 0x2b0e35e8ac297db 0x2ef2512c5451449 0x1ad45f94bbd8cf2 0xff635983fc97e7))) (q (q (w 0x317a5b4c54316d1 0x15140fc4c5f8a8e 0xc4614c831083f3 0x394a672c00719c9) (w 0x155c71c4e538d82 0x2e562a28b949c73 0x267a646c1831919 0x1adc5e5499f8a8e)) (q (w 0x289e35b8a269797 0x2d226b7c5551add 0x1afc5124b498d82 0x395e195837a944b) (w 0xfd272cc2070bcd 0x150c1c8840500f6 0x294432e862c9cb7 0x2e4600e8b909cbb)))) (q (q (q (w 0x2ae272fc1ad17d1 0x15445434ab98852 0x35c0958dfc950f 0x2ac26fec00706a2) (w 0x6c45054e61884e 0x4946a54e638012 0xc5a94d4b8a02 0x1f82732c17116a7)) (q (w 0x10143e34e67880a 0x38b410381f09cd3 0xe442c84e6b8462 0x1602737c77b1cdb) (w 0x2ed460885930ef2 0x1d943a287510ef6 0x1aa435385631622 0x2ed61aa8dd09623))) (q (q (w 0x29cc70e4e718702 0x6bc16d85cc9ce7 0x8441188601175a 0x39cc0c7836d0406) (w 0xb5c70e83811c3a 0x17366cf8e1d06da 0x272a739c39d090d 0x8c273ac1af034a)) (q (w 0xb546034e778752 0x39ee0958c629cf3 0x3fc73ec297059d 0x218416d836c9cff) (w 0x5dc402436786ce 0x3a0e02b8b6a9d03 0x173e2ce87850b9d 0xe02742c55102d5))))) (q (q (q (q (w 0x8c470e8e878406 0x3a2670e836d1ba2 0x37ee43b8dfb0fbd 0x100c55ec6a71579) (w 0x22742d488b09d17 0x244a889749d1b 0x3a46096816c9d1f 0x286a749cd4d02dd)) (q (w 0xe04004818f0116 0x3a5e663816e9d2b 0x1a4c6ef4e9982d6 0x2a1421185770af2) (w 0x39bc72a469392e2 0x22e4444889110da 0x1abc3498ddf911a 0x4f40c8829f0702))) (q (q (w 0xc3c74a816b0256 0x6b40d7881905a2 0x17341b38e1d034a 0x3a24165816f0112) (w 0x15446ef469386da 0xd9c2e6829f0d26 0x3a240d7830f0322 0xd54517469386da)) (q (w 0xe440c7886b06ae 0x1dec49685910ac6 0x16a43348e550f56 0x1dee1c086a90d4e) (w 0xdb474481af1129 0x20540bb8dfa8f57 0x286c1aa80750112 0x1eac3bd87fb031e)))) (q (q (q (w 0x20640c88367053e 0x3a240d2830f05a2 0xe042aa869306da 0x275458847ab9c3a) (w 0x63c1c8835706aa 0x1eac44b88731102 0x64414f85550702 0xb441878e950152)) (q (w 0xdb40d281ad035e 0x15642e68e1d1d12 0x34d443947ab8d26 0x34d47104a2f8d52) (w 0xbf43548a2f0ef6 0x4f43498191053e 0xb441878e9502d6 0xd9c70e81a5035a))) (q (q (w 0x1eac0b780750b9a 0x1dee744836d0596 0x158c4ea83571ba1 0x1a9c3bd87450eca) (w 0x1a4c2ac829f0d52 0x3a540b5812b027a 0x1eac0d281ad05a2 0xe04744836d0596)) (q (w 0x3a240d788951c3a 0x224488469386da 0x101c44887df0ef7 0x23723d5c8a90806) (w 0x292c2bc48dd8d4e 0x25c4517ca850aee 0x83c1c049718aa2 0x10143ed80890146))))))) (q (q (q (q (q (q (w 0xfe40c78971111a 0xe444b8886c9623 0x2c442d488dd0806 0x6b40c8829f1d2a) (w 0x1eac18782d107f2 0xdb474482cb034a 0x17341b38e1d0d26 0x25c42018888853f)) (q (w 0x206474a829f1622 0x1a4c1fc82d1061e 0x69470e83670b9a 0xdb474481af035a) (w 0xd9e28087d2853f 0x1736199863718e9 0x1554349c67b0d5d 0x116421185728f57))) (q (q (w 0x209a46ec3870712 0x5aa14fc36f053e 0x1e4049436f81ea 0x24e38785b880f3) (w 0x204598804d013d 0x1c3e0d680088b73 0x5ba4b8c4070fa9 0xccc6194b118112)) (q (w 0x22642d488ac98eb 0x22542d488a29133 0x35866b085a49bbf 0xa7c1b68aa51c39) (w 0x22c67c429f9b3e 0x21ec62e886c86db 0x63a6fdc88f1b3f 0x18dc43c4e1d8562)))) (q (q (q (w 0x19d45d84e2190ea 0x17fc1f58a989763 0x2af62028abc9cdf 0x37623b1c3f90ec5) (w 0x23343344e89894e 0x3a5622d8484919b 0x2274dc3eb00e5 0xa7c42741338266)) (q (w 0x27343d9831e9d3b 0xc724e6c33f031a 0xa546ab4e9f8cfa 0x3a862ee86a29aaf) (w 0x3a8e2ee86571841 0x3762752c2070639 0x29526ecc4a70a26 0x98c6e84ea78a5a))) (q (q (w 0xd046e84ea98702 0x173a756c3811d57 0xa2c0c74eaf835e 0x116e22d865a9d63) (w 0x196e4558637114d 0x3ace40a85091109 0x1992391c9130e45 0x10e431549138b52)) (q (w 0x63c75889cc9d6b 0x1aa43538c2a9d6f 0x30ae13082328d53 0x3ae61a3828b0635) (w 0x3a7a75dcc7b0ac9 0x8046e84e9f852a 0x3afe61b873c9d7b 0x3322760c6790d3d))))) (q (q (q (q (w 0x195c7604cc9803a 0x18846aa86a09d87 0x12241d88a4a8c43 0x127462e4a4b890a) (w 0x389e7278e269d8b 0x19e47618c590cb1 0x4dc75c4c599462 0x3b1e0d5818e826f)) (q (w 0x3b0a5eec34917b9 0x3b2e62c8ec9841a 0x30ca766c00703dd 0x1ec461946db8db6) (w 0x2d343454c338d62 0x234c3af87af09be 0x95c65f4b4d91de 0x3b462a986ae9d9f))) (q (q (w 0x35825afc8d316bd 0x3b4e2c28beb035e 0xc7a76ac2810581 0x1e4a76bc6790692) (w 0xdda617c67d185e 0x19dc350494d929a 0x3b6e5ed82ce9db3 0x2f9276ec6790639)) (q (w 0xdc44184edf8b7a 0x29ec2bd4ee1853e 0x3b761a28edc9dc7 0x3b9600481b91c59) (w 0x3b9e0c881db0461 0x213a774c9b516c5 0x3842424eeb8502 0x3bbe15b818e9ddb)))) (q (q (q (w 0x1f12778c6bb0e81 0x3bce407817b02ee 0x57c0ac804d00e1 0x3bde35d88da9deb) (w 0x20f4683c29f1a0d 0x75635681d49df3 0x341a77dc1f10465 0x87c37a4efd8336)) (q (w 0x21040cd889a843f 0x2a8452584f29dff 0x2522550c5530872 0x1aaa4a4c3af076e) (w 0x2352780c29f0d66 0x118448148d5853e 0x3c1600e816a9e07 0x37ea783c5bd13bd))) (q (q (w 0x10a46814f098eae 0x190c38687a09a07 0xea143c2a5050e 0x225201dc3bb012e) (w 0x218a04bc3f50722 0x2252386ca3f116a 0x88c41e87a18336 0x22943928860947f)) (q (w 0x15d43478e089e17 0x1adc6444e098d5a 0x1b0435e88a89913 0x3c3e12e83809e1b) (w 0x3c4618e82c70461 0x3c4e1a081e71d3d 0x30aa78ac2e71b05 0x98c1c04f178112)))))) (q (q (q (q (q (w 0x27b60c689ec9e33 0x28a78dc1af0121 0x56a109c213041a 0x15440b64f1d89f2) (w 0x23407981669e3f 0x237e46f86649e43 0x2bc2791c50b0e75 0x10242e94337866e)) (q (w 0x94c12c818e8ba7 0x143c285873c95e3 0x2b6e2518ada9e4b 0x68a791c50f1e45) (w 0x38dc2e741a38022 0x4ac4bb4f278b3a 0x3ca60908ace92ef 0x54a795c08902d9))) (q (q (w 0x34446b041538106 0x3cbe72680089e5b 0x24798c12d14f9 0x3cd61168e429e67) (w 0x277a2ecc6f10bb1 0x1bd279bcdff040e 0x14a46f94c6d98da 0x3cee2bc8f398aea)) (q (w 0x59a79ec24f1a6d 0x110a79fc0f10256 0x1f427a0c63314a2 0x2d6c53d4f43880a) (w 0xea61d48cbe9e8b 0xf5c1d184551875 0x1a342b381510d16 0x61a22ac5130aca)))) (q (q (q (w 0x286c3ca4c3b9e46 0x3d1e1d7839a997f 0xe2a7a4cdf30af1 0x105420d8bf7163a) (w 0x324c22a4f4b9576 0x24c6498837c88ab 0x17743518bad1731 0x10262048ebe9927)) (q (w 0x234a75fc01f0781 0x140463f4f4d853e 0x1bf637e86ce9e9f 0x15d27a8c5c71659) (w 0x3d4e5e484bb8976 0x57a7aac0e102cd 0xa7c5104f5788c6 0x15dc25e8df29443))) (q (q (w 0x191c3504f598aea 0x1c6c5104f5b8cea 0x17ec3524f5d8e4e 0x1b645104f5f8aee) (w 0x3d8e36e82f69ec3 0x18144e783e70715 0x7660ec86089ecb 0x15da7b3c193057d)) (q (w 0x3da61378b211eca 0x3327b5c51b14b1 0x7740ef81990326 0x3dbe25185629edb) (w 0x3dc648880750445 0x1e3a7b9c24118f1 0x296449a478f853e 0x3dde52c85789eeb))))) (q (q (q (q (w 0x15dc2bc852d14b1 0x3dee2ed838a9ef3 0x15da7bec0c90535 0x117c7b24f7f883a) (w 0x3e0e4a185749f03 0x59a7c2c66f0ae9 0x3c8c64d4d7f9afe 0x181c2ef8bee9f0f)) (q (w 0x10547034bef8c0a 0x1a7a7c4cbef1c0f 0x359a7c5c2b70566 0x2c226b3c605175a) (w 0xa345d84b0983ae 0x3e3620d8a289763 0x3e3e2df841b0c0d 0x3e460af84690cb1))) (q (q (w 0x2e6a7c9caf10469 0x9145e54b9b9f1a 0x2c847b285789f1b 0x10be3a7842e9ecb) (w 0x250a3a7ca590ae9 0x2ccc4214f958832 0x1cfc42d4f9790d2 0x8241b24f9990d2)) (q (w 0x3e7624a88a29f37 0x2212144c70b0511 0x2282385c8b109fe 0x7a45e24f9f9cba) (w 0x3e862028566978b 0xc827d1c2951141 0x3e9e1088fa5840e 0x20fa7d4c46f0c29)))) (q (q (q (w 0x209a7d5c18f0b92 0x1d40c8821b046a 0x2c4144421b8472 0x3eb65b588268513) (w 0x1e22125c24b06f9 0x8e471d4faf884e 0xcf6391833c9f63 0x1152390c3910e41)) (q (w 0x1bbc4b3892d0e62 0xcec56e88ef0dea 0x1bbe490882688ab 0x21fa391c5551011) (w 0x8246ff4fb38aaa 0x99c7c44fb58422 0x159424a87de9f6f 0x39a462a4fa19f42))) (q (q (w 0x399c62a4fb9902a 0x3e847dc85131162 0x3e8620287d898ab 0x1aa27dcc4050fad) (w 0x1bca354c51318f6 0x1acc44646f38d5a 0x2d7e27f8b5e98f7 0x3eee2e4826d0c0d)) (q (w 0x3ef60f182530465 0x1f4a7dfc0eb0fe9 0x26f44134fc1880a 0x1fac1b587e49f87) (w 0x3f16122837a8fcb 0x2cfa7e3c6471141 0x3b3414e4fc98c8e 0x191c54f818e9d9b)))))))) (q (q (q (q (q (q (q (w 0x3f3647385f49f97 0x2e641c585db0d45 0x1e460cd87909f9f 0x24b43338a190ac9) (w 0x3f46395872f1182 0x3a96356834d1d49 0x1ab40c6820713b1 0x1ab41a68fa493b3)) (q (w 0x3f4e1488d829f4b 0x7bc00382e70539 0x3f567d286ad0642 0x1ab4750c34d1d41) (w 0x101460b89d69faf 0x305e44287d3092a 0x1ab446b8a191555 0x302e2d38c0a9fb3))) (q (q (w 0x10c27edc26d0ad2 0x91457c443180b6 0xa547d28ec295f3 0x3e96356831f031e) (w 0x3f7642e836b1045 0x20844158c111049 0x1f8427f87d29057 0x3e9e3568fa69823)) (q (w 0x22aa7efc3e10841 0x24c27f0c8110676 0x24c64138fa10e1a 0x3f8e1fd873b1935) (w 0x3f9630284150a6d 0x1436288850d0e79 0x17747eb84651fc9 0x144613386ad1842)))) (q (q (q (w 0x362a7ebc3fb1281 0x2cc3624fe59d4a 0x1f41f784e109b6 0xcb445240b380fe) (w 0x3fa6361888a9fcf 0x88a7f5c32b101d 0xc9c1258221001a 0x236c37187310e0e)) (q (w 0x90c47786f506f6 0x66c3828d34801b 0x1b8e2468ae28497 0x1f62382c2e7031d) (w 0x9dc46a4ae38486 0x3fbe27d89409fdb 0x2dda7f8c34b1b15 0xf5e344868b07ae))) (q (q (w 0x63a5bbcea5031d 0x2725bbcb7713b2 0x79c10080090066 0xd2c03583211972) (w 0xf442704ea58d5a 0x13f456e87411336 0x3fce0d9800887a3 0x3f82601c6ad1805)) (q (w 0x3c927f0c37911d6 0xc9410a4337866e 0x3fd606d838a9e4b 0xd7435685331a4d) (w 0x1ab47e8837c9fef 0x324c2884fd18d86 0x3dec5cd45118d5a 0x324a5cdc6ad1f1e))))) (q (q (q (q (w 0x286426f4f7b86ba 0x3fe635684290c2a 0x3f127fdc1dd0199 0x170c5cc4fc58d82) (w 0x2c1e0eb8b069ffb 0x11527ffc28111a9 0x484097880902fa 0xdda22ac8870d86)) (q (w 0x1cc432080ed184a 0x309637a88d715d2 0x22f6361817d1179 0xc84800c12f101d) (w 0x3a946c1500383b6 0x4bc18f82e7053a 0x37c435687d9101e 0x158a752c36b117a))) (q (q (w 0x10ac1f78e610926 0x10ae27f84df159e 0x229403a807b1d49 0x14d41f0809e959f) (w 0x5540ad80db022e 0x59c079800900c2 0x200c2158f3f0242 0x22f43e6875f125a)) (q (w 0x215c03f807b11de 0xdac3618acf10e2 0x1d47d984d5104e 0x9dc0708ae8959f) (w 0x4bc730c31f02ce 0x1b0c3568e609d4b 0xdac45e900106d6 0x205a730c075107a)))) (q (q (q (w 0x210c5a3817d1d4a 0xdac36186ad1cc2 0x3d9c6124e6180ea 0x1c64320842b0512) (w 0x235c554875f125a 0x1fc24a88ef0dea 0x20c442b885500fa 0x1b0c5678e6110e2)) (q (w 0xa267d9882706d6 0xfec1f78abf09b9 0x13762b285670926 0x22f438390030441) (w 0xdac36186ad0dea 0x22941448827159f 0x5f47e84289909e 0x2fdc20f8672984b))) (q (q (w 0x35bc7e985e10426 0x84e6f886471b82 0x276a20fc555106d 0x6143e34e618d5a) (w 0x84c4988ea582fa 0x3f4c6108fa7025e 0x1b0c3568df11ade 0x3704323882706d6)) (q (w 0x3f4a109cf5b09f2 0x84c0b1831f1f4e 0x1372109c6ad1b82 0x1b0c407817d0a02) (w 0xa7226ec121025e 0x137418f8fd51c02 0x1d46f8807d00fe 0x23bc496875f0d5a)))))) (q (q (q (q (q (w 0x398226ec36b0d86 0x1374438493185ce 0x1b0c37a87070442 0x84c49881db06d6) (w 0x3092109c8271f66 0x21c4451880f092a 0x24c61b5812f09bb 0x1c5c04f892d1879)) (q (w 0x1f64160811709f2 0x1254027815502b6 0x228c00484dd00f6 0x59c07080f310e2) (w 0x45e1b586c300ea 0x88408b80751be1 0xc84383827703b6 0x1ab449886f5063e))) (q (q (w 0x2ab208bc36b0d86 0x205445685010852 0x84c08b44dd90ee 0xa24427883d104e) (w 0x84e09d8ff2822f 0x1c8c40b842b159d 0x1d7c005837d02fa 0x1bd439888ef125a)) (q (w 0x4bc090836b0d86 0xa2609d813f0012 0x1ab4190898b02cd 0x201c45e88788857) (w 0x1c1c215812f0512 0x3d41b586c30dea 0x13e47f286a28513 0x1ab47fc84df04ee)))) (q (q (q (w 0x3fcc2c148bd8852 0xc7c379813b1e82 0x155435682951502 0x12540be8fd88de7) (w 0x24c636188851012 0x1d7c49888bd1141 0x1b0c3de879911de 0x10ac090812f10e2)) (q (w 0xdac36186f50e0e 0xb842aa80f50de6 0x45c42788270512 0x15745ec86a0822f) (w 0x3dba144c6ad09f2 0x155c08b442b87fe 0x19a46058562822f 0x3f6449687a50512))) (q (q (w 0x227a498c8ef11a6 0x2c9c2c8498b848a 0x66c1c8818f040e 0x1ab422a887d0642) (w 0xdac355877f0aaa 0x2b4c3a044558d86 0x181c30083f90ba2 0x1b0c46987af0472)) (q (w 0x2b3e0cd8e6c8b23 0x2f662d38ad3912a 0x32ec22a84ff0b22 0x1dfc71d865f0b06) (w 0xdac11c860b0d56 0x90c3ec8f4b0d86 0xc7222ac8a50472 0x18044ef820713b2))))) (q (q (q (q (w 0x161476f8bd90d5a 0x1aac3bf8e3b08aa 0x20f41b582390d86 0x1c1222ac98b10e2) (w 0x27663ec82ef0a22 0x91411c8455113e 0x213c41385550486 0x28dc2c84455822e)) (q (w 0x28de45184ff092a 0x234c3d2887f114a 0xe3c0574bd98d86 0x164439b8c259e46) (w 0x190431f85a71936 0x221424a88d70cd2 0x1e944778757110e 0x30f6361836b11a6))) (q (q (w 0x35be36184950cd1 0xdac2aa8bd91315 0x4bc7d34e0190e2 0x18d44088ec11462) (w 0x12547ec866702fa 0x234c3d288a910e6 0x12544984e618d86 0x47a791c6c31cdb)) (q (w 0x228a7a5c45f08ce 0x21027b7c36b1e46 0x1b0c11c89631262 0x3dbc438493186d6) (w 0x91411c836b1cc2 0x16424b1c8271c02 0x215c6b784ff0b4e 0x21544698f230f4a)))) (q (q (q (w 0x258c43888511092 0x8e41b586c308aa 0x15544138117048a 0x258e148831e88ab) (w 0x158a700c4ff0b21 0x190431f842b1fc6 0x125447788d7125a 0x22a4439888109fe)) (q (w 0x9141b586c31156 0x12545548c3c9cc3 0xdac443886b110a 0x2b3c6b7889a987b) (w 0x3f4604281669f4f 0x12545544fd381e6 0x3f564438883110a 0x1b0c46987a5146d))) (q (q (w 0xb844388fd5114a 0x28de07a85550de6 0x234c70084951995 0x212442b82e110aa) (w 0xdac3618a3710e2 0x45c22a898b0aaa 0x39b44424a37904e 0x22b2665c2390d86)) (q (w 0xdac36182391cda 0xa2c75181ee9cdb 0x48418f832115ae 0x332c3ec8e6d117a) (w 0x90c11c86ad13b2 0x1e64477875f01ea 0xdac36185550f7a 0x1f442888d8a917b))))))) (q (q (q (q (q (q (w 0x8e437988bd0aaa 0x262c42780f50486 0x209c08b8455146e 0x100c44f41178aae) (w 0x1bd4398837688ab 0x1bce1b586c30a23 0x22dc0ab48bd864a 0x28de45e882693b3)) (q (w 0x2032665c8271316 0x20044038e6d959e 0x2d942d3817d1fb3 0xd2c10886011bfe) (w 0xdac355877f064a 0x38ec0c74fe38d86 0x3f8e11c8fe3068e 0x5f42d385bd1fb1))) (q (q (w 0x3f8c6ea8b650b22 0xdac36186ab0efe 0x380a7ecc555064a 0x375440b860502fa) (w 0x380e361834b0422 0x2d927f1c3471b05 0x3f8c40b8fe582fa 0xdac3618fd91c06)) (q (w 0x28dc11c8555064a 0x17d2665cccb104e 0x22f2701c4930126 0x201a7ecc5551cc2) (w 0x158c7f1c815092a 0x18141fc874102fa 0x23bc496834b0422 0x75c0c74ff38d86)))) (q (q (q (w 0x5f47f1834703af 0x18141fc87410ac6 0x1a347f98e010ba2 0x23bc469892d0f5e) (w 0xdac3618c3d09fe 0x22f44528239064a 0x45c4138ccb1fb2 0x22a261ec84f0aaa)) (q (w 0x3f6c6b74ccb83f2 0x22145ee8c17092a 0x24b42aa836b0d86 0xde4395872f1182) (w 0xdac361872302fa 0x35ba60bc34f064a 0x24b43d285631816 0x125436188ef11a6))) (q (q (w 0x2940258e9a9fb3 0x1d9a74dc605014e 0x203c0be85011f3a 0xd3c1b586c3182e) (w 0x1b5c74d4767864a 0x14041bc80370e5e 0x201c0c787d102fa 0x360c2aa876710d6)) (q (w 0x28dc11c82431316 0x1b0c1a4834f069a 0x213c192882706d6 0x1b5e2ab8c3d022e) (w 0x1254573476785c2 0x22ac43988a902fa 0x9141b586c31022 0x2b9c7f98d8a95cf))))) (q (q (q (q (w 0x15541b58ff11baa 0x209c3b388bd0472 0x362a573c6d7022e 0x1b5c08b8ae7069a) (w 0x181411c837695cf 0x2e542b1885107f2 0x17441708855092a 0x24b439887af0d1a)) (q (w 0x13fc47786f511a6 0x2124192836b0d86 0xb746044c178aaa 0x36840be8aaa987b) (w 0x21243618c091006 0x1d9c42a849505ba 0x21c42aa8c1710ae 0x45c413836b15ce))) (q (q (w 0x25ca08bc5570dae 0x4b456b46d78366 0x2b9e06d815e8ecf 0x1b0c37a87311e15) (w 0x3026413811706d6 0x1f84733807b0019 0x1f840c2836b0d86 0x47c0198008801b)) (q (w 0x5540b0812d0256 0x12fe7c484bf01b6 0xbbc0c7806b04ce 0xffc46d4c1785ce) (w 0x2b3c3eb4d838926 0x1f4c70085a70b7a 0x1b0c1b586ab0efe 0x3546504e9b8486)))) (q (q (q (w 0xa040aa88a701b6 0x31b4513812104ee 0x1ab4035821503b6 0x18d42e8818f065a) (w 0x220427f8b5f0d1a 0x1b0c46987af0fb6 0x1ac25f4ca1865a 0x328474d818f097f)) (q (w 0x8e42aa82e705de 0x21c46048243048a 0x3286413836b022e 0x22ac00684bf1e29) (w 0x8e408b810f1942 0x32864138c09048a 0x380425f82e71f55 0x107c421883f0f96))) (q (q (w 0x8e412282431942 0x12fe413836b1812 0xdac288c9bf0a21 0x169c7364c098d86) (w 0x200440885911bfe 0x1a345b285d102fa 0x1aac3bf88d30f5e 0x91411c86c306d6)) (q (w 0x39b60be83789943 0x1cc46048ca1102e 0x12fc4df8dd50dea 0x21c4413836b0d86) (w 0x322225fc1170aaa 0x13f47f74c0986d6 0x32265ca85b30b62 0x3e5c364819b16f1)))))) (q (q (q (q (q (w 0x8825bcc8431ece 0xc0417f84e107de 0x1d7c215856316f2 0x1c6438388ef125a) (w 0x3fd2180cc890dea 0x99c60a815f1f1e 0x10a430b43ef80d6 0x26c73746178502)) (q (w 0x9b40c780d902be 0x1ea444e83ef13be 0xc0427c84fd09f6 0xca41938c891156) (w 0x12546b783770b4e 0x3024443800d1162 0x1e9437a8731021e 0x21c42aa84bf11a6))) (q (q (w 0x209c1b586c3022e 0x39842aa8bd8801b 0x155425f800d0137 0x36413836b10e2) (w 0x26fc04dc09b0de5 0x209c1b584bf001a 0x362aa811710e2 0x395a180c6351a05)) (q (w 0x3b521f7c6c302fa 0x18d444182811f52 0x28942e8869f1b82 0x1bd438c86ad15f2) (w 0x1ef43cc88d30f1a 0x1b8a25fc36b0d86 0x1b4455587411b06 0x61460b87d28dc7)))) (q (q (q (w 0x1cc425f888106fa 0x15541b586c30dea 0x87c17f82be897f 0x2892379c6f50e32) (w 0x1b0c35684031c06 0x10c02f4af986d6 0x175c1e183d909c2 0x1584249848d0e7a)) (q (w 0x109c18184de8087 0xffc059873d0442 0x10c02fc56307f6 0x1bc436886df0f0e) (w 0x66c0c98af90d9e 0x1a0c1be81850de6 0x24b43af8add0cbe 0x1bd4383873111de))) (q (q (w 0xfbc36188d30f1a 0xf66193832906d6 0x23bc3af804315b9 0x1b4436f878700be) (w 0x24b43af86cf0de2 0x64c37a870711de 0x10e1be86f3030a 0x228202fc3d9097d)) (q (w 0x3d6c35086351a06 0x12fc02f85d789f2 0x1b0c3de87990d5a 0x1bd4398837706d6) (w 0x204a02fc36b0d86 0x1ab47ad86a10602 0x13e41ec83768603 0x1cc402f87230602))))) (q (q (q (q (w 0x1b0c3de87990dea 0x45c41e836b07de 0xdd4371405f904e 0x8ec1b586c3064e) (w 0x19447c44301847e 0xbbc173818f1842 0x155435687d31102 0xc1c10c8d0687b3)) (q (w 0x324c78a44bf8502 0x203a36fc89f0d5a 0x1cc418086df1cda 0xdac11c82450dea) (w 0x1e6435685d70d86 0x91412183d90f7a 0x20f4361836b0472 0x21c408b882700be))) (q (q (w 0x3e74512405f801a 0x2dea1ecc36b0d5a 0xc9c0cd81930856 0xddc37982890652) (w 0x24b44428d6f168e 0x1e9437a873111de 0xa26361836b11a6 0x1b0c37a87310085)) (q (w 0xc9c194836b07de 0x228c24a86668087 0x1b0c35686a10c6a 0x13e4021837687df) (w 0x1a0c46987a507de 0x1b0c1b586f50e62 0x10e41e83d90512 0xa264428f231101)))) (q (q (q (w 0x2e6c1cf85bb1f4d 0x1b242988b990f02 0x16ee45487df102a 0x1cec2db84271799) (w 0x326c36483fb0f02 0x12546b7842b0ac6 0x23bc49687570b76 0x1aac3bf88d30f4a)) (q (w 0x91411c86c306d6 0x13e411f82430476 0x16dc13c8d0a8b6f 0x13e4180837902fa) (w 0x1c64398828907de 0x234c3d286f50db2 0x91411c86c306d6 0xa24498883e8513))) (q (q (w 0x3402f8043048a 0x45c43888270aaa 0xdda021c2e1001b 0x1b0c37a87311fce) (w 0x13ec39e405f86d6 0x1b441808d8309fa 0xc9c1ba832d110e 0x8fc11d836b0d86)) (q (w 0x16443a58c248513 0x18fc2d386cf030e 0x182c46b86690c82 0x22147ea8881092a) (w 0x234c3d288ef0eae 0x3ca40aa43018d86 0x1e2406d806b0786 0x5f424988151b16)))))))))) (q (q (q (q (q (q (w 0x2fcc3a085630716 0x18145d683f9082a 0x24b43af87df1152 0x174427f86c311de) (w 0x18fc7eb856281b7 0x36c24a842b0c82 0xc0427f8b5f0d1a 0x234c3d788ef125a)) (q (w 0xa2445282390d86 0x91411d8243047e 0xdac021855500be 0x3408b8871104e) (w 0x308431a86668087 0x1ab445184951b16 0x1b0c1b588d30f4a 0x3dba02fc3d9113e))) (q (q (w 0xb8402f898b0472 0x21c4413800d0086 0x229427f887e801b 0xd8410781568087) (w 0x169c2de8ad280bf 0x20f4452887f1c02 0x1b0c1b586ab0efe 0x21c445e898b0aaa)) (q (w 0x26a06dc2e1104e 0x36c2aa836b064a 0x26e0068871104e 0x11ca06dc6c31fc9) (w 0x3c52144c3f109ae 0x2b4c41e43018422 0x227c3008dff0b4e 0x1aac3bf82390602)))) (q (q (q (w 0xb84361824506d6 0xc064138871146e 0x169c1b0cd6f1145 0x234c3d282390c02) (w 0x242a1ecc6c306d6 0xfbe315862d0192 0xe3414444158d5a 0x228420a85830b46)) (q (w 0xd6c0c781c9097e 0x36c5b2855f101e 0xd8424a8fd90b4e 0x84434b883d1146) (w 0x1d2419282fd07b2 0x1b6438c88ef0eae 0xdac46987a50dea 0x227c43f82390d86))) (q (q (w 0x3df43164289848a 0x203a1b0c6ad0c56 0xa2419280db187a 0x209c438855506d6) (w 0x45c006809b0602 0x155c413800d117a 0x26e09486cc801b 0x26a006c00d1115)) (q (w 0x34430409b824e 0x2ac472283f0801b 0x124c24680ef01da 0x1d2421487c108f2) (w 0x36e477875f0eae 0x201208bc1911ad1 0x176c59542898a02 0xf6610886008603))))) (q (q (q (q (w 0x316225fc55710e1 0x22522c8c34516da 0x213c41e85b79dfa 0x16ee3de86d31142) (w 0x1ab41a28b771d85 0x1b261ab8ea28baf 0x175c2dd89ab031e 0x1ab417682e905c6)) (q (w 0x36a2ddc827001a 0x20f47d984bf0722 0x36e44588a1112a 0x222c2ebc6b51149) (w 0xe0206dc5bb01b6 0xd64174869f188e 0x3d3c31a880f05c6 0x155c43884291a06))) (q (q (w 0x1e6441e884f0d5a 0x3ecc56e899b0f7a 0x3bc36645bb801a 0xf14093877715d2) (w 0x185c55784df0afe 0x266c3de87990852 0xe02367c28115ba 0x1b3c25f46df9776)) (q (w 0x213c41e88a50086 0x16ec06d858709aa 0x3b244a340db9f66 0x1ab41c082ed05c6) (w 0x16ee06d800d068a 0x30cc0c782eb1145 0x2294192833f0682 0xc8410089468d9f)))) (q (q (q (w 0x10a426f81210702 0x1b3c356855710e2 0x229456e899b09fe 0x3406d85bb1f66) (w 0x228a06dc88b1142 0x16ee452889f1dd2 0x1afc367c6bb0d6a 0x36e445800d01b6)) (q (w 0x26da371cb4b0701 0x235a378c2e905c6 0x396c3ec46f3892a 0x244c451474b912a) (w 0x63a3c0c895113e 0x3e742b14787928a 0x98c27c8fa1117b 0x24dc0c78381128a))) (q (q (w 0x234c3b282e905c6 0x1ab42ab887105da 0x24dc65a4913801a 0x1aec2dd493185d2) (w 0x1a0c00689130d7e 0x227c12387d89227 0xab415d862c936f 0x5ec3ec4a378d5a)) (q (w 0x234c3b288bc95a7 0x155c2aa887113aa 0x84430283f9117b 0x63c132838106aa) (w 0x3417682e905c6 0x175e48985d71226 0x14003808f1e7d 0x2d96176800c95f3)))))) (q (q (q (q (w 0x2dde35f86b51155 0xb8c1c082e90ed9 0x110c22c8ae696f3 0x2b9e356829b0c5e) (w 0x240c234846502bd 0x98c1058af915ce 0xb8c2aa876d031e 0x160a573c2e916f2)) (q (w 0x10540da839b0b46 0x18d42d380850072 0x1bcc33480a3014e 0x1e941c08795041e) (w 0x314c174849511a6 0x228c1fc8fa105d2 0x36c0068ae7117a 0x175c5bb8b6510e2))) (q (q (w 0x63a01cc5571226 0x3e7443840db85d2 0x4bc4ea8563082b 0x98c1008fa10642) (w 0x234c3b289470682 0x155c2aa8b8305da 0xe40068b770d5a 0xb6444589130bae)) (q (w 0x3404428400d801a 0x3640c800c8073 0x6342ebc64f1bd1 0xd0478c48bd8d5a) (w 0x2b9e20788da9227 0x3c642ee82651425 0x284e0c783591fee 0x1f1257cc4a710a9)))) (w 0x159c20287df094e 0xb658aca 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(6,1008928923755683934),(17,12550848575),(20,891813343278465159),(22,693273021171880193123770572810),(24,1008923428546740368),(28,8855274904080005603375),(29,941344690694856838),(31,109961364504713),(33,138553095626845),(35,826972359320187247040204963910),(44,9224385467731911786700),(47,5111711971772919562686222809907348),(60,82209907429036952849022983),(72,130303873360038),(73,36271648864101102147436584),(75,12323460920835161325582),(77,1824007880823758854),(87,6937420966373282454330931436748870),(89,963221926115824786351459786767),(92,121508115734677),(102,17833685210871661313736710),(109,106114953085081),(124,824256600088977543),(125,8191322754810400415879),(139,127008760193063),(153,842259452384067718),(154,8966117539901095518355),(155,6899906541816393212043),(169,842269899086766219),(195,222104838832168),(202,31131758528153741401669642),(209,10847144907794660253719),(229,109962371203209),(234,1130522268155568263),(235,15637840044),(236,72846488431829688402452620),(252,1585329197751697440),(265,8523238035800653521034),(269,3288653839),(271,38689094494803559316799526),(276,869298093920968847),(293,2089320948200596040081642684276750),(314,8855301946026721869968),(323,36272091640008663909163026),(324,7084252339178893434944),(335,516155),(340,15385107008019447037972),(348,67103500510853794400239756),(378,136352328237208),(380,136351657074840),(384,9335174030110903369933),(390,38689094494809606832078874),(391,1761343),(392,1099011912359174291),(411,37782510950181813489213480),(414,37478951172067865624117276),(432,73753441132048326315131060),(435,8043428987816261165072),(438,122060488958091),(439,122058072866969),(445,38689094508322055652769824),(449,186372858675272),(458,9187519002281500024982),(468,69822329064270008021229734),(470,127243279833567804797796360),(473,8597218688323234226386),(480,1049465169229701254),(483,8523395679382683443335),(484,8302021236950171861131),(488,316941969976580760890507526170),(491,7707632599820903830486333428211784),(492,1085495066230128813),(493,119311240405195),(495,1135039612819472587),(503,9224471048769685110966),(510,1657393389933232205),(516,279803768429039432424491483185),(522,136353803935833),(527,122607761047606),(533,106390195037559124554121289),(534,916177787583101432530488442964),(535,15053056621789152174098),(536,15906463915),(554,16106922065),(557,1135041812513841332),(598,119311441690777),(605,1121520017173348565),(607,1826902),(614,1117015867454570648),(616,1126021965251305626),(622,337600321473265380624591343253038739996698),(631,619043167846122103570580537546),(646,1837521980522823709),(648,623968932629586486059879325744),(651,37480131907821365445066780),(656,139103053766856),(668,1135030266232520860),(669,2596428235151942711924780267995153),(712,626472622208311955327712370860),(731,11438017216840095686703),(732,1013424275099574408),(733,106111194562672),(738,136904701657257),(742,2535600816706162270677567868739601),(743,9150666051479267508390),(745,111225898334040836526579789),(746,37783396483989687744757812),(747,76473782557168813540286636),(748,4132561606655254822952),(760,111225640025577860217970735),(763,1085466478122492072),(765,15906513073),(769,7707912406611942490279523723739196),(776,27112816739),(777,999917324843294791),(779,111829881506892948957519927),(784,626473226892803381103231918235),(810,1139545409590984885),(811,75567014414489848808702132),(813,9298249016208954138736),(841,16309272795),(852,2535600816706752579998725724938257),(853,233105055793214),(866,213856219643910),(867,100615448510598),(868,626473226892803397596241887405),(869,34456525915544702910005266),(870,222652312666118),(871,106111530041441),(872,224853617901608),(873,3449143),(874,3023169),(875,1040434330542071963),(876,3547451),(877,13688047119174080364604),(878,12483682473),(879,106115490021521),(881,1085473625686311080),(884,3514649),(885,3547417),(887,842267148361449518),(888,139104395731097),(889,38690090862204860699959358),(890,237503102304318),(891,213310893555784),(892,3187043),(893,102814740201606),(894,162181455118376),(895,3350823),(896,164378196393990),(897,166584602312766),(898,136900741759129),(899,3547439),(900,2048225),(901,9298276025712023183453),(902,8855301942176215605295),(903,824254950284607626),(904,3383607),(906,37783211921949166332772384),(908,3547447),(909,3383611),(910,3416379),(911,2842939),(912,13208332681419566800943),(913,122606016217116),(914,1441220604597854256),(918,1139548159443116093),(920,3547457),(921,3285347),(922,3210111812980367835146),(923,3318099),(924,220457719136328),(925,222656742391880),(926,224306009833544),(927,4612122917624927993888),(928,38689205319407381120532512),(929,284754017687187866719820660761),(930,3383631),(931,3481935),(932,3514703),(933,12323460948323623165999),(934,1824024375511933004),(935,1121520017173348556),(936,3383639),(938,21269980649851854681295169527417667606),(939,3514711),(941,3383643),(942,27112915043),(943,3514715),(944,2596457949339663019897467078934560),(945,76171477306276165669421137),(947,86321730297995),(950,869298644012302493),(951,94905288935628472513347613),(953,102266595106962),(954,8486502191785355837590),(957,123706803404945),(958,3449191),(959,3481959),(960,13873068568094002118772),(962,127008761258150),(963,9335178522163108282536),(964,4132561611054912176172),(965,96718788228421268220936221),(967,2213875031463086571546),(968,316943783365179566349508534286),(969,9224471048769685119159),(970,1135011022429847708),(971,3416435),(972,3449203),(976,126447528566823),(977,1085489020191482032),(979,37783396492987540009639996),(980,36573880323514957748928556),(981,1990875),(982,7896026202252887867535),(984,209465555796030),(985,95669055742107),(987,38689205319407381657550910),(988,316941969976585270538657120270),(989,38690238436163497690366014),(990,230906032537662),(991,1035943925054292115),(992,38689869442725882091987006),(993,1126015917870137491),(996,614090803521236669991086063662),(1006,9298248963432396005392),(1010,864786796167815192),(1036,1253439),(1037,105565599940671),(1038,837765749099610250),(1045,846824135369770947384649113646),(1046,869293695941542045),(1047,9297816617319285096494),(1050,1004402780179947574),(1100,9150675058121249792105),(1113,8264925050529462878257),(1114,864786795631353905),(1115,14832836817),(1116,9150621011627119288416),(1117,9150621011629736509529),(1118,9335147007962846298293),(1119,9150666047626010296409),(1120,3449209),(1121,3088705),(1122,316949224343213728106862215200),(1123,1040432131049119914),(1124,137451504312490),(1125,1085494518957400233),(1126,316949223900460361085373579296),(1127,299615645461932319830211559449),(1128,316949224343182218854134317088),(1129,227057741840446),(1130,4722789854223926706202),(1131,4722911482202540408894),(1132,194072393007166),(1133,38689205319405182097276960),(1134,72543851211628798608564368),(1135,4722911482203211546686),(1136,1117024664621293736),(1137,9150666051479267909830),(1138,111610229284998),(1139,202868486029374),(1140,91277699689437103546294314),(1141,96718788444595699803611168),(1142,8855419025868775497821),(1143,235304079048766),(1144,8855139778499468304443),(1145,106389641527148872540037137),(1146,74961998034795331998515350),(1147,102266795728959),(1148,15200693613227263000608),(1149,1094477525801844870),(1150,118209782169742),(1151,136355079839911),(1152,176480206962750),(1153,138555110105300),(1154,1094495120404332698),(1155,999917328803635350),(1156,126457864577158),(1157,102266796662930),(1158,1139548161054187691),(1159,2629947),(1160,15100723342),(1161,106115422855313),(1162,1126023616598876314),(1163,1044962122311065775),(1164,9335178538109382574258),(1165,106114416181401),(1166,619045284241096703514536198294),(1167,1013431975909335193),(1168,842269349062525062),(1169,75564800543959785588080774),(1170,14429659278),(1171,122060220350617),(1172,968384431072116872),(1173,96718788228420168709439520),(1174,3514721),(1175,2892097),(1176,139101174177937),(1177,184176788357182),(1178,1085491220154351817),(1179,139101174472872),(1180,316941969902793790644325449754),(1181,2596457949340327102683570799861789),(1182,86322065850502),(1183,10537361542),(1184,3099395317540793450536),(1185,139103322218696),(1186,1139548159443738797),(1187,12953419929),(1188,1094495120404390089),(1189,3481903),(1190,316932297389292595607324901390),(1191,120406926311558),(1192,14698111110),(1193,1445689568937787414),(1194,2810167),(1195,3449175),(1196,316949224343168704206558650393),(1197,106115489980589),(1198,139101174358189),(1199,1040432131183337622),(1200,16779010195),(1201,9224466514930870689946),(1202,2892119),(1203,3416445),(1204,1139542660073611445),(1205,106114953126063),(1206,102814740267142),(1207,999901931412504710),(1208,1008885488952279121),(1209,12550627462),(1210,122057535996043),(1211,122056328028307),(1212,122058341294227),(1213,106115557187752),(1214,56826413423925238221193362),(1215,2535541388330389482724588045860896),(1216,8191340775807120490643),(1217,9224371956382669422730),(1218,999895334879674507),(1219,999901933358727307),(1220,105565331505215),(1221,131945757810735),(1222,18136064257745605194104854),(1223,94018647244934),(1224,842273747645841542),(1225,16980361435),(1226,14698602643),(1227,120406926246022),(1228,1139543211977187537),(1229,3416411),(1230,34760417753075723381850138),(1231,34760011924706101771681818),(1232,136352327803005),(1233,9298280537558256320614),(1234,104576326571191325424279578),(1235,1139547611231748312),(1236,138555109933185),(1237,136355549806721),(1238,1139543210634641553),(1239,1085494517078286505),(1240,1139516820677845160),(1241,132504104698029),(1242,139104395731117),(1243,131951059410991),(1244,139104395731127),(1245,1044962120432017583),(1246,1040432130981970062),(1247,1134992872366907451),(1248,8486340029205837258813),(1249,138548934615101),(1250,13208413754460270542886),(1251,1085495067505434797),(1252,8191327264458348347539),(1253,9150670557827942449320),(1254,75564985011400523086446766),(1255,132505715417264),(1256,3481969),(1257,9150593984535890436142),(1258,1135030266030686301),(1259,96718788228421267415629841),(1260,8006828266634064593036),(1261,75566792796825545340256426),(1262,792727552393306248),(1263,1135039612819210412),(1264,1135039609061081257),(1265,1126033512673812693),(1266,76171477306276163790143656),(1267,1116998272919380136),(1268,136352328237229),(1269,864788446912544912),(1270,136352328163480),(1271,1855553423341846616),(1272,118207634555014),(1273,14429642890),(1274,137451504312474),(1275,14429937839),(1276,12081045676),(1277,842272098110193806),(1278,9224214307853307166858),(1279,1013431976446304467),(1280,146092642405521987571854491654),(1281,13872528070710057959509),(1282,1693419988130209817),(1283,12282159242),(1284,13651153631026661179442),(1285,837765749099577482),(1286,1835103),(1287,11437445230550092996630),(1288,619037725761175159315569762355),(1289,626470505924179954360468701341),(1290,14899568779),(1291,1117027414004408500),(1292,1139548157295632477),(1293,103915594293390),(1294,96218677321870),(1295,76473782579687914745856205),(1296,11585073225236054728730),(1297,96768432914478),(1298,626473224678613065227280302128),(1299,4612109392530448465962),(1300,1085497268072218825),(1301,11437765008664094498866),(1302,132506722107441),(1303,74961702850856957110714520),(1304,9335151511560124850348),(1305,9150283194377475915866),(1306,1085463729074913426),(1307,1094498969231794357),(1308,8006823787225169404044),(1309,9335178535359059861691),(1310,1080959577744744497),(1311,91282385702867629347561486),(1312,8486502191235264069775),(1313,8486502191235264069766),(1314,15101264077),(1315,1013431426891849943),(1316,122057267462283),(1317,8191349782456284315798),(1318,8191349782456284356758),(1319,13624746122),(1320,1126033512673747122),(1321,134704738697416),(1322,123709622509772),(1323,7084401006900703273116),(1324,136904298930380),(1325,121510196510920),(1326,9298280542513307254996),(1327,106115557032093),(1328,123709890977992),(1329,13872528070710125060121),(1330,9335178535360402260177),(1331,626471413319597518921848758476),(1332,76473782584190413452181704),(1333,9187577558973267247304),(1334,126455515504774),(1335,8486326530506415587462),(1336,1785951),(1337,12953493680),(1338,1080970025589129360),(1339,62871522186868501603516555),(1340,9150454358654328406168),(1341,132506252378321),(1342,122056126636171),(1343,8117436682278578323596),(1344,1094477526070509718),(1345,123709958062285),(1346,9150598492536249622680),(1347,15100698766),(1348,995413179554291858),(1349,9224466514380846350490),(1350,9224241334398806737050),(1351,1753183),(1352,123709958095049),(1353,76473782579687914410311897),(1354,138551351058529),(1355,119311374540934),(1356,1135039612819472588),(1357,123707608735891),(1358,1139544861244612796),(1359,136905573990569),(1360,9224466531975179747478),(1361,1094498968359362743),(1362,106115154452655),(1363,1013431976714674321),(1364,4612231017210527285310),(1365,38689205319407381657403424),(1366,38689094629935189986885658),(1367,4612122917624525439038),(1368,3357685765020355543046),(1369,9187491980683735875734),(1370,11806479192865823260701),(1371,138554371711148),(1372,2332717292293872877564855278870554),(1373,1121528813870252208),(1374,255044967790932796163932471313),(1375,27506272503542194532073478),(1376,123709622419609),(1377,7626978365443625745080110658600992),(1378,1135039612819579088),(1379,8523206506205483950226),(1380,16309272763),(1381,1139544862452711644),(1382,62871522110316104501043340),(1383,13208337187767973240879),(1384,109960827576454),(1385,79171347030045),(1386,14698127502),(1387,84672462856331),(1388,1544768760739938326),(1389,106390195037559124553965600),(1390,228707009282110),(1391,316950432568012044583183843357),(1392,1126003273486450845),(1393,79169199677487),(1394,6493943047711609700492),(1395,316946805790553200695659724817),(1396,4722789855323169898518),(1397,38689094607401247119392793),(1398,999917878962176135),(1399,29319919527920163474620441),(1400,98967926202513),(1401,999917874800918663),(1402,15975159621249294188566),(1403,8486502191785355919560),(1404,9150422783422915624985),(1405,75264635363109005894017224),(1406,1121520017039089872),(1407,1067476821644869837),(1408,37481017459623294560436276),(1409,13208413754460270772294),(1410,240188176162233725026115518486),(1411,15503999145),(1412,127008761110697),(1413,1044962122311319752),(1414,1121530463808970968),(1415,1139547611231781084),(1416,122057535963281),(1417,299616552193190518950048956448),(1418,891425031574052344718489616454),(1419,9187514500331140169928),(1420,9799082127),(1421,41543283761114278759935602358188392587),(1422,9187573055923462799573),(1423,1139544312227045589),(1424,123709958037712),(1425,9224241334399142174874),(1426,1126006022265520285),(1427,132506990280809),(1428,106393626163482031922282576),(1429,1121528814205984976),(1430,1085495068646342832),(1431,1504311683257597966),(1432,123705394077835),(1433,1396151622304153638),(1434,37782400143611082966302749),(1435,15200662088029871407136),(1436,999920074092609675),(1437,105565600006207),(1438,190773858123838),(1439,75566866831521262576779476),(1440,459421589025406982),(1441,1013431975707648145),(1442,95669055742095),(1443,4722789856972907085856),(1444,36574175471422335386771488),(1445,1085473625149415592),(1446,340322745831896290165468718608425895297050),(1447,1126034063569346611),(1448,127000640020519),(1449,981886983818403975),(1450,9298280541963484373200),(1451,9224371956933028634651),(1452,76473782304933148607332490),(1453,9187573055923462873301),(1454,15975456864323064266784),(1455,316950433269001833483510202428),(1456,136902151143596),(1457,16711688364),(1458,7140022244689367922009004334350368),(1459,517286693199637728055689100903967705489437),(1460,12618009843415447429145),(1461,792729753094414482),(1462,1085473625149415596),(1463,27506272508045244336586758),(1464,3357699280767241740306),(1465,106115154477228),(1466,6957492967278382196123699555844128),(1467,138554572284001),(1469,33853797224871843798024232),(1470,122055858200711),(1471,869293696008650897),(1472,1085473625753395357),(1474,132504104689837),(1475,76473782584188214428926152),(1476,9187564043226314358984),(1477,999917878961135639),(1478,316946806048744554688426672160),(1479,72542670444346252635504784),(1480,999917328870269063),(1481,103915929870504),(1482,508960090381549630),(1483,118761685926041),(1484,139103053611165),(1486,1666456664415027250),(1487,132503232192657),(1488,11806353092076257116185),(1489,86322065784966),(1490,4908912643605202259445476209877192),(1491,1085494518957662409),(1492,1666456664482406450),(1493,132504104698001),(1494,132506990485680),(1495,1085495067505336465),(1496,1139544311555612853),(1497,1504253958830006342),(1498,106115557154973),(1499,1135039612752502985),(1500,116009685147786),(1501,106114953126033),(1502,1139516821147566234),(1503,8523395679932774531207),(1504,75566792792319196128297106),(1505,1135012671428460607),(1506,9224218816400803995787),(1507,96718788498638895332155424),(1508,1085491220154384596),(1509,4612109392530448449568),(1511,97318457401499),(1512,132506252443863),(1513,8929224050653896777929),(1514,27506272508045244404129810),(1515,75566055071195378696274058),(1517,12684984487),(1518,139100906021032),(1519,435603471565315064417894016839432261845024),(1520,1040453574210543751),(1521,14899429391),(1522,8560329705972183711912),(1523,9335178535360469369037),(1524,8929061901822569136274),(1525,1089998115900416135),(1526,100953275899619970961358928),(1527,9187564032779745624237),(1528,136903762043084),(1530,1044962122311344342),(1531,136903761952921),(1532,76171514204273961841959128),(1533,9298280542513911234761),(1534,11806479192865622065184),(1535,9298280542512233455817),(1536,842273746773524627),(1537,8228090130622240235674),(1538,9335178530961013186717),(1539,136901480054956),(1541,132502963167313),(1542,225331384385906642157557702662),(1543,225331384385906641607801888774),(1544,9298140877039728304144),(1545,8892393620597372199057),(1548,9335178535360200933549),(1549,8117414166480538542228),(1550,9224466514930870706330),(1551,6494033123002691993736),(1552,9335178535360469106861),(1553,76473745663681218024734920),(1555,25390246441294180282368039),(1556,6936754980772325261457),(1557,1085463728873414798),(1558,9224218816399394660499),(1559,73450582312183786861117594),(1560,15237474527328661594194),(1561,37783396492988639789695036),(1562,8265136760399987286172),(1563,1842034374364004401),(1564,93696068076206600116166678),(1565,37782510950181812616658984),(1567,127006881923177),(1568,316941063208429071974319644701),(1569,8966117537701804040339),(1570,9224493566767822184658),(1572,9003105606938620518551),(1573,8966117537701803770003),(1574,1126033512942248149),(1575,130305081344173),(1576,1094477525197996179),(1578,58491143595821831534466739560715575328),(1579,1089990971155439762),(1580,626472622208523625060424384684),(1581,2596448044912654372142095438168096),(1582,12618090910408166268950),(1583,12618090910408166268998),(1584,75566829690313690879967366),(1585,122058072866963),(1586,16980361403),(1587,1139547610023706832),(1588,9335178534809304006837),(1589,9335178534810377748661),(1590,38689094494810157191872538),(1591,8892375600151817486536),(1592,9187582063123053093072),(1593,626473226929692370600772370637),(1594,114852565094406981989916701),(1595,122058072858766),(1596,37783396502006285545832488),(1597,1080987064529297504),(1598,76170628670473785845645468),(1599,104575551798932480008347677),(1600,7895990143215137570841),(1601,7707632599821088302430669345620008),(1602,80274080784518),(1603,9150404798711757217846),(1605,114852675792881974466011165),(1606,299610809426589934044477620249),(1607,851283145454321821),(1608,103916399558813),(1610,1747432393037717551),(1611,123709890822301),(1612,11806492703664504217632),(1613,1819489987075645487),(1614,9224223320000834125978),(1615,1126002723327918234),(1617,316941969865886788396133883930),(1618,1126033512673779925),(1619,792729752825897095),(1620,1085463729074946190),(1621,981904030141407378),(1622,8486322025257252274310),(1623,9335178535359059763379),(1624,122058341326990),(1625,123707608768654),(1627,106114483200145),(1628,1094478076094660755),(1629,1121529913046163637),(1630,999917878961684615),(1631,9298010295745513750670),(1632,9224218816400871252138),(1633,1085497266528559277),(1634,66498447057536491931697290),(1635,85221950218374),(1636,10403111055),(1637,106394622792077815088644128),(1638,9150670557827942441133),(1639,15975159617400802197518),(1640,9298023808193931911324),(1641,599230082440861471039386992786),(1642,118207634620554),(1643,98416425255046),(1644,75566829861463123251609746),(1645,130304208887976),(1646,837765749099683982),(1647,69521425968616430548181126),(1648,1094498968963571890),(1649,73450582456316567458594962),(1650,75566792792319196463841419),(1651,6863013050368560021639),(1652,1085495065357689003),(1653,8523413684433464967302),(1654,8043465016613079097377),(1655,122060220252295),(1656,999917324575293578),(1657,96718788228419618215272465),(1658,14429937811),(1659,1040450824424702118),(1660,122060488687755),(1661,599232499111764944048062873734),(1662,846779546430947482),(1663,16980533470),(1665,111829918476942290041921591),(1666,1878064824006098994),(1667,1396179110363324454),(1668,1049460773398061206),(1670,11142112670088899641361),(1671,599232499111764944048062873743),(1672,127008760782983),(1673,13872528072909484089448),(1674,8191349782456485200019),(1675,139102919409821),(1676,963870386017198219),(1677,17833574512392270791196678),(1678,1089992620221554834),(1679,8486511180284925698087),(1680,75566866745944070878543968),(1681,1121528813870399654),(1682,2048095),(1683,9335178522163913654445),(1684,130304812941480),(1685,63140926257734355373570601071201976372),(1686,1859699),(1687,127558851911719),(1688,9335174031210079281335),(1689,1121528814205796553),(1690,12322888963682485272590),(1691,13577380161131920097297),(1692,122058341326998),(1693,871548477895258300936769241117),(1694,6973707026161670078602),(1695,120409074057386),(1696,122057535963271),(1697,122057535987847),(1698,981886985562701887),(1699,14698094739),(1700,12215238719),(1701,2596433184796258281169247512297501),(1702,11745247375),(1703,842272098110234792),(1704,75564800543955386132217990),(1705,9224218816400871252141),(1706,133055739748507),(1707,76171551124784806201090231),(1708,6936818044360979538062),(1709,9150287705671201398812),(1710,316949224343182218854402818080),(1711,1126002723126616218),(1712,1040455773099180166),(1713,1035945574924869696),(1714,8191322758107928584327),(1715,9335178533710866120880),(1717,626473226671194738295756398762),(1718,995415378779332754),(1719,13872496536165609562177),(1720,122058072965267),(1721,10402971706),(1722,1089998668676251814),(1723,9335169526511208620205),(1724,98967926169768),(1725,9224214306203972616334),(1726,8191345281055143190682),(1727,84672462864529),(1728,1040455770549117063),(1730,11677474879),(1731,1008891537675518010),(1732,100616858042521),(1734,102815948431406),(1735,601703846640862854327546560650),(1736,118209245290631),(1737,9150566928848098377817),(1738,1130531065322496166),(1739,1914087023149891622),(1740,6420169582762187407393),(1741,6862891440531216744481),(1742,36574175471427285135073297),(1743,846818694760842776950768074774),(1744,8264979100320718872634),(1745,1035927981665935530),(1746,122060220375187),(1747,8191192134476543369358),(1748,73450730043779953600913542),(1749,12081045675),(1750,12885418039),(1751,12886392895),(1752,810745251451175057),(1753,851283145991192733),(1754,999917326521548935),(1755,118209245298823),(1756,9298172445126194438300),(1757,824256600088952967),(1758,106390194929471083826642961),(1759,12886327359),(1760,1139547611231781052),(1761,4908892834447809662251129562611855),(1762,12885418031),(1763,109411206029450),(1764,136902151078056),(1765,56826413423925238221193367),(1766,118210855911559),(1767,106115154411688),(1768,12953510060),(1769,53199082445646305766228104),(1770,1135026963334570077),(1771,133049296560245),(1772,309521584107469920158550827033),(1773,1126021965251305611),(1774,9224241334949502099610),(1775,136354877808745),(1776,1135028616763613340),(1777,3357699280217485934598),(1778,9187347846251589001358),(1779,8191196638075767971982),(1780,9335178535360401997996),(1781,792729753027223687),(1782,9335178504020361101482),(1783,122058341204102),(1784,102814606057614),(1785,123709286916241),(1786,58337570675922776699854991),(1787,1130507422869610665),(1788,132503232192687),(1789,846824135148410040490903928854),(1790,7121258458552978268304),(1791,1121528814205984944),(1794,8892344075504718643412),(1795,132505379938449),(1796,9261369030620590309532),(1797,9335178535359059763357),(1798,1117024664621359272),(1799,16108036313),(1800,1121524415823773900),(1801,9335151509361906786461),(1802,3579091724402445123609),(1803,9150422813659485626426),(1804,869298094256545960),(1805,869293695874433181),(1806,134702188298408),(1807,1117015863091470423),(1808,9298249001915302977622),(1809,1117015867252736089),(1810,131955691233424),(1811,7932924208295196156042),(1812,123155503587415),(1813,123159664853081),(1814,96768768655499),(1815,76473561182720885484126380),(1816,74962292998031483535220909),(1817,7464243684577268257338904820482096),(1818,1085491220154228889),(1819,128104850071694),(1820,968376736503939206),(1821,1135044011469701289),(1822,102816149790859),(1823,842272646456590478),(1824,1022416083205062823),(1825,102814404690054),(1827,75564800543955386132258950),(1828,1013431976379154636),(1829,1008925627905581208),(1830,122056059527303),(1831,968374537145409671),(1832,96718677800160054565314592),(1833,11806425149669825175584),(1834,1855549574514278488),(1836,131957301805227),(1837,12322888965331752443921),(1838,76171551124784806201032882),(1839,73146875099735434166681735),(1841,8523233527801570246794),(1842,67103426606783359226069127),(1843,1134986279256858705),(1844,702640713217220636),(1845,1067455378080784550),(1847,1135039612819472525),(1848,106115154444445),(1849,69521425955105635021537414),(1850,74962293209700666021634215),(1851,837766299459616934),(1852,16711606444),(1853,122058072891539),(1854,1094475325906272403),(1855,133602945056915),(1856,7084252339176946802713),(1857,792729752087707787),(1858,15100756118),(1859,106114684657835),(1860,36574286124867378768773145),(1861,279805582297415733728296304662),(1862,9298276032309361516649),(1863,999919525544738950),(1864,122056327938187),(1865,122057535963282),(1866,9039904513996642492566),(1867,999884339494928518),(1868,122055858208902),(1870,1523775),(1871,1094478076094898346),(1872,9335178533709792370861),(1873,626473226892803397595906343085),(1874,702640713217089569),(1875,1013431426757615773),(1876,106115490046097),(1877,106115557187767),(1878,106115422937264),(1879,74962256293718160435437736),(1880,842273747646120104),(1881,9150566931049000927325),(1882,9224471048769685381335),(1883,75564985011400522616635560),(1884,6899906541816393212058),(1885,21270183533375360128731592733323943968),(1886,106115154452651),(1887,1049465169229701263),(1888,1139544861982556347),(1889,626473226892803394847127330996),(1890,103367622207080622914215958),(1891,1040432131317530791),(1893,5132068674705845428602065605001393),(1894,73146727512274246242238635),(1895,1040437628540108969),(1896,16779010263),(1897,8929264580849573486767),(1898,11437499273745889943574),(1899,1139513522210095258),(1900,1139544860909068476),(1901,851280946833752214),(1902,1139516821147631786),(1903,75264524642109965081100456),(1904,102266795712559),(1905,1085491220020134100),(1906,69519950035413760782516358),(1907,96768767647783),(1908,139104932995265),(1909,102262299353139),(1910,999917878962176023),(1911,16443080872),(1912,36573585135081780064796704),(1913,702645114417979425),(1914,66498447197157976588845200),(1915,36573585135079581041541152),(1916,1396215947760984102),(1917,6862981525173181726858),(1918,11437499296285878313007),(1919,9150620988537844391975),(1920,1909594969065898043),(1921,138555110105305),(1922,122056126619783),(1923,9298280541963484004524),(1924,1062225701984066208323351543830),(1925,1441290432109043760),(1926,136355549028417),(1927,106115489980561),(1928,75564800543959785655361706),(1929,8965986917367544127627),(1930,16711516313),(1931,132502896590993),(1932,106115489964177),(1933,1067480117562171565),(1934,846763051944345693),(1935,15100756110),(1936,96217603448967),(1938,8707655931444491026493),(1939,74962256293718159898493070),(1941,122057535996049),(1942,1040455773099180175),(1943,999883239714857098),(1944,122056327962763),(1945,999885438738112646),(1946,6899870507521614725254),(1947,76171514199765414411894955),(1948,8302034751047857315985),(1949,1013431976445845649),(1950,13577380161131920236561),(1951,86321931640974),(1952,75566829861467523177136274),(1953,963849491604750417),(1954,9187573055923462873297),(1955,117661771554950),(1956,1013431976446296209),(1957,995412625906122888),(1958,227057741840443),(1959,104575662488404121520398365),(1960,9187564039926839845040),(1961,1121528813467713756),(1962,10335928343),(1963,8117544790661948219532),(1964,1013431976714248337),(1965,1139547611231649980),(1966,11843327642267988451354),(1967,76473561115165242275889329),(1968,15975398314778928013338),(1969,9150422830158267670680),(1970,8892344075504785686704),(1972,72846082666533005322363025),(1973,1121520017106231513),(1974,2176963526717933445159),(1976,91282201091311704176189478),(1977,309521584144435491191459815471),(1978,9187564039927510958281),(1979,1121520017173250252),(1980,1121520017173250205),(1981,9335178533706839466141),(1983,1085491220154384529),(1984,1085489020795486384),(1985,1139534415682797768),(1986,1121531012490969308),(1987,309514329703889416103032922159),(1989,139105000063157),(1990,37783101250491923128770592),(1991,1085494517279621265),(1992,614092315121215039346534752396),(1993,810744151335379086),(1994,1139534415615631505),(1996,623987673340987277690309951520),(1997,9298023808193999020188),(1998,136345952133207),(1999,76171551124775457265172594),(2000,9664471121),(2001,102816619585650),(2002,5132063715387909427436043535450266),(2006,792727003308638254),(2007,277331515386208960439967612972),(2008,1135044011469643825),(2009,1826906),(2010,1121528813870096557),(2011,1121528812594897041),(2012,1035907085978312785),(2013,1121528812326428817),(2014,842269349196734606),(2015,83568722632727),(2016,981863890114265169),(2017,1040432130646196270),(2018,34155622684767196247613472),(2019,139104933027954),(2020,626473226929701381098629152980),(2021,9335174031209408135340),(2022,38689795660254835611516976),(2023,76473782548146221928120477),(2024,84672462856327),(2025,84672664182919),(2030,1008911881324986431),(2031,1008927826593251472),(2032,6490995067489639504846908025069600),(2035,138542827675707),(2036,15033442369),(2037,85766269542459),(2038,6604510890821396422682),(2043,1139533315029967005),(2045,146093549247474161932293980166),(2046,9335174025712856965277),(2047,38689869402176441069002778)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526287,get4 s2526287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a25bcc07b0fb1 0xb6c2ac8e231f42 0x63c2ab83571e32 0x156410b800d11b2) (w 0x3a7c42a4b8385a2 0x1a7c31a865711a2 0xe047d0820d0402 0xd5c78c829f0d5a)) (q (w 0x85c00682db1c46 0xb440c785570ab2 0x10141b38e689737 0x2e0e16b8b82979b) (w 0x2e0e5c182d71735 0x2e6e3f681810fa1 0x9cc7d08b291289 0xb4446c8a130d5a))) (q (q (w 0x85c00682db1c46 0x3aa41ac83810ab2 0x3e92509c3590aae 0xd5c78c4b29825e) (w 0x3bcc5f9c18f17b3 0x341688a131813 0x284e5c18559042e 0x1fa478c81810f99)) (q (w 0xb5c1ac8b29031e 0xb4460482db05a2 0xb5c509829f05ae 0x156410b800d1706) (w 0x3c640c74a1390c2 0x15942028c111653 0x2e0e46c84d50ad2 0x30263fe84a71161)))) (q (q (q (w 0x1f4a57ccaf90fd1 0x305e0c78c159e32 0x156471185531b25 0x159427f8e66984b) (w 0x13fc6044c3d8ad2 0x125c43c4c4796ca 0x311c61e4c538ffa 0x2ca61688b28988f)) (q (w 0x63c1aa8405182d 0x3471188db0aaa 0x305e2ab8559042e 0x388c0c783551705) (w 0x2e0e2ac8217001a 0xb44371ca5f0dc5 0x155c5c18c169913 0x2e0e16b82db05a2))) (q (q (w 0x2aaa60bc4970fe5 0x1ec3e94c939c46 0xb6c2ab8c929943 0x342aa8b8313aa) (w 0x1ff25c1c559042e 0x30440c087ef09fe 0x388c7d087b7196b 0x63c78c8d018ab2)) (q (w 0x156410b800d0aaa 0xfe43db4d0b8aae 0xd5410889d50c0a 0x347118555031e) (w 0x342c2ab8559042e 0x1fdc0bb88108f6f 0x27546c1cb951ad3 0xdfc3db818f06aa))))) (q (q (q (q (w 0xb6c71182d11a16 0x15542ac8217001a 0x1ede16b8b830aae 0x4bc6ee4b839d3a) (w 0x1d2c4384d0b8d5a 0xc7416385850b9e 0xb440c782011d3e 0x2e141c087650e8a)) (q (w 0x3c6468589d50aca 0x155435682d1031e 0x85c00682db1c46 0x25ec5c185570ab2) (w 0x297c5944b839706 0x5dc0c088030f9a 0x342c7794b298fd2 0x2ca44bd8dcf1e32))) (q (q (w 0x156410b800d1706 0x1a2a3dbc7b7053e 0x25ee43c88771c42 0x284c43082d70f6d) (w 0x56c23380dc8f6f 0x98c7d0446782aa 0x20b6416880e9427 0x1ef42d488c10cd1)) (q (w 0x1b260c686c89653 0x36f25c1c40311b5 0x2d946238c111b26 0x342e2308630988f) (w 0x226c5ccb7031d 0x2aa44534d93887a 0x9c67d4dbd9156 0x27326eec7bf17d2)))) (q (q (q (w 0x36f445449cd8516 0x27ba700c4031b7b 0xec426949ef91a6 0x1f32701c4850912) (w 0x215442688511b3a 0x36866d088489b3b 0x388650b8e950cb1 0x39167108a4b0d41)) (q (w 0x9ac72bc5c113bd 0x160c6ab4e618312 0x9423e8a969aaf 0x39b6106827288fb) (w 0x228c3ec85cd101d 0x1736452884f1142 0x239e12388e71a6d 0x14ea74ac5a91f99))) (q (q (w 0x27546494e9b848e 0x388c2e64c938ab2 0x399c2898e688b9b 0x3b2655588db1d53) (w 0x2d9460485131ab5 0x234c3b28ef31d92 0x3c8e0c087f49d93 0x3ca63fb849710e5)) (q (w 0x3d9e3e3840f1021 0x34067d08d0111b5 0x3dbe3f48497108d 0x3df646d8adf1ecd) (w 0x3df43f08ae71155 0x1f8c24b880695cf 0x15647118ae69efb 0x28540f54f899de6)))))) (q (q (q (q (q (w 0x15644ea8b9483d7 0x15647118c931ad2 0x20467c4a159d3a 0x3e5e0828b7c9927) (w 0x5ba7d2ce7b1e66 0x3ea658c8fa78212 0x226c1cd831555 0xdcc3db8fab9cf6)) (q (w 0x12c5da84669f9b 0xb64168812d02da 0x18946884bb59cf6 0x1d2c5cd4fd58d5e) (w 0x234c3a38765188e 0xb647ea8e9d0d56 0xb3c0b5813105b6 0x3f34082816f003e))) (q (q (w 0x1d2e1b987b7176a 0x63c1aa8c1b0701 0x134c06e83850a6a 0x1d2c2438b91086a) (w 0xb6c16c82d10ab2 0x5ac0988e7b05ae 0x3f34082816f0042 0x1d2e1b987b7176a)) (q (w 0x2b9a5cdcd9d0fd1 0x1d2c779884f053e 0xb6c16c85591c46 0x380c2cc8d0a976b) (w 0x18a42d04c1b8912 0x9941ec83809a17 0x19a42d3818f07b3 0x15943b488c11146)))) (q (q (q (w 0x36762ac89d51c46 0x1440a48005011d 0x3674084816b02de 0x1edc10b86af0cf6) (w 0xb5c16d82d106e6 0x367616c874b1de6 0x1440474bb5976a 0x146c783c69c07)) (q (w 0x5ac0b780511c06 0x1edc10b8bb50212 0x35c25dac74b06e6 0x5220dbc005036e) (w 0x5ac0b78fcd80a2 0x2e427eac1090d26 0x3f547c44fd78872 0x6dc6ce8b9b053e))) (q (q (w 0x1edc10b874b176a 0xb5c16d82d906e6 0x230433488a28e97 0x18141fc85630ed2) (w 0x27541ec82110b4e 0x15647118a5f0f2a 0xf625dac26f1756 0x35c40c7848911fe)) (q (w 0x2ed40848fa9087a 0xdcc3db86af0cf6 0xb5c16d82d905a2 0x4f46314bb58e96) (w 0x3e5c64980091b3b 0x3f664ea8d829fab 0x27405183bb0079 0x3e947ea8a149fb7))))) (q (q (q (q (w 0x2ed41b987b70e96 0x35c250ac2db05b2 0xa5c21e8c431836 0x156450a81091f52) (w 0xb6c16c83730f6e 0xa7c4f74a158e96 0x1345bf8fda976b 0x2dfe004808102da)) (q (w 0x1d2c7cb8a15036e 0xb441b987b7042e 0x37623a5c2d705b2 0x214c42a88030c6e) (w 0x285614f87e910ae 0x26ca2e6c5590b99 0xb5c6444c1b86aa 0xb6c3a585cc9bb3))) (q (q (w 0x380c0b745cd85b2 0x17327f1c10902d6 0x2fac7f185cd9bb2 0x85c1b987b70e96) (w 0x12c3b684669fcb 0x39ec004812d02da 0x3bcc50a8ae68edb 0x3f8c7118fe50eda)) (q (w 0x1edc2ac821717d6 0xb6c16c82d106e6 0x5ba7f2c74b05ae 0x3fbe08481b71a1e) (w 0x4140b581311a01 0x2e6c14f8f890eda 0x3f947f78e230b9a 0xdcc3db8559042e)))) (q (q (q (w 0xb5c16d82d905a2 0x137451945cd8e96 0x1564711812113de 0xa7c6cd8a1489bb) (w 0x3ea44ca8680942b 0x1b1c0b58a1509ba 0x83c2d38fdb0102 0x1abc6ec879507b2)) (q (w 0x1d2c16b82db05b2 0x2eac1b987b71f2e 0x1db226ec5cd04de 0x4f47ec476d9f2e) (w 0x13743b68a1518c6 0x1edc16882d70b9a 0xb642ac8e2306e6 0x3e5c5bf874b05b6))) (q (q (w 0x1edc16882d70b9a 0x1ee2519c2d906e6 0x12141c6848b1c02 0x1d44ea80c70912) (w 0x3ea40b5816f132a 0x1db450a8a330212 0xb5c3a585cd09ba 0x156416882d905b6)) (q (w 0x1f7a26ec3730f6e 0xc5c0b845cd80f6 0x1d2e0d98d11059e 0x3201dc0150075) (w 0x19ec75a400d8a7e 0x1c3610b870c8edb 0xc2a184c29f0611 0xa7c183430b853e))))))) (q (q (q (q (q (q (w 0x1dbe14f876e860f 0x247a3c9c67d0f25 0x19ec76847b98aa2 0x152e2a58d34923f) (w 0x3cf2519c5511efd 0x15047a74b7f8d82 0x1b2677486c89737 0x37f2649c5551925)) (q (w 0xa2c6174d35831a 0x23ae36088ea985f 0x2b6a2e9c6b30ba5 0xdac4eb4adb8a8a) (w 0x10ae35d842a93af 0x299a6cdc5571f51 0x19e45ac4a678a4e 0x25fe14f897e96b3))) (q (q (w 0x23726ecc18d1d45 0x19e476148dd88ae 0x38061018eda9bfb 0x1e42751c3871ea1) (w 0xa7c186479186e2 0x234635d88d0861b 0x253251fc29f147d 0x1afc29d494d86d6)) (q (w 0x25e2a380968a77 0x2d7a2a3c369168d 0xa7c6364b478d6a 0x1d562a0875496bf) (w 0x35ca5b3c29f16cd 0x6246d34c6d853e 0x369e33c8eca9ae7 0x315275ac1891dc9)))) (q (q (q (w 0x155c7f745438a86 0x2ce2a480b298ab 0x3b522a4c6b11c65 0xdac4754e33853e) (w 0x2a8633d8aa091d7 0x10aa56dc6bb15b5 0x1934533442b8a8a 0x299e1db8bfe8a8b)) (q (w 0x2d1a2a3c6bd0a8d 0xdc412545418a82 0x25b4356874a8497 0x1d2e0848cf502d6) (w 0x2c6a4b6c4050a95 0xe1c0184b1b80aa 0x2d1e5c28dd08063 0x370c0b74bff89ba))) (q (q (w 0x2f5a6e1ccf502d6 0x260c22284590712 0x169c597859a97af 0x1aa44504b2f8bea) (w 0x227c451880f114a 0x15647118ae70fb2 0x21cc32d8a628d53 0x2232dc7f71152)) (q (w 0x5ac631801d1636 0x1b1a573c14302da 0x3e5c0b6816b0102 0x1aa2363cf9712e6) (w 0x82c13946a99de6 0xd0c73d84670702 0xb6416882d7025e 0x2b9e33f8ae69d87))))) (q (q (q (q (w 0x2ffc10b8ec30d51 0x1edc26e82d905b6 0xdcc3db86c706e6 0x8041c046a989ba) (w 0x1aa46e883411d3e 0x8466946a989ba 0x1edc6e146c79722 0x1aa408484dd06e6)) (q (w 0x355c109831e97ff 0x374416d83411e26 0x2ffc33e82951502 0x84e26e86a90212) (w 0x27346fe820d0b21 0xd9a26ec679068a 0x236c4768f67081e 0xb6c26e43679556))) (q (q (w 0x84c10b83450702 0x16460928ca289bb 0x21fa354ce9d1555 0x1aa45ffc80f0a02) (w 0x14ee2d4853a8d53 0x82c651cf910d49 0xd641c082731cda 0x13e43c3867706ce)) (q (w 0x2fcc10b8e9d1556 0x1fa21b3c5591c46 0x158a3c3c7cd0302 0x1d9465184f91f42) (w 0x82c3c3829f11a6 0xd641c082731cda 0x388c1b38bf31de6 0x85c16b82d105b2)))) (q (q (q (w 0x26e426e82130ab2 0x3a6a139c2db0426 0x26d45b943678b52 0x328e5ec8b7289bb) (w 0xdcc3db8cff04e5 0x399452142738426 0x4944074cd39482 0xc226e1c8d51aaf)) (q (w 0x2c645c74e658db2 0x37f467a8381041a 0x31525c7c2d1068a 0x328c7014c5585ae) (w 0xb445c78c5517d6 0x2e3e084816b02de 0x2e3a651ce6d0701 0x9cc16d89b919fe))) (q (q (w 0xdcc10b87b70426 0x2c6a3dbc88b04e7 0x24ec3f74b1b800e 0x2e3e24e87f49277) (w 0x37f45de82d719b5 0x9dc18d4bbd868a 0x3b2e2118a2e9d37 0x2a145738ec31b72)) (q (w 0x2b9e3db821705b2 0x1e92761ca851d95 0x196e428865b1e9a 0x215c746849d1769) (w 0x2e3c46b4bb58ffa 0x2ed431b884f053e 0x196e32d88a310e2 0x1e9c5dace17108d)))))) (q (q (q (q (q (w 0x196a3d3cc33053e 0x27ba32dcae705b2 0x229c24e829f1132 0x1fe443a88ad10a6) (w 0x196e57382d90cb6 0xb5c74282cb0b9d 0x3b2e5f58d9d129e 0x3b2c768c6810d5d)) (q (w 0x24ec3f14ecb8b0a 0x2ab249dc49d1c2e 0x3acc42a8429053e 0x14244d24ed5910a) (w 0x1e9440188490eb6 0x18dc5548667053e 0x24ee31b893a934b 0x142461949a5934a))) (q (q (w 0x2cf614f8b3c9db7 0x3b6a4d2c9a51da9 0x21ac52f8807053e 0xc9443c8877108e) (w 0x2b9c765865a9dab 0x244c6e8465b8f6e 0x2cc40044ae78cb6 0x212428488029d97)) (q (w 0x3c044e885489db7 0x10a459e8c7e9dcb 0x2cf64428eb310aa 0x16c41fa8bd507e5) (w 0xa7c35589ef0e8e 0x215c4558887093a 0x11244d288b10ffa 0x2a4631838b0242)))) (q (q (q (w 0x1d404083f90012 0x83c6dc8fdb159a 0x2a147cb818f196e 0xb4436f8ed506fe) (w 0x196c16c8ae705ae 0x175464546df8f6e 0x235c4f787af0c82 0xa7c284844911a6)) (q (w 0x220c409838b093a 0x22b442988af114e 0x36e436f87f910ea 0xb440c78cb71faa) (w 0xb5c16c8a8515ce 0x3a1232dc7b70cb6 0x2d2a36fc0e10242 0xb5c409c38105a2))) (q (q (w 0x2cf445848838cb6 0xa7c76d48a7902a 0x18dc49d87a711ae 0xa7c59389ee915b) (w 0x22b43fe8857093a 0x63c60d8211114e 0x14243d348a7864a 0x21dc4358a5f100e)) (q (w 0x228419288a710f2 0xb6416b82d106fe 0x1e9e441865b168e 0x154441c45709e1) (w 0x50428c816d0aea 0x28ba453c00914f6 0x229c2bc8609077a 0x229e6878910877b))))) (q (q (q (q (w 0x8441de810517d6 0xb440c782650702 0xb645a387a71b3a 0x85c3db865b05ae) (w 0x27bc5548e8c877b 0x14a47ab85748cb7 0x15dc1ed84ee8f4f 0x1ede560857889df)) (q (w 0x15d4456c4bd1791 0xef616d83bc9277 0x11dc62e839110f9 0x17341fc854a934b) (w 0x122c5c785791136 0x369c74e45cd934a 0x3d7a560c38105a2 0x173250bc575142e))) (q (q (w 0x1d1c0db88a701c2 0x2b043de89570d56 0x147410b818f04c6 0x369c139888b142e) (w 0xef416882d70702 0xb2c7b845cd85b2 0x173443848a78322 0x1aac4a588a70b9e)) (q (w 0x8e444585851582 0xef416b838104e6 0xef416b89371142 0xb6c1de82d109ba) (w 0x137675e8e9e877b 0x61c2a4840b0e75 0x190431f85b30b62 0x1fd424e8a6313de)))) (q (q (q (w 0x228c45288710fb2 0x227c46987a50f1a 0x1736203854a8817 0x7d41318e9d0815) (w 0xb6426e82391b9e 0x204c1de82d70702 0x2b2442744dd85ae 0xacc0c74813877a)) (q (w 0x229e26e820905ae 0xe7c54884f91905 0x1374755884e9583 0x102e14f840a95cf) (w 0x16cc1fc8ac11599 0x190431f89ef1dca 0x21c43fa8a63093a 0xa7c46987af0f4a))) (q (q (w 0x9cc20588a31116 0x373c452820f03ea 0x229c16c8ae705ae 0x102e44f84dd064a) (w 0x175439d85151915 0x18fc4f781870b62 0x1fd4531849d0c82 0x1ebc3d28871105a)) (q (w 0x228c452829f11a6 0xb5c5398241047a 0x2b9c205889f05b2 0x28e4566423d914e) (w 0x145439d42418af2 0x2e3c438440b830e 0x228c2d389ef09bb 0x8f416b818f07b2)))))))) (q (q (q (q (q (q (q (w 0xb641688813053e 0x14566e1887e847b 0x8f611e8cff0779 0xd1474f8d790701) (w 0x14742bb43bd85a2 0x20b612b88269027 0x21343e6853b1095 0x212a29dc29f10a2)) (q (w 0x2262423c847092a 0x1fca32dc9ef0cb6 0x1ff2437c86f093a 0x22663f187f918ea) (w 0x229e14f8a151095 0x8f44138aa51d59 0x28e6779888a942b 0x229c6de865b1145))) (q (q (w 0xb6410188c71c46 0x2a94539838106c6 0x2b065528e70914f 0x8f44138a15114e) (w 0x2b3611e8826914f 0x2b9e11e8aa5104d 0x226232dc65b1b79 0x1ec44bd8e17093a)) (q (w 0x196c245857509f2 0xd5445183251d3a 0x29cc50a88a716e6 0x1ec657382d90702) (w 0x1ec444cc5851d5d 0x1ec611e882705ae 0x97c453ca73031d 0x209a4bdc2d7104e)))) (q (q (q (w 0x25ec13283811c62 0x2ca23d8c23d0f62 0x2b2474e497b89ba 0x12544454a158f62) (w 0x2cf6101818e95cf 0x102a5a5cb291139 0x31e40c78c8b03ea 0x190431f884d101a)) (q (w 0x199c59485b30b62 0x1e9416882d70cd2 0x1ec456488d30f5e 0x25ec437440b942a) (w 0x102e50a88a30816 0x102c458897b1139 0x8f44138ac1142a 0xd544ad440b913e))) (q (q (w 0xe047168d3c92b7 0x102a4bdcaa5035e 0x2b24413897b05b2 0x272a205c7b1047a) (w 0xb4416b818f189e 0x73473b4a1584be 0x8f450a8826839b 0x39f451a4b8f8816)) (q (w 0x23344254bd5940e 0x2f540f848cd90aa 0x97c0d782311c5a 0x8f45c78ac9104e) (w 0x1992205c7b10816 0x22e446f47b19bae 0x223444888930c6e 0x237422348df911e))))) (q (q (q (q (w 0x33d458c8a410286 0xc3c46f89111d0a 0x1f5a46ec40b0212 0x237246fc897048e) (w 0x5ac6cd812f1d92 0x102c084830f19ea 0x1ec246ec2d91592 0x16a445288d30f4a)) (q (w 0x225444f88dd1d3a 0x103c60847b19146 0xfe42bc888a971f 0x16a459485f50916) (w 0x9cc44a88d30f1a 0x102c4b58827061e 0x12124b5c23905a2 0x356c4054bd59892))) (q (q (w 0x1dbc13b86309893 0xd5429e880f086a 0x21fc1c08a830aea 0x199444586350eda) (w 0x1b643d2848b094e 0xa7c37a88d31652 0x102c42787f5031e 0xb443d888dd0b06)) (q (w 0x16a44b582d705b2 0x14f421a8bd4989f 0xe04541857506aa 0x199444986350eda) (w 0x2ca43d2848b1812 0x215c0c7829f11a6 0x160c20585a9189e 0xb6416887b111ba)))) (q (q (q (w 0x227c44a896b05ae 0x3dcc2f7476d9146 0x17be2d486650bea 0x1d6c1848b4f18fd) (w 0x103c589471b8e36 0x1f3431b85a9094e 0x214c42687e91096 0x359462b8bbe8eb7)) (q (w 0x5bc6cd81431c06 0x1db40848cf502d6 0x4f476847b18816 0x4240b58fe31b36) (w 0x102c3b688dd97d6 0x363c5c847b18f62 0x18c24b5c051000a 0xa5c24485991e06))) (q (q (w 0x2421e8d711886 0x5ac0b7805112d6 0x1ec4564896b8212 0x1e52589c76d0816) (w 0xe0411883130406 0x2c4c0d786af154a 0x342c1674aa58eda 0x2efc0d983971c1e)) (q (w 0x4b40b780091722 0x102c0848e7b02d6 0x1ec655287b10eda 0x1db444cc2d71131) (w 0x2b244bd4aa58f62 0x1db63b687b1154a 0x1db23d8cbeb1fc5 0x25ee2058c55168e)))))) (q (q (q (q (q (w 0x237435785850e95 0x23767b485788e97 0x1d2e205874b12f5 0x5bc0db86931f99) (w 0x2b2416b810902d6 0xb5c644840b0e96 0x1b8c4b541b78eda 0x6dc5648e6105a2)) (q (w 0x6de3b6840b0e96 0x63a205c76d142a 0xb5c168874b9d0e 0x97c20581af0462) (w 0x39120dbc76d036e 0x336c76e82c90c42 0x31646fe81890bc2 0xd1433c89cd177a))) (q (q (w 0x369a205c1b7159a 0xef2310c38105a2 0xc7c02b81ef0312 0xd1420582951d3e) (w 0x3ada205c1b70cf2 0xd1416b86791bb2 0x6dc20582d7077a 0x6dc1a286208817)) (q (w 0xb5c6bb8dce8c43 0x1db456486208edb 0x8f2205c1b70816 0x33fc205882718aa) (w 0x211c42a440b836e 0x1db64ae8dd08c43 0x27124b5c5011109 0x102a4bdc38d0322)))) (q (q (q (w 0xef2205c1b70eda 0xd141c08da705ae 0x2fcc3d843bd85a2 0x6dc413823d05a2) (w 0xe0211ec40b05ae 0x1ec62978359142e 0x33fc0db83bd0479 0x33fc44c423d836e)) (q (w 0x8f60db840b047a 0x6de11e89b9036d 0x3a4211ec5131d75 0x1d6c428440b9a9a) (w 0x344a3adc85510ae 0x22fc3d287f90b52 0x234c25388bb1812 0x40c4c048998cb6))) (q (q (w 0x8cc1028fda917f 0x218c1b387ce9303 0x15643e4836b10be 0x219411e880486cf) (w 0xd9c7988d8510d2 0x5b404087ce8f93 0x4fc3e481810306 0x1f3a3e4c0090fca)) (q (w 0x4ec63149b98302 0x285640d865a939b 0x1f2450bc0ff1801 0x285444c8a6d036e) (w 0x1f262ac8e23036e 0x24045813f02d9 0x1f263e489cd939a 0x8f44018f311f55))))) (q (q (q (q (w 0xa7c42b88530eb6 0x8f63e485591c46 0x8f43adc5591131 0x21140c187e8847b) (w 0x226414f875a9133 0x8f60db87c9047a 0x19f42c18c2f1cb9 0x29b4540475b852a)) (q (w 0x2856564823c8f93 0x13fc552c6931091 0x214442685a9119a 0x23362ac829f10ae) (w 0x2752566c32d1741 0x2c4e2ac8aab1e62 0x2c4c5a3cc630011 0x3bdc5558693171e))) (q (q (w 0x388c11e8a15119a 0x2b343fb4b4f8ab2 0x2b3643188ab10a2 0x27545c78b131745) (w 0x1c9c5668b4f0d26 0x23344698ef71556 0x156471181b7142a 0x20468048cd847a)) (q (w 0x360a50ac5591c46 0x388c50a8e911baa 0x1a4e3498a158ab2 0x24566ca6d1ae1) (w 0x2b2444c829f0d26 0x1a4e0db88cd047a 0x28560458cf91429 0x39ec0b780891de5)))) (q (q (q (w 0x1a4c50a800901fe 0x23345648899053e 0x3a6211ec1b7047a 0x1a4e11e8acd0212) (w 0x5ac6a680c71481 0x8f4349810902de 0x1a4e09f816a847b 0x3002466c0f51d25)) (q (w 0x1a4c0044a1594da 0x1a4e11e80f5142a 0x1a4c11e89791199 0x1e946eb87808d27) (w 0x234c59b478191a6 0x196a589c24514db 0x2fa259bc23d1032 0x22725a7c2cf0192))) (q (q (w 0x1ef43be89c50f02 0x2d3c0c88487071a 0x21c407e848b090a 0x2cdc11e8819092a) (w 0x14ea3c0c89f0d26 0x213229dc7cd049e 0x2d2c7c686870be2 0x234c7e28aab0f1a)) (q (w 0x3cca2f8c1b710c2 0x2cde40687d7159a 0x234c3c684030be9 0x61459b8b8f8b52) (w 0x218412285f102fa 0x8f440c8827036e 0x1cfc55245f18d26 0x9247288940954b))))))) (q (q (q (q (q (q (w 0x143c285840d049a 0x2aac77b8bcb0e4e 0x2c42124caa511a6 0x61459487d701ea) (w 0x9341248b4a849b 0x1e0440c85f110c2 0x9260db823d0d26 0x227a126c0610145)) (q (w 0x49c36242498492 0x271426f86f7033a 0x27443bf875f0ba6 0x3c0402084ff11de) (w 0x2114004885b0b52 0x2cda287c85f10d2 0x15840be81851d2a 0x209c2878b13048a))) (q (q (w 0x109462184a3093e 0x121421c8487071a 0x12544388e9d01fa 0x1a4c3c082490916) (w 0x310c46681b7047a 0x924245849510e2 0x8f644f823d0f02 0x5c40408a150011)) (q (w 0x42474588588493 0x217c1b3824901c2 0x1f3a124c1b712e6 0x604566816d190a) (w 0x6dc3f289730492 0x2162124c97306de 0x6dc1248495061e 0xd9e20188ce8493)))) (q (q (q (w 0x20940db87e50306 0xdba124c24906d6 0x9244bc8009027e 0x3d0434c84f48493) (w 0xc8c2c1805b0f26 0x6dc430450f863e 0x17c628087548ba7 0x19e41918ed71a9d)) (q (w 0x9264e682488d27 0xa7c42683670fd1 0x3d4588853a86cf 0x211440d855906ce) (w 0xd9e0db829f0492 0x14ee14f881915f1 0xdbc466812b1005 0x14ec1b3889902fa))) (q (q (w 0x6dc124881b108a 0x27344144249853e 0x924431885106d6 0x143a124c1b7053e) (w 0xd9e0038679052a 0x1342287cb491129 0x264418f453b825e 0x388c28788608d33)) (q (w 0x209c2ac81b70212 0x16a4473450f81ea 0x209c536885f0f9e 0x6dc0b88081116a) (w 0x1f12287c2490a1e 0x1faa3c0c36f14fa 0xdbc53e87939372 0x6140c18780904b))))) (q (q (q (q (w 0x2d1c0db850f10c2 0x125424288708a1f 0x5dc3f547818916 0x4b40b7880501ea) (w 0x2c4c413482980a2 0x22d60db824910c2 0x5bc09680f50fc5 0x22d4473c18302fa)) (q (w 0x143c02881b710c2 0x28561228b8e9373 0x2854004812b1019 0x22d441389b902fa) (w 0x6dc124850f10c2 0x388c5c1450f913e 0x22c0b888fd01ea 0x22d628782490ab2))) (q (q (w 0x2e0c24a8fa710e1 0x22d645a824900a2 0x125442c81031801 0xa4c34981a51706) (w 0xc941bc46938012 0x1c9c34986790d32 0x2d3a349c1b711a6 0x310c3c0848712f6)) (q (w 0x122c24a88710206 0x1ef43be80091706 0xc9461487d68d33 0xde40c7880d049e) (w 0x1d7c1698b9b06fa 0x23bc0d2887d0e4e 0x109405e843b11a6 0x3f46218781169e)))) (q (q (q (w 0x122c24a88bb10e2 0x217c004884d1706 0x15640db86930d32 0x22d42878249047a) (w 0xa26144885a847b 0x31c05f87811705 0x92445a823d0012 0x318c4ba8008847b)) (q (w 0x60c3f146938a1e 0x2334414812d02fa 0x12545944699800e 0x39ec66942498492) (w 0x281c0048997018e 0x2032466c871116b 0x240be897b9cf6 0x2734466824910be))) (q (q (w 0x143c11e86930d32 0x1ea211ec89f036e 0x2e8464c89ef0652 0x228a124c8d30e4e) (w 0x3ef40c7423d847a 0x1a4e33e8a8a8a1f 0xa7c46987270f15 0x1ea604588fc8d33)) (q (w 0x69415a811b05f5 0x10f462182cf0196 0x1d6a466c103052e 0x122c776436786ce) (w 0x18c433a8f02932f 0x259441549b98c66 0x15644e9881f0aca 0x3d46bf8f429057)))))) (q (q (q (q (q (w 0x3bc455584951c46 0x1c2ac882b06d6 0x20ae4ba836717fe 0x1964027846902b9) (w 0x1a84190831f0562 0x30f427c8679069e 0x361446987651556 0x4dc50e85f688d3)) (q (w 0x4de0f4808b1c7a 0xdbc7118f3108d2 0x6dc1b388611056 0x275a1b3c559047a) (w 0x2084234c36b1202 0x3cc41b387d3026e 0x8f40db88611056 0xe1c22b8e72826f))) (q (q (w 0x1f245208367888e 0x1c47e87a90212 0x20c6154137826e 0x4de09b8b468f93) (w 0xfe446987271585 0x1ef446088611dee 0x6dc43884951043 0x20ae11e81371d3a)) (q (w 0x20ac003810919f5 0xd9c52149cd826e 0x274e070898486cf 0x2b0a50ac36f0fe9) (w 0x1d943d2856907f2 0x31743ac87510e62 0x218445089d3092a 0x4dc74e87a910e2)))) (q (q (q (w 0x27364e681b7047a 0x2906124836f0ff9 0x206c39f8cff10ad 0x92450a4a6d836e) (w 0x13ec27e8a6d10c2 0x6dc09b881b1556 0x28562538a148493 0x92650a82491129)) (q (w 0x96c0c74a15939a 0xa341668235146a 0x3a2421286350c62 0x188407087e9160a) (w 0x22c4c280f510e2 0x29b600385590f52 0x21843b8832d16b9 0x229414f84ff0aca))) (q (q (w 0x1ea44384a8b892a 0x33fc0db884f1516 0x27364e68137142a 0x4dc11e881b1041) (w 0x1efc5214821836e 0x10de21b8008942b 0x4242438ddd0f01 0x2084245849510e2)) (q (w 0xdf2124c249026e 0x2d3c0d288f5145a 0x174c14f81031486 0x234c46d872707f2) (w 0x8f4004884f053e 0x4dc4e682491056 0x18dc19687148ba7 0xa7c452886109fe))))) (q (q (q (q (w 0x259c3014715836e 0xde40c7872904aa 0x242427f832d05a6 0x1c5443288af0ff2) (w 0x121c253823d036e 0x180e14f81030916 0x180c6bb8d890fe9 0x2d3c0d288ff109e)) (q (w 0x122c2538781090e 0x20ac00481030ba6 0x8f412489cd026e 0x13ec27e8a40834b) (w 0x1cfc555889d10d2 0x33fc09b884f053e 0x2209bc1b7034a 0x125409b45d3919a))) (q (q (w 0x9240d285d310e2 0x4de43f81b7139a 0x394461984a31f0d 0x1c9c1968aa91796) (w 0x2f7a0d2c29f11a6 0x21e2124c8d30e4e 0x174e23a88751552 0x4dc301c67f0d5d)) (q (w 0x6960d287f88e2b 0x22745fe8e511f0d 0x4242e94729909a 0x10943df8cfb01c2) (w 0x13e4477875709e2 0x169c4f745d39556 0x236c1fc85d307be 0x1c5440d8137047a)))) (q (q (q (w 0x69460443df836e 0x22fc67d80fd15f2 0x122c24a84a710e2 0x6dc413886107be) (w 0x214a07ec715026e 0x234c3938aa9178e 0x6dc38a8e9d10c2 0x1ea400441a5914a)) (q (w 0x1254438848b117e 0x3f609b80fd034a 0x1d920d2c2b1195d 0x213427c85651862) (w 0x264c07e43df884a 0x1ca46b140fd826e 0x11cc1d088710722 0x2aac46d87270eae))) (q (q (w 0x21c424a88d311de 0x2af22e9c81b104e 0x1f244c287cd01c2 0xa7c426800900b6) (w 0x1ca64c280088e2b 0x23bc3ab847501c2 0x8f43ad88710e2a 0x1d6c43884950ba6)) (q (w 0x13d4212843f0872 0x3f433d81b709e6 0x424242443f826e 0x122c24a88710872) (w 0x13e409b80fd1556 0x6dc40d85d3887e 0x240a38ac0fd0eb6 0x1efe14b862f08ca))))))))) (q (q (q (q (q (q (q (q (w 0x1efc004858314d9 0x1d6c14f84f90cf6 0x18841ef88708f7f 0x156414f87bf0872) (w 0x174c09b875b047a 0x264c07e843f0e2a 0x4fc37d80fd826e 0x144c402413781fa)) (q (w 0x4dc35443df90d2 0x3a5a21fc0fd127a 0x10fc24a88710212 0x1c45a443f81fa) (w 0x213c6a5880e8ba7 0x174c438887f1142 0x2fc06387810256 0x174e09b80fd087e))) (q (q (w 0x174c354c94f01f9 0x4f62e980fd027a 0x1404004812d101d 0x125440d887f1556) (w 0x18d437945d390e2 0x174c06280c70c62 0x174e43885831036 0x15c3e488d91879)) (q (w 0x1d8a379cc6d0012 0x240c46883870712 0x31406386310c6a 0x12542e98cff0de6) (w 0x8f40db887f10e2 0x4dc2c1813d01fa 0x31c4dc8c42826f 0x3f409b843f018a)))) (q (q (q (w 0x1aa409bc583027a 0x3140638632887f 0x4dc33d843f0ba7 0x3f607e813d0b06) (w 0x4de0c281830f89 0x2441280f514fa 0x20a209ecc6302d6 0x29ba21fc05111ce)) (q (w 0x10fc5038009018a 0x4f407e46a9836e 0x3f4354813d836e 0x20140bd87ce8d53) (w 0x5bc04486f39d4a 0x10fc00480bf0256 0x1aa407e81b7027a 0xde209ec8a301fb))) (q (q (w 0x13b4357443f8e5e 0x1c5633b8a1e8d53 0x2bea363c0050d8d 0x3740ae475b8c92) (w 0xa5c21e863281bb 0x1efe1af8de88ec7 0x108a36dc6db1411 0x2adc30247c994ce)) (q (w 0x206e0818cde8ff3 0x208629f85771419 0x1a461f386911531 0x2a4a412c0c7198d) (w 0x20a62588a5507c6 0x2df2415c1790f89 0x291c5064865820e 0x2cca410c82114e2))))) (q (q (q (q (w 0x15cc506487584f6 0x2834530853f1042 0x3dc588482194e2 0x20864108a8e915f) (w 0x22d60ba817f0f8d 0x312a45fccf50011 0x20ac3f148cd8202 0x29410580729057)) (q (w 0x12bc54748d1813e 0x2084506853f0af2 0x239e07588709043 0x192421a890b0c61) (w 0x23fe5bf87d891eb 0x38ea481c5bd17e9 0x16f42ce8909838e 0x29cc17b493d9dbe))) (q (q (w 0x2c7421a8b16929f 0x119431844358962 0x14fc2ba496788b2 0x4344884993941a) (w 0x41c65e49cd950e 0x139c1d78480945b 0x283429f857114c2 0x2e4448844e79042)) (q (w 0x13c40a08009020e 0x14fe50689950a7e 0x14fc276847b1d09 0x139c4c984a907b6) (w 0x29c44108a0d1a4a 0xe0417c879487b7 0xf6e1ed8a8e88f7 0x33e06782790551)))) (q (q (q (w 0x37a154c1df1ff5 0x228a273c11f056a 0x1ab42bc44ed8a8e 0x5240808d148a7f) (w 0x241c1c5482198fa 0x14a40958cd5120f 0x20f24c9c3e11042 0x209a276c3db09da)) (q (w 0x283611c823315c6 0x13b4415c8b51055 0x15c096841d141a 0x262c4134a0d80a2) (w 0x200a4c5c2390466 0x1444520c7e902ea 0x2834786898b09da 0x5bc492810911ee))) (q (q (w 0x264c096805700a2 0x14fc33e86750d5a 0x1ab4678451187b6 0x23dc664890691ef) (w 0x1ab441085290256 0x97c17a48f787c2 0xbd602b800716d6 0x14543698f6d0585)) (q (w 0x14561ed87bd16be 0x20f428a86b11149 0x10bc26f49079146 0x8840cc8ca10002) (w 0x252c17f827f0586 0x1aac57486d31336 0x20f41ed87bd15ba 0x205217fc41d09f2)))))) (q (q (q (q (q (w 0x241c17f86b10666 0x39844a742ff914a 0x209c17f88610472 0x4b4020812105ea) (w 0x97443042f5853e 0x1ac4455442f96d6 0xcc406649078d72 0x145457482c30326)) (q (w 0xf6c14f87bd0da6 0x1d1c45283f500fe 0x228c41e89070d56 0xbd4211842f104e) (w 0x12041c6884f053e 0x1164070810915ee 0x31f40b789250892 0x4b402b80511bc2))) (q (q (w 0x144447b80070082 0x19d4356860b08d6 0xf841fc81210cfa 0x120217ac3db0a7e) (w 0xee41d786730c36 0x42447a442f8d5a 0x1c52684810b2a 0x116421a875b0ce6)) (q (w 0x325c1c58e091042 0x14fc1f082f5085e 0xbd633e86750d5a 0x121c0b8843d1b8d) (w 0xbd435689f3090a 0xf2e1ee83ca8a23 0x14521eecd5710fd 0x1f843e389a1024a)))) (q (q (q (w 0x145677087cb0fa6 0x13b445a81790fc5 0xcb428a44ed8486 0xdcc27687e10f9a) (w 0x3b841ee82fe89db 0xfd4358893285ff 0x8e445282ff10aa 0x259c2ca83d913be)) (q (w 0xe3427688611216 0x10d457b84811dc2 0x1d42248459104e 0x108c070810901ee) (w 0x5b463e897507f2 0x37842bc8a8302d6 0x19d4356860b08d6 0x2cc402080070cfa))) (q (q (w 0xbfe1ed82f50a22 0x210a1ecc5ef113d 0x241c46f83d9141e 0x10d651f884e87b3) (w 0x1b4c4e8894b07b2 0x241c3de86ab1182 0xf6c4138ee11146 0x1204311859b085e)) (q (w 0x108c1cf83b9075e 0xfe4070810914f6 0x15e40b5897500ea 0xbfc2948e910a5a) (w 0x1ab417a85111662 0x121a17ac67d0cea 0x22a217fc021003a 0x6dc1ecc6b10d66))))) (q (q (q (q (w 0x2182217c3db0d5a 0xcb464644ed97fa 0x222c43088a30fea 0xe72288c3db053e) (w 0x42447e848705fe 0x5ac17f893e8a2b 0x144435680f702de 0x19d429c84f90a23)) (q (w 0x2ee4505453f85ea 0x9c46a6840b02de 0x7540044271831a 0x42428a82cf025a) (w 0x3dc3ba440b8d5a 0x1814138840b05e2 0x1164313853507ce 0x17242e383b3087a))) (q (q (w 0x19f4356853f16aa 0x19d456282f50a72 0x10140c0874084e3 0xf6c44587d90fea) (w 0x13e44d4891b053e 0x9ac5b1867505ea 0x9c460d8ab70c0a 0x9c633a82f50a72)) (q (w 0x102e60d826f0ff1 0xeca28ac6ad1459 0x102c2888b551b26 0x13e456282711e62) (w 0x19d417a85390d5a 0x27c424242718a2a 0x14d401884591e62 0x1ab428a827107c2)))) (q (q (q (w 0x229433a82f50a72 0x3e8477842718cea 0xece1ed888b1146 0x102e3e9818510b5) (w 0x2184288c1850fb1 0xa7c5e3453f9116 0x1ab47998fa08b2b 0x169c30c86728bdf)) (q (w 0x17d451f8b2f0766 0x209c03a8109048e 0x25d4748816b0fb2 0x227c004812d1e62) (w 0x1dac383874513a2 0x17bc2b387710eca 0x233428a888b0d6a 0x13e41ed829f0d5a))) (q (q (w 0x3c8a1d9c6750a72 0x3cc40b587d901ee 0x14544458009025a 0x14e41d986ad119a) (w 0xbd413888a50cea 0x9c633e884f0cea 0x21844d089010b29 0x9c433a84b1114a)) (q (w 0xbd644583db053e 0xece3fa8175101d 0x12bc64b851590c2 0xbd444582710966) (w 0x1fbc0ba880885eb 0x228c35889ee8bdf 0x12c456285a7114a 0x9c424586750ae2))))))) (q (q (q (q (q (q (w 0x134a30cc3db053e 0x9ac0c782e30ce2 0xe141f08ac51f02 0x14e430dc5351836) (w 0x9c422f86750c32 0x18fc695461985ea 0x27bc46b87af04f2 0x49441e88d311aa)) (q (w 0x203c1ec842f0666 0x229443f889f1146 0x12bc64b83db053e 0x222c24584f90962) (w 0xbd413886750c32 0x1dc439884ec85eb 0x2a5424584f90aca 0x39343ec43d987b6))) (q (q (w 0x4ac4308009030a 0x10be07b816b025a 0x1fd2276cced10b5 0x188e43086198306) (w 0x1ab41ec842f885e 0x8e445285590a72 0x156429a83e11f02 0x19d417a827108be)) (q (w 0x189e3ce864287b3 0x209c3ec80890145 0x25fc122824f0472 0x122c43f8861113e) (w 0xf6445286ad085e 0x14d41f483e10a72 0xbd4138845f0ab2 0x117c30d43d98cea)))) (q (q (q (w 0xfa633a85590a72 0x134a217ccb7128d 0x3e8465b842f16c6 0xa7c46c44d38ab2) (w 0xf6c24584d30ac6 0x14e427c83e916ee 0xbd42ac8535070a 0xf64138845f0cea)) (q (w 0x2d32138c67d109e 0xbd61ed829f1fda 0x1aba1ecc3db1795 0x222a138c2710aae) (w 0x192c58643e98a22 0x1fc40bf87d489a7 0x1c0c1124137826e 0x1e8a112c3db0336))) (q (q (w 0x49417a453587c2 0x32140b442f58666 0x190e06087728c37 0x2f82381c20303d5) (w 0xf6c7a647458aae 0x1dae359889e8eb7 0x228a3b9ce4f104d 0x39ec6cd47758d62)) (q (w 0x1e8e20188808f3b 0x1fe6171895b01b5 0x20861ed8c7f101d 0x15e245ac5a916fd) (w 0x1af445148d98832 0x222a47ac86111bf 0x98411a48f78c46 0x246e1308f8e9203))))) (q (q (q (q (w 0x1dc2499c3851869 0x5e43e9494b9cca 0x216c0be8808929f 0x25fe122837692cf) (w 0x1e4e09b879310b9 0x262e45186b9113d 0x250a4c9c6bb1115 0x5f440849a1895e)) (q (w 0xf6c5558b9510c6 0x23c64788862941b 0x1c6a507c55719fd 0xdea38dc3db024a) (w 0x1adc452437b87b6 0x66c3e54a2d90c2 0xa446a74a3f8fae 0x29360c48e56948f))) (q (q (w 0x22ba536cbc518c1 0x291c18f48af8aae 0x6c46534a478642 0x325c753893494e3) (w 0x155c4934a838a9e 0x15e2547c12f1517 0xd0c29d4a958966 0x2f140998a6c8a77)) (q (w 0x29b65a2816c8267 0x2a961cb81b10b49 0x11561ed845507e9 0x2af622c845f15ed) (w 0x2bee5bb8c7b1125 0x18ca535c46514d5 0x5f44304b0584ee 0x29d453c4b13901e)))) (q (q (q (w 0x2ab61ed8aac94eb 0x9c457b8abd1749 0x2c5e1ed8d5c957b 0x15a2239c3db08e5) (w 0xf6c2b2456987b6 0x23ce1ed88f28acb 0x137a270c3db09c1 0xf6c26d44df87b6)) (q (w 0x159e1ed856689b7 0x11da2b1c3db0ac5 0xf6c23c447787b6 0x11d61ed847488f3) (w 0xfca271c3db09c5 0xf6c1fa43f387b6 0xfc61ed83f087eb 0x2cd21fbc3db07ed))) (q (q (w 0xf6c5554b2f87b6 0x2aa61ed8aa89557 0x2ba2467c3db119d 0xf6c5754ae987b6) (w 0x234e1ed88d295d7 0x1bd246bc3db11ad 0xf6c3de46f587b6 0x2b761ed8adc8f7b)) (q (w 0x1aaa477c3db11dd 0xf6c4ac46ab87b6 0xc361ed830c92b3 0x2d9a057c3db015d) (w 0xf6c5d94b3587b6 0x2d161ed8bec966f 0x236a023c3db008d 0xf6c51348db87b6)))))) (q (q (q (q (q (w 0x2d1e1ed8c40944f 0x2bba5a4c3db18fd 0xf6c70a4aef87b6 0x1d061ed87409697) (w 0x30ca3ddc3db0f75 0xf6c46a4b4d87b6 0x151e1ed854691ab 0x3bc25b3c3db1ded)) (q (w 0xf6c10f4b6b87b6 0x1e461ed8790843f 0xf42125c3db0495 0xf6c5af43d187b6) (w 0x2d961ed8b6496bf 0x9ca5bbc3db1ffd 0xf6c109427387b6 0x196e1ed865a8427))) (q (q (w 0x2692594c3db1651 0xf6c69d49a587b6 0x2e3e1ed8c4696fb 0x2b7a4f7c3db13dd) (w 0xf6c6c14adf87b6 0x6de1ed81b69747 0x11a207ec3db01f9 0xf6c3b0446987b6)) (q (w 0x8f61ed823c8ec3 0x316a5c1c3db1705 0xf6c34c4bb387b6 0x9261ed82488d33) (w 0x296209ec3db0279 0x298455e43db98e6 0x1d403d8a229773 0x2efe3ab8476977b)))) (q (q (q (w 0x2cac2ef8b631459 0x308c53d8a590b06 0x2b6423a45df8982 0x15345e446a78d4e) (w 0x177e25885df167e 0x177e2ef86ad1791 0x2b664ef8b6d10c1 0x2b6453d89c714b1)) (q (w 0x130461188a50d6e 0x13062ef866b0c96 0x27e2269c4d3031d 0x171c10686730c96) (w 0x3b8a2efcea31a66 0xacc7e544c18982 0x228425d84c08cd7 0x29642ef44bb8aa2))) (q (q (w 0x149c2958a7b1286 0x19cc2e389428983 0x271e2a689348bbf 0xbac4e386e31bc1) (w 0x28b42e386730c96 0x1b8e45084bb0982 0x242c32180c51d09 0x2c3422c85830c62)) (q (w 0x28b47048c7d05b6 0x19f435684bb0982 0x13045168c1b1142 0xbac0c788a10976) (w 0x12ec2608a2d05ca 0x2d6c62646439142 0xe2c25d88a10c86 0xbac0c782650a6a))))) (q (q (q (q (w 0x130451682e50dc6 0x12ec53088a10976 0x19c456245358dc6 0x14d42b888a10982) (w 0x7c0dc44bb8976 0x8c475f82328a6b 0x1b8e04b88708c87 0x1b8c43e854b10d5)) (q (w 0x21ac56788369217 0x1dac45249c790fa 0x17cc0ff80928ed7 0x7436340938bea) (w 0x27e633c8d6a8d8f 0x2f4a562c06102ad 0x129439e4ad98a3a 0x16142e244a18942))) (q (q (w 0x2d6e15b82f0894b 0x24262de89091b29 0x2cb25b6c92f0ad1 0x3ba432882f1039e) (w 0x10441804bc5856e 0x29ec2ee8b2a8603 0x2c3416f8651031e 0x2f1e16a830114b2)) (q (w 0x94c53885851ac1 0xfec27e85669797 0x2f7e68485ca97ab 0x330a40dc5531035) (w 0x83455d4be18bba 0x1450a4b2b9656 0x2db65b689d6942b 0xdda5f6c73106f9)))) (q (q (q (w 0x77c3668187064e 0x8840c9819903ba 0xda439887070446 0x1b364e7811e86d3) (w 0x1254477892d0ac5 0x9bc5724bfd8d76 0x308e0458ca895cb 0x30a62ba80b9023d)) (q (w 0x37b2615c0071d05 0x35f2617c18f1d62 0x33441174c318286 0x30ce50e818e845f) (w 0x169261ac1e91af6 0x379c0b84c3d835e 0x30741018bda9883 0x2a0633e8a810d26))) (q (q (w 0x2ab25edc63714c5 0x45c23c4c1d8852 0x45e3698957058a 0x1ab421284291a41) (w 0x311e7f488609887 0xe341c885a31111 0x17240e786069897 0xb7c5e28672989b)) (q (w 0x15bc1ed4bc58b92 0xf6e3568bc50ad6 0x1a822b5c42909c5 0x1ab43298bc58566) (w 0x31563568f8a989f 0x227a62cce6f02bd 0x31864308c5b8d82 0x15be626856f153d)))))))) (q (q (q (q (q (q (q (w 0x18021edc2ef07b5 0x209a639c5c9039e 0x313c0c74c7584b6 0x1a6c34b856f18f7) (w 0x311c43088df0422 0x1a5e62a818e8adf 0x15b42088417170d 0x1ab4639869717c2)) (q (w 0x15bc623886111be 0x15b46998942882f 0x177a2b6c6ad0d46 0xf6c52c8c7b0d2a) (w 0x105c2b685db0bba 0x227c4308c4711be 0xf6e51688610d82 0x105e12a8ce91951))) (q (q (w 0x18aa2b6c8c913b5 0x296447a456f8cea 0x177e6238411188e 0x1a563f580eb1065) (w 0x7ee0ff81fb0615 0x177c51683db18cd 0x1a9a0ffcc4711ea 0x19d47e445df8502)) (q (w 0x1a6e140878e8d2f 0x7fe43081ff18b5 0xb12353c52f0ae9 0x245c41348df8502) (w 0x2e1e46c8f8291eb 0x3e0a06fc0df023d 0x2e942204935926a 0x318449a8c46974b)))) (q (q (q (w 0x7fe51683db03fe 0x12921edc5dd1809 0x3eda252c5c9134e 0x177470985c98ca2) (w 0x23e646988f8945b 0x3b62602c42909bd 0x10a423c4c478a42 0x212c3c5880a98ab)) (q (w 0x2fa262dc1ff10ba 0x354a630c005020a 0x15445c34c7384aa 0x2c2c1d7859a970f) (w 0x31fe4e886aa98f7 0x167217ac50905e9 0x320e2e78f2d1c6e 0x357a644c75708f1))) (q (q (w 0x341456e4c8d8d5a 0xaec156862e9943 0x2d7437a42ad8d5a 0x2d7609f8a068577) (w 0x329e04380330149 0x15440978f051965 0x32be71282b89953 0x32f671a8c971275)) (q (w 0xbca661c4ff0ac9 0x2762668c66f056e 0x17043034095812a 0xe1c1db80de93b3) (w 0xd041288cc081bf 0x841cd43b783c6 0x2d6e5ad86729983 0x110a639cfb518e5))))) (q (q (q (q (w 0x18cc52880c709d6 0x19f41488a37063e 0x8cc29a823089d7 0x25be726896e8a6b) (w 0x14ea528c5510019 0x32414e453b8cfe 0x335626188d899a7 0x15b266fcf591286)) (q (w 0x19e4100820d1b82 0x16140e48be48403 0x100c2b44ce99b2a 0x33c62d38b7e99db) (w 0x33e60c686531bd1 0x250c29385bf1659 0x2dee0e18b7a965b 0x8d42cf83af1981))) (q (q (w 0x167e2e081a913b2 0x23122e0c74911dd 0x18142ff82390b4e 0x33065c28b62918b) (w 0xa445238a890c5d 0xc46188867d0316 0x1ece18f87b30639 0x15d202cc45700b1)) (q (w 0x8c4184a8994c2 0x26dc1114d01853e 0x1c9c3d28ac2936f 0x34166d583809587) (w 0x125c2b4896518b9 0x1ad4289874092cb 0xcac0ff837a9a13 0x23ba685c37302f2)))) (q (q (q (w 0x1eea5dfc391177e 0x6742c947bb8c6e 0x19f4674419d8b02 0x2bf42588bb899d3) (w 0x34444de4afd8a9e 0x3456284880e9a27 0x2bd437a4d21914a 0x6242ee89ca95eb)) (q (w 0xc36140830c9397 0x9440f183411e21 0x25547194d258d5a 0x2592695c47712ab) (w 0x212c3f4885301d6 0x1f0c4c148539092 0x30b20a2c007028a 0x27d468247c3817e))) (q (q (w 0x30b6097834f0642 0x2b8269dc52f0aed 0x1d445b44d3d869e 0x355e24b87c49a97) (w 0x1d3e64b8b430e9d 0x31526aec42910fd 0xd346934c558722 0x1f42693c52b0cf2)) (q (w 0x5b26afc7d7177e 0x37146404d658d5a 0x3f6a640c7e51fba 0x37144774d6b80c6) (w 0x9cc4454d7b83fe 0x35fe794888c9afb 0x26926aecd5d0c29 0x14043a04d838eae)))))) (q (q (q (q (q (w 0x3e844b8888c9b0b 0x35ae0018d6a9b1f 0x208a6c9c33b0f8d 0x307443648239b32) (w 0x222a447c88f10f6 0xb6c41389a90426 0x1b241de42139a4a 0xa5410982db0d5a)) (q (w 0x84c1458b728427 0x1ab4682831c8427 0x84c1688dd10682 0xef648f82708427) (w 0x2cfa364c6bb162d 0x1ab44f1862b09ca 0x247e2aa888489cb 0x2d4227860f050d))) (q (q (w 0xccc27f85910ec2 0x155c16c8e22816b 0x2df405a894a850f 0xccc4d482bd050e) (w 0x215440a81251162 0xb643fd40b58426 0x2b0440a80b502ee 0x3c3a05ac76d123e)) (q (w 0xb647798089197e 0xa1c1688e1a850f 0x213a143c82705ae 0x3e845b542d18426) (w 0xe046ea8a1b0112 0x1db405a825112b6 0x3744168829f09aa 0x84c413876d050e)))) (q (q (q (w 0x35fa05ac2171f66 0xb6c05a42878806 0xbd444740b59116 0x21ec405829f024a) (w 0x2754139884b1126 0x2d441386ad1352 0xd5c1aa82d18426 0x2dcc2aa85571366)) (q (w 0x64462542d985b6 0xfd4111844f8b4e 0x1f544b8807b1a6e 0x2f64168476d9166) (w 0x1db416b818f196e 0x1aac383874913a2 0x223414f86f511de 0x26ac139884b10da))) (q (q (w 0x209c2ab855505b2 0x84e16d8213016a 0x209c44586cf04e5 0x209a139c5eb016a) (w 0xd4c67c42d19afa 0x84c35689ab15f6 0x3d14595421384e6 0xb5e20383f484e7)) (q (w 0x125c16cc0eb08ed 0x247e0118e9c8edb 0x17d24a5c1af104d 0x1dd445249a998fe) (w 0x310a4d5c1b70eeb 0x23ac44f49b384ee 0x27e60c689f893c7 0x311a560ce590bce))))) (q (q (q (q (w 0x15921c3c3870ca2 0x9843034afb892a 0x2dce2a686ae962f 0x50c046810502e1) (w 0x310e0d6882696fb 0x204c230882909dd 0x1f0c0b844ef8aea 0x311e2aa84f49053)) (q (w 0x224f1c9e3104d 0x351c7268c7f9926 0x84e10981fe997f 0x2332692c5551b39) (w 0x19e451d48cd8aae 0x15be323856e9477 0x34f2618c5551861 0xef42724d3d8cf2))) (q (q (w 0x13961c48544877b 0x206a291c5230e29 0x1adc2ca4545800a 0x1ade0f28c228b2b) (w 0x204a38ac6791859 0x154454848138a9a 0x23a61b888e89037 0x33b2611c6b51985)) (q (w 0x1aec07e4c2d8d7e 0x4ce33e813281fb 0x2f6a523c67d148d 0x19e44844bdb8d62) (w 0x1e2e14f878a9213 0x1d82661c1891ad5 0x1456647618d6a 0x33e19780ce959b)))) (q (q (q (w 0x3922197c29f1a15 0x19fc0a24ced8a9e 0x37e1dd80de828b 0x178a100c2090401) (w 0x1ad456f45e39582 0x2b7e3608b8c9583 0x30d2360c6c106f1 0xdac1bc4b8d827e)) (q (w 0x167e12d859e986b 0x2eca685c36b1fc1 0x6244c04bb38d86 0x28360ff8a0c9303) (w 0x10fa32dc9070cb5 0xdac5f6443f853e 0x231635e88c486d7 0x92234cc17d0d31))) (q (q (w 0x154435342498d7a 0x241e2a88d3a8d7b 0x2ca207ec65f01f9 0xdc411246b98d72) (w 0x1eee35887ba844b 0x2e0a0a3c1471635 0x40c50a4b1b8d7e 0x28562a88f3a8207)) (q (w 0x2602594c08b1719 0x153c5dc498184a6 0x196e32f865a9707 0x5aa34cc6c30d31) (w 0x11d25c6c5550262 0x12543644b7596ea 0x2fb6451888b1773 0x120269dcbdd0d41))))))) (q (q (q (q (q (q (w 0x264c0db461d8c3a 0x35ae092880a9327 0xb42109c2131325 0x228c10981b7016a) (w 0x84e20e87e0816b 0x19dc5e4841100b1 0x31a202cc8130a9a 0x286c1c042d186a6)) (q (w 0x229e453841184a2 0x766107821103b1 0x2d42a889b51355 0x12c23349939ba2) (w 0x136c0908f1c88cf 0x154405a49ab89c6 0x213c17a880e816b 0x6da17ac6ad10fe))) (q (q (w 0xb6c4c980b51316 0x202c58d8810816b 0xb6e33d8b72836f 0x264e3ea88b31a19) (w 0x236c6298d091ef9 0x17362e085cc96e7 0x3c1a2e0c5c11215 0x3aa45554c699f6a)) (q (w 0x1e5c6ae4d0d91b6 0x314c27f87ee9abb 0x11ac2b48567092e 0x226644c884a88d7) (w 0x5626bec1a5031d 0x1b740c7405f80be 0x6d40e38a4c9b2b 0x4ce1a78132838f)))) (q (q (q (w 0x1a726cccfbd104d 0x26fc4304c199832 0x80c11849bf909e 0x1d863b088a49b3b) (w 0x34a67ad8d29161d 0x1972454cb1b1151 0x844587446188c2 0x13fc4454dbd9eb6)) (q (w 0x371e12c8dea9b87 0x6242c18e410751 0x6400a82348753 0x373e25387ea8033) (w 0x22aa6e8c64f1c15 0xe442394dd79586 0x379e2d088949bbb 0x13d627a8d1d09ed))) (q (q (w 0x31be22f88b718dd 0x11d441d80eb0fe5 0x5e43ea4d1d9bba 0x1bce379880b10ba) (w 0x29aa6f5c40310c5 0xf4c0234a6b88be 0x4e448a404787e2 0x3de420c874e9bdb)) (q (w 0x21c0198c1e8833 0x1a9c5488a52810f 0x295479c46a78a5e 0x17fa3a7cb4319da) (w 0x31bc5fc46918d22 0x1c7c5104a538b7a 0x10a44ac471f9692 0x380e2588b82983f))))) (q (q (q (q (w 0x92e03d82470495 0x172a704cf850d49 0x21822e5c3b90bfa 0x1ab42ba45fd86fa) (w 0x382e104820d0d46 0x384629585271c21 0x15442bc4e159c16 0x62470a85cb1c4b)) (q (w 0x37066e088a08b97 0x1c2270acd031079 0x172c70586730d1e 0x1a3e2a885748b97) (w 0x29e2705c2b5023d 0x6341ab83810b96 0x17745144e31816a 0x2a7e3238a9e9453))) (q (q (w 0x320a71bc49d1585 0x9ac4ec4e458352 0x2d41ac8a789c93 0x221453187ee9c9f) (w 0x1f62531c1ff10d6 0x19e43844e51880e 0x383447085789caf 0x109458288d491c3)) (q (w 0x1d7c0928b490656 0x2f12582c29f11de 0x22425e2c6ad056e 0x337c44848a99152) (w 0x5e40be87fb0fbe 0x24141384e0d82ea 0x4941958b5e9cb3 0x3996528836e9cbb)))) (q (q (q (w 0x39be44881850fbd 0x5ac0b385510112 0x142ab8da89ce3 0x2aac5e688da9b53) (w 0x2fee3058bfa979b 0xc7c19082911a09 0x30e423a4e738cfa 0x2aea61cc7510e22)) (q (w 0x3d6a73ecdff07c6 0x2bbc740466b8cd6 0x1fc40be87ea9d07 0x60c1444e878fc6) (w 0x5d44054e839d06 0x3a1c741885d1d13 0x3d6c698835e9d07 0x236a1afcbb11b7a))) (q (q (w 0x14d40064d31892a 0x3a2e64b85769d0f 0x3c5c6a180f1131d 0x3f5a4c7cb111e56) (w 0x335453045538aa6 0x19ae6de866a9d1b 0x258a749cad50de5 0x3db45af4963867e)) (q (w 0x18dc6814e9591aa 0x2ff627f8bfc9d2f 0x236a73ace750469 0x2b5274cc4050302) (w 0x3a8e09885551e0a 0x47a754c0b510c1 0xcec406411f88ae 0x8e447c4457913a)))))) (q (q (q (q (w 0x35766ae8adc9d57 0x3ab647788db1e11 0x11d2759ca3d11f1 0x1472f4eb78eae) (w 0x3aee23487d49cbf 0xdf41bc82391e49 0x47e22e811e9d7b 0x3d0406380c31501)) (q (w 0x7fa14ac2951546 0x153c54a445d8d9e 0x153466a8a888d9f 0x2a262a88cde9503) (w 0x23e254ac08b104d 0x62c13a4aa3848a 0xdcc6e288f884eb 0x6c47934cdf848a))) (q (q (w 0x24bc6164d119a22 0x10a42ef4ebf91d6 0x4b404081688bbf 0x3b26497859482d3) (w 0x391c59481e91939 0x1f641278860993b 0xebc30e8ba69c8f 0x269c2ab8a990716)) (q (w 0x39f45f88b1d161a 0x12c42bc461d8b7a 0x2c762c183ee9533 0x330a037c06f14fd) (w 0x305c4444a7f8102 0x946208bea982f 0x6bc61e8d610042 0x257c1558d789883)))) (q (q (w 0x840128b09046a 0x30f41878d611a26 0x27c46b04c3d835e 0x169411b802503d2) (w 0x30f62c28c3c804b 0x390a661c5511cf5 0x1ab41918237059a 0x344e0f4808b0006)) (q (w 0xb2418d834b1865 0x7a475c8d13130a 0x3a72619c12f0116 0x3a746198a071a72) (w 0x1d73 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(6,123160269013145),(12,96768768417927),(17,12550848575),(18,69823804853335500283633806),(20,891813343278465159),(22,693273021171880193123770572810),(24,123159598211216),(28,8855274904080005603375),(29,114910240563337),(31,109961364504713),(33,138553095626845),(35,100948737437589397385576518),(44,9335137992517053276377),(47,623988277804297955955510034580),(55,8117490736470296862868),(60,82209907429036952849022983),(67,53199193202678539496857735),(72,130303873360038),(73,500916914189722934589693033385873897816104),(74,65591937160266257146192015),(75,12323460919185893883918),(77,1824007880823758854),(87,846853145309220565352855535686),(89,117580801518802893183246351),(90,1581239),(92,121508115734677),(102,17833685210871661313736710),(103,126034796605192810220724249),(109,106114953085081),(110,4462655056206179551408873255616652),(111,63173790476715710720688274),(124,824256600088977543),(125,8191322754810400415879),(126,8486502173637977514081),(129,8486502191233452327059),(139,8539466439743022005193428015923222),(143,959382729375531144),(153,9335146978822566682758),(154,8966117539901095518355),(155,1008889889078911009),(158,74961887318280646809354337),(162,999919526350274707),(163,619043167846117597220361592971),(169,842269899086766219),(180,999885439006548107),(195,222104838832168),(202,31131758528153741401669642),(206,108211921663780484565819399),(209,10847144907794660253719),(210,1139548159443640499),(219,72543814020832696903925788),(227,76171219006796747169390726),(229,109962371203209),(230,8597020504648110669993),(234,1130522268155568263),(235,15637840044),(236,72845455328593169156866193),(245,999901383535984811),(252,1585329197751697440),(253,1414190210337841178),(255,1572993),(256,9335174000420800831661),(265,9298244504368895197200),(269,3288653839),(271,4722645732437975711782),(274,4722830383870988599310),(276,869298093920968847),(279,5111642646223656232253289531670670),(286,614090803521227667738425557089),(288,557140120736047996190571241612),(292,626473225859240709792364740640),(293,34155954825249610090799121),(294,7674638254518985408651),(312,133605495619799),(313,9187573055923462873261),(314,1080969475833340048),(323,72543814282076662012780625),(324,8043645193034236928064),(330,75566829861467523177210039),(335,516155),(340,17833685210873310782750726),(342,1094497319091937461),(348,67103500510853794400239756),(349,576496490592567328),(360,9335178534809304047797),(363,1504264402646474766),(364,12617969311017995788313),(365,16309297371),(378,73450471771332580641603709),(380,136351657074840),(383,999917878961627271),(384,9335174030110903509197),(387,1414163272303001642),(388,1414163272303001626),(389,1414163272302936090),(390,4722884429266077171738),(391,1761343),(392,604188189569231917139658973359),(407,292766414593564689),(411,37782510950181813489213480),(414,37478951172067865624117276),(431,626472924476808984062875590812),(432,73753441132048326315131060),(435,599232500440088165882096926854),(436,8782600290678451883182326737420302),(437,15975456864322124636192),(438,122060488958091),(439,122058072866969),(445,4722659250934311682080),(449,186372858675272),(451,1139547609620979900),(458,9187519002281500024982),(468,8375659577962686439593),(470,127243279833567804797796360),(473,85772108046369),(475,1126006022265495725),(478,1099011914909606109),(480,1049465169229701254),(483,8523395679382683443335),(484,8302021236950171861131),(485,14832845003),(488,38689205305888334693007386),(491,7707632599820903830486333428211784),(492,562985691509030944),(493,9335178533709792256157),(494,119857236893723),(495,9298023790046486437952),(500,123154966519841),(503,9224471048769685110966),(504,183623811153990),(505,183623811153934),(506,183623811121166),(507,183623408467982),(510,1657393389933232205),(516,279803768429039432424491483185),(517,8043645186437167136801),(520,106114617548942),(522,136353803935833),(523,1085495065290580110),(524,1121520017172832401),(527,122607761047606),(533,1585333595798208585),(534,916177787583101432530488442964),(535,106113409425553),(536,15906463915),(538,91282385720947998554710030),(539,968391032034115718),(543,15790989423585834524704),(551,8264614275765150212135),(554,1504334223447212046),(555,9298194926832661831741),(557,1135041812513841332),(558,8657961057),(560,1135043461982658740),(563,465519862226156918735029526667),(564,576496489585704977),(565,7140032168157253376597763792961568),(569,1540279456911474758),(570,1540279456911474710),(571,1540279456911376406),(572,1540278906820018198),(573,623996740321928747607938793624),(574,14564253847),(592,1837521980254421017),(594,9335174030110903435433),(598,119311441690777),(605,1121528813466951794),(607,1826902),(608,9335174031211086225629),(614,1117015867454570648),(616,1126021965251305626),(617,75264598474125007253766312),(621,1558296054712647754),(622,117657945710681),(623,1558296054712647706),(624,1558296054712582170),(625,1558295504352788506),(626,1139544312495481045),(627,65289816381322892860866696),(629,8966135555948537143477),(630,8043645190835213647905),(631,626473226782122924359838040283),(634,619043167846117597221368316050),(646,1837521980522823709),(647,6899893027718841901198),(648,79171347292193),(650,105563586494497),(651,37480131907821365445066780),(656,139103053766856),(657,9335169527061702992077),(666,8486322025807343861928),(668,1135030266232520860),(669,999919526753034397),(671,123158188392481),(672,4612208489316584243260),(673,7140032177224344669734709418975264),(674,1035948325248360595),(675,544971292731113504),(676,911161652310523858267926855728),(677,1504258906229702670),(681,1094495120403849351),(689,12987084341976316444752),(690,12987084341976316444704),(691,12987084341976316379168),(692,12987084341976047943712),(693,12765664862997775466522),(694,9224462011331243327658),(695,1139547611231699154),(712,316941969865886788397945847837),(714,1441220604597854240),(719,8892371099301103132841),(731,11438017216840095686703),(732,1013424275099574408),(733,106111194562672),(736,69521278372098009280790542),(738,136904701657257),(740,9335174032310597427345),(741,9335174021313803460781),(742,38689795655747386485121038),(743,9150666051479267508390),(745,1126033512673271955),(746,37783396483989687744757812),(747,76473782557168813540286636),(748,4132561606655254822952),(751,319423290110645817527809531926),(753,8929305125891811532982),(759,8043483061248158343201),(760,2596433184796258281169245700333590),(763,1085466478122492072),(765,15906513073),(766,11806780968675473489952),(769,14899962043),(776,27112816739),(777,999917324843294791),(779,111829881506892948957519927),(780,83569393803297),(781,8191048005542827139206),(782,9187573055923462791344),(784,9150593984536695742522),(785,105563317608481),(787,14757935755252007075892),(801,8597218666330316988586),(810,1139545409590984885),(811,75567014414489848808702132),(813,76171255940843675956478014),(821,1139547611231650008),(839,15101296856),(840,1130536013192208592),(841,1094477526070542490),(842,7084369463005371957271),(843,76473745663672971553325268),(844,53330676506653),(845,4243021385370123419674),(851,9335156006915696853149),(852,122060489253019),(853,28455206974),(859,132502896615563),(860,544997684231733310),(862,139103322177693),(864,11806425149670295044128),(866,213856219643910),(867,8929224050653896237191),(868,4464634536726975152160),(869,34456525915544702910005266),(870,72845197015616696140071048),(871,123709488234649),(872,224853617901608),(873,3449143),(874,3023169),(875,1040434330542071963),(876,3547451),(877,37783396492987539606962226),(878,12483682473),(879,15099715607),(881,12323460986806127427598),(884,3514649),(885,3547417),(887,842267148361449518),(888,139104395731097),(889,1008911880117420065),(890,28992077886),(891,213310893555784),(892,3187043),(893,102814740201606),(894,162181455118376),(895,3350823),(896,164378196393990),(897,999903033608749227),(898,136900741759129),(899,3547439),(900,2048225),(901,9298276025712023183453),(902,1080969473349263407),(903,824254950284607626),(904,3383607),(906,139101174456477),(908,3547447),(909,8377254210081223103721064366563357),(910,3416379),(911,2332704912893258541233834354253850),(912,13208332681419566800943),(913,122606016217116),(914,1441220604597854256),(916,8191142583334293618822),(918,1139548159443116093),(920,3547457),(921,3285347),(922,3210111812980367835146),(923,3318099),(924,220457719136328),(925,222656742391880),(926,224306009833544),(927,4612122917624927993888),(928,4722803382616404246560),(929,284754017687187866719820660761),(930,127008090284167),(931,3481935),(932,3514703),(933,869293695941566632),(934,1824024375511933004),(935,1013431976378736785),(936,3383639),(938,2596433184796295188168745448374294),(939,3514711),(941,27717009467),(942,27112915043),(943,3514715),(944,76166606717246485918351392),(945,9224466535823470682259),(947,86321730297995),(949,16913399937),(950,12618009843414642122777),(951,11585118278274758623261),(953,968374537145081902),(954,16913465473),(957,123706803404945),(958,3449191),(959,3481959),(960,8191300207120281772121),(962,127008761258150),(963,6862873421734660751393),(964,4132561611054912176172),(965,11806492703664504045597),(967,2213875031463086571546),(968,4722830383871055749134),(969,1008911879848984609),(970,1135011022429847708),(971,3416435),(972,3449203),(974,999917327058444433),(976,126447528566823),(977,1080983763846643793),(979,8302034749397180588172),(980,968374536943911051),(981,1990875),(982,7896026202252887867535),(984,626472622208456089758114152605),(985,9224218816401005461676),(987,1013431975909359769),(988,123709018415257),(989,4612231017211466842174),(990,28186771518),(991,5132068673496845605837259496849564),(992,38689869442725882091987006),(993,1126003273486229651),(996,76171514204273410609610896),(1006,9298248963432396005392),(1010,864786796167815192),(1020,106114617417881),(1033,139103322202320),(1036,1253439),(1037,15101296841),(1038,837765749099610250),(1040,12765849511132521971771),(1041,8264925057129149480993),(1042,116008879775878),(1044,75566054927062595078873230),(1045,702645114417717281),(1046,106114751733806),(1047,9297816617319285096494),(1050,1004402780179947574),(1059,8265105217604838694970),(1065,329430553985376263511570144170332956057632),(1074,122060220276871),(1079,8486466127797655748697),(1082,11437499275394888933414),(1089,67103500542411981100499098),(1095,4908897787115657044932762364526618),(1100,8265006138415116664865),(1107,869291496851177614),(1108,74962256262134682551304224),(1110,8892344075504718651545),(1111,118209245290641),(1113,8264925050529462878257),(1114,13577348635934461534225),(1115,14832836817),(1116,9150621011627119288416),(1117,9150621011629736509529),(1118,9335147007962846298293),(1119,118210050474118),(1120,3449209),(1121,3088705),(1122,596758433233301089616807837728),(1123,1040432131049119914),(1124,137451504312490),(1125,1085494518957400233),(1126,133605160050835),(1127,36574175471427284195606553),(1128,62871669594184056575180936),(1129,27717009470),(1130,576493741612089370),(1131,576527280542253118),(1132,1013431976446206097),(1133,4722803380417380991008),(1134,8892344075503913148561),(1135,93695994050526330417889302),(1136,9150666052578712469672),(1137,9150666051479267909830),(1138,111610229284998),(1139,117651435364375),(1140,11142297321521979711530),(1141,1441214007527989280),(1142,8855419025868775497821),(1143,28723642430),(1144,8855301932278463569979),(1145,12987016787981636935697),(1146,1044962122311065646),(1147,123158188458017),(1148,576496490592469024),(1149,1094477525801844870),(1150,118209782169742),(1151,1657403835293696065),(1152,1085463728604979342),(1153,9187564043226314383574),(1154,1094495120404332698),(1155,139103322112157),(1156,9261387053816064991401),(1157,12323460989013405073422),(1158,1139548161054187691),(1159,2629947),(1160,15100723342),(1161,106115422855313),(1162,1126023616598876314),(1163,1044962122311065775),(1164,9335178538109382574258),(1165,1085494517279613073),(1166,619045284241096703514536198294),(1167,1491007),(1168,842269349062525062),(1169,75564800543959785588080774),(1170,14429659278),(1171,122060220350617),(1172,968384431072116872),(1173,96718788228420168709439520),(1174,3514721),(1175,2892097),(1176,139101174177937),(1177,1008927827197239452),(1178,1139543211977195736),(1179,139101174472872),(1180,316941969902793790644325449754),(1181,1085491220154384537),(1182,76171514199764864320585902),(1183,10537361542),(1184,3099395317540793450536),(1185,139103322218696),(1186,1139548159443738797),(1187,12953419929),(1188,1094495120404390089),(1189,127005875298350),(1190,38688024574640084908032014),(1191,8043428983966091452445),(1192,14698111110),(1193,1445689568937787414),(1194,1544797898066550806),(1195,3449175),(1196,38690090862199362336251929),(1197,106114617548957),(1198,139101174358189),(1199,1040432131183337622),(1200,16779010195),(1201,9224466517679649759386),(1202,2596433184796258276661797782233110),(1203,8043645193034236903457),(1204,1139542660073611445),(1205,9150566911255912357917),(1206,12322888965331752198158),(1207,8191196625979797807246),(1208,1008885488952279121),(1209,12550627462),(1210,122057535996043),(1211,122056328028307),(1212,122058341294227),(1213,8486502173638849773596),(1214,56826413423925238221193362),(1215,96718788444595699803717679),(1216,6457139632106493821062),(1217,9224371956382669422730),(1218,999895334879674507),(1219,999901933358727307),(1220,105565331505215),(1221,16644964481),(1222,18136064257745605194104854),(1223,1085489567732277393),(1224,842273747645841542),(1225,6125842350033990642884360758747174),(1226,14698602643),(1227,999917328869826583),(1228,1139543211977187537),(1229,3416411),(1230,34760417753075723381850138),(1231,34760011924706101771681818),(1232,1139534415615697111),(1233,9298280537558256320614),(1234,103371644061172647422779414),(1235,1139547611231748312),(1236,4722875446807511941168),(1237,104579020079579251822182474),(1238,1139543210634641553),(1239,1085494517078286505),(1240,1139516820677845160),(1241,604182447244844245856861970483),(1242,139104395731117),(1243,91282754466612317631332366),(1244,9150679559528766914738),(1245,1044962120432017583),(1246,1040432130981970062),(1247,1135012671697158205),(1248,8486340029205837258813),(1249,138548934615101),(1250,13208413754460270542886),(1251,886434589406704404525478527023),(1252,8191327264458348347539),(1253,9335169526511208628397),(1254,8301998703555315351686),(1255,132505715417264),(1256,3481969),(1257,999895334879584279),(1258,1135030266030686301),(1259,11806492703663698739217),(1260,1085494517749383337),(1261,75566792796825545340256426),(1262,792727552393306248),(1263,1135039612819210412),(1264,1135039609061081257),(1265,1441283833831366688),(1266,76171477306276163790143656),(1267,1116998272919380136),(1268,136352328237229),(1269,864788446912544912),(1270,136352328163480),(1271,576527279736946750),(1272,118207634555014),(1273,14429642890),(1274,137451504312474),(1275,14429937839),(1276,9335142475223409205418),(1277,842272098110193806),(1278,9224214307853307166858),(1279,1013431976446304467),(1280,146092642405521987571854491654),(1281,13872528070710057959509),(1282,1693419988130209817),(1283,12282159242),(1284,13651153631026661179442),(1285,837765749099577482),(1286,72542633429216929308672062),(1287,16980533463),(1288,619037725761175159315569762355),(1289,869292046472192081),(1290,123709554925713),(1291,102816619479187),(1292,1139548157295632477),(1293,103915594293390),(1294,96218677321870),(1295,76473782579687914745856205),(1296,11585073225236054728730),(1297,96768432914478),(1298,626473224678613065227280302128),(1299,562985691509047338),(1300,9335137995814782705837),(1301,11437765008664094498866),(1302,76473745654651475627057297),(1303,74961702850856957110714520),(1304,9335151511560124850348),(1305,132506252443793),(1306,1085463729074913426),(1307,1094498969231794357),(1308,1008892088639684641),(1309,1139544860908855483),(1310,1080959577744744497),(1311,8486322008206566809616),(1312,6862891440529069260833),(1313,8486502191235264069766),(1314,15101264077),(1315,8965964399368870363290),(1316,122057267462283),(1317,8191349782456284315798),(1318,1135039612752101545),(1319,13624746122),(1320,14966702233),(1321,76171514204273961841959112),(1322,123709622509772),(1323,7084401006900703273116),(1324,136904298930380),(1325,121510196510920),(1326,9298280542513307254996),(1327,106115557032093),(1328,123709890977992),(1329,931005870987166365753912754266),(1330,9335178535360402260177),(1331,1135044011537080521),(1332,76473782584190413452181704),(1333,9187559539076595622088),(1334,999894786331992218),(1335,8486326530506415587462),(1336,1040428282691068039),(1337,12953493680),(1338,614090802156015483349516877968),(1339,62871522186868501603516555),(1340,9150454358654328406168),(1341,132506252378321),(1342,122056126636171),(1343,792728652374745227),(1344,1013430327178371217),(1345,1085491220087234717),(1346,9150598492536249622680),(1347,15100698766),(1348,139103321661585),(1349,14429667481),(1350,9224241334398806737050),(1351,118210050629785),(1352,123709958095049),(1353,76473782579687914410311897),(1354,9597706286),(1355,119311374540934),(1356,1121520017173307600),(1357,123707608735891),(1358,1139544861244612796),(1359,1139547611231617193),(1360,1094495120403939478),(1361,4722875425365827117088),(1362,1040455773166362759),(1363,1013431976714674321),(1364,563016481593032766),(1365,4722803382616941117472),(1366,4722780864068645797914),(1367,4612122917624525439038),(1368,3357685765020355543046),(1369,9187491980683735875734),(1370,11806479192865823260701),(1371,138554371711148),(1372,2332717292293872877564855278870554),(1373,1121528813870252208),(1374,69521425977625283500105928),(1375,27506272503542194532073478),(1376,4612122915973915475997),(1377,1020135437826175646525613916192),(1378,8117274542246028517515),(1379,8523206506205483950226),(1380,16309272763),(1381,1139544862452711644),(1382,1035949972368244883),(1383,13208337187767973240879),(1384,109960827576454),(1385,79171347030045),(1386,14698127502),(1387,84672462856331),(1388,626470808192523857961066045641),(1389,1585333595798052896),(1390,27918336062),(1391,34155991687204314250870816),(1392,1126003273486450845),(1393,79169199677487),(1394,72844901764127625510502540),(1395,123153423212631),(1396,576494840855281686),(1397,4722758330125778305049),(1398,999917878962176135),(1399,3579082729848245305369),(1400,98967926202513),(1401,999917874800918663),(1402,4722645736286467702806),(1403,8486502191785355919560),(1404,9150422813660022513722),(1405,106390195037559124419862560),(1406,9187514500331140153544),(1407,1067476821644869837),(1408,37481017459623294560436276),(1409,13208413754460270772294),(1410,5071204108081041889891029671698461),(1411,15503999145),(1412,127008761110697),(1413,1044962122311319752),(1414,1121530463808970968),(1415,1139547611231781084),(1416,122057535963281),(1417,105563586043937),(1418,891425031574052344718489616454),(1419,1085495067505189009),(1420,9799082127),(1421,508960090112901152),(1422,9224471048769953546422),(1423,1139544312227045589),(1424,123709958037712),(1425,9224241334399142174874),(1426,1126006022265520285),(1427,132506990280809),(1428,1126002723260850315),(1429,1121528813870252205),(1430,9335137995815923720368),(1431,4611978786491248934941),(1432,123705394077835),(1433,1396151622304153638),(1434,7708172398800220013494626989596701),(1435,183624683593798),(1436,999920074092609675),(1437,105565600006207),(1438,103915929821352),(1439,75566866831521262576779476),(1440,459421589025406982),(1441,1013431975707648145),(1442,12323397936965328486480),(1443,38689020838445948128845853),(1444,12765561280206010277917),(1445,436884901674221593),(1446,4612231017210392854588),(1447,8929174493463661822102),(1448,127000640020519),(1449,981886983818403975),(1450,9298280541963484373200),(1451,9224371956933028634651),(1452,9334894772295564476554),(1453,75264192533143952200892568),(1454,102816619389079),(1455,576493741612023834),(1456,136902151143596),(1457,16711688364),(1458,871584746666182607667114770464),(1459,4464548963385447268384),(1460,12618009843415447429145),(1461,4464548965584470523936),(1462,316941969755170285812015431697),(1463,27506272508045244336586758),(1464,3357699280767241740306),(1465,5111697105610750441275393653063712),(1466,344407298161287724538416036308079100559382),(1467,4722884429816101527578),(1468,9664061455),(1469,33853797224871843798065196),(1470,8191340759862054609031),(1471,1657386792259166225),(1472,1085473625753395357),(1473,8486515705333084250312),(1474,132504104689837),(1475,139103322177681),(1476,9187564043226314358984),(1477,999917878961135639),(1478,14698127510),(1479,7140032177226632102037444595818528),(1480,999917328870269063),(1481,103915929870504),(1482,508960090381549630),(1483,118761685926041),(1484,139103053611165),(1485,12765583798204147130397),(1486,1666456664415027250),(1487,132503232192657),(1488,11806353092076257116185),(1489,594258372572334214981888966718),(1490,599232500440088166436014022856),(1491,1085494518957662409),(1492,1666456664482406450),(1493,132504104698001),(1494,132506990485680),(1495,1085495067505336465),(1496,1139544311555612853),(1497,36574175444400737622671392),(1498,9150548933144977547322),(1499,1135039612752502985),(1500,4464634536726975143968),(1501,106114953126033),(1502,96768431890447),(1503,4722830402015614976022),(1504,75566792792319196128297106),(1505,1135012671428460607),(1506,139103187992757),(1507,9335174030110903509175),(1508,1085491220154384596),(1509,73148535446313658018480273),(1510,539789010548629577706706026528),(1511,97318457401499),(1512,132506252443863),(1513,8929224050653896777929),(1514,12987084341976249245728),(1515,619043167846117597218147025034),(1516,139101174341777),(1517,13872514559911175839769),(1518,139100906021032),(1519,72544146395566073649102998),(1520,1139543210836074669),(1521,14899429391),(1522,8560329705972183711912),(1523,9335178535360469369037),(1524,8929061901822569136274),(1525,1089998115900416135),(1526,9150593930654317731872),(1527,9187564032779745624237),(1528,136903762043084),(1529,1139516820677787793),(1530,1044962122311344342),(1531,136903761952921),(1532,76171514204273961841959128),(1533,9298280541962477576307),(1534,37783396411922196894187582),(1535,119857237205085),(1536,842273746773524627),(1537,8228090130622240235674),(1538,12765664863547799822362),(1539,136901480054956),(1540,9298275989428407902297),(1541,132502963167313),(1542,225331384385906642157557702662),(1543,225331384385906641607801888774),(1544,9298140877039728304144),(1545,8892393620597372199057),(1546,8043649714231150592016),(1547,8486511163792654278743),(1548,1139548161054572717),(1549,132504104575133),(1550,38689869393186286123597850),(1551,316949224343263281998092230681),(1552,9335178535360469106861),(1553,12987070831177367224352),(1554,9150589446846235230297),(1555,25390246441294180282368039),(1556,557140121031213908621675118728),(1557,96768768565387),(1558,1585329197751664672),(1559,76473782304935897252315304),(1560,120960977551547),(1561,842273747377561739),(1562,11806492703664571277344),(1563,1842034374364004401),(1564,1022573837773095336523359248406),(1565,37782510950181812616658984),(1566,1089998115699023935),(1567,127006881923177),(1568,73148535500382694821781679),(1569,100616522227758),(1570,9224493566767822184658),(1571,1126020867820175514),(1572,9150593952648576835612),(1573,8560298147783671210055),(1574,136905372598441),(1575,1139547609889472693),(1576,1094477525197996179),(1577,9298122867041077305433),(1578,12618090917005437362198),(1579,1089990971155439762),(1580,623994626140743596438015156372),(1581,792349332072929274772731707424),(1582,12618090910408166268950),(1583,12618090910408166268998),(1584,1089973376687325319),(1585,122058072866963),(1586,16980361403),(1587,1139547610023706832),(1588,9298280541963484111024),(1589,9335178534810377748661),(1590,10402971711),(1591,1085495068377948360),(1592,9187582063123053093072),(1593,75567051289957547115929773),(1594,132503030800430),(1595,122058072858766),(1596,37783396502006285545832488),(1597,1044962122311319761),(1598,76170628670473785845645468),(1599,120406322323590),(1600,67707741969669577639665727),(1601,74962256293718162515812518),(1602,80274080784518),(1603,9150404798711757217846),(1604,1932092074401251350),(1605,114852675792881974466011165),(1606,1004405533187612826),(1607,851283145454321821),(1608,103916399558813),(1609,14698029195),(1610,1747432393037717551),(1611,123709890822301),(1612,11806492703664504217632),(1613,1819489987075645487),(1614,75564763596412498111193222),(1615,1126002723327918234),(1616,4722888963653842223154),(1617,72544293802866782663671952),(1618,1126033512673779925),(1619,7674638264415126954119),(1620,123707608768647),(1621,981904030141407378),(1622,8486322025257252274310),(1623,4868328016752475135566624815448204),(1624,122058341326990),(1625,123707608768654),(1626,76170370100764090078830625),(1627,106114483200145),(1628,1094478076094660755),(1629,1121529913046163637),(1630,1085491220153868441),(1631,122060488777873),(1632,136905372475579),(1633,123707340333203),(1634,66498447057536491931697290),(1635,85221950218374),(1636,10403111055),(1637,106394622792077815088644128),(1638,9150670557827942441133),(1639,15975159617400802197518),(1640,1103501218603778216),(1641,1089987120515678387),(1642,1013431975439179921),(1643,98416425255046),(1644,75566829861463123251609746),(1645,130304208887976),(1646,837765749099683982),(1647,576522879072854048),(1648,1094498968963571890),(1649,73450582456316567458594962),(1650,75566792792319196463841419),(1651,6863013050368560021639),(1652,9261310487121888723118),(1653,8523413684433464967302),(1654,123709488234700),(1655,122060220252295),(1656,1657452763560812561),(1657,96718788228419618215272465),(1658,14429937811),(1659,1040450824424702118),(1660,9335178538109181067445),(1661,599232499111764944048062873734),(1662,846779546430947482),(1663,16980533470),(1664,12214329398),(1665,111829918476942290041921591),(1666,106115490021547),(1667,1396179110363324454),(1668,4612122911575868964893),(1669,792357796324418884869007204384),(1670,623968933220035436399846473760),(1671,599232499111764944048062873743),(1672,9150666051479267565703),(1673,8228090130621837557899),(1674,85770296336475),(1675,139102919409821),(1676,963870386017198219),(1677,17833574512392270791196678),(1678,103371643899063401802555474),(1679,8486511180284925698087),(1680,138548934844507),(1681,1121528813870399654),(1682,14698340499),(1683,1139534414541709485),(1684,9335174031209676570792),(1685,34759864332729216101965846),(1686,1859699),(1687,127558851911719),(1688,38690090776630969282052128),(1689,1121528814205796553),(1690,869294244422115472),(1691,13577380161131920097297),(1692,122058341326998),(1693,9335178535359059812520),(1694,139100771729565),(1695,120409074057386),(1696,122057535963271),(1697,122057535987847),(1698,981886985562701887),(1699,14698094739),(1700,12215238719),(1701,15237447501882203758617),(1702,11745247375),(1703,842272098110234792),(1704,75564800543955386132217990),(1705,9224218816400871252141),(1706,133055739748507),(1707,5608458770086332391440),(1708,6936818044360979538062),(1709,9150287705671201398812),(1710,65891180057960944199254066),(1711,569517100915863111477770764304),(1712,1040455773099180166),(1713,1035945574924869696),(1714,16845586574),(1715,9335178533710866120880),(1716,8855139800492855271457),(1717,8264843959346414444571),(1718,995415378779332754),(1719,13872496536165609562177),(1720,122058072965267),(1721,999901383603069070),(1722,1089998668676251814),(1723,9335169526511208620205),(1724,98967926169768),(1725,28724166703),(1726,9335178522162168692904),(1727,8855446079355061403737),(1728,1040455770549117063),(1729,129665780637790831972638742),(1730,38689205305889983960449053),(1731,1008891537675518010),(1732,100616858042521),(1733,869293695404581009),(1734,102815948431406),(1735,131956428898385),(1736,118209245290631),(1737,5756032738067560767504),(1738,102266662412460),(1739,1914087023149891622),(1740,842268247806033966),(1741,118209782104209),(1742,851277098341736614),(1743,846818694760842776950768074774),(1744,8265123232005697019962),(1745,1035927981665935530),(1746,122060220375187),(1747,626472622208523625060424384689),(1748,1094501167717859475),(1749,12081045675),(1750,12885418039),(1751,12886392895),(1752,810745251451175057),(1753,851283145991192733),(1754,999917326521548935),(1755,118209245298823),(1756,9298172445126194438300),(1757,824256600088952967),(1758,1139547611231649965),(1759,12886327359),(1760,1139547610761625714),(1761,123153691680859),(1762,12885418031),(1763,96218610016391),(1764,136902151078056),(1765,56826413423925238221193367),(1766,118210855911559),(1767,7084234337974791905344),(1768,9335178534809303949469),(1769,53199082445646305766228104),(1770,1135026963334570077),(1771,68460353465163825183235663553064583200),(1772,76473782579687914745594029),(1773,1126021965251305611),(1774,1540287703315832914),(1775,136354877808745),(1776,1135028616763613340),(1777,3357699280217485934598),(1778,9187347846251589001358),(1779,1044959371652808806),(1780,9335178535360401997996),(1781,1080969470195408960),(1782,1126023616599122077),(1783,122058341204102),(1784,102814606057614),(1785,123709286916241),(1786,58337570675922776699854991),(1787,1130507422869610665),(1788,132503232192687),(1789,846824135148410040490903928854),(1790,76473708765686720051503284),(1791,1121528814205984944),(1792,851280946833744022),(1793,9187514500331542864072),(1794,8892344075504718643412),(1795,132505379938449),(1796,76473745632147224674402492),(1797,972877035583225992),(1798,76473708675550947574030365),(1799,16108036313),(1800,9335174025712856998109),(1801,9335151509361906786461),(1802,111832353451676813738303547),(1803,9150422813659485626426),(1804,869298094256545960),(1805,869293695874433181),(1806,134702188298408),(1807,1117015863091470423),(1808,74962440810696296556298390),(1809,1117015867252736089),(1810,15101264080),(1811,7932924208295196156042),(1812,123155503587415),(1813,123159664853081),(1814,96768768655499),(1815,76473561182720885484126380),(1816,9335065929973400707224),(1817,1396179110363324438),(1818,1085491220154228889),(1819,8356949506672030891834229574074393),(1820,968376736503939206),(1821,1135044011469701289),(1822,102816149790859),(1823,842272646456590478),(1824,1022416083205062823),(1825,102814404690054),(1826,74962256293718162515812521),(1827,105562780868657),(1828,1085494517749522601),(1829,1008925627905581208),(1830,122056059527303),(1831,9335169500119573962904),(1832,9664602193),(1833,11806425149669825175584),(1834,1855549574514278488),(1835,16980385979),(1836,1094496219915960474),(1837,12322888965331752443921),(1838,4722776346173823598621),(1839,8929061901823173116039),(1840,1135039612752240809),(1841,8523233527801570246794),(1842,100616992145561),(1843,1134986279256858705),(1844,702640713217220636),(1845,1067455378080784550),(1846,8855504605810728960144),(1847,9150593946049359388705),(1848,74959857870169621215584289),(1849,1094480824941109402),(1850,74962293209700666021634190),(1851,837766299459616934),(1852,16711606444),(1853,122058072891539),(1854,1121528813870227632),(1855,133602945056915),(1856,7084252339176946802713),(1857,554663031141271729859956555809),(1858,15100756118),(1859,569520126145240954462455267481),(1860,8264843959344669401113),(1861,1013431975909327005),(1862,8302034753797307441297),(1863,999919525544738950),(1864,122056327938187),(1865,8265127738903054368801),(1866,38687840102699596475850778),(1867,916113412467674390415538610231),(1868,4722803380416172728337),(1869,846779545692618803),(1870,1523775),(1871,1094478076094898346),(1872,9335178533709792370861),(1873,14698127495),(1874,702640713217089569),(1875,1013431426757615773),(1876,1499200),(1877,797207507151339552),(1878,40213690672051462512053153896113373206),(1879,74962256293718160435437736),(1880,842273747646120104),(1881,72541969292404120854446112),(1882,69519950035413761118060678),(1883,1932092624492707862),(1884,999899734335529023),(1885,67705159137225995358429216),(1886,6490955433159391457044966790381600),(1887,4169401058205087686688),(1888,1139544861982556347),(1889,614090803336760244048189653136),(1890,103367622207080622914215958),(1891,1040432131317530791),(1892,1589839392301080608),(1893,1013394588352782470),(1894,73146727512274246242238635),(1895,1040437628540108969),(1897,8929264580849573486767),(1901,8043618171438351753274),(1903,75264524642109965081100456),(1907,96768767647783),(1908,139104932995265),(1909,102262299353139),(1911,16443080872),(1913,702645114417979425),(1914,66498447197157976588845200),(1916,1396215947760984102),(1917,6862981525173181726858),(1918,11437499296285878313007),(1919,9150620988537844391975),(1925,1441290432109043760),(1927,106115489980561),(1930,16711516313),(1931,132502896590993),(1932,106115489964177),(1933,1067480117562171565),(1935,15100756110),(1936,96217603448967),(1940,8855401009271242760281),(1941,122057535996049),(1942,1040455773099180175),(1943,999883239714857098),(1944,122056327962763),(1945,999885438738112646),(1946,6899870507521614725254),(1947,76171514199765414411894955),(1951,86321931640974),(1952,75566829861467523177136274),(1954,9187573055923462873297),(1955,117661771554950),(1956,1013431976446296209),(1957,995412625906122888),(1961,1121528813467713756),(1962,10335928343),(1964,1013431976714248337),(1966,11843327642267988451354),(1967,76473561115165242275889329),(1968,15975398314778928013338),(1969,9150422830158267670680),(1970,8892344075504785686704),(1973,1121520017106231513),(1974,2176963526717933445159),(1975,7896044216647773003834),(1978,9187564039927510958281),(1979,1121520017173250252),(1980,1121520017173250205),(1981,9335178533706839466141),(1982,7895909108658951888924),(1989,139105000063157),(1991,1085494517279621265),(1993,810744151335379086),(1994,1139534415615631505),(1995,122058072793223),(1996,623987673340987277690309951520),(1997,9298023808193999020188),(1998,136345952133207),(1999,76171551124775457265172594),(2000,9664471121),(2001,102816619585650),(2002,122058072891537),(2006,792727003308638254),(2007,277331515386208960439967612972),(2008,1135044011469643825),(2009,1826906),(2010,1121528813870096557),(2011,1121528812594897041),(2012,1035907085978312785),(2013,1121528812326428817),(2014,842269349196734606),(2015,83568722632727),(2016,981863890114265169),(2017,1040432130646196270),(2019,139104933027954),(2022,8043618171440365453455),(2023,76473782548146221928120477),(2024,84672462856327),(2025,84672664182919),(2029,53198934853679317580349574),(2031,1008927826593251472),(2035,138542827675707),(2037,85766269542459),(2043,1139533315029967005),(2046,9335174025712856965277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526287 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b460d6808d13f5 0xa4c6008f350645 0x300c5038ed10012 0x4bc6198eb90d5a) (w 0x8da149cdaf1d3a 0x2404581e90596 0x1ab40b580ff020a 0x25cc5038dba9807)) (q (w 0x6b44b94c33827e 0xc5c6194dbb859e 0xb3411743179806 0x7a409f89230646) (w 0x1a0c50381050116 0xc7a117c3170526 0x1bec4c883231c02 0xb3a149c22f062e))) (q (q (w 0xa4c0d68ed10516 0x344c4c241ad845e 0x36bc11781ad027e 0x59a0d6cdbf1d3a) (w 0x8be04680f316a6 0x33ba145c5571b49 0x3ed432142938aae 0xac03c43178406)) (q (w 0x1e605a891e8057 0x2e140eb41ad835a 0x18c445041d794e6 0x1a0c35a8b728c63) (w 0x13fc3a04923835a 0xc5c68246b58d6a 0x16f45b182e50c86 0x1ac7174317816a)))) (q (q (q (w 0x2d0c6f986a70f4e 0x190e29785510aee 0x3cc4353c28b0011 0x2c644b747a790ca) (w 0x2a9c52c496f92f2 0xb946824b438aea 0x30ce15a81549807 0x4e633f81391645)) (q (w 0x8841118f6d15d1 0xb0a591c6f50e0e 0x33be1c083251d2a 0x1bd438c8b230472) (w 0x1bd438c8cee9647 0x38d4530893a99df 0x3dd45304d138a9a 0x36962a68f530a36))) (q (q (w 0x236c27d83ff0e79 0x24b45ea84a11556 0x8fc47c44a191de 0x60c2538b6c97ab) (w 0x38067b2857696db 0xe2a126c24d0011 0x125423b44498892 0x4b44ba4e2f8722)) (q (w 0xb6624e82d89d73 0xfc20e6c1890399 0x11c41fa44d789ae 0x31ea238cb1b0806) (w 0x257a76acb2b0b7a 0x5f46c24ed78556 0x3b662de8f369b0b 0xe8c24f82a71281))))) (q (q (q (q (w 0xde44f7866503fa 0x234c39387bd1182 0x3b861fc8aba9dbb 0x29cc23d8df705ed) (w 0x9226fbc0b50702 0x119c0b64ee3893a 0x3b96092880488cf 0x2d32776c4971859)) (q (w 0x7343034ef18666 0x97c17c89de9def 0x4fc64e4f01816a 0x19ac70889a6993b) (w 0x9c44a48a609c23 0x1f2456c84229293 0x2c723e4c3e10a9e 0x2d433a8e110c8e))) (q (q (w 0x341c773830695b3 0xa0438c86d9163b 0x1ab41a387c29c23 0x122c5ad8e1e8f87) (w 0x63c3e181f09dcf 0x3c0e49f81668f87 0x124c2b08de307e1 0x1d241c88bbf08f2)) (q (w 0x136a782c8ef0eae 0x11bc26f4f079562 0xe4c1fa4f098aba 0x157426d8ab100fe) (w 0xe4e2498561091a 0x157627d84fd0ded 0xe4c23c80ab1e11 0x3c12786c3911bba)))) (q (q (q (w 0x1584237854b00fe 0x1d243ab875f1e1a 0x135c2b1407f91de 0xfdc0ce8de289af) (w 0x157c37b86f90166 0x1dfc26b83ff07f6 0x35ec355875f125a 0xe4421384291b8a)) (q (w 0xda41ba8b5e8167 0x1f603e81df0252 0x67627e83fb0ac5 0x4bc1a7867909a1) (w 0x136c1f6856287ef 0x4c1c786c50aba 0x1d7c1c9847508e6 0x1f43b287490eae))) (q (q (w 0x1b0c37a88d311de 0x4c0938aac8027 0x86418340138d86 0x228203ec2811a0e) (w 0x2d5c650439399c2 0x22239c281061a 0xe02268c865132a 0x175c0c7455d868a)) (q (w 0x157412f825704a2 0x25a22aec3450cf2 0xe0412b818f04be 0x78c4fc4257868a) (w 0x95e05a855d04ae 0xd1405a8d0513f1 0x80453c455d831a 0x6341a280b50702)))))) (q (q (q (q (q (w 0x158607980de8403 0x1edc09d88fb1286 0x39cc6828201063a 0x349c38a89451bb6) (w 0x6341a286790aa2 0x2bcc47d45d78aba 0x3b04499864d0992 0x83405c8143063a)) (q (w 0x376c7398d0505da 0x19e438a89450702 0x342ae818d068a 0x2e610085d704ae) (w 0xd1433c86471bd1 0x1eca100cee90172 0x2d432989db1d9a 0x2e412b83450cf2))) (q (q (w 0xd1405c8de90402 0x29d218ec6791dd2 0x1aec2b4455d816a 0x1fbc24e88848baf) (w 0x191e23b84790852 0x194e3f880eb1bf5 0x29e44648bcf13e9 0x19e405a831d0702)) (q (w 0x2e44a38257068a 0xc7635f845c8173 0x222a22ec2ed03fd 0x1afe18e86bb8aa2) (w 0x1b0e2948a7b1ef1 0xccc70188e71319 0x1b0c4078db9024a 0x22540cd86bf1ea6)))) (q (q (q (w 0x117443f893d0fea 0x182c1408da50b0a 0x197c77484bb0b76 0x7fc05a883d042e) (w 0x117644f831d1116 0x154449a89a117a1 0x21c407585de8977 0x154449a848b0976)) (q (w 0x2d441e831d1116 0x147402c45df83fe 0x15442ef887f126a 0x24d22efc31d1116) (w 0x16628e855100b2 0x177c35fccff1141 0x177e18e888b0aa2 0x38d449a89431159))) (q (q (w 0x22942a885df0fea 0x213c22e88a30d62 0x117644f831d1116 0xc7444584bb0171) (w 0x228a2efc1ff113e 0x177c45286b11982 0x11760ff889f08ba 0xe0473685711c11)) (q (w 0x2d8c1ab8bd91c62 0x319c0ff821705d6 0x22942a885eb1316 0xc74445845d0d66) (w 0x11742f5898b05da 0x74047431d83fe 0x2d47428f1f1a32 0x2e0c4a48a5288bb))))) (q (q (q (q (w 0x177e33e88a08ae3 0x7fa33ecac91141 0x131412046b18702 0x2282120cf491be6) (w 0x19d463546338c66 0x1bde2a88cfe8d67 0x15446338f951685 0x2a1c0a48f1e8df3)) (q (w 0x494199871e8f6f 0x22b648c88a08e3f 0x262a464c271161d 0xc7441386b104be) (w 0x317443846b183fe 0x209a473c48b0962 0x37240ff831d12ba 0x1ac60ff86b105d6))) (q (q (w 0x209a48cc1ff126e 0x1ac41a2831d0dba 0x1dd4358c91903fe 0x1ac6358876a8eeb) (w 0x7fc18e882704be 0x2d8c7da85348ed7 0x7fc05a838105d6 0x209c358876b0eea)) (q (w 0x67c066476b863a 0x80c5b140cd832e 0x97c3b587750702 0x1ac418e882703fe) (w 0x7fe203824a833f 0x2282125c5551305 0x36a4450431d98a2 0x2a041388f588d63)))) (q (q (q (w 0x134a3b5c54f0966 0x343fa44d39656 0x246600682f08eeb 0x2f7434f820d1aa6) (w 0x155c10086ad031e 0x1ab41db42018aa2 0x3bcc4898b60876f 0xd0c73949378522)) (q (w 0x15640068937025e 0x24de2ac800d11ee 0x243e78dc70a1d 0x2ca46a681830302) (w 0x2d82287c6ad0fea 0x143e2878d4d0822 0x8cc50e8db10de5 0x3cc0b38315025e))) (q (q (w 0x2ca400449698ab2 0xbb43568d4d12d2 0xa4449b82990a1e 0x4ec6468f148523) (w 0x240d889fa8a1f 0x143c7a08d4d0b06 0xa442ab87ab1652 0x3792287c2e70d5a)) (q (w 0x2c94779808904ba 0xa4428786230d5a 0x156400688f68a1f 0x1ecc19f8b60926f) (w 0x1ab45928ef31226 0x143c49b8559001a 0x38ac2b142918522 0x32d46c788d30eca))))))) (q (q (q (q (q (q (w 0xbac0c78cb71836 0x2d46a4855705ca 0x67c2ac800d0f56 0x22940cf82f48a1f) (w 0x143c17ac7ab0522 0x143e2ac800d11ee 0x24de172895b16c1 0xbd6311850f05ea)) (q (w 0xbb4430462385c2 0xb0a288c2f50a22 0x67c0c887bd0da6 0xbd41768b3b046a) (w 0x144404486230522 0x94c38249698a1e 0x143c17a851104b2 0x1c144b4883c8e0b))) (q (q (w 0x3c242b149698c46 0xfe449f896713aa 0x81404e80a30032 0x59c0908c2b03e2) (w 0x1d943af896901c2 0x1c1411988d311de 0xbb459d87ab0112 0x143c17a86230a22)) (q (w 0x155c43885590522 0x20c4134019833e 0x8162c28b888107 0x300a148c19f12fd) (w 0x67c47742f58406 0x14460cf89a88a1f 0xacc0af83e51de9 0x75c4ef4623856a)))) (q (q (q (w 0x227a0ebcb8504be 0x2dc41f947059bbe 0x4847aa8ae891df 0x67c14f830d0502) (w 0x25fe03d87cc92d3 0x260e0cf80e115d1 0xc34140821d15e9 0x28fa4c5c19f06e2)) (q (w 0x3844c5498d80f6 0x1d478f89110242 0x1f2c3ea87cd1317 0x2aaa4d4c07b016a) (w 0x67c25388d71432 0x16162c28be493f7 0x228221cc4391141 0xa34450467b8cf6))) (q (q (w 0x192e32588a0851b 0x2282327c64f1141 0x18ac450462d8c5a 0x18be31788a08c57) (w 0x228232cc60b0cb1 0x187c45048fb91f6 0x18a631488a08c3f 0xdf2312c6251141)) (q (w 0x67c1bb437d833e 0xa76305829c86ef 0x15a2223c60b088d 0x67c2b24569833e) (w 0x19d633a88a08acb 0x199a326c64d1141 0x67c3344667833e 0x198e0cf86628cd3))))) (q (q (q (q (w 0x1102332c19f0cc9 0x182c22244418c16 0x10f621e88a0888b 0x1a222f9c19f0be5) (w 0x67c3464689833e 0x159e0cf85668d1b 0x1a2a2b1c19f0ac5 0x182c340468b833e)) (q (w 0x192632488a08d03 0x228214cc2991141 0x67c1bc4297852e 0x17d60cf85f486f3) (w 0x2282495c19f1255 0x67c5014905920a 0x28663058a5c9407 0x2ba252ec19f1555))) (q (q (w 0x2b2c4504a75833e 0x2a1e0cf8aea9503 0x24e2555cb1f1141 0x13944504939833e) (w 0x234e0cf88d289cb 0x1bd246bc19f11ad 0x67c3de46f5833e 0x2b260cf8adc8f7b)) (q (w 0x2562355c19f0d55 0x67c59a4959833e 0x2b763058bf89597 0x299a574c60b17d5) (w 0x182c5e94a678c16 0x2bce59f88a095d7 0x2a4a3e0c19f0f81 0x67c3ad4a938c16)))) (q (q (q (w 0x287e3058a1e8eb7 0x326257acca51141 0x4d44504b0f833e 0x2c7e67188a0826b) (w 0x2fa2592c60b19f5 0x67c46d4b358c16 0x2cfe65d88a091b7 0x33ca5abc60b19c9)) (q (w 0x182c6874b61833e 0x247648e88a096e3 0x355232bc60b0cad 0x67c5a34bcf8c16) (w 0x2f4e65c88a0968f 0x1f725f2c19f1a6d 0x1eac45047dd8c16 0x1d060cf87408f57))) (q (q (w 0x22825f4c60b1bb1 0x182c7694beb9d3e 0x31463058dfc97f3 0x2532635c60b1b4d) (w 0x3364450494d833e 0x23560cf88d4991b 0xdea550caa11141 0x2ec4450437b833e)) (q (w 0x32667a088a09763 0x275a10fc19f043d 0x67c3c849d7833e 0xf5e0cf83d68f23) (w 0x2d7a1e8c19f07a1 0x67c3aa4b5f833e 0x150e0cf85428eab 0x22825b2c19f16c9)))))) (q (q (q (q (q (w 0x28dc450436186c2 0x2dde0cf8b76946f 0x196a45ec8bd1141 0x182c710465b8c16) (w 0x16460cf8590994b 0x27ba5c7c19f171d 0x67c64549ef833e 0x2e8e0cf8ba29917)) (q (w 0x11a20a3c60b028d 0x67c11e4469833e 0x1d8e3b188a0847b 0x10fa4dcc9b91141) (w 0x67c2f8443f833e 0x148e30585228be3 0x2d3a363c60b0d8d 0x182c1b34b4f8c16))) (q (q (w 0x4f60cf813c86cf 0x22823d8c60b0f61 0x9c445045d38ba6 0x8960cf822484e3) (w 0x228238dc71b1141 0x67c5564a47948e 0x233646688a0955b 0x3072630c60b18c1)) (q (w 0x67c0494c1d833e 0x32d63058d748127 0x2f5a349c6931141 0x182c2b64bd78c16) (w 0x276e30589da8adb 0xdaa47cc19f11f1 0x67c1b4436b833e 0x2e963058ba486d3)))) (q (q (q (w 0x228234bc6971141 0x269c450456f8ade 0x130626088a0934f 0x116a5e5c60b1795) (w 0x13ac450445b8c16 0xc360cf830c89d7 0x214e0cf860b10a5 0x30d23c5c19f0f15)) (q (w 0x67c4b24c35833e 0x2efe0cf8bbe92cb 0x2282188c3111141 0x67c57d42ad855a) (w 0x178e30585e295f7 0x11aa65cc19f1abd 0xb6c450446b833e 0xef61de88a085b7))) (q (q (w 0x2dca139c2731141 0x182c5e04b73833e 0x315e3058c569783 0x223a277c60b09dd) (w 0x3432447c60b033e 0x67c6504cbb833e 0x17360cf85cc9943 0x27e2660c19f1a15)) (q (w 0x311445049f98c16 0x13d630584f4988b 0x170266ccdbd1141 0x67c5e645c1833e) (w 0x4ce09988a0979b 0x2282670ce591141 0x374445042d185a2 0x339669488a099c7))))) (q (q (q (q (w 0xaea679c19f1cb9 0x2a7c45042bb833e 0x307e0cf8c1e953f 0x2c160cf8b051141) (w 0x22822fec19f0bf9 0x67c7554a0f941e 0x2f560cf8bd499f7 0x2282529c60b14a5)) (q (w 0x67c677496392c6 0x33fe0cf8e9499df 0x2db261ec60b1879 0x67c75d4b6d833e) (w 0x2a8e0cf8aa29a17 0x337a686c19f1d65 0x67c6ae4cdf833e 0x12860cf84a09a1f))) (q (q (w 0x3102693c60b1cbd 0x3d144504c418c16 0x19ae33588a09a53 0x2c8a69bc19f1d79) (w 0x182c6694b23833e 0x187630e88a099a7 0x22821f7c3ef1141 0x67c74c435f86be)) (q (w 0xa5614a88a09aa7 0x35560cf860b1d59 0x22826aece7f1141 0x67c6c245538aa6) (w 0x35d60cf8edc9abf 0x2282698c19f1a61 0x182c3e449499292 0x2b6656c88a08f93)))) (q (q (q (w 0x135a03fc19f00fd 0x67c05944d7833e 0x6760cf819c8167 0x194a0cfc19f08e5) (w 0x1acc45044738c16 0x1ace37b88a08ca7 0x228237bc8c91141 0x134c450476b8ed6)) (q (w 0x80610088a089a7 0x81200cc0191141 0x182c2c242058c16 0x182e7468f588b0b) (w 0x2dfa450c8f110a1 0x155c24348b99172 0xe446cb86aa890f 0xa4a464c55710da))) (q (q (w 0x6b45e148f1811a 0x36163a0888a9787 0x22426cbc1ad1149 0x6244f0496b92d6) (w 0x3026604889293c3 0x2f4e2ef8bd31aa1 0x220d6c1ad1085 0x354667a88f191e2)) (q (w 0x1fd26d3c12d1309 0x1bcc24281730966 0x1f3c14580c7100a 0x5ac0b780891a9a) (w 0x3fac3c74da98aae 0x36d4394478f8502 0x1b4c3de47298aae 0x64439480e10586)))))))) (q (q (q (q (q (q (q (w 0x213a6d8c9f71676 0xdf439387111a0e 0x8e46158db09b6b 0xaf400389f71b6a) (w 0x29026d8c1911b5a 0x3ae407b81210f1e 0x155c6d8816f02da 0x1e3e0c8808b13ee)) (q (w 0x1e3c11b805712e9 0x8ca3c7c08b0aae 0x1e3c0044db1958e 0xdce1b98101154a) (w 0x1e3e14d8e411931 0x1a8c35085db0ca9 0x21ec24a88848cab 0x38b41e089de954b))) (q (q (w 0xf0600180b504be 0x235a57bcba515ed 0x13fc44585730916 0x365c35686370f76) (w 0x19fc43f8679114a 0x2bde3568af68ae7 0x1cfc60184b911ed 0x2bf44458af70916)) (q (w 0xc4c2e885731146 0x21fc4528d97156e 0xf8c1c483850cfe 0x2bf610386790bd2) (w 0x222c24a8f151145 0x1f042458aff1c56 0x365c43f8afd10e2 0x1ab433c867f0bd2)))) (q (q (q (w 0x315257ec895040e 0x11124e9c87f13a6 0x2adc2f484f10712 0x1c10386ad0cee) (w 0x21c44e9844580ae 0x7c402b81ed0d5a 0xa7c2878757040e 0x1ea441e49d3909e)) (q (w 0xf044308a270502 0x7b433b85e5114a 0x213c10381f100ae 0x76c44a8afd13a6) (w 0x38cc41e43c18862 0xf041b380e10f52 0xa7c37a871913a6 0x213c001800700ae))) (q (q (w 0x225457e81f103da 0xf0621882070d5a 0x26143d483731079 0xb5475743739a5a) (w 0x2c2411a8cdb0bf2 0x14c69681af122e 0x25d24c2c20703da 0x19e40f680570d5a)) (q (w 0x15cc45149d3840e 0x35822b9cd2d127a 0x198a513cd2d1c72 0x18dc4608c9b0e9a) (w 0x228c2d387bd043e 0x38e44388b891616 0x336c1508a270322 0x15cc05a88cb10c2))))) (q (q (q (q (w 0xe141e783e3104e 0x17946cb88a503d2 0x274c3408ab70bd2 0x76c2e8800300a6) (w 0xf3e1e08d2d040e 0x358206bc0d702b9 0x16742fc8d811aa2 0x7c433c85e51a5a)) (q (w 0xf041e7820703de 0x1ed4460866482bb 0x18dc06b8d210d12 0x277c66d88a30b4e) (w 0x6a40d880091db2 0x22941f5815d044e 0xc4c55b85e90bca 0x7c40f786790632))) (q (q (w 0x81c2e8887f079e 0x1c6468340d78782 0x6444518a090f36 0x229412f8e2d1db2) (w 0xdcc430415d8502 0x2614212883d02ba 0x179402b844509e2 0x7c40f6884f156e)) (q (w 0x1ab406b867f0cee 0x35e1e08431040e 0x57669182271db1 0x7c402b80531ac9) (w 0x35e06b85df040e 0x20520f6c67710fd 0x228a189c8911736 0x19e473b431995ce)))) (q (q (q (w 0x7360e981cc86e7 0x1b4c1408a2b1129 0x213c41e86750f7a 0x1f0442641d38cf2) (w 0x384c7528bcc8783 0x2c4443085e11116 0xbb45fb84c5098e 0x341c2c587f3031e)) (q (w 0x19dc356861701d6 0x1ef43cc86d30cde 0x1d5c23a80e118be 0x122c33a84290a1e) (w 0xf3e33c86dd10e2 0xf3c2c582e70fe5 0x20f430b80eb1a0e 0x317c36981d30782))) (q (q (w 0x10a4287875708ea 0x1ef43cc848b03da 0x74e33a867910e2 0x38459a86ad1ae1) (w 0x10a423a86790cea 0x143c3ab81d30cea 0x16740f688710916 0x3a7433a8d2d1c1e)) (q (w 0x1a644bd41d38cf2 0x2d4084885f166a 0x10221e0c84d0d5a 0x2c3c27d83cf881a) (w 0x60c5778b4b11b6 0x2fca204c6f50e62 0x102442f82eb05ca 0x23cc3eb83c11076)))))) (q (q (q (q (q (w 0x21343f988971112 0x12e424581ed0cea 0xc3c287892d0962 0x28aa1e0c67903a6) (w 0x19d4204c2811362 0x103618787bd0da6 0x10340c78bd90f95 0x23cc20487e6881b)) (q (w 0x24b42458675081a 0xc3c3de86d30a1e 0x23cc5ec87cc8813 0xb9420487e9031e) (w 0x24b425c848b05d6 0x102633c830f0a1e 0x5c4505812d0511 0x1f3c6d4808914ba))) (q (q (w 0x38cc4798a2b01c2 0x20cc42287eb0502 0x19dc33a86ad0812 0x143c49684b90916) (w 0x19e418787bd0da6 0x4245a78a428513 0x19d4356828918c2 0x13e452e42898cf2)) (q (w 0x17843ed86a50302 0xb940c78bd906ae 0xe2c43187f705d6 0x12e425a848b0512) (w 0x74c187866f0956 0x74c258888b0782 0x209c551889e8513 0xc9427c86a51cd6)))) (q (q (q (w 0x23e415d8a5d0472 0x122c144888b0c32 0xc3c33784b10972 0x3cca0e9c67903a6) (w 0x368452e428990ca 0x2c6c42543c19096 0x383c2ce440990a2 0x74e33a8d2d03a6)) (q (w 0x27e2206c1251839 0x209a218c18f03c6 0x12ae0048445811a 0x12d61c583e50571) (w 0x118c68c80951989 0x5ac25a83890952 0x147c40d85771e3e 0x1ef204ac5510262))) (q (q (w 0x1a92263cc5d12ae 0x22411a44f198e2 0x139a12cc1a904b2 0xeec4948483017a) (w 0x1af44a18527075e 0x229a05ec0f7116e 0x34174825d0112 0x15ce3b2856289cf)) (q (w 0xbca053c11d014d 0x2b1c75a411d8566 0x17862a88e8a8b17 0x1d3a2f2c2770c5d) (w 0x19ec48a45e98a9e 0x3cfc00446638262 0x2ee4462885c8d13 0x82c69b87ce8e9f))))) (q (q (q (q (w 0x101430482671af2 0x6240c6874107f2 0x82e37a87310b8e 0x171c2ee8cfb0c11) (w 0x209c03d87908c13 0x304a3cdc23904aa 0x1554357441b8836 0xaf44f347b58cee)) (q (w 0x19e475047f78312 0x1fde4da87f6914f 0x23164338e0d1029 0x3142479c82b10c1) (w 0x219a48ac18d069a 0x14ac1c549299cde 0x261653d860492f7 0x8524e9c12d02d5))) (q (q (w 0x99c04080631492 0x125c44540638bba 0x155c3fa88711d06 0x3ba40c485511d0e) (w 0x80c104835d1f6a 0x200c0be884a93cf 0x1fc0594a27908a 0x5f4406801300ff)) (q (w 0x1fc5cd40139b5a 0x259c009880510be 0x15f439040139b5a 0x21ec4058889160a) (w 0x13e4438801310ba 0x1df433a8cd90dee 0x266c35587470f7a 0x2dda03fcdad1592)))) (q (q (q (w 0x209c513807f07ba 0x1ed42ee86f31e2e 0xd747da83251dd2 0x1fe3fb834d0406) (w 0x2ce7a9899918cd 0x1ed415e89e700fe 0x1fe3fb8ee91b5a 0x2af21eec9791e5d)) (q (w 0x222c0098871095a 0x1a92009c4f91266 0x85403680130b92 0x209c1ee8a2703e6) (w 0x1aac3a3898f00c6 0x23dc6d68ac91336 0x1fc37982671bfe 0x17743da87f71dd2))) (q (q (w 0x28b42e3841a8027 0x1fdc00983e90bba 0x4e3fb8ee910c2 0x6347bd82551231) (w 0x18e3568ee90312 0x1bcc29b82671359 0x1a8c34f865100c6 0x177415e80130d5a)) (q (w 0x1fc3fb8ee90f6a 0x4c2a880b28027 0x13c470240138fee 0x14bc352865114f6) (w 0x18e1ae85dd0aa2 0xfe4036c8db1115 0x36b4009848b09e2 0x2bda03fc5dd1dd2))))))) (q (q (q (q (q (q (w 0x343a059c6ad15d6 0x2ce05988711dd6 0x6246ff82551dbd 0x271c681884e83e7) (w 0x9542d38871104e 0x17fc3be879915ee 0x2cc3de8d330c0a 0x1944696807f03e6)) (q (w 0x229c35283db0c6a 0x37047748dad057a 0x18c3da835d0bba 0x1824105885c80ff) (w 0x4c5cc8ee90bba 0x13e40318ee91b5a 0x13e46c240b380fe 0x85669681f28417))) (q (q (w 0x4c05983f90415 0x1fc0318ee91b5a 0x95441340638fee 0x2ce214893880ff) (w 0xf02105c7270f15 0x22121aec855108e 0x25ac40a43138626 0x3d721eec7411a62)) (q (w 0x213c092878b0656 0x106e43f880f10c2 0x2dda278c5a70cd1 0x213c09285c78656) (w 0x1ed443f880f10c2 0x19d433c89b500c6 0x6240f185348b93 0x3edc3cd87d88c13)))) (q (q (q (w 0x19442e485dd1ace 0x1774427834d1d82 0xc9415d88448ca3 0x1bde2ee8be9122a) (w 0x4c37b86511129 0x19462e489b51b5a 0xcac510812510fd 0x19446d686f50db2)) (q (w 0x26d443087b5136a 0x7ca328c063101e 0x1a7c5f486351752 0x250c62d41f38bba) (w 0x13e43a086f50e62 0x3b9442d46f79b5a 0x306431a86648fef 0xfe42d388a30dee))) (q (q (w 0x8245f08601175a 0xbf414081f31f6a 0x18c00985dd057a 0x1e6446086510b92) (w 0x7ce4da8dad0f7a 0x212a10ac5dd0429 0x1a7427c8b2d0ace 0x230449686650c6a)) (q (w 0x21141bc872b0e5e 0x1a7630085a710aa 0xde237bcd6b10f5 0x1c22423c6651186) (w 0x3c5c41347098b92 0xfe40f9869c9187 0x2fa4192820917c2 0x4c4da8dad122a))))) (q (q (q (q (w 0xaf432882150bba 0xfe43a041f38b92 0x177466c84f90c0a 0x228c4238860842b) (w 0x169c4da8dad0026 0xfba328c5dd0c02 0x19446ff8fc70b06 0x7cc2e485dd057a)) (q (w 0x1d3c45142fd85fa 0x13e44da8dad0026 0x37041f0827110e2 0x1a7c232853703e6) (w 0xbf410486a30f6a 0xbf603185c90bba 0x21541048b27108d 0x4c2ee88a70d46))) (q (q (w 0x19462e489b51b5a 0x17fc2d388471145 0x3b04232853707c2 0x1ed42ee884f069a) (w 0x26d46d680630026 0x26d443082fd0ca2 0x82410a884a8bff 0xbf42ff8dc1069a)) (q (w 0x26d46d680130bba 0x24b42b342fd83e6 0x18141bc83f90e5e 0xd342ee88451096) (w 0x35bc3fb45ff8412 0x228c36c88c10612 0x17fc2b387710ed2 0x4c4da8dad09f2)))) (q (q (q (w 0x1164317827707f2 0x9c443886010b4e 0x18c30283e10a6e 0x17745408c210412) (w 0x7cc17e86350f6a 0x316a29bc88b0b92 0x21ec405871b0e4e 0x177454084f90bfe)) (q (w 0x14dc10a8c21069a 0xbf431a8c210412 0x36b403180130f6a 0x18e0f985c9136a) (w 0x272a10ac4c119b1 0x7cc0318215165a 0x217c3cd87ce842b 0x8e46d6801306f6))) (q (q (w 0x8564da821504ce 0x18c10a8a291285 0x18c2ee8aab14f6 0x8244c2421583e6) (w 0x2aac2e482150d46 0x18e0f980630bba 0x13e41388bed10e1 0x1a7c6e086350e12)) (q (w 0x7cc03183250d46 0x17743da80130b92 0x18e5688f4a8027 0x68e16081a3057d) (w 0x33da0f9c5c3134d 0xa0442442158762 0x212a17eca75098e 0xa7c6a48f0f0f0e)))))) (q (q (q (q (q (w 0x125c42543b1816a 0x1bd438c82fd1c66 0x2e441e80eb0762 0x21c43fa80b506b2) (w 0x14bc47b852f0a4a 0x14de2ab87a68983 0x22149c2930011 0x111c2ab82931722)) (q (w 0x130429285310516 0x12c61984668527 0xa2c149812d1d22 0xa4e1ac84c10aae) (w 0x220b4c98302d1 0x1f2292c55710ca 0xa2c292407d86ea 0xa7c2ab828102d2))) (q (q (w 0x5a43ce883c82d3 0x155c09b83f71132 0x14bc260829310c2 0x5a60c18e88826f) (w 0x1fd40b48e8110b9 0x3bc31c8f0682d3 0x131c46b875f01da 0x2342149c4290a1e)) (q (w 0xfde3bd80891a32 0x28bc1cf8dad0525 0x15442bc848b0cbe 0x5a42a88f77118a) (w 0x48460e429390e2 0x1ffc0b58dc50983 0x14960408089140e 0x234404f804d02d9)))) (q (q (q (w 0x1f942608c628a63 0x22429281750012 0x20f47cb85310102 0x37cc2a888710526) (w 0x20ac0b48b87077e 0x250c2f78b8714aa 0x147429588611056 0x4dc27c81690a4e)) (q (w 0x307436f84c68527 0x29541fb88711a92 0x2e1c6f983bf0916 0x2d409b84f91286) (w 0x130629585270526 0xbf2292c1250e85 0x2e46a4853181d6 0x122c52a83f710e2))) (q (q (w 0x250c5c38df3077e 0x20f409b84c10fde 0x14742938293016a 0x5cc3f743f78a56) (w 0x1f32260c7d31012 0x20f443880b90a4a 0x33b2292c173016a 0x250c29285c395d6)) (q (w 0x14ac2a8829309f2 0x149609b851d0982 0x147429585510b85 0xa0454345c39286) (w 0x21c405c8803053e 0x20f429285c30b93 0x4dc1fb8293016a 0x29d441e43f78fea))))) (q (q (q (q (w 0x200c14f8281016a 0x2d42e4883c8a4b 0x324c2aa84d102ee 0xa4c09b83f71266) (w 0x4445d58ba289a3 0x208c46a8b23064a 0xa0409080750112 0x200c0b5816f053e)) (q (w 0x155c0bb8cf50202 0x4fc07085248223 0x24040816d02de 0x20f42ab88650222) (w 0x3172088c177016a 0x3df4075880312aa 0x202408888710172 0x13e40bb84d10a42))) (q (q (w 0x4dc1fb80b5107a 0x1fd41fb888b0526 0x4dc1fb8a390223 0x200c0bd87cc826f) (w 0x222c569880e87ef 0x1c1c4d4843489a3 0x31ac11c86f50b0a 0x23841c08d49104e)) (q (w 0x6244da835712ba 0xb8c05a85510ab2 0x63c17481368a43 0x134417682e30a42) (w 0x29b45e04521826e 0x22292c13f16ae 0x149c4bd87b90ac2 0x4fc1b785248b0b)))) (q (q (q (w 0x4dc33c8a9b0b0a 0x10d2292c4d10aa2 0x1c1c090870d17c6 0x32d437a8c1d104e) (w 0x5aa1b9c1ed06e6 0x1efa2c2c0f11852 0x2064438865906e6 0xb740e482ef039e)) (q (w 0xee41d78525017a 0x63c4bd87b91c6a 0x149c2a8813709f2 0x37a21b9c52109a2) (w 0x3d471a818b023a 0x1ee41dd8e0b056e 0x149c290897b0986 0x4dc268855106e6))) (q (q (w 0xe43c8884c823b 0x5b4410882700ea 0x143c090875f12ea 0x34b42148c1d18f6) (w 0x38d427c811d03da 0x3c400480bd10e2 0xb9c07a883d1b5a 0x15441dd8e0b01e6)) (q (w 0x25ec26187b90772 0x13441b985270a42 0xd246ed40bd826e 0x3c400480bd0cf2) (w 0x1ee41dd8e0b01e6 0x4dc1b9897b0986 0x2f626885270aa2 0x4760c685850011))))))))) (q (q (q (q (q (q (q (q (w 0xa420f6c0050ac1 0x211442881930126 0xa0414182c3032a 0x1cc438c878d04f6) (w 0x1c3437a88d314ea 0x22c0f282328127 0x197c2e58093104e 0x38407a883d13d2)) (q (w 0x474003804101be 0xeec40c8e5703da 0x130c3dc8e3507f2 0x6340fa897b073e) (w 0x154409b8521017a 0x1dd2049c4d10a4e 0x5e440a40bd8aa2 0x30455040df8fbe))) (q (q (w 0x19ec58f83930ba6 0x65631a85e4823b 0x9320f6cd2d0b35 0x2112126c261194e) (w 0x102c68187cd030a 0xabc05d829c86e7 0x21a20acc31f02b2 0x102c60884ff030a)) (q (w 0x28c02781f0855f 0xee66968d608727 0xbd617282f5031d 0x2f344ab84731071) (w 0x20021ddc8710f7a 0x107c41a88390b22 0x2fec10244d19062 0x6b61b881ac8a43)))) (q (q (q (w 0x155c05a8e230775 0x248a1b8c5550aa2 0x125c62987c5080a 0x45a1ddc8710776) (w 0x1ef45088799173a 0x223c21480eb0242 0xeec43d88390fe2 0x1ab41b882eb05ea)) (q (w 0x27542ab80b510e2 0x154451c85550aa2 0xbd631b8958822f 0x234c1b8c3f90ae5) (w 0x29cc17c818f1c92 0x388c5ca8d6904de 0x15444ea80b50aae 0x10343f743bb8aaa))) (q (q (w 0x2e5424b8f7d1ede 0x3c644898fb51ad2 0xeec17582e5031e 0x27542ab88710d76) (w 0xeee08b85550aa2 0xa1e3a0828714b9 0x9bc6348e2314b9 0x27542ab82871756)) (q (w 0xeec08b85550aa2 0x63a08bc5511116 0xede17482e3076e 0x203c41e871f109d) (w 0xedc43f8429114a 0x15444ea8117001a 0x155c05a8871123e 0x1fe400641178aaa))))) (q (q (q (q (w 0xbd417288a28777 0x10a441e87f5031e 0x21c42aa887f016a 0x391217ac8a50aae) (w 0x34b417a82eb1cc2 0x256c2a885570776 0x2aa444242f5822e 0x149607584c7110e)) (q (w 0x149e3fe8aa90ff5 0x149e29385251079 0x30522b0c8711c46 0x21ec52f818f1aa6) (w 0x21c42aa8551098e 0x113c4c945858aae 0x25c4459851108f2 0x63c4468429196e))) (q (q (w 0x122c24b852110f6 0x255c41e80eb0b0a 0xb9437a87070f7a 0x15441dd856105d6) (w 0x21c408b82f5104e 0x155405a891f0aae 0x154408b83bb0fea 0x4dc14387f0822f)) (q (w 0x25744a2800d09f2 0x15447748b630d5a 0x103217ac557022e 0x1fc43f787e90a02) (w 0xba44d843bb8fc6 0x34290c2e3089f 0x386c00645618776 0x4dc2b245859c9e)))) (q (q (q (w 0x2f143f88e2309f2 0xe040e7858505c6 0x1d9417a856106b2 0x21c42aa855111a6) (w 0xbd62ab81170172 0x38ca298c5311079 0x20e4425856181d6 0x17266968b068b0b)) (q (w 0x15442c284970a61 0x1b4c17a81170172 0x2d443885550f7a 0x13e45b242f58aae) (w 0xd4c5e2825d0762 0x212c05a8d4914e6 0x35244ae8d95053e 0x2da43a88765021e))) (q (q (w 0x15546a284291a02 0xa7c42580b510e2 0x45c05c855105ea 0x35244ae8b630aae) (w 0x1fa408b80b505ea 0x2e417a829f1032 0x8ca08bc557022e 0x39c217acf3f0b16)) (q (w 0x307455480e10242 0x347ce84c714ba 0x2aa21a9c29f0aa2 0x45c1a98867092a) (w 0xcb436d4353853e 0x20e442e88910502 0x154416982e706a6 0x2fe21d8c429022e)))))) (q (q (q (q (q (w 0x16162a8800d0aae 0xd4e2a883531115 0x18f407784931561 0x150453a8b95024e) (w 0xcb444f8c1d155e 0x63c4308ed50502 0xa7c08b8d2d107a 0x222c2ab88710852)) (q (w 0xec42c2835305de 0xd4e2ab88710aa2 0x266c09380ef1e0d 0x307453a8493091a) (w 0x10a414f8b951592 0x370c1a941278502 0x155443f88a50aa2 0x2f2c1298db086a7))) (q (q (w 0x342ab80891e7e 0xd4c3fa43b18aa2 0x34b463d4353909e 0x38522a0c5bd1576) (w 0x1e6419286a10c6a 0x20f22c2c29f0f7a 0x161427c888b024e 0xdd410d84708b17)) (q (w 0x21ec42d8d071c66 0x1ef4369858b106e 0x86e14f850f0e92 0x2e640c8857d0f09) (w 0x22842c28d070c2e 0x1e6410d8881107e 0xa7c43887bd0da6 0xec40c287da8437)))) (q (q (q (w 0x223443188a111f2 0x20f2238c1170aa2 0x20e21b9c1f906e6 0x13e41b9887b1a06) (w 0x174433986a30c6a 0x363c28885f30b4e 0x45c2a883b117ee 0x1d943de87990d5a)) (q (w 0x21c414f88d30f1a 0xdce7fb85550aae 0x8d41d8cd2d1e59 0x20e45cd88008afb) (w 0x644683841f106a 0x266c23883730afa 0x1ef4564821b0da6 0x155c08b8555031e))) (q (q (w 0xc942a8800d053e 0x1b4c77c421b8d5a 0x19b4697829f0f7a 0xb8410d820d0d3e) (w 0x1ab419282ef05ce 0x86e17782e7031e 0x216c42e812710c5 0x234c39383771066)) (q (w 0x1a8c27c8127853e 0x8e40c7820d0412 0x45c2a885550d5a 0x20f41408b1c841b) (w 0x1ef456486d30e3a 0x155c438821b041a 0xb842a8800d053e 0x1502106c2ef05ce))))) (q (q (q (q (w 0xb9c177820d0bee 0x15442ab87f5001a 0x34aa106c353109e 0x228c445883d092a) (w 0xe341da8e0b01c2 0x34b42cd8b0b17ea 0x63c1698f8b0bf2 0x342ab86ad04aa)) (q (w 0x289210dc1cf0aa2 0x21ec4408885092a 0xc0c4b4883c86e7 0x2240938373183a) (w 0xacc5e2827509f2 0xa7c2aa86ad05a6 0x49e11c8551001a 0x3c6c10486570d3d))) (q (q (w 0x86c09382f3031e 0x3408b86ad039e 0x6bc2be41278aa2 0x86c36e82f28437) (w 0x154400681170aae 0xa7e22c844084eb 0x32c0f881630465 0x1544006800701e2)) (q (w 0x58c6158efa8197 0xed620d883c86e7 0x1544006822d02cd 0x107c6a68232883f) (w 0x1544006818d06e6 0x55437983b4883f 0x8cc0f889dd009e 0xdcc20f81650232)))) (q (q (q (w 0xad414f8e6b0196 0xacc5e282ab1f16 0x49c13a818d05a6 0x15542a886ad001a) (w 0x1fd42ab8871022e 0x13e1a9884f041a 0x32e27c8bc513a9 0x382c24586f30165)) (q (w 0x169443f801b1116 0x25cc0d88d111202 0x5840b18d2d0196 0x27d44388121025e) (w 0x15542ab86ad05ce 0x6e2a8800d022e 0x2ce4af83151379 0x353c1198f9b0ad9))) (q (q (w 0x58c05984310197 0x45c356812f02c2 0x6c2a8800d0b92 0x1bcc6c78d848233) (w 0x32c1b2808918e6 0x20642aa8bdd13aa 0x6c2e482f30642 0x1ab42a8800d022e)) (q (w 0x6c2e48db30232 0x32e35681190642 0xc840658b93118d 0x154400685c90d5a) (w 0x6c6a781190036 0x1fd42a8800d0b92 0x2c5c455401b809e 0x13e1fc8e671346))))))) (q (q (q (q (q (q (w 0x28d2065c13f16ad 0x466002818f0362 0x2d02093cdf10011 0x58e30b80ef01da) (w 0x8da0b2c08902cd 0x202a106c08d0362 0x217442588390b8e 0x9d214fc6f704eb)) (q (w 0x2cec0db81250b22 0x132473e838a836f 0xc56087801a84eb 0xa7c7be8501050d) (w 0x21c42148b3b036e 0x212c7b78408836f 0x3ac24b82fc8643 0xa7c0db88370fde))) (q (q (w 0x6de59d88710642 0x3ac19589531741 0x216c3f788090502 0x3ac4b2429f906e) (w 0x16443f188011cd2 0x1d6214fc29f0852 0x202c37b832b1ec2 0xa7c42e883908e6)) (q (w 0x286214fc8710f26 0x2aec7738031094a 0xbf64388e230b7a 0x20c43e6840510a5) (w 0x6dc17e829f1096 0xa7e43887931676 0xd4e73485f11f81 0xd4c1b2c96510fd)))) (q (q (q (w 0x1e4c445883d01d6 0x93c47c435390e2 0x35fc42e87d506e7 0x8c1a982fd092e) (w 0x155c438829f0fea 0xc5408b87930aaa 0x355c3ea40238aa2 0xdcc10d8c80853f)) (q (w 0x388c2a08d7f053e 0x209a1a9cea90f26 0x37141dac5570436 0x86a204c023022e) (w 0x1b5c167441f8aae 0xbec75889f502c2 0x45c18a86ad13da 0xcbe121832e8863))) (q (q (w 0x2f343ea880b1096 0x107c41385c90862 0x8c1a98ea90f26 0x15442aa8117062a) (w 0x2232218c4090aae 0x15045e687d506e6 0x155c1a984090862 0x3aa418a87930aaa)) (q (w 0x10262a881170046 0x21cc10d88eb103d 0x2db440f421b8a82 0x1cc410d841f10ee) (w 0x140420285670ee2 0x21ac43687ed0fa2 0x8c7548409100e 0xc543c985570aaa))))) (q (q (q (q (w 0x63a011c551022e 0x13e45c789d907b6 0x29743b283f91b1e 0x1e4c35688d311b6) (w 0x3aa43c98d0b1b8a 0x28f41b586f48437 0x16fc32a43db842e 0x13e45c7860706b6)) (q (w 0x236c52e876507f2 0x150410d8d0b11a6 0x1e4c3568dc507b6 0x12fc1da83531d52) (w 0x45c18a85550aae 0x236a011c0230aa2 0x6a45ad85bd1b1e 0x154418a87930afa))) (q (q (w 0x45c0118daf0aae 0x3ca41b987ea8437 0x1e4c17e829f092e 0x2da441e42fd90e2) (w 0x15a43b287510852 0x3ac61c4353880a 0x1d94438883714c6 0x15a41a987691182)) (q (w 0x2dd21a9c871080a 0x3ac3f0875509f2 0x1f2c3e784290e7e 0x1fd41a987d30fbe) (w 0xbf410d88710d5a 0x154418a87930aaa 0x45c0118daf0aae 0x217210dc5511116)))) (q (q (q (w 0x1f3a1a9c7931a16 0x2aec3e287df1dc6 0x363c20284f91822 0x1e4c46d8a5d07f2) (w 0x209c4c4835305fa 0x1ab401188710436 0x45c18a85550aae 0x2aec6c740238aa2)) (q (w 0x3ac1b2421b87f2 0x21c441e888b0fea 0x86c08b87930aaa 0xc542ab8023099a) (w 0xc413a421b8aa2 0x343213ac9cf1576 0x3aa413a841f1b7e 0x133408b87930436))) (q (q (w 0x154418a85570046 0x216c5a587ee8047 0x3bbc586421b906e 0x259213ac25b04aa) (w 0x1fac3e78695080a 0x1e4c44588f910b6 0xbf447c8ea885fb 0x45c18a87930aaa)) (q (w 0x21c401182390aa2 0x209c61e80238aae 0x20f408b80231b8a 0x8e08b80231b5a) (w 0x2217ec1171b5d 0x35646968cf91a22 0x2bc435680cb0692 0xd4e01182610112)))))) (q (q (q (q (q (w 0x6443698d070fd1 0x34b464187bd0a62 0xd964388e23107a 0xd920dbc169036d) (w 0x154418a802304c2 0xd6c67c85550aae 0x15543568353036e 0xbf418a81170aa2)) (q (w 0x8c130855715e2 0xc8644c832086a7 0x4bc096812b1cc5 0x59e011808902ce) (w 0x21744498b2f1015 0x59c0b489d5050e 0x155411c826106a6 0x8c18a81170aa2))) (q (q (w 0x222a0b3c2fd0aae 0x22143c9d5050e 0x63c14383491ab2 0x5a40db81531f7a) (w 0x2242a885570aaa 0xd4e0448f02850f 0x1d5c496856508e5 0xd945ff847286cb)) (q (w 0x213c68387170eae 0xd960b488711c46 0x13421b9c91b0409 0x6442aa8e2306ca) (w 0x15440b48089046a 0x8c0b38a7106a6 0xd9608b8557062a 0xd940a98fbd1ba5)))) (q (q (q (w 0xa1c48d803d06e6 0xbf40b38a7106a6 0x2242ab8315022e 0x72a0a9c02304b2) (w 0x3f6c6e98073070a 0x59e53882351302 0x89c0e5cd2d0049 0x2bc413081b7193e)) (q (w 0x15442aa86ad02ce 0x8c12c8089022e 0x155c0a98d1902c2 0x2240e54167862a) (w 0x346411b81f10046 0x2242ab831502a6 0x20f20dbc02304a6 0x3843de86d311be))) (q (q (w 0x327c59d83210322 0x2bc413081b7044e 0x8c08b85510d5a 0xc542ab815302c2) (w 0x4344c087c282c3 0x59c0b08a710466 0x22412c81531a32 0x54e01183150aae)) (q (w 0xc841408fbf14e9 0x45c0a98989107a 0x154418a855710e2 0x10a45b4885c82c3) (w 0x13e40ac416790b6 0x136c0b483250242 0x2ac472982910ad6 0x131c24d84911afe))))) (q (q (q (q (w 0x1cc46bd875f0852 0x66453a82830dea 0x1ef436980eb0586 0x22020acc871107a) (w 0x56443d84ed1dda 0x20f40b087f502ce 0x1ab46bd8757125a 0x21c418a85550aa2)) (q (w 0x54c4c488270aae 0x3b846aa4159822e 0x13b410d84970472 0x312a0b0c87110f6) (w 0x125c77384790392 0x10a46bd84c70eae 0x21c4075816110e2 0x6c2de8989104e))) (q (q (w 0x155c18a85550aa2 0x5660ac811702a6 0x20f20b0c4a516b5 0x183c5b4415982b2) (w 0x1d5c460887b14c6 0x35ec3de84c714ea 0x21c441e80eb1c46 0x56400d8989104e)) (q (w 0x15542a8855702a6 0x63a00dc315022e 0x3e3c32a8d2d1196 0x23e4192823917d2) (w 0x169c0f641538576 0x54c0c1889113de 0x22445018b6e82b3 0x13e409b8a5d09b6)))) (q (q (q (w 0x3a4072838d02b2 0x230421484c718be 0x13e40a941598f7a 0x56443d84ed15de) (w 0x56677188a882a7 0x2244148872d11ad 0x1cc40ac8183111a 0x2a8c44641598dea)) (q (w 0x56427c813714ba 0x35ec3af875702a6 0x1c2c44841539c46 0x375c1fc88da82b3) (w 0x224c0c188d31546 0x59e3de88c117b6 0x59c448815915dd 0x54e4388e2302a6))) (q (q (w 0x236c1fc8b2b0f45 0x59e43d84970306 0xc940358ab11355 0x23b41ff80e901ca) (w 0x131c15d875f09f6 0x10a46bd8a5d11b6 0x3a60c18aa3092e 0x1aec0748f8f0409)) (q (w 0x8c0a984bf02ce 0x3aa43568557062a 0x15542a881170036 0x99c074888a836f) (w 0x3aa40a98167036e 0x45c18a80230036 0x1ab42aa85570aa2 0x3aa40a98e79097e)))))))) (q (q (q (q (q (q (q (w 0x154408b83150046 0x155c00d86ad0aaa 0x155c5e58e7881d3 0x54e011801b035e) (w 0x24040a98d2d1d5d 0x8c0d7808904b2 0x3a43fa401b8036 0x8e00d8315104e)) (q (w 0x45c011801b1b7d 0x92011cc650037 0x5bc69689730362 0x37ba012c01b02da) (w 0xee2074c2350362 0xcfc0c7808d0352 0x8ac1c04153804a 0x54c0468d2d1ac2))) (q (q (w 0x10a46504025804a 0x59e04683b882a7 0x25cc18d828f1a99 0x63c159822d011a) (w 0xdda0b3c1670352 0x3a20dbc6f50e62 0x218400d81b70472 0x32c44e140e99b5e)) (q (w 0x59c074801b10c2 0x2fea011c023004a 0x3102012cb891206 0x209c00d80231a5a) (w 0x3a62848c048047 0x59e1bc892f15f5 0x2e5a0e5c5511a71 0x12545d941ed8966)))) (q (q (q (w 0x42e0858d26840b 0x143a10dc3cf0e81 0x2c2475742279912 0x99e18988548457) (w 0x9c2141c5830c61 0x2d46e54287888e 0xbf67878826851f 0x87c37a898d199d)) (q (w 0x6b60d68526843f 0xc4e15a862318b1 0xc4e18983e10d21 0xe241c28c971791) (w 0x228c18c8668862b 0xb0a18cc7691182 0x29cc6ca432181d6 0xe041a281d686a7))) (q (q (w 0x1094456436584be 0x29d43ab827708ea 0xdce33a80eb0a1e 0x378c1f680ef08ed) (w 0x157c1ff8aad09c2 0xe26287875f0eae 0xd4a1dac8ef07e9 0xcb41bc43b992b6)) (q (w 0xf6e12d8234879f 0xf6a1f0c68b1149 0x323c52343db8352 0x199c31d8b7a87db) (w 0xfec2b344098cd2 0x6960d2829c883f 0x24b47118537171d 0x10c62ac850f14ba))))) (q (q (q (q (w 0x11062ac8e2315dd 0x14e427c86190861 0x149443844478ab2 0x6043ef85371c46) (w 0x219c05a88410862 0x14e427c87fb088e 0x2aa43fe44318ab2 0x2aa443444478a4a)) (q (w 0x20f405a87f50882 0x4dc4388431088e 0x13e42ac8e2314ba 0x11062538a5c8863) (w 0x21ea14ac5830529 0x23da223c4ed0aa2 0x11e617584718aa2 0x3cfc0d389210f1d))) (q (q (w 0x155c3568235143a 0x11e20d3c1890316 0x69c6e9447985de 0xde0c480370112) (w 0x1b2248ce77104d 0xfe421082591312 0x132c22f8a69189a 0x122c1758479042a)) (q (w 0xb7c3568a9f1c96 0x155c17785510392 0x1ab457a869680db 0x1b42c142158aae) (w 0xa52036ca9f042a 0x229210ac5570d5a 0x125c52e429580da 0x1fd427f855710e2)))) (q (q (q (w 0xbac03682df1786 0x21fc14a847905de 0x86a036c5511116 0x13ec580421b86ea) (w 0xa8c368429589fa 0x29d415d8bd50476 0xa8e0c18b4b0942 0x1e2a177caa714a9)) (q (w 0x14043d1442182ea 0x214222fca5d11b6 0xf3e4558863079e 0x220400d87c1112d) (w 0x36947b144798aaa 0x126e12f80b514e6 0x3f1c66c85830779 0x132603c8dbe894b))) (q (q (w 0x3a72265c9f7104d 0x395c71544cd96ba 0x20641878e9d1b2e 0xe6401f802889a3) (w 0x2ac4445839f0ef6 0x267c4ce8ab90a0a 0x203c26880e502ea 0x48418788610fea)) (q (w 0x2c2668391025e 0x3a7403c858718da 0x1dec44540299032 0x134401685010fb2) (w 0xf0c1e287f5101e 0x1bac4cd84e309be 0xa462a87590ea6 0x133409781210852)))))) (q (q (q (q (q (w 0x50c43f88191d3a 0x3e8c6dd40299d3a 0x209c74e84cd0052 0x2252014c0791b8a) (w 0x3a74082808d0166 0xfe00d8c40805b 0xa4264802d18d9 0x3b42014c30f10e2)) (q (w 0x3a74082808d1c7e 0x285c74e402d8052 0x3a740f4802d0012 0x285c00440798992) (w 0x132401682370116 0x365a03cce9d00f2 0x390c11683230cf2 0x1e416582c7005a))) (q (q (w 0x247c26480291d3a 0xb600d88948053 0x1e626d855b07e1 0x3bc4cd87471562) (w 0x89c56486ab01da 0x1234249802d0722 0xa42ab88710852 0x30340d0402d907a)) (q (w 0x164c58a85ab0022 0x1ddc3c185810b1a 0xe4439e873b0dfe 0x1df43a380790786) (w 0x1ef435582271336 0x123424984951592 0x21c410b80290722 0x2fba008c02d0aae)))) (q (q (q (w 0x152c22a807987f2 0x140dc8a0b00ea 0x78c0f28d79191a 0x38741588c450722) (w 0x161c2c1862b0c66 0x1ad445240b38d5a 0x14d46fc82531b1e 0x641588e1d0166)) (q (w 0x160c2b786330c56 0x15442aa86ad00da 0x21c435587470b0e 0x109445180290aae) (w 0x155c43884950022 0x155c20a4011805a 0x100c269889e8167 0x3ff433540e587f2))) (q (q (w 0x19ac02141a1934e 0x68400c422789f2 0x357c40782270ace 0x122c469876501ca) (w 0x2184014855500da 0x4444a802d0166 0x125c05e40118d76 0x155c43880110d76)) (q (w 0xf2c0ad40119f66 0x22c0968a1b00ba 0xb600681e500ce 0x2dcc65d8405053d) (w 0x12542eb405d8052 0x22e014850e80cf 0x15a205ec0290de9 0x257c41340e5892e))))) (q (q (q (q (w 0x6862a6860a82b7 0x23a113c0290575 0x94e00380051512 0xc82158c1af1ab9) (w 0x15da15dc0290336 0xb1e2a88ced0a56 0x882111c0290445 0xa41be42218052)) (q (w 0xdde0148376861f 0xb0a160c0290581 0xa41bc42c38052 0xafe01482be86f3) (w 0x2cba162c0290589 0xa452e437d8052 0xf2e0148ab48733 0x1cfa1f8c0291551))) (q (q (w 0xa453a44158052 0x13260148a8688ab 0x235a266c02911a5 0xa45ca44d18052) (w 0x137e01487bc89a7 0x1aaa271c0291591 0xa43e044ed8052 0x142601488da8a0b)) (q (w 0x2d32287c0290e81 0xa45b345278052 0x14c60148b6a8a57 0xf421bdc02906f5) (w 0xa432d43d18052 0x150601486b88a73 0x2b022a6c02913dd 0xa45d1455f8052)))) (q (q (q (w 0x16160148ade8afb 0x2eca2c5c0291635 0xa4124458d8052 0x16460148f988493) (w 0x2ab22c9c0291419 0xa460e459b8052 0x16fe01486c08b57 0x316a2e3c02911f1)) (q (w 0xa44db45c98052 0x174e0148ac28b97 0x2efa2f2c0290f75 0xa468445f18052) (w 0x17e60148cb88bef 0x32822ffc02916e5 0xa42e6460b8052 0x170601485c08b9b))) (q (q (w 0x22a230cc0291799 0xa42fe46238052 0x18ae0148cee8bfb 0x1282318c0291a1d) (w 0xa45fe44a18052 0x144601485108c73 0x354a31ec0291645 0xa477146518052)) (q (w 0x19660148d748caf 0x67a32dc0291305 0xa4698419f8052 0xa4601482908cdb) (w 0x38da34ec02913f5 0xa41ee46a38052 0x87e014821e87bb 0x8120b3c02902cd))))))) (q (q (q (q (w 0xa477842058052 0x1ae601488c88d57 0xf02263c029098d 0xa435a43c18052) (w 0x1036014840c8d6b 0x6da1ddc0290775 0xa40d141b78052 0xd76014835c8347)) (q (w 0xc82292c0290a49 0xa41b943218052 0xe26014838886e7 0x1102218c0290861) (w 0xa410d44418052 0xa8e01482a28437 0xf3a22fc02908bd 0xa423c43cf8052))) (q (q (w 0xa6014815288f3 0x11520a9c2770581 0x2aca0cac4d1032a 0x155c275454f8a9e) (w 0x1b062ef896289d7 0x3caa36bc55106dd 0x154463346db8aa2 0x1b7e2a889348dbb)) (q (w 0x338a168c67505a1 0x155c43246eb8cea 0xa1e1438d6c8deb 0x3d7a37bc0b514f1) (w 0x19fc0a346ff8aa2 0x18ce2ef8632828f 0x34ea384c67f1bd9 0x62c1d4470b8cf2)))) (q (q (q (w 0x1c6e05a89cc8753 0x3d4a1afc0b506bd 0x19e461746c38d86 0x1cb62ab891c8e3f) (w 0x6ea397c5510f61 0xc64e41bb838e 0x11ce239886c838f 0x13ba23dc0b508f5)) (q (w 0x1c23344ef8cee 0x1cfe0d98b3488cf 0x21823a0c24307b1 0x22dc441474386f6) (w 0x21842ca884e8e9f 0x1d4e3988751914a 0x13ca3aac3f90a1d 0x3cc2279c67b0872))) (w 0x184c4e247598aa2 0x6138a82 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224851335921670),(6,123160269013145),(8,122608432889945),(9,139104395567159),(12,9298280532060026970145),(13,15503974515),(17,8523359635189950996526),(18,76171514199764864320847987),(20,522480784801194034),(21,82209907429036953385967623),(22,67708074128155945303482507),(24,123159598211216),(27,37056652398461499514409124310803366002),(28,8855274904080005603375),(29,114910240563337),(31,8523413693229625106547),(33,138553095626845),(35,100948737437589397385576518),(39,623997041889021602946918129745),(44,139104395993307),(46,5111721881941108215357835066400800),(47,623988277804297955955510034580),(49,66801010747487710352638086),(51,12987052816778589241376),(54,1121518917392867442),(55,8117490736470296862868),(60,9187564032777598115921),(62,6369444173129997105282663248683041),(63,132503030833198),(65,79724190720046),(67,53199193202678539496857735),(69,428),(72,130303873360038),(73,9335047882586253582369),(74,8302021240796919079064),(75,12323460919185893883918),(77,1824007880823758854),(83,8006823773479730552972),(87,846853145309220565352855535686),(89,136354407915609),(90,1581239),(92,139102583791803),(94,432),(101,9224214310052397408371),(102,31132016818603418980769802),(103,126034796605192810220724249),(107,16846266539),(109,106114953085081),(110,4462655056206179551408873255616652),(111,9150287701274698194977),(114,12986944724889504055321),(116,104576695600647841765367834),(124,824256600088977543),(125,8191322754810400415879),(126,8486502173637977514081),(129,8486502191233452327059),(133,7932937721842857205875),(136,9335047880387297435681),(139,127008559865971),(140,8892371074009718390919),(142,8338914727845095194738),(143,959382729375531144),(147,842257252488396934),(153,9334894770645156020338),(154,8191345281052122964082),(155,1139532211961094177),(156,986394433817034909),(158,9150621010532305518689),(162,999919526350274707),(163,67103463626389338171990131),(169,170436315242518),(172,9298276029017134923869),(173,1040432131183132718),(174,76171514199764864320528555),(176,5132066196709777698117437411999896),(177,7504776310391119793763775733227530),(178,96217603424401),(179,36573585126071831024336928),(180,1008911880117485601),(195,222104838832168),(202,75565611903423514411458582),(206,1585320401255989325),(207,5071152112789360590018540078555178),(208,123709756219537),(209,93702598165046504173453352),(210,76473782453554135669293171),(211,37056652398461499514409126510363525234),(214,5111781304272878963901548773171247),(219,4362567728),(221,9298244480727046742150),(227,1126002722925109387),(229,123707608768662),(230,128105588318377),(233,9335183041708808675494),(234,1130522268155568263),(235,1135039610202054831),(236,72845455328593169156866193),(245,999901383535984811),(246,123709488251033),(249,9335174024612338540658),(252,1585329197751697440),(253,1414190210337841178),(255,4169428079252425007121),(256,5132066197616139823258006413705330),(258,4464621025927757307936),(261,1855518784564232221),(262,127005338452103),(265,9298244504368895197200),(266,8486506696482615648370),(269,279803768724200844554167287857),(271,8486322008206633984042),(272,1360113478899417102),(273,1360113478899384334),(274,463901001343385614),(275,4362567712),(276,869298093920968847),(277,9150666051479267631279),(279,8043618181885793083527),(286,74962256289212361784475745),(288,616562149832781928407183270028),(292,76473782453520594457075744),(293,1126020317459988618),(294,596749969535240828280741437582),(297,9335065906880971956367),(299,139101174456495),(300,127005338443921),(307,856729468851422489244722987090),(312,121510666362994),(313,9187564043226246914162),(314,9187564043225642967215),(321,1099004767009914994),(323,995415378645115026),(324,999917325313523857),(325,14429692051),(326,100617462112370),(327,58337607614449670245531799),(328,1441214007528095791),(329,9335047902377999753249),(330,307044495029292585181373857844),(331,100617327632498),(332,102816350888050),(334,819754100241612915),(335,8264825971336050040848),(337,29319808725840388128186390),(340,17833685210873310782750726),(342,1004418178309595250),(343,76170370280908075173650465),(344,1040432130981781618),(348,67103500510853794400239756),(349,11437445244293988343833),(351,170427993702438),(352,170427993702422),(353,170427993604118),(354,1396146124410372118),(355,139103322169552),(360,1139531664957284466),(363,1504264402646474766),(364,12618117929805699014681),(365,15101288562),(375,8302034753247417917585),(378,30243588173643284125625554880701776006),(380,136351657074840),(382,106115489734702),(383,999917878961627271),(384,9335174030110903509197),(387,1414163272303001642),(388,1414163272303001626),(389,1414163272302936090),(390,517946396431958042),(391,175926222913568),(392,604181540218852525506794217586),(393,41875773348792590762849120620622618768),(394,1085491220154261661),(395,9187564044323611082927),(396,1589907022936866903),(398,842266599142613106),(400,1396163716931960857),(407,292766414526455825),(411,37782510950181813489213480),(414,37478951172067865624117276),(425,869296994476482732),(430,614085967375191324306421792800),(431,76473745587108477003858034),(432,73752813929218680074698866),(434,132504104689839),(435,569519521498012310903213572211),(436,1072075721242671580855396352014),(437,1950094376000938016),(438,122060488958091),(439,122058072866969),(440,1855597951952060504),(441,76473745082632744527650841),(443,175926223011888),(444,175926223011872),(445,35738154827808),(446,562985690770702365),(449,186372858675272),(451,1139547609620979900),(452,240187873930778820818529165338),(457,62871005601484240931922062),(458,9187519002281500024982),(460,53332488683552),(468,1022419381807079593),(470,127243279833567804797796360),(472,1040449172807999603),(473,85772108046369),(474,100948663637102303664816142),(475,1004408832326492313),(476,869296994476482717),(477,554663030919910800977254080536),(478,1099002568859426930),(480,67707889516590669651984416),(483,8523395679382683443335),(484,8302021236950171861131),(485,1441220604597633053),(487,96723363809152959758860320),(488,436899196801646618),(491,940872213068901044927098134600),(492,562985691509030944),(493,1085494515534733454),(494,614085967374930066595136536608),(495,9298023790046486437952),(496,1711506404651270204),(500,123154966519841),(502,56523739202121217682391154),(503,9224471039421151887474),(504,68727597850712),(505,183623811153934),(506,183623811121166),(507,6862891436133170233377),(510,1657393389933232205),(516,7626485627223284985439337119621164),(517,8043645186437167136801),(518,4243165518152532975645),(520,106114617548942),(522,563003285842886688),(523,1085495065290580110),(524,1121520017172832401),(525,65893541556476894805155872),(527,1585320401323008032),(528,1441187618846122009),(533,1585333595798208585),(534,916177787583101432530488442964),(535,106113409425553),(536,74961555258889965166026849),(538,91282385720947998554710030),(539,968391032034115718),(540,120410953375858),(542,118211661160562),(543,1927576378669490208),(544,544988887400054809),(546,9597673518),(547,8228229747156544340001),(548,13691846741),(551,1139516820677845145),(554,3691397142),(555,9298194926832661831741),(557,1135041810433212531),(558,68009973429076834695446672),(559,8855418993431571333149),(560,1135043461982658740),(563,67102319775117888913080459),(564,35737282281489),(565,871585958027008451779867836448),(568,122608432644129),(569,6937138747480824195424324179132471),(570,1540279456911474710),(571,1540279456911376406),(572,8855441521326923907159),(573,76171477090079192420417688),(574,14564253847),(579,118761685827734),(584,837766299258241070),(589,72846082653009010824175768),(592,1837521980388278297),(594,9335174024063052259442),(597,80273946525742),(598,119311441690777),(602,549711876185148496196490444952),(605,139104395993303),(607,1826902),(608,8043483061251782426657),(611,517963990832963606),(612,47832447205401),(613,14429937710),(614,413),(616,8121122904),(617,62128917282904),(619,871610736541923761314897461318),(621,1558296054712647754),(622,117657945710681),(623,420),(624,1558296054712582170),(625,416),(626,1139542662221308018),(627,1008928925030752401),(629,1017936123883069554),(630,424),(631,76473598008653389695246451),(632,206723823378520),(633,8191345281056015335538),(634,619037123106316535034809565299),(642,517970588104065111),(644,53332220182560),(646,1837521980522823709),(647,53332488618016),(648,62129386946608),(650,105563586494497),(651,37480131907821365445066780),(656,139101174358169),(657,9335169526510470668403),(658,623996741243946144036853047321),(659,563016481593065532),(661,544988887132012576),(664,544988887400448032),(666,8486322025807343861928),(667,14429692049),(668,9298240003512141242456),(669,999919526753034397),(671,123158188392481),(672,66528037625944),(673,871585959133831136440144814112),(674,1035948325248360595),(675,544971292731113504),(676,911161652310523858267926855728),(677,1504258906229702670),(678,8121024600),(679,1121520016703504534),(681,986406525491798130),(686,74962256122560483270262928),(687,563003285641101341),(688,11437499287489785290777),(689,1585320401323098192),(690,1585320401323098144),(691,1585320401323032608),(692,1585320401054597152),(693,12765664862997775466522),(694,9224218816401273864307),(695,1139547610090717298),(696,5111783787105867728240463497011400),(697,1855536378965327952),(702,8855139800491848597592),(706,4169432579004432777248),(709,62128917250080),(710,4464621025927824416800),(712,76170370280882236046180384),(713,8855301932277457191000),(714,1441220604597854240),(717,50583642456090),(719,8892371099301103132841),(725,517964540790104090),(731,11438017216840095686703),(732,1013424275099574408),(733,106111194562672),(735,1441214007528095776),(736,1035947775424593934),(737,1139534415615680627),(738,136904701657257),(739,4362469408),(740,96722330575308749361905696),(741,11142914363599129722894),(742,508963388580306958),(743,9150666051479267508390),(745,124528251687765581851271200),(746,37783396483989687744757812),(747,12987052816778656350240),(748,4132561606655254822952),(751,16845856882),(752,123709018407069),(753,8855504620655008465011),(754,563016481593196636),(756,123709487816849),(759,8043483061248158343201),(760,56630755123222),(761,1657386792527724592),(762,1657386792259289136),(763,563003285104230429),(764,8486466123397393989648),(765,15906513073),(766,175934745739296),(767,76170222544830296958304288),(769,14899962043),(772,8486344547104082747565),(773,63779392602162),(776,27112816739),(777,886432171444096446914219532326),(779,111829881506892948957519927),(780,8043483056850581782560),(781,8191048005542827139206),(782,9187564043225575850098),(783,134705409581170),(784,9150593984536695742522),(785,9150666047623862616096),(786,138003944464498),(787,14757935755252007075892),(788,124808731189362),(789,58337164316062421180694550),(790,1126034062429274226),(791,1126034061355532402),(792,981848498159411250),(793,1017928977057464434),(796,4612231007314721300560),(798,58332847759930375180304398),(801,9335133488915277914257),(803,846825948315481241548315213846),(804,136905641074802),(805,136905640812658),(806,139104664330354),(807,139104664068210),(808,53332219731985),(809,1139540460714762354),(810,76473782548150619974631605),(811,626473225859240709242608680985),(812,2454429082889463320898803954155552),(813,10133889074),(817,123709756252274),(818,206716307144808),(819,206716307144792),(820,206716307046488),(821,1139547609688113266),(822,544988887064903712),(826,16980598898),(829,16846119026),(830,14899699826),(832,1135045109437907059),(836,707149263667282054),(837,1711436585662906428),(838,1711436585126035516),(839,15101296856),(840,1130536013192208592),(841,842273747041992818),(842,7084369463005371957271),(843,76473745587107379573063794),(844,53330676506653),(845,4243021385370123419674),(846,76473782309405406984929305),(849,1020135437826175645975857856537),(851,118208037208198),(852,122060489253019),(853,4612231017210392829981),(856,1035946121862733938),(857,16980385906),(858,563003285842821152),(859,132502896615563),(860,8265145704920300388390),(861,1826912),(862,139103322177693),(863,16980361330),(864,869297544567668850),(865,1121528813467713693),(866,213856219643910),(867,8191336271652905345139),(868,4464634536726975152160),(869,34456525915544702910005266),(870,72845197015616696140071048),(871,123709488234649),(872,224853617901608),(873,3449143),(874,3023169),(875,123707340308633),(876,3547451),(877,123706803437713),(878,139104932864208),(879,139104395993304),(881,12323460986806127427598),(884,3514649),(885,1139531664151781490),(887,842267148361449518),(888,139104395731097),(889,1008911880117420065),(890,14429593735),(891,1116998823077904536),(892,139104932864145),(893,102814740201606),(894,162181455118376),(895,9335151503315935133873),(896,164378196393990),(897,999903033608749227),(898,136355549855849),(899,3547439),(900,123709756498077),(901,1139544860908806312),(902,1080969473349263407),(903,824254950284607626),(904,3383607),(906,139101174456477),(908,3547447),(909,8301998709602629304454),(910,3416379),(911,9334894775044209459368),(912,13208332681419566800943),(913,122606016217116),(914,1441220604597854256),(916,968370137488081042),(918,75567051222394758155649138),(919,76473708689101886349090931),(920,3547457),(921,3285347),(922,3210111812980367835146),(923,3318099),(924,220457719136328),(925,222656742391880),(926,224306009833544),(927,69822329095781459772366963),(928,4611978784841914384401),(929,105557143191584),(930,127008090284167),(931,3481935),(932,3514703),(933,869293695941566632),(934,1824024375511933004),(935,67103463639914435134963866),(936,1441290432110084128),(937,1950197190002950176),(938,114905475416096),(939,3514711),(940,123705595404427),(941,3383355),(942,27112915043),(943,3514715),(944,76166606717246485918351392),(945,9224389968580343652466),(947,86321730297995),(949,1013428123927191666),(950,12618009843414642122777),(951,11585118278274758623261),(953,968374537145081902),(957,123706803404945),(958,3449191),(959,3481959),(960,8191300207120281772121),(964,4132561611054912176172),(965,1441187618846146589),(968,463901001410535438),(969,1008911879848984609),(970,1135011022429847708),(971,3416435),(972,3449203),(976,126447528566823),(977,1080983763846643793),(980,968374536943911051),(981,1794162),(982,7896026202252887867535),(985,9224218816401005461676),(986,2072795),(987,8302016720153116524682),(996,616566683415326501548720259187),(1006,9297807598024261525520),(1020,106114617417881),(1033,139103322202320),(1037,15101296841),(1038,837765749099610250),(1042,116008879775878),(1044,75566054927062595078873230),(1045,702645114417717281),(1046,106114751733806),(1047,9297816617319285096494),(1050,1004402780179947574),(1079,8486466127797655748697),(1082,11437499275394888933414),(1100,8265006138415116664865),(1107,1139543211641364653),(1111,118209245290641),(1114,13577348635934461534225),(1116,911198830801367131686361899025),(1117,9150621011629736509529),(1118,9335133487815766483058),(1119,118210050474118),(1120,3449209),(1121,132502560841774),(1122,76473708675590536100249633),(1123,1040432131049119914),(1125,1085494518957400233),(1126,118761685409906),(1127,36574175471427284195606553),(1130,32989308665882),(1132,1013431976446206097),(1134,8892344075503913148561),(1136,9150666052578712469672),(1137,9150666051479267909830),(1138,111610229284998),(1139,103372345069028722682322966),(1140,11142297321521979711530),(1144,118209245233290),(1145,864776900563828769),(1146,1044962122311065646),(1147,123158188458017),(1149,842271545871089778),(1150,118209782169742),(1151,1657403835293696065),(1152,1085463728604979342),(1153,9187564043226314383574),(1154,986406529451376754),(1155,139103322112157),(1156,9261387053816064991401),(1157,12323460989013405073422),(1158,1139548161054187691),(1159,2629947),(1160,15100723342),(1161,106115422855313),(1163,1044962122311065775),(1168,842269349062525062),(1170,14429659278),(1171,122060220350617),(1172,9150593972439249518625),(1173,11806208974139200765984),(1174,3514721),(1176,139101174177937),(1177,1008927827197239452),(1179,136902151102621),(1181,1085491220154384537),(1182,76171514199764864320585902),(1183,10537361542),(1184,3099395317540793450536),(1185,139103322218696),(1187,12953419929),(1188,1013431426623348850),(1189,127005875298350),(1190,2398346971951317434382),(1191,8043428983966091452445),(1192,14698111110),(1195,3449175),(1197,106114617548957),(1198,139101174358189),(1200,16779010195),(1205,9150593986731289845789),(1206,12322888965331752198158),(1207,122058341294225),(1209,12550627462),(1210,122057535996043),(1211,122056328028307),(1212,122058341294227),(1214,56826413423925238221193362),(1215,837748699420811279),(1219,999901933358727307),(1221,8301552779565730226191),(1223,1085489567732277393),(1224,842273747645841542),(1226,14698602643),(1227,999917328869826583),(1232,1139534415615697111),(1234,103371644061172647422779414),(1235,1139547610493419634),(1239,1085494517078286505),(1241,604182447244844245856861970483),(1242,139104395731117),(1244,9150602993386829267058),(1245,1044962120432017583),(1247,1135012671697158205),(1248,8486340029205837258813),(1249,138548934615101),(1252,8191327264458348347539),(1256,3481969),(1257,122056328003723),(1258,1135030266030686301),(1259,1441187618040840209),(1260,1085494517749383337),(1261,75564800543959236167942259),(1263,1135039612819210412),(1264,138554639777961),(1265,1441283833831366688),(1266,76171477306276163790143656),(1269,864788446912544912),(1270,136352328163480),(1272,118207634555014),(1273,14429642890),(1275,14429937839),(1276,9334894774494520754291),(1278,9224214307853307166858),(1279,1013431976446304467),(1280,146092642405521987571854491654),(1281,1693419988063027285),(1282,1693419988130209817),(1283,12282159242),(1284,13651153631026661179442),(1285,837765749099577482),(1287,16980303986),(1289,869292046472192081),(1290,123709554925713),(1293,103915594293390),(1294,96218677321870),(1295,76473782579687363580633203),(1296,11585073225236054728730),(1297,96768432914478),(1299,8265006138415385100321),(1303,74961702850856957110714520),(1304,9335151511560124850348),(1305,132506252443793),(1306,1085463729074913426),(1307,1017936124017287282),(1309,1139544860908855483),(1311,8486322008206566809616),(1312,6862891440529069260833),(1313,8486502191235264069766),(1314,15101264077),(1315,6936818041063652671602),(1317,8191349782456284315798),(1318,1135039612752101545),(1319,13624746122),(1320,14966702233),(1321,76171514199764863985188979),(1322,123709622509772),(1323,7084401006900703273116),(1324,136904298930380),(1325,121510196510920),(1327,106115557032093),(1328,123709890977992),(1329,931005870987166365753912754266),(1330,9335178535360402260177),(1331,1135044009322422387),(1333,9187559539076595622088),(1335,8486326530506415587462),(1336,1040428282691068039),(1337,12953493680),(1339,62871522186868501603516555),(1341,132506252378321),(1342,122056126636171),(1343,792728652374745227),(1344,1139544861982818418),(1345,1085491220087234717),(1346,9150598492536249622680),(1348,139103321661585),(1349,14429667481),(1350,9224241334398806737050),(1351,118210050629785),(1352,123709958095049),(1353,76473782579684614801662067),(1354,9597706286),(1355,119311374540934),(1356,1121520017173307600),(1357,123707608735891),(1358,1139544861244612796),(1362,9150593986729276547159),(1368,3357685765020355543046),(1373,1121528813870252208),(1375,27506272503542194532073478),(1378,8117274542246028517515),(1381,940939013525403965817992208413),(1382,1035949972368244883),(1383,13208337187767973240879),(1386,14698127502),(1387,84672462856331),(1388,76473745582602679024566386),(1389,1585333595798052896),(1390,76171514199764863985320051),(1392,1126003273486450845),(1393,79169199677487),(1394,72844901764127625510502540),(1396,1040433780785995891),(1397,8191336271657335070835),(1398,999917878962176135),(1400,98967926202513),(1401,75566866754955670596518002),(1404,9150422813660022513722),(1405,12987052816778924843040),(1409,13208413754460270772294),(1414,1121530463808970968),(1415,1441187618846318624),(1416,122057535963281),(1417,105563586043937),(1420,9799082127),(1424,123709958037712),(1426,569508639874179046496250413171),(1428,1126002723260850315),(1429,1121528813870252205),(1430,9335137995815923720368),(1432,123705394077835),(1433,1396151622304153638),(1434,6863013045421294633075),(1435,183624683593798),(1436,999920074092609675),(1438,103915929821352),(1439,1121520564580032626),(1441,1121520017173348497),(1442,12323397936965328486480),(1443,3394610777814538248221),(1444,12765561280206010277917),(1445,436884901674221593),(1447,7785363769252576936051),(1448,127000640020519),(1449,981886983818403975),(1450,9298280541963484373200),(1451,75564763627949240576204915),(1452,9334894772295564476554),(1455,32989308600346),(1456,11806208973588706598929),(1457,16711688364),(1460,12618009843415447429145),(1464,569508639874179046496250486899),(1467,517946946456313882),(1468,9664061455),(1469,33853797224871843798065196),(1470,8191340759862054609031),(1471,1657386792259166225),(1472,1085473625753395357),(1473,8486515705333084250312),(1474,132504104689837),(1475,139103322177681),(1476,9187564043226314358984),(1477,999917878961135639),(1478,14698127510),(1479,871585959134110364018242494496),(1480,999917328870269063),(1483,118761685926041),(1484,139103053611165),(1485,12765583798204147130397),(1487,132503232192657),(1491,1085494518957662409),(1493,132504104698001),(1495,1085495067505336465),(1496,1139534962821079154),(1498,9150548933144977547322),(1499,1135039612752502985),(1500,4464634536726975143968),(1501,106114953126033),(1502,96768431890447),(1504,75564763627946491797192819),(1507,9335174030110903509175),(1508,1085491220154384596),(1511,121510196109427),(1512,132506252443863),(1513,6936818041062712983666),(1515,619037123106316508645993562227),(1516,139101174341777),(1519,72544146395566073649102998),(1522,1657386792259026961),(1523,9335178535360469369037),(1525,846779546565165170),(1528,136903762043084),(1531,136903761952921),(1535,119857237205085),(1536,842273746773524627),(1537,136902151209131),(1539,136901480054956),(1540,9298276029012705771609),(1541,132502963167313),(1543,225331384385906641607801888774),(1544,9298140877039728304144),(1547,8486511163792654278743),(1548,1139548161054572717),(1549,132504104575133),(1551,36574286205931623916429337),(1552,9335178535360469106861),(1553,12987070831177367224352),(1554,9150589446846235230297),(1555,25390246441294180282368039),(1556,557140121031213908621675118728),(1558,1585329197751664672),(1560,120960977551547),(1562,1441187618913378336),(1563,1842034374364004401),(1565,37782510950181812616658984),(1567,127006881923177),(1569,100616522227758),(1571,1126020867820175514),(1572,9150593952648576835612),(1575,1139547609889472693),(1578,12618090917005437362198),(1579,981904029939548275),(1582,12618090910408166268950),(1583,12618090910408166268998),(1584,837770147146031219),(1585,122058072866963),(1586,16980361403),(1591,1085495068377948360),(1593,75567051289957547115929773),(1594,132503030800430),(1595,122058072858766),(1596,37783396502006285545832488),(1597,1044962122311319761),(1598,76170628670473785845645468),(1599,120406322323590),(1601,74962256293718162515812518),(1602,80274080784518),(1603,9150404798711757217846),(1605,14020088505352482938909),(1606,75566202600093828680663154),(1608,103916399558813),(1609,14698029195),(1610,1747432393037717551),(1611,123709890822301),(1612,75566202636138018593980530),(1613,1819489987075645487),(1615,1126002723327918234),(1617,72544293802866782663671952),(1618,74962440720620453369135219),(1619,7674638264415126954119),(1620,123707608768647),(1621,981904030141407378),(1622,8486322025257252274310),(1623,4868328016752475135566624815448204),(1625,123707608768654),(1626,1044962120431878259),(1627,106114483200145),(1630,1085491220153868441),(1631,122060488777873),(1632,96723363809133160428855328),(1633,123707340333203),(1635,85221950218374),(1636,10403111055),(1637,106394622792077815088644128),(1638,9150670557827942441133),(1640,1103501218603778216),(1641,950359589014364275),(1642,1013431975439179921),(1643,98416425255046),(1644,1139547609687761010),(1645,130304208887976),(1646,837765749099683982),(1647,62126769430560),(1648,995413728706117746),(1649,9335178522162302787698),(1650,9335174018562608398450),(1651,6863013050368560021639),(1652,9261310487121888723118),(1653,8523413684433464967302),(1654,123709488234700),(1656,1657452763560812561),(1657,409863304178384925),(1658,14429937811),(1662,846779546430947482),(1663,2213875031462885253146),(1666,106115490021547),(1667,1396179110363324454),(1669,8264789916149141069856),(1673,132506252435609),(1674,85770296336475),(1675,139102919409821),(1676,963870386017198219),(1677,17833574512392270791196678),(1678,103371643899063401802555474),(1679,8486511180284925698087),(1680,138548934844507),(1682,14698340499),(1684,9187564043226247209074),(1686,1859699),(1690,869294244422115472),(1694,139100771729565),(1695,120409074057386),(1696,122057535963271),(1697,122057535987847),(1699,14698094739),(1701,15237447501882203758617),(1702,11745247375),(1709,9150287705671201398812),(1712,1040455773099180166),(1713,1035945574924869696),(1718,995415378779332754),(1719,13872496536165609562177),(1720,122058072965267),(1721,999901383603069070),(1723,9335169526511208620205),(1725,28724166703),(1726,9335178522162168692904),(1729,129665780637790831972638742),(1731,1008891537675518010),(1732,100616858042521),(1733,869293695404581009),(1734,102815948431406),(1735,131956428898385),(1736,118209245290631),(1737,5756032738067560767504),(1738,102266662412460),(1740,842268247806033966),(1741,118209782104209),(1742,851277098341736614),(1743,846818694760842776950768074774),(1745,1035927981665935530),(1746,136905372737755),(1747,999895335081001099),(1749,12081045675),(1755,118209245298823),(1756,9298172445126194438300),(1764,136902151078056),(1765,56826413423925238221193367),(1766,118210855911559),(1767,7084234337974791905344),(1770,1135026963334570077),(1774,1540287703315832914),(1775,136354877808745),(1776,1135028616763613340),(1777,3357699280217485934598),(1779,1044959371652808806),(1781,1080969470195408960),(1784,102814606057614),(1785,123709286916241),(1786,58337570675922776699854991),(1787,623997649045466828586660102296),(1791,1121528814205984944),(1792,1085491220154286256),(1793,9187514500331542864072),(1795,132505379938449),(1797,972877035583225992),(1799,16108036313),(1800,130872714015390714659561527),(1801,9335151509361906786461),(1803,9150422813659485626426),(1804,869298094256545960),(1807,1117015863091470423),(1809,1117015867252736089),(1810,15101264080),(1811,7932924208295196156042),(1812,123155503587415),(1813,123159664853081),(1815,12618117938603604238358),(1817,1396179110363324438),(1818,1085491220154228889),(1821,1135044011469701289),(1822,102816149790859),(1827,105562780868657),(1830,122056059527303),(1831,9335169500119573962904),(1832,9664602193),(1834,1855549574514278488),(1835,16980385979),(1837,12322888965331752443921),(1840,1135039612752240809),(1842,100616992145561),(1844,702640713217220636),(1846,8855504605810728960144),(1850,74962293209700666021634190),(1852,16711606444),(1853,122058072891539),(1854,1121528813870227632),(1858,15100756118),(1859,569520126145240954462455267481),(1863,999919525544738950),(1864,122056327938187),(1865,8265127738903054368801),(1867,916113412467674390415538610231),(1869,846779545692618803),(1873,14698127495),(1875,1013431426757615773),(1876,1499200),(1882,69519950035413761118060678),(1883,1932092624492707862),(1884,122057536020619),(1887,4169401058205087686688),(1888,1139544861982556347),(1889,614090803336760244048189653136),(1890,103367622207080622914215958),(1891,1040432131317530791),(1892,1589839392301080608),(1893,1013394588352782470),(1895,1040437628540108969),(1898,9187564043226314358957),(1899,1040432131384664214),(1901,8043618171438351753274),(1903,75264524642109965081100456),(1908,139104932995265),(1913,702645114417979425),(1914,66498447197157976588845200),(1915,8892267494516890919081),(1918,11437499296285878313007),(1919,9150620988537844391975),(1920,76171477306277264442646680),(1925,1441290432109043760),(1927,106115489980561),(1930,16711516313),(1931,132502896590993),(1932,106115489964177),(1935,15100756110),(1936,96217603448967),(1941,122057535996049),(1942,1040455773099180175),(1944,122056327962763),(1945,999885438738112646),(1951,86321931640974),(1955,117661771554950),(1956,1013431976446296209),(1961,1121528813467713756),(1973,1121520017106231513),(1979,1121520017173250252),(1993,810744151335379086),(1995,122058072793223),(1999,76171551124775457265172594),(2000,9664471121),(2001,102816619585650),(2002,122058072891537),(2006,792727003308638254),(2007,277331515386208960439967612972),(2008,1135044011469643825),(2010,1121528813870096557),(2012,1035907085978312785),(2013,1121528812326428817),(2016,981863890114265169),(2017,1040432130646196270),(2019,139104933027954),(2022,8043618171440365453455),(2023,76473782548146221928120477),(2024,84672462856327),(2025,84672664182919),(2029,53198934853679317580349574),(2031,1008927826593251472),(2035,138542827675707),(2037,85766269542459),(2043,1139533315029967005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526287 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155c2c18629078d 0x18a61928226878f 0x1154045860f1d6d 0xb023b4c0eb09a2) (w 0x20ba307c6670c1e 0x26fa3bac827011a 0x1ac23bbc13f025a 0xc67346b181fe)) (q (w 0x1e16728890a8f07 0x1a323c3c5950fc1 0xe2a0fdc33103f6 0x35607880d50d9a) (w 0x89a198c48d1561 0xc9411446cd8676 0xa0409083071e3e 0x2c32114c1db061a))) (q (q (w 0x1952183ce7d17e2 0x295a32ac35b1732 0x384c34f88c7069a 0x24405a86ad121a) (w 0x13e4124434d835e 0x280c1fd85168d3f 0x11042958adb07e2 0x1d940878885184a)) (q (w 0x143a3c7c4cd0f4a 0x1d241fd83f307a6 0x9b44ec43d38116 0x1e764dd88268f37) (w 0x1e9e60d8b8113bd 0x3bcc137c26f08f5 0x1abc1898ef48f63 0x1e9c5d586f7056a)))) (q (q (q (w 0x1532189cc1b0aae 0x169c29b87df094e 0x19f40c087b10626 0x15f2189c2710aae) (w 0x15f62ac8d5b13aa 0x155c2b182891f41 0xa2460847a78516 0x1f7a144c28b0aae)) (q (w 0xa243d384a70a6e 0x5dc0c083130afa 0x13da144c4cd0eca 0x4c456a8ea311ca) (w 0x265421c867b0aae 0x3bcc37a8c7e8627 0x283c14489950626 0x1c45d585e68513))) (q (q (w 0x2ce40af86a507d6 0x393c17c82b5056e 0x1c605a813706b2 0x1f7c3ee84a709a1) (w 0x6042ab80710a6e 0x7dc50040718512 0x4844138b77061a 0x7040b7816b0112)) (q (w 0x341c07080e701c6 0x4dc51d88031c66 0x205c38c86350c76 0xfc405e84d10a9a) (w 0x1c47798d5b102a 0x20f40bb85570512 0x66c1614071816a 0x7061408454826f))))) (q (q (q (q (w 0x1c417582e51b15 0x6043ec8177101e 0xa2638c82c480e3 0x18ba038c0710fe9) (w 0x222a15ac2b70556 0x2684177407180e2 0x215a15bc557170e 0x64c68d885507e2)) (q (w 0x1c1c11082230332 0x2f415082710916 0x2640c785770af2 0x11ec11c826904c6) (w 0x2a4063854f056e 0x1edc0a480751992 0x20f44a885e90aae 0x26637a8071016a))) (q (q (w 0x1c404c89f11d09 0x1bd445f40998dea 0x70442740998132 0x104c52a868f04e2) (w 0x1346dc80e114ee 0x2cc415b816f027e 0x2640408f311926 0x1c405a883d0aae)) (q (w 0x1f340b988028133 0x15741bf862a84d3 0x85c3478bd10962 0x70413882f981c2) (w 0x5040b780e104d2 0x155c090812d00a2 0x2643fa80b5107a 0x49417c431380e2)))) (q (q (q (w 0x20f44828ce10982 0x1540388e85016a 0x9a42ab831302da 0x7043fa80990296) (w 0x2d441e814b04d2 0x3a1407080990fea 0x203a17cc0710626 0x2a442bb84a9096a)) (q (w 0x15417c8ce10d1e 0x1c4189855702da 0x20f40e0826885f3 0x3a9c15c4269816a) (w 0x325a15cc5570952 0x15e428f84c195d6 0xbe413482b90aea 0x3a1407080990fea))) (q (q (w 0xc4c0b6804b00e2 0x5cc3ec42698aae 0x1fd404c82f9901e 0x190431f85488627) (w 0xaa45af454990a2 0xaa605e86d90612 0xaa442b80390a91 0xbdc0de80090016)) (q (w 0x157419280b509a2 0xe6266878d042e 0x63c00581bd0551 0xd5401c800910aa) (w 0x484192835906a2 0xc541fc84b50aba 0x12c452a8ea70bc2 0x155c24584a9095e)))))) (q (q (q (q (q (w 0x120a01cc28b042e 0x147c14383af13e6 0x15d42bc8529192e 0x9a4189828b0072) (w 0x1c405a883d0aae 0x345429340398132 0x14c67e8466837b 0x4bc1a18ca9011e)) (q (w 0x1c42ab83131966 0xe601c8099042e 0x155c75c828b11e1 0x299c2b887c88133) (w 0x1a941928b7684d3 0xbde26886351502 0x2a04189c0e11c65 0x48438c86351d0a))) (q (q (w 0x122c17b80bd09a2 0x1fd404c82f885ef 0x8ca1a8c039104e 0x17a415b87950406) (w 0xd44787825d0112 0x1c401c882713ee 0x12042cb82308073 0x2e0c23284590ce6)) (q (w 0x12c41208b4311b2 0x11ec0c48203041e 0xacc12e855706c6 0xb0a038c5e91e1e) (w 0xa2405e42339a3e 0xbbc2ba42419a3e 0x25242ba42898aae 0xace2ab84b30af2)))) (q (q (q (w 0x155c1f889971c65 0xd46496856285df 0xd8e047855304e1 0xe046528e6d0d49) (w 0x6241ab89b505da 0xd5e07b8557128e 0x2f3c04985331495 0x3dc2ab892706ae)) (q (w 0x113c507803905c6 0x36a049c03905c6 0xe4171809317b2 0x29c1b8888a8127) (w 0x23344ea84cd0916 0x83c65b8009132a 0x1dac06d8f1904c6 0x249437a892700a2))) (q (q (w 0x158c43d43578aae 0x46c03789d50b36 0x13343b2848b1b1e 0x306c5c2814880df) (w 0x14159812100de 0xd8c01080fb0aa6 0x234493805106ae 0x249417f8b91084a)) (q (w 0xe2037c9470aae 0x36741c040fb81b6 0xa0c2cc808f04a2 0x122425c84611372) (w 0x2421e80c5119a 0x1441ab806f01f6 0x3dc0498927124a 0xe2037c5570072))))) (q (q (q (q (w 0x1be03780fb85c6 0x15ca08dcd4d104d 0x29c1fc888b099a 0x29e24589d5011e) (w 0x64434d83f71b0d 0x83c05388af0462 0x144192837f0406 0x63c67a8121124a)) (q (w 0x20f403780fb05d2 0x7b407b8485016a 0x155c4bb8927018e 0x24e4ca80930072) (w 0xe0478c8251011d 0x2494028818f0126 0xe407d82e9124e 0x249402880090aae))) (q (q (w 0x24e2ab8039124e 0x29e2ab86a91721 0x3ee2ab84b31851 0x249a101c7031a09) (w 0x1b1c4928557014e 0xe4492806f0126 0x61444940398aae 0x155c363406f8fc2)) (q (w 0x1be03788688127 0x109420582af0b35 0x5ac0908b911116 0x1bcc0838b8d0aae) (w 0x14fa053c039010a 0x5404280fb0072 0x3ee2ab810702d6 0x33440af83eb0d49)))) (q (q (q (w 0x364169835b1732 0x12b425986f3014e 0x3ec0c58e0b096e 0x5404281070072) (w 0x121c62b8488814f 0x61444440fb8aae 0x5ba0afc85f0fae 0x29e0838557014e)) (q (w 0x1fd4430817f0fb1 0x29c01c86f5041f 0x8d46d58236814f 0xa0e05380088463) (w 0x15d2159c55702d5 0x23ca1abc51f012a 0x15d42bc85191be6 0x221b1c0390aae))) (q (q (w 0x29c1b18a550792 0x155c0848357132a 0x29c4a882b301ee 0xd5e05389508567) (w 0xeca141c9950505 0x324c3e743639516 0x2454587f502e6 0x29c01c8363100a)) (q (w 0x12d42f04173932a 0x155c545851f1036 0xacc219835702e6 0xace07b8b8c82e7) (w 0xa0c1598c930f25 0x186a141c1730072 0xa0c0b486f301ee 0x265405380390aae))))))) (q (q (q (q (q (q (w 0x5ce053895102e6 0x2dda141c0391625 0xa0c44542b3937e 0xf21abc5370507) (w 0xf604f80a303a2 0x158a051c0a70d4d 0x274c05141d1855e 0xe43c980f70aae)) (q (w 0x1c321abc28306ae 0x9c21b1c2390c0a 0x155c52a85750982 0x1f340bf884486e3) (w 0xcb429382708767 0x13e40bf87df0fc2 0xae21e4c0390766 0x24259812d00d2))) (q (q (w 0x29c296828b0af6 0xe425988f280d3 0xfde01c88f287d7 0xfae2ab83eb0af1) (w 0x1a61f5806919d9 0x2a2c2ab8bd1195d 0x9a41e4886087d7 0xae435e83eb04e2)) (q (w 0x3a44545804b0fea 0xe42ab80a3025a 0x31c0f6406980d2 0x5ac02881490147) (w 0x1a41fb80f7124a 0x1a61ab81730aae 0x29c6f98437172d 0x155c25985790966)))) (q (q (q (w 0x9a62ab857883db 0xae6407817510c1 0xf262ab82710aed 0x216c43381bd10d1) (w 0xa2c4df880f02ea 0x21a20dec2c70072 0x211440288670d56 0x2425881bc8867)) (q (w 0x1fd405382690792 0x4044e441bd83da 0x29c6f980090aae 0x5cc0de841314aa) (w 0xae20b9c06906ae 0x5cc3ac87f50072 0x2e5a0dec35700d2 0x37cc52a81bd13fe))) (q (q (w 0x1a41ab85570826 0x2954032803c837b 0x155c3678579095e 0x5cc0de8081014e) (w 0x1f6201ec35700d2 0x155c54c406585ae 0x5ce578882680d3 0x5520dec261104d)) (q (w 0x3a6a0f6c0d9068e 0x3840db8455064a 0xf40b58109107a 0x1c3402988610aae) (w 0x155c09f8b3102da 0xf44fb88270072 0x29c45f803c84d3 0x29c13480088573))))) (q (q (q (q (w 0x33b2053c03d19ea 0xc54384826986e2 0x2cc40b580f707ee 0x155c05382b9027e) (w 0xa0e14180a7807a 0xa0c54785370f25 0xe601c803d014e 0xfd4245838d090d)) (q (w 0x21746f5858b007b 0x29e04587490072 0x2942141cea318fd 0x3cc456b86ad038e) (w 0x22452841c7825e 0x71c0048df112f2 0x29420e3c12f1fa6 0xab20b2c16b02ca))) (q (q (w 0x36456281551ada 0x96400d802d031e 0x294400885f1112a 0xa0c0048f3100c2) (w 0x59407080f101ea 0x47c2214061927e 0x160c44a8505191a 0x44505887f0362)) (q (w 0xcc3568a510f06 0x3cc72680851d46 0x71c0308003000a 0x23dc1f4817d101e) (w 0xe4438855910c2 0x18600e8c848067 0x228a06cc42f0065 0x45c65b819516c6)))) (q (q (q (w 0x2d441e88950d5a 0x47e269889e822f 0x297c1bf84f9149a 0x2dc0aa815706b2) (w 0x17c444a811702d6 0x3ac2ac8e2b0256 0x22c3ab8b69084a 0x2d441e803910e2)) (q (w 0x2de06c87f50066 0x45c0b5806102d9 0x194c02140618be2 0xfe42fd818f0ac6) (w 0x27c0e7826306fe 0x45a04ec033013a 0x27400b816f0be2 0x1840968009010a))) (q (q (w 0x1d5c5b48425125a 0xa0c43f84c70116 0x2d441e80eb016e 0xe471588710066) (w 0x5e06c87f50ab2 0x1860c88c3f0a99 0x3ac5b182c31146 0x2d405e8719107a)) (q (w 0x5c03585f1112a 0x22c3ab876d071a 0x3643fa8e2b01d6 0x2d441e88710ab2) (w 0x30ea00bc0390066 0x328c352406b8c82 0x13e403588a512ba 0x103c2d885b30ac6)))))) (q (q (q (q (q (w 0xd5460d8635113e 0x1254333854d03ea 0xba417188a3031e 0x1fd449687a505da) (w 0x1f640c0808b099a 0xe40198871002e 0x2762aa8cbe802f 0x27443f8501023d)) (q (w 0x5ec3ec81770fea 0x1345728017101e 0xcc040816d02de 0x5dc3fa817b0fb2) (w 0xd4204fc017101e 0x5ac090808b0712 0x393404f800901e2 0xe405a883d10e2))) (q (q (w 0x1fd404e887f0a02 0xcc0bd87d902ee 0x228a04fc017101e 0x139c04f849505da) (w 0x5ec0bb87d90fea 0x21c40198017101e 0x143c00bc5590072 0x322a04fc87f0a02)) (q (w 0x229420181fb0f12 0x213c09285011262 0x21fc2ac84e712de 0x2e6c1e8844b013a) (w 0x138c3d7875f0e3a 0x27c1d184cd0116 0x25bc4278125002e 0x27443f855909ce)))) (q (q (q (w 0x25dc79940b7901e 0x139c05b80d99c9a 0x203c28083990ab2 0x274273887f01b2) (w 0x162a04ec0170ab2 0x142205bc89f002e 0x2743ec8017080a 0x249c17f8824813b)) (q (w 0x21c42ab8925172e 0x122c17688a3092a 0x31940eb409d813a 0x10ec080848481b3) (w 0x75417f8a0a822f 0x45c747411f8006 0x38ac357867f023e 0x47e04e85590916))) (q (q (w 0xee440740b7816e 0x229405b825f0abe 0x5c35786770cfe 0x302c2a640b7823e) (w 0x54c317411f8a12 0x2ee43b886350e32 0x155405b41538aca 0x105408f85ba816f)) (q (w 0x97c44f887f002e 0x2dc00b858b113e 0x180466d853482ab 0x1a0418b861d05ca) (w 0x3ba471d86af01b2 0x228c2ab80b504be 0xb941758e1881b3 0x1ad440788a506b2))))) (q (q (q (q (w 0x21fc00b8403013e 0x129c06c889f1146 0x55404e8e2b0fea 0x2aea05bc559016e) (w 0x227c1fc82e51776 0x162c28488950fb2 0x38ac07585f10ca2 0x20f400b855910e2)) (q (w 0x36604e87f5016a 0x55606c85570c05 0x160c44a8efd0239 0x213c06c80b5107a) (w 0x209c05e871902aa 0x34b43d54157816e 0x59605a8ee9127a 0x5045a2831309e5))) (q (q (w 0x13e408b87450012 0x30b420181f90916 0x1c640ab8165113e 0x22c05e87650e92) (w 0x2d441e8017099a 0x213c06c8557016e 0x29fc3ec414182aa 0x297c096846682ab)) (q (w 0x1014509815482af 0x6240ab880f013e 0x2740a080d90aae 0x76478c415596c6) (w 0x227c0c787d904ca 0x7e417583f9080a 0x13343b28501013e 0x5c04e814110fe)))) (q (q (q (w 0x41c01e409f85ca 0x2403d84050ca2 0x203c29b828b0fb2 0x1d241728155013e) (w 0x2743fa80d90116 0x229201ec0b7104e 0x5c727809f882a 0x1fd401e88a3094e)) (q (w 0x14ea06cc80f013a 0x38cc33d41418aaa 0x4320aac7110d5e 0x13e431b84f3026a) (w 0x1d943d28565140a 0x22940a0884f02aa 0x3a8c0b58e4f01c2 0x36443f85550262))) (q (q (w 0x129c05a883d002e 0x2743fa803d1146 0x2c45af40d9901e 0x1b940ee80d308aa) (w 0x145c39c806b0d0a 0xe9c1ea8453038a 0x175c2b28a050cd2 0x1d943d28113022a)) (q (w 0x1eaa035c4a70dce 0x135403587111c66 0x228c05b8827002e 0x20f404e87f5007a) (w 0x1ae06c82a1016a 0x19a41d581c10529 0x4546118565140a 0x133437387650f4a)))))))) (q (q (q (q (q (q (q (w 0x20f400b806b10fe 0xf445184a7016a 0x364150809d0fea 0x1b0431b86c880d7) (w 0x1c5409788a50086 0xf445184a7002e 0x364407809d0fea 0x9dc22a40b1909e)) (q (w 0x1ac42780b10272 0x1ae40780b5107a 0x21c429b86510fb1 0x20f4407806b01d6) (w 0xf445184a7016a 0xe62035c09d0fea 0x129c00b887f0a02 0x1fd4035803d1146))) (q (q (w 0x77c18540b1813a 0x1a7442783250246 0x1c7400086771476 0x18d427c850d114a) (w 0xe642af84e3074a 0x2c429584d10a9a 0x129c05b8827002e 0x39c035803d1146)) (q (w 0x1fd405a883d01c6 0x1eac43f4001813a 0x129c1cc806b0a02 0x2743fa803d1146) (w 0x110445140b1802e 0x5c04e87f5007a 0x5340a78a20816f 0x1c4c374871d0226)))) (q (q (q (w 0x1a72069ce330e2e 0x19dc069884f068a 0x1404289887f114a 0x1ac00080b1016e) (w 0x1fd401e88a3094e 0x5c05a883d013a 0x13f46138d068003 0x19dc33c887f109e)) (q (w 0x18ec31b88a50d42 0x128c05e87190c6a 0x15fa035c4f9093e 0xcf42168d070b12) (w 0x1cec3bc850d09fa 0x2c60c386d10e6e 0x9ec1608b8b0c29 0x19940e183370162))) (q (q (w 0x1e5c26687a500d6 0x122c05e871909c6 0x4430849f0946 0xc9424a88710aae) (w 0x181c44f406b83fa 0x8e433285a70bda 0x296c52540b187f2 0x225435085db174e)) (q (w 0x213c2c786791d82 0xb0c683860d01c2 0x2f438c8d2d1666 0x443084df0efa) (w 0x18d424a88710aae 0x2de31b88a50cc2 0x2dc0df83fb0cb1 0x198431d821b113e))))) (q (q (q (q (w 0xc94035850f0162 0x127c43085fd044e 0x13343d287270002 0x2c671484be80d7) (w 0x2de16a8cdb17d5 0x2c2069c32d044d 0x7f420440b18aa2 0x226c2c6830f06f2)) (q (w 0x14141c78d631112 0x10843c740d998be 0x36443d884910b6 0x1e94393808b0eae) (w 0x155c438801b099a 0x2d441a8d1c81c7 0x6c4d280eb01c6 0x21c404587570162))) (q (q (w 0x141444440e38aae 0x6c62f8d630306 0x39e0588557088e 0x1da4089cc5d1109) (w 0x39c05a883d01d6 0x1d5c058887101c6 0x21e2071c5570116 0x216420a83990d3e)) (q (w 0x1ab443b886d10d6 0x2c44d241158aae 0x22c3ab80d88247 0x6c26687a50e4e) (w 0x2c42ab80b5022a 0x10c432b888681b3 0x21ec442885b0c6e 0x2d408a80d914c6)))) (q (q (q (w 0x13343d280b10d5a 0x141441d40d98aae 0x3ac0914115906e 0x364438801b022a) (w 0x155c04587570162 0x2e4292883c81b3 0x36443880e7016a 0x2c4045875701c6)) (q (w 0x1a7c1cc40d98aae 0x362073c6ad01c7 0xfe435140d98aaa 0x4d67648c228247) (w 0x2c445180e71d51 0xffc0e189408273 0x7f415383d508a6 0xe64284854d09a2))) (q (q (w 0x4e42c885c7044e 0x4e605a80b11146 0x48e33684cd0245 0xe642688685044d) (w 0x222c2aa81388283 0x3aa40c1888a8273 0x163445541398272 0x48e0a080e70246)) (q (w 0x25ac1688e4f1029 0x10541cc88b109f2 0x364058888510ce 0xa94264883c8283) (w 0x2e3c5d787a2829b 0x191434184150b22 0x114c39d879f029a 0x153426885a7074a)))))) (q (q (q (q (q (w 0x22c1ea83f9125a 0x36405883990a12 0x5042ab813910e2 0x2c3c1d08c268283) (w 0x13ec075876d0586 0x7f4442884110aa 0x1c642e382270246 0x5041ea87570e4e)) (q (w 0x142404584cd017a 0x4e443880b10732 0x10946a541418aae 0x1ab42b281530eca) (w 0x2c409188a2829b 0x2292091c55710e2 0x53427f88610172 0x2c441e80eb1146))) (q (q (w 0x155c09c887101b2 0x222c43f81230282 0x48e1a58a4681b3 0x155406c413987da) (w 0x3662a8888b002e 0x1b4c4ab860f08e9 0x3643fa41419182 0xb0a0a6c2d501b3)) (q (w 0x160c59f414f8322 0x45407589a482a7 0x22c3ab814d10e2 0x15542ab801b0162) (w 0x55e282889482ab 0x18140c785dd0085 0xfe43d18b9f1f76 0x19441cc85090fa6)))) (q (q (q (w 0x364058815710f6 0x55400d84bf0aa2 0x1bac40740438aaa 0x2c41cc84f90a02) (w 0x5541b9883882ab 0x55606c80430162 0x210c41380eb0545 0x142420a8591009e)) (q (w 0x13e06c80b10b16 0x3ac23a89b308a9 0x55e04587571072 0x55c2c38155009d) (w 0x12fc06c864b029a 0x13e05885510086 0x5561fc82391575 0x162c2848b4b1102))) (q (q (w 0x13c42d887b106e 0x154406c80b1029a 0x308446389e2809f 0xde418783250472) (w 0x13e42b287710e62 0x1ab47e38cd9121a 0x3aa445280d90162 0x154444580b1082a)) (q (w 0xbc406c806d031e 0x364021806d009e 0x220475f8826829b 0xc9411c8c21118e) (w 0x1dc43988379061e 0x336448684f90aca 0x36405886ad1f8e 0x2dc6ff416590f6))))) (q (q (q (q (w 0xc3c2ca82391092 0xfe407287710e62 0x3640368b2b1f6a 0x2b8205bc87b097e) (w 0xcb439188491f46 0x1cc42df83250676 0x2dc4408c2d0ee2 0x2c43568165110e)) (q (w 0x216c178855110f6 0x1b4027818f029a 0x13e2aa804301b2 0x27a05bc4a501b1) (w 0xe0c057409f8162 0x1d1c59b850b07fe 0x13b41cc850912ae 0x221c057c39109be))) (q (q (w 0x155c04f886b10fa 0x63c02780b70162 0x10c06c806d05aa 0x313a04fc5550d76) (w 0x364058839909f2 0x59607585f0829b 0x155c438889d1086 0x1054057887c82ef)) (q (w 0x2c40a680af82ee 0x13c04f855710e2 0x55c43d414d8086 0x21c4058864b029a) (w 0x154406c80430aae 0x2dc057414d813e 0x13c04f88710162 0x1b42ab814d031e)))) (q (q (q (w 0x20e2021c04301b2 0x1544021888902ca 0x27c438804f0162 0x10e23885550aae) (w 0x222c021803d01b1 0x3ac4ab89a4807b 0xf2021c11509be 0x184201ec7f50aa2)) (q (w 0x504089404f8136 0x34b4115409f92ae 0x2c616e803c815f 0x21c428282e10165) (w 0x225443f803d0aae 0x2de445801b0aaa 0x142406cc5051f81 0x3c5c13083928227))) (q (q (w 0xfe408981158112 0x3444a80110a12 0x2dc438801b007a 0x96c77b41418aae) (w 0x5062aa8140829b 0x18141fc80110a11 0x62412a8e87040e 0x6c01e800d0282)) (q (w 0x18220a0c88b016e 0x329c093415784aa 0x44c1fc808904c2 0x4406588950a12) (w 0x155c43886ad0aaa 0x50405b803d001a 0x11e200dc88b0036 0x21c400d80110b16))))))) (q (q (q (q (q (q (w 0xcc4458557016e 0x222a00dc5511116 0x6c01e809d813a 0x222c4ea850e8037) (w 0x154400d40b79b1e 0x32e169803c8037 0x22f2089c2e70079 0x7ca093c01b06b6)) (q (w 0x33647fb8b9917ee 0x63a0a0c01b007a 0x32c05882b1146a 0x4520b2c01b035e) (w 0x341ee861907f2 0x6342ab8871007a 0x2ffc7f58166822b 0x21c4430884f1146))) (q (q (w 0x222a0bbc88b0aae 0x9320bbc1770066 0x101460880891e7e 0x142427c83f919c6) (w 0xf400d86ad0732 0x1cc45bd830e82f7 0x59c3b883290632 0x2184451884f0aca)) (q (w 0x338c32a84f9073e 0x5dc15085eb0b0e 0x5942ab88710022 0xf400686ad0036) (w 0x213c09a887e82fb 0x440be8861114a 0x222c01e800d02ca 0x2afc09487cc82fb)))) (q (q (q (w 0xcc0be4129880a 0xea42cf417d9116 0x5f4179855704b6 0x5f601e800d02ca) (w 0x188c40282051021 0xef4350418188be 0x6c51b86ad0c9e 0x440198180832b)) (q (w 0x606445855710e2 0x16443118205079d 0xcc0d8c0bd0e62 0x440c081271116) (w 0x49e2ab88710196 0x3534118418182fa 0x70e00d81af0562 0x14240d880e71bd5))) (q (q (w 0x442ab88710c46 0x340be81810386 0xb400440e7807a 0x2bc40c78f3f14e2) (w 0xf400682590112 0x222c01980e6805b 0x2240dc89008067 0xf400686f3045e)) (q (w 0x5ea073c0cb0316 0xe220bdc0cb0022 0x10ac6ee80ef0252 0xabc717819d0c72) (w 0x1d940af840b00de 0x24a4266808b0eae 0xf4006817b107a 0x442ab803310e2))))) (q (q (q (q (w 0x4542e4406f8196 0x1cc4065801101ce 0x224a073c033017a 0x1bc42e884b0e4a) (w 0x1cc411c826101ce 0x160c0ca80bd13ca 0xf4006818b031a 0xa5c387406f8066)) (q (w 0x35dc6668f9f0122 0x1ab4058818f0d6e 0x1bcc1ee40918036 0x63c0a683f91c0e) (w 0x155c4388d770c9a 0xf4006809106c2 0x1bc00d80330b06 0x27544df83e081cf))) (q (q (w 0x2441b0863501ce 0x6c2c184cd0f5e 0x1bc019803d001a 0x3c5c37985c881cf) (w 0x2f4679873103b6 0x217443d884b1016 0x39e01e800d01ce 0xf40068d771b29)) (q (w 0x2ec232805e822b 0x3e7c32e829b018a 0x4542c1809106c2 0x6c356806f01ce) (w 0x17e019803d001a 0x2bc401b406f824e 0x37741c884d6806f 0x6c01b803c8123)))) (q (q (q (w 0x57c048840a806f 0x13343b28d8f0a12 0x24604587570e92 0x69c0c780871d69) (w 0x2440448af11e7e 0x21c34440bb8022 0x2440448af10ece 0x3d416e818f0166)) (q (w 0x155c0198871001a 0xf40bb806f00be 0x21c4006801b0176 0x1bc02f85570066) (w 0x3e4a059c03d02ee 0x64445c87d50112 0x16a426686b90f1a 0x21744448891111a))) (q (q (w 0xcc02f806f0166 0xf404e803d001a 0x1aea02fc1130067 0x1bcc4ea89bf0ec2) (w 0xc458680d50c6a 0x39f404485dd17ee 0x180400880090076 0x4645958255082e)) (q (w 0x342de81650d6e 0x1b402f818f007a 0x164a01dc01b0066 0x504499834d0022) (w 0x347e38cd909f2 0x1b402f818f007a 0x1be01d801b0066 0x4404ec9d50b25)))))) (q (q (q (q (q (w 0xcc01e82e10167 0x316037803b0177 0x3140168d8f0a11 0x6c02f806f0032) (w 0xcc01e82e10022 0x652016c88b0076 0x63a01dc02d0b06 0xcc036803b094a)) (q (w 0xf201dc02d0036 0x192403c406f85c2 0x1bc00883610a12 0x3412a85830032) (w 0x63c01d802d007a 0x6c019806d00be 0x1be03780328033 0xee00c803b0175))) (q (q (w 0x2bc404382f50469 0x1bc00880910112 0x17c0c780190076 0x155c438803d001a) (w 0xb400d803300da 0xf401982ed1116 0x193c188870a8033 0xb600d85570692)) (q (w 0x218445189c302cd 0x29c46f889208067 0x1bcc0448f1704c2 0xee00c803d001a) (w 0x62c01689d50065 0x342ab88710032 0xbca019c03b007a 0xee01e800d02ca)))) (q (q (q (w 0x26bc4ec808d1e8d 0xee01d83db04b6 0xf400685570066 0x32c01680b28067) (w 0x6401e800d0316 0x4ec18e402d8066 0x63c0f1820d0012 0x17e3568b290036)) (q (w 0x12fc3798d8f07b9 0xcc016805f04b2 0xb600c803d001a 0xce00d818b0271) (w 0xf400685570075 0xd3c30f8a308077 0x742037c01b1a7a 0x1bc26685090eca))) (q (q (w 0x2c46c78c830022 0x17c0c482590352 0xb409780330076 0x6401e800d0aae) (w 0x1b47e38200805b 0x31cc04e40338036 0x44089818f0066 0xb8400d806d0d5a)) (q (w 0xf400c800d005a 0xd2c0978a468077 0x1b401d8113031e 0xf4006801b005a) (w 0x160c275402d8032 0x6c10a403b8036 0x3e437d869280bf 0x1be00d803d1f46))))) (q (q (q (q (w 0x2ca40c781e305e6 0x186203cc6ad0076 0x17c00880370de6 0xec03c86ad1652) (w 0xf40068019005a 0xcc0ab80b28023 0x63c0f18b2900de 0x1ab4008806d02a6)) (q (w 0x6401e800d0036 0x4cc7cf4011805a 0x48c0c740338532 0x3c8401e40378036) (w 0x17c019800880bf 0x2ca401b806d0b06 0xb4008803b025e 0xf4006801b0d5a))) (q (q (w 0x641db888b0032 0x2f2006c03d001a 0x1bf40d140118ea6 0x15442aa800c8033) (w 0x6bc76b8230801b 0xb64df82268037 0x62019c00d0d7d 0x19546524019837e)) (q (w 0xde0068b990d42 0x35bc03383a50811 0xee442887b154a 0x149a01ec0af104d) (w 0x215c40189bf0a26 0x19e57d8cca80bf 0x209a036c47f169d 0x2994409406f9cea)))) (q (q (q (w 0x19dc28e805909de 0x3409e4079801a 0x1cec286841e810f 0x23619a81870da2) (w 0x184a035c06b023d 0x42c5218b4f0322 0x42c11e4091801a 0x128c1eb409d801a)) (q (w 0x13fc35a8415093e 0x227a057c4cd0f5e 0x32f2058c7050bea 0x93c2c240b3801a) (w 0x122c12440bb881e 0x32e3a6875c818b 0x35644d8c551109 0x1f343f48a8910ad))) (q (q (w 0x2aec13a89ea81cf 0x16f463d8ed51206 0x44e696891681f3 0x6bc6968f2d0461) (w 0x34357411585aa 0x16fc26687268247 0x4a616f8ce4824f 0x1212099c0d70c09)) (q (w 0x39f41838bf108b6 0x1b42d24139801a 0x27041c38fce80db 0x15ba09ec677064a) (w 0x34c45241418b06 0x15d446c8a6081a7 0x308c3d1414d801a 0x444541538ad2))))))))) (q (q (q (q (q (q (q (q (w 0x59624c87888003 0x32d200bc0171115 0x2d0a0b3c5a7071a 0x536006814d1ed6) (w 0x342bb8a910845 0x5ee20e88dc82ef 0x5f64268c551091 0x6060cd83210fd1)) (q (w 0x1f320bdc00d02f5 0x11ea0c5c84d03fe 0x150442a419584be 0x2ba0cec84d10a2) (w 0x13c30b40af8c6e 0x5962478164809f 0x100c0fc8391008d 0x162a023c493091a))) (q (q (w 0x6340f541a3892a 0x1ad20d3c00d0406 0x341b641a9880a 0x54c2c588aa835f) (w 0x19e0338159092a 0xa421282ef10e1 0x1c6414086371412 0x54e26f8799017a)) (q (w 0x56605a825f1b45 0x97c0ac8a730e95 0x6c612f835282b3 0x344938fcd1249) (w 0x6fe2b087ee8373 0x1ec123819b0445 0x70e40887c7101a 0x19420e2c66910a9)))) (q (q (q (w 0x71e3f487cd15f2 0x13da0e7c00d0aed 0x340b741d1801a 0x5c6006817082df) (w 0x5aa0eac00d0909 0x340b6416b801a 0x75e006897882db 0x2bb20ecc00d1509)) (q (w 0x3433e41dd801a 0x78e0068c6483bf 0x2f220f5c00d1671 0x3463141f3801a) (w 0x7fe0068d4283fb 0x3932100c00d1485 0x3463e4203801a 0x81e0068db8840b))) (q (q (w 0x35c210ac00d1ae5 0x3471a421b801a 0x8ae0068b208447 0x28ba117c00d1cf5) (w 0x347614235801a 0x51e00681468493 0x3e5a126c00d1e61 0x3407e4255801a)) (q (w 0x96e006878081fb 0x2b3211ec00d0479 0x344ba425f801a 0x996006836684c3) (w 0xdba13ac00d14f9 0x344c3427b801a 0xa560068cd48517 0x2f5a14bc00d1e55))))) (q (q (q (q (w 0x345ef4299801a 0x40e00681028537 0x180a150c00d1851 0x340a242a5801a) (w 0xa9e0068f48828b 0x20a2156c00d16f9 0x3458842af801a 0xb0600684f48573)) (q (w 0x1062168c00d11c1 0x344c742e7801a 0xbce0068eb885df 0x3d4a17ac00d18ed) (w 0x3449d42ff801a 0xc2e0068e00860f 0x1b0a187c00d1eed 0x340cf4311801a))) (q (q (w 0xc4e00688c4833f 0xe5218ac00d1b4d 0x347d24317801a 0xc76006874e8633) (w 0x45a19ac00d1a81 0x2a240c5400d801a 0x12743b4411790a2 0x2f438c85b6866f)) (q (w 0x36c4ae8252868f 0x94e17189250372 0x45a0c5c3470315 0x21c42908827068e) (w 0x1e4171872f04a6 0x67417b88a2822f 0x1a3c0bb848b07c6 0x170c0bbc2c7056e)))) (q (q (q (w 0x94e1a3884e833b 0x1af427c840d101d 0x34742458bb50d1e 0x674438887f0852) (w 0x22c3ab8079022e 0x9c40bb4117816a 0x172a08bc1170f6a 0x5de05e870716f2)) (q (w 0x2a2429088270f42 0x228c16c87f4833b 0x225417bc391058f 0x1d5c08b8871033a) (w 0x2b6208bc0010116 0x12c415b868f0f92 0x3ac0be419d80d2 0x1d411b417d8fd2))) (q (q (w 0x8a40c8890b046f 0x62c413817d1a0e 0x6741fc8871113e 0x1d2437c86dd05da) (w 0x1b6438c808b0eae 0x45c0198079017a 0x22bc03841178002 0x121c1d7842282fb)) (q (w 0x3dc2598a451c4a 0x22c456588848317 0x7fc004419d90aa 0x66c0bb4349835e) (w 0xd241a7c827069b 0xd260d088951a8e 0x94c41381af11e1 0x2d42c1811d132a)))))) (q (q (q (q (q (w 0x97612e8826823b 0x1d5c08e82f710e1 0x47644a83490116 0xa243b58bcf172d) (w 0x62e0c584b31516 0x228c4528e9710fd 0x2c0a1a4c871109e 0xff41c88e550196)) (q (w 0x228c44f88a50e0a 0x137c3be84cd0f1a 0x1e641a4818b10e2 0x22540c5811d09be) (w 0x29142118e248197 0x67429c848b06a3 0x5f404c8207101e 0x2f436c808b0ebe))) (q (q (w 0x209c1a484cd0f5e 0x47426f879904a6 0x11ec11c80b082fb 0x32c266878d0132) (w 0x5f413881cf07f2 0x9c4144834f023a 0x26644a811d02fa 0x21c4045875705ed)) (q (w 0x444a80cb0132 0x1ec31e4099822e 0x2243db40cb8242 0x1f24347411d85ce) (w 0x1a3a034c4b100d2 0x1a3a0bec4b104e2 0x25605a851f012a 0x73c1fc82370a95)))) (q (q (q (w 0x146c533830e846f 0x21c4114823714c2 0x341c03488270322 0x1c640458749068e) (w 0x53442780bd0db2 0x346211bc7ab112a 0x2d408e877b00e2 0x98c075862a80e3)) (q (w 0x63c43f8871024a 0x5f417287f5101e 0x213c0388827068e 0x8dc17382eb05da) (w 0x203c3b7887e823b 0x209c49b8253914a 0x2f436c83470502 0xb0a131c237109e))) (q (q (w 0x1dc07581f5019a 0x1fd4129818f0b9a 0x1c6a03bc89f0fb2 0x1da066cf1f16a6) (w 0x209c175893705ca 0x98c0be8871069a 0x1c6408e82ed109e 0x225411b80bd0db2)) (q (w 0x1de00081170132 0x1bc404cc2bb0fe9 0x6c441380bd0e32 0x12ec43888950026) (w 0xb0a08bc0770002 0x1d410e816f01c2 0x9bc11c821f086a 0x126c04a882708f6))))) (q (q (q (q (w 0x2f438c87071a26 0x28c545411d816a 0xf0c7d740a38372 0x2d1c5a48c8b03f6) (w 0x2294407887f024a 0x21c456785ad109e 0x56441388a30146 0xc1c17480b309f2)) (q (w 0x1b64045875f0bd6 0x1df426687af017a 0x2f420d8c11d09be 0x25fc21a41b99506) (w 0x9bc4138239068e 0x9c40dc819508f6 0x2d405e870717a2 0x1c6404c411d823a))) (q (q (w 0x7347804099817a 0x21c404c882702b2 0x444a81b1023a 0x189a04cc11700ee) (w 0x9e4399868b084e 0x94c2c083331692 0x1c84452880f10fe 0x1df44278895068e)) (q (w 0x209c43886d90f5e 0x2f426684df0ebe 0x378404581591c06 0xbfc6d282eb09f2) (w 0x45e774865f0622 0x1de00080770132 0x69a04cc5b11561 0x85c0da411d8452)))) (q (q (q (w 0x23e10b808e82b3 0x209a0cac21703dd 0x22441341a783d2 0x6c611688268113) (w 0x209a0dac251104d 0x286c41341cd83ca 0x7a610b8b2483cb 0x209a0f7c21714dd)) (q (w 0x85c5ac41f596ae 0x8b610b8cea8453 0x209a11bc21716e1 0x85441341ff83fe) (w 0x9466c88826842b 0x209a131ca1d104d 0x38f4413426f9bea 0xbde3bd88268513))) (q (q (w 0x209a187c2171dbd 0x256c41343479c4e 0x97e10b825e8693 0x209a130c261104d) (w 0xa2c413434d8f52 0xd3e10b893c8517 0x209a1a9c21713f9 0x85c0814297852e)) (q (w 0xd5635b88268207 0x209a1abc2170f65 0x85c0a243598a6a 0xd6e10b8ce8828b) (w 0x209a156c2ad104d 0xae441343618822 0xd9e79088268573 0x6ea1b6c2171cc9))))))) (q (q (q (q (q (q (w 0xfc41341bb842e 0xbbe1778826807f 0x209a1b7ccad104d 0xbcc4134371903a) (w 0xdce36d882685e7 0x209a1bfc2170ab9 0x37dc41343839b6e 0xe267088826870f)) (q (w 0x209a10bc21708b9 0x964413438f8e52 0x55e0ab882684b3 0x209a1c9cbd3104d) (w 0x464413415d82ba 0x83610688268233 0x209a18ac315104d 0x95c413439599ba))) (q (q (w 0xd961b2882684af 0x209a1d0c3b9104d 0x8c441342b18562 0xe8e76788268463) (w 0x209a19ac335104d 0x44c413409d813a 0x45608a88268227 0x209a048c091104d)) (q (w 0x42c413401b8036 0xe963fc88268217 0x209a0d7c1af104d 0xe4438407180e2) (w 0x9740448a22874f 0xeae0ff80088753 0x29cc10a8b3d0751 0x85612e808905fa)))) (q (q (q (w 0x2245398361031d 0x5aa12cc25904ba 0x34d40c7425d81e2 0x7c4416820d0012) (w 0x96612c83490742 0xbac1728349031d 0x5ac3d6816c85fb 0x2d4419043498072)) (q (w 0x1fa470b81c505b2 0xe3403041c590aa 0x1da43fa40618642 0xbe617c87f48643) (w 0x173a1b0c0750c79 0xe8669680770746 0x194123816717c9 0x1da443840658fb2))) (q (q (w 0x2a2415b848b0fea 0x228c44f8065170e 0x4740c883a11316 0x1d24266878d1a0e) (w 0x2f436c87190116 0x1acc427800100ee 0x1bc419040658002 0x1b7c438848b1146)) (q (w 0x403280330976 0x13e4245868e80cb 0xc862f283f102cf 0x6bc1d0c20d0011) (w 0x282423683f08747 0x227c45287d905ae 0x21c41d1898b1146 0x1d246a3818b0342))))) (q (q (q (q (w 0xa0426f87990116 0x199406785d48343 0x1fd43558321089a 0x138c0d08095101e) (w 0x282444f84cd0f4a 0x18dc26f87990502 0x21fa04ac8a3114a 0x228c452809502a6)) (q (w 0x19405e86d9023a 0x256427800100ee 0x33e04a82db0001 0x76c2fa82391779) (w 0x109c5af85d5076a 0x2d2464581250666 0x3484407827f04f2 0x62c43883a504a6))) (q (q (w 0x1d2426687af0f1a 0x2f436c808b0ebe 0x33c43f88a3109e 0x1f642038065114a) (w 0x47644f8001042a 0x2620d0c2f304b1 0xac5f284e101a2 0x8e4092833302a2)) (q (w 0xe1c40782f904fe 0x4743fa82531a42 0x21fc45287d9080e 0x1bb437088a3113e) (w 0x22c3af84cd0f1a 0x213c03280bd0db2 0x48c0d08215019e 0xc0c345402b80ee)))) (q (q (q (w 0x26626687af0b36 0x26434384d919fd 0x17cc2d88de318f2 0x101c288822107e6) (w 0x6640c9824700f6 0x13343c681770fb2 0x2f4383808b0e92 0x5642d14099913e)) (q (w 0xba414a839b05a2 0x62c43880990406 0x1dc4278001016a 0x33c43f88a30056) (w 0xb6204cc065114a 0x1d5c43884dd00c2 0x1fd405e87190116 0xc940908cfe80c3))) (q (q (w 0xf940bb837f07d6 0xac42782690bd2 0x2640308271039e 0x1dc06780951146) (w 0x31e4645402b8002 0x16c42d9880f1a42 0x122c2a684d10056 0x26403082710d1e)) (q (w 0x228c44f887f114a 0x19400084cd0f5e 0x33c04a884f00ee 0x2561388bd08057) (w 0x16d4200802f0759 0x176439a878902ca 0x138421383c50786 0x4945a48c8b03f6)))))) (q (q (q (q (q (w 0x203c3ec827f04f2 0x228c43f88a504a6 0x5ec27c80a310e2 0x137c68980b3060e) (w 0x22c3af84cd0f5e 0xac2f580bd0db2 0xbe42780650002 0x122c45183f11149)) (q (w 0x2edc53087ab0d1e 0x1dc03280010056 0x54c04a80608133 0x264451887f114a) (w 0xac03b884f005e 0x1fd2015c00100ca 0x21c442782810992 0x1be4176803300d2))) (q (q (w 0x21c2017c02b0002 0xb6c14080690992 0x534176884f0fea 0x48a032c0010056) (w 0x1de032802f0d02 0x203c066812506c1 0x21fc427807105ce 0xbc17687f501d6)) (q (w 0xac03b817d10e2 0xed2038c00100ca 0x2d2413f8075084e 0x203c6908253019a) (w 0x1d7c3a4887110fe 0x405e86d90116 0xbf40658216812b 0x1c43ec8407012a)))) (q (q (q (w 0x5f43fa887101d6 0xbc44f807705da 0x19442780010056 0x1961398dc8805f) (w 0x2edc0328a5305fd 0xbc08b8ee91cc2 0x2d441e802b0002 0xbe070816e8057)) (q (w 0x24032c12b04b9 0x1de29b862080e3 0xc140b880750449 0x8ec0db40958242) (w 0xb0c05686cb0672 0x1c642d786411666 0x2f42a683f109a2 0xaa204cc84d0336))) (q (q (w 0xb0c07080ef012a 0x2f438c819b1666 0x1bca04ac1b7047e 0x101c2c2406580ca) (w 0x1af429780c48147 0x16a412780a2818b 0x28e42688510f9a 0x11bc5588edb09b5)) (q (w 0x2124059848f0932 0x3bc42b87e90132 0xc2c20e87d68133 0xc2a065c2390486) (w 0x2b438040cd883a 0x11400781f703c2 0x23a468382bf0586 0x914148819b0f22))))) (q (q (q (q (w 0x1f3449f8296801f 0x2264513818503fe 0x116015884b108a 0x5aa056c0f10235) (w 0x65c36840cf81c2 0x89c5878d070652 0x1c6426687270942 0x7fc03840d1817a)) (q (w 0x4762348786822f 0x171a08bc2f3022d 0x68c4314125849e 0x62095c86710ba) (w 0x171c6838329064e 0xa0405e8719044e 0x53607587fa8033 0xdcc68c80bf0291))) (q (q (w 0x54601c882b05ee 0x5a20a9c1ff127d 0x20220b2c6f305de 0x8e41bb4177929e) (w 0xda20bdc7310712 0x23541868375043a 0x3b4683816b0242 0x2f422a871901c2)) (q (w 0xb120bec281074e 0x21820c2c0ef0332 0x64e069818b8056 0x1e2c7238283101d) (w 0x11c438800d0b8e 0x227c44a8c2d0916 0x13343b287271116 0x218426a808b0e92)))) (q (q (q (w 0x203a006c84f0056 0x34434c87f5022e 0x2184445889510fe 0x36427802b001a) (w 0xac09081310565 0x5a4101800881a3 0x258408d8e9315aa 0x7020cbc677035e)) (q (w 0x242a0d0c16f01c2 0x68403a80891b1e 0x68e01c808b0e92 0x5b40b580ad0f25) (w 0x68c0cb80d1052e 0x36015800d008a 0x1163fa8421101d 0x213c0c980790019))) (q (q (w 0x391c1928642815b 0xac2fe82270836 0xac43084cd0e4e 0x64c44f800d015a) (w 0x394437140ad909e 0x21fc0d080750112 0xe404587490327 0x3403c889f109e)) (q (w 0x3440674197815a 0x22542e687d88347 0xdcc03a889f035f 0x213c00680d10342) (w 0x3605683a7032e 0x213c0068193113d 0x22c3a480ad0072 0x227c0078894801b)))))))) (q (q (q (q (q (q (w 0x1c6438384cd0e4e 0x360c5800d017a 0x1334393802b0ea1 0x161c00c884e801f) (w 0x1e4a00cc18b001a 0x196044811b00ca 0xe9c0df807102ed 0x15ac024816280e3)) (q (w 0x22c3af830d0382 0x12626f8799074e 0x12409080cf08a9 0xa0405e871900e2) (w 0x2240328079015b 0x213c0d08445152a 0x62c00685870056 0x2a5400440cf8032))) (q (q (w 0x58e03281a081a3 0x64434081a30589 0xa040d08f2d0246 0x34b405e8719109e) (w 0x6401c80cf001a 0x2a7431a819e8033 0x17f2067c6770a3a 0x1334393889f048a)) (q (w 0x64e00c802b0316 0x1e6443f804f0091 0x5c03c83a709be 0x2f438c8281030a) (w 0x342c3884f074e 0x3c2a006c1930032 0x3426687270056 0x62c427807d109e)))) (q (q (q (w 0x2f438c86d90326 0x53c1ca400d8032 0x34019401981c2 0x460158011001b) (w 0x1940b7801902d9 0x5c00840498056 0x1f640bc880e8023 0x924297881a809f)) (q (w 0x6203ec0391056 0x4417b83730112 0x1ff2008c0bd0e32 0x3c2a00cc7e102fe) (w 0x4426687271c8e 0x227c006884f0056 0xac1228f0a8023 0x342668727109e))) (q (q (w 0x3644f818b0022 0x460c882390921 0x4c4518b330a8e 0xa0405e87190316) (w 0x58c0a7c00d109e 0x48a0b1c84f0056 0x82c40740d781ae 0x13c1fc8906830b)) (q (w 0x1c40568587012e 0x1d42228a950112 0x22c0d087190e92 0x53c02c83a7017a) (w 0x340c5884f02c6 0x2a2402740718066 0x3402c82bd02a2 0x2b62978a32812f))))) (q (q (q (q (w 0x213419e819b10e9 0xc34090816a829f 0x38cc68380e10432 0x1c641138683029e) (w 0x151c11f823b017a 0x53e0a5818b00e2 0x212c3e68077023d 0xdc33b87d280ef)) (q (w 0x345a01bc537174e 0x21c401d8523079a 0x26c3628041006e 0x32540c3830d0156) (w 0x341c07081990432 0x161c03b83271c66 0x24b423485eb029e 0x13343d2802b1af6))) (q (q (w 0x8ec11c80bd0e32 0xc940388547047e 0x34b40c5800d044e 0xee0468802806f) (w 0xac01b806b0b91 0x8e400684cd0e4e 0x1f6201bc18b0a8e 0x1254071406b8a6e)) (q (w 0x1ac438888b00ef 0x1c423480370cea 0x3fac01d406b8316 0x1724071849f0946) (w 0x8fc01b867500d6 0x89c49687270476 0xac6bd84cd0a8e 0x5c451818b00e2)))) (q (q (q (w 0xaec15b8870806f 0x1a0c42680e70f9a 0x28fa01dc03700e2 0x203c683852f1466) (w 0x1ae05e8719057a 0x1ac33a80c5101d 0x1c9c234803b0f16 0xdc05e8719099a)) (q (w 0xee0c58071001a 0x1f34035cb2d1465 0x202405687d2811b 0x61c067830d0136) (w 0x1c6468381990432 0x1ac3e340ab817a 0xc9c0558675018a 0xc9401d808d0f16))) (q (q (w 0x1c9c11c823b047e 0x13342a38469044e 0x62c006803700e2 0x254065403b9146) (w 0x18d43508325036e 0x14bc35e848b09a2 0x2a24022406b8cea 0x5f4035808d809e)) (q (w 0xec1d38071109e 0xdc26687270316 0xecc3f4406b801a 0x14bc0598a3300e3) (w 0x5e407340ab8056 0x1a0c055880302ea 0x18605980608157 0x1334393806b011a)))))) (q (q (q (q (w 0xdc01d80ab0072 0xde451818b001a 0x16f42ce81c9061d 0x14240aa85c68077) (w 0x341c00885c680d7 0x3405e87190026 0x46019884f0316 0x1d9c09e8a4f1a2d)) (q (w 0x326c186809b10fa 0x1f5c40683270432 0x171c0cd819901c2 0x38cc234878b044e) (w 0x1c6426687271a0e 0x340088861017a 0xcc0158037109e 0x2184035888a811b))) (q (q (w 0xec69689a70916 0xac008808d0b7a 0x4601b800d057a 0xc0452c8f1502c1) (w 0xac008808d0b7a 0xdc0068013057a 0x1bfa035c0170023 0x5ec248852f064a)) (q (w 0x341c0be8191012e 0x18d405e87190026 0x62c05582810c62 0x340358059074e) (w 0xfe448540598022 0x19d47e383ee80d7 0xdc15e858300b2 0xe146378be6811b)))) (q (w 0x25c52c8016812f 0x16433a8fc7134e 0xdc008808d0b7a 0x3e0078011801a) (w 0x37802e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835201),(6,16107651127),(7,12482699296),(8,16980066359),(9,139104395567159),(11,1835041),(12,9297843639466133561377),(13,1040432129304018990),(17,8523359635189950996526),(18,76171514199764864320847987),(20,522480784801194034),(21,1581242),(22,9298023806543120048160),(23,1163287),(24,123159598211216),(25,2072690),(27,15033909303),(28,1761313),(29,9187564043226314096687),(30,9150666051476381392942),(31,8523413693229624614958),(33,69521278227975674916429849),(34,1441237652866605115),(35,7140235158587585493544171272331296),(36,11437990234274725740577),(39,85771571175457),(46,5111721881941108215357835066400800),(47,623979815102064584239539298362),(48,72846304040971036028510263),(49,66801010747487710352638086),(50,1008911879244202017),(51,7140032177227444083076540836536352),(52,9187559536327413334131),(53,12323460989013406130190),(54,571996610391704227035112325235),(55,74962293209700666021363758),(56,7084387477407706595361),(59,76473782007651037140754464),(60,139103322202227),(62,626472622134669074977079697441),(63,132503030833198),(65,79724190720046),(67,1117019163707097185),(68,9731956782),(69,428),(71,648596970684858415),(72,487322569096841329804512540496378662281262),(73,981902925864427635),(74,31133049881312491798454319),(76,17376562539414146798968686915335895744884584249478857686704146),(78,5030631862445638813233886274527278),(79,1042420474522404676952757035030),(81,594280738954447753420235816992),(83,594278926635845676479881412622),(87,37783396492998535730126880),(88,13577920662914648899632),(89,132506251927705),(90,1581239),(91,76171182081803192359845920),(92,139102583791803),(93,4169432588350281482257),(94,432),(102,132506252083345),(104,80273946492974),(105,138542827659296),(106,846825948758500339643409162262),(107,1941675),(108,539785382701146987553343856721),(109,106114953085081),(110,4462655056206179551408873255616652),(111,9150287701274698194977),(114,12986944724889504055321),(116,104576695600647841765367834),(124,75264524642109967228731536),(125,8043748798918967836787),(126,1035928528602734689),(129,1035946124077326383),(133,7932937721840172687406),(136,9335047880387297435681),(137,1044962119424827438),(138,9187518997881305325614),(139,10537345070),(140,8892371074009248358446),(141,9799065646),(142,96723363376737568019570720),(143,8892123343589384847392),(145,250),(146,62126769307665),(147,62126769537056),(148,9335174018562809823346),(149,74962256262174264902811680),(153,1130536011581227179),(154,37782510941183410327478304),(155,1396172513025056790),(156,5111783787106089062127956420378739),(160,1139547610359152754),(162,120409073803311),(163,8080637777418975797363),(166,9150269673679834505239),(169,86322065907758),(171,8892366574258851520558),(172,819747502366441519),(173,1040432131183132718),(174,76171514199764864320495662),(175,8486511185785705512993),(178,8892339555408120496161),(179,15100256345),(180,1008911880117485601),(181,1261718),(182,1261710),(183,1228942),(184,10335993998),(185,98967925956654),(187,8043483056850111832097),(192,767579045015821967696052281391),(194,1855568812746170400),(197,1523776),(202,94569476735023),(206,63145348291008883589319002928257589277),(210,76473782453554135669293171),(211,102815813951534),(212,563003285842427921),(214,5111781304272878963901548773171247),(215,1035907086716428302),(216,94019452526638),(218,106114751766574),(219,4362567728),(220,132506252402845),(221,9298244480726576709679),(222,132503030603822),(225,747788327763751478406345515036),(226,62480653153573281178749314392631230519),(227,9150422813663176695866),(229,123707608768662),(230,95119232557102),(231,15101296848),(232,1126020317460381850),(233,9335183041708808675494),(234,118761685926038),(235,12550611091),(236,1117016417008984216),(238,118761685926023),(239,1532018),(241,2072763),(242,103915459821614),(244,569508639874070957905364803631),(245,120956816359563),(246,6899897521421925163148),(247,8486326530504804843567),(249,132506252443860),(250,75564763627937694697283630),(252,1585329197751697440),(254,12282183827),(255,10268762158),(256,1035946125889290374),(257,10268844167),(258,9298172442927037055132),(259,1135030815786868892),(261,1855518784564232221),(262,127005002620974),(263,105563317993505),(265,9298244504368895197200),(267,68009973429065839444885551),(269,12282282131),(271,8486322008206633984042),(273,132506252288153),(275,4362567712),(276,9334894772294222168111),(277,15101239504),(278,8523413684433464639535),(279,12282208403),(280,98967187734574),(281,767592345856524664549312684054),(282,9150598488137800417432),(283,569508639874070957905968783407),(286,9150666050926625734753),(288,569520124632220564321810636822),(293,1126020317459988618),(294,10537279627),(296,118207768748078),(298,12282110087),(299,139101174456366),(301,945838393240854617),(303,126456119320623),(304,10335903790),(305,93469830922286),(306,69521278376613707965841523),(307,856729468851422489244722987090),(311,58337570675911231357968430),(312,121510666362994),(313,9187564043226246914162),(314,10335953035),(317,12282183833),(323,995415378645115026),(324,102816149495854),(325,102814404665390),(326,100617462112370),(327,58337607614449670245531799),(329,9335047902377999753249),(332,75565944363673600654393459),(333,8855486620552029077654),(334,819754100241612915),(335,8264825971336050040848),(336,68010047157495888950247560),(337,29319808725840388128186390),(338,1794235),(339,123709555376273),(342,986391135013363758),(343,9224218816399394627726),(344,1040432129102463022),(346,137453047816306),(347,139103322169489),(348,10067517486),(352,75565944363699989470396531),(353,170427993604118),(354,1396146124410372118),(355,12618689922693643943991),(360,1117024664621424808),(371,136904298438801),(375,132501419991086),(377,10537230382),(378,12282175630),(379,123705125642286),(383,136905372737756),(388,1414163272303001626),(389,132506252345520),(392,136905372737693),(393,9335169499568207233057),(394,86321730248750),(395,1121523315238314134),(396,12282208401),(398,8080651302515938771098),(407,292766414526455825),(408,240187873967672305668554113030),(410,10067435566),(411,544998782669348889),(419,7932924208293585436718),(420,819739804778512417),(422,968374535534501934),(423,76171514199764864320585775),(424,1080987620124197008),(425,9224214307851964858415),(426,132502762119214),(427,9224218816401005445167),(428,8486322025807008301102),(429,9261310487121888722991),(430,614085967375191324306421792800),(431,76473745587108477003858034),(433,8707800057076181770287),(434,132504104689710),(435,84672664100910),(437,1950094376000938016),(438,100615649959983),(439,8486322022506594091054),(440,837760799955042350),(441,123705394077742),(444,175926223011872),(445,35738154827808),(446,562985690770702365),(447,74962256122560481793802287),(449,118207835856942),(455,968358592347521070),(457,6936818029516498550830),(458,837760800559054894),(460,53332488683552),(464,1040424982209970222),(467,704545),(469,84122438549550),(472,1040449172807999603),(477,554663030919910800977254080536),(480,67707889516590669651984416),(483,8375790184001348624498),(485,1441220604597633053),(489,53331481591822),(492,562985691509030944),(494,614085967374930066595136536608),(495,9298023790046486437952),(528,1441187618846122009),(537,623996740285035245162774364224),(540,120410953375858),(543,1927576378669490208),(544,544988887400054809),(546,9597673518),(548,13691846741),(555,9298194926832661831741),(564,35737282281489),(565,871585958027008451779867836448),(569,6937138747480824195424324179132471),(571,1540279456911376406),(574,14564253847),(579,118761685827734),(597,80273946525742),(605,139104395993303),(611,517963990832963606),(613,14429937710),(614,413),(621,1558296054712647754),(623,420),(626,1139542662221308018),(630,424),(632,206723823378520),(642,517970588104065111),(644,53332220182560),(647,53332488618016),(650,105563586494497),(651,37480131907821365445066780),(657,9335169526510470668403),(659,563016481593065532),(661,544988887132012576),(664,544988887400448032),(667,14429692049),(668,9298240003512141242456),(673,871585959133831136440144814112),(674,1035948325248360595),(677,1504258906229702670),(690,1585320401323098144),(691,1585320401323032608),(693,12765664862997775466522),(694,9224218816401273864307),(709,62128917250080),(712,76170370280882236046180384),(714,1441220604597854240),(717,50583642456090),(725,517964540790104090),(732,1013424275099574408),(735,1441214007528095776),(736,1035947775424593934),(738,136904701657257),(739,4362469408),(740,96722330575308749361905696),(742,508963388580306958),(745,124528251687765581851271200),(751,16845856882),(752,123709018407069),(753,8855504620655008465011),(756,123709487816849),(759,8043483061248158343201),(763,563003285104230429),(764,8486466123397393989648),(767,76170222544830296958304288),(773,63779392602162),(780,8043483056850581782560),(783,134705409581170),(786,138003944464498),(788,12684107808),(790,1126034062429274226),(793,1017928977057464434),(803,846825948315481241548315213846),(804,136905641074802),(813,10133889074),(817,123709756252274),(820,206716307046488),(821,1139547609688113266),(822,544988887064903712),(826,16980598898),(829,16846119026),(837,1711436585662906428),(838,1711436585126035516),(839,15101296856),(840,1130536013192208592),(842,7084369463005371957271),(843,76473745587107379573063794),(856,1035946124077326450),(857,16980385906),(858,563003285842821152),(862,139103322177693),(870,68723839074333),(873,3449143),(874,3023169),(875,123707340308633),(876,3547451),(887,842267148361449518),(889,1008911880117420065),(891,1116998823077904536),(892,139104932864145),(899,3547439),(902,1080969473349263407),(908,3547447),(911,9334894775044209459368),(914,1441220604597854256),(918,75567051222394758155649138),(920,3547457),(922,3210111812980367835146),(926,224306009833544),(927,69822329095781459772366963),(928,4611978784841914384401),(929,105557143191584),(931,3481935),(932,3514703),(938,114905475416096),(939,3514711),(941,3383355),(943,3514715),(945,9224389968580343652466),(953,968374537145081902),(954,1134987380043776046),(955,1135012669616644157),(959,3481959),(962,100953792421997818657251342),(965,1441187618846146589),(968,463901001410535438),(969,1008911879848984609),(973,1085494517749325969),(974,1044962120432017454),(981,1794162),(986,2072795),(1045,702645114417717281),(1079,8486466127797655748697),(1107,1139543211641364653),(1114,13577348635934461534225),(1117,9150621011629736509529),(1120,3449209),(1121,132502560841774),(1125,1085494518957400233),(1127,36574175471427284195606553),(1137,9150666051479267909830),(1139,103372345069028722682322966),(1145,864776900563828769),(1146,1044962122311065646),(1149,842271545871089778),(1150,118209782169742),(1151,1657403835293696065),(1155,139103322112157),(1156,9261387053816064991401),(1159,2629947),(1160,15100723342),(1161,106115422855313),(1172,9150593972439249518625),(1173,11806208974139200765984),(1174,3514721),(1183,10537361542),(1185,139103322218696),(1187,12953419929),(1189,127005875298350),(1190,2398346971951317434382),(1192,14698111110),(1200,16779010195),(1206,12322888965331752198158),(1209,12550627462),(1214,56826413423925238221193362),(1224,842273747645841542),(1234,103371644061172647422779414),(1247,1135012671697158205),(1249,138548934615101),(1256,3481969),(1258,1135030266030686301),(1259,1441187618040840209),(1261,75564800543959236167942259),(1264,138554639777961),(1270,136352328163480),(1272,118207634555014),(1276,9334894774494520754291),(1283,12282159242),(1290,123709554925713),(1295,76473782579687363580633203),(1297,96768432914478),(1305,132506252443793),(1312,6862891440529069260833),(1314,15101264077),(1321,76171514199764863985188979),(1329,931005870987166365753912754266),(1331,1135044009322422387),(1333,9187559539076595622088),(1341,132506252378321),(1348,139103321661585),(1350,9224241334398806737050),(1353,76473782579684614801662067),(1354,9597706286),(1355,119311374540934),(1357,123707608735891),(1386,14698127502),(1389,1585333595798052896),(1390,76171514199764863985320051),(1393,79169199677487),(1396,1040433780785995891),(1401,75566866754955670596518002),(1420,9799082127),(1429,1121528813870252205),(1432,123705394077835),(1434,6863013045421294633075),(1435,183624683593798),(1449,981886983818403975),(1450,9298280541963484373200),(1456,11806208973588706598929),(1457,16711688364),(1471,1657386792259166225),(1474,132504104689837),(1475,139103322177681),(1476,9187564043226314358984),(1479,871585959134110364018242494496),(1496,1139534962821079154),(1498,9150548933144977547322),(1499,1135039612752502985),(1504,75564763627946491797192819),(1507,9335174030110903509175),(1536,842273746773524627),(1537,136902151209131),(1539,136901480054956),(1540,9298276029012705771609),(1543,225331384385906641607801888774),(1547,8486511163792654278743),(1548,1139548161054572717),(1551,36574286205931623916429337),(1560,120960977551547),(1562,1441187618913378336),(1563,1842034374364004401),(1569,100616522227758),(1571,1126020867820175514),(1572,9150593952648576835612),(1578,12618090917005437362198),(1583,12618090910408166268998),(1584,837770147146031219),(1591,1085495068377948360),(1594,132503030800430),(1599,120406322323590),(1603,9150404798711757217846),(1608,103916399558813),(1609,14698029195),(1612,75566202636138018593980530),(1615,1126002723327918234),(1621,981904030141407378),(1625,123707608768654),(1632,96723363809133160428855328),(1633,123707340333203),(1635,85221950218374),(1641,950359589014364275),(1643,98416425255046),(1647,62126769430560),(1650,9335174018562608398450),(1656,1657452763560812561),(1658,14429937811),(1669,8264789916149141069856),(1673,132506252435609),(1675,139102919409821),(1678,103371643899063401802555474),(1680,138548934844507),(1682,14698340499),(1684,9187564043226247209074),(1686,1859699),(1695,120409074057386),(1712,1040455773099180166),(1713,1035945574924869696),(1718,995415378779332754),(1725,28724166703),(1726,9335178522162168692904),(1729,129665780637790831972638742),(1732,100616858042521),(1734,102815948431406),(1735,131956428898385),(1737,5756032738067560767504),(1740,842268247806033966),(1741,118209782104209),(1743,846818694760842776950768074774),(1746,136905372737755),(1765,56826413423925238221193367),(1766,118210855911559),(1767,7084234337974791905344),(1770,1135026963334570077),(1775,136354877808745),(1776,1135028616763613340),(1779,1044959371652808806),(1785,123709286916241),(1793,9187514500331542864072),(1799,16108036313),(1807,1117015863091470423),(1809,1117015867252736089),(1810,15101264080),(1813,123159664853081),(1827,105562780868657),(1835,16980385979),(1837,12322888965331752443921),(1844,702640713217220636),(1852,16711606444),(1858,15100756118),(1873,14698127495),(1876,1499200),(1890,103367622207080622914215958),(1891,1040432131317530791),(1893,1013394588352782470),(1919,9150620988537844391975),(1925,1441290432109043760),(1935,15100756110),(1942,1040455773099180175),(2006,792727003308638254),(2008,1135044011469643825),(2010,1121528813870096557),(2012,1035907085978312785),(2017,1040432130646196270),(2019,139104933027954),(2024,84672462856327),(2029,53198934853679317580349574),(2031,1008927826593251472),(2035,138542827675707)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526287 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a02cc095074d 0xe4416380b305de 0xc2a046c3a7112a 0x23204bc41d037a) (w 0xdc0c5808b0eae 0x13a046c00d001e 0x3c0c58311012e 0x2360068037011a)) (q (w 0x344c16180ed0131 0x60442a819b021e 0x2f438c800d109a 0xe9c008808b0ebe) (w 0x62c0468037001e 0x229419680948133 0x62c04c8895074e 0x256046800f0022))) (q (q (w 0x26fc42780591129 0x44006802b0622 0xdc04680950316 0x1840274059801e) (w 0x12404b80618072 0x2f4007818b0e32 0x1fea046c059001a 0x1f7c06f817f0166)) (q (w 0x62c024808d012e 0x3c00680bd0e32 0x8e406687cc8093 0x26fc40181b702f2) (w 0x16401581c50166 0x2f438c84cd0f4a 0x44006808b0eae 0x62c01b800f074e)))) (q (q (q (w 0x90c109830a811b 0x107400c40958472 0x6dc4df80b30bc2 0x4401b8bb7012a) (w 0x124015818b001e 0x182024c00d00b2 0x1c9411c830b083a 0x1334393808d0092)) (q (w 0x16401b818b001e 0x1642007c8a3001a 0x34a2024c7eb092e 0x2edc17f8b5514a6) (w 0x164008800f006e 0x5fc3fa400d801a 0x3441e400f8fb2 0x229472383d88023))) (q (q (w 0x16609287cc806f 0x186015884510a2 0x2902046c22f0011 0x9344054095927e) (w 0x82a04cc7930012 0x2ae40a809b899a 0x19aa056c93f06d9 0x213a062ccab1ada)) (q (w 0x93404640cb81a6 0x336121836a811b 0x145a067cae306d5 0x335c1a340d388a2) (w 0x252c085806d03aa 0x27601e809c81bf 0x1462181051669 0x34b401f823d01c7))))) (q (q (q (q (w 0x305a04ec011013a 0x17dc023880d022e 0x1d9428488a50d6a 0x11e0458749099a) (w 0x9f461b8b370e79 0x182c2e3884f073e 0x121c31a838d073a 0x1d2424584510ce6)) (q (w 0x109404585090a1e 0xe3a073c1090402 0x3b6084854512a2 0x23f40448d8f01cd) (w 0xa6c0768265018e 0x27416f818b0402 0x39e00881090216 0x23d4036867103a9))) (q (q (w 0x4408480e71296 0xae2036cd2d013a 0xb8471540e781ea 0x4404e806d0b16) (w 0x252c076826480db 0x2760858109166a 0x1b6445806d113d 0xac053807502dd)) (q (w 0x1b466f80110212 0x3b649681f8814f 0x4ac24b82e10fd5 0x21c4008802b0b16) (w 0x227c0368cdf014e 0x7c4131406d9116 0xa3412889ed05f6 0x8f400184450ee6)))) (q (q (q (w 0x2a541b840a78056 0x29c4a582b10036 0xb5409440a78212 0x1cb41e38772821f) (w 0x45e33d84390402 0x1ddc4ea80ed087d 0xac004834d062a 0x243c1bc40ed8212)) (q (w 0x48413b832d0612 0x3b41c18773114a 0x45c138810f109e 0x29c084818b0d62) (w 0x6a053c06d0022 0x29c15880ed8236 0x29e03680110212 0x1fd405d80e70fb1))) (q (q (w 0x228c20188cf0b52 0x2ee008818b112a 0x6c0ad86251e59 0x387c2c5401b9296) (w 0x2ec091801b01ea 0x1b400880a710e2 0x3394274816a8037 0x32406282c905be)) (q (w 0xb540a085830c5a 0x11a05dc6751f8e 0x6c05d88710806 0x11e03680a70022) (w 0x2a547e181cd1cf1 0x11c4a582b106e2 0x6e03680110036 0x6c023ccdf0315)))))) (q (q (q (q (q (w 0x9ea00dc88b113e 0x2152036c20312a2 0x1e401b40a38146 0x6c015818b0146) (w 0xdcc0828950806f 0x4400d803705ee 0x217c0488866806f 0x93c3e340798056)) (q (w 0x18403c85c70842 0x31c66186d70fea 0x42410082f704ca 0x1dfc008801b0216) (w 0xdc05e873109da 0x213445a87cc80c3 0x16a447f407990aa 0x2442048c4ed13a2))) (q (q (w 0x2443ef85cd00ea 0x4943eb409185ee 0x2692048c2f70122 0x191c1c880d510de) (w 0x24407080f50147 0x1d5c03088710316 0x4400d80370116 0xb540b94037913e)) (q (w 0x3fc004804d1fb6 0xdcc04480e7020a 0xdc16f801b05ee 0xac02c8844806f) (w 0x1861798008809b 0x1e2c3e340919986 0x1342668727024a 0xdc0c580e30122)))) (q (q (q (w 0xde44f801b0022 0x2d82026c4e50d2d 0x377c7238b7f0daa 0x29e01587d9101e) (w 0x244205dc0370f55 0xbcc08d8009020a 0x41419a40c59986 0xbcc06ac0090193)) (q (w 0x4245da8668821f 0x1e42d482f701ce 0x29203cc855109a 0x37cc1c58173077e) (w 0x2242728bb1170e 0x24ac11c8a22814b 0x15c0ec80a5137e 0x39c07f81090292))) (q (q (w 0xac17b83730112 0x6c06280bd0e62 0x62c053807880af 0x13b44e884cd0f4a) (w 0x160c02b801b0022 0x1e940c58079018a 0xdc27689d1099a 0x227c00d80110176)) (q (w 0x1e6062801a80af 0xd7c0268763050d 0x160c33a814109ca 0x1340168860809b) (w 0xdc00d802b00f2 0xde02b80110176 0x22026c3830011 0x3494649805784aa))))) (q (q (q (q (w 0x311c02a808e80f3 0x147c0988ad51d46 0x9940138b34814b 0x9e084810301f6) (w 0x62c44f8cdf006d 0x29e0448394806f 0xf6008803d006d 0xf435989bf024d)) (q (w 0x440628ea90056 0x8c201ec89f0036 0xb5408a80df0106 0x26fc01981d31a5a) (w 0x48c4a5802b05ce 0x3aa2041c0370036 0x3184048405980b2 0x33c408940919296))) (q (q (w 0x13b44e880910f8e 0x133439385bf0656 0xe5478f40919d52 0x24435982b10eea) (w 0x16fc0418059065a 0x6c01e84cd0e4e 0xdc0088ea91296 0x6e44f8047113e)) (q (w 0xb2c1ca4037802e 0xdc17b83730112 0x2c201ec00d107a 0x2a2414981cf07f2) (w 0x6c27689d10056 0x11c785884e808f 0x91401584cd0e4e 0x11e01e80370316)))) (q (q (q (w 0x1c9c17a8f0b0129 0x2426680811662 0x914023803304be 0xac12a803d0316) (w 0xdc00d800d107a 0x11e03a81ae807b 0x13c0c5405985ea 0x62c02c800e8107)) (q (w 0x6c41e83a7007a 0x934004403d801a 0xdcc4a580a680b3 0x2a244df81b68123) (w 0x2a5c47140958056 0x3c2c6968039170e 0x62c12280951482 0x23401584cd0e4e))) (q (q (w 0xf401b809104aa 0x29e006801b107a 0x9144a681910435 0x14443089bf0012) (w 0x1b5c17a8a8900ea 0x24412a808d0056 0x3441e803d006e 0x27b415a8ec68177)) (q (w 0x2410d81fd018e 0x37cc26783bf0b72 0x9545c384e50cea 0x13343938f0a81bf) (w 0x91452080df01cf 0x24405380bb0316 0xac12a808d006e 0x6c41e803d0072))))))) (q (q (q (q (q (q (w 0x3d40764091801a 0x3aa4062821b1056 0x187c60c40a79296 0xb4426185a11286) (w 0x213a05dc6750542 0x62c05d81b71fce 0x8400a818f059e 0xb741698ae90366)) (q (w 0x1b5c17a8051011e 0xdc053870d01ea 0x6c006883d007a 0x213a00ac02b0122) (w 0x62c03e802b01ce 0xdc053870d002a 0x20f4015803d0122 0x5644f800d0036))) (q (q (w 0x5a201bc1830131 0x1e4a01ec2e10632 0xac01ec03d05c2 0x1a3a03ec00d107a) (w 0x59c2d5409189f2 0x19bc1534099898e 0x38404c40a78c92 0x20413a816f0242)) (q (w 0xb9c17085148133 0x1f4006883d0056 0x62a05dc01b002a 0x5417080df801e) (w 0x2ec006801b107a 0x6e0158070802b 0x16f400681131079 0x35c0374071802a)))) (q (q (q (w 0x230c04481bd002a 0x9ea037c011002a 0x42c04340bb82a6 0x21742ca889281af) (w 0x1c9c3b28b8f1096 0x101433640e78056 0x42e45187d90207 0x222c06b811390e2)) (q (w 0x213a037c06f0022 0x95407e4045808a 0x11a43e640d79146 0x1f64197880e822b) (w 0x62c08ac115022f 0x3f400183cd1a2e 0x148c008888b01ae 0x4c41b64125802a))) (q (q (w 0x17e015805f038e 0x45c098823702e1 0x14082818b00be 0x35c45180fd024a) (w 0x17e03780111116 0x3ee2092c0d70021 0x49408540d981b2 0x17c01388711116)) (q (w 0x27202fc06f0022 0x252c696803f0436 0x10ca01fc05f0022 0x89c015885d07be) (w 0x2ba43da808d137e 0x1be02f802b0022 0x14ac2988adb01a5 0x1d941e983d916c2))))) (q (q (q (q (w 0x1ec12184050e4e 0x20e442087cb0eb6 0x3401588331062 0x9ec6e7852a81a7) (w 0x219c3e78951080a 0x49626a80d30056 0x2ba409280cf0179 0xfc03784d501a6)) (q (w 0x1d0444940d380be 0x34c425885d0faa 0xfc015806f0f6a 0x5ac0638d9a80df) (w 0xf04084848b03aa 0x96c08f40d386ba 0xdac0a48239018e 0x3d40b7816b0102))) (q (q (w 0x312208fc0bd002a 0xfe42e9409b8136 0x5408f809b0a12 0xfc0c580d3099a) (w 0x4402f8ae9011a 0x62c06980ab00de 0x1bc0088ae9011a 0xfa02fc88b00be)) (q (w 0x2f40c5805f019e 0x17e6928c7e807f 0x1c9c0c58a890089 0x8e4302406f899a) (w 0x14f44df83e706f6 0xc64115802b00de 0x20f451980790316 0xfc0068015083a)))) (q (q (q (w 0x2402a831c80df 0x73c0f9868f1d46 0x147c098822f15aa 0x440228055802a) (w 0xfc00a8d130316 0x43a04dc4cd0e4e 0x31401f40ab845e 0x12f4031868e819f)) (q (w 0x3d4111830b14f6 0x18c11c85c680c7 0x1412069c01503fe 0x1c9c022410f893a) (w 0x13340c5806f01a6 0x11601f8011019e 0x216c42f810f0fd5 0x275c3e640cf8056))) (q (q (w 0x1334393811c81a7 0x269403a802e821f 0x1af41fc848b0b82 0x33c069810f120e) (w 0x1c9c03780150166 0x21c40458757099a 0x11401f8011004e 0x45c42740278136)) (q (w 0x11403780270316 0x216c76287ea804f 0x7cc23181ea805f 0x43c297811d8d7a) (w 0x5ac070802f01a6 0x8bc4388009025a 0x5401580b30372 0x1334393804500de)))))) (q (q (q (q (q (w 0x9c574808b0eae 0x9e01f809b0022 0x9c0c5811701a5 0x11403784cd0e4e) (w 0x8bc03040279146 0x34055883c807f 0x540158164808b 0x31d46c44061808a)) (q (w 0x25c415806300fe 0x324022818b00c2 0x34013883d002a 0x1541b68792808b) (w 0xc640158ea312a2 0x23a031c00d107a 0xbd442f873f025a 0x1e4c72d80f504f6))) (q (q (w 0x1f3c11783a710ba 0xac006883d0632 0x2444663816a80df 0xbc06780e115d2) (w 0x1d5c031806f0166 0xac4338d7b0e92 0x11411783a7002a 0xbe0068027107a)) (q (w 0x4c41b680370fe9 0x36201bc14b1d46 0x57c2a5888b092a 0x4b403a8009010a) (w 0xdc1d3827b05ea 0x1d24006883d045e 0x16201bc02b1af6 0x1be3c9805984aa)))) (q (q (q (w 0x3441e873f0011 0x2b404289288137 0x4b404d803705ea 0xac03780f504f6) (w 0x9c41e8045045e 0x20f201bc02f001a 0x21ba037c00d011a 0x26e32389a50722)) (q (w 0x2444028806f011d 0x1d5c04d80e102d6 0x11402a802b1af6 0xe9c00a80370166) (w 0x34013883d0072 0x1bc042800e80df 0x1d5c04d80e11222 0xe41d3802b1af6))) (q (q (w 0x15400a80b3005e 0x34013883d006e 0x140c39a400f808a 0xa434582850a0e) (w 0xac31b832d14c6 0xa4c08e40298c8e 0x1be00a80b30056 0x1d5c3d287af0051)) (q (w 0x640158d7b099a 0x4b40b580e100de 0x234004801b0082 0xe9c01c800f15d2) (w 0x54059802f045e 0x9c41e803700aa 0x1f7a007c045001a 0x3c3fd817f00b2))))) (q (q (q (q (w 0x8bc01780370166 0x34013883d002a 0x6600b8026801f 0x26fc2d58527110d) (w 0x23c5198a8909f2 0x1b5c17a812100a2 0xe9c00a802b1a26 0x1140068027107a)) (q (w 0x81a00dc019001e 0x1074088823500be 0x3441e80391466 0xac00d88f3002a) (w 0x6e00c800f004e 0x2d4c014cd1311e5 0xac082825502d6 0xbe006883d002a))) (q (q (w 0x1b643fd8d130339 0x2f40ba87af0ebe 0xc4c40a875b1af6 0xbc00d885510ce) (w 0x9c022800f0032 0xfa007c0150056 0x1fca00cc01101c6 0x1fca00dc7c512da)) (q (w 0x22a013c7ef18aa 0x3f7c06e40379b06 0x63c5958fb50062 0x6ac0b882d50096) (w 0x7a459a812d062e 0x5429b81090012 0xa7c2fc4031845e 0x1014072801a807f)))) (q (q (q (w 0x24126803f00f6 0x13b43a384cd0eca 0x7a4070888b10e2 0x3e200dc031045e) (w 0x6c004824d1a5a 0x1f401582e10062 0x8bc00780150622 0x1f4a00dc0190022)) (q (w 0xc63eb829f0a0a 0x8dc0b7403f819a 0x8bc00d8ae9020a 0x4200cc0190022) (w 0x5aa00dc00f05c2 0x42404e8201018e 0x6f4099404181c6 0x1864022c3f91186))) (q (q (w 0x541dd849701ca 0x15626687650ab2 0x1ed42ff804500b9 0x156400a812300aa) (w 0x156403e804110e2 0x6c00780190022 0x13340c240419116 0x11600c818b109e)) (q (w 0x104022809711e5 0x6c00c80150056 0x2200dc00f00e2 0x62c41585ef0132) (w 0xb846d2825f005e 0x4402283a700fa 0x6c00c8015001e 0x2b746f08c6e8037)))))))) (q (q (q (q (q (q (q (w 0x1f417f8bc71b4a 0x6c2de8045107a 0x54006800f0032 0xca00cc7ab001f) (w 0x43c069401b801e 0x133439380e70176 0x62c00c801b0a6e 0x2d4c6e640418022)) (q (w 0x121c212826701fa 0x35c30c848b03aa 0x1724084808b0ebe 0x1c9c00c802b0082) (w 0x42a020c011099a 0x4443880fd04aa 0x10644588a30082 0x1342228c430729))) (q (q (w 0x11608483150012 0x62c0698033021d 0x133439380c50632 0x106008800f0082) (w 0x62c01580330059 0x213a020c00f0082 0x21fc44588a5026a 0x3aa407680f51c46)) (q (w 0x10401982b1008a 0x1160088019001e 0x216c43481a90f9d 0x1f32026c02b10ba) (w 0x13402ac469021e 0x640198319008a 0xb2022c011001e 0x3c01980450056)))) (q (q (q (w 0xc6402a40458316 0x1140088033018a 0x13c2026c18b001e 0x21c4460879d093a) (w 0x424395839b0fea 0x228c1bc810501ea 0x1145db82b101da 0xcc02689bf0316)) (q (w 0x4400a8041001e 0x8e418540418056 0x10408a837b083a 0xac0c5804d137e) (w 0x3c00a80450066 0x10403180608083 0x1bcc0368168808b 0x10441e802b008a))) (q (q (w 0x1e40144045801a 0x5401580450cc6 0x3c0068041107a 0x11600b80408053) (w 0x114059831901bd 0x540068041107a 0x11404b8082809b 0x15602680150082)) (q (w 0xf9c30282390129 0x107411582350a7a 0x81c0c580391466 0xa4020804d0036) (w 0x23a014c015008a 0x3d436b891100a2 0x62c01480519056 0x114026802f00aa))))) (q (q (q (q (w 0x360068041107a 0x1f400780330195 0xb2014c18b001a 0xa4359802b0622) (w 0x54006800f0316 0xb404b882a805b 0xb8401483110316 0xb60068011002a)) (q (w 0x29c338869115e5 0x14420e8e250456 0x89c01c802f05fe 0xb4008818b0b06) (w 0x6400d89bf001e 0x5400680290622 0x9cc60340198056 0x4401482d50032))) (q (q (w 0x3600a800f001a 0x334c125400f83c6 0x19fc64f832303ea 0xcfc0064011801a) (w 0x6647d800c802b 0x3200dc1430019 0x4bc0064029827e 0xb609d800c8057)) (q (w 0x32017c3430019 0x19e40064033863e 0x11618d800c8083 0x32026c67f0019) (w 0x363400640518bbe 0x1660d3800c80ab 0x3202ec3450019 0x79c006405f8682)))) (q (q (q (w 0x18e1a5800c80c3 0x32036c1d70019 0x2a6c006406f92e6 0x1e60ef800c80e3) (w 0x3203dcb850019 0x8a4006407d9966 0x236600800c8107 0x3204acdcb0019)) (q (w 0x2a34006409792fa 0x27667a800c8133 0x32053c26f0019 0x366400640ab8512) (w 0x2ee648800c815b 0x32063c9130019 0xa2c00640c9828e 0x3361a9800c8197))) (q (q (w 0x32067c56d0019 0xa9400640d393b6 0x366484800c81af 0x3206ecc310019) (w 0x51400640df86ae 0x3961ad800c81c7 0x32073c5e30019 0xabc00640ed855a)) (q (w 0x42e5e0800c81fb 0x32087c6330019 0x395c006411193f2 0x45e453800c822b) (w 0x3205cc0b90019 0x1bbc006411d9a7e 0x496147800c823f 0x32093c1570019)))))) (q (q (q (q (q (w 0x132c00641298726 0x8e011800c8257 0x32096c1cb0019 0xd94006412f84ae) (w 0x4ce4c8800c8263 0x3209ac71f0019 0x9dc019400d83da 0x1f4c081886a8277)) (q (w 0x15416a818e8207 0x2bc452413d85be 0x17ac057c87f1146 0x1d94438800f00ce) (w 0x35c445812b099a 0x1dc430413f802e 0x258408d41419146 0x1440a1c01b02da))) (q (q (w 0x18a40194145827e 0x196c23b82771ac6 0xd9c0b88e2301c2 0x22c3ab8871088a) (w 0x50443840338256 0x4bc09f812b00a2 0xde42c8412f9116 0x4a419288a3092a)) (q (w 0x1c9c09f80510066 0x1d9443880670262 0x514095812f099a 0x80c71183988067) (w 0xac037854313aa 0x1d94438883d0066 0x4ac0a2812f099a 0x5c2019c0171116)))) (q (q (q (w 0x21c033c105088a 0xa401680d4810f 0xcc445808701ab 0x21e24b80428067) (w 0x3c408f80d106dd 0x21c0b580e1004e 0x4ac045875710e2 0x9a068c07901ae)) (q (w 0x38403c8027810e 0x1d5c222836702e2 0x4ac438808b01a2 0x3cc01340d181ae) (w 0x1d5c19a80f181c2 0x35c068808b00de 0x1f4a068c12b10e2 0x4a620287ef0406))) (q (q (w 0x34644580d100f1 0x47416480cb0265 0x2162076c0ed027a 0xc9417082270092) (w 0x2d40958133008a 0x1d0a024c13d01da 0xb2411c8045064a 0x2ae05a80cb0156)) (q (w 0x2ac03380491115 0xcc068800f027a 0x8e42558a228093 0xa405a88610b8e) (w 0x344024813d005a 0x34405a803d0066 0x1545b140338066 0x12602f8096807b))))) (q (q (q (q (w 0x63a055c3250275 0x1c400440998132 0x38445184450136 0x4ac130816b02da) (w 0x4ac045875710e2 0x16aa04dc03301ae 0xcc04d81210122 0x4ac06b887f10e2)) (q (w 0x347403883aa8123 0x20f404f80e10196 0x21fc21480910916 0xcc04584df0eae) (w 0x24609580d710e2 0x43204dc5c710c1 0x4ac0b5816d088a 0x1c408d816c8197))) (q (q (w 0x246048807881a3 0xca06bc1ff00dd 0x1340a140ed81a2 0xbac01e80988237) (w 0x2ac32d409985ca 0x21842228171044e 0x264085811f107a 0x89c43040ab8122)) (q (w 0x1e1207ec0fd064a 0x2ac44f80fd00ea 0x22c3a483730132 0xcc09580910236) (w 0x32c05383588133 0xf61758f1f007a 0x21fc1138c5508ad 0x1d5c03e817101c2)))) (q (q (q (w 0x11c09588710116 0x10401e8861113e 0x46c06883730132 0xcc09588710122) (w 0x270c113403d80f2 0x48c0208861008f 0xf4093831116c6 0xe0201ec0910066)) (q (w 0x63c04cc05f036a 0x29e04882e505d6 0xca055cd210b55 0xf2c40440cb822a) (w 0x2f439880ab110e 0x21c443080cb01a3 0x6c053802b0242 0xf603c812b007a))) (q (q (w 0x122c035c06b1c49 0x22c3a48871006e 0x30c03a810f01c2 0x5ac0b683490182) (w 0xf4019812b01da 0x1a3a060c5830236 0xbdc27c80e111ce 0x21842f7882b0b56)) (q (w 0x484095887101ae 0x196c19a40c38056 0x14464c82770032 0xa401680a70186) (w 0xf441e80330182 0x160c08d808b0eae 0x23200cc12b0122 0x281c08f81710362))))))) (q (q (q (q (q (q (w 0xf600c806700b2 0x314430882b044d 0x1b5c05a8045064a 0xf400c803306e6) (w 0xcc13081328067 0x6406a801900ce 0xce02f818e8033 0x4e404a80bf1f59)) (q (w 0x3ed403f8a671712 0x57406c818f1656 0x48c00780791a5a 0x264011403d8032) (w 0x2ec04a816a80a3 0x19e03888f280b3 0xa400c80550741 0x4ac028407f805a))) (q (q (w 0x22405640518032 0x4402c80b68113 0x2ec04a812c80b3 0x2403882f0811b) (w 0x83402c81e5152a 0x1fc0288089001e 0x8c0c6818900aa 0xb12048c0190256)) (q (w 0x1c402388330d2a 0x244022809704ee 0x6443698059011a 0x3c6968d6109be) (w 0x1fc106818910e2 0x224028818d00aa 0x16600c812b0046 0x24032806300cd)))) (q (q (q (w 0x5ac130816d012a 0x834028808900b2 0x8c0c6805500fe 0x14603c812b0032) (w 0x18dc60f806d0fe9 0x4441e88a510fe 0x154451811110e2 0x464004812b0046)) (q (w 0x6241aa807f007a 0x4ac00c8023031a 0x3f0a008c07900a2 0x4ac01180550762) (w 0x1e400c80111296 0x5415580448023 0x5ac00e808e802b 0xe5c07d401982da))) (q (q (w 0x23c66b81708047 0x17140ac403d8022 0x6340ca40519ac2 0x156066810b053a) (w 0xf6008803d0199 0x5b202cc05302d9 0x337c4304065810a 0x19e00b8011113e)) (q (w 0x16608580590011 0xec008407f809a 0x21f415187f28077 0x2f438c883d026e) (w 0x8cc41c408990c2 0x2f438c8089011b 0xec13280e101ee 0x1fc03380111a5a))))) (q (q (q (q (w 0x1a342e883628113 0xfe4734833b06fa 0x13343d789d50a1e 0xdec7d8818e8123) (w 0x3404b832500c6 0x5b4029804b0122 0x21840918041114a 0x2b8c10f409184ea)) (q (w 0x1f14202846a812b 0x22c49680870122 0x2540ed810b0082 0x34b407c887110c2) (w 0x224004888b04ea 0x1fe033801100fe 0x136a044c01101c6 0x141421484ff0662))) (q (q (w 0x1fbc3fe80ef07fe 0x9c23587e70fe6 0x24b43af8757010e 0x3ac12040278116) (w 0x21c43fa80871072 0x20c013888a8123 0x34b401d809104ee 0x1b404e88710112)) (q (w 0x4403f80070152 0x4dc45d402780ce 0x1c640708399190e 0x1c64116808d017a) (w 0x13e407080f7017a 0x3740b88d2d08fe 0x16c02982c103a2 0x44026810b0012)))) (q (q (q (w 0x219c22087ea80ff 0xe646048c490796 0x24b45c7853713aa 0x22605e87310116) (w 0x23602081bb1ac1 0x217400482751a15 0x1fc02c8041015e 0x9c03385eb0022)) (q (w 0x3c071808880b3 0x224c1e5880a80ff 0x2f4398807f10ba 0x1c0478537001e) (w 0x1fe080817100da 0x13e408b879b1af9 0x6b4066803d07f2 0x38c04685090732))) (q (q (w 0x388c43880071a5a 0x1b4013806700fe 0x1fd201ec01100b2 0x21c401e80e3010e) (w 0x164036802700fe 0xcdc3f8403d8022 0x21c401e88911072 0x9c02c806d00fe)) (q (w 0x388c0d640278022 0x80c00c403d90e2 0x3ea01ec003007a 0x13400281071b9a) (w 0x1d5c078816a80b3 0x34b4033803b0116 0x15402c8871009a 0x9c0088003000a)))))) (q (q (q (q (q (w 0x1040268059007a 0x14001801100aa 0x5aa013c88b004e 0xb2408e403d8212) (w 0xb04064805b02e2 0x38c026803d0532 0x222a02cc0270022 0xf4013405b8226)) (q (w 0x18143aa885c807b 0x824108822713aa 0x184022832500c6 0x1861648a07031e) (w 0xfc031c4690fa1 0x5c4099808110c2 0x2f403081ef05c2 0x4401282d505be))) (q (q (w 0x9c02c800f1a5a 0x2e3a01fc03d00ce 0x388c0048d9f04ea 0x1d5c07080f501fe) (w 0xfc0b5808b125a 0x9c02c800f007a 0x90c01887d0807b 0x9417088610b8e)) (q (w 0x8407d805b1a5a 0x140828fd102e2 0x9c02c800f007a 0x20a002c0670022) (w 0x8a012c01119ae 0x2022011c02d0036 0x41c01140278d9a 0x11cc03b814c8047)))) (q (q (q (w 0x1d5c26f8e23013e 0xc602088710116 0x16ac44581031109 0xc9406f81a509f2) (w 0x4c0188203186a 0x218405e87310082 0x21840688871107a 0x4401d802310e2)) (q (w 0x6c016802b0242 0x34b4033800500de 0xc619280ce8047 0x10405e8731186a) (w 0x21840098029032a 0x166c0134013907a 0x9c21281dc804f 0x229444583990916))) (q (q (w 0x2184037801313aa 0x4e090801b0056 0x76c0208031044d 0x21c3fa8203012a) (w 0x34443088711116 0x8c430801310e2 0x484033801100de 0x4e002801b0056)) (q (w 0x2400d809302dd 0x14084802d0052 0x125c09440238026 0x159c2b288710b56) (w 0x9e045892d1116 0x21401a826d0141 0xf741fc855b0c32 0x4d450f807310e2))))) (q (q (q (q (w 0x45c0208e79032a 0x9c27c888b1baa 0x44009802300de 0xac014812100ce) (w 0xa62002c0050036 0x4e02680e30192 0x12011c0530215 0xcc0924005802e)) (q (w 0x12200bc16b05ca 0x5a013c0b5031a 0x5e0b6805305d6 0x63a000c0010009) (w 0x152002c2eb018e 0x122c04f40238046 0xce76580008063 0x11a41138d930fc1))) (q (q (w 0x4401dc861006b 0x1f6a01ec00f0066 0x21842348cdf0bd2 0x44000803d0372) (w 0xfe6608860807b 0xf601e810d02d5 0x814347841d14d5 0x28c01b848b1c4a)) (q (w 0x1d5c103839b045a 0x285201bc8710116 0xdc41e82e70062 0x34b40b580e1004a) (w 0x21c426f80e3000e 0xc60088001013a 0x4401e80070032 0x3e0078034800f)))) (q (q (q (w 0x3aa404e812d1632 0x201ec10911fa 0x1c3404d4049822a 0x154188803a80ab) (w 0x15202cc0110002 0x14c02240559662 0xb3401a807d0176 0x4b401a405b9662)) (q (w 0x232c6b0805b00c3 0x29401a405b9662 0x3840304067809a 0x18c02d80670146) (w 0x22c3ab805510c2 0x24598804900b2 0x4003803d1a5a 0x1e00381fd0022))) (q (q (w 0x2605e8731007d 0x19400180190021 0x3cc0194003800e 0x1e000807102d6) (w 0xc9404b800d1385 0x2f43988861186a 0x10404780530096 0x1c40b580f30046)) (q (w 0x4400086d702da 0x2212001c003000e 0x3641b87ef066e 0x47401789f1006d) (w 0x335c0128195008a 0x2d40088b31018e 0x3a1478f801d01c2 0x3bfa00ccd2d0002))))))))) (q (q (q (q (q (w 0x2f438c82c30a72 0xd44245847d045a 0x2d469680e1107a 0x9413589e0804b) (w 0x1bdc0c7802f040e 0x5c0298027002a 0x134020801d011e 0x3c7c74281010046)) (q (w 0x640008011016a 0x40088019042e 0x36a00bc007002b 0xb8c0478053004e) (w 0x7400a8071002e 0x40088e851e3e 0x740188348802b 0x1c001816d02d6))) (q (q (w 0x45988a07002a 0xc107800782d6 0x1440354017802a 0x4c6968075098a) (w 0x1b5c6bd87490072 0x5ac00e8001002e 0x4400a800302da 0xebc11680b08033)) (q (w 0x1e34696870d0846 0x13a011c3f9099a 0x389452280230166 0x218400c809f0916) (w 0x137c00b86d7107a 0xe400080110026 0x5b400e80e1074e 0x1c00a800302d6)))) (q (q (q (w 0x1e01580088007 0x261d380ab0bdd 0xd3c70180d110e1 0x218400480071466) (w 0x6c1038d2d0242 0x4437c80570056 0xc01680290002 0x440078860800f)) (q (w 0xc015800711e6 0x28cc0738a92800f 0x21c400685ab09f2 0x1ba007c1d90082) (w 0xadc5c3800f04aa 0x1c001801b0242 0x2402340078002 0x6c015812110c2))) (q (q (w 0xea003c003000e 0x1c024802b11e6 0x5da003c0030022 0x80c01a83a70156) (w 0xac090886100de 0x4400380490036 0x1a41bf40078006 0x2e402e82b70976)) (q (w 0x2600080070022 0x70c3f780e90ff9 0x21c4245883d0086 0x81c05a806906a2) (w 0x2f4383808b0ebe 0xbac03d818e801f 0x1617280048027 0x383c60180e501a5))))) (q (q (q (w 0x3c175818f00be 0x81c090801106a2 0x2d400282e50056 0x4001801b0012) (w 0x1c1728013000e 0x131c6078c5e800b 0x13e4347848b107a 0x1d7c006856b0b56)) (q (w 0x2d4438808b0eae 0x81c09081d90892 0x2c002802b0002 0x6c004800700de) (w 0x24c48840058006 0x6c0378005020e 0x379a002c0030002 0xe0416882390f22))) (q (q (w 0xba44a3805f00f6 0x1d4010801f107a 0x1bc079891105da 0x1c05a80051a5a) (w 0x1e400180010022 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h55 h59 h61 h79 h80 h92 h95 h103 h117 h119 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u39 := (R (R (R Z4109 u53 53) u103 103) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2526287 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3944,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1103 82),(R u39 Z2018 39),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u79 Z328 79),Z4129,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1248,(R Z2217 u123 123),(R Z3175 u117 117)⟩,⟨(R u79 Z551 79),Z1453,Z2333,Z3524⟩,⟨Z795,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1153 u55 55),(R Z2059 u103 103),Z2948⟩,⟨⟨Z402,(R (R Z4159 u53 53) u117 117),Z402,Z402⟩,Z1288,Z2236,(R Z3226 u128 128)⟩,⟨Z618,(R Z1497 u95 95),Z2361,Z3596⟩,⟨(R Z938 u17 17),(R u34 Z1800 34),(R Z2644 u123 123),Z3849⟩⟩,⟨⟨⟨Z194,Z4048,Z194,Z194⟩,Z1189,(R Z2111 u97 97),Z2978⟩,⟨(R u65 Z446 65),(R (R Z1364 u28 28) u59 59),Z2266,(R u63 Z3273 63)⟩,⟨(R u79 Z659 79),Z1528,(R u63 Z2385 63),Z3661⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),Z2680,Z3885⟩⟩,⟨⟨⟨Z275,(R (R Z4074 u53 53) u117 117),Z275,Z275⟩,Z1218,(R u98 Z2157 98),Z3085⟩,⟨Z512,(R u92 Z1430 92),(R Z2300 u61 61),Z3392⟩,⟨(R u79 Z763 79),Z1548,Z2453,Z3745⟩,⟨(R (R Z1048 u17 17) u53 53),(R u98 Z1942 98),Z2799,Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3951,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1113 82),Z2025,(R Z2911 u128 128)⟩,⟨⟨(R u79 Z334 79),Z4135,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1260 u17 17),(R Z2222 u123 123),(R Z3198 u61 61)⟩,⟨(R u79 Z557 79),(R Z1470 u61 61),Z2339,Z3559⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),Z2598,Z3816⟩⟩,⟨⟨⟨Z139,Z4030,Z139,Z139⟩,Z1158,Z2076,Z2958⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,(R Z1311 u28 28),Z2250,(R u63 Z3246 63)⟩,⟨Z638,Z1502,Z2368,Z3615⟩,⟨Z950,(R u34 Z1814 34),Z2652,Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1197,Z2117,Z2994⟩,⟨(R u65 Z452 65),(R u92 Z1370 92),Z2270,Z3320⟩,⟨Z669,Z1533,(R u63 (R u39 Z2396 39) 63),Z3686⟩,⟨(R u92 (R u82 Z998 82) 92),Z1887,Z2691,Z3900⟩⟩,⟨⟨⟨Z282,Z4078,Z282,Z282⟩,Z1225,(R u98 Z2163 98),(R (R Z3096 u28 28) u59 59)⟩,⟨Z521,(R u92 Z1437 92),Z2309,Z3437⟩,⟨(R (R u79 Z772 79) u80 80),(R u63 Z1560 63),Z2460,Z3760⟩,⟨Z1063,(R u98 Z1949 98),(R (R Z2804 u114 114) u117 117),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3957,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),Z2051,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z377,Z4139,Z377,Z377⟩,Z1268,Z2227,Z3211⟩,⟨Z572,Z1481,Z2344,Z3572⟩,⟨Z917,(R u39 Z1763 39),(R (R Z2619 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4034,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1177 u95 95) u119 119),(R Z2089 u33 33),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z423 1),Z4167,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),Z2255,(R u63 Z3265 63)⟩,⟨(R u79 Z648 79),Z1509,Z2374,Z3619⟩,⟨Z962,(R u98 Z1827 98),Z2664,Z3874⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4061,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1210,(R u34 Z2128 34),Z3003⟩,⟨Z472,(R u92 Z1421 92),Z2274,Z3328⟩,⟨Z694,Z1538,(R u127 (R u79 Z2418 79) 127),Z3716⟩,⟨(R u82 Z1008 82),(R u34 Z1906 34),Z2753,Z3907⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4119 u53 53) u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1229,Z2179,(R u92 Z3117 92)⟩,⟨(R u79 Z539 79),(R u92 Z1441 92),Z2324,Z3488⟩,⟨(R (R u79 Z776 79) u95 95),(R u63 Z1571 63),Z2472,Z3764⟩,⟨(R (R Z1074 u81 81) u117 117),(R (R u39 Z1979 39) u55 55),(R Z2881 u55 55),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1130,Z2055,Z2943⟩,⟨⟨Z389,Z4155,Z389,Z389⟩,Z1280,Z2231,Z3222⟩,⟨(R u92 Z599 92),Z1493,Z2356,Z3579⟩,⟨Z934,(R (R Z1793 u97 97) u103 103),Z2636,Z3837⟩⟩,⟨⟨⟨Z185,Z4041,Z185,Z185⟩,Z1182,Z2102,Z2968⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),Z2259,(R u63 Z3269 63)⟩,⟨Z654,Z1515,Z2378,Z3637⟩,⟨(R Z967 u81 81),(R u98 Z1837 98),(R Z2671 u50 50),Z3881⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4068,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1214,(R u98 Z2148 98),(R Z3015 u114 114)⟩,⟨Z497,(R u92 Z1426 92),Z2285,Z3339⟩,⟨(R Z720 u80 80),Z1542,Z2435,Z3724⟩,⟨(R u82 Z1012 82),Z1929,(R (R Z2776 u50 50) u53 53),(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4123,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1236,(R Z2196 u59 59),(R u127 Z3154 127)⟩,⟨Z546,(R u92 Z1445 92),Z2329,Z3495⟩,⟨Z791,(R Z1629 u28 28),(R (R Z2486 u80 80) u128 128),Z3774⟩,⟨(R u18 Z1082 18),Z2011,Z2898,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3945,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),(R u39 Z2019 39),(R Z2908 u119 119)⟩,⟨⟨Z329,Z4130,Z329,Z329⟩,Z1251,Z2218,Z3177⟩,⟨Z554,Z1455,Z2335,Z3540⟩,⟨Z796,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1154 u55 55),(R Z2060 u103 103),Z2955⟩,⟨⟨(R Z403 u80 80),(R (R Z4160 u53 53) u117 117),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u18 Z1293 18),Z2240,(R Z3227 u128 128)⟩,⟨Z626,(R Z1499 u95 95),Z2363,Z3602⟩,⟨(R Z940 u17 17),(R u34 Z1810 34),(R (R Z2645 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4049,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1190,(R Z2112 u97 97),(R Z2989 u50 50)⟩,⟨(R u65 Z447 65),(R (R Z1366 u28 28) u59 59),Z2267,(R u63 Z3274 63)⟩,⟨(R u79 Z660 79),Z1529,(R u63 Z2388 63),Z3672⟩,⟨(R u18 Z983 18),(R u39 Z1854 39),Z2681,Z3886⟩⟩,⟨⟨⟨Z276,Z4075,Z276,Z276⟩,Z1222,(R u98 Z2158 98),(R Z3092 u59 59)⟩,⟨Z515,(R u92 Z1432 92),(R Z2302 u61 61),Z3397⟩,⟨(R u79 Z765 79),Z1551,Z2456,Z3756⟩,⟨Z1051,(R u98 Z1943 98),(R (R Z2800 u114 114) u117 117),Z3918⟩⟩⟩,⟨⟨⟨⟨Z88,Z3952,Z88,Z88⟩,(R u82 Z1114 82),Z2027,Z2912⟩,⟨⟨(R u79 Z340 79),(R (R Z4136 u53 53) u117 117),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1262,Z2223,(R Z3200 u61 61)⟩,⟨Z558,(R Z1471 u61 61),Z2341,Z3560⟩,⟨(R u82 Z907 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2610,Z3823⟩⟩,⟨⟨⟨Z146,Z4031,Z146,Z146⟩,Z1161,Z2077,(R Z2959 u123 123)⟩,⟨⟨(R u1 Z417 1),Z4164,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 (R u82 Z1316 82) 92),Z2252,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u79 Z645 79),Z1503,Z2369,Z3616⟩,⟨Z952,(R u34 Z1815 34),Z2654,Z3863⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4056,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1199,(R u34 Z2119 34),Z2995⟩,⟨Z455,(R u92 Z1375 92),Z2271,Z3324⟩,⟨Z671,Z1534,(R u63 (R u39 Z2399 39) 63),Z3697⟩,⟨(R u82 Z999 82),(R (R (R Z1899 u97 97) u103 103) u117 117),(R Z2696 u114 114),Z3901⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,Z1226,Z2170,Z3111⟩,⟨Z522,(R u92 Z1438 92),Z2315,Z3439⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u63 Z1562 63),Z2462,Z3761⟩,⟨(R Z1070 u81 81),(R u98 Z1950 98),Z2859,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),Z2052,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z378,Z4140,Z378,Z378⟩,Z1273,Z2228,Z3213⟩,⟨(R Z588 u28 28),Z1482,Z2345,Z3574⟩,⟨Z922,(R u39 Z1764 39),(R (R Z2620 u55 55) u59 59),Z3831⟩⟩,⟨⟨⟨Z172,Z4035,Z172,Z172⟩,(R (R Z1179 u95 95) u119 119),Z2091,(R Z2964 u123 123)⟩,⟨(R u1 Z424 1),(R u92 (R u82 Z1325 82) 92),Z2256,(R u63 Z3266 63)⟩,⟨Z650,Z1510,Z2375,Z3620⟩,⟨Z963,(R u98 Z1828 98),Z2665,Z3875⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1211,(R u34 Z2134 34),Z3004⟩,⟨(R Z484 u2 2),(R u92 Z1423 92),Z2275,Z3333⟩,⟨Z704,Z1539,(R u127 Z2420 127),Z3718⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),Z2767,Z3908⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4120,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1231,(R Z2191 u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u79 Z543 79),(R u92 Z1442 92),Z2325,Z3489⟩,⟨Z788,Z1606,(R Z2482 u128 128),Z3765⟩,⟨(R (R Z1075 u81 81) u117 117),(R (R u39 Z1982 39) u55 55),(R Z2883 u55 55),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1135,Z2056,Z2944⟩,⟨⟨Z395,Z4156,Z395,Z395⟩,(R Z1282 u81 81),Z2232,Z3223⟩,⟨(R u92 Z607 92),(R Z1494 u95 95),Z2357,Z3589⟩,⟨Z935,(R (R Z1794 u97 97) u103 103),(R (R Z2641 u119 119) u123 123),Z3841⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4044,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1184,Z2103,Z2969⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),Z2261,(R u63 Z3270 63)⟩,⟨(R u79 Z656 79),Z1516,Z2379,Z3639⟩,⟨(R Z969 u81 81),(R u98 Z1838 98),(R Z2673 u50 50),Z3882⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4069,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1215,(R u98 Z2151 98),(R Z3016 u114 114)⟩,⟨Z498,(R u92 Z1427 92),(R Z2297 u61 61),Z3341⟩,⟨(R Z721 u80 80),Z1545,Z2446,Z3733⟩,⟨Z1023,(R u98 Z1932 98),Z2793,Z3914⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4124,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1239,Z2200,(R u127 Z3162 127)⟩,⟨Z547,(R u92 Z1446 92),Z2330,Z3496⟩,⟨Z792,Z1630,(R (R Z2487 u80 80) u128 128),Z3784⟩,⟨(R u18 Z1083 18),(R u39 Z2013 39),Z2901,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1108 82),(R u39 Z2020 39),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u79 Z331 79),Z4131,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1254,(R Z2219 u123 123),Z3196⟩,⟨(R u79 Z555 79),Z1464,Z2336,Z3542⟩,⟨Z797,(R u98 Z1735 98),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1155 u55 55),Z2064,Z2956⟩,⟨⟨(R Z404 u80 80),(R (R Z4161 u53 53) u117 117),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u18 Z1297 18),Z2241,(R Z3229 u128 128)⟩,⟨Z628,Z1500,Z2365,Z3613⟩,⟨Z948,(R u34 Z1811 34),(R (R Z2646 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4050,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1191,(R Z2114 u97 97),(R Z2990 u50 50)⟩,⟨(R u65 Z449 65),(R Z1367 u59 59),Z2268,Z3317⟩,⟨Z663,Z1530,(R u63 (R u39 Z2390 39) 63),Z3680⟩,⟨(R u18 Z986 18),(R u39 Z1867 39),Z2682,Z3895⟩⟩,⟨⟨⟨Z277,Z4076,Z277,Z277⟩,Z1223,(R u98 Z2160 98),(R (R Z3093 u28 28) u59 59)⟩,⟨Z516,(R u92 Z1433 92),Z2303,Z3417⟩,⟨(R u79 Z768 79),Z1552,Z2458,Z3758⟩,⟨Z1052,(R u98 Z1944 98),(R (R Z2801 u114 114) u117 117),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3955,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1115 82),Z2028,Z2921⟩,⟨⟨(R u79 Z343 79),Z4137,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1265,Z2224,(R Z3201 u61 61)⟩,⟨Z562,(R Z1473 u61 61),Z2342,Z3561⟩,⟨(R u82 Z910 82),Z1746,(R (R Z2615 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨Z159,Z4032,Z159,Z159⟩,Z1167,(R Z2086 u33 33),(R Z2960 u123 123)⟩,⟨⟨(R u1 Z420 1),Z4165,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1319 82),Z2253,(R u127 Z3255 127)⟩,⟨(R u79 Z646 79),Z1504,Z2370,Z3617⟩,⟨Z960,Z1824,Z2655,Z3866⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4059,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1200,(R u34 Z2122 34),Z2997⟩,⟨Z460,Z1381,Z2272,Z3325⟩,⟨Z678,Z1535,(R u127 Z2411 127),Z3704⟩,⟨(R u82 Z1000 82),(R (R (R Z1901 u97 97) u103 103) u117 117),(R Z2697 u114 114),Z3902⟩⟩,⟨⟨⟨Z289,Z4115,Z289,Z289⟩,Z1227,Z2172,(R u92 Z3112 92)⟩,⟨Z528,(R u92 Z1439 92),Z2321,Z3451⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u63 Z1566 63),Z2463,Z3762⟩,⟨(R (R Z1071 u81 81) u117 117),(R u39 Z1959 39),Z2878,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3959,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1126,Z2053,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z383,(R (R Z4153 u53 53) u117 117),Z383,Z383⟩,Z1274,Z2229,Z3220⟩,⟨(R Z590 u28 28),Z1490,Z2349,Z3575⟩,⟨Z924,Z1780,Z2623,Z3833⟩⟩,⟨⟨⟨Z173,Z4039,Z173,Z173⟩,(R (R Z1180 u95 95) u119 119),Z2093,Z2965⟩,⟨(R u1 Z426 1),(R u92 (R u82 Z1328 82) 92),Z2257,(R u63 Z3267 63)⟩,⟨Z651,Z1512,Z2376,Z3632⟩,⟨(R Z964 u81 81),(R u98 Z1829 98),Z2667,Z3876⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4063,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1212,(R u34 Z2137 34),Z3010⟩,⟨Z486,(R u92 Z1424 92),Z2276,Z3335⟩,⟨(R Z718 u80 80),Z1540,(R u127 (R u79 Z2424 79) 127),Z3719⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u34 Z1916 34),Z2768,Z3909⟩⟩,⟨⟨⟨Z300,Z4121,Z300,Z300⟩,Z1234,(R Z2193 u59 59),(R u127 Z3151 127)⟩,⟨(R u79 Z544 79),(R u92 Z1443 92),Z2326,Z3491⟩,⟨Z789,Z1620,(R (R Z2484 u80 80) u128 128),Z3771⟩,⟨Z1076,(R (R u39 Z1983 39) u55 55),(R Z2884 u55 55),(R (R Z3935 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4019,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1141,Z2057,Z2946⟩,⟨⟨(R Z400 u80 80),Z4157,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1285 u81 81),Z2233,(R Z3224 u128 128)⟩,⟨(R u92 Z611 92),(R Z1495 u95 95),Z2358,Z3591⟩,⟨Z936,(R (R Z1795 u97 97) u103 103),(R (R Z2642 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4045 u53 53) u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1186,Z2106,Z2971⟩,⟨(R u65 Z441 65),Z1341,Z2262,(R u63 Z3271 63)⟩,⟨(R u79 Z657 79),Z1525,Z2380,Z3641⟩,⟨Z970,(R u98 Z1839 98),Z2678,Z3883⟩⟩,⟨⟨⟨Z244,Z4070,Z244,Z244⟩,Z1216,(R u98 Z2152 98),(R Z3017 u114 114)⟩,⟨(R Z509 u66 66),(R u92 Z1428 92),Z2298,Z3357⟩,⟨Z722,Z1546,Z2448,Z3735⟩,⟨Z1025,(R u98 Z1936 98),Z2794,Z3915⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4127,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1242,Z2205,(R u127 Z3163 127)⟩,⟨Z548,Z1447,Z2331,Z3498⟩,⟨Z793,(R Z1631 u28 28),Z2488,Z3787⟩,⟨(R u18 Z1087 18),(R u39 Z2014 39),Z2904,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3950,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),(R u39 Z2021 39),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z332,Z4132,Z332,Z332⟩,(R Z1259 u17 17),(R Z2221 u123 123),Z3197⟩,⟨(R u79 Z556 79),(R Z1469 u61 61),Z2337,Z3543⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1736 98),Z2594,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4029 u53 53) u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1156,Z2065,Z2957⟩,⟨⟨(R Z405 u80 80),Z4162,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u18 Z1306 18),Z2242,(R u63 Z3236 63)⟩,⟨Z637,Z1501,Z2367,Z3614⟩,⟨Z949,(R u34 Z1812 34),Z2647,Z3860⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4054,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1192,(R Z2115 u97 97),Z2992⟩,⟨(R u65 Z450 65),(R u92 Z1369 92),Z2269,Z3318⟩,⟨Z664,Z1532,(R u63 Z2394 63),Z3684⟩,⟨(R u82 Z997 82),(R (R Z1877 u33 33) u53 53),Z2690,Z3896⟩⟩,⟨⟨⟨Z281,Z4077,Z281,Z281⟩,Z1224,(R u98 Z2161 98),(R (R Z3094 u28 28) u59 59)⟩,⟨Z520,(R u92 Z1436 92),Z2308,Z3432⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u63 Z1557 63),Z2459,Z3759⟩,⟨Z1057,(R u98 Z1948 98),(R (R Z2802 u114 114) u117 117),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3956 u53 53) u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z2031,Z2922⟩,⟨⟨(R Z349 u103 103),Z4138,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1267,Z2226,Z3209⟩,⟨Z565,Z1479,Z2343,Z3564⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1751 39),(R (R Z2616 u55 55) u59 59),Z3829⟩⟩,⟨⟨⟨Z160,Z4033,Z160,Z160⟩,(R Z1176 u95 95),(R Z2088 u33 33),(R Z2961 u123 123)⟩,⟨⟨(R u1 Z421 1),Z4166,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1322 82),Z2254,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u79 Z647 79),Z1506,Z2371,Z3618⟩,⟨Z961,(R u98 Z1826 98),Z2656,Z3873⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4060 u53 53) u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1202,(R u34 Z2125 34),Z2998⟩,⟨Z471,(R (R Z1393 u95 95) u123 123),Z2273,Z3327⟩,⟨Z690,Z1536,(R u127 Z2414 127),Z3706⟩,⟨(R u92 (R u82 Z1007 82) 92),Z1905,(R Z2699 u114 114),Z3903⟩⟩,⟨⟨⟨Z293,Z4118,Z293,Z293⟩,Z1228,Z2174,(R u92 Z3113 92)⟩,⟨Z532,(R u92 Z1440 92),Z2323,Z3452⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u63 Z1568 63),Z2466,Z3763⟩,⟨(R (R Z1072 u81 81) u117 117),(R u39 Z1962 39),(R Z2880 u55 55),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3960,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2054,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z386,Z4154,Z386,Z386⟩,Z1277,Z2230,Z3221⟩,⟨Z593,Z1492,Z2354,Z3578⟩,⟨Z926,Z1792,Z2630,Z3835⟩⟩,⟨⟨⟨Z184,Z4040,Z184,Z184⟩,(R (R Z1181 u95 95) u119 119),Z2094,Z2966⟩,⟨(R u65 Z434 65),(R u92 (R u82 Z1329 82) 92),Z2258,(R u63 Z3268 63)⟩,⟨Z652,Z1513,Z2377,Z3635⟩,⟨(R Z966 u81 81),(R u98 Z1836 98),(R Z2670 u50 50),Z3880⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1213,(R u98 Z2145 98),(R Z3013 u114 114)⟩,⟨Z491,(R u92 Z1425 92),Z2281,Z3337⟩,⟨(R Z719 u80 80),Z1541,(R u127 (R u79 Z2427 79) 127),Z3722⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u34 Z1917 34),(R (R Z2775 u50 50) u53 53),Z3912⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4122,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1235,(R Z2195 u59 59),(R u127 Z3153 127)⟩,⟨(R u79 Z545 79),(R u92 Z1444 92),Z2328,Z3493⟩,⟨Z790,(R Z1628 u28 28),(R (R Z2485 u80 80) u128 128),Z3773⟩,⟨(R u18 Z1081 18),(R (R u39 Z1984 39) u55 55),Z2897,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1151 u55 55),(R Z2058 u103 103),Z2947⟩,⟨⟨(R Z401 u80 80),(R (R Z4158 u53 53) u117 117),(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1286 u81 81),Z2235,(R Z3225 u128 128)⟩,⟨(R Z613 u80 80),(R Z1496 u95 95),Z2359,Z3595⟩,⟨Z937,Z1799,(R Z2643 u119 119),Z3848⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4046,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1187,Z2109,Z2977⟩,⟨(R u65 Z443 65),(R (R Z1363 u28 28) u59 59),Z2265,(R u63 Z3272 63)⟩,⟨(R u79 Z658 79),Z1527,Z2382,Z3654⟩,⟨(R u18 Z971 18),(R u98 Z1840 98),Z2679,Z3884⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4073,(R Z268 u2 2),(R Z268 u2 2)⟩,Z1217,(R u98 Z2154 98),Z3071⟩,⟨(R Z510 u66 66),(R u92 Z1429 92),(R Z2299 u61 61),Z3375⟩,⟨(R Z723 u80 80),Z1547,Z2450,Z3739⟩,⟨Z1037,(R u98 Z1937 98),Z2795,Z3916⟩⟩,⟨⟨⟨(R u39 Z319 39),(R (R Z4128 u53 53) u117 117),(R u39 Z319 39),(R u39 Z319 39)⟩,Z1247,Z2211,(R u127 Z3166 127)⟩,⟨(R u79 Z550 79),Z1452,Z2332,Z3506⟩,⟨Z794,(R u92 Z1643 92),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3789⟩,⟨(R u18 Z1094 18),(R u39 Z2016 39),(R (R Z2906 u119 119) u128 128),Z3943⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
