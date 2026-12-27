import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2456284 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 126453501706256) (lf 141838208024582) (lf 141838208024582)) (lf 127005875298439) (lf 127008023044231) (lf 132506789404841)) (node (node (lf 1140973579) (lf 119860592590926) (lf 1140973579) (lf 1140973579)) (lf 62126769446953) (lf 114912858300615) (lf 1675403390463148084)) (node (lf 117110136348821) (lf 11437260579116744491030) (lf 1089990970819895442) (lf 3473695)) (node (lf 8117414157133615939732) (lf 846779546229620890) (lf 53332555767837) (lf 3178845))) (node (node (node (lf 10134610055) (lf 131951596797976) (lf 10134610055) (lf 10134610055)) (lf 11879653513) (lf 1908937) (lf 15906726091)) (node (node (lf 44533509398543) (lf 126458467762266) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607913) (lf 62128917192783) (lf 16712114361)) (node (lf 100615582834835) (lf 31339772715033) (lf 47834326425623) (lf 3162419)) (node (lf 4362346525) (lf 864795044787683500) (lf 6510338127) (lf 3506535))) (node (node (node (lf 1138699) (lf 105565330604086) (lf 1138699) (lf 1138699)) (lf 1053944578930204810) (lf 120410416439435) (lf 131957302050988)) (node (node (lf 1204243) (lf 136355146301546) (lf 1204243) (lf 1204243)) (lf 102816485367955) (lf 132505178595473) (lf 8658034753)) (node (lf 10330428900450345598984) (lf 136902151184567) (lf 16711868617) (lf 3506497)) (node (lf 53330676293649) (lf 96718788228421268019740704) (lf 123709823778976) (lf 3359091))) (node (node (node (lf 13624500363) (lf 128655343566906) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 14832771277) (lf 132506722107568)) (node (lf 14161240211) (lf 12685058227) (lf 63228026200147) (lf 3547567)) (node (lf 6107389979) (lf 1531963) (lf 12765570287955625001034) (lf 3457359)) (node (lf 1417385) (lf 1630279) (lf 128108608413863) (lf 3359103)))) (node (node (node (node (lf 9799024774) (lf 136349106503696) (lf 9799024774) (lf 9799024774)) (lf 3825541159) (lf 1646665) (lf 136905372803241)) (node (node (lf 5301723143) (lf 131955220676686) (lf 5301723143) (lf 5301723143)) (lf 11879686289) (lf 936862535504150670) (lf 134706483601589)) (node (lf 1677910035) (lf 100617327796375) (lf 7852433491) (lf 3195173)) (node (lf 2214813719) (lf 35738222026781) (lf 123709890978005) (lf 3375457))) (node (node (node (lf 13355901063) (lf 102265050841116) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123400) (lf 50033081294923) (lf 15772442795)) (node (node (lf 82209907429036952849072136) (lf 1785946) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1466419) (lf 62128917192777) (lf 1990875)) (node (lf 118209782161559) (lf 66524816023605) (lf 12617996332616565440534) (lf 3359031)) (node (lf 6509830169) (lf 4362592315) (lf 778331) (lf 3359083))) (node (node (node (lf 2885902347) (lf 123157516910646) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 1053962173398212746) (lf 62129722695729)) (node (node (lf 1812127763) (lf 1966192) (lf 1812127763) (lf 1812127763)) (lf 133602945163411) (lf 132506252353737) (lf 3162371)) (node (lf 12416458905) (lf 106115288703129) (lf 15101239449) (lf 3195205)) (node (lf 106113677893777) (lf 106115288670369) (lf 194621209362531) (lf 3277173))) (node (node (node (lf 86321394720907) (lf 1523770) (lf 86321394720907) (lf 86321394720907)) (lf 11879637135) (lf 14832738445) (lf 1666395641519816786)) (node (lf 15944596496403) (lf 12416622741) (lf 63228026183699) (lf 3457297)) (node (lf 102814874558603) (lf 32439015923739) (lf 14832853195) (lf 3342675)) (node (lf 1368103) (lf 47834057990151) (lf 127558852591782) (lf 3473791)))) (node (node (node (node (lf 1543626759) (lf 102264782405656) (lf 1543626759) (lf 1543626759)) (lf 3288670217) (lf 5436416009) (lf 1117024664621220008)) (node (node (lf 9731956871) (lf 119861129461846) (lf 9731956871) (lf 9731956871)) (lf 16174686377) (lf 113813011087502) (lf 136355885252788)) (node (lf 47830433718279) (lf 828762948696850582) (lf 7852433429) (lf 3326245)) (node (lf 10551960966120767406094) (lf 11658617006051033448476) (lf 121510733389981) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 119857237147676) (lf 22541666230281) (lf 22541666230281)) (lf 1342104577746755594) (lf 58829174300683) (lf 1941613)) (node (node (lf 114910844559501) (lf 133055940280416) (lf 114910844559501) (lf 114910844559501)) (lf 63225610002451) (lf 123709085573325) (lf 1794235)) (node (lf 963853893275631750) (lf 66524816023577) (lf 118211661586583) (lf 3522871)) (node (lf 18143888220177) (lf 516155) (lf 1843297) (lf 3244397))) (node (node (node (lf 10403029131) (lf 136351656640566) (lf 10403029131) (lf 10403029131)) (lf 12684992683) (lf 7315497035) (lf 13577380161131920359472)) (node (lf 10134659219) (lf 3825639475) (lf 8265082710607389065360) (lf 3260675)) (node (lf 1946378251) (lf 136902151184553) (lf 16711950489) (lf 3342661)) (node (lf 123705863905425) (lf 106115489988768) (lf 16242229475) (lf 3375481))) (node (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 96768433111182) (lf 44535523139655) (lf 16443662563)) (node (lf 86321931657363) (lf 16443154581) (lf 133605092925651) (lf 3424537)) (node (lf 981870491076804746) (lf 11584834533905444192282) (lf 14698504347) (lf 3473751)) (node (lf 12282306727) (lf 12027736546106405347334) (lf 62129454243881) (lf 85771570872336)))) (node (node (node (node (lf 4764917767) (lf 119856968712216) (lf 4764917767) (lf 4764917767)) (lf 12416524455) (lf 15638012103) (lf 1630362445917470762)) (node (node (lf 13892706439) (lf 131955757547606) (lf 13892706439) (lf 13892706439)) (lf 106114751766673) (lf 44535523155985) (lf 13872528070710125199416)) (node (lf 3691175943) (lf 35737953558581) (lf 2007253) (lf 3162411)) (node (lf 10551960982613441822734) (lf 103916399665309) (lf 1008927827197329564) (lf 3359079))) (node (node (node (lf 92919001391241) (lf 131951865233436) (lf 92919001391241) (lf 92919001391241)) (lf 15772000427) (lf 129206509478091) (lf 1639371844329504812)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11289920815357093109778) (lf 132505178595529) (lf 778303)) (node (lf 1253401) (lf 101717107974297) (lf 14430150809) (lf 3522875)) (node (lf 53328528777233) (lf 35738222010401) (lf 12987084341976450596896) (lf 3457393))) (node (node (node (lf 11476787339) (lf 117660227125306) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 14027432139) (lf 132506990739664)) (node (lf 10403111059) (lf 7852204085) (lf 8855446076609772716176) (lf 3350935)) (node (lf 3959644179) (lf 9150449853405433594008) (lf 1117010369560772760) (lf 3342663)) (node (lf 1008894837687255184) (lf 1679561) (lf 1612345848116297766) (lf 3539321))) (node (node (node (lf 774704907479523466) (lf 133053792796736) (lf 774704907479523466) (lf 774704907479523466)) (lf 1450033) (lf 12322848423588720623686) (lf 1099011914909499570)) (node (lf 117108525670547) (lf 31339772796951) (lf 133605092909203) (lf 3391773)) (node (lf 85835946946058649289785356) (lf 12685107355) (lf 53332555817037) (lf 3391835)) (node (lf 127005875314855) (lf 127008023060679) (lf 13282196222757367775272) (lf 113259361976336))))) (node (node (node (node (node (lf 1138823) (lf 128652524994576) (lf 1138823) (lf 1138823)) (lf 1035927981128999046) (lf 963883583378350214) (lf 136904835915977)) (node (node (lf 1140973575) (lf 123159127523406) (lf 1140973575) (lf 1140973575)) (lf 62126769446929) (lf 114912858267791) (lf 1675405039931916340)) (node (lf 954862087250813074) (lf 101717107957927) (lf 1089990970954113170) (lf 3490079)) (node (lf 8117414157133615939724) (lf 1548349) (lf 53332555702301) (lf 3244381))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 1646729) (lf 15906726059)) (node (node (lf 44531361882121) (lf 128657491050586) (lf 44531361882121) (lf 44531361882121)) (lf 132503030800529) (lf 53331750412305) (lf 16712016057)) (node (lf 118207768879251) (lf 66524279136297) (lf 1540282755446358086) (lf 3277107)) (node (lf 6509830173) (lf 864795044787683484) (lf 794719) (lf 3539303))) (node (node (node (lf 1812062219) (lf 113261912113206) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 129206509461643) (lf 130307833036972)) (node (node (lf 1812111379) (lf 1917034) (lf 1812111379) (lf 1812111379)) (lf 133602810945683) (lf 132506252353741) (lf 8657969249)) (node (lf 10805780631) (lf 101717107875993) (lf 14430052505) (lf 3522881)) (node (lf 88521223381137) (lf 106115557171377) (lf 1859683) (lf 3391859))) (node (node (node (lf 7453250302387237781643) (lf 131953878499386) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8707709976289488486540) (lf 15906513101) (lf 1085497268139327664)) (node (lf 14161436819) (lf 12148170901) (lf 63228026216531) (lf 3383707)) (node (lf 85232590957988797898440714) (lf 33539064487979) (lf 12765570287955625000986) (lf 3490127)) (node (lf 1482921) (lf 47834058006599) (lf 127558852821190) (lf 3383707)))) (node (node (node (node (lf 1105927) (lf 1179664) (lf 1105927) (lf 1105927)) (lf 2751782921) (lf 5436416071) (lf 132506789159081)) (node (node (lf 9961593089371192508422) (lf 133054732320846) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 16174686381) (lf 936862535504150670) (lf 136905641074869)) (node (lf 1677910023) (lf 828762948696850582) (lf 5704933397) (lf 3227941)) (node (lf 2214813711) (lf 33539064504349) (lf 123709890977997) (lf 3440993))) (node (node (node (lf 13356032135) (lf 105563585773596) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 58829979623499) (lf 129207851638955)) (node (node (lf 97316511015049) (lf 126458870415456) (lf 97316511015049) (lf 97316511015049)) (lf 32439284441139) (lf 53331750363153) (lf 1990843)) (node (lf 118209782145171) (lf 66524279119897) (lf 14430134471) (lf 3408183)) (node (lf 4362346513) (lf 4362592311) (lf 6376054863) (lf 3391851))) (node (node (node (lf 5033385995) (lf 126456051843126) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 1679437) (lf 62129454063665)) (node (node (lf 5570224147) (lf 136355683172466) (lf 5570224147) (lf 5570224147)) (lf 1089971177462849682) (lf 123709085524113) (lf 3187075)) (node (lf 6789122479188201341064) (lf 136902151184565) (lf 16711852185) (lf 3227973)) (node (lf 123705863938193) (lf 869298094524989600) (lf 194621209395299) (lf 3309941))) (node (node (node (lf 112709673787531) (lf 113262583201856) (lf 112709673787531) (lf 112709673787531)) (lf 11476983951) (lf 15906480269) (lf 1666395641519816754)) (node (lf 29139004497941) (lf 16443187381) (lf 12470404365078758055954) (lf 3178773)) (node (lf 120407060603019) (lf 11584834534455804051498) (lf 121510733373595) (lf 3359063)) (node (lf 56628540153895) (lf 56630151012359) (lf 127008761233574) (lf 3506559)))) (node (node (node (node (lf 2617368583) (lf 105563317338136) (lf 2617368583) (lf 2617368583)) (lf 7046832169) (lf 7047028745) (lf 1925227)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 12953460881) (lf 1712209) (lf 2039929)) (node (lf 47832447000599) (lf 101167352037526) (lf 1745107) (lf 3162407)) (node (lf 10551960982613844508694) (lf 106115557187765) (lf 123709890928797) (lf 3162467))) (node (node (node (lf 40133852274697) (lf 123155772080156) (lf 40133852274697) (lf 40133852274697)) (lf 1342130966025822218) (lf 12175256455500821782538) (lf 62129722712141)) (node (node (lf 114910844690577) (lf 136354475212896) (lf 114910844690577) (lf 114910844690577)) (lf 63225878437907) (lf 132505178595533) (lf 133056612221114)) (node (lf 963870386017198226) (lf 66524279021593) (lf 118211594469526) (lf 3211577)) (node (lf 35736342732825) (lf 516151) (lf 12987084341976450695248) (lf 3342701))) (node (node (node (lf 11476770955) (lf 1490998) (lf 11476770955) (lf 11476770955)) (lf 11611234445) (lf 6241787981) (lf 132507057856721)) (node (lf 10403094675) (lf 4094074931) (lf 8855378520966094717072) (lf 3285391)) (node (lf 3959660571) (lf 136902151184537) (lf 16711753881) (lf 3162439)) (node (lf 123708011454617) (lf 106115221553312) (lf 16242262243) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 11812552846) (lf 44535523139599) (lf 16443662515)) (node (lf 99516071190675) (lf 9002857885867424759956) (lf 118211795902611) (lf 3490073)) (node (lf 981886983751221386) (lf 103916399648939) (lf 990912328639266970) (lf 3490135)) (node (lf 11342766215) (lf 118211393167559) (lf 66527500755017) (lf 100065222246416)))) (node (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 11342766217) (lf 13490512009) (lf 1630362445917274154)) (node (node (lf 927820697673220230) (lf 136353804124246) (lf 927820697673220230) (lf 927820697673220230)) (lf 132504104607917) (lf 53331750412361) (lf 1693423836756607032)) (node (lf 5838659591) (lf 35737953558569) (lf 1745045) (lf 3244331)) (node (lf 1318945) (lf 103916399599773) (lf 1008927827197264028) (lf 3408231))) (node (node (node (lf 110511187435657) (lf 136349911810076) (lf 110511187435657) (lf 110511187435657)) (lf 12550758539) (lf 113813212455051) (lf 132507057873101)) (node (node (lf 7674638256168252850316) (lf 136354877866086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102816619602099) (lf 114912858284177) (lf 210015311609918)) (node (lf 84626873552489231146975240) (lf 136901614297269) (lf 15101255881) (lf 3277117)) (node (lf 53330676293661) (lf 96716463925156082222497824) (lf 15101305041) (lf 3482023))) (node (node (node (lf 13624270987) (lf 119859250413626) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 14832738507) (lf 132506990739632)) (node (lf 12013723795) (lf 4094074901) (lf 1728595) (lf 3449251)) (node (lf 6107127827) (lf 9150418326558640242840) (lf 1794139) (lf 3342667)) (node (lf 1008911880453062808) (lf 1745097) (lf 1612345848116068390) (lf 3187075))) (node (node (node (lf 918828891648401546) (lf 136352327729216) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416605713) (lf 12322848423588720623630) (lf 2007157)) (node (lf 117110136283283) (lf 11437260579666835947558) (lf 1089990970954121427) (lf 3359007)) (node (lf 103914654638221) (lf 12550824107) (lf 53332555816989) (lf 3440987)) (node (lf 12282290311) (lf 127008023109831) (lf 13282196226605859799080) (lf 117657408552976))))) (node (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 1035941177416278150) (lf 136904835915945)) (node (node (lf 5301739535) (lf 126457662455886) (lf 5301739535) (lf 5301739535)) (lf 11216124826914660876304) (lf 113813078204559) (lf 136905641320661)) (node (lf 954862087519273109) (lf 101717107957911) (lf 1744981) (lf 3522847)) (node (lf 8117414155484147122316) (lf 35738222026805) (lf 12839352759550854397980) (lf 3342685))) (node (node (node (lf 13355835527) (lf 1245208) (lf 13355835527) (lf 13355835527)) (lf 15637881001) (lf 15638012041) (lf 130307900137643)) (node (node (lf 82208726765350394861289480) (lf 131956025983066) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132504104607889) (lf 62127843434513) (lf 136905574121656)) (node (lf 100615582834823) (lf 66524279136281) (lf 1540282755446358038) (lf 3309875)) (node (lf 2214797329) (lf 864795044787617948) (lf 6376087639) (lf 3211625))) (node (node (node (lf 2885804043) (lf 117659958689846) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 1053955576194228362) (lf 131957301805228)) (node (node (lf 3422724115) (lf 133057014022256) (lf 3422724115) (lf 3422724115)) (lf 102816619585683) (lf 123709085556881) (lf 8657969217)) (node (lf 10268893321) (lf 136901614297257) (lf 16711868569) (lf 3547567)) (node (lf 106113677893785) (lf 106115557171361) (lf 63229100089443) (lf 3424627))) (node (node (node (lf 15944059559947) (lf 133053390143546) (lf 15944059559947) (lf 15944059559947)) (lf 11879669927) (lf 14027432077) (lf 1990771)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 50033618214931) (lf 3391755)) (node (lf 102814874558611) (lf 33539064487963) (lf 12765570287955624935450) (lf 3162451)) (node (lf 1482925) (lf 56630687899719) (lf 127558852821158) (lf 3408255)))) (node (node (node (node (lf 1006706695) (lf 85772107743256) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 7047028807) (lf 1080992019110232232)) (node (node (lf 9731956875) (lf 136353267253326) (lf 9731956875) (lf 9731956875)) (lf 12953460905) (lf 114363102478478) (lf 136355885498580)) (node (lf 3691192343) (lf 101167352135846) (lf 7852499029) (lf 3260709)) (node (lf 1812127759) (lf 33539064438813) (lf 123709890977949) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 113260167282716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 58829979639883) (lf 15772246187)) (node (node (lf 114909770817679) (lf 128657893703776) (lf 114909770817679) (lf 114909770817679)) (lf 32439284424723) (lf 62127843385361) (lf 1925339)) (node (lf 118209782145159) (lf 35737953443865) (lf 14430134423) (lf 3424567)) (node (lf 6509830161) (lf 532543) (lf 778327) (lf 3457387))) (node (node (node (lf 80396297311661228071944203) (lf 128655075131446) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 7315365933) (lf 5436448843) (lf 13577380161132188991536)) (node (node (lf 3422773267) (lf 1982578) (lf 3422773267) (lf 3422773267)) (lf 1089973376486105234) (lf 132505178546321) (lf 3195139)) (node (lf 1269787) (lf 136901614280857) (lf 16711950537) (lf 3260741)) (node (lf 123708011454621) (lf 106115490054320) (lf 133606435250403) (lf 3342709))) (node (node (node (lf 112710479093899) (lf 117660629778496) (lf 112710479093899) (lf 112710479093899)) (lf 96768433111182) (lf 8707854109071898132620) (lf 1666395641519685682)) (node (lf 46731190542357) (lf 12685058197) (lf 12470512451469814947858) (lf 3277077)) (node (lf 120409073868947) (lf 11584834534455804051482) (lf 14832853147) (lf 3408215)) (node (lf 1324087979945549830) (lf 56630687883271) (lf 1908841) (lf 3539327)))) (node (node (node (node (lf 4764852231) (lf 113259898847256) (lf 4764852231) (lf 4764852231)) (lf 7046897705) (lf 14027399367) (lf 58830516477995)) (node (node (lf 13892722831) (lf 126458199326806) (lf 13892722831) (lf 13892722831)) (lf 16174817457) (lf 53331750412365) (lf 66528306077753)) (node (lf 3691175955) (lf 100617260679318) (lf 14832804051) (lf 3211559)) (node (lf 10551960982613844508686) (lf 106115557187757) (lf 123709890863261) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 126454307012636) (lf 84122371432583) (lf 84122371432583)) (lf 12550774955) (lf 12175328513094859710474) (lf 62129722712109)) (node (node (lf 6493974569610265067656) (lf 1835104) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11289668611578937106450) (lf 114912858316945) (lf 1056863)) (node (lf 963870386017198214) (lf 94300641436780481776877608) (lf 15101255893) (lf 3391803)) (node (lf 53328528777241) (lf 1581121) (lf 12987084341976450695200) (lf 3285391))) (node (node (node (lf 13624254603) (lf 105565599039546) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 7315529805) (lf 132507057856689)) (node (lf 12013707411) (lf 7852171315) (lf 8855446076609906966672) (lf 3293443)) (node (lf 6107144219) (lf 136901614182553) (lf 1117015867253227720) (lf 3211591)) (node (lf 123708011454609) (lf 869298094524989600) (lf 1892455) (lf 3449251))) (node (node (node (lf 112711552868493) (lf 128655746220096) (lf 112711552868493) (lf 112711552868493)) (lf 11812520078) (lf 44535523106831) (lf 16309313715)) (node (lf 117108257235091) (lf 1499191) (lf 133604958691475) (lf 3522841)) (node (lf 1286173) (lf 12685107379) (lf 1810525) (lf 3539287)) (node (lf 15503532199) (lf 127007486189767) (lf 66527500754985) (lf 102264245534736)))) (node (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (lf 15637749927) (lf 1712329) (lf 1630361895557480490)) (node (node (lf 1187857) (lf 1753174) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 62127843434569) (lf 1693423836756508728)) (node (lf 5838921751) (lf 35737953558553) (lf 14832803989) (lf 3309867)) (node (lf 2214830105) (lf 106115557138589) (lf 6510338139) (lf 3424615))) (node (node (node (lf 900812294115631238) (lf 1277980) (lf 900812294115631238) (lf 900812294115631238)) (lf 15772115115) (lf 120410282221707) (lf 132507057873069)) (node (node (lf 7674638256168252850312) (lf 1884262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 100617462112403) (lf 132506252353743) (lf 8658034801)) (node (lf 10330320810210796666888) (lf 106115288719529) (lf 16711950551) (lf 3350935)) (node (lf 53328528744465) (lf 96718788228421268288241696) (lf 15101304993) (lf 3506545))) (node (node (node (lf 11476885643) (lf 123157785346106) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 15906480331) (lf 1085497268139327664)) (node (lf 14161207443) (lf 7852236853) (lf 50033618231379) (lf 3482023)) (node (lf 3959644171) (lf 9150449853405433495704) (lf 51133398212635) (lf 3359055)) (node (lf 1008911880453030032) (lf 1745101) (lf 1612345298024710182) (lf 3219847))) (node (node (node (lf 918828892453732493) (lf 1572928) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446957) (lf 12322848423588720590862) (lf 66528306159701)) (node (lf 99516339658901) (lf 11437260579666835947542) (lf 981902380739747986) (lf 3408159)) (node (lf 6936696433977169445004) (lf 12550824091) (lf 51133398294557) (lf 3490139)) (node (lf 15503646887) (lf 118211393151111) (lf 136905372803303) (lf 119856431841296))))) (node (node (node (node (node (lf 1204363) (lf 133050571571216) (lf 1204363) (lf 1204363)) (lf 3288670247) (lf 1035945575462789254) (lf 136905372803273)) (node (node (lf 5301723147) (lf 128656685744206) (lf 5301723147) (lf 5301723147)) (lf 12953460909) (lf 114363102478534) (lf 136905641320629)) (node (lf 1237015) (lf 101717107859607) (lf 6241820755) (lf 3178789)) (node (lf 8117414157133615890572) (lf 35738222026797) (lf 12839366271999003951132) (lf 3318163))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (lf 15637749897) (lf 1663051) (lf 15772442827)) (node (node (lf 82209907429036952849072140) (lf 136354072559706) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8855301943827363070096) (lf 62128917192781) (lf 1990891)) (node (lf 118207768879239) (lf 35737953542169) (lf 1540282755446259734) (lf 3326259)) (node (lf 4362346521) (lf 851282596235411612) (lf 6376087631) (lf 3342697))) (node (node (node (lf 5033287691) (lf 119858981978166) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 1053962173263995018) (lf 1974385)) (node (node (lf 5570207763) (lf 136355548954736) (lf 5570207763) (lf 5570207763)) (lf 133603213631667) (lf 132505178579089) (lf 8657838145)) (node (lf 10805780629) (lf 136901614297241) (lf 16711950549) (lf 3178821)) (node (lf 123705863938201) (lf 106115557105825) (lf 194620672491619) (lf 3178869))) (node (node (node (lf 24740957921293) (lf 136351925076026) (lf 24740957921293) (lf 24740957921293)) (lf 11879669903) (lf 15906611405) (lf 64329148424243)) (node (lf 1220629) (lf 12685090997) (lf 63227757748243) (lf 3244303)) (node (lf 120407060603027) (lf 33539064422427) (lf 12765570287405265141786) (lf 3277139)) (node (lf 12081004712) (lf 56630687948871) (lf 1044962122311188646) (lf 3441023)))) (node (node (node (node (lf 2617319431) (lf 100065759117336) (lf 2617319431) (lf 2617319431)) (lf 3825606697) (lf 7047094345) (lf 1117020816129196200)) (node (node (lf 113809185431691) (lf 1687630) (lf 113809185431691) (lf 113809185431691)) (lf 11879653521) (lf 114363102445710) (lf 134706416484532)) (node (lf 5838675991) (lf 101167352135830) (lf 6241820693) (lf 3309861)) (node (lf 10551816850932691550222) (lf 35738221977629) (lf 121510733455517) (lf 3514795))) (node (node (node (lf 13745036271623) (lf 117658213859356) (lf 13745036271623) (lf 13745036271623)) (lf 58827831861259) (lf 50033081278475) (lf 1062978719843958954)) (node (node (lf 97317584773261) (lf 131956428636256) (lf 97317584773261) (lf 97317584773261)) (lf 63225878470707) (lf 62128917192721) (lf 1925307)) (node (lf 819738705199775878) (lf 66524816023593) (lf 14430036119) (lf 3506487)) (node (lf 6510092321) (lf 4228341815) (lf 778319) (lf 3178861))) (node (node (node (lf 9597722763) (lf 131953610063926) (lf 9597722763) (lf 9597722763)) (lf 11879686315) (lf 6241755211) (lf 13577380161132188794928)) (node (node (lf 5570256915) (lf 2031736) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 132506252353681) (lf 3227907)) (node (lf 1946378259) (lf 106115288604825) (lf 15101141145) (lf 3293509)) (node (lf 106113677861009) (lf 106115490054304) (lf 15705358563) (lf 3252619))) (node (node (node (lf 112711552835723) (lf 119859653066816) (lf 112711552835723) (lf 112711552835723)) (lf 11812552870) (lf 1695823) (lf 1666395090623021106)) (node (lf 10182981059645553156114) (lf 16443220149) (lf 120410953392339) (lf 3375385)) (node (lf 120409073868939) (lf 11584834534455803985946) (lf 14698569931) (lf 3424599)) (node (lf 1324114368224616454) (lf 12027664488512367419398) (lf 66528037642343) (lf 83572547584016)))) (node (node (node (node (lf 2617434119) (lf 117657945423896) (lf 2617434119) (lf 2617434119)) (lf 11879653543) (lf 1646791) (lf 1630362445917470794)) (node (node (lf 13892706443) (lf 128657222615126) (lf 13892706443) (lf 13892706443)) (lf 16174686353) (lf 62127843434573) (lf 1693423836756607080)) (node (lf 5838659603) (lf 1515577) (lf 1810645) (lf 3309863)) (node (lf 10551960982613844475918) (lf 106115557187741) (lf 1008927827197329612) (lf 3342691))) (node (node (node (lf 92919001325703) (lf 128653330300956) (lf 92919001325703) (lf 92919001325703)) (lf 11611234443) (lf 120410416455883) (lf 1639370194860736556)) (node (node (lf 7674566190327676371080) (lf 128658296356966) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11289920813158069854226) (lf 123709085573321) (lf 1056831)) (node (lf 963870385950048390) (lf 106115288719541) (lf 16711868629) (lf 3506491)) (node (lf 35736342732817) (lf 35738222010417) (lf 106390194929471084095471648) (lf 3375473))) (node (node (node (lf 10403045515) (lf 113262180548666) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 7315628109) (lf 132506789224625)) (node (lf 14161191059) (lf 4094107701) (lf 8855446076609906933904) (lf 3326211)) (node (lf 50031738724379) (lf 7084382990303170461848) (lf 1008923978503880856) (lf 3293511)) (node (lf 864779649611399312) (lf 178126521466952) (lf 1612345848116297798) (lf 3506553))) (node (node (node (lf 112711552966797) (lf 131954281152576) (lf 112711552966797) (lf 112711552966797)) (lf 11409866894) (lf 43435743043599) (lf 133605898215603)) (node (lf 99516339626131) (lf 31339772796967) (lf 120410953375891) (lf 3244315)) (node (lf 33537050976269) (lf 12685107371) (lf 53332555817045) (lf 3359067)) (node (lf 100616656707719) (lf 113812943986823) (lf 13282160193960348811304) (lf 105562780467216)))) (node (node (node (node (lf 13355786375) (lf 128653061865496) (lf 13355786375) (lf 13355786375)) (lf 12416589993) (lf 15638077641) (lf 15906726115)) (node (node (lf 44531361898505) (lf 123159932829786) (lf 44531361898505) (lf 44531361898505)) (lf 106114751733905) (lf 44535523123217) (lf 16712114409)) (node (lf 47832446984199) (lf 66524816023607) (lf 1761367) (lf 3211569)) (node (lf 2214830097) (lf 106115557073053) (lf 6510338135) (lf 3457383))) (node (node (node (lf 900812294652502150) (lf 102266795671606) (lf 900812294652502150) (lf 900812294652502150)) (lf 15771984011) (lf 129207314800843) (lf 132507057627309)) (node (node (lf 7674638256168252833928) (lf 131957099724906) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133602945179827) (lf 123709085573265) (lf 8658034785)) (node (lf 10330428900450345598996) (lf 106115288719513) (lf 15101255833) (lf 3375425)) (node (lf 53330676293657) (lf 96718788228421268288176160) (lf 15101206689) (lf 3539313))) (node (node (node (lf 13624369291) (lf 126456320278586) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 13758980237) (lf 132506990543024)) (node (lf 12013756563) (lf 12416622771) (lf 63227757764691) (lf 3514795)) (node (lf 6107127819) (lf 9150449853405299277976) (lf 50033349713947) (lf 3440975)) (node (lf 160532187676712) (lf 14228750536) (lf 128108608643239) (lf 3416479))) (node (node (node (lf 1171471) (lf 117661569302606) (lf 1171471) (lf 1171471)) (lf 35737416572945) (lf 12322848423038629232654) (lf 66528306159669)) (node (lf 117108525703317) (lf 11437260579666835849238) (lf 1089988771796639890) (lf 3440927)) (node (lf 8117288054694580748428) (lf 12550758555) (lf 51133398229021) (lf 3539291)) (node (lf 15503515783) (lf 127007486173319) (lf 132506789404873) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1232468c41d07bd 0x105424648d38926 0x1f8c3cc48d58922 0x1bee3f186fa8f33) (w 0x23660c988d78e7e 0x123246dc7e30e7d 0x1d0a46ec095096a 0x1b7c3a047438dc2)) (q (w 0x1f4a46fc7030782 0x58442e48e18faa 0x23962e685e291c7 0x1e2a2a1c54307bd) (w 0x16e43e988e78faa 0x168c2dc47d38d36 0x23ae2f7869691d3 0x23b6450816110bd))) (q (q (w 0x1aea477c6fb0f11 0x1f42371c6e30fc2 0x1f8c3c448f18fc6 0x23d63f187e091e7) (w 0x16e447bc6bb0f12 0x1d3c3c3870e91f3 0x1e7a47dc3d703be 0x23f62ee879f8dba)) (q (w 0x1aec47ac8f50fa1 0x1ca2475c8eb11ff 0xc5c18748f191e2 0x240e10e86109203) (w 0x123c482c45911a1 0x24261ec8446920f 0x12ee25a84bb07bd 0x1ec2485c6e10e09)))) (q (q (q (w 0x77c31b870b0f9e 0x1ec611e82768c6f 0x1aea486c1fb0625 0x1b843f6490f8fd6) (w 0x1c1638289118d76 0xc3a489c3e1091d 0xeac41f4915820e 0x5840ca49178752)) (q (w 0x241e48384909233 0x246e0d781ab0ffd 0x228248ec7890b71 0x1c8248fc89107f6) (w 0xadc38387218fb6 0xc7c17d492183be 0x10642f0860e9247 0x249e21d8486924b))) (q (q (w 0x196a175c2eb0d21 0x65a348c66108c6 0x24a61d981a9021a 0x2412495c5fd0cb5) (w 0x7f42f249058a26 0x24be1a481e6925b 0xefa498c3430295 0x1e3c3c649338752)) (q (w 0x16dc3a0c741126b 0x24e63dd8760926f 0x1d8a49dc2a107a5 0x1b6c39647638f1e) (w 0x64447785b68e5b 0x1f8c3bb493d8b46 0x1cd24a0c789127f 0x250e37e87358fbe))))) (q (q (q (q (w 0x5944a2c1690011 0x24de49b83be928f 0xf3c1e98257074d 0x252e25b83de9293) (w 0x252a4a6c3fb090d 0x1f9c35d494b8b16 0x244648887308fcf 0x150a497c34f125d)) (q (w 0x7f413745438a72 0x254625883de929f 0x21fa4a9c5ad1139 0x1ca24aac5af0b5a) (w 0x255e39f87298fc6 0xbfc4acc6df0e5d 0x1f543b7495b8e06 0x149c4afc6ff12bb))) (q (q (w 0x1dae3f1876a92c3 0xc024b1c72d0dfd 0x2566157870312b2 0x9ca4b2c95d0ebd) (w 0xa1c1e84967846e 0x25ae0fe831492d3 0x1c0a4b6c76b0f11 0xc7c45946df8dbe)) (q (w 0x79a381c84910e2 0x79a4b7c393051a 0x1b4c3914971850e 0x25c2369c70d0572) (w 0x1d1c1eb4971851a 0x25d61a781e692e7 0x1b660ef86d90e21 0x9ba388c741077d)))) (q (q (q (w 0xa541e64741847a 0x25e639a872a92ef 0x1d724bdc30106da 0x1f7c3bc475d8fc6) (w 0x158c4bfc76d12fb 0x63e4b1818e9303 0x260e45e85fd1191 0x23224c2c79d0bb5)) (q (w 0x23224c3c88f097a 0x1b1443d4989852a 0x24e4380498b8d7a 0x1b6e36d8984931b) (w 0x176c4c2c79f0ee1 0xa6c1e8498f8a4e 0x121c22d83de9323 0xb8418649938b82))) (q (q (w 0x265e4b08196932b 0x1d7a4c9c4b11325 0x26544b849998faa 0x16a4448499583fa) (w 0x7f42f4499b8b5a 0x267e0fe8276933b 0x123c246840700c2 0xe2441e49a1812e)) (q (w 0xefc46d87e09347 0x95413749a58d76 0x269e25e828b0cbe 0x65a4d4c5ef0bb5) (w 0x22b246fc3ad11be 0x55444f49ab8b8a 0x8ec13949ad9066 0x19724d8c097135f)))))) (q (q (q (q (q (w 0x183a32ec4b30c7e 0x26ce32f865b083e 0x26d617286730599 0x26de0f8828d04e9) (w 0x26e642f81531069 0x65a3f5c78f0fd5 0xb1418749bb8e0a 0x108433049bd8242)) (q (w 0x116426c49bf883a 0x27062478491083a 0x191236ec6dd0f71 0xf7426c464588c6) (w 0x1f8c3d447b987b6 0x270e1ff848e8f53 0xd661ae81e306b1 0xd760f081e506b5))) (q (q (w 0x111a3e2c7d50f89 0x123c24889c588b2 0x1f063f187c0938f 0x190a3f1c6310cb5) (w 0x198432d89c988c6 0xe9a4e6c2251397 0x124c24749cf85ce 0x274e3ed86c893a3)) (q (w 0x27560ef80010e0e 0x1f0a4ebc67d0d35 0x108c01e47c38fbe 0x27662138616807b) (w 0x24edc2a90615 0x101a364c6cb0d92 0xa424746cb882a 0xdac4bc830093bb)))) (q (q (q (w 0x23c434e4979855e 0x1b2c24649df85fe 0x93c12046cb8922 0x278e13b827513c3) (w 0x279618e831f1045 0x279e15083a70799 0xf7a4f4c1e103c6 0x1b8439c49eb8972)) (q (w 0x1ce6192869a8dc3 0x1a724f6c43f0921 0x63c17e49ef8bde 0x1eb20c7c325021a) (w 0x95c13947ad8f76 0x85c13949f184a2 0x27d6157836c93e7 0x1cac3d5c7df0f55))) (q (q (w 0x27de19e83cc8e57 0x1d924fcc5c50c39 0x252a3b2c7470fb6 0x1064114494b8b12) (w 0x1ad44f749fb8836 0x27be154830e8d6b 0xf7a4fec32510f5 0x27fe29983f30a6a)) (q (w 0x14cc202c4170809 0x27fc28983de9403 0x1f543ce4a038a76 0x281e1fd8490940b) (w 0x14ca504c58b07bd 0xf7a505c0270056 0xfcc2434a0d8a2e 0x28460f282a6941f))))) (q (q (q (q (w 0x196432f82230c1d 0x14d429d83de9427 0x285e1fe8532942b 0xf7a50cc4bd0cbd) (w 0x16245044a1b8a9a 0x21cc2e288749413 0x287e11f8276943b 0x2542510c7ad0c35)) (q (w 0x12f42434951896e 0xf4c17383d09447 0x44e98746944b 0xcc017874787ae) (w 0x4fc0a080ed01d2 0xab44ea40ed8362 0x13241ef42ab8556 0x274e1ee85588993))) (q (q (w 0x95c1e74a2787b2 0x10742e04a2987a6 0x27ee4fd84069457 0x100a516c6c710f9) (w 0x1c442da4a2f882e 0x16641ee859a8e23 0x166e25785b88b33 0x121a3dec78f0f79)) (q (w 0x1b4c0ef4a31887e 0x64c47785b48da7 0x16b408781929467 0x28de15e830e946b) (w 0x170251cc7df0df9 0x1a6a51dc1d5098a 0x16d247ac6bb11ea 0x25f43f24a3d91ee)))) (q (q (q (w 0x290635d8561147f 0xcce01883330281 0x290e214842f0e8d 0x54c51a894306dd) (w 0xbf44b18196948b 0x29262338642948f 0x292e30e83690cdd 0x7e00f841b007d)) (q (w 0x16e220dc5fd0cc1 0x64a526c52712da 0x1de2527c1610762 0x159452787799472) (w 0x13743a34a3982c2 0x15241ef4a5189ca 0x17b43304a538a9e 0xf0434e827914ab))) (q (q (w 0x151c50d4a578662 0x132626184c89437 0x296621681550ac9 0x198432c825b1491) (w 0x297647785b894b7 0x297e04284a3032a 0xec4530c1530325 0x28d4087896094c7)) (q (w 0x1fbc0cf880c94cb 0x29a61fd853294cf 0x12324f9c9f304ed 0x16d2535c05f00ae) (w 0x1d6a536c5631282 0x421a86d70e7a 0x1e363de878c886b 0x1aea3dec91105f9))))))) (q (q (q (q (q (q (w 0x1d843dd87e98fd2 0x1c140c9476188fe 0x29be4b182fc9223 0x16d2538c0851375) (w 0x65a3b7c76f11ce 0x64a473c52512be 0x25840c94a5d94ba 0x29ce1d9811d12c3)) (q (w 0x29d60fc86010bc9 0x1dca53bc49b0b71 0x149c3f5c6bb0fd6 0x1f963f286ba94f3) (w 0x29e23a8c75107ad 0x16ca53cc11d0766 0x1dca3f0c7e111e6 0x1b843f647738f1e))) (q (q (w 0x29ee35d837111e7 0x1ef2398c7450e61 0x121a53ec113064a 0xf3a53fc48d004a) (w 0x29fc2034a8183a6 0xa41894a83890e 0x25042db4a858056 0x2a2608e8192950f)) (q (w 0x1a043a787870f95 0x17bc2eb4a8b87ae 0x2a3e0fc85e4951b 0x1d2c1eb4a918c0a) (w 0x179401584028e97 0x17aa54ac5e31527 0x240c2f54a9787fe 0x10e454149038bc6)))) (q (q (q (w 0x2a6e1ef89511533 0x159254ec21d0c19 0x1d3c1eb4a9f82c2 0x2a86263865e8e9f) (w 0x175c2ee820d0bf5 0x1f863f086ba841b 0x1df23b2c76507ad 0x23cc35d477d8f1e)) (q (w 0x1dde46d877691e7 0xdb246dc11d05f9 0x26643ce48f391e6 0x23de47b85b68f3b) (w 0x158a4ccc3830799 0x170251fc6bb147e 0xf9c23c4aa38a2e 0x2a9e2fe8658954b))) (q (q (w 0x652554c1e90bb1 0x168c4944aab810a 0x1ce635f87389253 0x248a527c5a9149d) (w 0x1b0c2cd49238756 0x2a261d98a888b37 0x25ea1e1c3c31329 0xecc0c743af875e)) (q (w 0x25ee1d98a46831f 0x29122cfc59f1499 0x1b1c38849958762 0x29162d78a5e8e23) (w 0x2972523c5a314c9 0x16745364a4d8b46 0x264e1ec899294bb 0x293a48ec6c11239))))) (q (q (q (q (w 0x1b540004a5f834a 0x1b5e36b80008dab 0x2366c6cd0001 0x1b4400046cf8d9e) (w 0x136372804c8003 0x77a368c70703bd 0x1c2c0ef46e58e12 0x1c2638681de8e0f)) (q (w 0xf5a0efc70f03bd 0x1d341eb470b8e92 0x1aee3f686ba87af 0x13237cc7df0df1) (w 0x1f54378404d8fbe 0x1ba63dd86e88de3 0x1bd2379c78f0de5 0x1f6c3c946f58e8a))) (q (q (w 0x1c3e3ed87528e1b 0x1c62389c7db0e25 0x1f7436647198fb6 0x1b963ee86e48d9b) (w 0x1b3a385c7dd0e15 0x1f3c38346cf8f9e 0x1d163e7874a8e0f 0x1c22000c7b50001)) (q (w 0x1ed41eb47098f6a 0x1d263c3875687af 0x1d3a36ac7870da9 0x1cf4393474b8f0e) (w 0x1b5e39e86d68e4f 0x2a2239ec21d1249 0x16a451c474d8b5a 0x1d4e00189a08e9f)))) (q (q (q (w 0x29123abc19d1329 0x6a45234787835a 0x1e4e2d68a788f1f 0x79a3dac9850bad) (w 0xf8424347bb85e6 0x14a40c6847e8f9f 0x25f44ae89390ace 0x1f563f287e70fd2)) (q (w 0x19823edc42d1549 0x190c12d81e10c1e 0x297a3efca130fbb 0xef23dfc7bf1216) (w 0x25f43f247ed8712 0x26162168a40924b 0x23ea4cac4670cbd 0x1cfa2f9c5f30bea))) (q (q (w 0x1b5439249a18dc6 0x28e621b8a828e4b 0x1d324b2c96508fd 0x26340ca4a4182aa) (w 0x159a523c47f148b 0x16c2234a6592fe 0x190a536c48f090e 0x29e632c866104b6)) (q (w 0x65c08d81170dad 0xfa41f187469513 0x2ab61cf83d0954b 0x1702557c0dd09f9) (w 0x16542628ab18396 0x2ad64d083c09567 0x294255bc73f1265 0x12760438089093a)))))) (q (q (q (q (q (w 0x11ea55cc6d70ed1 0x291604284a5148a 0x291255dc1551469 0x17f452d4a45834a) (w 0x266618b899894b7 0x14ca55ec4370919 0xc5c1e74abf89f2 0x26864d083bc9583)) (q (w 0x16c0018407091d 0x642562c4471587 0xc5c1e64ac792be 0x2b2e01180089593) (w 0x239a48ac2a91229 0x17da566c10f034a 0x1dc22fbc6e50f4a 0x171429186170f5a))) (q (q (w 0x1e96271842d07ce 0x244e293807f1225 0x1a541e982790ca1 0x1edc3e8869d062e) (w 0xf4234ac7d10d2e 0xf4a567c29b072a 0x17f454a4ad18cae 0x60c069810295a7)) (q (w 0xf842994ad5830e 0x2b66012853295af 0x1f823b2c76509d9 0x1b643d947e18942) (w 0x2b760df83bc95b7 0xfe456fc5ff0bc5 0x2b8e04486d695c3 0x178a572c2a507a1)))) (q (q (q (w 0x105432c43f987f2 0xa943304ae78832 0x149c008847e95d3 0xb643404aeb87d2) (w 0x11e2576c6970d3a 0x1112577c453089e 0x7241e84af188ba 0x1d143c1858495e7)) (q (w 0x1d161ce81e68b0b 0x7243c1c2a507a5 0x2bde22f80b695eb 0x2be622b844f0c2d) (w 0x8a257dc6d90f4d 0x10642f242298072 0xb841654afd8bd6 0x2c0639f83c095ff))) (q (q (w 0x29e2581c4c90b81 0xf9c2914b058842 0x2c2608789ba960f 0x29e2585c5351605) (w 0xc32586c3d90bfe 0x263423d4b0f858e 0x16442c783de9623 0xc5c33d86a48b1f)) (q (w 0x1c1c38d82328b23 0x1c6e1a083cc8e0f 0xc5418982df0599 0x2c5630383de9627) (w 0x2c5e2a0853707bd 0xfe258cc6030bc5 0x105c54a43f98c06 0x152c1ef4b1b8bc6))))) (q (q (q (q (w 0xd4c1e945538aa6 0x145c23088d0963b 0x2c7e31d865891a3 0x8c24edc31713b5) (w 0x19a238cc6d10e32 0xc52590c7e70f8a 0x177c1894b23858a 0x25064a08564964b)) (q (w 0x1a8c5924b278b6a 0x2c1e2718b06964b 0x2c1a58fc4c9163d 0x124c32f47eb8fd6) (w 0x2cae20e8b0c9653 0x2d2596c10d0325 0xe541e640b580e2 0x1f3e21387ce965f))) (q (q (w 0x178a598c63b07bd 0x105c5414b3387f6 0x17142eb4b35890e 0xa14372871e966f) (w 0x148c00c83f0850b 0x16424640198a4a 0x2ce60958a688e3f 0x1d5207ac0f501c9)) (q (w 0xa0436c470b8e16 0x7ac2ec475584fa 0x4740cb4b3b8bea 0x24861688920967b) (w 0xf3a59fc3e10bad 0x116c5064b418682 0x2d162f685e89687 0x25345a3c45d0cb1)))) (q (q (q (w 0x121a5a4c4b30bfa 0x12cc4f54b4b8872 0x12e43038a7893d7 0x12e45074b4d87be) (w 0x2a661ec8a98941f 0x2d3e1ec83dd0aa9 0x29b25a8c11d149d 0x11743ee43f387e6)) (q (w 0x2d4e12f83d08fbb 0x29e25aac29b0cbe 0xe0c1ea4b47968e 0x1f763ee8a1287ab) (w 0x29e25abc4270921 0x1aa43538a6d0832 0x1a725acc4b907b2 0x1d2c3e548ff91fe))) (q (q (w 0x14cc24285728f97 0x2d761008a9696b7 0x2d7e10083ff0bd1 0x29a25b0c5130a01) (w 0x240a5b1c0e101b2 0x2c625b2c5e30842 0x192c1e04b1987ea 0x238439f85b90d3a)) (q (w 0x243c3f386e3126a 0x1e363c686508c97 0x123a5b3c4af0b36 0x138c2924b6987ee) (w 0x2db6271852296d7 0x239e08784e311cd 0x2dbe2b0897f0a51 0x1d425b8c41714d9)))))))) (q (q (q (q (q (q (q (w 0x25ea393c2b50e4e 0x1b841b74b73821a 0xf7c233865896eb 0xebe15783ae96ef) (w 0x286a5bcc5fd0bc5 0x13c03c4b7b8962 0x1a3e28c868e80f3 0xbbc3524b7d8d4a)) (q (w 0x117e22f807a96ff 0x21425c0c3750619 0x12d42234b838662 0x144c4834b858922) (w 0x12325c3ca1707fa 0x57436b4b89812e 0x164c1ef4b8b82b2 0xc9c1de4b8d8b2a))) (q (q (w 0x10e446e4327870a 0x1b8c1c48ab6971f 0x2e4622e848a956f 0x9d25c9c57b14b9) (w 0xa5c1394b958122 0x5844a085b2972f 0x250614582728b67 0x13f25ccc0970921)) (q (w 0x80c13b4b9b8a26 0x26025cfc9f3173b 0x10d24c0cb6d09c6 0xac13b4435808e) (w 0x2e8e120826e9743 0x286a4cbc10f132d 0x9d258fc547163e 0x188c32f4ba5852e)))) (q (q (q (w 0x2abe2898aae974f 0x25961f38965160d 0x29962718a65160d 0x2c1e2b3897f0a45) (w 0x17023e5c7cb15d9 0xd3c1e94aed897e 0xf3a5d5c29f1753 0x2ab25d6c39d0692)) (q (w 0x5940c04baf8532 0x2ece1ce83ce9763 0x2ed61d686c7121d 0x2dc05d8221003d) (w 0x2ede1cf8744803f 0x61a5d8c0f71761 0x80a069c18301a6 0x7d41374bb9843a))) (q (q (w 0x2ef61c981e69777 0x97403d4bbf872a 0x65212ec17f0302 0xf7a5e0c1550b52) (w 0x25c0044bc387ea 0x1c0c2a2881a978b 0x7a413b4bc7863a 0xff404984889793)) (q (w 0x4ac09680088913 0x2f3658287dc9797 0x25c5e7c0990011 0x2f4e17282ca97a3) (w 0x2f562f586ad0ba5 0x17ac2f681e913bd 0x168c45a49df8bc6 0x78414589b297af))))) (q (q (q (q (w 0x2f6e32b827297b3 0x225eec0211789 0x27142474bdf81b6 0x2416482848e938b) (w 0xc4a5f0c4f71401 0x2f1c4244be383fa 0x2f962898a16978f 0x14ca5f3c3fb0bd5)) (q (w 0x1c2c1f74be996c2 0x2fae23084d88e17 0x29a25f6c2af05f5 0x24161fd8a07120a) (w 0x2fbe289852b120d 0x17a25f8c43b0919 0x942024bf387f6 0x942f544058a66))) (q (q (w 0x10642474bf58046 0x17925fbc4b914f2 0x124c52a4bf98bfa 0x2cc64df8b3094ab) (w 0x101a5fdc45b088d 0x98c0f34bfd8832 0x2ffe20b840684c7 0x3006032806713a9)) (q (w 0x1942601c6070cb1 0x4742924c05894a 0x21c40d687f6980f 0x215c0a9882c9813) (w 0x218c0a988389817 0x303e36288c8981b 0x1d7a608c4a108f5 0x154443346db8db6)))) (q (q (q (w 0x1c723afc81110ba 0x902118c2310daa 0x30561378c1384a2 0x9cc13780571595) (w 0x305e1d988529597 0xec441f4c19867e 0x1aac1654c1b8766 0x8ec0044c1d8702)) (q (w 0x9bc1818380983f 0x308e1d6887c9843 0xddc1374c199832 0x309e57e8402984b) (w 0x9ba614c5cd0bd5 0x2972615c21f0432 0x278a616c6b709c6 0x2222617c2770472))) (q (q (w 0x20f2618c4a3095e 0x7ec13b4c338af6 0x30de31e89b2986b 0x183a5c9c6b71725) (w 0x13243304c398842 0x30f624185329877 0x30fe42e857b1051 0x11e2620c2190405)) (q (w 0xbc4ea4c43885a 0x17042328186988b 0x7ec18a4c478b2a 0xd2c1a881e69893) (w 0x313622e8a149897 0x22f2619cc331151 0x2fa2627c67f0be6 0xf9c4214be98d56)))))) (q (q (q (q (q (w 0xe0406d8c1c98a3 0x1dbe3b78b6a98a7 0xf3a62ac5c51095 0x10a45284c578726) (w 0xdfc13b4c59885e 0xe4c160838098b7 0x99c143828d03ce 0x317e1bb8c2a98bb)) (q (w 0x22d2630c46900f5 0xd441e94c639866 0x2fd40ff827498cb 0x31a60f98b9498cf) (w 0xa3c0f9809104d9 0x1aac2e985e483e7 0x132c1ef4c6b8d5e 0x9c13a44c5898a))) (q (q (w 0x31b65ef84cb8042 0x18be31786a70ba1 0x1a9454ec4211539 0x135a638c68f18df) (w 0xc3226ac4d507b2 0x12842db44d784ca 0x9d402c824098e7 0x87c10c81e11856)) (q (w 0x19362f7864c98eb 0x31de1ed84c91619 0x9ca63cc45907bd 0xb7c4bb4c7b80fe) (w 0x31fe216856498fb 0x2f7a640c4cd07bd 0xc3418980970132 0x1e742eb4c8384ea)))) (q (q (q (w 0x321621086108f3b 0x1792643c6a3044a 0x1427e4c898c0a 0xc3c5dc4c8b8806) (w 0x5ca646c00501ba 0xc447d4c8f80be 0x25424648fb8066 0x7941d24c91897e)) (q (w 0xd0459743a38746 0x22d435f88ce874b 0x325651688b49927 0x1fa264bc3410619) (w 0x26ca47ec5c511fa 0xcf41e94c9984be 0x38c1664c9b851a 0x107c5ed860c993b))) (q (q (w 0x2f6e21688c2883f 0x4c264fc2e50619 0x97c0f34ca183f6 0x1641374ca38cbe) (w 0xc3406d82cc994b 0x7f44d94ca78626 0x784128825f04de 0x329665282749953)) (q (w 0x2cc2655c3d914a5 0x2cc64e586a50a32 0x9d25c0cb81194d 0x32be1118cad843a) (w 0x107e5fe841f091d 0x23525fbc3d917ed 0x272a658c3d9088e 0x6745964cb38c12))))) (q (q (q (q (w 0x32d61a98a80965b 0xcdc0f382351841 0x2542610c3cd067a 0x32e62e08cb78a6a) (w 0x24de1c481bb126d 0x155a65dc53b1411 0x2aba65ec3d907ba 0x15422f4aaf8a5a)) (q (w 0x246e48d8c0888bf 0x2eaa5d6c1c51759 0x16a454f4bab839e 0x2ec61cc8bb0953f) (w 0x301a25cc4b91805 0x16945b54c038b5a 0x301e11c894096d7 0x2962604c12d1891))) (q (q (w 0x169c3ed4a598b4e 0x2aae2d78aaa8fb7 0x2aea48cc5a91231 0xea41934abb833a) (w 0xea62d68b3c864f 0x2ed259ec3b5178d 0x1b0c6394bb58b46 0x2b763638adc978f)) (q (w 0x1faa4c9c3dd1325 0x78461b47eb8b4e 0x31260f08cb2986f 0x2baa475c6bd11d5) (w 0xf6451c4aeb8b56 0x1f8636187e09473 0x2992566c5ad1599 0x16945834a658b4e)))) (q (q (q (w 0x2dbe2d28b6e960f 0x265a473c5a911cd 0x19f462749978b5a 0x2a262d68a88989f) (w 0x1a523eac5af0fa9 0x1b0452b46958d7a 0x4cc002813494af 0x4d61d889188267)) (q (w 0xea248cc5a516d9 0x168460843a98766 0x2fa63588be896db 0x31f25e3c5a1178d) (w 0x16843f04c1185c2 0x26162d389848fc3 0x2602522c5af1489 0x16ac4b249818b4a))) (q (q (w 0x1e962d587a492cb 0x1c9220fc9f3083d 0x44416a82b50096 0x19a42b185610192) (w 0x17142718b6b0cde 0x1b9c04541118d72 0x15ac223408b8d9e 0x68c41e42b580be)) (q (w 0x8456c4561916a 0x1b9e0fd8b128ad7 0x9b256cc6a30cb5 0x138c5c94c139826) (w 0x23942e68a929727 0x2a4e2e285d891cb 0x2ee2639c35d0799 0x202a63ec02b0bc2))))))) (q (q (q (q (q (q (w 0x20b2659c88f0946 0x90265fc7f10946 0x33061378ca504aa 0x79a661c3370799) (w 0x331e19e8cc5866e 0x190a664c131061d 0x7a413a4ccb87b2 0xb841874ccd80fe)) (q (w 0x333e66381e7079a 0x334644783e71179 0x17aa669c4db0cf1 0x19d45fa4cd58906) (w 0x7f40f889b299af 0x336e010831299b3 0x337613786231981 0x31ba665cccb0c1d))) (q (q (w 0x32c42034cdf83fa 0x338e03086ca99c3 0x2c1a672ccdf0625 0x339e24683e1084e) (w 0x263a674c05d1595 0x18a42e9498f8d72 0x179457e861099d7 0x17b41f0899c8c23)) (q (w 0x22f42f788ce99db 0x33c604a848e99df 0x17e2679c71503d9 0xf9452845f995f6) (w 0x15ec59343ed87da 0x2c9e631898095f7 0x33d63ff84a51105 0xc324eec09913b9)))) (q (q (q (w 0xb941874cf7857a 0xcdc4b84cf98d4a 0x309e61385ea99f7 0x33f600184430d95) (w 0x22c444f8b6b1125 0x3406216856699ff 0x29e2681c42d0c39 0x1f7a53cc65908d6)) (q (w 0x1adc57d4d058926 0x30944bb4afb8d72 0x87435789ca984b 0x3294010809a9a0f) (w 0x341c1374d0984ea 0xe4c0f383771a0f 0x342e14a8c21072a 0x9ba686c1f103cd))) (q (q (w 0x7c41864d0f8472 0x21a2689c1e71a23 0xe0c4bb4d158762 0x3646858d149a2f) (w 0x6442168b109a17 0x2c466858c168323 0x305c66383411951 0x342e14a83d307a2)) (q (w 0xc1c68ccca50011 0x21a268dc2950996 0x346c4bb83b1072a 0x109401f4d1d9622) (w 0x79c0f88d18884b 0x25dc68e8d150726 0x2c4414a84cb1a36 0x2cbc6838bbe9a33))))) (q (q (q (q (w 0x4bc11d8c1912ee 0x2c4468c8c1b0012 0x762588c2950996 0x328a60dc4c1097a) (w 0x29b2683c2950726 0x331c1ec863d0d62 0x1c6c4bb860f0e7a 0x7c414a865f1a0e)) (q (w 0xe946674d1983fa 0x308402b809a999f 0xa543298d071a32 0x22683c1fb03e2) (w 0x15c04d8c1b02ca 0x342c4bb8c211832 0x3364683866103f6 0x9cc58881f1199e))) (q (q (w 0x306614a8c1704de 0x308633084210fbd 0x331c056863d0c7e 0x33645df89771832) (w 0x9cc0f881fd199e 0x2c44685829504de 0x7c41854c19982e 0x331c4bb8373177e)) (q (w 0x305c5888c19046a 0xa6c1d24b119a2a 0x331e35785d29833 0x27da667c1551859) (w 0x4a418749f78542 0x342e2ca8a149a0f 0x1a7268cc3e7131d 0x17142ec87990fa2)))) (q (q (q (w 0x33bc45e86af1186 0x1adc13781e903fa 0x232446688cf062e 0x2c440f38287046a) (w 0x1aac19e8341066e 0x34760fe86109a37 0x2cba68fc2bb03cd 0x7c45df4b2f850e)) (q (w 0x348e13283cc9a43 0x1cea692c2470e31 0xa341e6473b8e12 0x17145464d2786a2) (w 0x34ae2df8b349a53 0x1b5a696c5ef0d31 0x1b5a0a7c151029e 0x12bc2db4d2f8216))) (q (q (w 0xe6415d83809a63 0xe5c0b283809a67 0x7dc68f830e9a6b 0x1d543a84d37804e) (w 0x34ee29781309a73 0x1ae635c86b70b69 0x9ba66dc02319b5 0x15440984d3d8446)) (q (w 0x18fc32f4d3f8a7a 0x34ce0b48d329a83 0xb141c080d9061d 0x35164b8826e9a87) (w 0x272a679c6e519e5 0x4ac1874ccb9996 0x35260fe830c9a8f 0xc3c18981f91a3d)))))) (q (q (q (q (q (w 0x353625e86609a97 0x2eea50cc2a11431 0x5b45654d4f851a 0x354e0e983d29aa3) (w 0xabc17e4d55869e 0xcec1a281e69aaf 0x21438281349ab3 0x35760a988309ab7)) (q (w 0x22826afc195026a 0x10b444f4d618b8a 0x5846ae4d639106 0x1d3e216874e9abb) (w 0x35960f4822b04dd 0x205e08e810d102d 0x359e0dc81b50fdd 0x61c0c0805100f5))) (q (q (w 0x35a635f88f880a3 0x9ca5f6c3b117d9 0x35ae00180230482 0x80a6b6c1551051) (w 0x43c42c4d6f9ad6 0x43c4224d719022 0x1ffa40bc817101e 0x1982422c1a50352)) (q (w 0x16bc5234d738982 0x35d608e82fe948f 0x23ca6bbc1531659 0x146417548f38762) (w 0xc740d383bc9af3 0x82416c81de9af7 0x48c093800885b3 0x5f403985968247)))) (q (q (q (w 0x1dcc67f41278302 0x35f60a988f299ff 0x16602c804f04c5 0x11ec1f3842d116d) (w 0x1654529426388fa 0x2ad618f8ab49aff 0xf426c0c29307a1 0xf9c23e4d838532)) (q (w 0x361e37d86ee9b0b 0x986130825b0175 0x2b726c4c7311245 0x4941894add8662) (w 0x36363328ca69b17 0x7ba54bc1ff152d 0x32bc3084017802e 0x1fc2474d8f8bca))) (q (q (w 0x270e04989c29b23 0x18624d7c08d135d 0x25c1394d938f5a 0x33b6676847c9b2b) (w 0x12326cbc09913c5 0x1b226ccc08f0882 0x17f43524d9b82ba 0x32260fa8c889b3b)) (q (w 0x367e49582551395 0x1aea6d0c4cf0cbd 0xa2c0f34b7596ea 0x26826d2c2911b47) (w 0x1f8a2d1c5a3035e 0x1ddc54f47e38bda 0x10fc4cd4777877a 0x2acc529443f92aa))))) (q (q (q (q (w 0x369e1418c049343 0x79a6d4c5470991 0xe7c4ba4dab873e 0x7145d683d107a6) (w 0x36b603f827492eb 0x106a6d7c4b11471 0x2eb44b84db1897a 0x9b24bac9751b67)) (q (w 0x36de03f8db583d2 0x6626dcc1cd079d 0x36ee1d8836f1286 0x9c26dec1190d91) (w 0x12c452942718456 0x2bce1498af29b7f 0x1b8a6e0c6a91335 0x129c69c4dc38762))) (q (q (w 0x52c00e803c9a73 0x2ee200ec2e705da 0x1424341403d8046 0x371638986d08d07) (w 0x27d26e3c5471605 0x152426249f58762 0x1844f144c58b82 0x23545f5848c9b93)) (q (w 0x2a061a48a8097d7 0x2aaa696c6bd1a59 0x242c55547058e0a 0x373639a89f49b97) (w 0x17642ee840d0bf5 0x26fc23383de8bf7 0x5646cd4dcf8cbe 0x36f26e8c6d11b37)))) (q (q (q (w 0xd2c1e74dbd822a 0x16562ca8a1a9ba7 0x1a0c3374dd58b82 0x1f342e386838cd6) (w 0x171e36886d90e1a 0x159a340c50d0d01 0x133c558470d808e 0x37660ea8aec9baf)) (q (w 0x168a6e7c5171b9d 0x18fc58a45a38d8e 0x320258ac65f0cc2 0x376e58a8c81898e) (w 0x2ea6eec107149d 0x32946364ddf80e2 0x31b60fe8be3061a 0x31bc6f0c2e518e1))) (q (q (w 0x37962e2866e9bc7 0x7c45d1cca51745 0x37a609080089bcf 0x176a547c225151d) (w 0x2b6c31c4deb83d2 0x37b6228863895b7 0x13362ff84cd0cc1 0x18726f7c7b30c71)) (q (w 0x37c62e287e50f56 0x37ce17082e70619 0x329a558c58d1561 0x7442624df583e2) (w 0x5160a280b6898b 0xb840f1801d0615 0x2cc6598865a803b 0x79a392c7250571))))))))) (q (q (q (q (q (q (q (q (w 0x58a6fbc3990736 0x9d20b1c6cf0dee 0x9e466646cf8132 0x1c9606687248def) (w 0x31226fcc6090cc1 0x9fc1e04dfb847a 0x1d326ffc31b1bfb 0xe42537c11d14de)) (q (w 0x25c4f943918e76 0x380618c86d08e77 0x380e043808902c5 0x381612f82571255) (w 0x167a703c28f18d1 0x9da2cfc3e30936 0x32cc2dc4e098132 0x1fe425088048b73))) (q (q (w 0x5545194c319862 0x51e0a382f29467 0x2202302c6050bd1 0x10842ab4e0b8946) (w 0x9ca706c6a50a2e 0x384611a8e0f8512 0x2e0e4f28b83101d 0x27964f289fd1025)) (q (w 0x27f614781f104e9 0x2462709c95f16d5 0x15ec5194e1587c2 0x202418f87f29467) (w 0x1843128af09c2f 0x12843c68bc695e3 0x386623084d08f1b 0x1d423d7c6c90f5d)))) (q (q (q (w 0x24422c0c5830b02 0x7e4653458382c2 0xcbc1c381de9c37 0x211a70ec74b0652) (w 0x2f0270fc891023a 0xa746ef4e218dbe 0x25f422685649bbf 0x11362bc87e511ee)) (q (w 0x388e001800502e1 0x5ce001800502e5 0x52a712c161107d 0x8746534e2781fa) (w 0xce415f8d069c53 0x38b615788f29c57 0x7060dd81c10fe1 0x38be421831f1119))) (q (q (w 0xd561a6835503cd 0x2ade36381bb156d 0x38c632d825f1395 0x1d1a719c6870d49) (w 0x68c4154e3589be 0x38e612f865a9c6f 0x138c5b581890ac5 0x38f612781e69c77)) (q (w 0x1fc271fc1530329 0xf42720c1a3035a 0x1b0c4644e43839e 0x391e09a88689c8b) (w 0x2aaa724c1cf0f05 0x373437e4e4b82a6 0x39360cf88329b9b 0x393e3fa81530fe1))))) (q (q (q (q (w 0x204a6c1c3951b05 0x23e2728c1af0352 0x68c4064e53895e 0x5844334e558352) (w 0x6f43f84e57914e 0x28d26b3cd67101a 0x197a72cc8151816 0x7246324e5b9836)) (q (w 0x2c3c5be4e5d853e 0xcf40f182170446 0x227455d883c961f 0x6a43f74abb904a) (w 0xcf449d4e5f835a 0x20540da882c9277 0x20840da88389cc3 0x398e6f98ca6836b))) (q (q (w 0x20b44408b931115 0x14740814e6590fe 0xf2a081c17d0306 0x244a28ec1c90532) (w 0x124c3f389bb12ba 0x724572491391f2 0x1f2e28687ca95cb 0xc4c299802b1401)) (q (w 0x39a625088f89ccf 0x1472735ce471151 0x38e41e6451d873e 0x5844544e6d8536) (w 0x2eba738c8691cdf 0xe746614baf8392 0x39d60b585729ce7 0x1a7273bc3fb16c9)))) (q (q (q (w 0x1f9c73cc8e119de 0x39f64678e7b9192 0x23fa70dc1e31c35 0x30fc42d4e7f8bde) (w 0x3a0630089ca987f 0x1f2a741c1e10542 0x23ac3e884a70952 0x17bc3718d69147a)) (q (w 0x36ae5d68daa8f97 0x3a16014852f145d 0x3a1e414815510b5 0x329a51bc121146d) (w 0x1740be4e8998e2 0x293c4184e8b80a6 0x88c2f24e8d94c6 0x16e2748c1f91d1f))) (q (q (w 0x2322749c6e30f12 0x23e474ac80b095e 0x279e0f089e69d2f 0x398274cc4410011) (w 0x6d651e81b50fc2 0x38e614d8e3907a1 0xad24c8c39f1321 0x89c21242b588b6)) (q (w 0xdb61d8836c844f 0xdc21b7c3b106dd 0xec41b543718762 0x10962d58d8486d7) (w 0x369a2d5c5a71885 0xcec67c4c438d8a 0x2cb61d98b2c99f3 0x35ea6bbc3b31aed)))))) (q (q (q (q (q (w 0x168453b4d7b8756 0x193635e864c8b43 0x357a53bc3ab1bfd 0xb9c00e4d5f8762) (w 0x29be1d98a6e803b 0x29ea2d6c5ad14e5 0x1afc3e94a738762 0x24de36389368fa7)) (q (w 0x98a53dc6c316cd 0xeac55a42638b4a 0x28ce2ce8a328757 0x1dba55ac3b116e9) (w 0x169c3b0459d8b3a 0x1c162d787048ec3 0x4422d2c5a51c75 0xecc6ba41118762))) (q (q (w 0x2d9e1d88d568edf 0x236a2d0c6bf0b41 0x169c63f48db8766 0x31fe0718c8c96eb) (w 0x24da3c6c6c30f19 0x1b041d549378762 0x168e1d685a28757 0x28ca14ec29d1bb5)) (q (w 0x169c6ad4a338346 0x3236257880a8b4f 0x79a2b5cb610ad5 0x30b43fe4d5784aa) (w 0x20e2403c8070ff6 0x231445288991726 0x29ee2f78a7a9133 0x1dac49f87c10221)))) (q (q (q (w 0x216c61f86b90f12 0x216442f88651022 0x4462d883b110c2 0x30e40f1833d1c51) (w 0xc3c64e8e668d73 0x227c6b189648ed7 0x239c45447c19106 0x2e4e0878a6292cb)) (q (w 0x134c551caa30ab1 0x144c2b94c2d944e 0x32761628d34987f 0x206255dcabb1151) (w 0x1fc269ac7fd034a 0x67c5e04d5b834a 0x361619e81e69aeb 0x20e26d3c19d1079))) (q (q (w 0x6745314ddb833a 0x13142c58a529bff 0x299c0ce8d5a9c53 0x38ee2a48b029ab7) (w 0x95c1c98b0f03cd 0x39861f388a0961f 0x2a8a733c52716d6 0x12942124aa396e2)) (q (w 0x2a8e5138aa296e3 0x78c74dc1f11701 0x3a7619e828d079a 0x22c445687c11155) (w 0x55456347c19126 0x1d060f887409163 0x22088c11110b9 0xec40884ac7858a))))) (q (q (q (q (w 0x3a7e1438d1e8223 0x30c449e80851cc9 0x1b2c08388b5100e 0x388c02f830f00ae) (w 0x350c1c0814d02e2 0x318c1498e9f09ae 0x21646678864900f 0x201c42e882910b6)) (q (w 0x22d2403cc630762 0x66c403893d9d2e 0xc3a403c2930792 0x135c6a1830d1942) (w 0xec474b44d79a3e 0x71445a84d710d2 0xa1c1e48293100e 0x1d7413148078336))) (q (q (w 0x12843c488a9113a 0x39942da88991943 0xe040a687c1147a 0x2340488009058a) (w 0x8d4139807f012a 0x39ea3e0cc630336 0x66c17a87c10222 0x43c2ce4111862e)) (q (w 0x22cc44d8823114e 0x7640f381111196 0x44619f819b18c6 0x23242cd8e790f15) (w 0x72446788b51016 0x330c1e683170222 0x44674e819b100e 0xec42cec6b110d1)))) (q (q (q (w 0x16741d8893c8f17 0xf3414981110336 0xc5c3c58e7c8b3b 0x174c68e81110b3a) (w 0x29ec42e41119d3a 0xec4431885f0fea 0x1e2e0cd8e968b3b 0x34523e0c19b1d25)) (q (w 0x318c51e48078d5e 0x22d43c581c90d5a 0x446088819b100e 0x1e2e1e68b2f09ad) (w 0xf2426b48079a36 0xc5c73d44d7850e 0x201c26b83cd1133 0x135e08881d31d3a))) (q (q (w 0x33144dd823518f5 0x43c3c583c91a36 0x66c26b889b1046 0x135e08881d31d3a) (w 0x227441281531469 0x243c36f883d0762 0x39ea3c5c8690762 0x54c48848079a2a)) (q (w 0x20ec08783b11197 0x29ee44d882310ce 0x7340cd84d70f15 0x347226bc11103a6) (w 0x36c0984c7b8ba6 0xf245f1830d19b6 0x3474314899f04de 0x74c26b8c7b03fa))))))) (q (q (q (q (q (q (w 0x24f2088ce9d0222 0x24f226bcbbf1a2a 0x66c68a878b039e 0x24f263dcbbf176e) (w 0x37cc5c0493d8336 0x3a7463d4cc583fa 0x2efc3c54c7b8222 0x31ec0e681d30f17)) (q (w 0x4460cd8e9d0222 0x23f263dc33f12ed 0x333e46188bd19a2 0x198424988f91169) (w 0x208a711c8ff0bda 0x2c44711889b1612 0x79c12a827300fe 0xa5418b83371366))) (q (q (w 0x31ec4fb819b12ee 0x120c6134b098222 0x33ac5fa865f0bd6 0x9bc13a81e704aa) (w 0x25dc0fe8295066e 0x2c2608889f71612 0xf14711ce9b177d 0x26ca732cb090726)) (q (w 0x3a4c45a4ccb9996 0xf845188cd09cf3 0x29343c788a90926 0x21a408781531466) (w 0x22d444e883d104a 0x26cc12f8ccb1a2a 0x39944f483c70336 0x1e3e0888b09078a)))) (q (q (q (w 0xe741cf8e9b03cd 0x2c241e28cc50f1e 0xc2c66d8de88f1f 0x1b2a518c275194a) (w 0x22519c2730c4a 0x39e45198097146e 0xe9c6658a3103f6 0x304466289b304be)) (q (w 0x27a44d9825f074e 0x1e3c0e781c51622 0xf141e38e65198a 0x1e3e088819b1612) (w 0x306c511873d0cc1 0xe0402b809b088e 0x7ec18186b10c7e 0x9bc13986af19b2))) (q (q (w 0x25dc66181e7046a 0x7540e981cd13ee 0x306c3ee473d852a 0x132c4fd809b1446) (w 0x329430583730616 0x7c44db89cb04de 0xe545df8cc50e82 0x74c0e6873d078a)) (q (w 0x2fd2185c29503aa 0x8e404d8bd90ba6 0x9d465289a704aa 0x306c610460b84de) (w 0x2334667889c8e83 0x7f431f863d0e82 0x79c30581e919b2 0x74c0e689f71986))))) (q (q (q (q (w 0x1e3c588829503aa 0x2ff4330460b8222 0x336c04d8a231836 0x9bc13a8ca50c4a) (w 0x27ee4df860e8c4b 0x265a518cc1b0cc2 0x20944478cd1010a 0x3322519c89d1016)) (q (w 0x188c139809b000e 0x304431281fb1462 0x26cc12f83a71996 0x182c1e28cc513d2) (w 0x74c0ea82950616 0x446088878f039a 0xa345df8cfb079d 0xf4c1ca8d848617))) (q (q (w 0xc2e1858a2507a2 0xf4c1e78b2f12dd 0xc2e088830a8c17 0xf3c26b8d671169) (w 0x135e149828d19f6 0x79c1e18337079d 0x2982312c287051a 0x243c419885d0dbe)) (q (w 0x1ffa3c7c59d1d2e 0x233a4b7ce411c9a 0x74083896f0f1e 0x135c19f83cf074e) (w 0x9e414982870c4a 0x253c68a8e7c89af 0xf4c1d3831704a2 0x135e26b8a2507a2)))) (q (q (q (w 0x135c67d8745079d 0x36123c7c287051a 0x28941e883d3073e 0x44418584d70f1e) (w 0x1e2c0d28a6689af 0xf3c14682931016 0xf3c5db811119f6 0x1e2e088828d19f6)) (q (w 0x170459a854f1685 0x1a546028493111e 0x17bc371880b0f6e 0x1a5604b8cfc8a9f) (w 0x30343c7c19f1221 0xec42a78839100a 0xec43c7454f90d2 0x20d4400885f1372))) (q (q (w 0xe9c00e81070a9e 0xf3c143829304f2 0xa3426b8dab067e 0xcfc1e7830b0c4a) (w 0x232a2a7c1110f16 0x7441d8107033e 0x79c40483b1073a 0xcfc1e7854f0ebe)) (q (w 0xa4c143878b0272 0x135c2d88111051a 0x6745c9401d8616 0x20ec1d8890f0dbe) (w 0x201c44d882310ce 0x28941858d85073e 0xf4c19f831707a2 0x9ba09cc111003a)))))) (q (q (q (q (q (w 0x4e468e81fd19d6 0x44400e83d3067a 0xa5451281e6803b 0x32a41e841399276) (w 0x74185c1390536 0x28f445a401d8222 0xa4c2ce86a918c6 0x44613c801d0d56)) (q (w 0x229226bc9130f81 0x202c431882114be 0x135c455454f8bde 0x1b7c34b854f112a) (w 0x1b8c487867b0fa2 0x4c435480f705e6 0xc3418781fb020e 0x16740888971057e))) (q (q (w 0xa4c1e482790336 0x394a088c01d0d56 0x231c43388090762 0xa4c0cd81111166) (w 0x31e2088c01d0d56 0x32c4365848f0d12 0x215c1f085cf0cf2 0x1aa4353800701ba)) (q (w 0x7ec0988d19131e 0xc3418781e904d2 0x217c6b882bf0bde 0xec442c886303ce) (w 0x243c36f8aba89af 0x29ec26bc4d70d52 0xf240cd8111039a 0x743558287051a)))) (q (q (q (w 0xafc0a1830e8223 0x44400e83c912e2 0x7f433a830c8223 0xf2414681111a3a) (w 0x20d2088c3c7003a 0x225442f881d1726 0x743558d148a9f 0x1a263e588b48b3b)) (q (w 0x232445e88cf0336 0x2e4c434475f8cca 0x73444e883d104a 0x167448786df0ebe) (w 0x1d7e00e819b0d56 0x34540e981cf1279 0x1d7e00e86ab0ebe 0x1e2e0838d151375))) (q (q (w 0xcf468e8675062a 0x7f413a807f18da 0x1aac0cd81110ebe 0x9440f34111803a) (w 0xf44137833d0ebf 0x18940fe8c6d144a 0x1f0655681e68f1f 0x135a44dc1a91049)) (q (w 0x4441e9828d050e 0x39fa26bc01d0d56 0x233c45e84d7062e 0xa1c3a244d78b3a) (w 0x16761e983cf051a 0xcdc19e8cfb0f81 0x232408884d70b3a 0x1f061cf896889af))))) (q (q (q (q (w 0x3052465cddb1041 0x18940fe83d1194a 0x19e43548b9a9227 0xf3c17782bf146e) (w 0xcfc1e98971067e 0x44448985cf09ae 0x44600e86ab0d4e 0x27a426bcc991995)) (q (w 0x39aa49dc29512ee 0x66c588890f0dbe 0x9cc5a9807f127b 0xcf40f389b304aa) (w 0x25a614a893b066e 0x272c665821d1745 0x25a449e8990931f 0x2f6412a827300fe))) (q (q (w 0x1aac3548295131e 0x24f600e81110d4e 0x9d42658cd70629 0x65a265c29503fa) (w 0x233a3ecc7d91216 0xc5408387d90d3a 0x2c4426580090592 0xc5c12883d10336)) (q (w 0x31b4120807f0bda 0x9bc65282750cb6 0x1aac14a81fd1982 0x7408886a7127a) (w 0x24ec1cf898e803b 0x1a9c355829512ee 0x1f66554830c8223 0x20ca49ecda71049)))) (q (q (q (w 0x25141c04969833a 0x30246a3830d04ca 0xa4c1e381d91a3e 0x224a2cb2f051a) (w 0x9b40f98991811a 0xb1468f837303e2 0xe5c0ec83931a26 0x2cbc00e8945079a)) (q (w 0x1944469888e83e7 0x17643cc87b7180a 0x22f4677880b0b8a 0x17c46488cd1186) (w 0x9a4132838102e2 0x347c6a3830d03d2 0xa341e386b104f2 0x7340ea8b2f003a))) (q (q (w 0x5540c8417183e6 0xf341c98e228323 0x2f3a0b8c60b02e2 0x346c0b841f39362) (w 0x233c0b883171cf6 0x34320b8c6af0d56 0xc4c305c2bb165e 0x5c419f8d070252)) (q (w 0x19f43854171803a 0x176431984ad0026 0x19444dd866b151a 0x202c2e2864d180a) (w 0x233446188bd19de 0x1b8c3db851f020e 0x23240cd87e7140a 0x2a4a256c7e50f86)))))))) (q (q (q (q (q (q (q (w 0x233446188bd19de 0x12b458981e90c67 0x7415482bd1192 0x28144b8829304f2) (w 0xfba256c1710fce 0x2e2c2ec840d0eb2 0x171447e8a710106 0x22fc45c880510c6)) (q (w 0x26ec3f38a05118a 0x7a431983ef9222 0x12b4187830d020e 0x2814149851f0336) (w 0x5c400e8d150fce 0xfbe46583ee895b 0x176446685c51185 0x41c1f786338bde))) (q (q (w 0x37cc45e830f03d2 0x12b41e782e1073a 0x25c468a87e7140a 0x740b882930a3e) (w 0x2b5c2ed43ef919e 0xb340f4830901c6 0x1f64166c2e1194e 0x17141d887e7140a)) (q (w 0x230c45e8cef10d2 0x5c41e688cd1192 0x18cc46444ad803a 0x34543f38a05117a) (w 0xfbc094831303d2 0x233c0b8801d095a 0x12b60838dfe87df 0x18ce18b8171100d)))) (q (q (q (w 0x36e21f7c8cf07de 0x5c468a470b873a 0x20940838a5e8eb3 0x38ac405830f1152) (w 0x25c414982bf0d52 0xaa46be47d990d2 0x27bc1b648079a0e 0x20946ff8153020e)) (q (w 0x1aec370890b100e 0x20f40e68688900f 0xf340cd8383100e 0x199443487d907a6) (w 0x743ac86bb1216 0x232445e83ef02e2 0x21a41d88e7e87df 0x22f41f7831702e2))) (q (q (w 0x12321f7c8cf1192 0x34c2344c62f04ce 0x8ca3acc8b518c6 0xaa44798371071a) (w 0x42436a830f0e3a 0x37fc0408083020e 0x1d640e98e6b104a 0xec435d86e11216)) (q (w 0x20f445481570336 0x318c2da475990d2 0x1d6440581d5116a 0x1e24309819b0d5a) (w 0x21a41d888c90dc6 0xc3c25688248eb3 0x1d641e782cd1a0e 0x1aec3f3890b140a))))) (q (q (q (q (w 0x21a41d888bd107a 0x744648cef0d4e 0xb3631983ef02e2 0xf32256c1e31be9) (w 0x1942319c39f050e 0xf3413c8759991a 0x12b431981e7073a 0x7340e488b50bde)) (q (w 0x21a44648dc30f6e 0x1a722cec59d117a 0x370c3e8859d062e 0x5c44648cef10d2) (w 0x233c1f786a7059a 0xb367488c6c82e3 0x1abc2e98d1d067a 0xcf470d43ef82e2))) (q (q (w 0xf243c58be28b3b 0x18a44cf826f00fe 0x66c0fe8d1d0ba6 0xfbe0b883ef0b3a) (w 0x18422cec15306d9 0xc346368675051a 0x2f2c18a478b83fa 0x347465286750fb3)) (q (w 0x7f43c5833d0792 0xfbe0b8801d07de 0x9bc1bb8251139d 0x7f431283d307a2) (w 0x31b21f7c17107de 0x33b2403c33d051a 0x223c3c4878d0eba 0x169a462c5b91862)))) (q (q (q (w 0x227c44188cb8762 0x2316462885d0ffe 0xec461881611499 0x231443188af114a) (w 0x15c02781850aea 0x41c5e582e3012e 0x7345f1830d194e 0xf241e382930336)) (q (w 0x9bc03f82790c4a 0x18a435786ad133e 0x201c68e83ef0ba6 0xfbe0b8801d03fa) (w 0x244c1e48ca51795 0x19d4355878b062a 0x201c68e83ef0b9a 0x5c60b8801d03fa))) (q (q (w 0x1ac431f83f30c1d 0x306c72d86611996 0xfce567813887df 0x30ea2e6c3371765) (w 0x38fc41e462589de 0x31dc1ef478b90d2 0x279a2c4c5890b16 0x20f2462c1e3067a)) (q (w 0xc3a469c8a902aa 0x4a419f8c7b06ea 0xfbc04a89b69227 0x223a1f7c6af052a) (w 0x230c487877d16ea 0x234c48981d907de 0x1ac43578c631152 0xfbe0b8801d1622)))))) (q (q (q (q (q (w 0xf145df83751a21 0x26c0b48380878b 0x32740fd830303e6 0x355c0e4826f04e6) (w 0x1cf466189b307de 0xa541e289f712ee 0x7ce0b883f302e2 0x76435c80ad0cc1)) (q (w 0x24ec12a833f04e6 0xa5446289b3131e 0x341c4c881d8867f 0x304419b81fb1a8e) (w 0x188c0f3826f04e6 0x23144d9833f0c7a 0x5c400e81f3052a 0x1ae43128a00867f))) (q (q (w 0x18fc0fd83070e82 0x1acc4c7893b1982 0x74c14a88c51366 0xc3c08389ba878b) (w 0x9cc608833700fe 0xf1461b862303ce 0x23144d98b11067e 0x7cc00e8171052a)) (q (w 0x13bc61e433f8336 0x198420e83df09a2 0x330413983070d72 0x2f6431982550c7e) (w 0xf1614a86b3131e 0x79a1f7c33d0959 0x7241e2863d1ce6 0xfbc4d9833f039a)))) (q (q (q (w 0x5c414a801d03e6 0xcfc5a98138867f 0xa540f983ef1366 0x146433c413982e2) (w 0x198420e83df09e2 0x18fc66083031872 0x173c4c7833d17b2 0x4e435386ab0222)) (q (w 0x4460b88295003a 0x33ac5f38bf50135 0x7ce27c8b388273 0x4e426580090136) (w 0x94432f83d1015a 0x31b419b81e71aae 0x9bc13a8ca5100e 0x5c414a811103fa))) (q (q (w 0x1bc236401d803a 0xe0c115836a80df 0x4e64588b6a8223 0x278a0b8c28d07a5) (w 0xb146a3433f83d2 0xfce0d6859a878b 0xc3463682bb12e1 0x17bc3ac44cb83fa)) (q (w 0x23e235cc8bd0c4b 0x7c4652473d991a 0x1d661648d468e83 0x2f405c806903b5) (w 0x2f40bd80b883b7 0x5ee19888248173 0x7461148b190fa 0x234c4588e7a91a7))))) (q (q (q (q (w 0xeb442a48b1803a 0x96c32249138762 0x25c139862f091a 0xe02221c23f0886) (w 0x9e468f89a50706 0x26c4535873b1c22 0x39a4249808d111e 0x7443e8d690e7a)) (q (w 0x22644de462f8476 0x234c458862f0012 0x232400e887d035e 0x19160d7887c8c5f) (w 0x77c3aa83871349 0x23ac286874b0ea2 0xca425384a9117a 0x39ec6b48a3d065e))) (q (q (w 0x244c43e8869035e 0x18be464801d0c5e 0x1cf618a80e31625 0x1d5642b85831101) (w 0x38da44cc1c302f9 0x6bc43548b1835e 0x24ee0d7887291d7 0x21d44378d0110d5)) (q (w 0x23fc1c385f2928b 0x1cfc1988add064e 0x38741e045f38dc6 0x1cfc05084ab134a) (w 0x18bc46740a18dc6 0x264616781e68c5f 0x19e24dec3870db1 0xf943a349e79af2)))) (q (q (q (w 0x2dac48c811b022e 0x1f6259807c87cb 0x12340318b970516 0x10b443580971362) (w 0x55457d823b084e 0x1abc1d6882b10ea 0x27bc6198a3c93df 0x1c7a4f7c62f003a)) (q (w 0x2345cb471f80c2 0x26c439d8da293ef 0x8ec4fb8d331d26 0x27bc317801d1846) (w 0x19fc393473b9152 0x304590866f0816 0x242e284e30a46 0x230c44e88cd117a))) (q (q (w 0x28f46b485770af2 0x1f9c3e2890f0ee6 0x27be2718de48e4f 0x1c9a518c2651995) (w 0x1abc46982f506c2 0x92c1de47278e76 0x15e44668c4f0782 0x28f447f88f50e7e)) (q (w 0xc5c43e8a618dc6 0x234c3938009078a 0x22a4355873b003a 0x1cee5b08a008e4f) (w 0x602469c32f1bf9 0x15e40504a0183ba 0x21a44058e6b0aee 0x28f46b486df10fa))))))) (q (q (q (q (q (q (w 0x70c41240a1921e 0xa5c03485f30176 0x15e46318493011a 0x28f46b480a10aee) (w 0xec42d888bd10fa 0x1c9c317801d10d2 0x1d06148874094cf 0x121c1ec845d1425)) (q (w 0x2540504a7b94da 0x24641f08cd1091e 0x23e43b98493119a 0x1c9c44e8913121e) (w 0xa5c32e4aa9803a 0x2842a181e71872 0xc5c51b876b095a 0x21f42f98a61104a))) (q (q (w 0x28f42bb8579117a 0x4ac00e8d1510d2 0x1b64197869c8cbb 0x223b5c67f189e) (w 0x299c554862f0cba 0x377c0f3465d8e4e 0xce41a181c300fe 0x48418780a11cd6)) (q (w 0x318c24985f3104a 0x21f436f85770af2 0x243c51e88f9117a 0x2416483b10b62) (w 0x1974434862f003a 0x9ba2f9c72714ce 0x22a232ec29103e2 0x1c9e35885f38be6)))) (q (q (q (w 0x1b2c24684ef13d5 0x148c27b889c94cf 0x121c04b83e10012 0x1daa533c4db14ce) (w 0xa5c3a8898f0486 0x299c4478cb30936 0x15cc26d8b210a1a 0x1f4445e88c30b8a)) (q (w 0x15d448787730dc6 0x37ba533c4530926 0x17b412486970ed6 0x109c5a386170c3a) (w 0x1eac249845314ce 0x28f447c85c50fa2 0x233446186e30fca 0x191c3568c23117a))) (q (q (w 0x18bc2f9872710fa 0x17ce2f986a9003a 0x21f234bc9eb090d 0x30cc2da8935176a) (w 0x17cc00e81690e4f 0x240b287268ed7 0x1acc2f9801d0ed6 0x1dae18b8d468e4f)) (q (w 0x299e0b6816f0011 0x23e4749849314d5 0x2aa602e891313ee 0x8ac139807f0f15) (w 0x268c4d28ab504f2 0x243c43486df10fa 0x2aa4489800902ce 0x743938a67029a))))) (q (q (q (q (w 0x1abc393c5f30c5e 0x27dc05088a88f17 0x1e2c00e80a19a2a 0x299e2f9862f00ba) (w 0x23341f284e30e19 0x6544548577117a 0x1b7c3b9877d08a6 0x5344878a3d11f2)) (q (w 0x17cc3c5889d1a2a 0x21f43b58a6087cb 0x241f280df1a2a 0x17cc00e878b14ce) (w 0xf9639386ad1152 0x1b2a386ce0b0ff9 0xf92393c05f00ae 0x1c9c749476b8d56))) (q (q (w 0x244c004805d13ee 0xf6c1ee8d048f17 0x19ec18b82eb0fa6 0x3640708679061e) (w 0x18bc00e878b01be 0x1dac2e783e50be6 0x2402e80a08cf7 0x743b5862f0be6)) (q (w 0x1dae4f38d468143 0x19ec05080df01c2 0x2862e783e50be6 0x1a9c05086a907c9) (w 0x171468140a187ca 0x19122f9c86b07cb 0x1fda050c0a1003a 0x6e60e0882b0372)))) (q (q (q (w 0x36620e0c4e71c69 0x284467467b8982 0x2c4c01089e28f17 0xc35486b10d5a) (w 0x286a3e9c1fb000a 0x16bc4404913886e 0x7ec6cb49e78b52 0x2052530c00313ef)) (q (w 0x143734a67834e 0x2aa63e9899a8dcf 0x2fba2d4c5a91151 0x4b4556ca170132) (w 0x1f4c4f38aa91577 0x2f942808a168fa7 0x142b54501800a 0x17a464383108ad7))) (q (q (w 0x223a188cbe70cee 0x254424345af8b5e 0x19de5eb85350a5e 0x2f5c29789271429) (w 0x279c3e9812b0012 0x25c44b381e6924f 0x279c65b892692cf 0x249e354899b17ae)) (q (w 0x27fa50bc43b1711 0x2aa6258895109e2 0x19e429e853505d5 0x2f5c16484f90eb2) (w 0x13c450b83de85d7 0x13c450b89fe89e3 0x1a9c2e782eb0012 0x249c29d87d31552)))))) (q (q (q (q (q (w 0x279c354899b17ae 0x7a465242eb8d52 0x1ad406f890089e3 0x1e6402b87d10012) (w 0xf842958a8d0ae6 0x10dc2468677090e 0x230c4668a150b8a 0x254435687d317ae)) (q (w 0x28244678bd70a6a 0x22f44648bd70a76 0x9ca175c95305d6 0xbac2d746b584f2) (w 0x2f5c29e895285d7 0x2f32175c5a905d6 0x28e450d8d2b087e 0x1e664cd8bd7097a))) (q (q (w 0x2cd4504843f1609 0x2f5c25e8a390b82 0x10fe17587991336 0x37c18a8269131d) (w 0x18fc5ad80570012 0x123433b8a130a56 0x1f7c3ee858b1446 0x12f43e9853d0a76)) (q (w 0x1ac421f82eb17ae 0x2f82175c5a90d5a 0xbac2d7443f8256 0x36406f896a85d7) (w 0x2f2c55f46778012 0x2f9a3ccc5d30012 0x28545a5879903fa 0x25341fd848f00b6)))) (q (q (q (w 0x254c17587d317ae 0x130c50a47998b5e 0x1e645eb84bd12aa 0x1e6465b85ae8fbf) (w 0x1744cf490197ae 0x12042b9867705d6 0x2dec5b285130906 0x1f7c4cd82eb0fa6)) (q (w 0x16bc5eb879912a2 0x24044cd86ad0ba6 0x1e642dd8bd685d7 0x24046e042eb85d6) (w 0x2a3c70d42eb85d6 0x19de21b8a148903 0x233c41282af031d 0x534466886910a6))) (q (q (w 0x66c35882eb0ae6 0x123403f8bd70b82 0x19dc243852b0b5e 0x2f5c29f853d0b5e) (w 0x25445eb418f92a6 0x63c4a98bd70a6a 0x9e4137418f8b5e 0x1aa40c785a885d7)) (q (w 0xbfc3958616831f 0x16a22d7c1e90b86 0x254c5eb8cbb031e 0x1a2432f418f8b52) (w 0x19de4d188688b53 0x23ea344c003088d 0x1cae09f814101d6 0x31223ccc5fd1635))))) (q (q (q (q (w 0x8ec5cf47d3842e 0xf441ae89ce8fbf 0x279442048fb87a6 0x249e35e88c89203) (w 0x230c4478b751151 0x964127806292a7 0x263e12c82a692ab 0x1fc24cdccc10cbd)) (q (w 0x1ff24f2c1ab0342 0x63c2c189bb010a 0x158a3aac18f0eaa 0x202a4f3c18f02c2) (w 0xec448749ff810a 0x206a509c935031e 0x220a422ce5f108a 0x6bc43a48eb91d6))) (q (q (w 0x21ba547c8ad142f 0x8940f34aa9835e 0x72451289cb157f 0x1a9c1528baf15ea) (w 0xe24360893295af 0x1d0c41e887d119e 0x9e40b08b750efe 0x373c5c688a91186)) (q (w 0x15d42dd853d0a76 0x24ce353888f116a 0x262c4d183310eed 0x21f44678825171a) (w 0xec42ba842d1192 0x14fc29d88c31152 0x24cc45a86a70a7a 0x63c4924777911e)))) (q (q (q (w 0x684418492596ea 0x20ac0ce88129267 0x268e0d3880c9317 0x14fc29d8b8d1279) (w 0x1dde3bb8add916a 0x16ec57dc2951b9d 0x372c3bf4b058eee 0x2b5c54f81610ffe)) (q (w 0x227c44188ad1ac6 0x1a9c2ba8b050b32 0x214a3bfc7770762 0x1d3c493810d003a) (w 0x63c45488cf104a 0x14f429f888f1186 0x1a9c3bf88b50aea 0x20923a7cadd0eee))) (q (q (w 0xcb446787778a8a 0xd9c30d8adb065e 0x24fc3d483c112a6 0x1e241c383850e86) (w 0xec42da87110f22 0x10b40d7818f1186 0x223c46188a910fa 0x15d43238dcf04f2)) (q (w 0x165c230844b0d4e 0x1d3c51685170b62 0x10b425085b286cf 0x16ce46188a91192) (w 0x15d45168367111e 0xd9e0c7874f0d4e 0x1dfe0c78e451479 0x16c42cb846115f5)))))))))) (q (q (q (q (q (q (w 0x1ea61b385170e9e 0x1dfe1d885750efd 0x79c01c829f017d 0x1fe440a8baf175a) (w 0x1dfc0cd81ad0352 0x165c23484610b32 0x39142d985170b62 0x15d43a783670f52)) (q (w 0x1aac434818f0d4e 0x35ec08688d88073 0xa8463240bf831e 0x11a63bc8b7486cf) (w 0x26522cbcaa9113d 0x7346ea446188c2 0x6bc5438a9e8b33 0x249c46745b3831e))) (q (q (w 0x1dfe0c788f68e9f 0x31923d4c1a11345 0xd3c0b848d9851a 0x2eb43e081e702e3) (w 0x21c40d0883291ef 0x256c0c948b19162 0xa5c266493f831e 0x256e19486d0899b)) (q (w 0xdb24cac94306e1 0x2e0c1e049a382c2 0x233c360887c945b 0x1ea63d4898a950f) (w 0x262e41e81a110f9 0x223c41e8a591185 0x2aa60f08e8094b3 0x65256bc1ff1729)))) (q (q (q (w 0x22fa234c18f08d2 0x7d43024add8942 0x10040ff85ea8c0b 0x11f42168adc95f7) (w 0x21f256ec18f08fe 0x6ac5554b05981e 0x2ce672288b49613 0x22ca5a9c0850fe9)) (q (w 0x63c3714b65835e 0x28fe0c78a3e8dc7 0x64a5c4caaf061d 0x63c0cb4193831e) (w 0x148e0c78522832f 0x6522dac18f0b69 0x63c0cc4195831e 0x15960c785648333))) (q (q (w 0x16da2b1c18f0ac5 0x63c29345b7831e 0x14a60c785288a4f 0x159a292c18f0a49) (w 0x63c48e4567831e 0x11ee0c7847a923b 0x11e223ec18f08f9 0x63c23f4479831e)) (q (w 0x26ee0c789ba88ff 0x25ea46fc18f11bd 0x63c51e497b831e 0x1c460c78710947b) (w 0x298a2cdc18f0b35 0x63c3de4a63831e 0x29f60c78a7c8f7b 0x1aea47ac18f11e9))))) (q (q (q (q (w 0x63c3f346bb831e 0x1f960c787e48fcf 0x1fa2487c18f121d 0x63c53947e9831e) (w 0x24460c7891094e7 0x62577c18f15dd 0x63c47c4019831e 0x23f60c788fc91f3)) (q (w 0x24da590c18f1641 0x63c5964937831e 0x2e560c78d5e965b 0x35da479c18f11e5) (w 0x63c1d54bb3831e 0x2f360c78d688757 0x36ea4d2c18f1349 0x63c6f84bcf831e))) (q (q (w 0x11360c7844c97af 0x29c255ac18f1569 0x63c55b4a71831e 0x2dce0c78b72956f) (w 0x1f2a5ecc18f1c59 0x63c73d47cb831e 0x303e0c78e7e97c3 0x399a0c8c18f0321)) (q (w 0x63c7464c15831e 0x153e0c7854e9843 0x2e4a61bc18f1bfd 0x63c2dc4b93831e) (w 0x23fe0c788fe8b73 0x720dac18f0369 0x63c050401d831e 0x25160c789448143)))) (q (q (q (w 0x4e2317c18f0c5d 0x63c7344139831e 0x192e0c7864a987b 0x160a4b0c18f12c1) (w 0x63c1f94583831e 0x63e0c7878a87e7 0x3292347c68f1b39 0x8461a42238446)) (q (w 0x30d6710890e8f17 0x197c541845d1589 0x1fc4cb4ac5897a 0x121c627c48d07c2) (w 0x1adc087896098cb 0x31e636f8aaa92c3 0x78c304835116f9 0x32363b9852698f7))) (q (q (w 0x334445e87b50a45 0x12f44898b348f6b 0x97c32f4c998a7a 0xafc0f34c9d8b7e) (w 0x2e265c486789953 0x32de35586a71335 0x32dc14d83c70f75 0x31fc2648b030c12)) (q (w 0x19e45cd80d70d4a 0x14f435486a70b9e 0x16fc1e486608f77 0x31fe3518b030793) (w 0x2b442e047bb8f76 0x3044651897695a3 0x182456885bf052a 0x1eee3dd8c7f0d4a)))))) (q (q (q (q (w 0xf241a58e3903cd 0x1eec2fe8d9d1d06 0xac70443c98d4e 0x16bc2f447bb880e) (w 0x35722d7c6b70f32 0x2e6c58380e1030a 0x173c668867909b6 0xcec42981130b5e)) (q (w 0x79c17382df05d2 0x196453c86310c7e 0x227418b86a3043e 0x223c21686ab10d2) (w 0x1aa445486a71186 0x1f6c04f847e8b5f 0x1bd449c880b0282 0x149c3ba8771052e))) (q (q (w 0x27e2168113063a 0x214c5c482bf1b45 0x260c2e78cd1013e 0x16bc3528d9d0c12) (w 0x22a429e889d0c8e 0x230c0cd8a1b0d52 0x21f42a888250d4e 0xafc5c445af911e)) (q (w 0x17a46b7899a8bd3 0x17f435181e70b9e 0x29e63308c49162a 0x94015800313c5) (w 0x14f453c85af145e 0x2c0c35384c90d52 0x3192012c6ab0792 0x132435b85fd168e)))) (q (q (w 0x334c2b343c98336 0x1bf40b082c312fa 0x79c7048e6b0012 0x1fc134828b10d2) (w 0x278430487bb091e 0x2b142138ac3168e 0x941e485cf166a 0x1324581819b104a)) (q (w 0x1a9c355889d1152 0x15342a8853d0d52 0x18fc14881e6804b 0x132450d8c3b0cb2) (w 0x96012869f0d0e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,1324114368224616471),(12,103375185313601849316196424),(14,136352395354240),(15,62871485144761566481203340),(18,75264598474121708987646081),(28,1094496220117393614),(30,1049465169229701263),(38,126033247002113479417102347),(40,544755279439118145865691332752),(44,71333560143779537324466315),(55,71334740861516989502693515),(60,774704907479539853),(62,72845492303143909704466573),(69,2877773149089082458118),(79,2687480734119233870130996244634954825531129881),(80,74961887142613322904313953),(90,53199119357155448965939336),(92,62871116281940435107168392),(95,316932297389292599454608867353),(105,8117414157133615882380),(118,693269393656551586287864389642),(122,64383048328715367900954771),(129,465519862336850895076083253388),(136,1414234198319259698),(145,118207768879242),(147,4543799557155107736773363735101585),(153,117659959230615),(154,1288079525166710798),(156,34759975013172765624811534),(162,62870046267198069988769932),(163,73751411801025943633666201),(167,224852074258438),(177,27202970889757340920266758),(184,106114214789273),(185,119859250946183),(189,83571004416057),(199,9150620989088540393569),(200,264946674421302465400360058894),(201,1288063580436119574),(202,1288063580436119566),(203,1288063580436086798),(204,1288063580033433614),(218,594273484292761453870071906366),(220,864776900026572833),(224,34759827421229969580310534),(237,4543774792309250173201555955736712),(239,222104838832168),(249,8966158069548157690003),(262,891425031574052344718489616454),(273,128104447393931),(275,128103306305670),(276,70124486732194071539032209),(280,2140020494574620327942),(302,544755278406032920444406988938),(304,8744693534779314937998),(305,827014676888993628745944915982),(312,96768164479019),(322,4132304886632550826000),(334,1121528812594897041),(341,17833685210871661313736710),(346,128657693171867),(358,1040455771086053545),(364,1819518574713471015),(373,11409866801),(389,1117025211692540064),(392,40380168722264981738463213210089865366),(403,96718788228419618550841369),(409,84629271669755058527059985),(415,1053944576916668455),(426,136901614207129),(428,1116998273120780440),(430,1116994424628682904),(435,1121528811319795872),(437,1414163272303001642),(438,1414163272303001626),(439,1414163272302936090),(440,1414162721943142426),(456,2250764014361208225820),(465,105565801365660),(466,9187347846252058771629),(468,1288077325875019790),(469,544971292731113504),(471,34758831188952051053969430),(481,1040437629479739569),(482,968376736571383955),(490,869295894964731965),(491,220457719136328),(498,109412029908202684592807978),(502,31133197554356918801719306),(503,1089977225179488425),(505,193521630584849),(508,1121523315976626377),(514,8486470663288824971407),(525,1121528813870252208),(527,70428415458710186940809350),(530,12322888959833724805134),(538,32039412254177976394047494),(543,69521315270132644193656966),(545,1080993118621917323),(550,38689205305888334693007386),(559,111611974123661),(560,132505983885488),(564,264946977058585755172139646990),(572,1504246261309063238),(573,1504246261309063182),(574,1504246261309030414),(575,1504245711217672206),(576,8929264587446643253417),(580,7933036814230610911367),(590,279801955150999487070983520271),(598,1089973376754573481),(604,1121528814205788361),(605,116562259992721),(610,123709823328401),(612,132506252378321),(613,1040437629345530039),(614,132506654941329),(618,1080987069898670224),(619,74962293200719306162569384),(632,11812298791),(640,8929206034605582499975),(654,869295894763380881),(657,188022327492678),(658,188022327492630),(659,188022327394326),(660,1540278906820018198),(673,14430077081),(679,708171223601909577270332014624),(681,16711778457),(688,15033663521),(689,1558296054712647706),(690,1558296054712582170),(691,1558295504352788506),(693,1089990971020664967),(704,1837521980522823709),(705,4722776344524556075030),(706,3431499767861029175324),(708,8892384612849502888155),(711,121510733349021),(712,136904767873081),(714,136904298963101),(715,1008926176184057889),(716,1121520016233603229),(717,1585329197751205905),(718,1414163272303001629),(719,38689205287875036433350678),(720,12987052816778052313120),(721,53330676514872),(722,104584701487576381735493665),(723,38688983890908008111407121),(724,72846488553456568914010314),(725,12322906976431257542726),(726,391851654179455002),(729,316941969902793786245742338107),(730,1585337444088905760),(731,12987084341976316379168),(732,12987435648588190588960),(739,7504788693721075031186426613301288),(742,869295345544462493),(756,73753441132045577401852085),(761,7342742365850772844723108072390698),(763,33853797224871843798024232),(764,36271648864101102147436584),(765,891425031574052344718489354278),(770,136904701427881),(773,7121285486749557350567),(776,9150666051479267508390),(786,911167394966457489529921871920),(791,74962256289190918019350625),(793,106115221528733),(795,4021867631414115401768),(802,12885696545),(805,316949224232501738467213377568),(806,13577348635934797389872),(814,132503433461929),(827,102265050898493),(829,1085487920612253835),(832,1675403390463221812),(833,112443752355270242096021554),(836,1053962173263995015),(839,9187568552323835166900),(840,132506722082992),(842,1058472370632253579),(843,1085484072322023622),(858,11409670193),(860,911193387461906544011992899632),(861,28992077886),(868,213856219643910),(869,8486466158039661658246),(870,216055242899462),(871,113811265994887),(872,213308745809960),(873,34456525915544702910005266),(874,222652312666118),(875,224851335921670),(876,224853617901608),(877,1508763056686546982),(878,3481969),(879,3514655),(880,3547451),(881,27717009470),(882,216057524879400),(883,1089973376687194247),(884,3481873),(888,3449113),(889,3514649),(890,3547417),(891,3288653839),(892,3416349),(893,3383583),(897,9150593972441799458873),(898,4722722301327215640593),(899,3910943954999190028298),(900,220455571390504),(901,1013416031379955869),(902,8043708236831950323793),(903,3187015),(904,29319845619332384710590496),(905,3186983),(908,2140056523923073073162),(909,1121502422705299632),(911,114363102224523),(912,3186995),(914,34456525915544701768908806),(915,8486466158036507517062),(916,3383607),(917,46524683763062574848258874891145756689),(918,3449143),(920,3547447),(922,3416379),(924,13872496542762679066649),(925,599232500292500697545736077446),(926,8929174493463661822102),(928,132503433453707),(929,3547457),(930,869298643475431581),(931,3099395317538511470598),(932,3318087),(933,222656742391880),(934,1288077325875019802),(935,16644964481),(936,224306009833544),(937,7896143326083057901707),(938,4422075381112613579962085317804054),(939,3210003717241516040217),(940,1094492919300546707),(942,3383631),(943,103915929821352),(944,38688983890914605919617038),(945,3514703),(946,34457559077345613054541842),(949,614091710067986915769934299283),(951,1396163716999208998),(953,3514711),(955,16711868440),(956,2842911),(958,3514715),(959,4722803382616404246560),(961,1085473625417711761),(963,4722803375468370411537),(965,100616723685511),(966,34155991763780352463994912),(967,127006546518176),(969,70374583222327),(972,9187564043226314358990),(974,1508763056686776390),(975,3481959),(978,34760602292582301121044559),(980,105563586494497),(981,3416427),(982,3481963),(983,200662080110598),(984,129205166981262),(986,8486430072610814091346),(988,1080987070167130256),(990,4722645736836559159318),(991,13614106986401010728977),(992,106114483224733),(993,3416435),(994,3449203),(997,316949224269467305101740195872),(999,114363101438023),(1001,1121528814071259303),(1002,316940156329556390618482655294),(1004,968374537145335946),(1005,100949254004974105169363023),(1006,74962293200719307437859016),(1007,8486344547101800751238),(1008,508960090381475902),(1009,132502963200105),(1010,27918336062),(1011,28186771518),(1012,28455206974),(1013,38689869442725882024812606),(1014,792320313167227029267520159773),(1027,127006546518185),(1035,117659959230487),(1058,123155504037921),(1100,56825306493165181198278796),(1101,10201341985),(1112,123158188490785),(1122,8892199940522950074524),(1125,4722776353870404911121),(1128,1810641),(1129,792320315233275877970132860945),(1130,113813011112078),(1131,2629919),(1132,136902151053472),(1133,1396163716999209010),(1134,113813212446865),(1135,38688024556625685391785998),(1136,3449209),(1137,1008908577555570715),(1138,73450914556265487358607560),(1139,34759975013189258500579342),(1140,1585337444088807456),(1141,1008919579114192929),(1142,1035947773545725979),(1143,2892063),(1144,3088695),(1145,576493741612089370),(1146,576527280542040120),(1147,106113610784921),(1148,576514083986587680),(1149,614076597019353569527541760152),(1150,38689869460746876463071270),(1151,576527279736733752),(1152,9150449851754151936057),(1153,9150666051479267770566),(1154,1040449725315334286),(1155,116562125701262),(1156,1053962173196869770),(1157,3547423),(1158,101167351906439),(1159,28723642430),(1160,576494839311581206),(1161,1121520016971915467),(1162,101167351095319),(1163,102266795728959),(1164,1540294300586926150),(1165,123158188392481),(1166,15200662105623265550368),(1167,8043712770668483002454),(1168,34456489031063754745643026),(1169,11437526296992653131814),(1170,38689574245281106233901082),(1171,16107184249),(1172,1288082823433101326),(1173,1121528814205984944),(1174,127558852821175),(1175,106115288629401),(1176,55314591967526261657600136),(1177,981870486714064929),(1178,3514721),(1179,29319845686888028321480733),(1180,3481935),(1181,1035933474257379361),(1182,10470228001),(1183,18740416487081880051728406),(1184,132502762373262),(1185,2580767),(1186,856725237389638869256136818714),(1187,102814874558598),(1188,7121280983149728497820),(1189,1013431426891784399),(1190,1040449725382910154),(1191,127005875372202),(1192,123709286916303),(1193,12766200861180407021594),(1194,7453281838030795161739),(1195,2629943),(1196,86744670587742212663328790),(1197,14315218372491477352488),(1198,3449175),(1199,2810143),(1200,4759651822669700218905),(1201,2547999),(1202,65890700311981497807740942),(1203,869293695404458123),(1204,1008892084880678937),(1205,127005875388566),(1206,2892119),(1207,123155772473377),(1208,12953485489),(1209,213310893555784),(1210,12953297049),(1211,132504104698040),(1212,284744949599716521441556217878),(1213,2066283061724913516558),(1214,3416411),(1215,2842967),(1216,4243165518152533065754),(1217,136904834941030),(1218,38689574245281106435366974),(1219,123709084794958),(1220,12953460848),(1221,12886179873),(1222,2744607),(1223,8855301943827094438029),(1224,11544100917),(1225,1013423729370775712),(1226,1292565532004139034),(1227,3210048754886386065422),(1228,106114683740217),(1229,8892384600202501554342),(1230,127558852591799),(1231,127005875323022),(1232,123705595469969),(1233,1414180314800414770),(1234,4722659250934311682080),(1235,1085491219147366566),(1236,13208413754460270542886),(1237,8634085096041432768608),(1238,1008926173768187931),(1239,102816149545099),(1240,113812004274315),(1241,9150670557827942449320),(1242,134702658117778),(1243,106115154387086),(1244,1035930179346415643),(1245,576494839311548430),(1246,15089729419809256800296),(1247,16174882992),(1248,8855446075509857976462),(1249,1040445877024596103),(1250,70730204160228680669446282),(1251,8634058125027579117706),(1252,130307833077932),(1253,1085496168627437740),(1254,8892384587557446713513),(1255,851282596570955932),(1256,113812742193233),(1257,1117010369091010712),(1258,1918659564040838266886),(1259,13872528070710057934904),(1260,1630414672786972770),(1261,824250001340702771),(1262,114363102060679),(1263,4685796227187843842192726775226390),(1265,1053944578527314058),(1266,85771571175457),(1267,1558296054712647739),(1268,8892199940523017183388),(1269,132505379938511),(1270,1058466322848465038),(1271,111829881547431942942285874),(1272,12684992654),(1273,11409891470),(1274,11585073225236054728730),(1275,8634008573885799284871),(1276,13355960682153647882282),(1277,9150670556178675007656),(1278,100616656527502),(1279,9664323599),(1280,4543804502870635766708869174296720),(1281,1013428127551553686),(1282,3449191),(1283,1040449725315760270),(1284,123709890977992),(1285,118211594215559),(1286,14832730312),(1287,1085485721589465289),(1288,8855301946026721869968),(1289,23690477627),(1290,15101255884),(1291,1053947873035296801),(1292,8892393616749014556841),(1293,16711950540),(1294,8634112159971199967296),(1295,129203757498507),(1296,1914089222441615402),(1297,1085491219147604166),(1298,106115020226720),(1299,136353804820632),(1300,106115221528736),(1301,123709823721632),(1302,6490985146439753263439996122431520),(1304,614091105900292546737584013479),(1305,69521130762129821019914272),(1306,10551929457416452915225),(1307,828762948898070675),(1308,8486488679886492393677),(1309,1013430876196315281),(1310,576514084791894048),(1311,4722780864068645797914),(1312,10551947485560401297437),(1313,27506161805062804009533446),(1314,34155069322977379325517841),(1315,23879015370797896138178574),(1316,130307833176236),(1317,7505387856700126030729720984199195),(1318,38689205256340490441408534),(1319,1288079525166710806),(1320,27506272503542194532073478),(1321,15101165721),(1322,132502963167313),(1323,7626978365443625745067466073309209),(1324,12766200854579981811803),(1325,9187564044875917402320),(1326,38689205310399632243949594),(1327,10551947470165225160721),(1328,1053956124741918855),(1329,1288061931168702486),(1330,34760417753075173089165338),(1331,927825091357057057),(1332,1040449725517127830),(1333,114363102093451),(1334,8634058125577939419334),(1335,3209985700644520198170),(1336,4722722301327215607825),(1337,576493191252230170),(1338,1085494518957400233),(1339,96718788228417418722279441),(1341,614091105900292572028834799814),(1342,38690090731581227435180057),(1343,114363102478471),(1344,1013416031648391321),(1345,8486466158589753508040),(1346,109413756493959),(1347,16644571265),(1348,123623216985053249566523402),(1349,4317051569790144544820),(1350,13208413754460270772294),(1351,1053965470992777249),(1352,1121523315976364201),(1353,13208386729564038815782),(1354,8560329705974331457736),(1355,127008761307271),(1356,8671005660219488985293),(1357,71032878418060948539039944),(1358,131957033582759),(1359,1558296054712582203),(1360,1085497266327126161),(1361,5030617005654120920731282910216344),(1362,26297235985448724523532298),(1363,1121528814205984976),(1364,1085496168560328873),(1365,10551893428619433951249),(1366,118211392749703),(1367,14631461015),(1368,1013430326641533073),(1369,123708816728209),(1370,576493741612023834),(1371,3578961118364252373021),(1372,186368428949510),(1373,118211393020039),(1374,986402681496641678),(1375,128105521250476),(1376,106115489857593),(1378,4888640139939974774716667598012592),(1379,842273747645841542),(1380,106115489988665),(1381,96768433021074),(1382,3210102798081444683790),(1383,1085473625619144864),(1385,75264524642109967228846280),(1386,544757697290793403921059741836),(1387,127005405356167),(1388,1121528814205608112),(1389,4132561606655254822952),(1390,827016490425324027076103684110),(1391,1085494518957547718),(1392,1085494518957662409),(1393,1842015679511912458),(1394,1085473625686122641),(1395,132506990485703),(1396,1085495067505336465),(1397,12619077196526933065735),(1398,1013430876330262673),(1399,1504253408134668358),(1400,130305953980587),(1401,106115489833105),(1402,1085473625417687185),(1403,62871706699349633019265160),(1404,1630361895557636173),(1405,127008761372807),(1406,127008761258150),(1407,1089975025887764626),(1408,124524082079557739037982752),(1409,1085491220020101280),(1410,16107700353),(1412,10551893430270714658833),(1413,1085491220020125856),(1414,1085496168560591049),(1415,9187347847351838892209),(1416,16174817343),(1417,8929061901822569136274),(1418,9187564032779745624237),(1419,16711868620),(1420,1121523315976560841),(1421,1044962122311319758),(1422,1121502421899804825),(1423,1121528814138884321),(1424,4722888963654916128830),(1425,842273746773524627),(1426,9187528014429362249878),(1427,554663029812921475432974958618),(1428,132506990280785),(1429,132506856513737),(1430,1288059731944095769),(1431,106115422945453),(1432,9187564043773251289260),(1433,1044962122311327951),(1434,1035945575999725770),(1435,13208386729564038815814),(1436,16107962497),(1437,13208413748962376736809),(1438,8265109719003764891705),(1439,1612398074985767010),(1440,1121502422705299616),(1441,14832722120),(1442,127006881923177),(1443,1085496168627699915),(1444,9187564043225576104141),(1445,1058460275534569670),(1446,9187564044874642219212),(1447,136354475983053),(1448,10551947485560669921312),(1449,837748700830187535),(1450,1085481872359006368),(1451,113812742193227),(1452,133606837706953),(1453,544759813907237043329574289551),(1454,1040455772629557383),(1455,1044962121035997319),(1456,133055538421906),(1457,1040449725315375251),(1458,1117015860943790113),(1459,11437499272096421175318),(1460,936862535436583047),(1461,1540294300586926102),(1462,12322934001327489499150),(1463,27808651550416138681237526),(1464,100949475365900790123339790),(1465,2066283061724913541134),(1466,12765628834750780792858),(1467,8892375600151817486536),(1468,1121528813870399686),(1469,136904298864847),(1470,1121529363692978356),(1471,1121523863249158325),(1472,8929075413172348158118),(1473,1116992773347090489),(1474,579421832554398342737652990090),(1475,968387729405624455),(1476,73753441132045577401852082),(1477,224854087524358),(1478,123709890822301),(1479,129206509478033),(1480,8744693553474032943246),(1481,10551929455767185498137),(1482,10552519480646496944142),(1483,132502560841870),(1484,113813011087499),(1486,8486322022508338987142),(1487,1035927981263011974),(1488,109412816633991),(1489,1053944579198648486),(1490,132502292406414),(1491,1085496716772638891),(1492,869291496448458905),(1493,106114214731921),(1494,106115020071065),(1495,106114483200145),(1496,8117409665079062012051),(1497,1288061932712206361),(1498,28723388481),(1499,106115557032093),(1500,1049465169229701254),(1501,127005405561001),(1502,869298644482097320),(1503,106115557187752),(1504,10551947471814962421774),(1505,1040448076048335047),(1506,113809252540550),(1507,12987016787981905813536),(1508,11409670183),(1509,118209782145162),(1510,544988886594994208),(1511,2213875024314650247182),(1512,13892731023),(1513,1103514961828012178),(1514,1089998118115131558),(1515,38689869460746876731506730),(1516,4722884429816101527578),(1517,128648968003659),(1518,113809588109455),(1519,98416425255046),(1520,74962256289160680576630840),(1521,127005942538390),(1522,968391031765778567),(1523,1040455773166624934),(1524,968382784086392978),(1525,72543814313632103021019278),(1526,11437499272096421175334),(1527,118211661652110),(1528,936862535705018507),(1529,1044962121573064870),(1530,127008760782983),(1531,1085496166949920910),(1532,1121528813870399654),(1533,1053963823470960778),(1534,1049465171377447046),(1535,126458200121478),(1536,15717511525130361974661126),(1537,188022327492663),(1538,111225898279992691517685777),(1539,132506923147406),(1540,118209782366343),(1541,927843788289327131),(1542,1080966175620202523),(1543,4722911480553876734008),(1544,132504104640691),(1545,70729134154481967786213514),(1546,103371644061172647355605014),(1547,1491007),(1548,9187564022332975931565),(1549,8892272009660383592600),(1550,56826413423925238221193362),(1551,102815814008966),(1552,10552519480646496944150),(1553,1572927),(1554,8892199941072773054630),(1555,8523413693231168536710),(1556,1094503917571063974),(1557,12416532649),(1558,5030631860934444735308793803636880),(1559,837764649587949706),(1560,1080977169931051089),(1561,119857237205085),(1562,4722776344522744111118),(1563,1288061930967343126),(1564,136355080093864),(1565,1085495068646342832),(1566,4722875442959154135072),(1567,990912328840593562),(1568,1035929631335964806),(1569,13577312602188029632529),(1570,128759063745547435294624661513),(1571,8301958174457740894356),(1572,1121528814071316649),(1573,136902151184556),(1574,130307229147339),(1575,515045625707264121355249123353),(1576,7600878270131204579382),(1577,56826413423925238221193367),(1578,8486321992267675230262),(1579,869297544769216672),(1580,27506272503543844001349638),(1581,102815478538382),(1582,7121285482899320234127),(1583,103916399698089),(1584,995390085313699978),(1585,123159933321309),(1587,127008761053319),(1588,96768365830279),(1589,127558852501670),(1590,127005942538416),(1591,9187577558973266985127),(1592,75264561576132708304060583),(1593,74960522106096258035064984),(1594,128655344214185),(1595,1085496168560730313),(1596,15827662233700365713425),(1597,1121529364297031849),(1598,128106460790951),(1600,132505379938449),(1601,932346290217812134),(1602,136355549880488),(1603,16108036281),(1604,136904701657257),(1605,65894353330339971014918343),(1606,235851083202582),(1607,981896331680506002),(1608,123708951314577),(1609,16644833409),(1610,15033958529),(1611,1121502422369714342),(1612,9187564042676491477199),(1613,106115154387104),(1614,8892344057359823642785),(1615,1103483076057931942),(1616,7160270015548703589711796578672654),(1618,11812520075),(1619,8929061902373466046630),(1620,1094475326778867880),(1621,15101141145),(1622,128104917180558),(1623,15637749902),(1624,8634058125027780444298),(1625,113259362132049),(1626,1121520015226929305),(1628,1013430876867518624),(1630,123159665287320),(1631,7600761199081552486428),(1632,1067481767030948006),(1633,869298094457921712),(1635,16242204859),(1637,74962293200719305290121384),(1638,11811479567),(1640,126457662332999),(1642,8523413690482456576143),(1644,9150670557824788332711),(1645,101167351849095),(1646,130304611582118),(1647,9187577558970179969191),(1648,4746653365566915461945481910894726),(1649,69521130766643865874161798),(1650,9187577558970179969174),(1651,515045625596326953934933082138),(1652,96767426314379),(1655,136354877808745),(1656,114363102445713),(1657,1992482571333195325446),(1658,8265069165717538734161),(1659,828762948898177171),(1660,1121523862846480534),(1663,129666223386726832070721558),(1665,13355924648408021327914),(1667,968375087236792473),(1668,927838291402875024),(1669,123709890945181),(1671,129204428841126),(1674,1523775),(1675,132504104665149),(1678,9150666051479267631272),(1679,842273747646120104),(1680,869298644482187431),(1681,869298094524948647),(1682,2250764014361141116938),(1683,136902151209129),(1684,108203325485551235583762502),(1686,13872496542763753201720),(1687,1841985993033531402),(1689,6899906541816393212043),(1690,981868291314892833),(1691,6899911046515666509959),(1692,279803768429039432424491483185),(1693,896299898865074310),(1694,128104514527398),(1695,1121520012408012934),(1696,1085481873164337325),(1697,6936818046012461760659),(1698,106114953068710),(1699,968375087236792467),(1700,127005942538418),(1701,8523238036351483216022),(1702,1085495068646301872),(1703,127006546411689),(1704,986391134543888539),(1705,1013416031379914905),(1706,1013416030842986649),(1707,130304208887976),(1708,136901614297260),(1709,85772108693537),(1710,119857236893723),(1712,8486484121854260568154),(1713,8265123242997524987979),(1714,11811512359),(1717,8633913992795328405639),(1718,837755298705260571),(1720,963872585039691799),(1721,1085495067438088337),(1722,10551947471814760996878),(1725,11806492703664571342873),(1727,123709890470041),(1728,106115489857681),(1729,869297544030847121),(1731,2351385),(1732,15975425339125202829350),(1733,828762947891437703),(1734,6863017558368784269427),(1735,9150666051479267491982),(1736,114363102445583),(1737,1914089222441812010),(1738,113811266027659),(1739,8634008573884658434183),(1741,213858971246598),(1742,1121530463808970936),(1743,75264524655624065786445995),(1744,1085497267669303441),(1745,132503232192680),(1746,16174710961),(1748,136905372737745),(1750,11812519951),(1751,8486515704233438339277),(1752,9187564043226247192752),(1753,106114751635609),(1754,96768432914471),(1755,96768432070671),(1758,213858702778378),(1759,123709085573273),(1762,162181455118376),(1763,1121528813467697312),(1764,8633990559486484725902),(1766,10588949045255738941466),(1767,132505983910064),(1768,2176950012070290743302),(1769,1121502422705283232),(1770,1121520016233332893),(1771,1085491220019650705),(1772,1013430876330533009),(1774,1288112512663248928),(1775,72845455256526777952116878),(1776,616568195199875894978893209767),(1777,75264561576132708304052391),(1779,8633913996643887579305),(1781,1612380482799722566),(1782,1639371844329496620),(1785,103916131229862),(1787,103916399558813),(1788,1121528812326486185),(1789,9187564019033702752425),(1792,14314966166514163875880),(1793,27203745788116975902408719),(1794,1121528813870096557),(1795,11342585991),(1796,113810863341703),(1798,75264635291046463315312792),(1799,95119165497486),(1800,102815948218510),(1801,1292596321081548822),(1802,1540340481685938263),(1803,9150404794861318774800),(1804,8265136755452319170704),(1807,981902378725490711),(1810,837769592356388891),(1811,55617266144289887205113992),(1812,123709756219537),(1815,9150512902143969075257),(1816,1085496168627544240),(1817,1121529913448792245),(1821,1085491220019675289),(1822,98967926169768),(1825,869298093987930257),(1827,1288131754116513806),(1828,1085473625417654417),(1829,86441110967265246738358289),(1831,837755302261776400),(1832,105563317608481),(1834,85772108308513),(1835,1117012566838542363),(1836,5801279234161369998748403662045216),(1837,72846488427326089379152024),(1838,1121502421430018193),(1840,8486484108109022879815),(1841,8929075414271926919334),(1845,1288149352677900302),(1846,1085495066498629805),(1847,14630215707),(1848,14631256091),(1850,8117553796212875042955),(1851,9150666051479267893455),(1857,1085496168560468137),(1858,13826056343),(1859,981886983817609243),(1860,616567288431679147526644490420),(1861,6936745975222539288715),(1863,1040455770616176806),(1866,131951059804241),(1868,986402131471908998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456284,get4 s2456284 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456284 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0e1f3879d08fd 0x9646685470049 0xeea1e4c1a50fed 0x214a1ddc6b70cee) (w 0x173c46185e9013e 0x22a414581e70d4e 0x22f444783e7104a 0x21f441e81b3113a)) (q (w 0x2cd4304869f0d46 0x119c5538dcf0cb2 0x2d0c50d8b8d104a 0x94466854d0aa2) (w 0x27e01285bb0a7a 0x198a2d7c95f0a51 0x17a60f0821f1492 0x27c331c54d1411))) (q (q (w 0xa541e94025804a 0x9cc0118202813f 0x1eee6d88c988f3b 0xf6137803d04e5) (w 0x98e2168263112d 0x27860c98a4f1ad9 0x65a517c53d1139 0x384c51a4a79810a)) (q (w 0x209444e88a91587 0x74c0cd86b7119a 0x1ac441e88a902aa 0x1aac0e98817039a) (w 0xc84018813a95a3 0x193c12685f88277 0x10dc4a643218ca2 0x23be47785b68bf3)))) (q (q (q (w 0x17f435787d318d5 0x2c1e13c8c6c8fa7 0xefc1de8b9b862e 0x309c11c85d298cb) (w 0x2b5e1448ad704de 0x15345f180290805 0x309a63fc3450c0a 0x329c127878b198e)) (q (w 0x93e0fe8be318da 0x193a15ec2bd1a8d 0x1e243db85b708ae 0x18fc0374457894e) (w 0x12542bc85b680df 0x328e4c6847c894f 0x652210c4210c19 0x87c2564ca782a6))) (q (q (w 0xcec64f8d9c996f 0xc0038130993f 0x1bec3c488e89977 0x141c0678746998b) (w 0x143c0618746819f 0x332627b8a688a1f 0x7e430083430451 0x2a9c12d841a83f3)) (q (w 0x96e39182b68453 0x42409f80c30325 0xade05881868187 0x6621a1cdcf0b81) (w 0x242c35d4723829a 0x33a2669c199199f 0x1cc43b74cd7800e 0x33ae3a186ba99d3))))) (q (q (q (q (w 0x33b637f872d0edd 0x21ba67dc1fb0f61 0x38245e24cfd96d6 0x34160d288129a03) (w 0x271a686c3e1138d 0x1f40314d1184d6 0x7ec563407d891a 0x17aa689c313061e)) (q (w 0xac4e34d1983fa 0x13ec08280e49a37 0x34ae2718a3e820b 0x29ba698c5af0331) (w 0x24626afc2af02a6 0x138c2b34d678ee6 0x159c1178a509ad3 0x15fc39a897d06de))) (q (q (w 0x11a437e83e907c6 0x1adc0428aab148e 0x23026b6c42d02aa 0x1de42b348c18b8a) (w 0x69c0878ac28ef3 0x2cda561c551104a 0x174c58d4b378f3e 0x28cc58fc5fd163e)) (q (w 0x35be2a8853d0d6e 0x2cfa511cc4f1445 0x1fc3b889070f3e 0x260c4738b6b0b8a) (w 0x230c5a388a90bda 0x35bc51184391226 0x3754559819b021e 0x9433286470d6e)))) (q (q (q (w 0x209429e889d0a8e 0x2a1c50d84c30aa2 0x2b0a3b8cc95160a 0x288c48988a902aa) (w 0x14f444e80250d6e 0x6cc5828a1b0986 0x15444128771107a 0x244e43e8c95150e)) (q (w 0x171443486af1185 0x17b44c087b51aba 0x196427188bd19a2 0x282423388a9154e) (w 0x22742a680250aea 0x2a1c50d84c30a7a 0x244c3b88c95160a 0x11b405781d688cf))) (q (q (w 0x130c2e085510cbe 0x32545828a871436 0x1e8c4858b92815f 0x20940d985ed0bae) (w 0x1ac443485c50aa2 0x18ec46187a51152 0x18c458280251436 0x14f444e8cd1015e)) (q (w 0x119c45e8c95150e 0x20f443e8913111e 0x5344b041d78ee2 0x20943b8883d0366) (w 0x14f444e887d0aa2 0x19a24b0cc95150e 0x1d0c3e183bb0b22 0x136c29187750eda)))))) (q (q (q (q (q (w 0x1a4413c89610ae6 0x171445486b103ae 0x18c431d88c30f4a 0x9445e8cd1015e) (w 0x20f40d9853d113a 0x21f42a888250ee2 0x286c2338913111e 0x2c7c64a8b05150e)) (q (w 0x14f458280250cca 0x2be4898c95150e 0x92402287af0c71 0x1eac57586170c3a) (w 0x1e843cd87630ee6 0x1ed42eb82c309ce 0x230c2e286590bda 0x223c2258647004a))) (q (q (w 0x2a9c66888bd084e 0x286c26180af08ba 0x2a1c29e889d160a 0x29920d9c913192a) (w 0x6cc35688a902aa 0x109c22e8aa7117a 0x20f4489888f015e 0x14f444e80250ee2)) (q (w 0x2c145438a1b0986 0x35744344025992a 0x6ce60381e6815f 0x1adc0428ca314f1) (w 0xc04b8ce283af 0x2a9c54c42c38482 0xeee25c89eb07be 0x218a233c79d04dd)))) (q (q (q (w 0x1de45204591855e 0xac4f1463982aa 0x19a64af85248cb3 0x2c5c5ff86891669) (w 0x2e0c480468994da 0x14c030846c8edb 0x149462c847a80a7 0xfa41f1895d1272)) (q (w 0x65c0eb86ff0e02 0x75a1f1c0850d6e 0x263455541d7821e 0xf9c0eb477188f6) (w 0x39440d388708eeb 0x5843bc81348f37 0x1e763718b008ef3 0x14a23d0c94306dd))) (q (q (w 0x1fb441947a589c6 0x1ebe012887110ba 0x1ed661089e110b5 0x212440d89ad017d) (w 0xef205fc02510e2 0x1fc4f8490199d6 0x2a5420a85e29227 0x257e18f876e882b)) (q (w 0x258632886e30f6d 0x18324c0ce2f10d5 0x8e470749838a9a 0x27860d38a34931b) (w 0x20b2511c7730a51 0x98c23d4a418342 0x7c4652809a84c7 0x7342e649b7936e))))) (q (q (q (q (w 0x66423b85288b9b 0x5545964a658ace 0x1c160cf8704950f 0x197a54cc39715e5) (w 0x2ea45df4aa78982 0x288651087e89557 0x2b0e6558b8d1c75 0xde01b81251261)) (q (w 0x38ca498c2e716fd 0x1eb43f44aeb8696 0x7d47478bba9603 0x17643cf87e8960b) (w 0x123c21b8bc2963f 0xb2a596c4bb091a 0x12bc2db40e381c6 0xb4e16986d296ff))) (q (q (w 0x3822369c4a111d1 0x120c2f34ba983fe 0x17da2f3c2750cc2 0x9a424645f78426) (w 0x71c5614c07968e 0x17ee17b85fa9587 0x123a610c763121d 0x10b45104c4f84d2)) (q (w 0x65c08c814e9443 0xd244bb4c59832a 0x328e2168566992b 0x211c421884d09c6) (w 0x1dec4ae8c0299c7 0x392c413477b89c6 0x66c0ea81cd0fe6 0x35be22d848699d7)))) (q (q (q (w 0x27526bbca8d10e5 0xdbc0228011045a 0x243c36f8911032a 0x35e61d887e50e6a) (w 0x4fa3b8c0850ee1 0x32c06381931b0e 0x30843ed4d7d89da 0x1cfc3e88a568fb7)) (q (w 0x361e10f8e3c9b0b 0x2daa6ccc3d1079e 0x26924b6c8e912da 0x32344874da78506) (w 0x27526d5c3e7191b 0x844006824b05b6 0x5041e080c3027e 0x9fc4ad40c3832e))) (q (q (w 0x8461df83bd04f6 0x123c13fc4171685 0x9fc2e042db891a 0x9213fc48d091e) (w 0x43c09e44179452 0x30c4216877092b7 0x201640288bf1112 0x1fb61d681a10fd9)) (q (w 0x724eacd231a85 0x30c1de4a298e9e 0x36c61778cde8187 0x36e60128c230fc9) (w 0xb6a499c93310dd 0x12fc2e084bf012a 0x2c06580861c9b77 0x370648c8e1f0a4d))))))) (q (q (q (q (q (q (w 0x370e433831f10a9 0x20c64188a9f1051 0x372e452816110c5 0x1b226edce5110e1) (w 0xabc5394de5808e 0x1fbc19288089bd3 0x2d0458783d29bdf 0xa445dd4b0f8682)) (q (w 0x1a940f184209be3 0x18ec1dd4df59d12 0x37f61c281de8777 0xc6c1c38dd10329) (w 0x269448581190632 0x9435d89bb0f3a 0xe143684dff876a 0x382e0c68dbd06da))) (q (q (w 0x24443de8d9b1c01 0x1aec37082ab1c16 0x224700c3b5004a 0x37fc1c3831b010e) (w 0x1b8c39f83bf0782 0xef21dfc3b5004a 0x81c10782fb06c6 0x8ca6ffc3b5004a)) (q (w 0x116457b42338e3a 0xec408685828e3b 0x52c2118a0c95ef 0xade05982b68847) (w 0x11840368cd702fd 0x28dc0a185530012 0x373e4688dce941b 0x32ca705c6a91711)))) (q (q (q (w 0x2e9c05c82410e3e 0x94450988e90926 0xb9c1778cdf06c2 0x9412881f103ce) (w 0x223a05cc3610746 0x197c22e848b1b56 0x286c44e8bfd0986 0xec401288bd0a7a)) (q (w 0x22d40df80b89427 0x283441282271426 0x24c417683610746 0xc3c08382ef19be) (w 0x7c40f382e705c2 0x2c7a05cc87d04a2 0xeb446688c30b8a 0x2e443486ab047a))) (q (q (w 0x7a445e802510fa 0x7c40f389310bda 0x1d5c44e40b984a2 0x30da0dfc0090256) (w 0x17142ec87a31216 0x230c2e78e0b119a 0x50c41281bf047e 0xe745128869107a)) (q (w 0x17b408380b9177e 0xb841778931061e 0x7a40f881e705ce 0x94411588bd0706) (w 0x35141d040b984ea 0x2df20dfc1e703e2 0x7c40df82c71a7a 0x2cbc0f341bf83ce))))) (q (q (q (q (w 0x6fa113c3050576 0x89c0f08d2706e6 0x2df20dfc3050576 0xc1415d82c70446) (w 0x30c467a42238612 0x65c38086dd0ca2 0x9e44648c6b0bda 0x1fc0838c6d0d1e)) (q (w 0x246c6118025012e 0x10845be4227811a 0xc141b9c2bb058e 0x1e8e6d1826e8747) (w 0xb1c11182270746 0x8ec18483050576 0x19743d141bf837e 0x14f412742278576))) (q (q (w 0xaec16381e706e6 0xc2411d8305044e 0x6fe04b81bf0446 0x21fa111c37b04ed) (w 0x222c443888513de 0x6a440e424f9102 0x1e6c40d43739156 0x26ac45543a39ca2)) (q (w 0x1e8e18482228f37 0x223a182c30519b6 0x2324412880b148a 0x26ae5598a1a9117) (w 0x2b1a3d2c3e70f49 0x33f44364305860a 0x2c5c2a98130941b 0x123c2df89c09427)))) (q (q (q (w 0x2c7e2bd877e948b 0x6fe18281bf0f45 0xc166188cf5115d 0x122a3d1c52f080d) (w 0x43c40d4cb388ca 0xd143048b7c99fb 0xc4c6a58de29a7b 0xb1c0f383451a7a)) (q (w 0x65a163c1bf0576 0x25c03f8c3111de 0x329c41e48ef943e 0x333c09a4d3d90d2) (w 0x160e1d885829a8b 0x1fa436e86b91191 0x2e4c4a189a28d73 0x206c4498833113e))) (q (q (w 0x152c1ab489390ba 0x79414e86851b3a 0x36a4114435783c2 0x268e252847c9287) (w 0x352e19d86871b39 0xcec15f86871711 0x2e2634f8b889b47 0x309c0018bf5185d)) (q (w 0xa4c1e94e0b83fa 0x13242ab4e0f83aa 0x367420d8519137e 0x334e1d98cd29c27) (w 0x2a6e4a88b691535 0x1c9e02e899f0e4d 0x2da60a18d3b1489 0xf3401382690526)))))) (q (q (q (q (q (w 0xc1c5888393079e 0x7f46384d3b9846 0x34ec3558e1b803a 0x308c58886b701b2) (w 0x386a69dc307111e 0x34ec35583810726 0xc246118b110d6e 0x348c1bb8d3b860e)) (q (w 0xc1e61183071a76 0x308c35b8c970039 0x1adc0df801c9a47 0xc1c6914d3b9846) (w 0x2dec4ee43079a76 0x14bc5ff49dd9a7e 0x305c1838d149a47 0xc4c6f0830e860f))) (q (q (w 0x741a08ce517c6 0x182c1874d3b8d56 0x2c4469d460b8626 0x1adc6118c17060e) (w 0xb943398e889a77 0xd046728be3061e 0xc1c60b8d3b003a 0xc1e35b8c231622)) (q (w 0x33945f186731bc5 0x741a08313061e 0x34ee6f381e699cb 0x34ec4f8807f1375) (w 0x1a9c35485cf1b46 0xf4c0cd8c6d020e 0x378600e8341079a 0x398c66f82ef1d11)))) (q (q (q (w 0xd0463683cd1bc2 0x2ffc4834de1803a 0x379c6a38b689bcf 0x3a24177868b1682) (w 0xc240fe8cdf04d2 0xa4c00e8341004e 0x29140148b689bcf 0x398c06d8b4117ba)) (q (w 0x741a08de7192e 0x1a1c4b84b698526 0x2da46548c9719be 0x223c6f0828d050e) (w 0x741a0830719ca 0x124422c848e96d3 0x2ce41a08e0e97bb 0x337e5b4874f16d2))) (q (q (w 0x7840e683a71a4d 0x33965b48b3903c6 0x151c44789510b31 0x2da459c8ce51292) (w 0x2da43a7833d03c6 0x349e3a78b6899cb 0x265c292844b07d9 0x22745e7822f0d12)) (q (w 0x1bfc095810712ba 0x391c0048951061e 0x1fc04b86850ce6 0xe0c4f88c6f03f6) (w 0x66c4618d5d1152 0x1a9c35483cd1906 0x3a244b884170c66 0x2094434834103ce))))) (q (q (q (q (w 0xfb645e8b390aa2 0xafc5758a9d192d 0x230c21c8a1a8d13 0x1bfc50285dd0b8a) (w 0x123c24683e114c6 0x1c6c4a8810704d2 0x378c177868b061e 0x22f41a081e918de)) (q (w 0x1a2446685cd107a 0x325c1728df48bbb 0x20f40d886890bba 0x21a41a083ed0b9a) (w 0xfb659c8551104a 0x2f8c64b80db13b9 0x2ce41a083ed03fa 0x3394693888f1016))) (q (q (w 0xfb61838b6919be 0x177619b8df3079d 0x27a4eecc930039 0x2454479409f8682) (w 0x7f44fd49159222 0x79c1a08d4d134e 0x324c14a8337067a 0x76219ec341003a)) (q (w 0x50c3d18c1b19e2 0xe740fd830f0c0e 0x25dc6f98c111262 0xa5419e8c6d07a6) (w 0x12cc2a947a393ba 0x18cc12f865f1cb6 0x25dc4ee87a303ce 0x1e8e14a833d07a6)))) (q (q (q (w 0x7c469d86a71701 0x25dc3d181e303c2 0x27ea3d1c295067a 0x197c6a6863b1436) (w 0x2e2435949a7897a 0x269c2e78ccb0f76 0x97c46281e71822 0x12f46a681cd0cbe)) (q (w 0x25dc1e98c6d0f46 0xfb414a888f067a 0xe040a6891087db 0x79c1c98cc304ca) (w 0xb1c083830d03e2 0x2c3c0cd8b2f0c16 0xc1c4ee8b390682 0x350c69f47a387da))) (q (q (w 0x79c1c98cc304ca 0x6fc18681f103f6 0x28a41a08b2f0c16 0x1e8e3d183ed0f77) (w 0x325c0dfc1bf0625 0xddc32e49a78682 0x1e8c1f68977177e 0x1e8c19e888e87db)) (q (w 0x136c291433d87da 0x21e44f7886e87db 0x1e8e43a887310da 0xd140dfc1bf0619) (w 0xd3c1e5486d83ee 0x67c3fb429f853e 0x308a43cc9e51056 0x73c14f49e59622)))))))) (q (q (q (q (q (q (q (w 0x27ee0ce8b92853f 0x10fa51bc339146d 0xa8c0fc443f800a 0x2a76625802483f3) (w 0x2782588c6c316fd 0xec465343ad875a 0x1b4e36186d293c3 0x115a050c6bf0141)) (q (w 0x7446dd44578d86 0x1b0636088d283a3 0x16ca469c3b1156d 0xecc49f45b38d8e) (w 0x17a611285e8927f 0x923bac1a50ee9 0x15c3934ab795a2 0x1c9e1d88a3c80af))) (q (q (w 0x319209cc10f0271 0xecc62c46c58d8a 0x2b4628f8dc08767 0x29a2325c6c70c95) (w 0x1afc31243118622 0x1b1e4938be08c4b 0x1caa493c19f1ad9 0x1afc35c41b18362)) (q (w 0x1cae0148d228d73 0x2825b4ca9d0e9d 0x2efc01240a18d26 0x1af635e8c0e96ff) (w 0x15a347c1e50d1d 0x67409c40578006 0x2e063618c3c8273 0xc425c4c3071cb1)))) (q (q (q (w 0xa344db431187f6 0x1b1e34986c6936f 0x2cc25c9c3e10a51 0xd5c4e44be18bfa) (w 0x36b21abc92b0836 0x1adc51949c984f2 0x1d3c14a8dce981f 0x7546074c1b803a)) (q (w 0x79a607c19b03a6 0x2a5432b8a251c16 0xcf42378b0b0b82 0x3a0c63b86b11836) (w 0x1d3c35686a90ba6 0x382a61ec9dd003a 0xa6c32f863f142a 0x31b262cc33d08de))) (q (q (w 0x31640f383371312 0x1ac43238c3d0b7e 0x1aa435685d31d06 0xcde4ee801d0e9e) (w 0x152424987751049 0x2c2c58185c1113a 0x1524267880a8a93 0x262461d45498b82)) (q (w 0x14ec30785350c8e 0x734462846f181e 0x1d3c19b88bd0a92 0x277400e833d1836) (w 0x253c60743378d62 0x277419e846f04aa 0x152600e874f0536 0x2140878b290321))))) (q (q (q (q (w 0x20f4405889d1186 0x74c0cd88a9104a 0xa6c2a481d5039a 0xcdc4ee801d0e9e) (w 0x350450a4191867a 0xa6c4ee85bf0322 0x22720c8c01d0e9e 0x4e6412883d0272)) (q (w 0x18f42a4c5bf0cbd 0x1d3c4ee829b0322 0x15f43a54191803a 0x18ec50a429b8afe) (w 0x79c6618df319b2 0x6444ee81cd118a 0x1d3a0c8c01d0e9e 0x1aca3a5c01d052a))) (q (q (w 0x199419b874b0322 0xfac26588bc8323 0x10407686c9062e 0x41c096812b0012) (w 0x25cc26d84e90a66 0x1bc424f83e10ace 0x291c2bf857d12fa 0x11a437e86ff0ee2)) (q (w 0x230c0aa8bc1085a 0x1abc412883d1016 0x74c0cd833d0322 0x1adc4ee81d5039a) (w 0x3b619b801d1152 0x5e4355838d10d1 0x4f419580a303be 0x4240638d7d0666)))) (q (q (q (w 0xf5c14d87650ece 0x25f4378849f0ace 0x1dc42bf857d0df2 0x10b423486fd0dfe) (w 0x202c46181551782 0x1a9c4678825107a 0x66c19e80ed119a 0x27740ea81cd03a6)) (q (w 0xcdc00e88a90d6e 0x8bc02640a38a3e 0x230c4348a5100ca 0x126424f847107d2) (w 0xf8c4cb86a70d56 0x43c56688cd0dfa 0x227409c81551782 0x2140518825107a))) (q (q (w 0x7435b88a91016 0x74c0cd8337067a 0x764ee81d5039a 0x98c23e8e611121) (w 0x1960878818809b 0x28e14389f107a1 0x76514801d0615 0x1ff44528b711141)) (q (w 0x12943ba40c79122 0x15440ea88251016 0x1b0c00e833d116a 0xbbc63785dc81db) (w 0x3b45878b411292 0x5d400e83410baa 0x1ccc19a813e81db 0x19c60086e501d2)))))) (q (q (q (q (q (w 0xb3c63f81e680cf 0x2a4053803100ce 0x75c37886e907d2 0x129458386ff0e02) (w 0x754405810f032e 0x1544412878f0336 0xed417a88b5117a 0xd04349833d08de)) (q (w 0x147c36186b7003a 0xb4409f40e981da 0x43c0a9838b06da 0x132c43440eb81d6) (w 0x29c018806701d6 0x1cd437886e90152 0x1bf437f870107d2 0x1294583819703ae))) (q (q (w 0x754412880b021e 0x66c45a88bd0aa2 0xbd407680e9082e 0xd04349833d076a) (w 0xc636186b7003a 0xc400e8a2f1671 0x22d40ea89fe8063 0x1772053c33d00cf)) (q (w 0x2d044a480a99b62 0x1b0c00e8341014e 0x29c0338b0e814f 0x7419e86c30062) (w 0x326a018c8c902ea 0x2ce4018883d039a 0x19c20b81e680cf 0x2ce441e81cd0b9a)))) (q (q (q (w 0xc600e83410062 0xf4c12b80a903cd 0x326c00e8b410682 0xcf453887fa80cf) (w 0x20044dc8704814f 0xc40538dab106a 0xcf40e681d50336 0x19e033801d0a7a)) (q (w 0xc4c6f1867318dd 0xd040338107061e 0x278a033cd15003a 0x29e3c585eb0c52) (w 0x34fc742800319b6 0x7f46a48be301b6 0x741a0833d08de 0x2ef438d406780ce))) (q (q (w 0x19a054c01d074a 0xa405340678f76 0x2f8c4d38bdf19b6 0x741a081fd1a92) (w 0x1a9c4da8df4814f 0xc4c06d89a7014e 0x3a600e8341192e 0xfbc17284210d49)) (q (w 0x325c05383411d12 0x1c6a075c01d134e 0x336c07489711826 0x3ac34489a70682) (w 0x36c004801d014e 0x741a08c970626 0x22d46508bc681d3 0xc3c00488c90256))))) (q (q (q (q (w 0x18cc33986a918c6 0xbbc0cd8d3b18e2 0x9a438d83d30152 0x7ec0f8833d00fe) (w 0x29c1a080e918de 0x1c6a075c01d00ce 0x1a240f3828713e2 0x29c07481f1003a)) (q (w 0xec453840eb81d6 0x244ea88691016 0xf34083819b0526 0x378c177830f1682) (w 0xcf401880eb18e2 0x74053834118de 0x227a075c0e903f6 0x66c3ff885d1196))) (q (q (w 0x4e61d8875481db 0x219442c896d10b5 0x66c0838d470272 0xc3c5a080ed1862) (w 0xa4c01886ad1bc6 0x1abc74482ef079a 0x3a463780eb0d4e 0x741a08067014e)) (q (w 0x7ec004833d08de 0x108467c40a781d2 0x3a240f189bb020e 0x3a6018801d0682) (w 0x227c6b181610ee1 0x22b435483b108de 0x2141d880e90d4e 0x22bc3ff885d19ea)))) (q (q (q (w 0x3ae19e846f00ce 0xec4076c6a901d1 0x3a209cc33d010a 0x308402640e98762) (w 0x5e63c486d2809b 0x22a20c8c33d0eba 0x2db40ebc8c3085a 0x4e407486a70322)) (q (w 0x4e619e808501d6 0x22946e586a71009 0xec4075846f01d2 0x3b409c833d010a) (w 0x202c1d8833d010a 0x50c0ec40e990d2 0x2cbc0f881e71a66 0x2c3c053823b0c16))) (q (q (w 0xd0407481bf00ce 0xa4c05440e9803a 0x741a081bf03e2 0xbbc4b340eb81d2) (w 0x23463781f101db 0xd04149871b014e 0xe9a09cc0e9003a 0x4e46f9826d046e)) (q (w 0x23438d83d30392 0x29c00e83410526 0x3b2074c0eb01d2 0x3ae6378269042e) (w 0xf4c07585dd12e1 0xd04074819b1682 0x3012074c0a7003a 0x1ffc40d889f0f7e))))))) (q (q (q (q (q (q (w 0x23ba075c8af10ba 0x3ac3c688630762 0x284c027846d0aea 0x187c31386ad143e) (w 0x3a142f685eb0ba6 0x1354352819b0286 0xa4c4da8ca91682 0x201c13c82870786)) (q (w 0x269c189810718da 0xd0419e846f192e 0xc0338031003a 0x7f407480a7000e) (w 0x34844bb403181d2 0x741a081bf0062 0x19e7028be0809f 0x22741f386db0849))) (q (q (w 0x2b40ec8545117a 0x197c2f681e90926 0x97c736807f04de 0xcf431989f104a2) (w 0xa5463683d312ee 0x29e018801d0682 0x336c0048d471139 0x2332074c01d0682)) (q (w 0x1a9c356882512ca 0x147c2ab83dd0c86 0x234056865f01d2 0xc3c303814303b2) (w 0x25dc1d38c111262 0x13c14a83d30336 0xc44f2801d0682 0x79a027c07f014e)))) (q (q (q (w 0x13c57a839d136e 0x25dc19e846f19b6 0x29c00e83410062 0x9cc0fd80b8809f) (w 0x31b44bb804f04ea 0x741a08031052a 0x304464e81e6809f 0xa541e98977009e)) (q (w 0x29e00e83410062 0x1c0538d3f061d 0x11bc70789b70136 0xd0466d804f067a) (w 0x7543c140a7803a 0xc404f801c8173 0x3a614a8030813f 0x94401880a71281))) (q (q (w 0x3ae00e80e90e36 0x740188c19058d 0x3b407583a681db 0x3a438d82e1039a) (w 0x3b600e804f013e 0x27c01885bf0cc1 0x90209cc0e9009e 0x34fc2df8007174e)) (q (w 0x182405480a704e6 0x13c04f80310272 0xc3c186802701d2 0x3ac00e834101da) (w 0x39544b4881a803b 0x308c00e8c168063 0x24ec0b88372809f 0x211a04fc8ab0336))))) (q (q (q (q (w 0x22a2053c819021a 0x39c44a940a994b2 0x2044198886681d3 0x3b60e287c081d7) (w 0x215a09cc32511e9 0x328a0a1c88102c2 0xc94453419182c2 0x98e11c8466842f)) (q (w 0xa6e5ca8e870329 0x26a163c05b0891 0x21ea170c005000e 0x370c41f430b96ca) (w 0x21dc18f88c68657 0x15ec3934333909e 0x215c57b8814866b 0x65219bc8811086))) (q (q (w 0x169c42a433d998a 0x94437886b0fee 0x361446443419846 0xf9c291438b904a) (w 0xf0e6808276874b 0xf8e32884a1111d 0xfa64228bad12dd 0x4845ef823f0785)) (q (w 0xfbe5f18d4903fa 0x174433782a912d5 0x2462234c6650b86 0x25f44ae85670f9e) (w 0x11c627186fd0dfe 0x11f61b882af1199 0x2dda24cc11d1095 0x1492265c51711a2)))) (q (q (q (w 0x6dc3ff44d589b6 0x6de0dc883310e2 0x6e643b84a110d5 0x246a274c07f08fd) (w 0x37e22abc19b02e2 0x17b46f5457d8522 0x300c62884988aff 0x1c1a24cc5250a46)) (q (w 0xdac02485a7848a 0x155c42245cd86da 0x17465598a148aaf 0x19e22eec69f0cf1) (w 0x1dac16487590d42 0xb2427c81f30b9e 0x1826216847a8c0f 0xf02305c3e71a51))) (q (q (w 0x584414461f8342 0x67c41b462782aa 0x138c0c846299006 0x2d9c4cc89f48c67) (w 0x1bfc39686fd0e6a 0x1a264ac8c368ce7 0x1a8643781ab0ff9 0x209a361ce25108d)) (q (w 0x2282369cbc10752 0x229c45188910c16 0x209c00e882a8db7 0x21aa372c3250662) (w 0x4cc07246f994ce 0x55c1c48ab48e0b 0x32fc2bd870c82af 0x20322bdca3d11f2)))))) (q (q (q (q (q (w 0xd2c62b46e58dca 0x293c0b084708e1b 0x8242ec4471821e 0x118c20d45d9842a) (w 0x2c0c48d44639256 0xf741dd471b8336 0x21842e2885e8777 0x1d2e62a884c8e67)) (q (w 0x11fa3acc4110a1d 0xce40f3475d8ec6 0x1dae1a38d8a8ecb 0x1dd63fb8ac31a09) (w 0x69c0d58ac30fdd 0x1dec4f347758eea 0x1ab4437478389c6 0x23e23c5c11d149e))) (q (q (w 0x21f20dec4a3037a 0x741d1478d803a 0x1eee2f68b3e8f1f 0x1efe27181610acd) (w 0x33ea3e7c9f70011 0x7448d47fb8132 0x201e0d5880a900b 0x211648788f919fd)) (q (w 0x271c01482230629 0xc04c81fb0ff6 0x89468f42238d62 0x331a3fdc313062a) (w 0x30bc0f348598d56 0x2640fd80030446 0x19dc388889290cb 0x32cc03d471198c6)))) (q (q (q (w 0x5cc388810308be 0x77415489ed0742 0x87c4fe830d150a 0x74237830710ca) (w 0x278c61780050f1a 0x9d413c80030446 0x40e3c7809903f6 0xcec18682e50d49)) (q (w 0x5f222fc1fb0206 0x1082058c0b30162 0x2c4245862b16ba 0x9d4704801d054e) (w 0x2a146f981e30132 0x7ec19d830d05c6 0x2e947068a008163 0x37cc617801d0162))) (q (q (w 0x5cc18682e305ca 0x7ec4f18a8513da 0xc081833b0132 0xc1c22f87110446) (w 0x9d413c878d08de 0x27b418682a90f1e 0x278c081833b150a 0x26400181fb0446)) (q (w 0x2082058c1fb0ed6 0x2d7a059cdcb075a 0x1dcc29241038bfa 0x1aac6148d9682e7) (w 0xeb61ff82010006 0x174c1ff809913d9 0x1402210cb5d075a 0x8040018bcb0622))))) (q (q (q (q (w 0x40c21080b10623 0xc445bd80b088bf 0x286a081c1030842 0x174c081845f1696) (w 0x40e1ff8b5d075a 0x40c54d8659091d 0x151c04c89510006 0x20947388a348207)) (q (w 0x88c29e81028623 0x1222058cabb0162 0x24c2a184bb0e3a 0x4945f2819b006a) (w 0xeb619c8e268207 0x12ec07f8517056d 0x2d40388257016e 0x3fc1fb8554816b))) (q (q (w 0x79c0fb8037005a 0x40c45883ad016a 0x66c4028093006a 0xde09280b1003a) (w 0x1e3a05ac9eb14f5 0x141c2764037806e 0xc04b87de81ff 0xc5dc8ca48207)) (q (w 0x119c12882411662 0x7de4bb82951892 0x7ec11a828b04dd 0x22c40e88878856f) (w 0x108600e83f78f52 0x10ec035871f00c5 0x2842035c08f14d6 0x7fc6c7408f83c6)))) (q (q (q (w 0x894308445f97ea 0x25fc2b144898bca 0x15566df85c08a03 0x313a2b1c463162d) (w 0xfec5998be70cae 0x1c465ee83de8cb3 0x11b22eec5dd0bc5 0x1c4203cc2c700f2)) (q (w 0x2aac1e842c787f6 0x2f9c1fd8d108e23 0x28945678abe8e3b 0x7a449f476b87a6) (w 0x2494441478f84de 0x20c6cd47df915a 0x20161d881970326 0x6c60d8850b027d))) (q (q (w 0x3742285c0850c11 0x28ec50d4327864e 0x21966e98d988c13 0x2b02448c39715c9) (w 0x282471d48938706 0x198c6e348a19956 0x15dc24d8750918b 0x24d42538a3d11f2)) (q (w 0x32c2b348cb921e 0x243c3be815b1222 0x2496034844691df 0xbf222ac4550c6d) (w 0x1cc4086891106ca 0xa442f346378d76 0x272a2f3c60103ea 0x17845a3460184ca))))))))) (q (q (q (q (q (q (q (q (w 0xc9417f493f891a 0xd361a682f29293 0xc3a4a7c1d30aa9 0x45c5324959868e) (w 0xb7c4b5496589ca 0x6ee0dd8b1e92cf 0x25a62488061138d 0x101c36580611961)) (q (w 0x25b62fe8d9e80c3 0x17da4bfc1c502e1 0x7f405045f7881e 0x31f4247498983f6) (w 0x269e330899984ea 0x106c2fe84830bc5 0x26de2588b4a936b 0x1dba4eac53d1909))) (q (q (w 0xd943de49dd83d2 0xed401289111202 0x279e0d28a7893cb 0x352463682bf1b49) (w 0x280635388cc93ef 0x2032508c6a91199 0x1aac4664a1f839a 0x38c463989ca9453)) (q (w 0x16aa517c01d052a 0x35941b545ab9842 0xa5c6b94a3b97da 0x15dc2bc8972948f) (w 0x2f74039801e94a3 0x31d40f3401f896a 0xa4c25ac3d3144a 0x1fcc042884294b3)))) (q (q (q (w 0x2024042888c94cb 0x20240d688b294cf 0x2a6e1a582f294d7 0x309a35fc6bf11d1) (w 0x13246ea4aab8006 0x7442945938b26 0x209255dc0251567 0x4344124abf83a6)) (q (w 0x54c3d08bb29583 0xe4c1ce8869107a 0x2b361c18abb004a 0x1232567c4bd0685) (w 0x19cc0c94ae5897a 0xf6c20c80b48ce7 0x74c1ad40b58c1e 0x9400e83d1079a))) (q (q (w 0x2aec08988248833 0x26560a989949607 0x105a583c4a51191 0x9400e81e706b6) (w 0x194c32a8342882f 0x14f45b5889c8ca7 0x25e635b8978961f 0x280258fc08516e1)) (q (w 0x27a418b8c7516ce 0x2aec5608869039a 0x1d3c14a8c931aaa 0x188c32d49e9804a) (w 0xf4c1128c751856 0x27a4012874f052a 0x38c24f4c6ff0e5a 0x28ba3b5c3d10ed6))))) (q (q (q (q (w 0x1d3c14a8d550d5e 0x28be649802513d2 0x28bc112821d1849 0x1d3c012829513d2) (w 0x66c5608196843b 0x28644cc865300fe 0x2aec00e84bd1a9a 0x1d3c14a8c931aaa)) (q (w 0x194e10e80250d6e 0x66c4058ac114f1 0x355455d83d31c1e 0x1adc3a782951926) (w 0x194c447821d004a 0x202c56089e69333 0x26641128661099e 0x209410e8653111e))) (q (q (w 0xa5455d8c931aaa 0x87635b874f004a 0x1d3c14a8a25082d 0x269a20bc21d004a) (w 0x1fc042888f097a 0x1d3c14a8c93003a 0x31344a64653804a 0x1d241f88997113a)) (q (w 0xbc2ea81ef0e2e 0x504307820b0066 0x1bc4412821d137e 0x223c72d8d4d097a) (w 0xbfc3a78295039a 0x194c0cb86ff0e5a 0x2b0401281d51016 0x105c0cd8abb1926)))) (q (q (q (w 0xc94467402f8d6e 0x2aec412802f0067 0x79c12f8418805f 0x943a782951926) (w 0xcc17f420b843a 0x20f2019c26f03d2 0x7345e7825f82a6 0x940ea880b0ca6)) (q (w 0x105c55d8c931582 0xfc4115803287e3 0xa541c1839310d2 0x1bfc39688250e9e) (w 0x7544058653032e 0x2aec6498ac1004a 0xce20b819b0d6e 0xc5c17f81e919b9))) (q (q (w 0x1cb4105803312ee 0x202c32981970dfe 0x2aec6498ac103aa 0x1d3c14a84170336) (w 0x2fd21f8c0250d6e 0x332c46186190b86 0x8ac04d83f1047a 0x7a41378275194a)) (q (w 0xcc4bb831705fe 0xa54318820b03ca 0x1bf43d5821d0e9e 0x194c0cb86ff0e5a) (w 0x2b0401281d51016 0x66c35b8abb1926 0x1524017846f082e 0x324c012874f052a)))))) (q (q (q (q (q (w 0x130c529402f882e 0x74c51281e716aa 0x9414a8c93005e 0x202a017c21d0e9e) (w 0x9414a8293160e 0x82e70284668067 0x119c0f083511661 0xa54017801d007a)) (q (w 0x19c1e6421d804a 0x1bfc39682ff062e 0x154c412810d032e 0xbc0cd821d08c6) (w 0x9cc03f826f03d2 0x2aec01286b7052a 0xd9c1058a9c80cf 0x7403383d307a2))) (q (q (w 0x19e0128295005e 0x24f443481530f1d 0x2b043e08395107a 0xf4458e831716d2) (w 0x2aec017802507a6 0xd44233420b80ce 0x876012802f003a 0xe9c1b3c53d156d)) (q (w 0xf3423381e303c2 0x734017801d043a 0x19c59c80250416 0xe5629e802e843b) (w 0x31f42ef84d50bb9 0xe5444e82a912ba 0x2efc43482af119a 0xc5c1e683011776)))) (q (q (q (w 0x65c37f872d05fe 0x7a40cd827300fe 0x9bc55d81d31582 0x82c35b821d005e) (w 0x9400e80671672 0xf8433885e2874f 0x22741d386a50a4e 0x21a415788cd072a)) (q (w 0xc0418b83cd177e 0x1bfc396895d05fe 0x9cc0f4807f032e 0x2b0410e8bbb04de) (w 0x1adc105819b03a6 0x2aec59c802f004a 0x1a24434420b80ce 0x8760e68ab7107a))) (q (q (w 0x14f446688251582 0x24c45758cb5079e 0x2aec59c802f003a 0x19c14381e716d2) (w 0x1adc012820b051a 0x2aec35b821c872b 0x9400e853d102e 0xbc59c8551104a)) (q (w 0x54c1d7421d80ce 0xe741c9883d10d2 0x2aec10e83cf0706 0xa3414381e716d2) (w 0x154429e88170416 0x7401780671672 0xcc285421d804a 0x2f74380888f1272))))) (q (q (q (q (w 0x22a443488c314be 0x233435486ab0d4e 0x154440b8825043a 0x202c59c853d1436) (w 0x82c13480670526 0xe54012801d18fa 0xf3a019c02f03d2 0x2ce400e839306ce)) (q (w 0x19c14381e716d2 0xbc012820b051a 0x2f9c4ad889c86cf 0x1854052888b02ee) (w 0x7bc34185d3001e 0x171c38987cd0c26 0xdc41c686d10db2 0xbc349815313ea))) (q (q (w 0xa1c0f382cf04f2 0x9dc03f85d5051a 0xd9c43482af0066 0x20940d28abb119a) (w 0x9410582931016 0x2ce2052c0670d6e 0xa1c0f38b690e16 0x94105828d00ce)) (q (w 0xc0410480a482ef 0x1bc43e182af12f6 0x1c0437486ff0e5a 0x1cd44fa8383196a) (w 0x9dc03f89e10dfa 0xa4c405819f0066 0x20f40a98abb0416 0x23341b3886902ee)))) (q (q (q (w 0x1adc01780671672 0xe0c65a8ac1004a 0x54c37e873513ea 0x23341b3886913c2) (w 0x67c55d8b39005e 0xa4c4058177107a 0x9dc03f80670416 0x3112052c0250066)) (q (w 0x4ec09e8249045e 0x109c07386170c3a 0x1e433a84871536 0x2da41e785bd0b7e) (w 0x1bf43d58a1b059e 0x17ac2e184e50de2 0xf8461486411186 0x21a40cf8825132e))) (q (q (w 0x1bfc4ae85250d56 0x202c35488a91aea 0x1fc0bb883d0526 0x1544560803304ee) (w 0x14f444e8abb0d0e 0xa1c0f3802f1672 0x1adc012820b051a 0x223a03cc067014a)) (q (w 0xe0c1e38993124e 0x230c355886900f2 0x22744cb83e11852 0x154429e8a1b104a) (w 0x1fc05286a91152 0x2ce4017803304ee 0x202c0bb883d033e 0x1adc012820b0526))))))) (q (q (q (q (q (q (w 0x260c575403380ce 0xa1c0f38b39005e 0x94105828d00ce 0x54c6e640798066) (w 0x2f24434807f13c2 0x79c55d83830726 0x5dc41e819f050e 0x233410e82931016)) (q (w 0x94105828d00f2 0x11c451c88a8814b 0x2adc2df88691466 0x227441280a5079e) (w 0x7429e8a1b0aa2 0xa1c5b48b39005e 0x202c0bb883d033e 0x1adc012820b0526))) (q (q (w 0x1e4466803300ce 0xabc4ca8c368067 0x312a033c0330456 0xbc1e983d104a2) (w 0x1e601282950066 0x1b7c1d48ccd12f1 0x8ac157836b0e6e 0x66c01282950066)) (q (w 0x29603c8abb023a 0xa540198dfb16fd 0x25da073c02f004a 0x94128825515b2) (w 0x7da09dc033005e 0xf3470980e70d4e 0x9400e813b153a 0x1d5c434413d805e)))) (q (q (q (w 0x73455b8177907a 0x8ac1e683d30706 0x9400e889d0066 0xbc59c8551104a) (w 0x18e437881b08417 0x1aa421386ff1152 0x20f4405846d1766 0x7340ea85bd0b7e)) (q (w 0x9546cc88690336 0x90c128823504a6 0x82c18b8b690696 0x1544560844b104a) (w 0xbc59c8abb1436 0x6c6012889d0066 0x21a40a987a114c5 0xf3441e838301ce))) (q (q (w 0x2aec54e81c5023a 0x1e409d813d0336 0xcc115802f0362 0x5da03cc025113a) (w 0x8ac1c1839d0726 0x2094012889d0066 0x4f60178b390aa2 0x1a9c120864100a5)) (q (w 0x21942de85bf156e 0x2ce40f38a1b027a 0x7414a828d050e 0x1e4019802f004a) (w 0x1aac54e81f680a7 0x1a9c14a813b0ac6 0x74029853d1672 0x79a029c02f004a))))) (q (q (q (q (w 0x151463d8825159a 0xf34019822b00a6 0xbc012813b153a 0x1e4052889c80f3) (w 0xf341c180e710d2 0xbc012813b153a 0x20f203cc053119a 0x21a40cd81cd1abe)) (q (w 0xd2c12882351b32 0x2274105831716d2 0x1e459c8abb0a7a 0x2334019802f004a) (w 0x19c41e407980a6 0x2aec02988cd039a 0x22742a88b03104a 0xa540178b390a7a))) (q (q (w 0xf3a029c02500f2 0x79c4348053027a 0x14f41438b69051a 0x1e414a802f1672) (w 0x2adc4324053804a 0x79c29e80530726 0xa5414682871672 0x74017803300f2)) (q (w 0xbe6678025804a 0x264019cd1b1c11 0x19e149880880a7 0x2b0203ccd551045) (w 0x1e443d40a59586 0x20240d581a514d6 0x5f46308bb080f3 0x7940b2839901ee)))) (q (q (q (w 0x21e43888d5a81cf 0x21aa09dc19b01ce 0x1f04018413d9482 0x2c720bbc19b1bb6) (w 0xa3c0f341b18526 0x6ac43941f78512 0x2cc43b420b9002 0x876012890e8167)) (q (w 0x1fba129c02512c1 0x31e21b3c1ab034e 0x39c443e890f0356 0xe36012888f1016) (w 0xe560af842f0acd 0x21da1d3c15b12c9 0xc642e643af9aee 0x343a1e3c20f055e))) (q (q (w 0x163c73a43f18516 0xafc46644178882 0x106634388cc857f 0x1a32217c6791199) (w 0x19942e944718cca 0x135633a88cc8987 0xb2a1e0c0250781 0x9447442cb8cca)) (q (w 0x142e01285b489cb 0x1a722a4c0250d35 0x9434c45b5804a 0x13d627a88cc8b7b) (w 0x13fa27dc66509f5 0x199428144ff8cca 0x13e627c88cc8a07 0x16da2e3c0250c9d)))))) (q (q (q (q (q (w 0x199435945b7804a 0x174e34288cc8b9b 0xef2164c2c91199 0x9432843bd804a) (w 0x177e01289ba8bbb 0x275a307c02511bd 0x9451e4615804a 0x18e601287868c3b)) (q (w 0x29f2327c0250f79 0x945264651804a 0x19c60128a5c8ca7 0x1f5233ac0250f25) (w 0x943714679804a 0x1a1e01288f48d0b 0x1f9a344c0250d75 0x943f2468d804a))) (q (q (w 0x1a6e01287e88d33 0x29ca34ec0251309 0x9448846a7804a 0x1aae01287ea8d53) (w 0x2c4a359cb591199 0x9447c46b78cca 0x1b8e01289de8d77 0x31c2374c02511f9)) (q (w 0x9459046f18cca 0x1c0647288cc8dfb 0x23ca385c0250efd 0x946bd4713804a) (w 0x1d2601287608e6b 0x378a3a7c0251349 0x945eb47578cca 0x1c9e01287268ec3)))) (q (q (q (w 0x2ad2226c0250899 0x9453b477f804a 0x167e012859e8f0f 0x2f623c7c02514e1) (w 0x943e54793804a 0x16e601285b88f43 0x6d23dec02511fd 0x199425641b5804a)) (q (w 0x18be012862e895b 0x15aa2c1c0250b05 0x199439e456b8cca 0x1cee332873a8e7b) (w 0x12020c7c025031d 0xe446644818cca 0x1f2e0128a2c8073 0x28fa3eac66515fd))) (q (q (w 0x943aa47e5804a 0x1a3e332868e8eab 0x34aa253c025094d 0x9419047e7804a) (w 0x1fa63328cb68643 0x2b5a3cec0250f39 0x199408247eb8cca 0x20263328bd2820b)) (q (w 0x37a23f6c0250fd9 0x946bc4865804a 0x237e0128af69117 0x842061c0250185) (w 0x946d54211804a 0x23a60128c3491cb 0x2c02479caeb1199 0x9451048f5804a))))) (q (q (q (q (w 0xcd6012833491f3 0x334a3edc0250fb5 0x9464648fd804a 0x243e6a588cc91ff) (w 0x1e8a1abc3571199 0x19945be47a38cca 0x245601289149223 0x2d82127c665049d)) (q (w 0x368c46649278cca 0x7ce0f988cc927b 0x13219ec0250679 0x942bd404d804a) (w 0x187e012861e8af7 0x369a0abc02502ad 0x94480495b804a 0x4e601281389203))) (q (q (w 0x351223ec66508f9 0x9419b4961804a 0x181e30388cc866f 0x1f7a1f1c02507c5) (w 0x9446547df804a 0x1b9e33286e69197 0x38a193c025064d 0x940de40e38cca)) (q (w 0x943328844837b 0x18de0128636908b 0x6ea477c02511dd 0x27dc46641bb804a) (w 0x9601285aa919b 0x1fda2d5c66517a9 0x17cc43746659c2e 0xa543b545f390e6)))) (q (q (q (w 0x25960f089cc8ed7 0x25e634d85c51b25 0x260e1838885110e 0x1eb447c8d610c31) (w 0x18c44c2c04f0d36 0x2ee44e549958456 0xc00e8295194a 0x18642e288bc932f)) (q (w 0x1ac468a869b0f5a 0x260c1158631132a 0x230c318822b0c46 0xf7427f49958c46) (w 0x188c52486430ae6 0x266602e800704aa 0x7f468c852f0d6d 0x269631180070986))) (q (q (w 0x230a4ddc0f70309 0xc5c68b49bf8c46 0x1cc43708bed06d6 0x2fe4132896c939b) (w 0x180630085e493af 0x233c1578d890d11 0x245e48b886910a6 0xec415789cd0d11)) (q (w 0x245c434885310fa 0x180432a8ca503d2 0x19044cc89a513ae 0x130c578822b0b9a) (w 0x245e3118255132a 0x195666086550bc9 0x245a080c1010309 0x75c44749178476)))))))) (q (q (q (q (q (q (q (w 0x1a6c3d6861b0d62 0x9044df822b0c62 0x13c12a8623122e 0x230c47c888e8c37) (w 0x188c027822b0c62 0x186e30d8a111152 0x23e648785cf1279 0x228c48f8b370d35)) (q (w 0x245e1f0846f060e 0x20da48fcbc11069 0x247c2eb85c511d2 0x1a2434d890b0f3e) (w 0x355c4dd813b0baf 0x292423783070afa 0x25403f83e108d6 0x245c1bb837f0012))) (q (q (w 0xf6453f84070a3e 0x123413389cb0bda 0x1c7c12086b11452 0xf7422e86970966) (w 0x188c30d82550c86 0x3c43b687bc923f 0xf3438d85d7030a 0x247c05a88cf044a)) (q (w 0x101c28f87d9122e 0xf64524846f060e 0xf7434b83e108d6 0x24135809500fe) (w 0x28a4358837f14fe 0x17b4120837b06ee 0x117424682671396 0x186c32184b30e3e)))) (q (q (q (w 0x1b4a112c2550c46 0x65c417810712d6 0x246444e43d99782 0x28a41ec86ff12ba) (w 0x355c4dd813b1152 0x130c112871d1552 0x1ac4514837706f6 0x254133800906fe)) (q (w 0x29fc12083e100fe 0x11ac38f8697091a 0x190c1ee84b308ba 0xc1c12a86231492) (w 0x20d209dc61b08de 0x217a112c8370dd2 0x19021ecc8610dd2 0x4ee31182550276))) (q (q (w 0x2a4a12ac1d31581 0x1fc4e8445d8bde 0x175e2548d3888d7 0x20da311c2af0c9d) (w 0x2240cc46418346 0x2dac4ae868c8d2f 0x6540238d688da7 0x102c52886c902be)) (q (w 0x45c08d8bcd0c3a 0x8743be86df0da6 0x1c765d58bb68e37 0xe82417c2e703cd) (w 0xa4c1e543a184ae 0x24bc14c8e42922f 0x342c0e68cb88533 0x265649c869a923f))))) (q (q (q (q (w 0x15522cccb7b0b31 0x190a0e3c1c71afe 0x35cc5538c7d1722 0x266604a82750982) (w 0x2b7a495c28b1255 0x8dc6ca49a595ce 0x1e9c2fd8682937f 0xc6c38486d90f92)) (q (w 0x8d423345fb8632 0x5c17d470983c2 0x24ec455401785fa 0xfa61f4891a8f93) (w 0x87c49dc2e903cd 0x216a4e6c3d1079e 0x274632786d3055e 0x1406271850116d5))) (q (q (w 0x1bf24efc669032d 0x62286c4df0a1a 0x144c27d401989c6 0x27a61578a3a8dfb) (w 0xef228ac51509f5 0x288c10e49f7863e 0x28861ee84709433 0x21f2511c2df0799)) (q (w 0x298405046778cee 0x28be18b8d8c945b 0x1b9a519c31f0c95 0xa0c2e34a3b825a) (w 0xe0c4f44a3d895e 0x41c39149e9862e 0x294c6ad472380fe 0xd9c1e48824947f)))) (q (q (q (w 0x844f68a6086cf 0x14b406e81310446 0x27b609280088793 0x29821e4c0dd0792) (w 0x140c09882231402 0x27b429683c901ba 0x17c0bf413181ba 0x11045cc405f80aa)) (q (w 0x3472098c131155e 0x286444e417f8902 0x136c083846f060e 0x4c6098853107c2) (w 0x84014856f0921 0xc1e09880dd026e 0x111a1e4c6bb10e1 0xa400184911402))) (q (q (w 0x140c09881370042 0x37418384fd07ba 0x4c60d687fc81bb 0x284206ec52d01b9) (w 0x241a183c4fd09fe 0x10ba240c52f0a72 0x79a217ca010b9e 0x3f40be40ed81da)) (q (w 0x13fe089894889fb 0x74624896d0405 0x14b64b28cca8a07 0x114c09f87590281) (w 0xcec69b81be8a5f 0x14ac5ff456f83ca 0x12d63e084b48eb3 0x6024a4cb49162d)))))) (q (q (q (q (q (w 0x28520c0c58f02ce 0xe242ce4965936e 0x25b6468894c8b3b 0x242c1e089c9032d) (w 0x1fc30749b78e86 0xfec29a89069393 0x15bc43681e68a6b 0x21b62958c8a8adf)) (q (w 0x27b6043815f0329 0x2b8a520c1091a5d 0x320432f4a4982b6 0x22145848800949b) (w 0xa0c0d5879c94bb 0x65446b83c094bf 0x29ae12b82a691af 0x19ca07ac4f301e9))) (q (q (w 0x78413143b18762 0x19ce067852484c7 0x1a143c48e9509c9 0x15e42bb8a8a94e3) (w 0xfec33a889c94e7 0x4ac6644a7787c2 0x29fe083890494fb 0x2652545c5ef0b69)) (q (w 0x13c10e4995809e 0x1a2602786889537 0x13c43883310f5d 0xbe027802e8f5f) (w 0x6c254ec04f0d75 0x36f452841b1839e 0x1b7c24d89ed154f 0x13c10e86bb0c3a)))) (q (q (q (w 0x2abe67b8d8c843b 0x13c17e89630325 0x27164e28a0692c7 0x1aea55ac5451ced) (w 0x11d602788ff08ea 0x34640fe848513c5 0x1a6602786988d77 0x2ade02784750bbd)) (q (w 0x44613781110795 0x138c059810f0cd1 0x972059c821114a 0xabc4b140f981f2) (w 0x98a334c8631b96 0xf844c94263850e 0x1aa602786a89327 0x152428582d514e5))) (q (q (w 0x1bec20588e10f12 0x16b43298a6f0dfe 0x6bc027811d0e9a 0x231c42788770666) (w 0xb542078a729577 0x1e242a485b50a16 0x258c37f86fb11c2 0x194e02781930ca6)) (q (w 0x64a1e0c04f0781 0x13c0cb4193809e 0x6560278194832f 0xbf20ccc04f0331) (w 0x13c17f42fd809e 0xef602783bc85ff 0xc0217dc04f05f5 0x13c2ef4301809e))))) (q (q (q (q (w 0x28d60278a348bbf 0x18e230ec04f0c39 0x13c3274639809e 0x295e0278a568c9f) (w 0x19e2328c04f0ca1 0x13c3424679809e 0x1a1e02786868d0b 0x1a323f0c04f0fc1)) (q (w 0x13c34d468d809e 0x1a76027869c8d37 0x1aaa539c04f1511 0x13c47346ab809e) (w 0x1b8e02786e291cf 0x1c2a374c04f0dd1 0x13c3a4470b809e 0x1d3e027874e8e93))) (q (q (w 0x11323b0c04f0ec1 0x13c3c7444d809e 0x1e8602787a08f1f 0x1af2363c04f0d8d) (w 0x13c3de46bd809e 0x6d602781b48f7b 0x192a544c04f1701 0x13c3e5464b809e)) (q (w 0x1f9602787e48f97 0x1ed23aac04f0ea9 0x13c3f347b5809e 0x29e60278a788fcf) (w 0x34c2362c04f0d89 0x13c3ce4acd809e 0x2fe02780be8f3b 0x30a56bc04f1c01)))) (q (q (q (w 0x13c6c240c3809e 0x1b0602786c095b3 0x2392108c04f0421 0x13c1df48e5809e) (w 0x2b7e0278dfe877f 0x23d2474c04f11d1 0x13c67548f5809e 0x1f6e02787da95c7)) (q (w 0x23fa3b8c04f0ee1 0x13c69e48ff809e 0x2456027891495cf 0xcf235cc04f0d71) (w 0x13c026433d809e 0x15ee027857a809b 0x187a1c5c04f0715 0x13c4ad461f809e))) (q (q (w 0x2406027890092b7 0x258209cc04f0271 0x13c14d4961809e 0xc4602783108537) (w 0x232a3efc04f0fbd 0x13c0de48cb809e 0x21160278844837b 0x23ba31bc04f0c6d)) (q (w 0x13c0dd48ef809e 0xe36027838c8377 0x2792129c04f04a5 0x13c01249e5809e) (w 0x279e02789e6804b 0x2c221d3c04f074d 0x13c1124aeb809e 0xf2602783c8844b))))))) (q (q (q (q (q (w 0x27da519c04f1465 0x13c39149f7809e 0x28660278a188e47 0x2742311c04f0c45) (w 0x13c36949d1809e 0x1a5e02786968da7 0xf624bcc04f12f1 0x13c00b43d9809e)) (q (w 0x1c6e027871a802f 0x14324efc04f13bd 0x13c27f450d809e 0x26de02789b689ff) (w 0x29724f6c04f13d9 0x13c52f4a5d809e 0x235e02788d694bf 0x2f12027c04f14e1))) (q (q (w 0x29c64828a6909f2 0x2b8a073c00701cd 0x164c6e34ae3803a 0x25fe4bf80ec8b27) (w 0x2fa578cd6b1745 0x68c19a40318062 0xcd600e88fa817f 0xf023aac3610ea9)) (q (w 0x249c53448fb862e 0x329432b848c95ef 0x130c0fe8097125a 0x1b2a57fc4411422) (w 0x1104001851f012e 0x246c3ba88789603 0x22cc3d7881a8eeb 0x1d0c58b853909ca)))) (q (q (q (w 0x7454d8689126a 0x12cc2778417036e 0x2b94246849313d6 0x2274507867b003a) (w 0x25c2208aff1602 0x21f20dbc6ad0d62 0x19dc66b82790e9e 0x1ebe00e83f7003a)) (q (w 0x2a4411b82a71949 0x744cf81fd1b1e 0x743f482a6941f 0x2a460a9877e8fd3) (w 0x32940f4822507b2 0xf8411582370fd2 0x27cc4c78d94844b 0x2e64507822500c6))) (q (q (w 0x1ab4261801d0882 0x7433b81b71422 0x1b2a031c7af012e 0x15ca112c4410006) (w 0x110411284ef0a2e 0x284c35b422587be 0x235411281fd1a3a 0x130c03188dd13fa)) (q (w 0xc3d780970d5a 0x6dc5088441000e 0x1cf40fe875880c7 0x2e6446a841701ba) (w 0x28442208003012e 0x80a031c6b100c6 0x1e4c42040dd83c2 0x2e7a0dbc74f10aa))))) (q (q (q (q (w 0x1104503800300ba 0x12320f0c063012e 0x80e04b844111a2 0xc10187590ae5) (w 0x11040f08a071732 0x16bc3a641e1812e 0x19dc0db4203823a 0x5bc0b5814d07ee)) (q (w 0x335c13c80631422 0x1b7c3a68852836f 0x356a112c89d1536 0x8940cd83e90aaa) (w 0x335c0db829312e2 0x18c0a6816b0ada 0xc1c2b9416b83c2 0x123400387b917d6))) (q (q (w 0x5ac0f08441012e 0x124c54e88b4836f 0x272a277c48d060f 0x105a28bcca518fa) (w 0x195c300807d0a26 0x130c0318b990a2e 0x12344f586ad1422 0xc46a81e10d96)) (q (w 0x25c220816b0cf6 0x1f414589be80fb 0x12ec4688c3e80fb 0x25c220816b091a) (w 0x214c08e8a18882f 0x6dc504857309b6 0x22740b5807d082e 0x2e6446a83e103c2)))) (q (q (w 0x18e0318441012e 0x1f65ff88d10915 0x5ae2c6858b147d 0x65a0dbc88b1185) (w 0x1d1a0f0c07f020e 0x105e17e86150562 0x340c30b82490461 0x7f464f4249885a)) (w 0x2a4c3cf869a8883 0xa27 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(11,93702598165047054264844328),(12,846849518568709254457546358856),(14,1581239),(15,62569475050789542951002254),(18,481935193277063238),(23,287),(24,554663031141388825653586690108),(25,70730204160210534969458823),(27,1008920128266493985),(28,995415378846400626),(30,1049465169229775018),(38,70730646931632084994351118),(39,131951059804192),(40,544755279439118145865691332752),(41,8634058125025700036743),(43,963884131992952971),(44,71333560143779537324466315),(47,8117481711128026448011),(48,4746653365566915461945483857084550),(49,14698537099),(50,981868287690989591),(51,1116998822339215376),(53,936862535705043083),(55,72845898136035275971076235),(60,9150377787012752015393),(62,69521389052605890435334278),(69,2877773149089082458118),(71,1080969475833340048),(79,1035951070939758625),(80,1035928528602734689),(81,106114483224718),(82,1085491215790956567),(83,981884784526180375),(84,12766200861180407545948),(87,119859250954267),(88,136903090692231),(89,594277112398539006647361994839),(90,614091105900306089425457766568),(92,1085491218207932561),(95,53332421337117),(97,6491079259498211475153160178417674),(99,6774919088359793276237139554197518),(103,28110587807869520008265734),(105,8117414157133615882380),(110,1035927981464543366),(113,950359589014364275),(115,6899897523071393882256),(116,12766200861180407791708),(117,9150422813657874776121),(118,869293695404581017),(122,64987621918987124745617555),(124,4462657536921223530864991035064458),(127,12470512455318239862802),(128,66498779238556251163148428),(129,1035941726299537547),(130,296761785104262134830914751935056557793395),(136,777484682131209762424064794674),(145,118207768879242),(147,4543799557155107736773363735101585),(152,981863890114265121),(153,117659959230615),(154,1288079525166710798),(156,66528238559257),(157,1941675),(158,927847086824210465),(161,981897980947316763),(162,62870046267198069988769932),(163,73751411801025943633666201),(167,224852074258438),(171,409863304178384925),(177,27202970889757340920266758),(181,1013431426891251745),(184,106114214789273),(185,235851083300886),(187,1008901434487865377),(188,1855545175393820704),(189,83571004416057),(191,74962256293718160636829811),(192,66196068168295132548989075),(199,1117019163707097185),(200,12765628834200420999227),(201,157232310468630),(202,157232310468622),(203,157232310435854),(204,157231907782670),(216,136902150922385),(217,1085496714893525134),(218,8855364982675931406428),(219,579374074449802197961141338130),(220,8855365002463449587776),(221,436899197003243549),(222,53331615752209),(223,1121499123901980838),(224,34759827421229969580310534),(227,123708950945945),(232,123708950913169),(235,128657490829387),(237,4543774792309250173201555955736712),(239,222104838832168),(240,157240297381920),(249,8523364149785433104498),(251,12081045649),(252,8892371075658583056529),(257,3210102802481504583706),(261,1035933477075992609),(262,891425031574052344718489616454),(264,117277610963797497126060049),(267,9150566894760553275417),(270,3579078221300144275479),(273,113812004331655),(274,117659958247450),(275,8892172917275649982630),(276,1121528813870252205),(280,2140020494574620327942),(281,1819512526527094794),(292,7342497225312352008643820904333318),(295,7505070978810781986970028349177906),(297,62129386946608),(298,1013416029835419671),(301,14757908699015465558034),(302,544755278406032920444406988938),(303,10469466139),(304,8744693534779314937998),(305,1058472369222762669),(312,96768164479019),(319,1013424279260496014),(322,4132304886632550826000),(332,869298094591910033),(333,10552519497145680920590),(334,1121528812594897041),(335,869298093518168209),(341,17833685210871661313736710),(346,128657693171867),(347,1085470326815826055),(350,968375087236817043),(351,100617462112370),(353,70730646913613845308473515),(355,8523364152535823220878),(356,100617327632498),(357,819754100241612915),(358,1040455771086053545),(361,34456636623030742931537938),(364,1819518574713471015),(365,121509995208846),(368,113259563843727),(373,11409866801),(381,1396146674501828646),(382,1396146674501828630),(383,1396146674501730326),(384,1396146124410372118),(386,1080987069696835665),(387,15034097696),(389,1117015865776078881),(392,10552519497145412935712),(400,61146921975063847792725458119500890152),(403,6490532023206920968054703158140934),(405,9150449853955188408377),(409,9150666030035837517881),(410,74960522097085759171559576),(411,65894058065325254806978592),(414,436893146467745806),(415,1053944576916668455),(416,65894058092349051057471520),(417,1085491219214500000),(422,75264635128894884081246356),(426,136901614207129),(427,5050916749138885196864423306862706),(428,1116998273120780440),(430,1116994424628682904),(435,105563317993505),(437,1414163272303001642),(438,1414163272303001626),(439,1414163272302936090),(440,1414162721943142426),(441,1035951069798907937),(453,124527033950455139498729504),(454,981897981350854800),(456,2250764014361208225820),(458,1558295504352829451),(464,864795044787683505),(465,123158188458017),(466,1540287703248683087),(467,104584702257691367991533587),(468,1288077325875019790),(469,544971292731113504),(470,55315034689386229911437448),(471,886437612163876186140134916160),(472,477898052143236709364678213654),(473,15090724712026558668814),(477,9187564045424532250829),(478,1441187618913452064),(479,2914878330061172637728),(480,1441187618644951072),(481,113810863341714),(482,968376736571383955),(483,6368961373794592717348336134709297),(484,1008911875016491040),(490,869295894964731965),(491,220457719136328),(492,70730646787462470421659686),(497,13577731441902855397424),(498,109412029908202684592807978),(500,123157450194977),(502,188030649032774),(503,71032915230467808044458118),(504,132506923147430),(505,193521630584849),(507,113812339654689),(508,1121523315976626377),(514,8486470663288824971407),(522,8560329705974331482318),(523,511836189888384425762125346918195131400198),(524,136905640812658),(525,1121528813870252208),(527,70428415458710186940809350),(528,113811735674913),(529,66800678634040638034854036),(530,12322888959833724805134),(535,1099004767009914994),(538,32039412254177976394047494),(543,8486488680436113793171),(544,1121528813870047413),(545,1080993118621917323),(550,436899196801646618),(554,4021867634162894471208),(555,15200626076826045120544),(558,108203325485551235583762470),(559,1117024664487215239),(560,132505983885488),(561,1121528813870227632),(563,1035927981665894568),(564,13651613032275862511698),(565,113812741693455),(568,136355885252723),(570,3579060206900091207695),(572,1504246261309063238),(573,1504246261309063182),(574,11585073224686030372890),(575,1504245711217672206),(576,968387729607024782),(580,9150666051479267647654),(588,12618608887593540706386),(590,279801955150999487070983520271),(595,12986944727088460570656),(598,837770698042974323),(602,8633945523490546516125),(604,1121528814205788361),(605,116562259992721),(609,15705333875),(610,123709823328401),(612,132506252378321),(613,132506722214088),(614,132506654941329),(618,15235178610),(619,74962293200719306162569384),(626,193520556703776),(628,1504280895925338182),(631,1008920129541619744),(632,11812298791),(634,117112149532786),(636,118211661160562),(637,981902380739747955),(638,56826191963904516446953612),(639,11437526309087280939033),(640,4243165518152532705302),(641,616566985978696676300192800902),(645,193520556802080),(646,517967839459205205),(647,28110329535413350150782982),(649,517972787999858726),(650,995415378779332723),(654,869295894763380881),(657,188022327492678),(658,188022327492630),(659,188022327394326),(660,1540278906820018198),(662,74962293200719305894133932),(663,46524866317128407663402115199007801350),(666,1040455223410811022),(673,14430077081),(676,206716307144760),(679,708171223601909577270332014624),(681,16711778457),(682,1013430876330262681),(683,123156644888609),(688,15033663521),(689,1121528813870309552),(690,1558296054712582170),(691,1558295504352788506),(693,981902925864427635),(695,1121499123834781831),(701,8043708243432174264352),(702,136905372598441),(703,1612416770911297606),(704,1837521980522823709),(705,50031738748950),(706,3431499767861029175324),(708,8892384612849502888155),(711,121510733349021),(712,8855274888140710928435),(713,1121528813467205789),(714,136904298963101),(715,1008926176184057889),(716,1121520016166494365),(717,1585329197751205905),(718,1414166021082071069),(719,3579060206902842753046),(720,12987052816778052313120),(721,53330676514872),(722,104584701487576381735493665),(723,3910943957747969097738),(724,72846488553456568914010314),(725,1040451923734741107),(726,391851654179455002),(729,29319845736435871566536763),(730,206716307046456),(731,1585320401323032608),(732,1585380328196546592),(734,1693419988130267192),(739,1657386792527724592),(742,128657491705971),(744,123709487816849),(745,136905641074802),(747,34155733450810477121011761),(748,1612345298024603689),(750,1657386792259289136),(751,2147663886),(755,1085494518957596841),(756,8892384607350803603625),(761,7342801794834034060705374474338346),(763,33853797224876791600390188),(764,8523382168583667310797),(765,503677388429974213412066372579163946541100),(770,136904701427881),(771,8634044614227690414194),(772,1121520017038909585),(773,886401642377635721902182555727),(775,2398328957551801188366),(776,9150666051479267508390),(781,15906488491),(782,6510313504),(783,1441187618644951069),(785,517946396499173398),(786,111226488611836796655640624),(787,102265051111451),(788,1053928084376207393),(791,9150666050926625734753),(793,104576326629737570555781179),(795,2250768520160596983833),(796,53331615760401),(800,1053928081825996833),(802,12885696545),(805,4464621025926280839200),(806,13577348635934797389872),(807,30790016974870),(808,544983387359035417),(809,2454453841690617873308284881158166),(810,72846525442441667669344422),(812,8892371099301170503857),(814,132503433461929),(817,136904298963163),(818,9150449851753615007760),(820,4868318102952823195198354429837334),(824,3579082731498653351962),(825,6936814367593119171712497632755718),(826,5839044663),(827,105565599793213),(828,3357699279667998572614),(832,1675403390463221812),(833,112443752355270242096021554),(834,413),(835,8121122872),(836,432),(838,420),(839,9187564043223495450739),(840,132506722082992),(842,1058472370632253579),(843,1288072925882269703),(844,416),(845,424),(846,481935743771099215),(848,981890281547448353),(851,32438948806682),(852,2147696662),(853,517970588104056911),(857,132505044328562),(858,11409670193),(859,6863013045421294633075),(860,8855473062467838156848),(861,579425762190501391540126408842),(862,66528037625912),(863,1585333595798110240),(864,11806461178465904492561),(865,981886985562406939),(866,96722588789153246367678496),(867,131956831363128),(868,213856219643910),(869,8486466158039661658246),(870,216055242899462),(871,113811265994887),(872,213308745809960),(873,63228026216470),(874,222652312666118),(875,224851335921670),(876,224853617901608),(877,59487983428382150590640564383324520527),(878,3481969),(879,3514655),(880,3547451),(881,69823804902845401987997718),(882,702645112874147868),(883,837770146072289395),(884,517972787932479526),(888,75264487744095128156168307),(889,3514649),(890,3547417),(891,3288653839),(892,927847086555775009),(893,3383583),(894,119861130453107),(896,71032952232058840738758770),(897,9150593972441799458873),(898,529901812135089093925043077267),(899,3910943954999190028298),(900,1035930730847666349),(901,53332488618016),(902,1121502422638174368),(903,3187015),(904,869297544232173721),(905,32989308665882),(908,2140056523923073073162),(909,36574249231378683204788256),(910,869298642468675729),(911,114363102224523),(912,3186995),(913,157240565883023),(914,34456525915544701768908806),(915,53332488445984),(916,3383607),(917,15436669079),(918,3449143),(920,3547447),(921,8634112156672665083962),(922,1441187618913443865),(924,13872496542762679066649),(925,569518312461471699435135221875),(926,7785363769252576936051),(928,132503433453707),(929,3547457),(930,869298643475431581),(931,3099395317538511470598),(932,409871001766641678),(933,8634112154473641828406),(934,1288077325875019802),(935,35738154827808),(936,224306009833544),(937,7896143326083057901707),(938,8043708236829399711766),(939,75264487744095128089059443),(942,1932087675817869326),(943,103915929821352),(944,517972787932512298),(945,3514703),(946,833266547921584281),(949,1085496166010282144),(950,1116998272919207993),(951,1396163716999208998),(952,2951834876848168452113),(953,3514711),(954,132504037228577),(955,16711868440),(956,3357676757270472687630),(957,1562812298723778615),(958,3514715),(959,32989308600346),(961,4243165518152532975671),(963,11806208971389213605905),(965,708172733947081449366694060064),(966,1499200),(967,43432856961041),(969,517946946456313882),(972,9187564043226314358990),(973,8634112177563386011744),(974,35737886392352),(975,3481959),(976,4464625538324551704608),(977,7505070978810781986962331767668786),(978,103367400792108542871592982),(980,105563586494497),(981,3416427),(982,3481963),(984,129205166981262),(986,10552519497145680920598),(988,1080987070167130256),(989,1612416773058781282),(990,8121024568),(991,12765664862997775466555),(992,106114483224733),(993,3416435),(994,3449203),(996,1035951072483262497),(997,96723215973969593341706272),(999,8634008573885799350410),(1001,1121528813870080169),(1002,851280397144834163),(1004,968374537145335946),(1005,3948067152569081397327),(1006,74962293200719307437859016),(1007,70730425516595134570651674),(1008,62128917282895),(1009,132502963200105),(1010,50583642456090),(1011,517964540790104090),(1012,72542412189929220567335027),(1013,69823362217045024662757491),(1014,1441187618846343197),(1021,8597025012095827361942),(1026,14352854951277199802385),(1027,9664208929),(1028,1103481976277581939),(1035,117659959230487),(1047,103916265373864),(1048,104580127014836859749089308),(1058,67707889642668918692904982),(1068,1859771),(1074,517946396431958042),(1078,8043735295270669844679),(1084,105563586428961),(1093,264937304471315608136763785234),(1096,1085473625619013777),(1097,106113609998393),(1100,56825306493165181198278796),(1101,10201341985),(1104,1085491219952566425),(1112,123158188490785),(1120,9150638968851158327395),(1122,1121528813467689120),(1125,1837521980388663328),(1126,1085494516138827890),(1128,1810641),(1129,436884901942657053),(1130,113813011112078),(1131,2398328957551801221134),(1132,136902151053472),(1133,1396163716999209010),(1135,409860005374984217),(1136,3449209),(1137,1008908577555570715),(1138,56630687948822),(1139,4243161012350191083534),(1140,50029926785038),(1141,1008919579114192929),(1142,1035947773545725979),(1143,50032745381907),(1144,3088695),(1145,1121523863517569138),(1146,58830449360938),(1147,106113610784921),(1148,75264524655616365983866994),(1149,1441253589946597408),(1150,30238314774542),(1151,5839044630),(1152,35738154893344),(1153,9150666051479267770566),(1154,1040449725315334286),(1155,116562125701262),(1156,1053962173196869770),(1157,3547423),(1158,101167351906439),(1159,9187564043223428407410),(1160,1121523862913581171),(1161,12684992527),(1162,6789226010846232313882),(1163,869298094524858513),(1164,1540294300586926150),(1165,123158188392481),(1166,15200662105623265550368),(1167,1013428127551463581),(1168,34456489031063754745643026),(1169,11437526296992653131814),(1170,70730204146717879035895949),(1171,119860928594035),(1172,1288082823433101326),(1173,1121528814205984941),(1174,127558852821175),(1175,106115288629401),(1176,136904768463029),(1177,981890282352754721),(1178,3514721),(1179,29319845686888028321480733),(1180,3481935),(1181,101716369670293),(1182,9187496482082192269426),(1183,596757829619333372897213603982),(1184,132502762373262),(1185,1121528813870391469),(1186,856725237389638869256136818714),(1187,102814874558598),(1188,1121528813870309583),(1189,1013431426891784399),(1190,1040449725382910154),(1191,1013430876330533017),(1192,123709286916303),(1193,12766200861180407021594),(1194,7453281838030795161739),(1195,2629943),(1196,1121496924475826326),(1197,508942496047562769),(1198,3449175),(1199,11437526309087952166950),(1200,50031738748942),(1201,2066283061724913549334),(1202,1058469621920293062),(1203,1040433231030558870),(1204,8634058125027579355278),(1205,127005875388566),(1206,1040453024387555530),(1207,123155772473377),(1208,12953485489),(1209,213310893555784),(1210,12953297049),(1211,132504104698040),(1212,517973337956999210),(1213,2066283061724913516558),(1214,3416411),(1215,106114952962201),(1216,9150512907648506642489),(1217,70730646877534465519370282),(1218,69521277926230652866912298),(1219,123709084794958),(1220,100616522113121),(1221,12886179873),(1222,129204227285134),(1224,11544100917),(1225,1013423729370464327),(1226,335),(1227,8892384612297599189131),(1228,72846414640353094082592913),(1229,8892384600202501554342),(1230,127558852591799),(1231,127005875323022),(1232,123705595469969),(1233,12322933991431280402446),(1234,1085497268072366281),(1235,8892267506062165672078),(1236,13208413754460270542886),(1237,136904298438801),(1238,1008926173768187931),(1239,102816149545099),(1240,113812004274315),(1241,9150670557827942449320),(1242,75264524642109966758838415),(1243,15975628001108501463062),(1244,1035930179346415643),(1245,66497856869814173953056908),(1246,15089729419809256800296),(1247,113811266052235),(1248,8855446075509857976462),(1249,1040445877024596103),(1250,579425761895389517357620773002),(1251,8634058125027579117706),(1252,5276061569846257909782),(1253,1085496168627437740),(1254,869298093719552149),(1255,851282596570955932),(1256,65893319875754499636650006),(1257,1117010369091010712),(1258,1080992018774810792),(1259,9187564044875917443243),(1260,1630414672786972770),(1261,824250001340702771),(1262,1396207699544703031),(1263,391858249705635854),(1264,1288061931168702478),(1265,1053944578527314058),(1266,2398342472750273396758),(1267,1288072925815160849),(1268,777520043395941468955705040951),(1269,132505379938511),(1270,1288079526508888075),(1271,111829881547431942942285874),(1272,12684992654),(1273,11409891470),(1274,11585073225236054728730),(1275,11806461178467179749408),(1276,13355960682153647882282),(1277,1288077326143430681),(1278,100616656527502),(1279,9664323599),(1280,1925234),(1281,1013428127551553686),(1282,3449191),(1284,123709890977992),(1285,118211594215559),(1286,103371201321342812893478934),(1288,1794162),(1290,15101255884),(1291,1053947873035296801),(1292,47834259308566),(1293,16711950540),(1294,8634112159971199967296),(1295,8301904116418267545624),(1296,136355885195379),(1297,869298094323687600),(1298,106115020226720),(1299,136353804820632),(1300,1532018),(1301,123709823721632),(1302,70730646882077102843043937),(1303,6863013053118949515321),(1304,614091105900292546737584013479),(1305,4464621025926280831008),(1306,1288077324331466777),(1307,100617461899411),(1308,8486488679886492393677),(1309,968376186748067955),(1310,13577312604388260847633),(1311,1013422076814557217),(1312,224851805790218),(1313,27506161805062804009533446),(1314,8855369509365907325070),(1315,132506722099345),(1316,15089846523293025296394),(1317,7505387856700126030729720984199195),(1318,1085497266796888209),(1319,1288079525166710806),(1320,1747449987975569480),(1321,15101165721),(1322,132502963167313),(1323,931027632500442595833430671385),(1324,8633945523490278080657),(1325,9187564044875917402320),(1326,86446682532540587306393626),(1327,62126769504273),(1328,1053956124741918855),(1329,1288061931168702486),(1330,927841588460568591),(1331,1117005966950203407),(1332,1040449725517127830),(1333,8855301950424768381072),(1334,8634058125577939419334),(1335,3209985700644520198170),(1336,8523364149783218405490),(1337,15090724729618744590346),(1338,1085494518957400233),(1339,127007486173239),(1340,1288072926284922897),(1341,614091105900292572028834799814),(1342,8523382168583600005267),(1343,1040449725315268631),(1344,1013416031648391321),(1345,8486466158589753508040),(1346,109413756493959),(1347,1288079524898250777),(1348,62128917176352),(1349,1693419987928932408),(1350,13208413754460270772294),(1351,1053965470992777249),(1352,32989308600349),(1353,13208386729564038815782),(1354,8560329705974331457736),(1355,127008761307271),(1356,106115422724241),(1357,428),(1358,6510215200),(1359,1558296054712582203),(1360,1085497266327126161),(1361,5030617005654120920731282910216344),(1362,26297235985448724523532298),(1363,29319882629919619663716362),(1364,1085496168560328873),(1365,8523413693231168536715),(1366,118211392749703),(1367,6863017558367844589683),(1368,1013430326641533073),(1369,1581110),(1370,8855477611153751400601),(1371,436896997912608790),(1372,186368428949510),(1373,41210936123061253877660362694176989210),(1374,986402681496641678),(1375,123708011454488),(1376,10200997911),(1377,132506251927705),(1378,4888640139939974774716667598012592),(1379,842273747645841542),(1380,106115489988665),(1381,96768433021074),(1382,3210102802479558344718),(1383,1085491219147391136),(1384,12618554831199376433222),(1385,75264524642109967228846280),(1386,544757697290793403921059741836),(1387,1318502717786347765770225310580742),(1388,124528251687765580307496985),(1389,4132561606655254822952),(1390,827016490425324027076103684110),(1391,6491138615640113003696900110884896),(1392,1085494518957662409),(1393,86446498006562399360344118),(1394,1085491219147604110),(1395,1288131758478589966),(1396,1085495067505336465),(1397,1288072928499548177),(1398,1013430876330262673),(1399,1504253408134668358),(1400,1053944579198648455),(1401,106115489833105),(1402,1085473625417687185),(1403,69823509831548701609443443),(1404,1630361895557636173),(1405,127008761372807),(1406,127008761258150),(1410,127008761004201),(1413,1085491220020125856),(1414,1085496168560591049),(1415,12618694466427324948502),(1416,12987016787981905428497),(1418,9187564032779745624237),(1419,16711868620),(1420,1121523315976560841),(1421,1044962122311319758),(1423,12322934004626561294353),(1425,842273746773524627),(1426,9187528014429362249878),(1427,554663029812921475432974958618),(1429,132506856513737),(1430,8523382166934332252302),(1431,106115422945453),(1432,9187564043773251289260),(1433,1044962122311327951),(1434,1035945575999725770),(1437,13208413748962376736809),(1438,8265109719003764891705),(1441,14832722120),(1442,127006881923177),(1443,1085496168627699915),(1446,9187564044874642219212),(1447,136354475983053),(1448,10551947485560669921312),(1449,837748700830187535),(1451,113812742193227),(1453,544759813907237043329574289551),(1454,1040455772629557383),(1457,1040449725315375251),(1459,11437499272096421175318),(1461,1540294300586926102),(1462,12322934001327489499150),(1463,27808651550416138681237526),(1465,2066283061724913541134),(1466,12765628834750780792858),(1468,1121528813870399686),(1473,1116992773347090489),(1474,579421832554398342737652990090),(1475,968387729405624455),(1476,708163969013839111175342243872),(1477,224854087524358),(1478,123709890822301),(1479,129206509478033),(1481,1540340479806816278),(1483,132502560841870),(1485,127005874397233),(1486,8486322022508338987142),(1487,1035927981263011974),(1488,109412816633991),(1489,1053944579198648486),(1490,132502292406414),(1491,1085496716772638891),(1492,127007485935751),(1494,106115020071065),(1495,106114483200145),(1498,28723388481),(1499,106115557032093),(1501,127005405561001),(1503,106115557187752),(1505,1040448076048335047),(1506,113809252540550),(1507,12987016787981905813536),(1511,2213875024314650247182),(1512,13892731023),(1517,128648968003659),(1518,113813212414094),(1521,127005942538390),(1523,1040455773166624934),(1524,968382784086392978),(1525,72543814313632103021019278),(1526,11437499272096421175334),(1527,118211661652110),(1528,936862535705018507),(1529,1044962121573064870),(1530,127008760782983),(1531,1085496166949920910),(1532,1121528813870399654),(1533,1053963823470960778),(1534,1049465171377447046),(1537,188022327492663),(1539,72846414752957380498432167),(1540,118209782366343),(1541,927843788289327131),(1542,1080966175620202523),(1544,132504104640691),(1546,103371644061172647355605014),(1550,56826413423925238221193362),(1551,102815814008966),(1555,8523413693231168536710),(1557,12416532649),(1558,5030631860934444735308793803636880),(1559,837764649587949706),(1561,119857237205085),(1564,136355080093864),(1568,1035929631335964806),(1569,13577312602188029632529),(1571,8301958174457740894356),(1572,1121528814071316649),(1573,136902151184556),(1577,56826413423925238221193367),(1581,102815478538382),(1582,7121285482899320234127),(1583,103916399698089),(1585,123159933321309),(1587,127008761053319),(1588,96768365830279),(1589,127558852501670),(1590,127005942538416),(1591,9187577558973266985127),(1594,128655344214185),(1595,1085496168560730313),(1600,132505379938449),(1603,16108036281),(1604,136904701657257),(1607,981896331680506002),(1608,123708951314577),(1610,1085473625686319257),(1612,9187564042676491477199),(1622,128104917180558),(1623,15637749902),(1626,1121520015226929305),(1629,117657945956491),(1630,123159665287320),(1636,8523382168583599734931),(1637,74962293200719305290121384),(1638,11811479567),(1640,126457662332999),(1642,8523413690482456576143),(1648,4746653365566915461945481910894726),(1649,7018293144695921571928420030791706),(1651,515045625596326953934933082138),(1652,1950106471165780006),(1654,1292580925569687590),(1655,136354877808745),(1656,114363102445713),(1657,1992482571333195325446),(1660,1121523862846480534),(1662,1008889885857865751),(1667,968375087236792473),(1668,927838291402875024),(1670,8634058125023820988487),(1673,842274297670189194),(1676,127008761233591),(1677,70730204160208885702017159),(1678,9150666051479267631272),(1679,842273747646120104),(1682,2250764014361141116938),(1686,13872496542763753201720),(1690,981868291314892833),(1693,8633913996644156047532),(1700,127005942538418),(1702,1085495068646301872),(1703,127006546411689),(1704,986391134543888539),(1705,1013416031379914905),(1708,136901614297260),(1709,85772108693537),(1710,119857236893723),(1713,8265123242997524987979),(1715,1932107468168159302),(1716,12765664862997775466522),(1719,995409880751382726),(1720,963872585039691799),(1728,106115489857681),(1729,869297544030847121),(1731,101716906614955),(1734,6863017558368784269427),(1735,9150666051479267491982),(1736,114363102445583),(1739,8634008573884658434183),(1740,869298094256513184),(1741,213858971246598),(1742,1121530463808970936),(1744,1085497267669303441),(1746,16174710961),(1748,136905372737745),(1751,8486515704233438339277),(1753,106114751635609),(1754,96768432914471),(1755,96768432070671),(1756,3408064),(1758,213858702778378),(1759,123709085573273),(1762,162181455118376),(1763,1121528813467697312),(1764,8633990559486484725902),(1765,1080983769819512859),(1771,1085491220019650705),(1772,1013430876330533009),(1774,1288112512663248928),(1775,72845455256526777952116878),(1778,1751941487941246982),(1782,1639371844329496620),(1783,9150269686871960772624),(1784,132506654687401),(1785,103916131229862),(1787,103916399558813),(1790,14905261979072161218600),(1793,27203745788116975902408719),(1795,11342585991),(1799,123708011643025),(1800,102815948218510),(1802,1540340481685938263),(1804,8265136755452319170704),(1807,981902378725490711),(1812,123709756219537),(1816,1085496168627544240),(1822,98967926169768),(1825,869298093987930257),(1828,1085473625417654417),(1831,837755302261776400),(1835,1117012566838542363),(1837,72846488427326089379152024),(1838,1121502421430018193),(1845,1288149352677900302),(1847,14630215707),(1848,14631256091),(1851,9150666051479267893455),(1857,1085496168560468137),(1858,13826056343),(1861,6936745975222539288715),(1868,986402131471908998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456284 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2744ff89950849 0xc8228bc89d0946 0x1d3c3db8215070a 0x85634282530f3a) (w 0x193c54d866702e5 0x44e19281130272 0xc7c2a4866705f9 0x366c0a78e0282e7)) (q (w 0xbc0cb81930112 0x6bc2cf875112e6 0x15442a988b50896 0xbe27184e709be) (w 0x177c47f80871549 0x223c27384df0896 0x69c55b888e829f 0xc863b98a9a84a7))) (q (q (w 0x22d450d814f0a4a 0x53e41281a704a6 0x22d40d7847513bd 0x223c0a78551005e) (w 0x11bc4c3827e805f 0x22a44b08868829f 0x74441281a71452 0x2482129c01d10fa)) (q (w 0x55c389820f048a 0x19dc3a7890111de 0x53c21381cb107a 0xbd4129807f15ca) (w 0x39c4454864710d2 0x74441281a71452 0x2e920a7c01d10fa 0x101a0abc1fd012a)))) (q (q (q (w 0x2b9424787dd0a7a 0x261c03f8a610d66 0x6ac5758195111e 0x28a400e887d1ce2) (w 0x83e54d86df0c8e 0x14f40cd838b119d 0xe458585bf0a7e 0x280410742538c8e)) (q (w 0x94c668889c841f 0x7a42f685db029e 0xa5c3cf899b0cc2 0x202c342869b099e) (w 0x7443e8a29041e 0x1fda0a7ca01117a 0x83e4398877163e 0x1fba129c0911749))) (q (q (w 0x35c43d2438b821e 0x112e42d885710be 0x280401086af0dcd 0xef44ed836c88eb) (w 0xc4c10f81e686db 0xb7c18a421f84ea 0xc617821f121a 0x87e0fd84750f62)) (q (w 0x20940c9832d064d 0x1d3c3ce8869070e 0x1a2439f890b0f1a 0x9d413c800b0d0a) (w 0x1ec410f8125020e 0x2092196c1fb08ea 0x494196878d034e 0x4b45c3421f843e))))) (q (q (q (q (w 0x1c4c17c86a8865b 0x11d6482889c85f3 0xabc3348a6f020e 0x1c1a273cdcb10c6) (w 0x15e42874549808a 0x142c2728411001a 0x1bcc49a8141027e 0xbf44b180430e5e)) (q (w 0x104608681a916e6 0x1394006815f0a5d 0x5040c989290a16 0x6a437986df126a) (w 0x199c338400d821a 0xf5c15c815f0af2 0x1bac37687210d92 0x3c062851101de))) (q (q (w 0x6a40a0813f0826 0x105c392400f85aa 0x57c0098579081e 0x64c494850b09ca) (w 0x1bbc37a86fb0f22 0x16d417f82d5001e 0x343eb872f0e72 0x360d4810d0822)) (q (w 0x3e44683251029 0x2152062c19b11ed 0x3744f140ef835e 0x310413a40dd8482) (w 0x4fe00e82931c1e 0x5061f3875d1535 0x213a15cc7310d11 0x1a3c59843d78b22)))) (q (q (q (w 0x259c5f1440f8bfa 0x27b42d08aa68823 0xbea209c6df126a 0xf34137831703d2) (w 0x27d41b883830456 0xdc6157872f0e6e 0x29042ef8a490d51 0x2a6c36f89ed1196)) (q (w 0x11ec227870a882f 0x11ee54d8763092a 0x11fe04483eb08fd 0x1256437816110a9) (w 0xe141c382070509 0x13964fb83ab1246 0x80610084010bd5 0x100614482871235))) (q (q (w 0xcd2287c1a91045 0x318c0da4511854a 0x1e4c449864e836b 0xb7c0f3452f855e) (w 0xa844a68c388adb 0x14ec29e84cb1686 0xa8625e8b0b0686 0xcd2265c3250d79)) (q (w 0x14ee2e882930a7a 0x14ec6c18c5f03cd 0x383c0cd8d8105ce 0x58435687fc8af3) (w 0x9d4115807f179e 0xe0c3e0826f1746 0xf4c10c83970fea 0x285210ccbb7051a)))))) (q (q (q (q (q (w 0xa340f382e9188e 0x43410c83d1079e 0x1f0400e8853034a 0x15e46ad88250336) (w 0x202a2bcc89b116a 0x14fc2bc4591833e 0x16be72185788b3f 0x15e42d7839d12fd)) (q (w 0x7a418045af8526 0x16bc2cf85608bb7 0x22bc0d188388b5f 0x120624089048c03) (w 0x16bc4b78bad0af1 0x10040f346158b3e 0xe7c20083ca8ccf 0x25bc30a819b03ce))) (q (q (w 0x5c21cfc59f0b5e 0xe7e1cf85790336 0x15e41cf834f01d9 0x167c2d7861512de) (w 0x3be077885c81db 0xe7e13a8d8704ed 0xfa2bcc6451169 0x2de05b80bb0442)) (q (w 0x20a22cfcd5d0f25 0x17444c545af8342 0xee4311461581da 0x14fc1b343b98f26) (w 0x3b42bc80ed0c2a 0x10be2e9842e81db 0x18561b381c710f1 0x5f2322c79310a5)))) (q (q (q (w 0x19920bec0fd0732 0x2fbc29946658356 0x270c1ff8b848cd3 0x8409b43ff8006) (w 0x4de38e8a168043 0x1c40f38349122d 0x285c09b829f0336 0x86010814480e3)) (q (w 0x2ac03e8a77091d 0x2134010814b006a 0x221a010c2b5003a 0x15d446880210fc2) (w 0x3f445f8899030e 0x14741e581e7054a 0x4dc14f80ed0336 0x79a010c071142e))) (q (q (w 0xa7c0108349175e 0x1062010ca17026e 0x79c5a782f30da6 0x47414c851d0846) (w 0x59c06f80d91146 0x8407880d31132 0x16c409b829f00e2 0x2134076889d0336)) (q (w 0x207a010ca17003a 0x200a010c0210352 0x863208021035a 0x160a038c6d50465) (w 0x4742c1407d843a 0x34e0ff8d968157 0x1cc403f833f0601 0x12d206fc6890bbe))))) (q (q (q (q (w 0x1ef2078c2930392 0x1ba207eca9d14aa 0x23d209bc013002a 0xc02024c0490096) (w 0xabc1804145823a 0x8ce1458b14830f 0xa6624a87e710dd 0x22ca14fcb6b114d)) (q (w 0x9e41e042b58a1e 0xd260b08652867f 0x1cb44ae81730a49 0x1c6c6b3417391c2) (w 0x1240ca4423976a 0x10c22986728a1f 0x18743b9840b002a 0x2a6c47f86a90bbe))) (q (q (w 0x14763698845113e 0x2942292ce710d51 0x246420580190e1e 0x2a6c30e8a9d0ee6) (w 0x102e2ba861c8033 0x22022d8ca891191 0x98a320c6d3182a 0x124c54e4263803a)) (q (w 0x65402581408ca7 0x126c1d281c1010e 0x242c4ae893915de 0x1a6c30e8a9d0236) (w 0xf9c47286890d1a 0x70636a87168237 0x19c600983a583de 0x19ce06f81e91555)))) (q (q (q (w 0xf1a33dc8e3113d 0x23f21e3cb67076e 0x1c54366808702ba 0x2d9c180832303de) (w 0x7be3448731055e 0xa7a347ca790fe9 0x2574506895d02e6 0x16d44788bec853f)) (q (w 0x17f452346b38bda 0x61e08e81868dd7 0xf1e08e83c7077d 0x22e2376c28b0e11) (w 0x2a72377c8851512 0x1f8c28946f58952 0x1c1e11581e912f2 0x22a44298b5110d1))) (q (q (w 0x6600c88488e13 0x227400c811d0da5 0x1c3e3a68ce28033 0x5a38bc39f17c5) (w 0x33b41d4471b9b8a 0x7f420887168e3b 0x209c05f88468e2f 0x11cc2b24721907e)) (q (w 0x1c8442444738e16 0xc5c33b89008e43 0x41c03f87168e6f 0x2a6c36f86a9032a) (w 0x1ce40b088688e73 0x20fa3aec8a90eb3 0xabc2724791843a 0x233c209885289cb))))))) (q (q (q (q (q (q (w 0x1b7c0ca86a908e6 0x39c445a84139536 0x11ce3ae8db912fa 0x11ca3c8c79110b9) (w 0x2272239c8a90af2 0x214a3d7c7f50ba2 0x167c42940a5814a 0x1c5c2c180a50cee)) (q (w 0x160c4b0810700fe 0x1692052c47310d2 0x17044be87730aea 0x1dd42678db91536) (w 0x2940cd80ed113a 0x1c2427640a588e6 0x23bc28380010ece 0x230c216819116ea))) (q (q (w 0x41c03f80890e2e 0x21a40b0858312c2 0x2a6c4be86df13da 0x16960528a011b72) (w 0x133c2e08b2b1719 0x16940cd87751316 0x29623980a51402 0x24cc0d38ac31031)) (q (w 0x294454447390de 0x1c5c17086b6814b 0x1d9e103871a8b4b 0x7e463687eb0ec9) (w 0x165a0fcc29703fa 0x1fc53f447388e6 0x21a43b2c58312c2 0x1ec4384889c8f63)))) (q (q (q (w 0x1d7454d86df111e 0x385424347b1814a 0x1bfc213849312ba 0x58409a8779067a) (w 0x339c247433d89c6 0x1b041c38dfc8ef3 0x84636486d50422 0x267a360cd6f14d9)) (q (w 0x2984004809712d2 0x278a0f9c3fb03e6 0x266c3a982791392 0x104608384108faf) (w 0x1aca3d8c7b11151 0x1ace5f38b3303d2 0x1be44758ac30279 0x4f40ab8774827b))) (q (q (w 0x1e0a0abc0a50f62 0x7442e088110aea 0x22740cd81a70af2 0x1dd4260847301da) (w 0x55c42980a5027a 0xf8456646f98f62 0x109c246848700fe 0x1be424a877b1ad2)) (q (w 0x4f4260847309c6 0x214c08e8775014a 0x1ec4076889d02ae 0xa5c6ef899888e7) (w 0x66c50086f9812a 0x11cc0ab898b0982 0x1ec43ba80a5027a 0x4f626086f8814b))))) (q (q (q (q (w 0x1b420abc1610e71 0x11414084739b7a 0x25842c18387070a 0xabc38986a7077e) (w 0x1be60b08851118e 0x58454d877d0825 0x1e0e1408ad68827 0xeaa3d8c0a51191)) (q (w 0x19141c388530f06 0x1ec44b080870112 0x1d6443481610df2 0x1916454888f014a) (w 0x30a37cc4af1239 0x2274240881101d6 0x1bcc2ef86d300fe 0x1a243a18a9b0dbe))) (q (q (w 0x41c04a87168187 0x1be43fa815f0186 0x217439c88670d0a 0x23c6c640c390c6) (w 0x297c18b81fd18da 0x267a075c8630fea 0x5fc04a84c30c56 0x216c06180eb1922)) (q (w 0x1c5a061c645014a 0x1cfc03f86fb1bba 0x3ae0b083c111ae 0x30e45481570185) (w 0xccc273807f12c1 0x1914052884f10c6 0x192c42e41578186 0x1d94273c8670656)))) (q (q (q (w 0x191423785d50032 0x211a315c1570186 0x229c452889f1466 0x18ae06180a50c56) (w 0x2bb2379c3fb12c9 0x2dbc05785750396 0x2274271811d0406 0x123c29a842707c2)) (q (w 0x1fd425f80951922 0x55c41f832b14be 0x55e32280c30c56 0x14d444e8b5110a5) (w 0x1a244b0890b00fe 0x30c32281570397 0x2862061c8a90c56 0x11a42868107154a))) (q (q (w 0x3b444e817f0b86 0x80e08e83b882af 0xe54214815710a6 0x1df43e183a70ace) (w 0x36e43f3890b0ee6 0x19ec27186891536 0x29447580ef0b2e 0x30c07681af113a)) (q (w 0x1e0400a8de482af 0x161c1598a190332 0x11a4286866f020e 0x1a24485817f0b86) (w 0x2a6c3be8567089e 0x1f0c0b087e709c6 0x6bc05283959b72 0x3b444e88690342)))))) (q (q (q (q (q (w 0x268440c44298186 0x10a449984698d42 0x55e0ab80c3034e 0x47443481610771) (w 0x188a1dcc0ed113a 0xee442d88a7063e 0x22740ab8853023a 0xe520abc0c301da)) (q (w 0x3b444e81a1035e 0x2e4c248439581de 0x1cbc2138773012a 0x4743bd8b670ace) (w 0x138c1ca88530e06 0x3bc2cb891b0cf6 0x3b40d7889d014a 0x20421cac1570186))) (q (q (w 0x1de21dcc7f503a2 0x58440584bf012a 0x6ac44e84e30772 0x55c06180ed034e) (w 0x74440c43b9872a 0x55c1ca83b90d42 0x1202061c0c3034e 0x21f20abc96100fe)) (q (w 0x4640e040c38186 0x23bc169864f002e 0x27dc216827d0502 0x20fc19588610756) (w 0x27b4398874310ce 0x214a00bc6891216 0x1da427681c1823a 0x2dd447785070dae)))) (q (q (q (w 0x224461842d0322 0x5c0b089610b06 0x1df4344890b13da 0x1d74454888f1536) (w 0x30c2ea87b11402 0xe560618a00802f 0x12044e28007025d 0xee604a83ff120a)) (q (w 0x21221ffc4e710c5 0xb4c46d44298c96 0x109c29a88ef113a 0xa043fa8c91012a) (w 0x240452f873104fa 0x218c27386890756 0x294433883f0656 0xb4e3ae80170186))) (q (q (w 0x2704083809914e1 0x231c1fd83b90692 0x22721a4c84f115e 0x22bc19983491576) (w 0x1d7400b80c3014a 0xd261698161072a 0x1fc083811d08e9 0x214423ac9610b06)) (q (w 0x55e0ab8b828903 0x192c1dc8a5f0ffd 0x222a0abc3fb02ae 0x12a408b8751137a) (w 0x2a742c1844d0aee 0xca4197884d0e4e 0xee60b0831f0e06 0x22741dc80ab0851))))) (q (q (q (q (w 0x5c1a4848102ae 0x2ae16983950eba 0x2aa0abc31f10a5 0x1d7400b82d30396) (w 0x1ff404a89048157 0x279452f81071c3e 0x229c4528847063e 0x5c3ae80ab10b6)) (q (w 0x1da407f4017814a 0x230c36b894516ea 0x21c5008115023a 0x25842c1877d0112) (w 0x21ac3c688411536 0x215424a886f0186 0x5c3c640a5802e 0x2ac23a88408157))) (q (q (w 0x5c4378855014a 0x1fd44d08810802f 0x69c0d5898b01de 0x37cc27e40a5802e) (w 0x7dc02e80691976 0x9d44f1899f0e2e 0xb2418a405d83fa 0x2440cc8009020e)) (q (w 0xe3402e807f011a 0x242c076819b03fa 0x2940b08a010d12 0x23600b80c31316) (w 0x234048c4690b2d 0x23600b81a71316 0x1e142c385c915f1 0x1b5436b85070f2a)))) (q (q (q (w 0x23f434b8191010e 0x19ec54787df074e 0x262c0ba88eb01de 0x242c44e8853023a) (w 0x2a6c3be87730d12 0x2960768db90f56 0x9c2055c9a11049 0x2ac1c640ff84f2)) (q (w 0x30c4c585d5014a 0x6bc0468395034e 0x69c4c58091002e 0x25402e408d802e) (w 0x3b40cd891b00bb 0x23400b80919316 0x17430a40a5872a 0x3b40cd8395014a))) (q (q (w 0x17604680171316 0x1fc045804113c5 0xab43b781e90026 0x23f4344864f0e62) (w 0x6bc077867b0e06 0x2274429811d0356 0x249405b40a581da 0x123c0e8801f07ea)) (q (w 0x12fc64880951386 0x2944c5819b100e 0x234237805d072a 0x169200bc87d002e) (w 0xeac429401f83fa 0xe14140871a80bb 0x4740b9408d870e 0x2ae18b879c814b)))))))) (q (q (q (q (q (q (q (w 0x5a05bc2b11c05 0x133c2e040c38d5a 0x1fd20b9c19b0eea 0x72e42986650c46) (w 0x19dc3a78b9b1201 0x1e2428588b4855b 0xd262ba82d38d0a 0xe361a481af1169)) (q (w 0x267a1cac5310e79 0xa5c55043b99b92 0xee402d809b088a 0x5341ca85730caa) (w 0x80439c8d191312 0x13a41dc409b8986 0xe544418573084e 0x7f404d814d07c2))) (q (q (w 0x130c46787391a32 0x2a6c3b18017071a 0x2a14201409b8186 0x233c2da83171a32) (w 0x1f4404d8a950bda 0x26e06184c30d0a 0x2b842ff84151619 0x26e06184c30136)) (q (w 0x214441d82af0b39 0x27dc429420190ce 0xe562518a9c871b 0x1cfc1ca84e510a5) (w 0x22d4346872d0d0a 0x191c44788cf10d2 0x130c0bf409b8136 0x1d9a1dcc09b0186)))) (q (q (q (w 0xfd65f68387070a 0xccc1eb83ab13ee 0x1cb4342873f109e 0x175454483338d1a) (w 0xf04157808c87af 0xf5c4c088430b46 0x1a3439686850e7e 0x27da1ebc5d50666)) (q (w 0x1c0c1d582af011a 0x21a419983d71092 0x1a3439f872d119e 0x175404d83b90d0a) (w 0x26e07681f8811b 0x214c381811d0c45 0x7e607680ef113a 0x6bc0fc809b02fd))) (q (q (w 0x130c04683a31236 0xdaa046c87d0186 0x29f4004409b845a 0x15ca199cb5d00c6) (w 0x1aec1f0814d07da 0x1dcc0318d190e72 0x1e2428585751536 0x234199889d0d0a)) (q (w 0x22d400b80c30986 0x92c33f85f68773 0xeac4fb86870f7a 0x217441f832b153a) (w 0xc7c359432b8baa 0x29442943d790a6 0x130c1eb889d0d1a 0x1a243a183b90656))))) (q (q (q (q (w 0x2340618647119e 0xf8426f85228657 0x124c254848f0b0a 0x1e2454e850b08ae) (w 0xee654d87730d0a 0x30c261832b02fd 0x175c46983b887af 0x2a742ad8b2d0a0a)) (q (w 0x1be419487f3012a 0x1a34052884f0852 0xabc46d40a58d0a 0x233c05288490e06) (w 0x1a3439683d707fe 0x5c1958e77113a 0x29604680c30986 0xcae0fe8aaf0011))) (q (q (w 0x30c046809103f1 0x17e2052c0a5035e 0x1db454e85430926 0x29dc6c841f98d66) (w 0x22741e483a90926 0x5c344890b03f2 0x215404680c30986 0x294420887110f6)) (q (w 0x3324091876c83f3 0x210443d80630d66 0x2943c681f88773 0x246c3c6813c83f3) (w 0x2340fc819b1162 0x16aa0fcc0a50186 0x210453b818703d2 0x227434487310f1a)))) (q (q (q (w 0x29442a81f91cee 0x30c00b84c3011a 0x2345088016811b 0xe2417c87ec811b) (w 0x296342873f02a6 0xab20fcc119032d 0xab600b808d0b1a 0x209458585bf14ad)) (q (w 0x1a143e8873f0a7e 0x1ce4561825e85f3 0x1ef41988869104a 0xab417c8a950bda) (w 0x23426188cf18ee 0x30c261817f0186 0x97e00b8a110f1a 0x5ce0bf858902e5))) (q (q (w 0x23406180170986 0x97e00b8a1104be 0x5241af84110fad 0x18c0fe832b062e) (w 0x130c1998a7516ba 0x30c63b8a090b82 0x97c04684bd002e 0x30c261817f0f1a)) (q (w 0x23406184c302e6 0x5ce00b8a11002e 0x177c35480b710ad 0x2de0ba86230c9e) (w 0x5fe33b838d0401 0x806560853f1139 0xc7c05b825f823a 0x1b840bf8853119e)))))) (q (q (q (q (q (w 0x156c34286890e7e 0x28440b9808d002e 0xef20bfc87d002e 0x1db456082fd12ae) (w 0xf840a985ac855b 0x10dc44e8487107a 0x19dc1568a530a7e 0x214c43482af097a)) (q (w 0x5cc046817f002e 0x233c56c8824855b 0x1db456082fd0e52 0x21a415782ad1586) (w 0x5fc04684bd10a6 0x5cc42942ad82e6 0xcce18f88ce85f3 0xbe408e886913ca))) (q (q (w 0x130c1568e77113a 0x5c50880c302fe 0x227408e80de855b 0xabc06980090772) (w 0x5c0bf80630986 0xab442080c310aa 0x34e00b8a1102e6 0x72c3118e291021)) (q (w 0x6ac0d388530666 0x214c076889d023a 0x5c04680d302e6 0x2bb41b3408d90fa) (w 0x2842069c19b038e 0x227a00bc017011a 0x28ec050408d8fbe 0x5fe4c2898282e7)))) (q (q (q (w 0x9c20e5c3891521 0x5844b0886500fe 0xab619680a084e3 0x7a437b80ab0625) (w 0x281433483e11352 0x10d2055c07f0d1a 0x1f9c3df8117089e 0x23bc04542f98022)) (q (w 0x271c2488041084e 0x9d2196c07f08de 0x1fc4ff82971312 0x233c44788a912c2) (w 0x104c45443b990d2 0x21a41dc888f0793 0x145c40543b9916a 0x2844c4817304a6))) (q (q (w 0xee635683b882e7 0xe1c0228adf08e5 0x214c4fb847d070a 0x1fc44e82ad00ba) (w 0x39c473585830846 0x1b7c342873f1152 0x1b84346872d1536 0x21a4156c6ad0d12)) (q (w 0xee445a8017119e 0x2a24156888e8773 0x5c43488cf1192 0x223a156c8b50772) (w 0x5ce45e8a2d02e6 0x1b64138876909d5 0xe1c0f481150a12 0x236c337866b070a))))) (q (q (q (q (w 0x2fb459d82790c9e 0x174157831f13ee 0x28143e2817310a6 0x171434687430e62) (w 0x22f446788c30d12 0x5ce00b82ad10d2 0x24c01a81250059 0x2a24198888f104a)) (q (w 0x33bc46780a10b6a 0xb45198852805b 0x2a3440581e907c2 0x23242e286f908ba) (w 0x1f4445e88cf1186 0x5cc3468a050d0a 0xb645a82ad002e 0xd8c30c8ded11e9))) (q (q (w 0x1b643d987cd0d06 0x1a343e28385070e 0x84c10385128127 0x1714480879d0126) (w 0x4402386d482e7 0xd8c354819511ea 0x1f3434182b306ca 0xe141c386d903be)) (q (w 0x1a343e28a9b0dbe 0x1b540408194808f 0x20140858109064e 0x4260ef86d1050a) (w 0x1e7408485f50f79 0xe1c56188250662 0x21a43238677070a 0x2a6c36f86850e7e)))) (q (q (q (w 0x72c02285a68213 0x2094561883d15ce 0x1d3c1948331065e 0x2a6c36f81091202) (w 0x2b045b3410b90d2 0x184c08588bc840f 0x42e01688cf002e 0x54c2ce82b3036d)) (q (w 0xcbc4128ac3107a 0x42448083290662 0x21a445e86890dc2 0x233c01680170216) (w 0x177412684548213 0xca419783b70c9a 0x15244f0410b8bde 0x6de54d86df0396))) (q (q (w 0x11400882b300e1 0x298c4f0859d048a 0x1b8454d86df0396 0x42c36342138d12) (w 0x232445e86850f6e 0x268441e410b8c26 0xa0c10988251016 0x42c480874f0662)) (q (w 0x5c467802d0c26 0xb608488c910d2 0x6c18f832f19e5 0x1b1c4348387070a) (w 0x230c2e28a8d08ba 0x23243468a05117a 0xcbc13e8cf28217 0x24043a789f70652))))))) (q (q (q (q (q (q (w 0x1174546801b0216 0x232401688c30b8a 0x1a3439f8a05117a 0x42446780170d0a) (w 0x4744f2402d90fa 0x42e4c483128213 0x84e0168a111ce1 0x2b5a096c12d0141)) (q (w 0xefc043828104fa 0x846040821084e3 0xaa43ce80ff0d4d 0x42c4c48c09062e) (w 0xc5c48a40ff8142 0xcbc0f689a88217 0x24220f6cd2d07ce 0x22c36584070082))) (q (q (w 0x1fc2378a61065a 0x1aa408380fe84fb 0xeb415181e681ff 0x70c01a8ddf017a) (w 0x1afc108880b0926 0x3fc44e8311022e 0x22d405080bf107a 0x2584008807f029e)) (q (w 0x1a143c4873f1152 0x1aa40838a9b0dbe 0x141c55c84ec806b 0x3a40eb819111de) (w 0x223c0438a011186 0x1df445489610022 0x2ac28f86a91536 0x1aa408388a912c2)))) (q (q (q (w 0x233c01a88c9117a 0x5c016821310d2 0xe143408b748157 0x1c541b685cb03da) (w 0x1b340f487970f9a 0x21c4d48a8d0dae 0x22f4454888f19a2 0x22d440581d105ea)) (q (w 0xc4408b87a10422 0xd446480ab113a 0x22a44b08011005a 0x1a143e8873f10d2) (w 0x281454d877d0dbe 0x41c34486e10d1a 0x233c00b88bd0d52 0x2c2c46440358426))) (q (q (w 0xe403e8271116a 0xe64548961111e 0x2f4039803b07bd 0x70c01c84bb0176) (w 0x844412880b0a72 0x43413c889d107a 0x17438480a5022a 0x1cfc36f803510a6)) (q (w 0x2a6c354807f0022 0x233c45489610d0a 0xd64348213005a 0xb601a802d1421) (w 0x2b9201ac10b1201 0xe625e8bf70fba 0x204a016c02d10f9 0x13b4087803b898a))))) (q (q (q (q (w 0x141c2ba86d70ed2 0x25145ba80870196 0x21d424a886b0682 0x21bc2c189610022) (w 0x1f654d877d10aa 0x1484247807f0331 0x15e401640a587c2 0x50424e84788157)) (q (w 0x14a205ec3e70ace 0x2fe1f381410abe 0x202c41289a11315 0x2ac01681a70356) (w 0x28741d7402d90fa 0x202c73886388157 0x106a065c8b5111e 0x14dc64040e9852e))) (q (q (w 0x2a7467e40ff805a 0x3fc44e85530a4a 0x32c0748493098e 0x130c49640cb805a) (w 0x2584008827081d3 0x42e14083c081ff 0x1aa208bc089032d 0x22a44298e7101fe)) (q (w 0x1d74464888f10d2 0xc6c08540cb8196 0x42e04481f881ff 0x1cec0a7c33b0579) (w 0x22744fe85cd0366 0x1fc4ff86ab0dce 0x22f42c18961020e 0x6460168869111e)))) (q (q (q (w 0x8ac000825b0d4d 0xd413988ef070a 0x27fc500829703ae 0x2584008807f010e) (w 0x58417a888f0b06 0x22a4065819110d2 0x32e2d8888e8003 0x27f40f340018002)) (q (w 0x445a4191931a 0x66609d865e8003 0x160c429821d111d 0x40e1c8a910d2) (w 0x1ab40744001916a 0x3a601680010bfa 0x1a1407481791191 0x3a60008a11111e))) (q (q (w 0x230a0bcc5ed0a25 0x79c67c85ed0a26 0x10f454e849300de 0x1adc00481e903e2) (w 0x1ab451d85df020e 0x320414b81da80df 0x243a0803f1016 0x22f41ca806f00fe)) (q (w 0x10fc51d85450816 0x3a42a0853707be 0x22f201fc02d0002 0x3a401f889d0236) (w 0x1be1a284ac807f 0xfe447803f0b61 0xfc074ca110001 0xa5c2b1403f916a)))))) (q (q (q (q (q (w 0xb444783951016 0x223c30983c683a3 0x1b843cc84c310a6 0x227434686890e5a) (w 0x746016886903a2 0x1d3a0edc11d156d 0x7ac6928719048a 0x25e430b85130862)) (q (w 0x79c31885ed059e 0x15f4526829d0cc2 0x21843998c81052e 0x20fc1ca86ad0fea) (w 0x7b629b885f10ae 0x17140b9822d0bf5 0x1f1450288bd12f2 0x293431888c30d1a))) (q (q (w 0x1ab4429880b052e 0x7b41ca86470d26 0x214a0f6c88f0a6e 0x7b444e888f03b6) (w 0xb40e88db90f56 0x19c20e8c03f0002 0x7442d841db8412 0x1c041ab41ed911e)) (q (w 0x7e62fe8297099a 0x85a074c1ed01d1 0x14fc412820711be 0x7b6434868d0e5a) (w 0x1d545b383171c1d 0x216a108c68d0e5a 0x47410882138da6 0x7442981ed113a)))) (q (q (q (w 0x8762e8875483db 0x8743e08a590fe9 0x2b044f387b5039a 0x1b7c29f8825066e) (w 0x7b4500801d1536 0x29643aa87f4843b 0x73453c87c104b7 0x1aa436f80af0286)) (q (w 0x87444e811d1536 0x7442981ed1402 0x82610483a483db 0x279c18b8e0f1bdd) (w 0x14fc4128ac1040e 0x1a343968a9b0dbe 0x14fc0078206843b 0x81e346872d043a))) (q (q (w 0x1fd40ea8e290a75 0x2b0442b85df010a 0x81e0f682070a7e 0x10c0ac81db030d) (w 0x1a342ef86a90e5a 0x76e08e82af0c9e 0x87671481131021 0x4742ef80850fea)) (q (w 0x22740ed885710ce 0x214c0f685d5040e 0x76e0f68a11003a 0x8440f6c9ab0fe9) (w 0x1d343da814314f2 0x1b7c29e889d023a 0x81e55981db1536 0x73453c80a304b5))))) (q (q (q (q (w 0x1d343da807f0286 0x14f444e811d0752 0x28040ed8a9b0dbe 0x81e00e8853040e) (w 0x14f40ed42119422 0xabc339818683b7 0x227408e868d0e5a 0x28c52c425b8986)) (q (w 0x215c53c87f503aa 0xea403f86ad04b6 0x1b7c0ed889d023a 0x214c10882071536) (w 0x39745db41db803a 0x293c3da87fd15e6 0x2a6c36f8755013a 0x8460868776840f))) (q (q (w 0x50a103c869040e 0x474354867b156e 0x81e0ed8207113a 0x22d212dc5831151) (w 0x76c447801d0792 0x1e4442b4207840e 0x74292820710b6 0x6c4209420783b6)) (q (w 0x105c4b0880f14ca 0x21244238843107e 0x6c60ed801d040e 0x47408687771139) (w 0x76e0ed88b4840f 0x1fc139829313fd 0x1b7c43281950456 0x19f446742719536)))) (q (q (q (w 0x2e2c06787510cda 0x11ec54e861d0936 0x464138815d031a 0x21a434687c5055e) (w 0x7bc03340cf83b6 0x56418081e904ea 0x1cb403f80850112 0xabc34685df0d52)) (q (w 0x223c06788690baa 0x19c50881b080cf 0x3c44ba87ee80cf 0x3c61038066819f) (w 0x2d9c0ac82090601 0x21c434818d855e 0x42c07885df0d52 0x1cb454d86df0baa))) (q (q (w 0x151440a40f18d1a 0x76e08e810d113a 0x10c0f7c0130319 0x177c3548301040f) (w 0x3c442b82af03b6 0x19c2ea868d0e5a 0x19e55981b11422 0x29a078cbb715e5)) (q (w 0x1fc00e896112ea 0x1d1a0d8c107120a 0x1fd40af85770956 0x45404a81b110b6) (w 0x2a7430e84530232 0x65414d891f0cf6 0x241403f8a9b0dbe 0x19c08e889d020e))))))))) (q (q (q (q (q (q (q (q (w 0x2401185aa8363 0x24140d880631992 0x41c08e889d07f6 0x194c33d402380ce) (w 0x6c61fd8535091e 0x54089818d1021 0x2a6c3b981c70a4e 0x2bc021868d0e5a)) (q (w 0x147444e41139cae 0x6c444e811303b7 0x17542ef86a900fe 0x123a089c02300ce) (w 0x177c03f8535060e 0x11ac54e420987f6 0x82403342718bbe 0x15544a582da8413))) (q (q (w 0x219c27f881103a6 0x37c4f182af03d2 0x1cb403f86ad116a 0x2274031868d0bbe) (w 0x9c653b8270850b 0x44c1048067050a 0x4d440841138046 0x24142a2807f014e)) (q (w 0x41c08e810d113a 0x216c0f781868413 0x6c444e85990032 0x1aa43da807f0086) (w 0x175400e82090bbe 0x2a6c36f806708de 0x66089868d0e5a 0x21a2089c537058d)))) (q (q (q (w 0x1ab403180df055e 0x2acc03380230032 0x19a011ca110033 0x2acc0f7c11d04e2) (w 0x7a45a287bc8413 0x206427f832514ee 0x1aa439680af038e 0x229c104889f0d1a)) (q (w 0x47401180670b06 0x2272104cab3113a 0x1c920f7cab303de 0x4e427f82d50026) (w 0x189c0e388110ca2 0x177c354872d0086 0x216c0f7885d0d1a 0x227408e820910ce))) (q (q (w 0x8c559801900ce 0x16c55680088087 0x2414534894d09f2 0x9c454e81070926) (w 0x10c00ccab30032 0x258444f405b80ce 0x2414412807f0a7e 0x6c209cc107021a)) (q (w 0x4e42ef86a900fe 0x8c0218ab300b6 0x19ea021c86900ce 0x1aa4057859904e2) (w 0x2acc033889d023a 0x64011c0230086 0x8c29e88b500ce 0x354c50f40198086))))) (q (q (q (q (w 0x8e18b832507a6 0x2ba021c1d31141 0x734551405b92ea 0x2b02033c4bd1586) (w 0x73425a41398a7e 0xa1c1f481e68363 0x66c1e9828d0526 0xabc327831703df)) (q (w 0x227400e8853023a 0x5dc0f3420981da 0x5de1a983510696 0x2546ec84bf05b5) (w 0x71c0cf883c84e3 0x20a2142cd350ffa 0x6940cf8811038e 0x824434429d8fea))) (q (q (w 0x87444e42098032 0x87600e885301da 0x23fa151c6630c11 0x5740c3818d0036) (w 0x66c346852f0e5a 0x214c076889d023a 0x28ac26942ad803a 0x175415642b38b82)) (q (w 0x23dc41442ad8032 0x66c0d2819f1022 0x8741518866857b 0x1fd4707831713a2) (w 0x47410482ad057a 0x3b444e801d10a6 0xa5408842098032 0x1b8418b818703d2)))) (q (q (q (w 0x1a34344864f0e5a 0x3b444e811d0336 0x87600e8853055e 0x15d445481610a01) (w 0x4740cd84bd0b82 0x7442980ed113a 0x20a42678ab0855b 0x20440d2819d0fea)) (q (w 0xa9456742c78086 0x22b214ec19b053a 0x4c433d40218042 0x33c2b0413182c2) (w 0x6445a81a9035a 0x442067c2091402 0x193c180831703d2 0x1a24370868d0e5a))) (q (q (w 0x6b618b83d48223 0x7a411582ff06de 0x23f403f827504e6 0x1a34396811d0336) (w 0x3b444e86890dc2 0xb6a16ac01d10a6 0x23f44a7807f1b7e 0x214c08e81c7015e)) (q (w 0x284400e80ed113a 0xc1e00c80cf0412 0xe742dd89cd00bd 0x25c405289c70922) (w 0x1fc33a8c0314ee 0x5840d887c111fa 0x1dcc1838d351ab6 0x214c08e8a9b0dbe)))))) (q (q (q (q (q (w 0x284400e80ed113a 0x66c06782710412 0x1f043a2405f8032 0x5415540a58336) (w 0x7a417f83230cea 0x8ac117822d04ee 0x299c1c1836f0e26 0x29642a88a810c52)) (q (w 0x23f403f80a303ce 0x66c0b888f7015e 0x1cb41048a11023a 0x227434486e10d1a) (w 0x7400c885301da 0xba47454015819e 0x7a40f389e304ee 0xc5c47e876f00fe))) (q (q (w 0x29469a83cf02c2 0x6c43e0828d0526 0x824508811d0336 0x2274067868d0e5a) (w 0x7400c885301da 0x36044898a58819f 0x33c0578d5b11fa 0x66c508805f002a)) (q (w 0x227400e8853023a 0x2804104801901da 0x2e7a00ac8690412 0x12d200cc4911742) (w 0x26e440e81c51b66 0x1424275405f802a 0x1714067c66f0cd6 0x4345c5876900be)))) (q (q (q (w 0x1a343e2811d0232 0x17e157815902c2 0xb6431a822d12f1 0x1b540c685c50cd6) (w 0x177c5b383010026 0x1a343e2872d00be 0x2324157815902ba 0x39c455988c31422)) (q (w 0x1ddc59d88ce80bf 0x19ac6de82dd0da2 0x21942e28247045e 0x1f145028793055e) (w 0x5c6354810d0d1a 0x5c43bb87a1119d 0x1aa408688b51186 0x1d3444e88bd1192))) (q (q (w 0x2acc54d86df00be 0x25d441a405f802a 0x71622884328363 0x14ba0d8c1b106e5) (w 0xed40bb4209823a 0x31441d417783de 0xc5c35e8177056a 0x24ba062c1a303de)) (q (w 0x66c30088210f82 0x6c40d480c503de 0x5402f88b50346 0x39c4062c6ad00bf) (w 0x11412380708363 0x443c98865022a 0x1b7c0ca8853008b 0x7430986a91536))))) (q (q (q (q (w 0x17c50081b100be 0x444149813080e3 0x4740cd82af0412 0x3b40628853113a) (w 0xbfa038c01d00e2 0x8ac0f4877f035a 0x1a34396827304ea 0x17c0388a00818b)) (q (w 0x26e44ba881c80bf 0x2e2c3b480cf0b8a 0x5408e8119021a 0x1c60ac8161055e) (w 0x1c406f84f10601 0xa54346872d0f8a 0x17c4618071855e 0x45611586a68223))) (q (q (w 0x1b7c0ca807f04e6 0xa54157811106e2 0x6f4421411180be 0x71447a41318fe6) (w 0x1da4067836912f2 0x1f140878a410eb6 0x5640ae81610d1a 0xac5ab88f4819f)) (q (w 0x9cc13a80dd0456 0x18c06785df00fe 0x25d4407813108de 0xa540a986c3104e) (w 0x5400e874b1096 0x299432989a6819f 0x1b7c067819500fe 0x230c00e81111536)))) (q (q (q (w 0x29a067c05f052a 0x16e00e8a1100b6 0x25dc4f889970481 0x9d40f482ff062e) (w 0x1cb42ef807f04e6 0x16c00a82950d1a 0x33e02f80cf02c2 0x32bc4bb86a31365)) (q (w 0x4ec3bf865b0706 0x65403f82730456 0x5414a8a9b0dbe 0x2acc02f80cf01bb) (w 0x1fc08a8b96819f 0x1c41b886df032a 0x3c2038c295055e 0x2e5a078caf518ea))) (q (q (w 0x278403f8ba50e0e 0x2a6c36f80f1104e 0x5400e80711096 0x140c41d4071852a) (w 0x39244f886e515e2 0xbfc18b897715ea 0x1fc5d28b9703d2 0xa5434685df0e5a)) (q (w 0x130404a89a68223 0x58402d8110822b 0x1c8202dc0dd02a6 0x16c078801d1422) (w 0x230c02f80cf00e2 0x177c666830080b7 0x39ba038c68d0e5a 0x652067c05b0d5a))))))) (q (q (q (q (q (q (w 0xdc436f80dd808a 0xa5402d86130762 0x16c50080cf00be 0x119a02dc8b51566) (w 0xf445128c750ebe 0x5400e829503de 0x33e02d805f0336 0xd3c08a88e51029)) (q (w 0x28940f3809f0aae 0x66c14a81ef04c6 0x214c076889d023a 0x540d480cf003a) (w 0x21a445a805b00be 0x2c44206858080b7 0x1b5c0b183d91526 0x278c15881e90116))) (q (q (w 0x1e242ad806301be 0x1243468a050d0a 0x177c09b807f0e66 0x17e237885f10c2) (w 0x21c0ca804b16d9 0x21e12f805a8097 0x204204fc01d107e 0x71c067c8670996)) (q (w 0x27c35687b50b32 0x1b7c41f885f00b6 0x3c600a801d1536 0x36041318c69105d) (w 0x4fc0ea8e0f0526 0x177c53c807f0fea 0x1b7c0788857013e 0x218c00a805b1536)))) (q (q (q (w 0x74043885281e3 0x1ab412d80f08223 0x132c40c40f18222 0x160c6e588ed1cae) (w 0x29e43f841318d52 0xe0c1e781cd105a 0x7a413b822b06d6 0x2d9c1808293062e)) (q (w 0x2a6c36f82af00e2 0x1a24370868d0e5a 0x177c03f86a902a6 0x22340078a8a80e3) (w 0xf20acc889110a 0x7414a8d4d174e 0x54078805b097a 0x1fd429d889c82c7))) (q (q (w 0x29e43d281cd1586 0x27c36f87730f6a 0x217c42b885b1536 0x58c356801500b6) (w 0x1c402d409f81e2 0x2e20d4c05b0272 0x4743aa864f062e 0x16c15781a9113a)) (q (w 0x1ab400e809f10a6 0x27e50080f102c6 0x2e626782a50685 0x3c607682131139) (w 0x3c40b082710509 0x214c076889d023a 0x14bc02d809f003a 0x4740cd86ad01e2))))) (q (q (q (q (w 0x27c42980ed113a 0x239442b40f1803a 0x214c44e811d10be 0x58e00a801d01da) (w 0x217c42d87a510ad 0x58406381428353 0xc5c1048e0f0316 0x1cc435681a916ce)) (q (w 0x2a6c34487630ee6 0x540cd805b01e2 0x214c076889d023a 0xa72063c01d013e) (w 0x27c02d86ad055a 0x87419081a881e3 0x5406380f10d5a 0x214c076889d023a))) (q (q (w 0x207204fc01d013e 0x69401188210d7a 0x66c0528219051a 0x214c076889d023a) (w 0x2802011c175003a 0xaf43fa409f813e 0x2a7c26e8a42818f 0x10242ba86970fca)) (q (w 0x30b41598161074e 0x66c5138d3502b2 0x1b7c076889d023a 0x1f4454d877d0ee6) (w 0x53412e40f18d0a 0x21c258851b0d52 0x17044a8806304e2 0x69602d81cd0b1a)))) (q (q (q (w 0x21c53c88e50f5d 0x2a6c36f81a510ae 0x20fc00a885f00b6 0x18d44ec41ad803a) (w 0x17641f081df0922 0x1b54392873307b2 0xb4470787f50106 0x278c0f482ff062e)) (q (w 0x177c066815100fe 0x18c04380df0d52 0x1a3450286890e62 0x217c02d86990f56) (w 0x218400e883f002a 0x28c5784083813e 0x754149813f019b 0x29e42ef87f500fe))) (q (q (w 0x20a40418857010e 0x1b7c41f8863035a 0x7404f80151536 0x1c4508408380b6) (w 0x214c0d28071810e 0x546041801d00b6 0x21c06f82af1421 0x744298063013e)) (q (w 0x1c402d41a58106 0x332038c1a50106 0x2994149813f15c6 0x210c41389e100fe) (w 0x20c0a881a500e2 0x27c00a8a9b0dbe 0x1e2038c05b003a 0x1440528023051a)))))) (q (q (q (q (q (w 0x356c4a887c10a36 0x5ac5298a1b0b82 0x3b40cd82711b5e 0xa4c4f48a108047) (w 0x1b843988e0f1b02 0x28440a6820880a3 0x14415984590ae6 0x1a242e08c0309b6)) (q (w 0xcd2028ca9b0ee6 0x28fc71482a30526 0x58c028858b0b1a 0x3b444e88530046) (w 0x7402d80710336 0x9ac01e4023802a 0xa544cd8d4d134e 0x12f404f8015003a))) (q (q (w 0x1c6011805180b6 0x2dc6f7878f001d 0x3c10e82c6801f 0x164c5608dd71422) (w 0x156c42981cd0b1a 0x16c0118043003a 0xa5419a400f80e2 0x16c0118043118a)) (q (w 0x29e47274079801e 0x2a6c36f86a91816 0x20fc57188428107 0x1e40ea808304aa) (w 0x740388a9b0dbe 0x1442038c00f00b6 0x1c40cd8d5b118a 0x16c0118043001e)))) (q (q (q (w 0x217c0678862801f 0x10e25f8cf08047 0x271c4b48003173d 0x58447e807f003a) (w 0x8c0988043050a 0x2b0444e867507c2 0x214c2cc81c7123e 0x54007805b003a)) (q (w 0x21c3544003813e 0x2bc00e88530087 0x2062038c003001e 0x15944188a53033a) (w 0xf84245842708b6 0x12fc6ec85750cea 0x3c05788fd00fe 0x1df444e8853023a))) (q (q (w 0x16c00e80ed1536 0x109c161801880f3 0x253c2ba85650146 0x1df403c82851ab6) (w 0x47447e8a9b00fe 0x66c076889d10a6 0x7400180af00e2 0x27c00a800f00b6)) (q (w 0x205c09880228007 0x3c2e889a11356 0x5402d801d10a6 0x1d5434781428033) (w 0x3c00c81110326 0x6654d86df0006 0x8c14988ed05a9 0x26844d5815911ca))))) (q (q (q (q (w 0x1a143e88003001e 0x3b444e811d002a 0x16c00e88530032 0x25c430688f28047) (w 0x1fc2a680c5051a 0x3c40b088fd0412 0x8c06389751a6a 0x64076889d023a)) (q (w 0x16c00e8853039a 0x660018015001e 0x10a011c25f0d51 0x2acc0078019015e) (w 0x16c12a86a88087 0xbfc1288db480e3 0x36041498317139e 0x1a24398819b1c1e))) (q (q (w 0x227408e88fd00fe 0x7442980ed015e 0x10c007801900b6 0x1e44ff888e80f3) (w 0x2274429811d11fa 0x64057804301da 0xe007801d0006 0xf442f482e706b5)) (q (w 0x133c1528dd707a6 0x7342c98ac3003a 0x164c48f80668033 0x1d545a94043839a) (w 0x50a033c3370bbe 0x22740c588ed017e 0x314063407981da 0x23f403f8083852a)))) (q (q (q (w 0x1dcc0338d3500f2 0x2b0400c80431536 0x5442981cd1586 0x3c02d801d013e) (w 0x2e402d40198006 0x121459a40438006 0xa842e086c105b6 0x2bc0114067897a)) (q (w 0x8e02d800f0032 0x20fc4238a6512c1 0x74021802300f3 0x16c007800300ce) (w 0x20a00ac015013e 0x47447e807f0172 0x54076889d10a6 0x2bc001805b003a))) (q (q (w 0xa00ac00f0032 0x1c403c400380a2 0x540cd81d50006 0x740078019015e) (w 0x1294012400380b6 0x202c4478cd11152 0xeec50d400f9192 0x660e3883c802b)) (q (w 0x9d2011c0ed1139 0xc016404384f2 0x474356851c80a3 0xc43e405b913a) (w 0x1b446cd80dc80cf 0x279412583850232 0x1a2448585a30f3a 0x20942a2805a80e3)))))))) (q (q (q (q (q (w 0x232407f8071063a 0x1a1439f8067116a 0x16e43480510c26 0x16c03cc0030af1) (w 0x39c402286a880b7 0x116344890b1cd6 0x20e43486130d5a 0x21e2d781ab03d9)) (q (w 0x27e0118e710405 0x27a051c59501a5 0x14402d80870d5a 0x215202dc08300ce) (w 0x2802043c003010e 0x474472405b80b6 0x20c50040a58046 0x12cc21c85a8816f))) (q (q (w 0xa5c08a40b98c76 0xc05b891b017f 0x286a05bc05b05ea 0x14402d80b70172) (w 0x560768014816f 0xc42e81d110a9 0x16c3568613008a 0x28040018579016e)) (q (w 0xc7431b8734808b 0x316342873f104a 0x31e028853d0089 0x242c063878b1139) (w 0x31e00188550d12 0xf1a066c5450189 0x227434486e10e62 0x184c434888f019a)))) (q (q (q (w 0x280406380b700a2 0x1140438050816f 0x19dc2cf40c7816e 0x2dc0cd88c5018e) (w 0xc028805b008a 0x11405b819b0b26 0x116500805b00a2 0x11602280030185)) (q (w 0x1cc448083f50f39 0x20a02dc2af0d12 0x18f449540b780f2 0x31e00180ee8187) (w 0x19a051c0a307ed 0x2dc04386ad013e 0x1165008083008a 0x217408e805f0e99))) (q (q (w 0x114344890b10c6 0x43406f405f913a 0xabc2a280c51026 0x144022800310d2) (w 0x17e02f808380c6 0x634213822d13f1 0x57400986cb15ae 0xea43a6818700fe)) (q (w 0x1a24398890b023a 0x4e44e86990f56 0xc643e385c50d05 0x236c6cd815d031a) (w 0x1cc4485811d0e9a 0x1a343e282af0d12 0x2de43e809f9186 0xabc05b811f01bd))))) (q (q (q (q (w 0x18c041889d00be 0x14434980450006 0x17c06588b480bf 0x21d40b887a280bf) (w 0x1f140018873092a 0x20e15780450d1a 0x2de45e8e7102e1 0x2274009800b013d)) (q (w 0x230c46480ff016e 0x114342873f0106 0x21a402f80510d26 0x4c00080668027) (w 0xc2bc800300be 0x21f42a880c48003 0x4009c00300a2 0x14f4028405f90d2))) (q (q (w 0x27e051802c8107 0x47401740b78006 0x2dc028887d0046 0x6001805f0002) (w 0x4741d482070e99 0xc00b402f830e 0x2542cd87ee802f 0x2ad40898b3d1042)) (q (w 0x3a445a405f87f2 0xbc44e40cd8006 0x130c17a80cd00be 0x1cc448586850f12) (w 0x16c18e80450d12 0x21a403380170baa 0x1544412402f8002 0x5c017805b063a)))) (q (q (w 0x42ea886900ce 0x31c043802c805f 0x1e4017405f8006 0x600b8000810f) (w 0x262c0d589ab1015 0x21c0338001002f 0x2c5a000c02f0006 0x142017c3fb17ba)) (w 0x21a403380c50a8a 0x10f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131953878523959),(1,1581242),(6,299610809315756342266617364505),(7,72544035661049635005096023),(9,1013412174699618336),(10,9187564045425270448161),(11,1121520015158812705),(12,123708950913052),(14,1581239),(15,69823066979073349246910579),(16,128657893703713),(17,704545),(18,481935193277063238),(22,16644571322),(23,1121523315238363278),(24,554663031141388825653586690108),(25,70730204160210534969458823),(26,6751801097942783492122),(27,1008920128266493985),(28,74962293200719308578742414),(29,8302025730650167312408),(30,1049465169229775018),(31,67707446821770997436784672),(33,11141234737),(34,15772106807),(35,2434173910989617617634189291880480),(36,58830448975883),(37,100955857984391787460165643),(38,70730646931632084994351118),(39,131951059804192),(40,2031802),(41,8634058125025700036743),(43,963884131992952971),(44,71333560143779537324466315),(45,34760380742478040651980832),(46,819721656997380128),(47,12482723873),(48,4746653365566915461945483857084550),(49,14698537099),(50,981868287690989591),(51,1523776),(53,936862535705043083),(55,1121498574078943347),(56,2332739577027120067499720272314400),(60,15033909281),(62,4746640986166227392676410451034144),(65,15101255866),(67,118209982685216),(69,2877773149089082458118),(70,70730425570698803507068954),(71,1080969475833340048),(72,579425762116714409197974249505),(73,60150000983179944355979436267078639656),(77,11585037196439035723821),(79,1013423728498262049),(80,1035928528602734689),(81,1121520016166486049),(82,56630150881313),(83,981884784526180375),(84,12766200861180407545948),(85,7261696920056801808792437280784448),(87,119859250954267),(88,136903090692231),(89,594277112398539006647361994839),(90,614091105900306089425457766568),(91,123708951183393),(92,1085496718249287885),(94,57495885422310813237061550586034995226),(95,132505044172945),(97,1121528814138876077),(98,684582881448091680),(99,123157785034785),(101,131955220553760),(105,8302025738899659399201),(113,950359589014364275),(115,6899897523071393882256),(116,67707446821770991665422368),(117,571983609863693244118407184416),(118,1761313),(122,64987621918987124745617555),(124,4462657536921223530864991035064458),(126,8892123343589384585248),(127,11806425149669825126432),(128,66498779238556251163148428),(129,1035941726299537547),(130,296761785104262134830914751935056557793395),(132,3210026235240592629792),(133,1288072927828508679),(139,1288072926284922887),(141,4243215061046969098272),(145,118207768879242),(147,4543799557155107736773363735101585),(150,8486470648441726771297),(153,117659959230615),(154,1288079525166710798),(155,517972787932028935),(156,123709486981143),(157,1941675),(158,72846414640353093008728209),(160,463918595677175822),(162,1396163716932059174),(163,73751411801025943633666201),(167,1121514516997644435),(171,100063678832697),(185,60150000983179944356001954265081249824),(187,136904231624737),(188,1049401942277414950),(189,83571004416057),(190,56523960509000859153277068),(191,579425459663894030720105799722),(192,66196068168295132548989075),(199,1117019163707097185),(200,1058446529826791566),(201,157232310468630),(202,157232310468622),(203,157232310435854),(204,132505111232683),(212,6937153602761000625204830342168598),(217,1085496714893525134),(218,72543814300120751296151649),(219,262462935550019368072994095133),(220,8855365002463449587776),(221,436899197003243549),(223,1121499123901980838),(224,12214525975),(225,8043708259927398817824),(227,123708950945945),(229,35738087669789),(235,128657490829387),(237,8265123247396107845654),(239,222104838832168),(240,157240297381920),(249,579425761895389517356815802482),(251,12081045649),(252,5050916748231563705910838045057138),(256,123700829937687),(261,1035933477075992609),(262,891425031574052344718489616454),(263,827016490278177945588622549056),(264,136903626514455),(266,2434168957717639150335546098057248),(267,9150566894760553275417),(271,15772082311),(273,113812004331655),(274,117659958247450),(275,8892172917275649982630),(276,1121528813870252205),(280,2140020494574620327942),(281,1121528812595183789),(292,7342497225312352008643820904333318),(295,7505070978810781986970028349177906),(297,132502292406407),(298,1013416029835419671),(303,15099944983),(304,8744693534779314937998),(312,123708951240849),(318,21377026328424071203255110887963466378533706784774),(319,1013424279260496014),(332,65893541556454353273544768),(333,10552519497145680920590),(335,8539508527291192037313336679260182),(347,1085470326815826055),(348,311),(351,100617462112370),(356,100617327632498),(357,819754100241612915),(358,1040455771086053545),(361,15033139232),(368,113259563843727),(373,11409866801),(380,57491443557272826046170042417096613903),(381,1396146674501828646),(382,1396146674501828630),(383,1396146674501730326),(384,1396146124410372118),(386,1080987069696835665),(389,1117015865776078881),(392,10552519497145412935712),(400,343),(405,69822329100303200804716659),(406,4746623651680835790558920943198214),(409,136343804387383),(414,512541936460539580095469453326),(415,1441249191900151840),(416,65894058092349051057471520),(417,1085491219214500000),(420,15034196000),(422,75264635128894884081246356),(426,136901614207129),(428,1116998273120780440),(430,1116994424628682904),(435,105563317993505),(453,684626314036174864),(454,11806735928831110512672),(456,2250764014361208225820),(458,53331615809553),(463,101716906524814),(464,864795044787683505),(465,123158188458017),(468,1288077325875019790),(469,544971292731113504),(473,15090724712026558668814),(478,1441187618913452064),(480,1441187618644951072),(481,113810863341714),(482,968376736571383955),(497,13577731441902855397424),(498,109412029908202684592807978),(500,123157450194977),(503,71032915230467808044458118),(504,132506923147430),(505,193521630584849),(507,113812339654689),(508,1121523315976626377),(512,123157181997089),(514,8486470663288824971407),(517,14831853600),(519,9187564043223495475315),(524,136905640812658),(525,1121528813870252208),(527,70428415458710186940809350),(528,113811735674913),(529,36574249231378683204739104),(530,12322888959833724805134),(535,9187514493733734596722),(544,1121528813870047413),(545,1080993118621917323),(549,56829162313820535711506753681273577530),(558,108203325485551235583762470),(559,1117024664487215239),(560,132505983885488),(561,1121528813870227632),(563,1035927981665894568),(568,136355885252723),(575,1504258905692782599),(580,9150666051479267647654),(586,981890284365807643),(588,12618608887593540706386),(595,12986944727088460570656),(604,1121528814205788361),(605,116562259992721),(609,15705333875),(612,132506252378321),(618,15235178610),(619,74962293200719306162569384),(631,1008920129541619744),(634,117112149532786),(637,981902380739747955),(645,193520556802080),(647,10552019549200209526795),(650,995415378779332723),(654,67707889642668919162667030),(658,119859249938454),(659,188022327394326),(660,1540278906820018198),(662,74962293200719305894133932),(673,14430077081),(679,708171223601909577270332014624),(681,16711778457),(689,1121528813870309552),(691,1558295504352788506),(693,981902925864427635),(694,101716839465128),(695,1121499123834781831),(700,15033958433),(701,8043708243432174264352),(702,136905372598441),(703,1612416770911297606),(704,1837521980522823709),(711,121510733349021),(712,9663946781),(713,1121528813467205789),(715,1008926176184057889),(716,1121520016166494365),(720,12987052816778052313120),(721,53330676514872),(729,29319845736435871566536763),(731,1585320401323032608),(732,1585380328196546592),(734,1693419988130267192),(739,1657386792527724592),(742,128657491705971),(744,123709487816849),(745,136905641074802),(748,1612345298024603689),(749,1396207697397170198),(751,2147663886),(755,1085494518957596841),(761,7342801794834034060705374474338346),(765,503677388429974213412066372579163946541100),(770,136904701427881),(771,8634044614227690414194),(773,886401642377635721902182555727),(775,2398328957551801188366),(776,9150666051479267508390),(778,1013423728497917985),(781,15906488491),(782,6510313504),(783,1441187618644951069),(786,111226488611836796655640624),(791,9150666050926625734753),(793,104576326629737570555781179),(800,103371644061222677013782550),(812,8892371099301170503857),(814,132503433461929),(819,1008905284457136161),(826,5839044663),(827,105565599793213),(828,3357699279667998572614),(834,413),(836,432),(838,420),(840,132506722082992),(842,1058472370632253579),(844,416),(845,424),(846,481935743771099215),(852,2147696662),(853,517970588104056911),(858,11409670193),(860,8855473062467838156848),(866,96722588789153246367678496),(867,131956831363128),(868,213856219643910),(869,8486466158039661658246),(871,113811265994887),(873,63228026216470),(874,222652312666118),(875,224851335921670),(877,59487983428382150590640564383324520527),(878,3481969),(879,3514655),(880,3547451),(881,69823804902845401987997718),(884,517972787932479526),(885,1121528813870243985),(886,1085493966584332461),(887,8855473096551423549472),(888,75264487744095128156168307),(889,1058472921126330575),(890,62128917127200),(891,3288653839),(892,124523824041332731275378705),(893,3383583),(894,119861130453107),(897,9150593972441799458873),(898,529901812135089093925043077267),(900,10552519497147426201632),(901,53332488618016),(902,1121502422638174368),(903,57494912166266088324436146942078353434),(904,869297544232173721),(905,32989308665882),(907,127005875159182),(908,2140056523923073073162),(910,3209985700643714891790),(911,114363102224523),(913,157240565883023),(916,3383607),(917,15436669079),(920,3547447),(923,7084387495550453817376),(924,127005874192410),(925,569518312461471699435135221875),(926,7785363769252576936051),(928,132503433453707),(929,3547457),(932,409871001766641678),(934,1288077325875019802),(935,35738154827808),(936,224306009833544),(937,7896143326083057901707),(938,8043708236829399711766),(939,75264487744095128089059443),(944,517972787932512298),(945,3514703),(949,1085496166010282144),(950,1116998272919207993),(951,1396163716999208998),(952,2951834876848168452113),(953,3514711),(954,132504037228577),(955,16711868440),(958,3514715),(963,11806208971389213605905),(966,1499200),(972,9187564043226314358990),(973,8634112177563386011744),(974,35737886392352),(975,3481959),(978,103367400792108542871592982),(980,105563586494497),(981,3416427),(982,3481963),(988,1080987070167130256),(989,1612416773058781282),(991,12765664862997775466555),(994,3449203),(996,1035951072483262497),(997,96723215973969593341706272),(999,8634008573885799350410),(1001,1121528813870080169),(1002,851280397144834163),(1004,968374537145335946),(1005,3948067152569081397327),(1007,70730425516595134570651674),(1012,72542412189929220567335027),(1021,8597025012095827361942),(1028,1103481976277581939),(1035,117659959230487),(1068,1859771),(1078,8043735295270669844679),(1096,1085473625619013777),(1112,123158188490785),(1120,9150638968851158327395),(1126,1085494516138827890),(1130,113813011112078),(1131,2398328957551801221134),(1132,136902151053472),(1138,56630687948822),(1139,4243161012350191083534),(1140,50029926785038),(1141,1008919579114192929),(1142,1035947773545725979),(1143,50032745381907),(1146,58830449360938),(1148,75264524655616365983866994),(1149,1441253589946597408),(1150,30238314774542),(1151,5839044630),(1152,35738154893344),(1153,9150666051479267770566),(1155,116562125701262),(1157,3547423),(1158,101167351906439),(1159,9187564043223428407410),(1160,1121523862913581171),(1165,123158188392481),(1166,15200662105623265550368),(1167,1013428127551463581),(1169,11437526296992653131814),(1171,119860928594035),(1172,1288082823433101326),(1174,127558852821175),(1176,136904768463029),(1177,981890282352754721),(1178,3514721),(1179,29319845686888028321480733),(1180,3481935),(1181,101716369670293),(1182,9187496482082192269426),(1183,596757829619333372897213603982),(1184,132502762373262),(1185,1121528813870391469),(1187,102814874558598),(1188,1121528813870309583),(1193,12766200861180407021594),(1194,7453281838030795161739),(1196,1121496924475826326),(1197,508942496047562769),(1199,11437526309087952166950),(1200,50031738748942),(1204,8634058125027579355278),(1205,127005875388566),(1206,1040453024387555530),(1208,12953485489),(1211,132504104698040),(1212,517973337956999210),(1213,2066283061724913516558),(1214,3416411),(1216,9150512907648506642489),(1220,100616522113121),(1221,12886179873),(1224,11544100917),(1225,1013423729370464327),(1229,8892384600202501554342),(1230,127558852591799),(1231,127005875323022),(1233,12322933991431280402446),(1234,1085497268072366281),(1237,136904298438801),(1238,1008926173768187931),(1239,102816149545099),(1240,113812004274315),(1242,75264524642109966758838415),(1243,15975628001108501463062),(1245,66497856869814173953056908),(1247,113811266052235),(1251,8634058125027579117706),(1253,1085496168627437740),(1257,1117010369091010712),(1258,1080992018774810792),(1259,9187564044875917443243),(1262,1396207699544703031),(1264,1288061931168702478),(1265,1053944578527314058),(1269,132505379938511),(1270,1288079526508888075),(1271,111829881547431942942285874),(1272,12684992654),(1273,11409891470),(1275,11806461178467179749408),(1277,1288077326143430681),(1278,100616656527502),(1279,9664323599),(1280,1925234),(1281,1013428127551553686),(1282,3449191),(1285,118211594215559),(1288,1794162),(1290,15101255884),(1293,16711950540),(1296,136355885195379),(1297,869298094323687600),(1300,1532018),(1303,6863013053118949515321),(1304,614091105900292546737584013479),(1305,4464621025926280831008),(1306,1288077324331466777),(1307,100617461899411),(1308,8486488679886492393677),(1310,13577312604388260847633),(1314,8855369509365907325070),(1317,7505387856700126030729720984199195),(1320,1747449987975569480),(1325,9187564044875917402320),(1326,86446682532540587306393626),(1327,62126769504273),(1328,1053956124741918855),(1330,927841588460568591),(1332,1040449725517127830),(1333,8855301950424768381072),(1337,15090724729618744590346),(1338,1085494518957400233),(1340,1288072926284922897),(1341,614091105900292572028834799814),(1344,1013416031648391321),(1345,8486466158589753508040),(1347,1288079524898250777),(1348,62128917176352),(1350,13208413754460270772294),(1351,1053965470992777249),(1353,13208386729564038815782),(1355,127008761307271),(1356,106115422724241),(1357,428),(1358,6510215200),(1361,5030617005654120920731282910216344),(1364,1085496168560328873),(1370,8855477611153751400601),(1374,986402681496641678),(1375,123708011454488),(1376,10200997911),(1377,132506251927705),(1378,4888640139939974774716667598012592),(1379,842273747645841542),(1380,106115489988665),(1381,96768433021074),(1384,12618554831199376433222),(1385,75264524642109967228846280),(1386,544757697290793403921059741836),(1389,4132561606655254822952),(1390,827016490425324027076103684110),(1396,1085495067505336465),(1397,1288072928499548177),(1403,69823509831548701609443443),(1405,127008761372807),(1406,127008761258150),(1410,127008761004201),(1415,12618694466427324948502),(1416,12987016787981905428497),(1419,16711868620),(1420,1121523315976560841),(1421,1044962122311319758),(1423,12322934004626561294353),(1425,842273746773524627),(1426,9187528014429362249878),(1427,554663029812921475432974958618),(1429,132506856513737),(1431,106115422945453),(1434,1035945575999725770),(1438,8265109719003764891705),(1443,1085496168627699915),(1446,9187564044874642219212),(1447,136354475983053),(1449,837748700830187535),(1453,544759813907237043329574289551),(1457,1040449725315375251),(1468,1121528813870399686),(1476,708163969013839111175342243872),(1478,123709890822301),(1479,129206509478033),(1483,132502560841870),(1486,8486322022508338987142),(1487,1035927981263011974),(1492,127007485935751),(1501,127005405561001),(1503,106115557187752),(1505,1040448076048335047),(1506,113809252540550),(1507,12987016787981905813536),(1512,13892731023),(1517,128648968003659),(1523,1040455773166624934),(1524,968382784086392978),(1525,72543814313632103021019278),(1526,11437499272096421175334),(1527,118211661652110),(1528,936862535705018507),(1529,1044962121573064870),(1530,127008760782983),(1531,1085496166949920910),(1532,1121528813870399654),(1533,1053963823470960778),(1534,1049465171377447046),(1539,72846414752957380498432167),(1540,118209782366343),(1542,1080966175620202523),(1544,132504104640691),(1550,56826413423925238221193362),(1551,102815814008966),(1555,8523413693231168536710),(1557,12416532649),(1561,119857237205085),(1569,13577312602188029632529),(1572,1121528814071316649),(1573,136902151184556),(1577,56826413423925238221193367),(1581,102815478538382),(1582,7121285482899320234127),(1583,103916399698089),(1585,123159933321309),(1587,127008761053319),(1589,127558852501670),(1591,9187577558973266985127),(1600,132505379938449),(1603,16108036281),(1604,136904701657257),(1607,981896331680506002),(1610,1085473625686319257),(1612,9187564042676491477199),(1622,128104917180558),(1623,15637749902),(1626,1121520015226929305),(1629,117657945956491),(1630,123159665287320),(1637,74962293200719305290121384),(1640,126457662332999),(1642,8523413690482456576143),(1648,4746653365566915461945481910894726),(1652,1950106471165780006),(1660,1121523862846480534),(1667,968375087236792473),(1668,927838291402875024),(1670,8634058125023820988487),(1673,842274297670189194),(1676,127008761233591),(1677,70730204160208885702017159),(1678,9150666051479267631272),(1679,842273747646120104),(1682,2250764014361141116938),(1690,981868291314892833),(1693,8633913996644156047532),(1700,127005942538418),(1703,127006546411689),(1704,986391134543888539),(1708,136901614297260),(1709,85772108693537),(1710,119857236893723),(1713,8265123242997524987979),(1716,12765664862997775466522),(1720,963872585039691799),(1728,106115489857681),(1729,869297544030847121),(1735,9150666051479267491982),(1740,869298094256513184),(1742,1121530463808970936),(1744,1085497267669303441),(1746,16174710961),(1748,136905372737745),(1751,8486515704233438339277),(1755,96768432070671),(1756,3408064),(1763,1121528813467697312),(1765,1080983769819512859),(1784,132506654687401),(1787,103916399558813),(1795,11342585991),(1800,102815948218510),(1804,8265136755452319170704),(1807,981902378725490711),(1812,123709756219537),(1816,1085496168627544240),(1822,98967926169768),(1825,869298093987930257),(1837,72846488427326089379152024),(1845,1288149352677900302),(1848,14631256091),(1851,9150666051479267893455),(1857,1085496168560468137),(1858,13826056343),(1868,986402131471908998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456284 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c44e8a110e11 0x1a24485800105ea 0x21e00185790003 0x223c40581d70ee1) (w 0x14400b887c819b 0x600080870006 0x22b2043c73f067d 0x16c0f5817300e2)) (q (w 0x1eac344873117da 0x26c2fd40718d32 0x1a2437085c50126 0xabc34c87ab140a) (w 0x24e18d868d0f8a 0x1a2448580810a1d 0x24e04988bc8103 0x191c43e88c300e2))) (q (q (w 0x402888690d26 0x16a038c003008a 0x24c34c87ab02e6 0x1c603c80708127) (w 0x191c02886930125 0x21a403388c30002 0x5c0284093808a 0x24c03380710006)) (q (w 0x28e408e852480e3 0x152c4f58545113a 0x28440e140938aa6 0x26c04980008137) (w 0x1c417a88b5018a 0x24e434806700a2 0x24c009c01310d1 0x27ac51c8b4c8127)))) (q (q (q (w 0x2ec03986428137 0x50432f807f04c2 0x165c3ed842d0926 0x4f414b88eb1422) (w 0x66c4c5891b0f92 0xbd400180210046 0x24c02280710002 0x262c2c9802c80e3)) (q (w 0x24c0cd80010006 0xa5c1a1402d80e2 0x1bac0fc4071899e 0x2af42e640739236) (w 0x154c54e87990926 0x103c41282690a8a 0x16c45a8317063a 0x2fe403385d510d2))) (q (q (w 0xb400080450986 0x1bac48d405b80a2 0x130c02d80ed0f32 0x14401680450006) (w 0x42444e405b8002 0x43ce82790ac6 0x21a40338051005a 0xf7c6d284628127)) (q (w 0x367459585d30832 0x1440228093062e 0x24e02d802d0002 0x16c04980ed00e5) (w 0x401682f50006 0x4e009805b80a2 0x66c6e38da914b5 0x114028805b0026))))) (q (q (q (q (w 0x106a000c001005a 0x1e62009c5fd180e 0x214a016c4c30a7a 0x1ad43ce40458002) (w 0x24440f383170472 0x2c4004812b19f2 0x1fc4b088a880b7 0x1504306805a80e7)) (q (w 0x1efc454405b8886 0x16c44e86cb084e 0x25f4033886900e6 0x1bc05880031b72) (w 0x16e02280510d5a 0x17c432480470e9d 0x292c6b440938c2e 0x1a343e28a9b0efa))) (q (q (w 0x2ee27186990f56 0x14458b843709dd 0x11e2ec8046818b 0x31602d80c50b99) (w 0x1cc27b840b16b5 0x22d4083814d0012 0x1fc04b85df032a 0x1a2448580b1018a)) (q (w 0x316028804510d2 0x22f454985c50125 0x278c0f4887d1186 0x1a4c00180631192) (w 0x1a643d5868d140a 0x2c436584270b9a 0x14402d804510d2 0xfcc4054093818a)))) (q (q (q (w 0x22d446486850f12 0x2804049c093012a 0x33e4df8d3a818b 0x37663189371079) (w 0x15d40c1854303b9 0x323c02a843b0b66 0x2b5202ac003084e 0x1364232854503ba)) (q (w 0x23542468beb0f72 0x202c25780dd00aa 0x2324001887d1152 0xe840fb8869116a) (w 0x181c00480cf04f2 0x2c4508893d0006 0x14404980c50b9e 0xfcc13e4055808a))) (q (q (w 0x39ac35488ef0022 0x1a143c48e711152 0x22d446486891216 0x284402a86cb084e) (w 0x24c02280b1018a 0x1cc434401180a2 0x4604980111422 0x8fc71e833b0655)) (q (w 0x7f4037899f04ea 0x35c439e8a6880ab 0x1fd4141860f020e 0x4ac592409390c6) (w 0x2c45f3800917e6 0x3ac03240c583fa 0x8e413782790c1e 0x1fc3c681fd03ce)))))) (q (q (q (q (q (w 0x24c062889d0d5a 0xcac18b83470676 0x15403f8095012e 0x7f4037878d0162) (w 0x24e0288011008a 0x32ec3f4854b0975 0x278c13a82370e3e 0x130c5f38717133e)) (q (w 0x297c40540c583fa 0xcac18b88c901bb 0x24c0628095012e 0x4402280b10f1a) (w 0x1354644409380a2 0xd1c6a482bf03ce 0x267c4f182371976 0x280450881f30e2e))) (q (q (w 0x24c008804503fa 0x26dc34440df80a2 0x35244b58317020e 0x1e3406f8bd10592) (w 0x4402281fd0126 0x25451b81908023 0xdc48d83a30012 0x3b400180938d2a)) (q (w 0x37e000801110a6 0x3a641398a370ccd 0x2ec3b085970456 0x2542e286cb084e) (w 0x3b448d83a30f92 0x271a05dc023006e 0x10044df827300c2 0x2ec508893d03ce)))) (q (q (q (w 0x173c48d809513fa 0xc06f802100a2 0x214c01b80c701da 0xfba030c0010022) (w 0xe8c04a81910672 0x214c04880371236 0x18401bc0030002 0xb440db40118022)) (q (w 0x1c4c48082450502 0x54c1c481cb0e9e 0x2dc02d8a0080c3 0x36bc50d405b8022) (w 0x4402885cd0a7a 0x20c008409180b6 0x31e67089c68107 0x1b2c063843b1435))) (q (q (w 0x445088a610106 0x114048805100b6 0x298430380088107 0x71c6b840df812e) (w 0x1a2448585df0536 0x20c03f80df00e6 0x114048805b1422 0x44001809f0022)) (q (w 0x65c09a806480b7 0x202c14180b280cb 0x39aa039c0030782 0xd1c039873f0df6) (w 0x25404b832b062e 0x1ab4500805500fe 0x227410f878d00a2 0x16c02280110de6))))) (q (q (q (q (w 0x25c351832a80ab 0x298426180c5125a 0x16c028804500aa 0x278c2a88cba80e7) (w 0x3522041c1fd0e2e 0xa0c16480eb062e 0x2324454880b0012 0x20c04a80970f1a)) (q (w 0x14f40398a1110d2 0x298402d801100a2 0x4202ac04500aa 0xf7a008c055016e) (w 0x107c25c86a50a32 0x2c5c365862d0c42 0x2e405881b30676 0x227419e88a880ab))) (q (q (w 0x1fc35680b9162e 0x114028806f00aa 0x206a02dc8690022 0x2c5c2a9889d11ce) (w 0x1ab405c805b113e 0x144037805500fe 0x2e450d8011008a 0x217202ac01100a2)) (q (w 0x54c01a405b953a 0x19dc54e883310e2 0x154c0ee805b01f2 0x15c424784930982) (w 0x2c5c36584070ad2 0x245fb8003169a 0x4402885cd00c6 0x16e022805514c2)))) (q (q (q (w 0x173402d84b31579 0x1f3a02dc01100aa 0x11402a85cd00c6 0x59c2c780f880e7) (w 0x35c42ef408387b6 0x43c4f0880c8123 0x24454d85df0dbe 0x2c5c0ee889d0106)) (q (w 0x18c0018b4d0aa6 0x8cc0a781e680c7 0x18c1ee84b30136 0x16c03f809500e6) (w 0x14402a85cd00de 0x173464c80450022 0x156008805500a2 0x1d040f3828b019d))) (q (q (w 0x13d4217405b8022 0x8cc2be81e680c7 0x23e4164806313d6 0x18e0048a011422) (w 0x280450888f900b6 0x4402a80510162 0x30c2614055808a 0x1bc039cbf903ce)) (q (w 0x7f400880510882 0x8a2041c04500aa 0x35644ce839f0906 0x233402885fd0882) (w 0x11402a81fd0106 0x12f413f40558022 0x3b400a80928107 0x28c05d8a8e802b))))))) (q (q (q (q (q (q (w 0x44001801500be 0x154429805100de 0x110403940158002 0x144037801503fa) (w 0x5600088530022 0x16c051803700c5 0x2c45008a1111f2 0x154429801500a2)) (q (w 0x4600080030022 0x5648184b7091d 0x12ec247806b1785 0x1565a3848c806f) (w 0x18c421384b91505 0x212202dc9790ec2 0x4001884101d2 0xfc033405f8022))) (q (q (w 0xfe02f80030022 0x20da02fc011111d 0x14f401f406180c2 0x2392033c05100c7) (w 0x83c7148813021e 0x1ae008800310d6 0x1ce0088e291711 0x24e00187370625)) (q (w 0x7a4049810711c9 0x18403983e70dd2 0x1ab4344890b1356 0x11c3a74061808a) (w 0x221c1418a5f0b8a 0x11e34d879f0ff2 0x440238b1f1015 0x184349869b1272)))) (q (q (q (w 0x24e444e806b10d2 0x14435680670d36 0x38a42a74061807e 0x103410a406b9356) (w 0x2142528c431346 0x221403588010506 0xc030887310be 0x24e436e8693007e)) (q (w 0x19c344890b0d36 0xc4a030c01100a2 0x35c41a389590eae 0x1dcc44e81a9020e) (w 0xea039c0111536 0x125414c8a350aea 0x19dc01a403b8006 0xfc00189ab1aba))) (q (q (w 0xfc022803b006b 0x19c344890b113a 0xbe201dc06100a2 0x22a409a816113fe) (w 0x1df4344890b0c26 0x24e00887551536 0x2c7c3fe86331005 0x1a4c0088093008e)) (q (w 0x2a6c3be869b1272 0xc039803b0682 0x144033889d008a 0x297201dc0610022) (w 0x21cc42f88ed006a 0x1a2448580610076 0x1440088003008a 0x11e508803b9192))))) (q (q (q (q (w 0x186008800300f9 0x1f6c05784970179 0x216c43089ab085a 0x1a6c49c801110ae) (w 0xd2039ca9b0efa 0x1840398045008e 0x1445008063113a 0xd601f803b008e)) (q (w 0x227401a800f1185 0x2804023801100c6 0x22f4464803b00a2 0xc4d58676801f) (w 0x28bc3ce4035807e 0x7c6848279011e 0x1e340fe80110006 0x39aa00fc00f008a))) (q (q (w 0x7c508888f13fe 0x1b7c39f86c5006a 0x1e340088a9b0d0a 0xd60078051008a) (w 0x303450889ab003d 0xfc00787391b96 0x3e01a8051008a 0x3a00fc1251219)) (q (w 0x1ea201ac0030af2 0xd44d5803b8aa2 0xd600780510006 0xc48d855106cd) (w 0x3e01a800f00a2 0xd6050898904a5 0x11e0288551007d 0x29e441589ab0fed)))) (q (q (q (w 0x19c44e810f13f6 0xfc02886891216 0x11c409886b10aa 0x242030c0030022) (w 0x127c106406396a6 0x10941f387a70b8a 0x43c40e8a73103e 0x2145758a7902ba)) (q (w 0x3c32380631016 0x1e7c49c86891216 0x266a031c89d0d36 0x133c33083e70afe) (w 0x1ab4031829700d6 0x242c02f869b0f3e 0x1a4c007889d0d12 0x2274008844a80c7))) (q (q (w 0x1ce1c5875480d7 0x2e5c14b861b1b41 0x19403f808500e6 0x4402f806300d6) (w 0x1a244858a9b0ee6 0xc42008c00f113a 0x1a2448580111422 0x18401f804700a2)) (q (w 0x79a008c067113a 0x7f403784c307e2 0x17f4022892d0882 0x1160088051001e) (w 0x15f40f3890f10a5 0x151c26489430002 0xfc0228051001e 0x1c403c40018022)))))) (q (q (q (q (q (w 0xc00087750336 0xe544014001801e 0x1dcc3204003910e 0x3344374400f9536) (w 0x2008c8bd1186 0x1abc000403f86c2 0x11dc1d98580808b 0x23d45468853178e)) (q (w 0x1a143c485c5111e 0x1a6c3cf86891216 0x11e46488bd0dea 0x9bc04a82790c49) (w 0x14622e81e904ee 0x177c06480490461 0x914136807f032a 0xf8c0f4801b04f2))) (q (q (w 0x17142f7845d151a 0x1a2448586850f6e 0x22f401f869b0f3e 0x21f200dc8c9008e) (w 0x1ac40004047871a 0x17e15d80008093 0x2030c2c10001 0xe6400040638726)) (q (w 0x19e11e800080cb 0x2035c37d0001 0x5b4000406f82de 0x1e61bc800080e7) (w 0x203ec1690001 0xe5c000408f86fe 0x24e0b280008123 0x204dc3810001)))) (q (q (q (w 0xddc000409f9452 0x2ce11a8000815f 0x205bc23b0001 0xb1400040b986f6) (w 0x2f61ba80008177 0x2061c39b0001 0xfc11840c59362 0x33e62d80008193)) (q (w 0x206fcbe90001 0x2c8c00040e998a6 0x3be635800081d7 0x2078cc5d0001) (w 0x2cbc00040f998be 0x43668f80008213 0x3492087c03f0e31 0x2efc0004111807e))) (q (q (w 0x45642c80008227 0xe4208ccd510001 0x3844000411f807e 0x4c64a38000824b) (w 0x209acd830001 0x344c000413d878a 0x5063e98000827f 0x20a1cdf70001)) (q (w 0x6fc00041519532 0x566113800082a7 0x20aec9af0001 0x1c4400041619122) (w 0x5963fd800082c7 0x2081c1030001 0xadc00041678446 0x39e073800082d3))))) (q (q (q (q (w 0x20b5c70d0001 0x1bb4000416d983e 0x5c63b5800082df 0x20b9cac70001) (w 0xfc12441838ade 0x5f60be8000830f 0x32000cc1d0001 0x27cc0f3400d807e)) (q (w 0x213c4ad87f2807f 0x1d3c0dc418b9082 0x18d412282470b8e 0x32606486850f6e) (w 0x4741d48db70601 0x54a0c6c7311216 0x54a0c8c34503e2 0x126444e419d8eae))) (q (q (w 0x6a646088ba834b 0x1b3a0d6c1771235 0x282a0d8c0991a36 0x142b58275124e) (w 0x1174491884a8367 0x233c18b86c6836f 0x232431288bc8373 0x6e41e682790526)) (q (w 0x22d434287b7119e 0x6f622e88bc8373 0x202c04a827503d2 0x9e402e41bf8df2) (w 0x233c46481bf0387 0x2bc0dc88c310fa 0x22d434d879f0d0a 0x2441e541b9808a)))) (q (q (q (w 0x271c13380951236 0x1b1c568831707c2 0x8c0d188cf107a 0x2a6c3b981b90336) (w 0x11445a80b70092 0x6fe0e485b88373 0x6942718e1f001d 0x32c0d2c0ed0046)) (q (w 0x6e445a8a9b0ee6 0x14445e40cb8092 0x11446188b51192 0x1edc34d879f119e) (w 0x9e435c40518d0a 0x2440df83d11b02 0x1a143c4801b107a 0x230c45a81a5119e))) (q (q (w 0x1440228a9b0ee6 0x223c250891c8037 0x21f446786851192 0x14400d887d035e) (w 0x27c02480cb116a 0x220436d88a48037 0x177c08e818a80a3 0x62e08e851c8197)) (q (w 0x1a2448589290eed 0x22c2ae8b10834b 0x230c2e2813711ea 0x2e7c11586850f12) (w 0x69403f89c707fa 0x56c022810308de 0x22f442988a902be 0x844429408b9192)))))))) (q (q (q (q (q (q (q (w 0x1a24485808b0326 0x22740c588528117 0x27c00d80490116 0x56e47781868117) (w 0x75c2e2804b0216 0x22a445e88c3111e 0x1a2448580451192 0x1a6c3d68a9b0ec6)) (q (w 0x124045809f10a6 0x57e5c785528117 0x246c0af80a511d5 0x6c0bb87c90746) (w 0x19d20afc08b10a6 0x40c04a89c707c2 0x1f2448d80a511d6 0x8c429817702be))) (q (q (w 0x22d400d80490116 0x22e13d874e8037 0x25dc0488c330c39 0x47a048c2950a5a) (w 0x1fc16e80a591d2 0x17b465782050b7a 0x9e412589cb1996 0x21f418f83ab13ee)) (q (w 0x1a143e886890e86 0x244467816f1152 0xf44e5409182de 0x24400d403d82de) (w 0x2464298049008a 0x3124625811312ed 0x31244c8415f852a 0x1e74126827915b6)))) (q (q (q (w 0x22a0c5c6470b46 0x10ac0c585fb049a 0x1a4c323897911ea 0x1a343e2869b0f3e) (w 0x1d0c3c388c30b8a 0xc64088408b8d12 0xf413c874f0f3a 0x1e1c040808b0456)) (q (w 0x22f4461880b0b8a 0x2fc344874302de 0x57c024887d1152 0x6c0b780450122) (w 0x20645a809f10a6 0x2040cd81711235 0x206022801b017e 0x230c0eb85c502b5))) (q (q (w 0x27b434d87ad117a 0x42c045c6891216 0x1a24485888f0123 0x12442988a9013e) (w 0x27a088c0450102 0x2a6c08e87730f4a 0x5c43e4859711d6 0x4440cd802310a6)) (q (w 0x12400d80450102 0x22d40b3818e8037 0x2a2444040818036 0x249c29941119192) (w 0x108c43f412d825a 0x23bc064415f90d6 0x57c21683e50096 0x171454683e1025a))))) (q (q (q (q (w 0x1d8c344890b003a 0x1a6c3d6879f1536 0x18bc00580051192 0x12c0ad40c98dde) (w 0x32444681a9085a 0x2a6c3b186891216 0x2c464869b0f5a 0x12e46181110c5e)) (q (w 0x1f24475860b0615 0x232402580230042 0x12e34d879f003a 0x32644083950ff9) (w 0x1d4452884e10d39 0x168447786d70d92 0x57c21684a713da 0x1a2448580030192))) (q (q (w 0x432001c6850f12 0x5a460481b30522 0xd400580030193 0xd448d801d0142) (w 0x74024804b119e 0xe04080450036 0x61c04483eb0e91 0x1aac01188ef13da)) (q (w 0x22b43cd8d631106 0x1eb400188ab113e 0x204344869b1216 0xe04f8049008a) (w 0xcb201ac0451185 0x1ba42ef83e1026e 0x54c18781e9020e 0x4940f3810d0676)))) (q (q (q (w 0x12e0c8809d012a 0x18d42ec82d7023d 0x28f452f874f0376 0x21f44058283095e) (w 0x1a6c3cf86850f6e 0x12e00e804b0b8a 0x15c04d841f1261 0x79c063810d016e)) (q (w 0x2c40c88095024a 0x232402588a880af 0x12e45e8035008a 0x246a040c0950249) (w 0x27600e80ed00ae 0x2861ee84b30465 0x25c58b84b317e1 0x79c19d81528223))) (q (q (w 0x47e0c880b304d6 0x15602a87bb091d 0x44605881110011 0x53c58b80a103cd) (w 0x152050c1910222 0x28402540558b8a 0x9a40bc8e308143 0x53418a809b03d2)) (q (w 0x242c2ef8195020e 0x25c0b9807f0d12 0x124c02d80550456 0x12c0588045153a) (w 0x22f4050869b0f3e 0xc022809d006a 0xd645a80490036 0x12e059818302d9)))))) (q (q (q (q (q (w 0x128401283eb0115 0x22f446188a9111e 0x11401a80491192 0x1d4230846c804b) (w 0x2c5c0f384c70c7e 0x5742248009029e 0x22041ca87fd052e 0x61a02ac0c90322)) (q (w 0x16e21685c508fe 0x10b44778075917a 0x223c4f688c3013b 0x1d8c344890b00aa) (w 0x11434d87ad1536 0x22dc08d889680ab 0x22a444789ed013a 0x242c3b187ad00aa))) (q (q (w 0x1143448a9b0d36 0x6c0018049004a 0x10b433c4003806a 0x165c47583e709c6) (w 0x8601180210f92 0x1eb4012c9ed00b5 0x23bc34d86df0ec6 0x22b46b188831536)) (q (w 0x8400188ab113e 0x740248045006a 0x58a001c09f0036 0x17cc43a401b83a6) (w 0x2a1c10b82fe8043 0x23a4053403584aa 0x15654d86df032e 0x554354813910a5)))) (q (q (q (w 0x214a04ec91f107a 0x31c03f80a18752 0x2c654d86df113a 0x44634d879f0379) (w 0x2ac0f480430755 0x1e7c4b483e10222 0x230c42988cf0d36 0x23a400c8ac08087)) (q (w 0x214c021807f032e 0x22a454d86df013a 0x23a200cc0031192 0x64058404380fe) (w 0x660248045016e 0x27644e88170a4d 0x25c4058c0631501 0x233c02e80aa8223))) (q (q (w 0xf841fe809d0222 0x2640d8896904f2 0x1a6c3b9879f0032 0xc02480451536) (w 0x99c0cc4019816e 0x11400c84bd0072 0x1b7c04840198006 0x6444788531536)) (q (w 0x6602480451152 0x332a02ecac1104d 0x11c2048c9cb195a 0xe0c03082f301ea) (w 0x79c09180f3062e 0xa443e583c10e9e 0x1cfc05b80b304f2 0x288c16540998d0a))))) (q (q (q (q (w 0x2c04540ab8faa 0x65c02a805c8017 0xf4c0e68a9b0dbe 0x6e233801b1856) (w 0x1565cf807f0006 0x2e7c02a80f10011 0x14e08180530206 0x156139828d1739)) (q (w 0x10140f380b1102d 0x3c4143828d124e 0x1fc0cb81070036 0x15654d86df00aa) (w 0x37c44e88170c81 0x9cc013802b0222 0x205a013c00504ee 0x15ac0cb801b0222))) (q (q (w 0x14c02a802700fe 0x2a6c3b986df0032 0x6e0248003008a 0x6dc0f481c304dd) (w 0x26c15488c910fa 0x233c46180470706 0x1a2439886850e7e 0x11400c869b0f3e)) (q (w 0xa5401e401b8036 0x214c1d5887c804f 0x6c013803d04f2 0x660228019119e) (w 0x2a6c36f80a11139 0x6600c809e8037 0xcc5cf4027811e 0x1b7c0ca402b8206)))) (q (q (q (w 0x114015807f1536 0x1240138019029a 0x214c10086a8804f 0x640a680030e1e) (w 0x11454d877d0dbe 0x9ba00cc049004e 0x27a013c2210436 0x343429440198032)) (q (w 0x71c3698d348067 0x8c08e8591107a 0x64024885304e2 0x37443e403d8006) (w 0x82c4f7845d05ee 0xf844b480951192 0x1dcc3cf87c50a52 0x1a34467811d09c6))) (q (q (w 0x230c4548a9b0d36 0x20a023c8530046 0x11c25e834304ce 0x6402280490336) (w 0x1852023c03d0006 0xf4023802b012a 0x11400180190092 0x71c2dd8aa28057)) (q (w 0xf6076819b01a6 0x3a015c02b013d 0x214c011811d0092 0x1dd200cc02b0032) (w 0x27a015c19b00e2 0x4446ad40198032 0x14e1498272808f 0x2cc0b588d903cd))))))) (q (q (q (q (q (q (w 0x17603f801a80ab 0x6c08e807f0065 0x1dcc454885309c6 0x227408180339536) (w 0x6402480450a7a 0x47432040718006 0x227454d877310a6 0xc00c80710a7a)) (q (w 0x14f400140718092 0x1c6038809e8107 0x205c007899311fd 0x6402485511436) (w 0x3b4011819b0006 0x35a2007c09f00e2 0x5cc186401997b6 0x9e40f380c503e2))) (q (q (w 0x21f4480874f062e 0x741c180650186 0x3dc072407182ce 0x7c4135835f17de) (w 0x743ec813d0256 0x5b405b8003038e 0x3aa050c00f02ce 0x1fc1358197020e)) (q (w 0x2e40b680a1018e 0x2a6c36f8049016e 0x2860078167008a 0x31413c817b0781) (w 0x233c04d817310fa 0xc03881c70142 0x1a243a18167003a 0x24ec0724071801e)))) (q (q (q (w 0x1f6409e8bef03e2 0x1fc35480c7020e 0x5b445488e902aa 0x59c05980b70172) (w 0x1c441e8049008a 0x341c4124071801e 0x21f448083170662 0x28600e809b0706)) (q (w 0xfc4aa843b1405 0xf0c06280970612 0x28402f80bb02e6 0x233c00781670006) (w 0xc3c0f082728163 0x1d3c069c31704f2 0x26c1c1887d1202 0x37654d86df003a))) (q (q (w 0x22f4197810f0ec1 0x90c21382d71186 0xfc365874f0782 0x104062809704f2) (w 0x37402f817310fa 0x1d0c03888cf0162 0x27c0b3801d0d12 0x31a020c045001e)) (q (w 0xc05b811f0a7a 0x412038c00f02ce 0x4fc004833b0a8e 0x1fc0cb810712b2) (w 0x2a6c36f8167018e 0x1c404d8143013e 0x11402480030a7a 0x2c600780410322))))) (q (q (q (q (w 0x26c0588a6b0189 0x15c0388191003a 0x11402480030a7a 0x1d5a02bc00f0082) (w 0x15c05d83c30606 0x27c022804100e2 0x1082020c049001e 0x12402080a3007a)) (q (w 0x3c022801d0006 0x1f641358038807b 0x59c05b81730006 0x99c3304041801e) (w 0x2dc02080c717fa 0x12f453d800f02ce 0x1cac18a40418006 0xa2c086803904d2))) (q (q (w 0x10432e80b50cc2 0x12f4007804914f6 0x1a8c0a940398006 0x2cd45628b4704d2) (w 0x12f40b380c70a9a 0x10600780031932 0x10404b8bf70ea5 0xf425e80390106)) (q (w 0xe6022800f0006 0x11445480ed0015 0x30403a88c28017 0x1eb44f6800b02da) (w 0x2a6c34d86df0ec6 0x11401c88a9111e 0x2e04f80ed0092 0x138c0c481d70acd)))) (q (q (q (w 0x1df43b980230c82 0xf6454888f1536 0x10604284a50099 0x15e022808b013d) (w 0xc5c09f8107022e 0x8454d86df1202 0x27c00e869b0f5a 0x26da038c045001e)) (q (w 0xc3418a8317020e 0x15c04480a480eb 0x74010824b0502 0x3c04f869b0f5a) (w 0x16c44a4057808a 0x4fc0838641112e 0x1c402b83c1062e 0x1d0c3b987630182))) (q (q (w 0x1a6c3d680210d12 0x2a6c36f89ed003a 0xb3c022800f013e 0x1c60fd800880af) (w 0x1d40f881e700ae 0x223c45480b70166 0x1a6c3d680210d12 0x2c04f803d003a)) (q (w 0xe446480490456 0x202a01ec045001e 0xf408681731c0e 0x2dc005888f0082) (w 0x232402280390166 0x1cea005c049001e 0xcc4412801f0252 0xc2439d401f862e)))))) (q (q (q (q (q (w 0x1e7413c826f03f6 0x3b405080bb003e 0x7404f887d119e 0x9cc021883c803f) (w 0x1d3c0f882790286 0xc3201ec38300ea 0x30c0f381f101f2 0xf40d0883d00ca)) (q (w 0x7443e86890136 0x46008889c807b 0x10e14782890219 0x57413781fb02e5) (w 0x93c020880b0086 0x7c028803d0552 0x1a6c346879f0f8a 0xe4024800b013e))) (q (q (w 0x2e00788c9008a 0x8c44b80251129 0x1dcc3d686411152 0x41c02486df0ec6) (w 0xc3c4478a9b0d36 0x30404f833b029e 0x2cc02581e7021a 0x7e0078191008a)) (q (w 0xc5c63782ef0de1 0xe0c344890100ea 0x1fbc4d5880c804b 0x69c0d081ab0aa2) (w 0x9404d403d8006 0xbac3ce4025813e 0x940ce83170606 0x7c04f887d007a)))) (q (q (q (w 0xe4007801d0016 0x2cc0f88a308017 0x9603a8688803f 0x22dc45186ab112d) (w 0x124c32f863102fe 0x32403f824f009a 0x17c6d281730122 0x8400f80250552)) (q (w 0x8ac05980b70092 0x1a6c3d6801d0056 0x2c04f868d0f8a 0x11401c800f0006) (w 0x27b4477805a803f 0x21d4435886f085a 0x2a6c3b186df10e6 0x135a010c69b0f5a))) (q (q (w 0x961c1874f04f2 0x7ec184873b0021 0x26c05d815903d2 0x19740248021004a) (w 0xac0228039003e 0xc005809f003a 0x1a2c2644011801e 0x994068865f05e6)) (q (w 0x2bc19d8153061e 0x12c0f3813b0172 0x3c0c880030166 0x1d3c06983bc803f) (w 0x1a2401086df0e86 0xe404d83831536 0x27c00e802b008a 0x7c00780030092))))) (q (q (q (q (w 0x286a010c00b0022 0x9cc00480590c7e 0x369408680bd03f6 0x8402f80bb02b2) (w 0x2c0088191003e 0x23ea001c00f0006 0x23c001400b84f2 0xc5439180ce8023)) (q (w 0xc3c0058272803f 0x1aa40ca810700fe 0x1b7c0088003029a 0x21f434487431536) (w 0x7a005c00f003a 0x20f4049807d00e2 0x7443e800b0342 0x3c54d86df0006))) (q (q (w 0x2c03580028017 0x1dcc568889c8007 0x9ac2f5400b9536 0x39dc00583e112d2) (w 0xc02480450986 0xf441328488801f 0x460cd80af079e 0x5b2007c00f013d)) (q (w 0x114261800308be 0x5440738d98803f 0x30cc2854021837e 0x22d405780490042) (w 0x7c0078a9b126a 0x99456482fe8043 0x177c03f8d8f03d2 0x214c12f86890e62)))) (q (q (q (w 0x1142618021015e 0x130c00180110006 0x27dc4674011808a 0x9634487430043) (w 0x214c4678a331191 0xe6008887d116a 0x1a243a1802110f9 0x77c4f686d48043)) (q (w 0x223c1c7810b1152 0x92c40585d1107a 0x1b7c18f83ab14be 0x1d0c43e80ff1536) (w 0x2774613403d8d12 0x233c18f803d113a 0x124429802110fa 0x130c00180391192))) (q (q (w 0x11400786890e62 0x4400f80c1000a 0x233c0f4895e8043 0x8c4298c2710fa) (w 0x14008802101da 0x130c3448731003e 0x27c022800f0006 0x3e18f8900800b)) (q (w 0x940a181a11079 0x2c14429811310fa 0x1404d81150706 0x52c1b340118006) (w 0xf84190809c803f 0x13c45a8a81002a 0xb2c05580970526 0x117c00880bd0012))))))))) (q (q (q (q (q (q (q (w 0xc02284c31cee 0xf440e988b4802b 0x424143835d009e 0x5403081e70102) (w 0x1405e80031a9e 0x6fc63140158022 0x8645a83050b6e 0x20f455f803510a5)) (q (w 0xa4c1e78021039a 0x1b7c16580ab05be 0x1a243988a9b126a 0x74c7218020804b) (w 0x424143835d07a2 0x24d4012806103ce 0x2f402480151536 0x130c30881e90022))) (q (q (w 0x140018d4f008a 0xf3c143856c802b 0x2f400a819b07a2 0x1400880031a9e) (w 0x8615c8300802b 0x130c73b889d023a 0x2c1430881e910a6 0x1400882a90006)) (q (w 0x1c0a012c0450986 0x1db44c0853f1512 0xaa442988c905f6 0x18440f486890e62) (w 0x214a01ac4c30006 0xd444e8039828a 0xaa4001861103d2 0x1cc426180150022)))) (q (q (q (w 0xd602280250d12 0xb2c13b828f05c1 0xd40f181f51776 0x140088003004a) (w 0x18440f48144804b 0x11426186890e62 0x8c00882a90006 0x7a01ac02510a6)) (q (w 0xb2c14780d501b6 0x78c5dd8c2b004e 0x54012819b006a 0x27c00280110006) (w 0x25b428a8704800b 0x27ac223807b0202 0xc05f8e5b0966 0x12405b80b300ce))) (q (q (w 0x318c38540118276 0x124c2678161116a 0x38642328184802b 0x542df81d909a2) (w 0x197c633816d0022 0x17fc17480490276 0x272c1e68c951822 0x5c414a81e70226)) (q (w 0x2cc00280031d06 0x25a2008c0670986 0x19c1fd8be704d6 0x9d42f08968802b) (w 0x9ac66a401f80ce 0x19c4e5865f003e 0x5240a3401f8166 0x11c45a7827f0ab2))))) (q (q (q (q (w 0x195c246844707ba 0x7c133826501de 0x4ec05789a5002a 0x179c0f380b70092) (w 0x1403384c30166 0x2a5c0b680610006 0x1400185e703ce 0x9603384c30166)) (q (w 0x21f2013c2911551 0x288403d400f801e 0x2e341ac89bb05e6 0xd607b85d11586) (w 0x3202007c00f10a5 0x2094405865f0a72 0x22d400683950132 0x2bec0b6888f1152))) (q (q (w 0xc7c03384c30006 0x269401a887d02ea 0x79c05b80af0276 0x2bec0b680b3004e) (w 0xc00284c30092 0x233c0338011004a 0x1df4054400d90a6 0x1240068c631536)) (q (w 0x22a2013c067004a 0x20f424980cd02aa 0x4ec04c865f1b42 0x3443e8afb02da) (w 0xc00284c30092 0x9c0338011004a 0x1dbc37b801a801b 0xc7c34483ab0e62)))) (q (q (q (w 0x2274467887d10a6 0x3605c8011001a 0x66c0b8802b0af1 0x14033800d0023) (w 0x233c1c1800e801b 0x26c0018df10226 0xd6a007c00d000a 0x44c60883cd0292)) (q (w 0x146f88171052a 0x6e022800d0006 0x9e417d81e904dd 0xc7c34483ab0e62) (w 0xaa443e8853119e 0x36006800f0036 0x2122007c31f0e39 0x9ca00dc89d0846))) (q (q (w 0xbf403f8729010e 0x214c08e831f12f6 0x44006402590fa 0x1604f8005008a) (w 0xa7c37f400d811e 0x2102008c74d023a 0x4442888470036 0x3842994011913a)) (q (w 0x39dc112401b81b2 0x130c002814d0006 0x16e445a4027808a 0x24d41498a650272) (w 0xccc30f40359536 0x4c4429883d10fa 0x2bec1398279006a 0x1c3c0ca889d00fe)))))) (q (q (q (q (q (w 0x140a680030d52 0x1b7c02484c3001a 0x1a243a18a9b0efa 0x22013c045004e) (w 0xc5d4807300de 0xf638e8852806b 0x21f2020c977062e 0x2274467803d02ae)) (q (w 0x227403c8041007b 0x2b2c0f4807f16c6 0x9c001826f04e6 0x123a020c005001a) (w 0x214a021c277127e 0x21f401e88d705ee 0x1fc44e88cf004a 0x196400884bd0086))) (q (q (w 0xd40208279052a 0x340138005029a 0x4602284c30006 0x960b880ad15d1) (w 0x1a4407e8a151169 0x1784012887d063e 0x2b2c139826f0036 0x205c371401b8006)) (q (w 0x940e783170bc2 0x37c40b8811312ee 0x9613988cf04de 0x2274012800f10f9) (w 0x233c17088530036 0x9cc56581e900fe 0x34002800304de 0x4402284c3004e)))) (q (q (q (w 0x21f41d588ce801f 0x3c13c829510a6 0x9c4405400f804e 0x20f40d188b5033e) (w 0x340018ba90262 0xfda008c005001e 0xc5d480110262 0x46007800d000a)) (q (w 0x6e001845f0261 0x23f43fe807f00a5 0x223c08e819f0032 0x1df44298023029a) (w 0xa4c02340259536 0x68c45a80250232 0x130c006801b107a 0x14022800f0022))) (q (q (w 0x117c098898a8023 0xc02284c30022 0x5c2008c00f000a 0x24c565401b808a) (w 0xac3ba88b1052e 0x3c0cd80110036 0x1604f800d000a 0x7f468e84890599)) (q (w 0x360018005022a 0x195c24689d3088d 0x12409d801f04ce 0x243ec8c270242) (w 0x2bf408681650052 0x130c53a85e51a32 0x7f403380b3016e 0x3e0018005001a))))) (q (q (q (q (w 0x1dd408383170c1d 0x9e414b896b1a92 0x267c137815900fe 0x7f43c6801d001e) (w 0x27c0018005001a 0x361908ad0800b 0x271c007c3e10015 0xc0248015016e)) (q (w 0x13ea008c0670986 0x18417980e50d16 0x205c1aa80f30037 0x4403f85df020e) (w 0x79c0578049002a 0xc03384c31912 0xbca008c0050166 0x184299869f01ae))) (q (q (w 0x32f458788a8802b 0x2a6c1ef88170ee6 0x5400d80fb01e6 0x32240f385e30c06) (w 0x12405980670986 0x560018005015e 0xbc458d852b01c9 0x18400a85e10d4a)) (q (w 0x19c2618c8903ce 0x560598003000a 0x19c261869f0bc5 0xbcc74280050006) (w 0x2bc030801501a2 0xc2618c8903ce 0x19c00880050166 0x1a246748852802b)))) (q (q (q (w 0x7664385e28037 0xfe407284f310da 0x7c742801c803f 0xc5c174801b113a) (w 0x12403081e9002a 0x19c2618c8903ce 0x4400280b30006 0x29c56e8814802b)) (q (w 0x1b7c3b188531252 0x19c54d88b50bbe 0xf8403f854513aa 0x17942f58275184e) (w 0x5b40248011002a 0x1403384c31912 0x12400640118006 0x130c13285eb07c2))) (q (q (w 0x14017889d00ce 0x36001801104ce 0x22d43db83e31191 0x309c29e82790d0a) (w 0x9942f285ed001a 0x1403384c30022 0x124007400d8006 0xc0ff8afb0bd6)) (q (w 0xd32007c0670986 0x1940c081270d16 0x22c41d1891b01ee 0xc00280a31632) (w 0x22d2008c19b00c2 0x15443e81af002e 0x14007800d0336 0x2ad4097400d811e))))))) (q (q (q (q (q (q (w 0x2f144f8400f95ee 0x454582800103ce 0x291200ac003001a 0x26c40486a50bc2) (w 0x5ac031834b0526 0x205c0ed401784ee 0xdc1ee85531436 0x31404b8017054e)) (q (w 0x3c00a81e50012 0xc0028115160a 0x29a200ac049001a 0x30c04d80e901c6) (w 0x5e1fd860503ce 0x6e344818d10a5 0x2fac03f81c10bbd 0x6c12c818517f6))) (q (q (w 0x50c04d82a90102 0x227402284c3160a 0x9bc0f480208037 0x2e3440b818504b2) (w 0x35400d81c710a6 0x79c0a1809b0552 0x1142618b051632 0x340018005002e)) (q (w 0x5e00a80070092 0x1429e8c6305a5 0xe0c08980ca8037 0x7e02e8272803b) (w 0x11400d80331139 0x540038049002e 0x318c30e8030800f 0x5e002853d0a8a)))) (q (q (q (w 0x241c03f80950039 0x4cc2a5800b07c2 0x5c44e86fd01ca 0xe0c032806305da) (w 0x1c0f180610136 0x1240068005002a 0x60a18000800f 0x1dc005c3490309)) (q (w 0x30c0028b170a7a 0x1a243988038802b 0x5444e8c2703d2 0x30c04d82a901aa) (w 0x130c582800103ce 0x1c0068003008a 0x564d6808c8003 0x24d40008c630a16))) (q (q (w 0x12400380451536 0x7a000c0050a7a 0x40f3809b04ae 0xc02284c3160a) (w 0xaa401c4017801a 0x309c0f480170037 0x1a240008731113a 0x1c00180450986)) (q (w 0x14f4036800a8003 0x2e0028009162e 0x227461381e90071 0xb8c34487310016) (w 0x19404d82a900c2 0x3400081150006 0x6d459e400b800e 0x227200bc5450a7a))))) (q (q (q (q (w 0x9cc03f80170752 0x21f43a783bd04f2 0x1b7c429838300c6 0x5e34487431536) (w 0x56631861d0029 0x154461388170bb5 0x26c15480150a7a 0x214c3448731002e)) (q (w 0x40058045022a 0xc0028049000e 0x2d8c0074001801a 0x1142618049044a) (w 0x1e000814d0006 0x2a6c3be8c6312a5 0x1d3444e814d0a7a 0x5344298a9b0dbe))) (q (q (w 0x1c0248131008a 0x2fd2000c0050002 0x1e0ff8277022a 0x2e0408095007d) (w 0x28c2cc85511ab5 0x2e002800b035a 0x50c007c01b0135 0x8c344873103d2)) (q (w 0x5e0bb88b0802b 0x4d40898cb51ab5 0x5c4c5801b8336 0x2c61381e7002a) (w 0x3b402284c3160a 0x1400680070002 0x6c49940158006 0x4c444780170032)))) (q (q (q (w 0x2c1454d81e70efa 0x12402284c30016 0x40118015029a 0xc002800d000e) (w 0x246c034817c8017 0x28c1fb80090746 0x140cd816b0022 0x8c032800e8013)) (q (w 0x3b40048c2703d2 0x1cc44c580030986 0x66c005816b0d12 0xc00680070002) (w 0x5a004c045000a 0x5ac00481310076 0x1c000819b0016 0x27c0018005001a))) (q (q (w 0x26d42b18ad28003 0x8a41458941083a 0x130c4eb814103ce 0x1e0018045013e) (w 0x2617282df1b39 0x12f444e8b271151 0x1f7a005c9490026 0x22a41f48c630af6)) (q (w 0x534098800b005a 0x272c14b80090136 0x7fc00381e51262 0x2de407789d707c2) (w 0x17f402284c30092 0xc0028001013e 0x130c351892c8003 0x7f40a9809f008a)))))) (q (w 0x8003000a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h62 h79 h95 h97 h108 h119 h125 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u87 := (R (R (R Z4033 u23 23) u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2456284 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3912,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z963,Z1792,Z2680⟩,⟨⟨(R u15 Z302 15),Z4104,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1200,Z1985,(R (R Z2990 u50 50) u62 62)⟩,⟨Z504,(R Z1367 u59 59),(R Z2115 u97 97),Z3464⟩,⟨Z720,(R Z1494 u95 95),Z2342,Z3742⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3936,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1008 82),(R u108 (R u98 Z1839 98) 108),(R u125 Z2734 125)⟩,⟨⟨Z363,Z4127,Z363,Z363⟩,Z1226,Z2019,(R u108 Z3113 108)⟩,⟨Z541,Z1402,Z2185,Z3553⟩,⟨(R u15 Z780 15),(R Z1548 u126 126),(R u63 Z2390 63),Z3791⟩⟩,⟨⟨⟨Z194,Z4035,Z194,Z194⟩,(R Z1074 u81 81),Z1893,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,Z1267,Z2047,(R u63 Z3271 63)⟩,⟨(R Z590 u44 44),Z1427,(R u108 Z2257 108),Z3618⟩,⟨Z797,Z1631,(R (R Z2485 u111 111) u128 128),Z3833⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128)⟩,⟨(R u65 Z450 65),(R u82 Z1319 82),Z2070,Z3339⟩,⟨(R u15 Z634 15),Z1447,(R Z2297 u61 61),Z3684⟩,⟨(R u82 Z906 82),Z1746,Z2630,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3916,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z972 18),Z1799,Z2691⟩,⟨⟨(R u15 Z318 15),Z4110,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u87 Z1211 87),(R Z2006 u111 111),Z3001⟩,⟨(R u15 Z513 15),Z1381,(R u34 Z2125 34),Z3489⟩,⟨(R u15 Z725 15),Z1503,Z2356,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1021,Z1854,(R u125 Z2744 125)⟩,⟨⟨Z378,(R (R Z4132 u62 62) u126 126),Z378,Z378⟩,Z1235,Z2028,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z548,Z1407,(R Z2196 u59 59),Z3572⟩,⟨(R u15 Z784 15),(R u63 Z1557 63),(R u63 (R u15 Z2398 15) 63),Z3801⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4041,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R Z1904 u97 97),Z2872⟩,⟨⟨(R u1 Z417 1),(R (R Z4164 u62 62) u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1277,Z2054,Z3317⟩,⟨(R u108 Z610 108),Z1432,(R u108 Z2262 108),Z3633⟩,⟨Z817,Z1649,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3847⟩⟩,⟨⟨⟨Z275,(R (R Z4064 u62 62) u126 126),Z275,Z275⟩,(R u87 Z1161 87),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61)⟩,⟨Z460,(R u82 Z1328 82),Z2083,Z3395⟩,⟨Z652,Z1464,(R u125 Z2310 125),Z3706⟩,⟨Z917,Z1764,(R (R Z2645 u119 119) u123 123),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3924,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z982 18),(R u34 Z1812 34),(R Z2699 u114 114)⟩,⟨⟨(R u87 Z332 87),Z4114,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u87 Z1215 87),(R (R Z2010 u111 111) u119 119),(R (R Z3017 u114 114) u126 126)⟩,⟨Z521,(R Z1391 u123 123),(R u34 Z2137 34),Z3496⟩,⟨(R u15 Z746 15),(R Z1525 u62 62),Z2364,Z3764⟩⟩,⟨⟨⟨Z158,Z3951,Z158,Z158⟩,(R (R Z1044 u17 17) u23 23),Z1868,Z2753⟩,⟨⟨Z395,Z4138,Z395,Z395⟩,Z1251,Z2039,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R Z560 u79 79),Z1413,Z2211,Z3579⟩,⟨Z788,(R u63 (R u15 Z1569 15) 63),Z2435,Z3813⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4048,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1107 82),(R u34 Z1911 34),(R Z2884 u55 55)⟩,⟨(R u65 Z434 65),(R u18 Z1290 18),Z2059,Z3323⟩,⟨(R u15 Z620 15),Z1438,(R u108 Z2268 108),Z3641⟩,⟨Z821,(R (R Z1656 u95 95) u128 128),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3858⟩⟩,⟨⟨⟨Z287,Z4070,Z287,Z287⟩,(R (R u87 Z1178 87) u119 119),Z1959,(R u125 Z2943 125)⟩,⟨Z486,(R u82 Z1334 82),Z2093,Z3434⟩,⟨(R Z666 u79 79),(R Z1473 u61 61),(R u125 Z2322 125),Z3721⟩,⟨(R u87 Z948 87),(R Z1769 u33 33),Z2654,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z998 82),(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u87 Z345 87),Z4120,(R u87 Z345 87),(R u87 Z345 87)⟩,Z1222,Z2015,(R Z3093 u59 59)⟩,⟨(R u15 Z529 15),Z1395,(R u108 (R u98 Z2157 98) 108),Z3517⟩,⟨(R u15 Z750 15),Z1532,(R Z2378 u126 126),Z3784⟩⟩,⟨⟨⟨Z184,Z3957,Z184,Z184⟩,(R u87 Z1053 87),Z1881,(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z402,Z4154,Z402,Z402⟩,(R Z1260 u17 17),Z2043,(R u63 Z3246 63)⟩,⟨Z565,Z1423,(R u108 Z2253 108),Z3596⟩,⟨Z792,Z1618,(R Z2460 u44 44),Z3829⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4054,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128)⟩,⟨(R u65 Z443 65),(R u18 Z1303 18),Z2063,Z3328⟩,⟨(R u15 Z630 15),Z1443,(R u108 Z2273 108),Z3651⟩,⟨(R Z825 u79 79),(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3864⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4076,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1182,(R Z1979 u55 55),(R Z2962 u123 123)⟩,⟨Z492,Z1344,Z2106,Z3452⟩,⟨Z692,(R u125 Z1483 125),Z2331,Z3735⟩,⟨Z952,Z1780,(R Z2671 u50 50),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3913,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z967 u81 81),(R Z1794 u97 97),Z2681⟩,⟨⟨(R u15 Z305 15),Z4105,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1202,Z1991,(R (R Z2991 u50 50) u62 62)⟩,⟨(R Z509 u66 66),Z1369,(R Z2116 u97 97),Z3465⟩,⟨Z721,Z1500,Z2344,Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R u108 (R u98 Z1840 98) 108),(R u125 Z2735 125)⟩,⟨⟨Z366,Z4128,Z366,Z366⟩,Z1227,Z2020,(R u108 Z3117 108)⟩,⟨Z542,Z1403,(R (R Z2191 u44 44) u59 59),Z3559⟩,⟨(R u15 Z781 15),(R Z1549 u126 126),(R u63 (R u15 Z2392 15) 63),Z3792⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4038,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,Z1894,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u1 Z411 1),(R (R Z4161 u62 62) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1271,Z2051,(R u63 Z3272 63)⟩,⟨(R u108 Z598 108),Z1428,(R u108 Z2258 108),Z3619⟩,⟨Z814,Z1643,Z2488,Z3835⟩⟩,⟨⟨⟨Z244,Z4061,Z244,Z244⟩,Z1126,(R u98 Z1943 98),(R Z2911 u128 128)⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),Z2076,Z3341⟩,⟨Z643,Z1452,(R Z2299 u61 61),Z3686⟩,⟨(R u82 Z907 82),Z1751,(R (R Z2641 u119 119) u123 123),Z3881⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3917 u62 62) u126 126),Z88,Z88⟩,(R u18 Z973 18),(R u34 Z1800 34),Z2692⟩,⟨⟨(R Z323 u23 23),Z4111,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u87 Z1212 87),(R Z2007 u119 119),Z3007⟩,⟨(R u15 Z517 15),(R Z1388 u95 95),(R u34 Z2126 34),Z3491⟩,⟨(R u15 Z726 15),Z1506,Z2357,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3946,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,Z1860,Z2745⟩,⟨⟨Z385,Z4135,Z385,Z385⟩,Z1236,Z2029,(R u127 (R u125 Z3163 125) 127)⟩,⟨Z554,Z1410,(R u108 Z2198 108),Z3574⟩,⟨(R u15 Z785 15),(R u63 Z1560 63),(R u63 Z2399 63),Z3803⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4044,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),Z1905,Z2878⟩,⟨⟨(R u1 Z421 1),Z4165,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1285 u81 81),Z2055,Z3318⟩,⟨Z612,Z1433,(R u108 Z2265 108),Z3635⟩,⟨Z818,(R Z1653 u95 95),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3848⟩⟩,⟨⟨⟨Z277,Z4067,Z277,Z277⟩,(R u87 Z1167 87),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61)⟩,⟨Z471,(R u82 Z1329 82),(R Z2086 u33 33),Z3412⟩,⟨Z653,(R Z1469 u61 61),Z2311,Z3716⟩,⟨Z926,Z1765,(R (R Z2646 u119 119) u123 123),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3925,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z983 18),(R u34 Z1815 34),Z2700⟩,⟨⟨Z333,Z4115,Z333,Z333⟩,(R u87 Z1216 87),Z2011,Z3071⟩,⟨Z522,(R (R Z1392 u95 95) u123 123),(R u108 (R u98 Z2145 98) 108),Z3498⟩,⟨(R u15 Z747 15),Z1527,Z2368,Z3765⟩⟩,⟨⟨⟨Z159,Z3952,Z159,Z159⟩,(R (R Z1046 u17 17) u23 23),(R Z1874 u33 33),Z2756⟩,⟨⟨Z399,Z4139,Z399,Z399⟩,Z1254,Z2040,(R (R u125 Z3175 125) u126 126)⟩,⟨(R Z561 u79 79),Z1414,(R (R Z2222 u111 111) u123 123),Z3582⟩,⟨Z789,(R u63 (R u15 Z1572 15) 63),(R Z2456 u44 44),Z3817⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4049 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1108 82),(R u34 Z1916 34),Z2897⟩,⟨(R u65 Z437 65),(R u18 Z1293 18),Z2060,Z3324⟩,⟨(R u15 Z621 15),Z1439,(R u108 Z2269 108),Z3642⟩,⟨Z822,(R (R Z1657 u95 95) u128 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3860⟩⟩,⟨⟨⟨Z288,Z4073,Z288,Z288⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z1962,(R u125 Z2945 125)⟩,⟨Z488,Z1337,Z2094,Z3437⟩,⟨(R Z670 u79 79),Z1478,(R Z2324 u111 111),Z3722⟩,⟨(R u87 Z949 87),Z1777,Z2655,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z999 82),(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z348 u79 79),Z4122,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1223,Z2016,(R (R Z3094 u44 44) u59 59)⟩,⟨(R u15 Z530 15),Z1399,(R u108 (R u98 Z2158 98) 108),Z3521⟩,⟨Z777,Z1534,(R Z2379 u126 126),Z3786⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,(R u87 Z1063 87),Z1882,Z2782⟩,⟨⟨Z403,Z4156,Z403,Z403⟩,Z1262,Z2044,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z586,Z1424,(R u108 Z2254 108),Z3602⟩,⟨Z793,Z1627,(R u108 Z2472 108),Z3830⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4055,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128)⟩,⟨(R u65 Z446 65),(R u18 Z1305 18),Z2064,Z3333⟩,⟨(R u15 Z631 15),Z1444,Z2276,Z3670⟩,⟨(R Z826 u79 79),(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3866⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4077,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1196,(R Z1982 u55 55),Z2965⟩,⟨Z495,(R Z1363 u59 59),(R Z2111 u97 97),Z3460⟩,⟨Z711,(R u125 Z1491 125),Z2333,Z3737⟩,⟨(R u87 Z960 87),Z1789,(R Z2673 u50 50),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R Z1795 u97 97),Z2682⟩,⟨⟨(R u15 Z309 15),Z4108,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1205 u23 23),Z1997,Z2994⟩,⟨(R Z511 u66 66),Z1370,Z2117,Z3467⟩,⟨Z722,Z1501,(R Z2354 u62 62),Z3749⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3939 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1011 82),(R u98 Z1841 98),Z2736⟩,⟨⟨Z374,Z4129,Z374,Z374⟩,Z1228,Z2021,(R (R Z3119 u123 123) u128 128)⟩,⟨Z546,Z1404,(R (R Z2193 u44 44) u59 59),Z3560⟩,⟨(R u15 Z782 15),(R Z1550 u126 126),(R u63 Z2394 63),Z3794⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4039,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),(R Z1901 u97 97),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u1 Z414 1),Z4162,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1273,Z2052,(R u63 Z3273 63)⟩,⟨(R u108 Z600 108),Z1429,(R u108 Z2259 108),Z3620⟩,⟨Z815,Z1644,Z2499,Z3837⟩⟩,⟨⟨⟨Z249,Z4062,Z249,Z249⟩,(R u87 Z1156 87),(R u98 Z1944 98),Z2912⟩,⟨Z455,(R u82 Z1323 82),Z2077,Z3363⟩,⟨Z650,Z1453,(R Z2300 u61 61),Z3697⟩,⟨(R u82 Z910 82),Z1754,(R (R Z2642 u119 119) u123 123),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3918,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),(R u34 Z1802 34),(R Z2696 u114 114)⟩,⟨⟨(R u87 Z329 87),Z4112,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u87 Z1213 87),(R (R Z2008 u111 111) u119 119),(R (R Z3012 u114 114) u126 126)⟩,⟨(R u15 Z518 15),(R (R Z1389 u95 95) u123 123),(R u34 Z2134 34),Z3493⟩,⟨(R u15 Z735 15),Z1508,Z2359,Z3762⟩⟩,⟨⟨⟨Z139,Z3949,Z139,Z139⟩,Z1032,Z1866,(R u125 Z2746 125)⟩,⟨⟨Z388,Z4136,Z388,Z388⟩,Z1247,Z2030,(R u127 (R u125 Z3164 125) 127)⟩,⟨Z558,Z1411,(R u108 Z2200 108),Z3575⟩,⟨(R u15 Z786 15),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z2401 15) 63),Z3806⟩⟩,⟨⟨⟨Z218,Z4045,Z218,Z218⟩,(R u18 Z1094 18),(R u34 Z1906 34),(R Z2881 u55 55)⟩,⟨⟨(R u1 Z423 1),(R (R Z4166 u62 62) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1286 u81 81),Z2056,Z3319⟩,⟨Z618,Z1436,(R u108 Z2266 108),Z3637⟩,⟨Z819,(R (R Z1654 u95 95) u128 128),Z2525,Z3849⟩⟩,⟨⟨⟨Z282,Z4068,Z282,Z282⟩,(R (R u87 Z1176 87) u95 95),Z1955,(R (R Z2935 u59 59) u61 61)⟩,⟨Z472,(R u82 Z1331 82),(R Z2088 u33 33),Z3417⟩,⟨Z663,(R Z1470 u61 61),(R u125 Z2312 125),Z3718⟩,⟨(R (R Z938 u17 17) u23 23),Z1766,Z2647,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3928,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z985 18),(R u98 Z1826 98),Z2719⟩,⟨⟨(R u87 Z336 87),Z4118,(R u87 Z336 87),(R u87 Z336 87)⟩,(R u87 Z1217 87),Z2013,Z3086⟩,⟨(R u15 Z524 15),(R (R Z1393 u95 95) u123 123),(R u98 Z2148 98),Z3500⟩,⟨(R u15 Z748 15),Z1528,Z2370,Z3773⟩⟩,⟨⟨⟨Z172,Z3955,Z172,Z172⟩,(R u87 Z1051 87),(R Z1875 u33 33),Z2757⟩,⟨⟨Z400,(R (R Z4140 u62 62) u126 126),Z400,Z400⟩,(R Z1256 u17 17),Z2041,(R u63 Z3235 63)⟩,⟨(R Z563 u79 79),Z1416,(R u108 Z2250 108),Z3591⟩,⟨Z790,Z1606,(R Z2458 u44 44),Z3823⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4050,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),(R u34 Z1917 34),Z2898⟩,⟨(R u65 Z440 65),(R u18 Z1297 18),Z2061,Z3325⟩,⟨(R u15 Z622 15),Z1440,(R u108 Z2270 108),Z3644⟩,⟨Z823,(R Z1658 u128 128),Z2594,Z3861⟩⟩,⟨⟨⟨Z289,Z4074,Z289,Z289⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),Z1965,(R u125 Z2956 125)⟩,⟨Z489,Z1341,Z2100,Z3439⟩,⟨Z671,(R u125 Z1480 125),Z2329,Z3724⟩,⟨(R u87 Z950 87),Z1778,Z2656,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3934,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1000 82),(R u108 (R u98 Z1836 98) 108),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z353,(R (R Z4123 u62 62) u126 126),Z353,Z353⟩,Z1224,Z2017,(R (R Z3096 u44 44) u59 59)⟩,⟨(R u15 Z531 15),Z1400,(R u98 Z2161 98),Z3524⟩,⟨(R u15 Z778 15),Z1538,(R u63 Z2385 63),Z3787⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3960 u62 62) u126 126),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u87 Z1064 87),Z1887,Z2783⟩,⟨⟨Z404,(R (R Z4157 u62 62) u126 126),Z404,Z404⟩,Z1264,Z2045,(R u63 Z3269 63)⟩,⟨(R Z587 u44 44),Z1425,(R u108 Z2255 108),Z3613⟩,⟨Z795,Z1629,(R u108 Z2474 108),Z3831⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4056,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),(R u98 Z1937 98),(R Z2908 u119 119)⟩,⟨(R u65 Z447 65),(R u18 Z1306 18),Z2065,Z3335⟩,⟨(R u15 Z632 15),Z1445,Z2285,Z3680⟩,⟨(R Z828 u79 79),(R u98 Z1739 98),(R (R Z2620 u55 55) u59 59),Z3868⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z4078 u62 62) u126 126),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1197,(R Z1983 u55 55),Z2968⟩,⟨Z497,(R Z1364 u59 59),(R Z2112 u97 97),Z3462⟩,⟨Z718,(R u125 Z1492 125),Z2336,Z3739⟩,⟨(R u87 Z961 87),Z1790,Z2678,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3915,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z971 18),(R Z1796 u97 97),Z2690⟩,⟨⟨(R u15 Z315 15),Z4109,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u87 Z1210 87),(R (R Z2005 u111 111) u119 119),Z2995⟩,⟨Z512,Z1375,(R u34 Z2122 34),Z3488⟩,⟨Z723,Z1502,(R Z2355 u62 62),Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1012 82),Z1852,(R u125 Z2743 125)⟩,⟨⟨Z377,Z4131,Z377,Z377⟩,Z1234,Z2025,(R u127 (R u125 Z3161 125) 127)⟩,⟨Z547,Z1406,(R (R Z2195 u44 44) u59 59),Z3561⟩,⟨(R u15 Z783 15),(R Z1551 u126 126),(R u63 Z2396 63),Z3800⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4040,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),(R Z1903 u97 97),Z2859⟩,⟨⟨(R u1 Z415 1),Z4163,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1274,Z2053,(R u63 Z3274 63)⟩,⟨(R u108 Z604 108),Z1430,(R u108 Z2261 108),Z3632⟩,⟨Z816,Z1646,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3842⟩⟩,⟨⟨⟨Z261,Z4063,Z261,Z261⟩,(R u87 Z1158 87),(R u98 Z1948 98),Z2922⟩,⟨Z459,(R u82 Z1325 82),Z2080,Z3385⟩,⟨Z651,Z1455,(R Z2302 u61 61),Z3703⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1763,(R Z2643 u119 119),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3923,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z981 18),(R u34 Z1811 34),(R Z2697 u114 114)⟩,⟨⟨Z330,(R (R Z4113 u62 62) u126 126),Z330,Z330⟩,(R u87 Z1214 87),(R (R Z2009 u111 111) u119 119),(R (R Z3016 u114 114) u126 126)⟩,⟨(R u15 Z519 15),(R (R Z1390 u95 95) u123 123),(R u34 Z2135 34),Z3495⟩,⟨(R u15 Z745 15),Z1512,Z2362,Z3763⟩⟩,⟨⟨⟨Z146,Z3950,Z146,Z146⟩,Z1043,Z1867,(R Z2749 u119 119)⟩,⟨⟨Z393,Z4137,Z393,Z393⟩,Z1248,Z2031,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R Z559 u79 79),Z1412,(R u108 Z2205 108),Z3578⟩,⟨(R u15 Z787 15),(R u63 Z1566 63),(R u63 (R u15 Z2402 15) 63),Z3810⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4046,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1103 82),(R u34 Z1910 34),(R Z2883 u55 55)⟩,⟨⟨(R u1 Z424 1),(R (R Z4167 u62 62) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2057,Z3321⟩,⟨(R u15 Z619 15),Z1437,(R u108 Z2267 108),Z3639⟩,⟨Z820,(R (R Z1655 u95 95) u128 128),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3854⟩⟩,⟨⟨⟨Z283,Z4069,Z283,Z283⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z1958,(R (R Z2938 u59 59) u61 61)⟩,⟨(R Z484 u2 2),(R u82 Z1332 82),Z2091,Z3432⟩,⟨Z664,(R Z1471 u61 61),(R u125 Z2319 125),Z3719⟩,⟨(R (R Z940 u17 17) u23 23),(R Z1768 u33 33),Z2652,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3929,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z997 82),(R u108 (R u98 Z1827 98) 108),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u87 Z342 87),Z4119,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u87 Z1218 87),Z2014,(R (R Z3092 u44 44) u59 59)⟩,⟨(R u15 Z525 15),Z1394,(R u108 (R u98 Z2154 98) 108),Z3505⟩,⟨(R u15 Z749 15),Z1529,(R Z2376 u126 126),Z3774⟩⟩,⟨⟨⟨Z175,Z3956,Z175,Z175⟩,(R u87 Z1052 87),Z1880,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z401,Z4153,Z401,Z401⟩,(R Z1259 u17 17),Z2042,(R u63 Z3236 63)⟩,⟨(R Z564 u79 79),Z1421,(R u108 Z2252 108),Z3595⟩,⟨Z791,Z1617,Z2459,Z3826⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4053,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),(R u34 Z1922 34),Z2904⟩,⟨(R u65 Z441 65),(R u18 Z1299 18),Z2062,Z3327⟩,⟨Z628,Z1441,(R u108 Z2271 108),Z3649⟩,⟨(R Z824 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2615 u55 55) u59 59),Z3863⟩⟩,⟨⟨⟨Z293,Z4075,Z293,Z293⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z1971,Z2958⟩,⟨Z491,Z1343,Z2103,Z3445⟩,⟨Z688,(R u125 Z1482 125),Z2330,Z3733⟩,⟨Z951,Z1779,(R Z2670 u50 50),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3935,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1007 82),(R u98 Z1837 98),(R u125 Z2731 125)⟩,⟨⟨Z360,Z4124,Z360,Z360⟩,Z1225,Z2018,(R u108 Z3111 108)⟩,⟨Z532,Z1401,Z2170,Z3546⟩,⟨(R u15 Z779 15),Z1540,(R u63 Z2388 63),Z3789⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4034,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u87 Z1065 87),Z1892,Z2795⟩,⟨⟨Z405,Z4158,Z405,Z405⟩,Z1265,Z2046,(R u63 Z3270 63)⟩,⟨(R Z588 u44 44),Z1426,(R u108 Z2256 108),Z3614⟩,⟨Z796,Z1630,(R u108 Z2479 108),Z3832⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4059,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128)⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),Z2067,Z3337⟩,⟨(R u15 Z633 15),Z1446,Z2294,Z3683⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2624,Z3875⟩⟩,⟨⟨⟨Z300,Z4103,Z300,Z300⟩,Z1199,(R Z1984 u55 55),Z2969⟩,⟨Z498,(R Z1366 u59 59),(R Z2114 u97 97),Z3463⟩,⟨Z719,(R u125 Z1493 125),Z2338,Z3741⟩,⟨(R u87 Z962 87),Z1791,Z2679,Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
