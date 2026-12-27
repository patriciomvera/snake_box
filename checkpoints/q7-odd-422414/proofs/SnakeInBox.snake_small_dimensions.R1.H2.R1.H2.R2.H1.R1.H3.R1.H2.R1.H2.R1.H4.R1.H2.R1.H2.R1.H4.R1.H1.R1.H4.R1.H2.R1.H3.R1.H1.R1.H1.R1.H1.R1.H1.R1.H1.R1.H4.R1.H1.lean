import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s225027 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1745097) (lf 132506722107568) (lf 141838208024582)) (node (lf 50031738724379) (lf 14027432081) (lf 1711436585663037500) (lf 50031738724379)) (node (lf 15637815465) (lf 999920078253867210) (lf 3244363) (lf 15637815465)) (node (lf 35737953558553) (lf 1108013067185963174) (lf 1884262) (lf 35737953558553))) (node (node (lf 11476787339) (lf 14564270279) (lf 1108019665060905138) (lf 11476787339)) (node (lf 121508719763613) (lf 7718264915) (lf 3326211) (lf 121508719763613)) (node (lf 15906250925) (lf 123709890977997) (lf 3440993) (lf 15906250925)) (node (lf 136902151184537) (lf 1080992019110232232) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 97317584773263) (lf 15772246155) (lf 134706483601589) (lf 97317584773263)) (node (lf 53328528777241) (lf 16443482325) (lf 3244331) (lf 53328528777241)) (node (lf 11289920815357093109778) (lf 9298154428528259072156) (lf 3457393) (lf 11289920815357093109778)) (node (lf 68723570860085) (lf 129207784521898) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 204823) (lf 14966988999) (lf 1693419988130267224) (lf 204823)) (node (lf 1417385) (lf 123709622493337) (lf 3408193) (lf 1417385)) (node (lf 12685090997) (lf 1013431976446263456) (lf 3219847) (lf 12685090997)) (node (lf 139101174472877) (lf 925803) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 9799024774) (lf 6912811079) (lf 1666395641519816754) (lf 9799024774)) (node (lf 102814874558611) (lf 16175079633) (lf 139104597410012) (lf 102814874558611)) (node (lf 129205167038635) (lf 990912328639266970) (lf 3408215) (lf 129205167038635)) (node (lf 66524816023593) (lf 1908841) (lf 2031736) (lf 66524816023593))) (node (node (lf 13624500363) (lf 15638143177) (lf 68727597867123) (lf 13624500363)) (node (lf 8117414155484147122316) (lf 133604958691475) (lf 3514795) (lf 8117414155484147122316)) (node (lf 62126769446929) (lf 121510733455517) (lf 3162467) (lf 62126769446929)) (node (lf 1414163272303001626) (lf 7315742819) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 1812127763) (lf 7315497035) (lf 139104664330421) (lf 1812127763)) (node (lf 53328528744465) (lf 188022394601494) (lf 3326259) (lf 53328528744465)) (node (lf 133602810945683) (lf 1827035) (lf 3506547) (lf 133602810945683)) (node (lf 68723839311917) (lf 139104396091627) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 188423) (lf 114362766901390) (lf 136905775554793) (lf 188423)) (node (lf 100616656707719) (lf 136904298930329) (lf 3522881) (lf 100616656707719)) (node (lf 9002857885867424759956) (lf 15705358563) (lf 3441021) (lf 9002857885867424759956)) (node (lf 7084401006900703232156) (lf 1974385) (lf 7084401006900703232156) (lf 7084401006900703232156)))) (node (node (node (lf 11208351879) (lf 13490512007) (lf 135806129692883) (lf 11208351879)) (node (lf 120409073885339) (lf 123709085556881) (lf 1139544861982818492) (lf 120409073885339)) (node (lf 128654404575370) (lf 53332555817037) (lf 3359067) (lf 128654404575370)) (node (lf 101717107875993) (lf 136905372803303) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1171471) (lf 58829979623499) (lf 68727597867061) (lf 1171471)) (node (lf 1318945) (lf 1744981) (lf 3375389) (lf 1318945)) (node (lf 106114751733905) (lf 139103322218709) (lf 3342691) (lf 106114751733905)) (node (lf 102816351084699) (lf 7181262891) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 14161191059) (lf 14027432139) (lf 16712130803) (lf 14161191059)) (node (lf 106113677893785) (lf 6510288981) (lf 3506487) (lf 106113677893785)) (node (lf 133603213598867) (lf 1585320401054597152) (lf 3252619) (lf 133603213598867)) (node (lf 139101174472891) (lf 139104127639725) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 100065692762246) (lf 1712209) (lf 1121531563521933528) (lf 100065692762246)) (node (lf 126455112851590) (lf 1794139) (lf 3227973) (lf 126455112851590)) (node (lf 1396146674501828630) (lf 7047274595) (lf 1179664) (lf 1396146674501828630)) (node (lf 1441187618644951072) (lf 7584161841) (lf 1441187618644951072) (lf 1441187618644951072)))) (node (node (node (lf 1138699) (lf 5436416071) (lf 135805995344051) (lf 1138699)) (node (lf 33537319477275) (lf 8855446076609772716176) (lf 3187075) (lf 33537319477275)) (node (lf 11879686315) (lf 68725987057749) (lf 3539291) (lf 11879686315)) (node (lf 136902151184565) (lf 136904835915945) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 9731956875) (lf 15772262603) (lf 136905641320661) (lf 9731956875)) (node (lf 4362346521) (lf 16443416787) (lf 3490079) (lf 4362346521)) (node (lf 1466419) (lf 139103322218653) (lf 3211631) (lf 1466419)) (node (lf 846779546229620890) (lf 129207851638955) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 86321931657363) (lf 15906513101) (lf 16577880247) (lf 86321931657363)) (node (lf 106113677861009) (lf 8120901705) (lf 3506491) (lf 106113677861009)) (node (lf 7852204085) (lf 123709890896033) (lf 3449251) (lf 7852204085)) (node (lf 139100906021021) (lf 132507057627309) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 7969822190145161560200) (lf 62128917192721) (lf 1121530463204868280) (lf 7969822190145161560200)) (node (lf 11342766217) (lf 1558296054712582170) (lf 3162439) (lf 11342766217)) (node (lf 1107986675685277846) (lf 6912794663) (lf 1523770) (lf 1107986675685277846)) (node (lf 106115221553312) (lf 132507057660081) (lf 106115221553312) (lf 106115221553312))))) (node (node (node (node (lf 1138823) (lf 1745101) (lf 1990771) (lf 1138823)) (node (lf 6107127827) (lf 15101206729) (lf 1711436585662906428) (lf 6107127827)) (node (lf 15637881001) (lf 8191345281055680184474) (lf 3342667) (lf 15637881001)) (node (lf 66524816023607) (lf 1044962122311188646) (lf 1917034) (lf 66524816023607))) (node (node (lf 13624270987) (lf 15638012103) (lf 1099011914909499570) (lf 13624270987)) (node (lf 6936696433977169445004) (lf 6107586579) (lf 3350935) (lf 6936696433977169445004)) (node (lf 15906349229) (lf 139103322218715) (lf 3490145) (lf 15906349229)) (node (lf 136901614182553) (lf 1117020816129196200) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 114909770817679) (lf 1053962173263995018) (lf 139104933028053) (lf 114909770817679)) (node (lf 35736342732817) (lf 16443416725) (lf 3309867) (lf 35736342732817)) (node (lf 133602945179827) (lf 9298167940976408625308) (lf 3359091) (lf 133602945179827)) (node (lf 68723570860077) (lf 1941613) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 3691192343) (lf 14966939847) (lf 1693419988130267192) (lf 3691192343)) (node (lf 1482921) (lf 136903762026649) (lf 3440961) (lf 1482921)) (node (lf 16443187381) (lf 1859683) (lf 3375485) (lf 16443187381)) (node (lf 139101174472861) (lf 925799) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 1105927) (lf 6912794631) (lf 1666395641519685682) (lf 1105927)) (node (lf 120407060603027) (lf 15101206673) (lf 139104597409980) (lf 120407060603027)) (node (lf 129204227498123) (lf 999919527894007962) (lf 3424599) (lf 129204227498123)) (node (lf 66524816023577) (lf 66528037642343) (lf 2064508) (lf 66524816023577))) (node (node (lf 7453250302387237781643) (lf 15638012041) (lf 66528306159701) (lf 7453250302387237781643)) (node (lf 157232310468630) (lf 133605361344659) (lf 3547567) (lf 157232310468630)) (node (lf 106114751766673) (lf 139103053766861) (lf 3195235) (lf 106114751766673)) (node (lf 1414163272302936090) (lf 7315742795) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 5570224147) (lf 6241787981) (lf 1117027414004367540) (lf 5570224147)) (node (lf 53330676293657) (lf 188022394503190) (lf 3359031) (lf 53330676293657)) (node (lf 102816619585683) (lf 1585320401323098192) (lf 3539315) (lf 102816619585683)) (node (lf 68723839311901) (lf 132507057873101) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 450583) (lf 122059750981774) (lf 136905775456473) (lf 450583)) (node (lf 127005875314855) (lf 136903761928345) (lf 3547567) (lf 127005875314855)) (node (lf 1499191) (lf 16242229475) (lf 3506557) (lf 1499191)) (node (lf 1441187618913452080) (lf 7584194665) (lf 1441187618913452080) (lf 1441187618913452080)))) (node (node (node (lf 13355835527) (lf 15503777927) (lf 134706483716307) (lf 13355835527)) (node (lf 120409073868947) (lf 132505178579089) (lf 2023647) (lf 120409073868947)) (node (lf 4094009387) (lf 68725987057755) (lf 3391835) (lf 4094009387)) (node (lf 136901614297257) (lf 132506789404873) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1140973579) (lf 58829979607051) (lf 13724936101522781667380) (lf 1140973579)) (node (lf 4362346525) (lf 7852433429) (lf 3359007) (lf 4362346525)) (node (lf 132504104607913) (lf 123709890928797) (lf 3178857) (lf 132504104607913)) (node (lf 103366643826858) (lf 130307900334283) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12013756563) (lf 14832738507) (lf 16712130791) (lf 12013756563)) (node (lf 123705863938201) (lf 6510288969) (lf 3522871) (lf 123705863938201)) (node (lf 837769598330101906) (lf 123710025212113) (lf 3375481) (lf 837769598330101906)) (node (lf 103916399665309) (lf 130307900154029) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 6789122479188201341064) (lf 62128917192781) (lf 1121531563521933496) (lf 6789122479188201341064)) (node (lf 7046897705) (lf 1558296054712647754) (lf 3260741) (lf 7046897705)) (node (lf 1396146674501730326) (lf 7047274567) (lf 1245208) (lf 1396146674501730326)) (node (lf 106115557105825) (lf 7583965233) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 5033287691) (lf 7047028807) (lf 133605898215603) (lf 5033287691)) (node (lf 85837127663781805736280084) (lf 1728595) (lf 3227907) (lf 85837127663781805736280084)) (node (lf 12684992683) (lf 68725987057741) (lf 3318163) (lf 12684992683)) (node (lf 136901614280857) (lf 136905372803273) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 9731956871) (lf 129207314784459) (lf 136905641320629) (lf 9731956871)) (node (lf 6509830169) (lf 14832836821) (lf 3522847) (lf 6509830169)) (node (lf 63225878470707) (lf 139103053717661) (lf 3244399) (lf 63225878470707)) (node (lf 102816283967642) (lf 129758144512202) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 117108525703317) (lf 15906611405) (lf 16577781943) (lf 117108525703317)) (node (lf 123705863905425) (lf 8120901657) (lf 3522875) (lf 123705863905425)) (node (lf 12416622771) (lf 1013431976714764496) (lf 3506553) (lf 12416622771)) (node (lf 106115557138589) (lf 1080994218401956012) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1269787) (lf 12396716465226405969936) (lf 2072701) (lf 1269787)) (node (lf 15637749927) (lf 1558295504352788506) (lf 3342663) (lf 15637749927)) (node (lf 1107986675685179542) (lf 128108608643271) (lf 1572928) (lf 1107986675685179542)) (node (lf 630857) (lf 132506990739664) (lf 630857) (lf 630857))))) (node (node (node (node (lf 1204359) (lf 14228750536) (lf 64329148424243) (lf 1204359)) (node (lf 6107127819) (lf 16174948553) (lf 1711436585126035516) (lf 6107127819)) (node (lf 1400875) (lf 999920078253867162) (lf 3211601) (lf 1400875)) (node (lf 66524279136281) (lf 1108013067185733798) (lf 1966192) (lf 66524279136281))) (node (node (lf 11476885643) (lf 14564335817) (lf 1108019114164240562) (lf 11476885643)) (node (lf 8117288054694580748428) (lf 133605361361107) (lf 3449251) (lf 8117288054694580748428)) (node (lf 1450033) (lf 123709890977949) (lf 3514795) (lf 1450033)) (node (lf 11584825526706189451290) (lf 1117024664621220008) (lf 11584825526706189451290) (lf 11584825526706189451290))) (node (node (lf 114910844559497) (lf 1679437) (lf 139104933028021) (lf 114910844559497)) (node (lf 53328528777233) (lf 9003002018649834406036) (lf 3277107) (lf 53328528777233)) (node (lf 102816485367955) (lf 15101321435) (lf 3391859) (lf 102816485367955)) (node (lf 68723570860061) (lf 68726792478797) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 188435) (lf 13624729743) (lf 1693419988130136120) (lf 188435)) (node (lf 12081004712) (lf 136904298930377) (lf 3473729) (lf 12081004712)) (node (lf 12685058197) (lf 194620672491619) (lf 3391869) (lf 12685058197)) (node (lf 139100905971869) (lf 876647) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 4764917767) (lf 1468229558448218118) (lf 1666395090623021106) (lf 4764917767)) (node (lf 102814874558603) (lf 16174948497) (lf 139104597278908) (lf 102814874558603)) (node (lf 129205167022219) (lf 1810525) (lf 3490135) (lf 129205167022219)) (node (lf 136901614297269) (lf 66528037642313) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 86321394720907) (lf 8560262142083443769480) (lf 68727329415253) (lf 86321394720907)) (node (lf 157232310468622) (lf 119860996235410) (lf 3383707) (lf 157232310468622)) (node (lf 132504104607917) (lf 121510733389981) (lf 3228003) (lf 132504104607917)) (node (lf 1414162721943142426) (lf 7181459531) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 3422773267) (lf 7315529805) (lf 1135041812513849524) (lf 3422773267)) (node (lf 53330676293649) (lf 188021991850006) (lf 3408183) (lf 53330676293649)) (node (lf 133603213631667) (lf 1585320401323098144) (lf 3277173) (lf 133603213631667)) (node (lf 106115557187765) (lf 132507057873069) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 3691175943) (lf 122059750949006) (lf 136905775456441) (lf 3691175943)) (node (lf 127004935774343) (lf 1008925627771322520) (lf 3178821) (lf 127004935774343)) (node (lf 31339772796951) (lf 16242262243) (lf 3539325) (lf 31339772796951)) (node (lf 1441187618913452064) (lf 7584194641) (lf 1441187618913452064) (lf 1441187618913452064)))) (node (node (node (lf 13355901063) (lf 126457260597382) (lf 134706483716275) (lf 13355901063)) (node (lf 120409073868939) (lf 132506252353737) (lf 2015454) (lf 120409073868939)) (node (lf 7315365933) (lf 53332555816989) (lf 3440987) (lf 7315365933)) (node (lf 136901614297241) (lf 132506789404841) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 1140973575) (lf 1486246156249423882) (lf 13724936103172250435636) (lf 1140973575)) (node (lf 6509830173) (lf 14564368595) (lf 3408159) (lf 6509830173)) (node (lf 132504104607889) (lf 139103322218701) (lf 3211625) (lf 132504104607889)) (node (lf 103366643826842) (lf 130307900334251) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14161240211) (lf 15906480331) (lf 16712130743) (lf 14161240211)) (node (lf 123705863938193) (lf 8120967257) (lf 3359035) (lf 123705863938193)) (node (lf 7852171315) (lf 123710025179297) (lf 3408249) (lf 7852171315)) (node (lf 139100906021045) (lf 139104396091597) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 7969822190145161576596) (lf 53331750395921) (lf 1121531563521802424) (lf 7969822190145161576596)) (node (lf 11879653543) (lf 12765561280206010400794) (lf 3293509) (lf 11879653543)) (node (lf 1396146124410372118) (lf 7047274535) (lf 1277980) (lf 1396146124410372118)) (node (lf 106115490054304) (lf 13577312604388730732592) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 5033385995) (lf 7047094345) (lf 1108019665061036242) (lf 5033385995)) (node (lf 85837127663781805736280076) (lf 6107603027) (lf 3260675) (lf 85837127663781805736280076)) (node (lf 15906218155) (lf 68725987057693) (lf 3375457) (lf 15906218155)) (node (lf 106115288604825) (lf 136905372803241) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 79174434898054) (lf 15772377291) (lf 139104664576213) (lf 79174434898054)) (node (lf 6509830161) (lf 16443449557) (lf 3309861) (lf 6509830161)) (node (lf 11289668611578937106450) (lf 139103053652125) (lf 3285391) (lf 11289668611578937106450)) (node (lf 1548349) (lf 129758144512170) (lf 1548349) (lf 1548349))) (node (node (lf 1237015) (lf 15906480269) (lf 2039929) (lf 1237015)) (node (lf 123708011454617) (lf 66526963769369) (lf 3350935) (lf 123708011454617)) (node (lf 12685058227) (lf 1013431976714764448) (lf 3539321) (lf 12685058227)) (node (lf 139101174472885) (lf 1135037413930401964) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 3959660571) (lf 15101206733) (lf 68727329366077) (lf 3959660571)) (node (lf 12416589993) (lf 121510733439179) (lf 3162443) (lf 12416589993)) (node (lf 1107986125593821334) (lf 128108608413863) (lf 1785946) (lf 1107986125593821334)) (node (lf 178126521466952) (lf 132506990739632) (lf 178126521466952) (lf 178126521466952))))) (node (node (node (node (lf 1204363) (lf 1630279) (lf 1666395641519816786) (lf 1204363)) (node (lf 6107389979) (lf 14027399313) (lf 139104127525053) (lf 6107389979)) (node (lf 1342130966025822218) (lf 999920078253801626) (lf 3359063) (lf 1342130966025822218)) (node (lf 66524816023605) (lf 1108012517094375590) (lf 1982578) (lf 66524816023605))) (node (node (lf 13624369291) (lf 15638077641) (lf 2007157) (lf 13624369291)) (node (lf 8117414157133615939732) (lf 120410819158163) (lf 3482023) (lf 8117414157133615939732)) (node (lf 35737416572945) (lf 139103053766869) (lf 3539297) (lf 35737416572945)) (node (lf 1414163272303001642) (lf 1925227) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 7674638256168252833928) (lf 5436448843) (lf 136905641074869) (lf 7674638256168252833928)) (node (lf 53330676293661) (lf 188022394601542) (lf 3309875) (lf 53330676293661)) (node (lf 133603213615283) (lf 1843423) (lf 3424627) (lf 133603213615283)) (node (lf 68723839311925) (lf 13429734148749316948012) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 3691175955) (lf 122059750981830) (lf 1693419987324829752) (lf 3691175955)) (node (lf 1368103) (lf 123709622395033) (lf 3506497) (lf 1368103)) (node (lf 16443220149) (lf 133606435250403) (lf 3416479) (lf 16443220149)) (node (lf 139100905906333) (lf 201218144944230) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 13355786375) (lf 15503794375) (lf 135806129692899) (lf 13355786375)) (node (lf 120407060603019) (lf 132506252353741) (lf 139104060407996) (lf 120407060603019)) (node (lf 102266125508746) (lf 53332555817045) (lf 3539287) (lf 102266125508746)) (node (lf 106115288719513) (lf 13282160193960348811304) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 95118293082253) (lf 1663051) (lf 68727329415221) (lf 95118293082253)) (node (lf 157232310435854) (lf 133055135768722) (lf 3244303) (lf 157232310435854)) (node (lf 132503030833297) (lf 139103053766813) (lf 3309923) (lf 132503030833297)) (node (lf 103916399648939) (lf 7181459499) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 12013707411) (lf 7315496973) (lf 1135043461982617780) (lf 12013707411)) (node (lf 88521223381137) (lf 1777753) (lf 3424567) (lf 88521223381137)) (node (lf 133602945163411) (lf 1585320401323032608) (lf 3309941) (lf 133602945163411)) (node (lf 106115557187741) (lf 139104127639757) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 100615582834823) (lf 122059348295822) (lf 136905641238745) (lf 100615582834823)) (node (lf 100066833784966) (lf 1117012018828214424) (lf 3195205) (lf 100066833784966)) (node (lf 1396146674501828646) (lf 1892455) (lf 3383707) (lf 1396146674501828646)) (node (lf 1441187618913386528) (lf 7584161873) (lf 1441187618913386528) (lf 1441187618913386528)))) (node (node (node (lf 13356032135) (lf 1646665) (lf 135805995344083) (lf 13356032135)) (node (lf 981870491076804746) (lf 132506252353681) (lf 3162371) (lf 981870491076804746)) (node (lf 7315234829) (lf 68725718605853) (lf 3490139) (lf 7315234829)) (node (lf 106115288703129) (lf 136904835915977) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1215980696489771014) (lf 14698520779) (lf 139104933028083) (lf 1215980696489771014)) (node (lf 2214797329) (lf 14832804051) (lf 3440927) (lf 2214797329)) (node (lf 864788446778294416) (lf 123709890863261) (lf 3309933) (lf 864788446778294416)) (node (lf 103366643761306) (lf 130307900137643) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 14161436819) (lf 14832771277) (lf 16577880295) (lf 14161436819)) (node (lf 123708011454621) (lf 6510288921) (lf 3391803) (lf 123708011454621)) (node (lf 4094107701) (lf 123709890961569) (lf 3424633) (lf 4094107701)) (node (lf 139100906021037) (lf 139104396091565) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 7969822186296669536392) (lf 62128917192777) (lf 1121531562716496056) (lf 7969822186296669536392)) (node (lf 12416524455) (lf 1558296054712647706) (lf 3342661) (lf 12416524455)) (node (lf 1107986675685277862) (lf 6913024071) (lf 1490998) (lf 1107986675685277862)) (node (lf 106115489988768) (lf 132507057856721) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 10403045515) (lf 14027399367) (lf 1108019665061036210) (lf 10403045515)) (node (lf 121506840682651) (lf 7718215763) (lf 3293443) (lf 121506840682651)) (node (lf 12685025453) (lf 123709890978005) (lf 3408225) (lf 12685025453)) (node (lf 136902151184553) (lf 132506789159081) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 114908697059469) (lf 14698504331) (lf 139104664576181) (lf 114908697059469)) (node (lf 6510092321) (lf 14564368533) (lf 3326245) (lf 6510092321)) (node (lf 11289920813158069854226) (lf 8265136760400524181660) (lf 3342703) (lf 11289920813158069854226)) (node (lf 68723839311931) (lf 129758144315562) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 3691192343) (lf 14966989003) (lf 66528306077785) (lf 3691192343)) (node (lf 160532187676712) (lf 136904298930389) (lf 3375425) (lf 160532187676712)) (node (lf 16443154611) (lf 1013431976714698912) (lf 3187075) (lf 16443154611)) (node (lf 106115557073053) (lf 1135039063399170220) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 6107144219) (lf 16174948557) (lf 1711436585663037532) (lf 6107144219)) (node (lf 11879653513) (lf 120410684874907) (lf 3195211) (lf 11879653513)) (node (lf 1515577) (lf 1108013067185963206) (lf 1835104) (lf 1515577)) (node (lf 1679561) (lf 132506990543024) (lf 1679561) (lf 1679561))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a62b881290af5 0x16122c6c2250409 0x12ca2c7c58107c6 0x15bc26f45918ade) (w 0x165604380aa8b27 0x13a22cbc0210079 0x15642ab44e98956 0xdfa271c4e30b33)) (q (w 0x1564290459b86ce 0x167e1a8859d8aae 0x14722d0c38b08c1 0x15bc28e45a38b22) (w 0x13562b784d48b4b 0x146c25e45a78a3a 0x12f60fe80df09ea 0x222d4c0cd06a1))) (q (q (w 0x8f418045ab829e 0x16be07d83a48b5b 0x5e22d8c4ab0975 0x104c1dd45b3829a) (w 0x16de03d81b68b6b 0x16e60f883f306a1 0x16522ddc20704dd 0x21c05645bd80d6)) (q (w 0x5460a880088b7f 0x7aa0b7c18302dd 0x70424045c1837e 0x9fc10241c18862) (w 0x17c0574431843e 0x56c0a945c38176 0x46c08e848a8b8b 0x17261e483fa8b8f)))) (q (q (q (w 0x147a2e5c19701c9 0x158a2e6c5650ace 0x149429145cf895a 0x7e22e9c4e70ba3) (w 0x129426745d58266 0x15942b384e0894b 0x222ebc1ef099f 0x222ecc08b011e)) (q (w 0x1442044c089011a 0x176e28e808d8ade 0x158a26bc56709ad 0xcc410245dd811a) (w 0x4840fb45df866a 0x178e0f0848f0bc3 0xc1a2f2c19d0b95 0x7ba2f3c32b046e))) (q (q (w 0x9f410245d38ba6 0x17ae2b784ca8bd3 0x137a271c4e308c9 0x12a426845eb8bd6) (w 0x17b62ac850a8953 0x17c616585ef896e 0x154c2f9c56f0a0d 0x17de25284b68beb)) (q (w 0x1472195c32b0409 0x159c2b245f98be6 0x17f607d80e48bf7 0x7f22ffc5930a0d) (w 0x674072460189da 0x37c25184be8c07 0x128e22c849481bf 0xef225fc5070595))))) (q (q (q (q (w 0xd1c24a460586ce 0x18262b385128c0f 0x8c01e460b8a12 0x812306c26d04ce) (w 0x183e1af826704a6 0x183a308c5f1015d 0x8fc180427d84fa 0x15d40e5858a8c1f)) (q (w 0x10c621884008c27 0xffc1fe82270745 0x89411484008c2b 0x129e25385408c2f) (w 0x15062c283e10b05 0xefa16ac2d50b11 0xf7a30cc11b0246 0x80c14c461b84b2))) (q (q (w 0x15642a3461d8402 0x187e2b785428a8f 0x150a310c4cf0905 0x9c413645438b9e) (w 0x188e2fd85548b9f 0x1192312c55f092d 0x6f40da462785ba 0x15162b385448c53)) (q (w 0x126624c84970001 0x18ae25684cb02e1 0x18b62bb81830af5 0x189a255c4ab09b5) (w 0x13542b144db830a 0x109c0de848c89ab 0x18be1e484888c4f 0x18c6229845106d5)))) (q (q (q (w 0x5c2195c3270655 0x109c24645eb8bd6 0xc9c15283008c67 0x5740a946358926) (w 0x18de22c848d0846 0x100231cc3c307f5 0x109c232463b824a 0x18fe2af84fc8c7b)) (q (w 0x5ca320c28906b5 0x83c1bf40e781ce 0xa0e14185e882e7 0xe8a2f4c3210601) (w 0x190e1fd83ff0202 0x812322c2e50409 0x58c2264647856e 0xe82324c47108ee))) (q (q (w 0xe8623884750206 0x1782325c0ef0701 0x99a30dc61b0246 0x158c242464d8512) (w 0x189427644ad895a 0x812312c1fd0002 0x5340dd4295852a 0x194615e84888c9f)) (q (w 0x6062bb81810ae5 0xd422e9c5d30699 0x3dc072465384f2 0x5e40be81610212) (w 0x53422c81b50376 0x1956160841c82fb 0x123232bc23d04cd 0x40c23a46598646)))))) (q (q (q (q (q (w 0x12342c5465b88e2 0x93c08b84bc8cbb 0x12140c381890566 0x7b404d809d0906) (w 0x26e26f84b10ac6 0x109204ec0610155 0x159c25a4117829a 0x72c03f809a8313)) (q (w 0x17dc057409b8166 0x48c07240b382e2 0x11d432d848902c2 0xace0e581ec849f) (w 0xf72258c4e303d9 0x12b428844bd84b6 0x109c23044ad85e6 0x138e1bf841d0712))) (q (q (w 0x19322fbc13307f9 0xe44200464d868e 0xb2c2fc83508cbf 0x34606881f48cc3) (w 0x16540c4c1890a25 0x9ea289c08705f2 0x411a803507c2 0x158424b84fd0a0a)) (q (w 0x7f427684ef0abe 0x189201ac2470036 0x11ca14ec2a3053a 0xb84102449788a6) (w 0xe2420044ed85ce 0x62c0f88467024a 0x189616f864489fb 0x12f2147c28f0529)))) (q (q (q (w 0xa5620083fb0242 0x119a25ec5a306a1 0xb761c582dd0b3e 0x27403082d70be1) (w 0x167e18982f88717 0x17c613680110c19 0x9e013801f04d5 0x176e17b85db0699)) (q (w 0x140a322c3f108c5 0x411a84a109ba 0x198e0a685788a07 0x10e407283cd0749) (w 0x9041e046658882 0x11040a9466786ce 0x199c20e8425021a 0x19a6003849306ce))) (q (q (w 0x4d407281dd07bd 0x19ae0fa81f90c32 0x12a60b884a90a19 0x17862f286190bc1) (w 0x162a336c1b50af1 0xf34072466f8792 0x196c1d0815b0ce3 0x19d6249867388ea)) (q (w 0x19de17180630ae5 0x9a233cc66f0b09 0x198430882710062 0x27233dc3470afe) (w 0xd4403f85270b62 0x9a401682710aea 0xd242be80390056 0xae1a3857f0176))))) (q (q (q (q (w 0x1494268837902e9 0x5d60358523005b 0xd3432983130cf1 0x19ec015857102ea) (w 0xb3c17185730176 0x10841da81390cea 0x16042498439083a 0xd1c2bf83490afa)) (q (w 0xb742c2437980d6 0xe41348271051a 0xb761a3857f0176 0xc416485ef0b85) (w 0x9c413a8269053a 0x109c26d465380d6 0x149409c855b0842 0x194c1a8852302ea))) (q (q (w 0x82410582dd0ae2 0x124c0c280bb0cf6 0x15fc1a4857d0032 0x163a16ec06b068e) (w 0xe41348653851a 0xb242f780ae8cf3 0x9a414e80310bdf 0x15e214ec27104ea)) (q (w 0x10942ca83b50376 0x5d427581390976 0x15c414e83510a4e 0x19ec104820b0cf2) (w 0x15f42c080190926 0x1ac1a3857f0692 0x9a402280728cfb 0xe42f081f900b6)))) (q (q (q (w 0x2d42b8857b0aea 0x19f405880bd017e 0x162416a82dd0ae6 0xd1c2bf858106f2) (w 0x15dc003821500e2 0x5d41a840458cd2 0xb8c2b980bb0716 0x108409c8675059e)) (q (w 0x1c62c084930872 0x186a039c4bd0155 0x17841bcc1f503c6 0x15c42bd8575051a) (w 0x2c405e80bf016a 0xb5416e857300e6 0x15fc2c080710b12 0x9a4138806b068e))) (q (q (w 0x1ec3348577042a 0x193a022c045003e 0xe541c04071821a 0x3941ef80eb05bb) (w 0x10740858441087a 0x124c10183670cce 0x824105829c8217 0xe2c03985710413)) (q (w 0x15cc030802b0176 0xed433a82cf05c6 0x124c21c841d0842 0xd242be85810032) (w 0x6b2015c3470afe 0x121409f81c3020e 0x149426c856b0382 0x162c189834d0a46))))))) (q (q (q (q (q (q (w 0x130c263858f0792 0x194000849f0a36 0x21c1e183a700d2 0x19ec10480728387) (w 0x6433c85710386 0x21c1a3857f0b02 0x7e200cc3490afa 0x63c0e1c66b0262)) (q (w 0x2fc2b985710af6 0x6405880bb017a 0x21c015858905aa 0xd241a3857d0afe) (w 0x15e40b582030806 0x3d4078402b80e2 0x3c605a857480e3 0x11408582150055))) (q (q (w 0x2ec03080728057 0x19d416782e30ae6 0x1ec24984390842 0x53400c85788413) (w 0xc4c23f84270842 0xf24292858b0ad6 0x19e41a882990a46 0x124c10183c30806)) (q (w 0x15fc1a4857d02d6 0x7d200cc271068e 0x63c1bc416b83c6 0x15c42bd8575051a) (w 0x2f405f80b50ae6 0xb5400c80b10176 0x15fc13882090b12 0xac00f834704d2)))) (q (q (q (w 0x66022810b042a 0xc5c0de80a90ae9 0x62015c47f0902 0xb425c40198482) (w 0x21c05d809d0716 0x18942bf85810272 0xb8c2b980630406 0x10741b384210cea)) (q (w 0xc242be84930872 0x14c33a85790576 0x1074210836702a2 0x6400484930872) (w 0x10941da81ba805b 0x163a022c49302a2 0xd3418980a98cde 0x1654259856f0a3a))) (q (q (w 0x15ec2f081c28217 0x2f405f85730ae2 0xb5408580b10176 0xd1c2be857f00d6) (w 0x1142bc81c38692 0x147c1a640458406 0x15d42b280b50ace 0xb54189808908fe)) (q (w 0x70c2be857f0af2 0x162c1e18349068e 0x14c2108427087a 0x242498203008a) (w 0x43a016c02d0032 0xf04022c151023a 0x1002044c493084a 0xe24138817700e2))))) (q (q (q (q (w 0x11841a5817f0b0a 0x155428f84650b42 0xc4c23f85650ace 0x15f2038c5810926) (w 0xb5403882098692 0xd1c2bf40718b12 0x10f42c580710417 0x53c21084270872)) (q (w 0x2241b3802d0aee 0x6400484930786 0x11fc2ee859e805b 0x15f42bf8313010e) (w 0x162c2bc8349068e 0x1094213843d02a2 0xb411783b3083a 0x6624983c30032))) (q (q (w 0x15d2016c10b0af1 0xc542c5807183b2 0x15bc25f40898626 0x1972085c51d02ea) (w 0xd340bac3130112 0xb40a685770216 0xd242be80610176 0x15fc2b985810272)) (q (w 0xb3c31282e30576 0x80c21c84210cea 0x5fc25841d98926 0x3a42bd8177017e) (w 0x186404b80e5039e 0x6ec2138441037a 0x5341da84210366 0x45e0028003022e)))) (q (q (q (w 0xb2c2b9805d00e9 0x5fc1b980b10176 0x14242308465069a 0x15942b385550a3e) (w 0xb0c2c5831308fe 0x1d621382bd087a 0x3a6074819102f5 0x3a407283cd0b1d)) (q (w 0xb402e80610ae6 0x3a40c7866a8323 0x15cc2b8857b00de 0x2c405d80bd017e) (w 0x1d421081430322 0x124c10183c3022e 0x5d2037c57d0b02 0x42c1a640e9861a))) (q (q (w 0x73c068410b80d6 0x15cc2bd85750bc2 0x2c405d80bf016a 0x108409c80e90216) (w 0x15dc0e1857900ea 0x15f42bf82d500de 0x80c1e18349068e 0x1be2c485810926)) (q (w 0xd3208bc4f703f9 0x3c6186832901e2 0x1be00c81d900dd 0xd1c2bf82d500e9) (w 0xd2421c85890afa 0x160403783b3083a 0xb72037c4930786 0x1d607283df01da)))))) (q (q (q (q (q (w 0x19941bf80170701 0x110421e807501c2 0x1bc1018367083a 0xb200cc4930032) (w 0x6424a406f8176 0x196c33883a080eb 0x5d62e2847481db 0x5c41a685a50995)) (q (w 0x17e02f80bb0323 0x6420e1c4cf0909 0x15dc2bd862d017e 0x76622884948323) (w 0x76214ec3f708e1 0x173423f42dd8032 0x10f42c583130696 0x2f40854309884e))) (q (q (w 0xf04010804486f3 0x6ec01640458832 0x15c401e80bd003e 0x108c1da806b0ca6) (w 0x1d422c8577008a 0x9bc1e182d50612 0x6410a826704e2 0x614233401f85ba)) (q (w 0x15fc326858e808b 0x7e2be8215003e 0x54216ec5250a19 0xc5c2ba438b821a) (w 0x54c003810e893f 0x12e62f281f88967 0x12f60d484d50909 0x2404a8579038a)))) (q (q (q (w 0x15d403d813900a6 0x168c05540538bb2 0x15dc16a806b01e2 0x14c210845908a2) (w 0x15d42bf858b016a 0xc3418f83270582 0xc2c180807b0bb2 0x7e00c83c3003e)) (q (w 0x100403c80ff01c9 0xe242b980b1079a 0x136c1a6858502fe 0x147c2d0846508c2) (w 0x11fc2b285670aaa 0xf0c184831304e2 0xb0c15e8441084e 0x163a029c43d0b16))) (q (q (w 0x15fc1ad80958512 0x11642bb858100a6 0xaf42be84510b12 0xc5c0e140538582) (w 0x18b42ba86130566 0x37406980b10af6 0xb6c2bf857306ba 0xb042c5805305aa)) (q (w 0x11641e182bd087a 0x14e2be84510b12 0x64405885e50ba9 0xf34072806b0216) (w 0x160400481490b1e 0x3c618981390aee 0x1ba07fc3c90b1d 0x544078857300c6))))) (q (q (q (q (w 0x162422c85770482 0x14c211857d08a2 0x1d4054857f0766 0x134a078c01f0032) (w 0x2c4059430989d6 0x15cc1af8063030a 0x12f2193c2e10576 0xccc2ba81c50102)) (q (w 0xc419382c5061a 0x544136804f0af2 0x163c12082890012 0x4e422885890aee) (w 0x3c405484590846 0x14c2be82150786 0x7c1d9801900ea 0xd8406d803c809f))) (q (q (w 0x163c120828904da 0xb5416d857f0ae6 0x7c00c804f059e 0x1d42288589042a) (w 0x99a00fc01f047a 0x15fa009c26b0026 0x16b4029404f8c82 0x4e41bc40538582)) (q (w 0x114416a84590aee 0x2c4035802c8153 0x15e40df857b03ee 0x2a421183b50366) (w 0x14942b58485037a 0xfe41a585710a46 0xc4c0098271051a 0xf0c2c783c90b16)))) (q (q (q (w 0x14c22c85770b02 0xb542be8019003e 0xb603a84510afe 0xc4c07486370b15) (w 0x6f42db40a9861a 0x15ac28884850b3e 0x148c28e85250ade 0x100408181f881e3)) (q (w 0x2fc2bd41038266 0x9c40588103058b 0x394078834b069a 0x114416a857d028e) (w 0x7d4058810a81e3 0x119c1ba816e864f 0x15942b38555099a 0x15ec31681bf090a))) (q (q (w 0x54c2e2815d064e 0xf342c580f10af2 0x4e4054858f0792 0x8bc1d983b70846) (w 0xf0c2bf82d5005a 0x11642bb80050b02 0x7c02984510b12 0xb603a857d0032)) (q (w 0x7c2c782890025 0x1452054c02d0032 0x119c17c85570ab2 0x15d40c2831700fe) (w 0x37406b83890ae6 0x3c609981030802 0x143423383730595 0x13442b785250aa6)))))))) (q (q (q (q (q (q (q (w 0x3c431681710996 0x51c072857700d6 0x4e4228858908b2 0x144a078c58b0512) (w 0x7d405880d7093e 0x18b42f585c082df 0x15dc035816f0af6 0x5741d18401024a)) (q (w 0x15e40a985c501c6 0xf34144858b01e2 0x142c0858f0792 0x15f4228858908b2) (w 0x18ac04d40058272 0x3742ba857b0c5a 0x162c1b0830d0666 0x163c1e482890c82))) (q (q (w 0xb6c16c857300d6 0x108c09c8005059e 0xb4054822f0766 0x162422c85770afa) (w 0x7c03a805308a2 0x6c408740058032 0x15e2016c4190782 0x26e0de81c50366)) (q (w 0x148c292856b0909 0xc3400982710696 0x108c1da809b0602 0xb542c783cd005a) (w 0xc7c2c585750afe 0xc2c18086350652 0x14c22880030786 0x1400c801f00ea)))) (q (q (q (w 0x1d2001c005047a 0x852001c00308ae 0x11da002c2670026 0xf2c2c740198326) (w 0x12ca00fc003040a 0xe0400b80eb0716 0x394227839906fe 0x107421283c102be)) (q (w 0xf4c00f836708ae 0xc1028255079e 0x7e0db85788007 0x1ec04c80a70ae9) (w 0x15c2016c0b1037a 0x1ac0554053817a 0x96c12c835a80eb 0x26e0be85768133))) (q (q (w 0x2c405f81f70af5 0x15cc09a84b88153 0x2f405d857b0ae2 0xb22071c0b1017e) (w 0x6cc03740f18bda 0x15cc1da82d700c2 0x19cc0b0819b083e 0xae415a847501da)) (q (w 0xf2c10282a50afa 0xd1c2bf80030b1e 0x1ac04d406f892a 0x15bc28382c900ba) (w 0x1ec043851d0af2 0x1bc16a85db069a 0xd1c2bf80e30626 0x15f41e684950536))))) (q (q (q (q (w 0x8141e4858b054a 0x1be001858f0796 0xe641c080f708ed 0x8141e980e48137) (w 0x11d4076c2b90876 0x123207bc3670136 0x81415a82b7049e 0x15c20a9c3cf086e)) (q (w 0xd3413c80b1008e 0x15942b3851f0696 0x7f2023c31308fe 0x26c076416f89e2) (w 0xc167806f06ce 0x3e407a804682fb 0xe6412c825d0702 0x109c15c80ed040a))) (q (q (w 0x162c03783670786 0xd32023c00302a6 0x14442b7851d0152 0x48c1e0822f05e6) (w 0x80c1ef8121023a 0x11c20f8057055a 0x161403783670536 0x54c2c5831305e2)) (q (w 0x1ac0b840478006 0x15cc26881950aee 0xbcc28b82d70a4a 0x39408e83c1045e) (w 0x107c0bf815b0272 0xb3c0be809b01ee 0xd9c14d8313008e 0xc0a9858b00de)))) (q (q (q (w 0x125410484950416 0x5c1208008808f 0xe941e0837f0702 0xe1a076c0e1023a) (w 0xaa07bc37f0b5e 0x1442c5841f084e 0x96c12e805500ae 0xf0c10282ad079e)) (q (w 0xbc403783670006 0x15e404381aa8057 0x84c1e0838b020a 0x12340de836704c6) (w 0xadc076841f07be 0xac10182a90572 0x15bc292856309b2 0xb5416385070a1a))) (q (q (w 0x81c001829b092a 0x1bc1b3804701ee 0x11e00980088057 0x96c1558307004a) (w 0x81412a83c104b2 0x15f41a48367054a 0x9603780030056 0x9601286070afd)) (q (w 0x2015c39108e1 0x126c16382c9001a 0x14ec2b785510a0e 0xf9c28e80850106) (w 0xb54071834d0bb6 0x12541a3857f0626 0xad415c857d0056 0xf2c2c58205054a)))))) (q (q (q (q (q (w 0x941f483c9079a 0xdbc001829b074e 0x3742b9402580de 0x1462bb862d030a) (w 0x94037c4570b1d 0x9c4117800481db 0x147428a834b05e6 0x141c285856f0ab2)) (q (w 0x5f603582c882a7 0xc4c2bb849302a6 0xadc2be804f05aa 0x162c10282a5056a) (w 0x114407683c90796 0x94249845708b2 0x1222001c0030536 0x21c0d64025886e))) (q (q (w 0x3342b8404f8af2 0xa0c11c800481db 0x8ec2f44193840a 0x6c621384828357) (w 0x50e21d81430841 0x71616585f90695 0x113a127c4f503f9 0x97620e842502be)) (q (w 0x1182154c17b0aed 0x18b40f642d98b3a 0x10840d7848a85e3 0xfec1ce80e4864f) (w 0x94c12b815d0c32 0x10dc01284210916 0x42c167817486eb 0x15dc09c81470292)))) (q (q (q (w 0x38c21d81430842 0xffc1ce811901ca 0x8e413f83bf07f6 0xdd42c583130b02) (w 0x50e00182050b1e 0x52603d8087003d 0x15fa0bac1950b65 0x50e24a83470286)) (q (w 0x21c03f80710af1 0xdd613f864280e3 0x163c10280030286 0xe2e1a484948287) (w 0x15ea0a1c1430afa 0x4d42b843a383de 0xf4e05f80bd0af6 0x12ec1fcc5950af1))) (q (q (w 0x149c2bb84eb029a 0x18405d834d0216 0x4e416782e30ae6 0xd3c2d381ac883f) (w 0xffc2bc8271010e 0x186408c81090152 0x167a227c3bf020a 0x137c2b785110292)) (q (w 0x4b408f857b03e2 0x97c1ff812507a6 0x394227822f0772 0x196c23a817f02b6) (w 0xc189858f083e 0x108409c841d0b02 0x82c24a81430872 0x164c2884149892a))))) (q (q (q (q (w 0x20406382f903da 0x7842bc822f0af6 0x3940bf81d70c32 0x15fc32d84750aea) (w 0xaec19d81bd02ba 0x94245830d0662 0x108400181490b16 0x125410481430872)) (q (w 0x526178857a8103 0x120a0adc2890c85 0x15a41a6859f005a 0xb618985210a2a) (w 0xc4c0aec4890b15 0x1ac2bb4209861a 0x15dc0a6804e8417 0x13e09c831306f2))) (q (q (w 0x6f403881a50af1 0x13c2c5848b064e 0xd44291852509b2 0xefc2b88105017a) (w 0x190c138825f051a 0x15f42bf82d50b1e 0x108409c8349068e 0xc04084950b02)) (q (w 0xbc609680e4834b 0x18b2193c5f707fa 0x3942fb80f502ee 0x5fc1c483fd0232) (w 0x14942ad846508c2 0xefc1dd8523082a 0x190c138825f0696 0xd242be83130b1e)))) (q (q (q (w 0x162c1a3857f05aa 0x6942138441087a 0x50c0408589092a 0x38430a40818006) (w 0xd820a1c0e307a6 0x696249835f0576 0x1144001815b0b1d 0x6bc087415b8102)) (q (w 0xeec21180290b8e 0x9ba0d7c48b077a 0xc42bc81bb0772 0x2bc2ca820700f6) (w 0x1ac0a182cb00e6 0x15dc249841900e7 0x141c29384eb0976 0xc4c1a5851d0ade))) (q (q (w 0xb542c7864304e2 0x1164228815b0afe 0x13a0ddc0030102 0x6ec1de8423020a) (w 0xd2c291852509b2 0x9c414685710626 0x16040ad857f05aa 0xc04084510c86)) (q (w 0x141c039404f8b1e 0x1474275856f0976 0xc3420c834b0a4e 0x13c2c58489035e) (w 0xc2c7864304e2 0xb5422c85770926 0x204228815b0afe 0x13ac25d8074809f))))))) (q (q (q (q (q (q (w 0x15d403d80c50a4e 0xca418585710696 0x16b411e828d061a 0x15f42c7864304e2) (w 0x56c2bf82d5009e 0x15dc22884930006 0x163a027c08108b2 0xc027820506ea)) (q (w 0x162a027c08108a2 0x10f416182c1005a 0x8e411e82050afa 0x109c2d085570ab2) (w 0xc9c3164073845e 0x155c23084650712 0x8f42be802d0ab2 0x10f416182c10b16))) (q (q (w 0x190c12882050882 0x15fc16a80730b0a 0x103c1dd822f02b6 0x1604001804f084e) (w 0x204228858908b2 0x3841d2864a809f 0x544004810f029e 0x10e4039c0f70426)) (q (w 0xa422b8425083a 0x3861a386408103 0x107415e82c10102 0x8e4102408188ae) (w 0xd9c1dd8081020b 0x206001804f0c0a 0x1ca0adc38908c1 0x1252039c02908ae)))) (q (q (q (w 0x16ac31641af88ae 0x155c27184650426 0x109416a802d0ab2 0x162422b841d084e) (w 0xb41ca82f0805b 0x98c12f837f07fe 0x1cc11e857d035e 0xb0c16084390b16)) (q (w 0x57c3028029087a 0x8bc22b841d084a 0x13c00183670776 0xeec08280810afe) (w 0xa6027800306ce 0xaa016c3490bcd 0xd24307402b88a6 0x1ce1a485ac809f))) (q (q (w 0x9f2040c4530135 0x1284000409b83fe 0x6ee24d8000820b 0x7f2000c49d0001) (w 0x13cc0fe425f89de 0x9f629c83e683fb 0x14a2161c53f07cd 0x157c27c43278abe)) (q (w 0xde62b0852a86eb 0x97a1d2c56109fd 0x1544296425f8ac2 0x6ee2a881ba8773) (w 0x20b7c55102dd 0x14f40fe40018a7a 0x93e28d824e83fb 0x4121f3c4dd0991))))) (q (q (q (q (w 0x3842c7410589ba 0xa410282b7056a 0x10561038266881f 0x80c30384930325) (w 0x103e1a381af081e 0xaca20cc3e50b05 0x62c0f8441f8316 0x113e27481ee8883)) (q (w 0xb2224dc1890159 0x17d4164449d8952 0x144035849f88ca 0xf942c044a18aee) (w 0x103e20785830953 0x15d4259c07f00e9 0x12ee15b86548973 0x9b413380230485))) (q (q (w 0x90e0d7840e8047 0xfec200812107b9 0x103e21c802a87bb 0x7ba121c3470485) (w 0x41429841c38386 0xa4406a835e897b 0x6f42424291866e 0x6740cb82f0897f)) (q (w 0x1082178c1f503ee 0x1fc04e44c38536 0x37406b85730aea 0x49422744c78162) (w 0x113e1e183ff0a32 0x3c2264c0610c21 0x15e2078c4b705b6 0x7b42ba81bf0122)))) (q (q (q (w 0x8dc13544cb8566 0x101c2a1847e899b 0x13461e1847e899f 0xbda269c4e903d9) (w 0xa8403f847f0bba 0x162421486430786 0xb2226ac2430b0e 0xb6c03082f70c16)) (q (w 0x13542ba44d98542 0x15f4198858b0666 0x8142c7830d063e 0x1fc17b4095812a) (w 0x16641f5846289ab 0x5fc03f82f70a2a 0x11fc24181bd03ea 0x16141508575061a))) (q (q (w 0x15f42c4858b0852 0x8141988333063e 0x13761ac82430b0e 0x13562b1808d09a9) (w 0xa842ba830d09ba 0x81418f857d0666 0x7aa26ec2430b0e 0x15a427485990c8a)) (q (w 0x18b430984830ada 0x125422d84dd0af6 0x10a4199830d06a6 0x162c12185870b12) (w 0x161404a82050662 0x15cc16d84a089bb 0x188415944a181ba 0x12842bd86130567)))))) (q (q (q (q (q (w 0x69402880b10542 0xccc2ba830d08b6 0x162c214831f0afa 0x1374250c6070662) (w 0x81412185870b12 0x18c24f44dd812a 0x5fc2b982db093f 0x120a271c1f505e2)) (q (w 0x10a427181bd09aa 0x30c15944d58542 0x13542bd862d0c26 0x15c424a845b0aee) (w 0xc341a98359052e 0x162c214857d0aea 0x162404a84dd0942 0x81418f83330662))) (q (q (w 0x125204ac2430b0e 0x163c1a380c388a6 0x392159c095052f 0xbda0ccc199033e) (w 0x15cc03f809d0312 0x12b20c4c0b101ba 0x1411782f3089e 0x2c40c4857b0c26)) (q (w 0x124c1508289034a 0xcc42c5830d0c0e 0xc7c2be83330aea 0xb0415d82b30056) (w 0x90c2c38095040a 0xb242ff81f0812b 0x15cc16d818b00c2 0x35c06981290af6)))) (q (q (q (w 0x13620cfc0b101aa 0xace06d857300fe 0xc7e1b183c30775 0xc5c0e585d70905) (w 0x4741ef43318852 0xd4e1dd83c10667 0x36c274841f0ae5 0xcc424181290ada)) (q (w 0x10a42bd83170396 0x18407843598162 0x3742b982a1098e 0x107e03182c881e3) (w 0x7c426f85910965 0x163c22d857700a2 0x67c2ba828b0252 0x3c42bd80b10542))) (q (q (w 0xd7412185870b0a 0x254303849306b6 0x61424f444f8b12 0x128603082c8893f) (w 0x163c263c45b0aed 0x4ec24e44d5893e 0x116c2bb818500c6 0x162c0e885790b1e)) (q (w 0x127615084d50852 0x4a416485ff03d5 0x116c2bb828b00c6 0x12742bd858f0316) (w 0x10a42c5848d037a 0x25430381a509aa 0xaf416785850b12 0x113c15082e10ae6))))) (q (q (q (q (w 0x7ae1218587040a 0xb242c78063098d 0x6f40f684df0be6 0x15ec2c5818b091a) (w 0x15d424a80f106b2 0x7ac0588355033e 0xb8415e85730542 0x8142c2844f059e)) (q (w 0x90c2c38589012a 0xaf6213840683d7 0xb6c03080b70bdd 0x127604a80e0889f) (w 0x81430382890349 0x189c23241a583d6 0x17cc274855303da 0x116c24a44c78a1e))) (q (q (w 0x162c26384a089b3 0x12f625e83648943 0x131e1638377080d 0x116c2f9861f0b02) (w 0x119424a85770aa6 0x12840c58429093e 0xa84078857b0316 0xb3c17083550ae6)) (q (w 0x7ac0d280b1093a 0x161c2c48095040a 0x1cc2a041a58486 0x101c18f848083d7) (w 0x137c270861f0bf6 0x72c2a081ef047a 0x12f20e5c0b10852 0x101c03480650066)))) (q (q (q (w 0x1ec22f80ab015a 0x129c18383e307ea 0xe9c11e85910c3e 0x7bc1ed84df09ca) (w 0x12240de81230786 0xae40e5858b0cb2 0x15c42ba81eb0536 0x36c069857b0252)) (q (w 0x81416d857301ba 0xd141218587012a 0xd5613880b10b0a 0x81c056803104dd) (w 0xc1c1fac2c700f6 0x137c11e85910be6 0x6f409181ef07b6 0x72c2c586590912))) (q (q (w 0xd1406e857b0252 0x67c2ba828b0162 0x67e2c281eb0536 0xc1c0e5c23d0a81) (w 0x143c2d8809d00f6 0x67c2b980610592 0xd540f5829b0572 0x8141ae835b0162)) (q (w 0xd141218587012a 0xbfc0138046833f 0x15f40cf8588808f 0x1014232419f834a) (w 0xa2e2bb805102e2 0x67e04a80e1033d 0xb2217fc4d90aed 0x17b42cc84d90516))))))))) (q (q (q (q (q (q (q (q (w 0xf9425b8581094a 0xa2e0588061013a 0x16442cc84df09f9 0xa2c2c14355896e) (w 0x7ac144807306be 0xb84182857300f6 0xd140cf82cf056a 0x25410281a50afa)) (q (w 0x67e12185870b12 0x12341e8816101c9 0x110c32d84750912 0x7ae229858e834b) (w 0xb7c04a80e1052d 0xd4a04ac205033e 0x1ec03a40e1847a 0x1fc18b82f6833f))) (q (q (w 0x109c214815c8513 0x4a4220857282bb 0x2c406b80d30af6 0x59e0b3844a8517) (w 0x123a145c0d50515 0x7ba0b3c48902ce 0xfec092829301da 0x17442d440ed87fa)) (q (w 0x3b414984e70ae2 0xe541fd827107f6 0x78c0f3857b01ca 0x824247843f037a) (w 0xc542ba830d07aa 0x15ec06385d281db 0x49408f80e503ba 0xfec1ff8575072a)))) (q (q (q (w 0x122c12b833d037a 0x18ba149c3d50912 0xd9c209864304ae 0xc34044848e85bf) (w 0xb86079838e8113 0x123c19d833d0409 0x77430181f8867b 0x1c419e857486a7)) (q (w 0xa6c179433d80fe 0xeec11782f286bb 0xe3e01483670536 0xbea1edc2bb0ca1) (w 0xbc42bd4441810e 0x4541e3444b817e 0x18e21e3c47f0906 0x117e230847f0712))) (q (q (w 0x15d2240c3cd01c5 0x112a24ec57b03be 0x7da225c483037a 0x15c42ba81e3026a) (w 0x32c06480c10af6 0x78c2bd40c98162 0x88c10f83fa8197 0xffc11383fc83ef)) (q (w 0x127e0f8857a843f 0x972250c1350801 0xeea12ec45706ce 0x56421944a786ce) (w 0x5ea0acc46108ce 0x1842b9443381d6 0xd4c17844bd81a2 0x3142bd8571026a))))) (q (q (q (q (w 0x3242b980b1018e 0x814152802886a7 0x11841708464854b 0x13760ed80e485c3) (w 0x138612f853505c1 0x774271c13101c9 0x139e0f280e489cb 0x5e2275c08b0011)) (q (w 0x4e40b6857708b6 0x13be0bf805d0816 0xeea278c1e30979 0x7e2279c3cb0476) (w 0x13bc1644135826a 0x101c18f847e89df 0xa218fc61f0bf6 0xf1a27ac25d0402))) (q (q (w 0x3921e3c24f0a6e 0x7fc1ef44f782be 0x129c1e08003023a 0x88c1c043df86ce) (w 0x16d431744a7870e 0x8a42e444f98792 0x6140b844fd844a 0x13fe09c814d0aee)) (q (w 0x141e1838055055d 0x80c190823b0356 0x81c1bf41ab868a 0x13d4117835c8477) (w 0x1364028434587be 0x142e22b859a86bb 0x9721dac3b50845 0xf7217ec3df05fa)))) (q (q (q (w 0x117a211c1ff0726 0x101a22fc5fb0b32 0xf540b3450d86ca 0x145e0bf85b28a23) (w 0x8120ebc1d701c9 0x4d2194c32d0652 0x15ec2b885730342 0x2c406380c50182)) (q (w 0xf0412d83328183 0x109c24b40c78776 0x41e2608106826b 0x3ba0b5c16b0ae9) (w 0x5e1c0837f002e 0xdfa12dc3cb0775 0xb8c102432d872e 0x76c271433385d6))) (q (q (w 0x68406881f903be 0xac16086488797 0x1632260c39108a6 0x192212bc2bb04ae) (w 0x1922271c2010736 0x3f4072451b872e 0x141e28383008a47 0xc12292c1a301c9)) (q (w 0x634239408b8116 0x89c324418d888a 0x114c28d42278402 0xf440f3848e8a37) (w 0xaf61b282bc8a53 0x101c07283630101 0x139a295c427088a 0x62273c48d0cb6)))))) (q (q (q (q (q (w 0x39200cc4530732 0x80c04a452d888a 0xdac1dd45318402 0xa3e14785c88a6b) (w 0x7960f281e701c9 0xc3418a85290ae9 0x12460f2849083cf 0x5a294c51f0695)) (q (w 0x89421145378102 0x12340f285748a73 0x39229dc30d062a 0x77c26e43d987b2) (w 0x14f60cd80e489bb 0xd2c23f82710c71 0x14fe189851d0ac6 0xfec20083cd0a45))) (q (q (w 0x5860b081d68a47 0x43a0ebc22f0829 0x75c17944158042 0x75e2f9808d058e) (w 0x38406382030a0d 0x15041c88580818f 0xd322a1c58307ca 0x10040eb851d07a6)) (q (w 0x19dc1644551859e 0x89413f8153040a 0xb3c150858f0aa2 0x99c110800482a7) (w 0x155e15a80728aa3 0x15441128257040a 0x163c2c184f3047a 0x15dc0a9857d07ca)))) (q (q (q (w 0x1154318846b0b02 0x161c2bf849508a6 0x89601880ac82a7 0x83212bc2370a0d) (w 0x41428184fb03f6 0x3400e80498092 0xb2416382f305ee 0x7ee03d80ac820b)) (q (w 0xb1c14d846b8616 0x99c13582070062 0x6c60de81b089e7 0x6921d0c4430741) (w 0x8041d0433b8676 0xec01c80088743 0x180431f82348073 0x10340aa84348077))) (q (q (w 0x110c1024155880e 0x5bc21684ce886b 0x9f41b283ed04ee 0x8d428083a50772) (w 0xbcc17b8247003a 0x5fc0d0849e82df 0x11fc2138475046b 0xaf21d2c3ed07e6)) (q (w 0x161413e802b06f2 0xf4424542bd86de 0x14bc1b281548773 0x5560fe824f0a9a) (w 0xb1c164800d0091 0xbc0514049803a 0x15ec309805b019e 0x196c0cd81a101ca))))) (q (q (q (q (w 0x121421381bd08ea 0x924102829908fe 0xb5c01d8573048a 0xfa402482d305a2) (w 0xbdc15e807b003a 0x23430f85fb05e6 0x15fc28e851f0be6 0xbe2c5836f0542)) (q (w 0x7c40e4812701bd 0x5fc0d0857b03da 0x10bc282847504f6 0xf1c08b825f084e) (w 0xf3409783fe8147 0x11d432d819b01ca 0x9342b8847f084e 0xe9c1a780a304ea))) (q (q (w 0xb0415c80728147 0x4be16b841e824f 0x72623b81950a6d 0xea0fec20304ad) (w 0xbdc16982d1003a 0x95e04681d705e6 0x70a063c23d018d 0x128401e41c38c26)) (q (w 0x5fc213847884bf 0x17ec13ac1f108fe 0x9ee293851f09d2 0x23412b824705e5) (w 0x137c2b1827484af 0x15ec13d834f04ae 0x84218812504be 0x4c100839b0786)))) (q (q (q (w 0xeec1e0826704d6 0x12e212bc3a7000a 0x404072427581a2 0x46c08781cd07f6) (w 0x12141e183bd07fe 0x46e0d08275037a 0xf1c092847d03dd 0xfa41e1824d07fe)) (q (w 0x540078076839b 0x1ec112400f842a 0x15e40de83b7036e 0x51401c4015837e) (w 0x424072813702d2 0x9b400a83bd07fe 0xe74102805b001e 0x114c23684690736))) (q (q (w 0x15e40de82390c62 0x148a007c57b037e 0x3c21384790336 0x734256847f0c26) (w 0xb4c168811b0af6 0x4bc1a6834f0ae6 0x16c42f6851f0ac6 0x1454304808d09d2)) (q (w 0x8bc12082f30a32 0x11542bb863104ae 0x114c1d3858f0542 0x8412f400f8b16) (w 0xf0413580130736 0x13741784015800a 0x14542f6812f0ae6 0x40c00a822f05e6))))))) (q (q (q (q (q (q (w 0x11542bb863108a6 0xb1406085750162 0x43c0ea80e4802b 0xe7412085c70916) (w 0x17241dd83bd08d2 0x163c00a800f0792 0x3e150863108a6 0xf240de84850b15)) (q (w 0x6841dd82750786 0x4bc1798573045e 0x16c42f9808d0bf6 0xd3c293851d0a3e) (w 0x11542bb8631017a 0x66c29240158ae2 0x162c23f842708f2 0xf0c1e683c907ee))) (q (q (w 0xbcc2b9822f0776 0x17cc04685fb025e 0x3341a7851d0a3e 0xa342b880150af6) (w 0x114c00782710b1e 0xa8422a85770c62 0x3e22985810832 0x74c291844d08f1)) (q (w 0x6d424380e10686 0x43c049830b00ae 0x88c01080090a0e 0x9ac00981ff0402) (w 0xeec08e800504ce 0xc1a00ac23d0782 0x7b426586130652 0x3341a7852709d2)))) (q (q (q (w 0x11e40bf81990af6 0x15c4102858b024e 0xa3414283c907ee 0x54138825903d6) (w 0x8f41dd83c1023a 0x3c2be863108a6 0x15fc2c38153092a 0x125422985810832)) (q (w 0xb1c006820c801f 0xfac23f40158592 0x59a010c42908c2 0x41202bc205079e) (w 0x56c29f405b8542 0x147c22f852080ef 0x1de2a980768127 0x1dc2f9861f098d))) (q (q (w 0x1432060c2a10852 0x1dc13e861f06f2 0xa841f484290182 0x8bc1b785348183) (w 0x41615d855681c3 0x14842fd85990041 0x16ea08dc34b0a3e 0x15430e82c70072)) (q (w 0x1cc18380570536 0x96a0a2c23d0656 0x15402341538472 0x8f40398307008f) (w 0xc1c14d83f482b7 0x162a0b4c23d00e6 0x1184214815d0656 0x10020ccc38907ee))))) (q (q (q (q (w 0x3920e6c38907a6 0x4ac27241d383ba 0x74a0eac1f903ea 0x13442c541d383c2) (w 0x36606c81d483bb 0x65c0e983b901c9 0x11820cbc0d9033a 0xfb41f7847f0c46)) (q (w 0xd3208dc4290236 0x136c2ad85d10176 0xa6c018846a83ab 0x51410784ef04de) (w 0x78611e858709e6 0x5ae05880c502d5 0x18b406c857103c2 0x16c232857d02fe))) (q (q (w 0x17cc046861f0b32 0x149c28e85210b62 0x46c2c583e3074e 0x116c2bb81d50ae6) (w 0x125416a85850b1e 0x15fc2c3800f0b12 0x99c107832a83ab 0x16c2be823d02b6)) (q (w 0x11842a985f3011a 0x7541a5827107de 0x162c1f1858f074e 0x162416a85850236) (w 0x7562bf8587001e 0x614097840502e1 0x17cc293830900c6 0x1ac057412f8a3a)))) (q (q (q (w 0x83c13781e18062 0x51611e84f3028a 0x15d419781e30919 0xb140cb8571018a) (w 0x15f40978573028a 0x16c42f9808d00b6 0x161c2c485270a3a 0xe9c2bf800f05aa)) (q (w 0x116c2bb858507c6 0x51621384950b1e 0xb120f5c2a103ad 0x15c405d8573032e) (w 0x5141a6834b04f2 0x46c2c581d5084e 0xb542c385890b0a 0xfea0a2c57f001e))) (q (q (w 0x9c41c485c903ba 0x154c2b1834b08c2 0xdbc16141978a3a 0x8f41dd80df06d6) (w 0x15f41e1811502ae 0xe9c060847f0906 0x3cc28f85fb07d2 0x14842cc846508c2)) (q (w 0x49c31740df8b0e 0xdc420340f38656 0x3cc2be82a100b6 0x172413f8285040a) (w 0x11841c480df0b16 0x17cc1d385210b32 0x161c0cb861f011a 0xbc430c80e281bf)))))) (q (q (q (q (q (w 0x2ec2b980bf0af6 0x3ce058857d047a 0xd341a5827103d6 0x37e2c3819701be) (w 0xbca08ac22f0a69 0xe9c150805b01c2 0x13ca070c08d0be6 0x8f4195828501e6)) (q (w 0x16c42f980e10afa 0xf242c385270a3a 0x7941a9857481e7 0x17241ff8101023e) (w 0x3cc1a6834b04e2 0x162c1e4862f0916 0x51406f84270852 0x3c16a85870b12))) (q (q (w 0x179406c40df8afe 0x5b410d81c481e7 0x116c20484e10aee 0x16041d483c50562) (w 0x11fc2308465040a 0x9c413f828507ca 0x24c30f85fb0b32 0xfa428e851f0a42)) (q (w 0x2c422541018852 0xf7414a81fc823f 0x15a42cc84610712 0x10a405d8573023e) (w 0x1da08fc5870b16 0x47c2be82a103ae 0x4041a6834b04e2 0x15042c1858b0852)))) (q (q (q (w 0x1ec00f41018b0e 0x15d403580ab00fa 0x4cc08881d301a2 0xfec200823f07ae) (w 0x67c182401f89e6 0x1f600f82850656 0xa6c150857d02d6 0x15cc06c857109de)) (q (w 0x136c1c4817f0c5a 0x149c2d8846108ca 0x14842cc861f0be6 0xf942c0845b0aee) (w 0x119a06cc5830a3a 0x12640b686010436 0xeb41188233081a 0xb24179800d00ce))) (q (q (w 0x1232033c2a1058e 0xe4c1ca832b03a6 0x1f414d817c8223 0x15dc0bf862d0222) (w 0x4cc2e5411188b6 0x4940f8857b003e 0x7e1fd840107ae 0xa6c08fc3af0819)) (q (w 0x67409d807d034e 0x15ec0e881d30af2 0xcac24681bd03da 0x119c1c4801f050a) (w 0x160422d85770222 0x74a00fc58307ca 0x18b40fa807d8206 0x734233411182fe))))) (q (q (q (q (w 0x15d2088c0b10222 0x33424680cb8196 0xa142b8832b018a 0x15f400f8111051a) (w 0x10ac097857300ce 0x116c2bb80d9084e 0x187c2cc83e50b02 0x16c425585f3011a)) (q (w 0x149c28e852109d2 0xbc200fc5410b06 0x9c42b982c500fa 0xd341a580b10192) (w 0x37c2a08101003e 0xb5424a85890b0e 0xe3a007c57f001e 0x198c210401f8006))) (q (q (w 0x83c00f40678b2a 0x7c203ec3890b36 0xe5c01440c58c5a 0x326179850b0536) (w 0xe4004824104d5 0xe4143826d0422 0x9ac14082a4819b 0x33611e8039019a)) (q (w 0x81c0bf80e70709 0x18c21c82cb092e 0xf7206fc57305da 0x39e10282850736) (w 0x11c423b843b0a45 0x10ec07e83d88203 0x11dc1fd840107ba 0xa2088c3910056)))) (q (q (q (w 0x12ea097c62f056e 0x814012812f06d2 0xe6c015827f053a 0x4fa097c43708e2) (w 0xeac26281ad0382 0xcc17c80010762 0xce2df808700d2 0x176a09fc0750aed)) (q (w 0x21c2ca80330096 0x198c2bb40338b7a 0xd9c1c981728097 0x15e43278576828b) (w 0x55e05785bf00d6 0xa9411782f30af9 0xa6c20b81530776 0x14a20b5c0290006))) (q (q (w 0x5ac321860904e2 0x114416a84570006 0x115c2c785810832 0x7cc0b2807882d7) (w 0x5fc0c2857304ea 0x8a411580e508ce 0xfec099812d0712 0xedc0ab4079843e)) (q (w 0x4b611e857d0062 0x1e409280c50af5 0x167c03d812d043e 0x99c117823d0afa) (w 0x5ac142857704da 0x115c2c4858b0b1e 0x149c2d884e908b2 0x14842cc851d011a)))))))) (q (q (q (q (q (q (w 0x125422882d5069a 0xb2a062c57f001e 0x17cc062820700d6 0xb542bb834d0a3a) (w 0x3c24a845908a2 0x12040a140c58afe 0x115c228858f018a 0x10642bf800f092a)) (q (w 0x3c24a84570b02 0xeec1298646818b 0xc20884170912 0x1e4316412d8052) (w 0x14842d8859908ce 0xe241a6857d0a4e 0x99c1fd8143047a 0xf2409681f7050a))) (q (q (w 0xb5422c857708ae 0x52203cc4510b12 0x1062096c1bd03a2 0x115c2c0806f00f2) (w 0x15fc0078495018a 0x17cc046805a801f 0xd3a02dc34d0a3a 0x147c2b18079874a)) (q (w 0x1464304808d09d2 0x47427b40c585e6 0xdf41e083bb02ee 0x147a099c49306f6) (w 0xbda0a1c51d063e 0x9cc01d801d0936 0x9a40188143069e 0x11d423b84270266)))) (q (q (q (w 0xb441698019032a 0xb5c2b980c5045e 0xdbc02d82cf05aa 0xd242be82a1074e) (w 0x148403c40198926 0x14242f684e90bf6 0x5bc1a7401d8a1e 0x12d42c886090a3a)) (q (w 0x81c1348031015e 0x15dc035801d059a 0x15cc062822f0032 0x16c16782d505ae) (w 0x15f4150849306de 0xea00cc3a70692 0x89c017401d810a 0x9c416782d5069e))) (q (q (w 0x163c1f1801900b6 0xd242be84930afe 0x161400785870b16 0xb5408d4019874e) (w 0x642a040798b12 0x15ec1e585748033 0x2fc05a85730ae2 0x6405880bb017a)) (q (w 0x162c2bf858500f2 0x131409e40198b0e 0x1ac2178001081a 0xf0c23f800d06ee) (w 0x3842fd82c70592 0x147428f85f30c3e 0x16c0418085010e 0xe9c15085db069a))))) (q (q (q (q (w 0x11dc2238522801b 0x124c1c8802b0c92 0x11d432d853c80f3 0x4741e1847f084e) (w 0xbcc11783c10776 0x147428f808d0bf6 0x21412385028237 0x2b4179806900ca)) (q (w 0x1962c8808d015e 0xfa426f85630145 0xbdc04180348147 0xd6046806505e6) (w 0xdac08d834f0146 0xb4416b857300f2 0xe9c00682cf05a6 0x15f42c585870542))) (q (q (w 0x46a032c4930692 0x9c41a7802f06d6 0xb5c271857300ca 0x15fc1d3800d059e) (w 0x161c150858b0926 0x6400783490afa 0x160411d82c6801b 0x14741f285430be6)) (q (w 0xbe2c182a1069a 0x12a424983910391 0xb3c032c2d70ae6 0x342c1836d005e) (w 0x15f42c384930afe 0x3600c800f0692 0x187c17983ad080d 0x10a403b80c1011a)))) (q (q (q (w 0x15fc006858905aa 0x15f42c382a10b16 0x3600c800f0692 0x38c05a849d0151) (w 0x6400683d3017e 0x98c064400d8afe 0x2342c783df045e 0xd242be834d0a3a)) (q (w 0x31414d80288033 0xf7c0e4822f072e 0x163c2c2858b06ce 0x6416782d70ae6) (w 0x15041a4857d0926 0x163c04683448033 0xd3428e8541005f 0xd242be801905aa))) (q (q (w 0x7e0a2801e8033 0x11cc2bc81470a45 0x18421385950842 0xbac1e1857308fe) (w 0xa141cd810107f6 0x17ec29385b10052 0x5d42b940778a3e 0x1ac03085790aee)) (q (w 0x176c164808700ba 0x14742f980770536 0x12fa03cc58b069a 0xec2bc81b50492) (w 0x1ec04280870836 0xa6c17982f70236 0x147c03b808d0bf6 0x7201dc3a70a3a)))))) (q (q (q (q (w 0x7617982f7048e 0x10e420981530409 0xd426f823508ea 0xc14d83ff024a) (w 0x9c4080839b0052 0xb5c2b9803b069e 0x1e416782d305a2 0x15da01ac58b074e)) (q (w 0x37c030843900ce 0x11fa01dc57305da 0x4941e18235026a 0x39c13f865f07f6) (w 0xea033c58b05c6 0x14e403382ed056a 0x149c18485b109d2 0x147c2fd851d0be6))) (q (q (w 0xf942c08543069a 0x3400c80350b06 0x3c24983490afa 0x9fc073403b8afe) (w 0xec20780678222 0xd42c183e50b02 0xd242be800d0032 0xee2bf800f0926)) (q (w 0x11c42c0843900cd 0x160c249854307ca 0x124c01a803b059e 0x3400c83490afa) (w 0x41a01ac57f001e 0x1a400d81130376 0x165417c81ad0352 0x5342bc85bf010e)))) (q (w 0x108409c810b0aee 0xa41428093084e 0x12ac2d8829b0546 0x7c2c083a70a4e) (w 0x6e1a6851d011a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(1,133606569500872),(2,1035949974046195912),(6,138554707279964),(7,15034204252),(9,122059750981767),(10,12619041175976855355464),(11,9076843046387410452648),(12,76171292834327973474304032),(13,2743322453927673847394411967902130195307061280),(14,856686547114313721216963846216),(15,856728865089592566465595932763),(16,940948073496163801277559177304),(17,8634076145474074149062),(18,1139547611231781084),(19,122059750596747),(20,133606435078344),(21,1121530463808970968),(22,139102919434394),(23,1022614643927039395931238400091),(25,2329652158739366318162103095665631652648234476678471221265),(26,1135044010328162336),(28,9799082127),(34,13872496536165005320217),(35,999919527961165979),(36,103367068746209966869274651),(37,133602675736630),(39,120960977617035),(40,1013409982522007609),(41,9664471073),(43,76473708765686172443377864),(45,284758249333429941684174258208),(47,29319845722911877269700633),(50,616566985683683901095598104665),(55,16577880304),(56,139100905234459),(57,129207382008018),(58,157233854021658),(62,856728865089565542660352737371),(64,1121523315976634537),(68,9335115453619940073563),(69,8191345281055679815827),(70,3383643),(74,15101165768),(76,1067476821644869837),(77,8302034748848565960864),(78,157232310468633),(84,103365904965665),(89,2066283061724913516558),(97,16711999710),(99,76171255940846431783076059),(101,139100905013276),(102,8966176087795762872465),(104,869298094524833945),(108,480520743938083738306015023423278591778904),(112,1022611621169732404063180120152),(113,132502694666273),(115,9298280541963685626060),(116,1098981119925919835),(118,5132051341429269262906973305397336),(120,8301904116416187883611),(121,1139516820140794001),(123,74962477695182193261347014),(127,139104127639782),(128,616568497468228793135233958096),(129,1085481872358973600),(130,129207314882773),(138,1090000867968204875),(139,224306009833544),(143,13651108587331591225387),(147,134705946779861),(148,105562780868657),(150,96723400472954777134637088),(151,76473745677193117827793105),(159,157242376847386),(168,1094477525801844870),(169,132506923581645),(170,61479310120983581885907989535096668232),(172,931043344219167655751412547668),(173,1058467972988494032),(174,1062970466459623539),(176,1139514622124433576),(179,9335169527061367455956),(180,846837433738272188738734587936),(190,188022394601527),(192,100065759207481),(196,68009198521665466613252125),(198,9335174032859749343413),(200,475423985674927456773720129558),(201,8671005666267742503112),(204,7626782768499973240515383475986520),(210,76473745677188718371995861),(213,1090000317541212365),(215,16309346526),(216,1711502561259790428),(221,218254266155014),(225,623968932518969086856013414432),(228,75264709114057053536190617),(229,16107921611),(235,124829782166378495464898642),(236,16712098014),(240,157239759790112),(242,139100905865373),(243,9335110942323731308635),(245,124829782166391139915751512),(251,132506990485703),(253,157240564908046),(260,1099008057960800347),(261,1490967),(282,11807037705196421906464),(289,16309297352),(295,222656742391880),(302,76171477315286115515269330),(314,708160040078838441264953090080),(321,15101231313),(324,1558314196654506013),(325,11806929605611494514801),(327,9335137998015416770772),(328,1013431975707648145),(329,626471413245769999226992558168),(331,16712073441),(338,1094503916765806792),(340,1107986674544197686),(345,557121682292761392687662981149),(350,916150893226821016894237917266),(354,12885696545),(362,16643792985),(364,1589837196700745816),(366,3514711),(367,42041866005991375676096305720507080904),(368,931039717331005828323848421448),(376,1085473625686147225),(382,5111781311830805532668081095794900),(383,15503966262),(388,3547447),(403,3187043),(406,9187586561224451104966),(408,309521584070549411513952895005),(409,136903761952921),(413,76473745677188718103535773),(414,1139540461519331355),(418,7018337719605644813064248465522779),(426,710650428004830577800832614425),(428,4564017578460587901919728887357469),(430,8523409194026567409721),(442,3187015),(453,2015451),(464,76473745677191467822153941),(465,1441257437901750304),(474,73753441181594520896553131),(485,9187347831406906777745),(493,139104060383445),(494,9298244509318241714380),(499,3350835),(508,1288131754116513814),(522,102266125508751),(524,1917031),(529,9298244509318174605513),(537,9076838516946374041750),(538,1139547611365736648),(544,1558295504352788539),(551,544980636566429710),(584,9335151509363248922781),(587,1121530463204991160),(592,1085495067505336465),(593,16309272759),(594,3449143),(595,1108012517094400166),(596,1884267),(597,3547451),(600,36574286084320138514333728),(601,1288079524898275357),(606,869298094524833815),(608,76171514204273961841959128),(609,1108019665060642899),(612,396355252263264270),(614,999919527759814798),(617,1950094376806318112),(618,74660024343358064615374873),(619,3416379),(620,15503966391),(624,7626485627525516440342995218825288),(627,626472924587570513300036092061),(628,3547457),(629,986374640459923590),(630,123709622419609),(631,916179000751676697058201976889),(632,1139516820946133015),(633,846837433258643325425193517088),(634,9298276039463637147858),(636,76473524293741835720483018),(638,1139543212648243401),(639,93700716980025128611160086),(643,8929224051753676865738),(645,1094503917638443206),(648,76473708765689470978261197),(649,3394610777814538125334),(651,9076892561791169773625),(653,76171514204268463277113545),(661,7505118026275668675336638460485714),(662,1139547611365474472),(664,1843413),(669,9335151471971598573659),(672,1966314),(673,16712024297),(674,3416435),(675,3449203),(711,1966310),(712,3383583),(714,1288079525166710806),(715,94017909022854),(716,3449209),(728,3547423),(732,871606505891877942068047708192),(735,1288079525166710798),(737,1288082823433101326),(739,139104596893867),(740,1139543212648366288),(741,869296444452176025),(743,122059079401553),(744,3514721),(749,29319845736440270149648410),(751,139103322218696),(753,1139531664957218976),(758,3449175),(759,396361849333006350),(760,999913479774462096),(761,3383639),(765,3416445),(766,128105185640615),(768,213310893555784),(770,1094504467595583658),(771,2015457),(772,3416411),(773,2842967),(774,999913479774273670),(776,396355252263239694),(777,138548934615101),(779,132505715417264),(782,1080987070167130256),(783,3383667),(786,136904298930380),(788,102816283836477),(790,105565331071033),(791,1139544862318485724),(792,16712130787),(793,139102986403957),(797,132506722107441),(798,1693488158186602552),(803,121510196510920),(804,76171514222288910174322900),(806,132506252296390),(811,1058467972921295046),(813,1121531563521802409),(816,3579064711052024610838),(822,103366039650362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s225027,get4 s225027 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s225027 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15e42bb851708cd 0x21c02e806b06e6 0x6c2ed82c9058e 0x2342f9801f0b02) (w 0xd3429085990a3a 0x5fc0e782748037 0x15dc03581710322 0x1fc2bc8575029a)) (q (w 0x108200fc139010e 0x13fa01dc1b50362 0xec00f857300c2 0xee03d80870af2) (w 0xdc0a680330af1 0x6ec21384af0842 0xeac2bb806908fe 0x1d405680ab0466))) (q (q (w 0xa6c151803b05f2 0x12ac18485b10806 0x17ec28e808d0a4e 0x18a2019c34d0a3e) (w 0x15e42bb8485029a 0x1ec043806b0756 0xcc2ed82c905e6 0x2342fd801b0b06)) (q (w 0xd3428e851f0be6 0x6401a858905aa 0x15f42c584930afe 0x66006800f0692) (w 0x163a00dc3450b1d 0x6a019c29b09ea 0x121200dc5090c12 0x63c25e81bd07da)))) (q (q (q (w 0x6c164806b0aee 0x14742b1834b0066 0x2ec2b9858b005e 0x2d42ba80bf0af6) (w 0x4ac2e5401b8b0a 0x2c405481f50262 0x2f42b880bb0ae6 0x1502017c0bf0af6)) (q (w 0xbc0ef80e30036 0x15ec2ba83cb05aa 0x2fc05a85730ae2 0x6405880bb017a) (w 0xd242be857f001a 0xf8c02d400d801e 0x14ac1cb84708033 0x6dc19d8109040a))) (q (q (w 0x5542bc8575048a 0x1ec038808700fe 0x187c17b858f07c6 0x11742c2847b011a) (w 0xf8c0aa401b874e 0x9cc00e85150a8e 0xb4400d851d069e 0xe9c00c82cf05a6)) (q (w 0x11742c282a108f6 0x6c16a80188037 0x662c28541074e 0x6e1a680e10a39) (w 0x187c17982bd0229 0x761d38587011a 0x8d40a9843508e9 0xe441cd812506d6))))) (q (q (q (q (w 0xd3c13885c907fe 0xfa400e84df0a3a 0xb5c2b982d50792 0xa841e4801b059e) (w 0x4e4206401b8b0e 0x15e417981b5075a 0x1c4043808d0c3e 0xd342ed851d00f6)) (q (w 0xb3c03282d4803b 0x6c2c1836d003a 0x124c2c382a10032 0xbca00cc3490afa) (w 0x107414d85db0092 0xe9c2c783e306ce 0xd3428e808d0be6 0x762c284370037))) (q (q (w 0x163c213807d08c1 0x147404685850036 0x16241a685210b32 0xd2400c857d003a) (w 0xe8419f401b8926 0xefc30281e50472 0xf442e3848b004a 0x11d432d819b01ca)) (q (w 0xb5416b84370ae6 0xd24249801b059e 0x15fc007800d0032 0xab4014401b8a82) (w 0x5e427e83db029e 0x15cc02e819508ea 0x1d404e80ab0aee 0x15f421b848b00e2)))) (q (q (q (w 0x79419f401d8792 0x1184213862f0916 0xa142e48389073e 0xce1e481ff0402) (w 0xeec27c82df0c8d 0xcf414d82f5045e 0x742c480330052 0x14842d8808d0b32)) (q (w 0x15f41a685270a3a 0x15fc00c801b0792 0x3c2498349001a 0x49426f82348067) (w 0x15cc1ff84750b22 0xb5c0978437003a 0xf2401982cf05aa 0x3400c83490926))) (q (q (w 0x7600d857f001e 0x18402f85950095 0x130c16440338272 0xccc2b980610066) (w 0x11c424b829302fe 0x150c2d885f30b02 0xd34293851d07ca 0x11c2019c4370b06)) (q (w 0x10dc01982cf0a86 0x18427f83f88067 0x5340d68578806b 0x1d417c85770762) (w 0x4e401a8573003e 0x1c4043866c803f 0x5fc31e403580f6 0x17414d81790842)))))) (q (q (q (q (q (w 0x1d405582f70aee 0x2342cc801f006a 0x14842d883090956 0xb541a685270a3a) (w 0x742c180330b12 0x124c2bf80190036 0x3400783490afa 0x2d4065802e801f)) (q (w 0x15fc006800f017e 0xc426683dc801b 0xd24330861104e2 0xc410385ce801f) (w 0x174405782cb06a2 0x154c2ad85b10be6 0x86c00740198aba 0x6427084610712))) (q (q (w 0x9ba007c3e90692 0x187400480390426 0x141c1b58055011e 0x1cc11e80c7060e) (w 0x662a0834902b6 0x15d4189857d061a 0x162c2bf800d063a 0x16c42f981688037)) (q (w 0x15fc1a885270a3a 0x34186815b04e2 0xf34087401d8692 0xac1b583bb0782) (w 0x49c082801d05aa 0xc1c1028091011e 0x56c11e827f050a 0xd2418e8575061a)))) (q (q (q (w 0x15fc00683130afa 0xae1a480c2803f 0xd44230821d09c1 0xc12017c51d0aa6) (w 0x84c14d804f09d6 0x11941c4837f09de 0xc12019c34908c2 0x2b4004807b054e)) (q (w 0xe4c0188011040a 0xd241bf826d070e 0x2414d808a8023 0x441038213058e) (w 0x9c4279823f046e 0xcc2ad85d106a2 0xd2418e8575061a 0x17cc2c883130afa))) (q (q (w 0xdbc214802f0c3e 0x3418c831b07d2 0x82c00740098afe 0x1624214800908b6) (w 0xc6c18c836f0056 0x15fc00683130afa 0x6c2c5801f06da 0x7c2c184a90b0e)) (q (w 0x5a004c01b0b16 0x204229839109b2 0xb3c16a800f8952 0x7c2c1836d0012) (w 0xc4c2be83490036 0x262c5857f001a 0x22008c2ab0115 0xc4c2be8349035e))))) (q (q (q (q (w 0x5e006857f0b16 0x160400dc01d0831 0x162c189857d002e 0x15f200bc00d0afe) (w 0x15fc2c583130056 0xa14152401f801a 0xf942c1815b04fe 0xb5400f85810b1e)) (q (w 0x15f41a48009002e 0xc342bf858b0626 0x52c01a4009801a 0x16fc2e185790aee) (w 0x3d41c24017815a 0x16406780a6803f 0x5c056857300e2 0x90408740178062))) (q (q (w 0x79c04483bb077a 0xce2c7802b8792 0x11bc29d403586d6 0x134c2a540378732) (w 0x3ac2bd84070302 0x6f40f281e3084e 0xd8c1d9848f0412 0xccc01b837f070a)) (q (w 0x114c18a8575061a 0x39407c8384806f 0x8142228397045a 0x79c01b833b09ce) (w 0xc542ba830d08a6 0x147404684408077 0x109c2a984608093 0x3ec00a853b0be6)))) (q (q (q (w 0xe1c1bf83750712 0x59c10b83b30c02 0xc3c188830d00ae 0x16241b785870542) (w 0x7bc1f884608097 0x152c2a284e90aaa 0x6f40f184070af6 0xd8c1d9848f02ba)) (q (w 0xc34025820101ee 0x15fc00683150aea 0x242be85870542 0x4f2025c5890b0a) (w 0x61c0c1804d010e 0x14842dc82fb081a 0x17b427486090a8a 0xd9400a850f0a12))) (q (q (w 0x18041f3832706ea 0x12a026c2a1022e 0xa8413382390076 0x3400485870afa) (w 0x9dc1a8404f8afe 0x15e42bd8049009a 0xc3424680e903c6 0xc542ba830f0622)) (q (w 0xe9c150857f001a 0xb641a840498012 0x39202cc277071a 0x78c068819d02c6) (w 0x15cc02c804d0af6 0x79c024842709aa 0x8e401d8589009e 0xc440048267045e))))))) (q (q (q (q (q (q (w 0x3418a8575061e 0x15f42c382a10afe 0xee2c2836f074e 0x79c0448415077d) (w 0xafc0fd80a48093 0x814021803f034a 0xc402483cf0532 0xc542ba830d04de)) (q (w 0xcec102403f8afe 0x85c01f8251006e 0x11ec22e845302aa 0x15d418783110012) (w 0xe9c2bf800d062a 0x7ec00b403786de 0x5200bc0310072 0x12a00ac60106ea))) (q (q (w 0x13c4137862d08b6 0xc3402b861d002e 0xb2400483150aea 0xe34233817f042e) (w 0xc3c1b785f3002a 0x16242c2800d0622 0x16c428e861f006e 0x161c2be82a10a4e)) (q (w 0x9c41a885210b32 0xe8a00bc57f0076 0x123401bc1bd03c6 0x5542308039884e) (w 0xd4413b83ef07e6 0x13a42a285210aa6 0x143c28485ed0be6 0xc3400b8207058e)))) (q (q (q (w 0x15d4187831108f6 0xa842bf800d062a 0x241d3857d0b0e 0x152200bc58506de) (w 0xee0aa801505ba 0x4e429d84270815 0x6540bd817901d6 0x18403585730aee)) (q (w 0x17cc30f82c900ba 0xec13b83510a3a 0xc3c188847b08ba 0xee1b783a70542) (w 0x109c0bf84330a75 0x86c02c857708ce 0xb1c00a805d00d6 0x14842f985990592))) (q (q (w 0xdbc18783110a3a 0x101c1f98038807f 0x14241b284e90a8a 0x180400a83270a1e) (w 0x162401f835104ee 0x161400b84930076 0x15d41878311061a 0xa842bf800d062a)) (q (w 0x241d3857d0b0e 0x49401b401786de 0xe542a583fd09d2 0x123c21381e5080e) (w 0xac1e4862f06c6 0xc542ba830d002e 0x161c150857f001a 0x2401a80090afa))))) (q (q (q (q (w 0x5e2be857f001a 0x484072818d01dd 0x9c420083fb01ea 0xb1c2f6852106a2) (w 0xdfc1c082070426 0x144201ac4530722 0xe5431d40398406 0x109c246853b006e)) (q (w 0x143c2f984e9005e 0xe40118207058e 0xfa418a8575061a 0xdbc2a080350b12) (w 0xdb40068311061e 0x161c2be82a1002e 0x124201dc57f0012 0xe1c1bf80eb07ee))) (q (q (w 0x109c278862d08b6 0x86c233846102fe 0xb241638015040e 0x147429085f30b32) (w 0x16241b7827106a2 0xf5c0724043806a 0x14ec102848f0892 0xc341ca839303ca)) (q (w 0x392024c3150aea 0x484102853b0892 0xfec1c0820f01ea 0xe4024837f0802) (w 0xd4021803b0926 0xc44004830d0a82 0x3418a8575061e 0x15f42c382a10afe)))) (q (q (q (w 0x160c254801706da 0x68c23b4017802e 0x14ea01dc4530732 0x1502021c1e70a5a) (w 0x10c1b681c90722 0x15fc00684530076 0x15fc01980088077 0x16041b58419001a)) (q (w 0xb5416b85730076 0x15fc2be8017059e 0x114c0d240178012 0x7428382cf05aa) (w 0x34186857f047a 0x7600480170692 0x5a019c20f0659 0x6a42bc403b8716))) (q (q (w 0x101424681bd025a 0xf84125802f084e 0x135c26f851d06a2 0xdbc2bf84b50b22) (w 0x161c14f801d0b06 0xc3414d830500f6 0x2400b8349001a 0xec229858908b6)) (q (w 0xec22d857700ea 0xc3414d830500f6 0x10e00b8349001a 0x9b2025c5f302f9) (w 0x1362bb834903c2 0x15e409d811f034d 0x13e2bb81bd025a 0xdd4213853305c1)))))) (q (q (q (q (q (w 0x1b410c820d091a 0x17b416482c7009e 0x12d425b84d70a8a 0x14742a98351009a) (w 0x15041f4804b09be 0x114c22d85890aee 0x34186857f0076 0x160c1b78009002e)) (q (w 0xee0218587003a 0x109c24684d9009d 0xe410282b1005e 0xf8412580350b12) (w 0x151429083510a82 0x17b42f984e90956 0x83c163850f0a12 0xc342bf803b040e))) (q (q (w 0x2400b8349001a 0x742c1836d06de 0x18ca01dc0430b0e 0xdfc22d80d9009e) (w 0xd414285890332 0x16641638541040e 0x13a425585f30c3e 0xd44293851d0a42)) (q (w 0xc342bf803b04e2 0x2400b8349001a 0x161c00e858306da 0x30c16a401d8086) (w 0x5c1a4857f003a 0x8f407f83ba803b 0x741b58009002e 0x5e00e85810832)))) (q (q (q (w 0x129c0af85fd06fd 0xa4212841d041e 0xcc001401d86ce 0xd42001c367004a) (w 0x14842a9815907de 0x93c2f685f30a9e 0xa142e44015802a 0x104c0f28029073e)) (q (w 0xac1e4862f091e 0xa618a8575061a 0xfc1a882770029 0x74001829b0b12) (w 0x100c23d830d06de 0x16140f3830f0622 0x3400480170052 0x15f4014858f0afe))) (q (q (w 0x15fc0068009002e 0x2400b802900de 0xe2bf800d0afa 0x2ac03a805d0551) (w 0x14ec03880f501fa 0x7a00ac30d091a 0x10fc10280e5041e 0x10041eb8015087a)) (q (w 0x4fa00ac04907f6 0x123429d807101d6 0x9841028385087a 0x1241868015050a) (w 0x10dc0178588802b 0x49401b848d084e 0x14741a882710802 0x12400a859109be))))) (q (q (q (q (w 0xdbc2a083e901da 0xc440048017061a 0x3418a8575061e 0x160c24a84a90afe) (w 0x12a200ac57d0006 0xc2c1801508ae 0x196c29d4003802e 0x15f416782d5086e)) (q (w 0xc0068009002e 0x114416a40158afe 0x5c2bf8003002a 0xb402383008007) (w 0xe2a00ac349046e 0xe2c001401d88ae 0xa00fc01708ae 0xe00f85810036))) (q (q (w 0x6840b0812303d1 0x15cc24681e50336 0x10dc012865b08ea 0xb3c16a82d708a2) (w 0x15fc00480170006 0x1502001c00d061a 0xd24186800982b6 0x15fc00683130afa)) (q (w 0x40c0ef80e4802f 0x5c16282f103b6 0x15cc18e85750162 0x342c580030176) (w 0xa3400c40178afe 0xc3405e8571002e 0x15d4189857d0006 0x15fc006858b063a)))) (q (q (q (w 0xc4c00e857c802f 0x162c00b857f001a 0x15c406684188033 0x15d40088003017a) (w 0xd2400b830d063a 0x342c583130afa 0x4600c85810afe 0xb1a00bc5e301e5)) (q (w 0x5c2bd40198542 0x2ec2b980b1017e 0x3418680030022 0xc2bf80530afe) (w 0x15dc1b980448007 0x161c12e84a30b02 0x1664179829b0542 0x184425a84b70c12))) (q (q (w 0xc1a38531015e 0x82006c0610b12 0xd1c0f585530ac6 0x161400185310506) (w 0x161c285858e8023 0x2e42bd84a10022 0x99c018822f001a 0x15cc2be802304da)) (q (w 0xc9411482210b12 0x25431284ed061a 0xd84148835f059e 0x162c2988283068e) (w 0x12c2008c00301aa 0x88417740178852 0x14c4141834704da 0x150c1fd401b8006)))))))) (q (q (q (q (q (q (w 0x8e412a801b0a82 0x9ac1368221012a 0xc2988283068e 0x18415085ee8037) (w 0x163a010c2cf003f 0x18428580af06aa 0x8a411085890046 0x161c12181ff05ca)) (q (w 0x15f400d80310042 0xc2988283068e 0x1842010c573059e 0x8dc1338061040e) (w 0x9616783470c4a 0x49411b86170129 0xa2c0f883070b0a 0x15742bc84e90122))) (q (q (w 0x10a400b8465037e 0xb3c01285890316 0x35c2bd80b106b6 0xa0c1af80d30ae6) (w 0x150200bc3470a62 0x56c0ff822907ba 0xc400b85870486 0x34c2bd80210036)) (q (w 0xd6c1af80b101ae 0xc2988283068e 0xc3400640178b16 0x13b42b982cf0afa) (w 0xc419280230c4a 0x884133822f04da 0x5c19b809506c2 0xc2988283068e)))) (q (q (q (w 0xd842768573016e 0x15c42988283068e 0xc00b83370022 0xbcc30582cc8037) (w 0xedc0a881b88053 0x163c1ee83fb0482 0x15e401482a10b0e 0x88c10880610a26)) (q (w 0x9b41178207041e 0x14c4141834704d6 0xa62b98003012a 0x163c11782070c99) (w 0x17b428d82f3059a 0x12d425b85890c12 0x18415080af089e 0x15c400185310806))) (q (q (w 0x502015c0310afa 0x131405981ed038e 0x128c00085770302 0xbcc17c82a3010a) (w 0x1834117800b0a26 0x14c4141834704ce 0x12d430485870006 0x184057859109be)) (q (w 0x18c408040018ae6 0x165c16d83c10b12 0x844308858f07ba 0x81c132820f0446) (w 0xac2c380610002 0x15ec2b980290062 0x35c04f80a101a6 0x15f400d80b106ae))))) (q (q (q (q (w 0xc3419b8325012a 0xc2988283002e 0x1502000c0110b16 0xa22005c26b0472) (w 0xa8400c85090c12 0xb3c1a0809b040e 0xa0c1a3836106be 0x162c2be80030a62)) (q (w 0x82008c0010aea 0x120c214858905d2 0x75c2bd85630c26 0xd1c16782a10312) (w 0xc5c00185310506 0x42ba858b0afa 0xeea00bc0110162 0x1624229864906f6))) (q (q (w 0x100c2c2854106b2 0x7fc00282670132 0x5c1ad834104a6 0x6241a385310506) (w 0x15f418b80110542 0x400185750b16 0x162409283308033 0x15ec00c84c107fe)) (q (w 0x94c00282a10312 0xd6c1a081ff0132 0xc5c00880b1002e 0x14c414183470afa) (w 0x100c00085750006 0x72c13340058b16 0x5e04a82210023 0x100c00181ab0a81)))) (q (q (q (w 0x14c41418347002e 0xf7200bc0050006 0x25411482210cae 0x662988283068e) (w 0x2c417480250ae5 0x9ac018832106be 0xc0a00dc347046e 0xf40038027055e)) (q (w 0x9ac00d82ef01b6 0xc8411b835f0026 0xd1c00b801903fe 0x100c00185310506) (w 0x83c0084007800a 0xd6c19080950b1e 0xd1c2988283000e 0x12a200bc003000a))) (q (q (w 0x8f400dc5830846 0x960e1857a8043 0x10041e080410b2d 0x9ac107822306d6) (w 0xd1c11e801304ce 0x6c20185310506 0xd6c1908095002e 0xd1c002800706c2)) (q (w 0x1600185310506 0x99c018822f0019 0x2c42b9802304da 0xb3c17282e70442) (w 0xd0418b835b06be 0x14c414183470afa 0x7fc00085750b16 0xc00285870486)))))) (q (q (q (q (q (w 0x88400c8010800f 0x7fc2988283068e 0xc00285870486 0x7642c3400d800e) (w 0x460018347000a 0x161c00382fd0b1d 0xa0c006835b000a 0x4400183470a62)) (q (w 0x40407340118a82 0x4e0ff84510736 0x3742b982db0991 0xf0c09280250162) (w 0x88c0fb80310802 0xd1c133826b040e 0x2c42c585310506 0x4400985890042))) (q (q (w 0x161c00382430002 0xd6c1868361000a 0xd1c2988283001a 0xc400f40018006) (w 0xd7c05885730016 0x14c414180010bbe 0x18941748003068e 0x16167800305ca)) (q (w 0x7a003c5df00ad 0x15cc167835f0162 0x884136803105ce 0xc2988283068e) (w 0x163c03182fe8017 0xbcc28a85ed0592 0xa84117800b061a 0xb9c110857304ce)))) (q (q (q (w 0x14c41418347000e 0x1416780030002 0x162be85410b0e 0xfec1c881930a85) (w 0xd1c172862507aa 0xc00085310506 0x2542ef8038800f 0x1e00380030002)) (q (w 0x7fc11084fd0045 0xd1c00280070017 0x400185310506 0x1e14b8002800b) (w 0x1464274835d03e1 0x83c133822f05e6 0xacc2bd81290b1e 0x1c2c482a101e2))) (q (q (w 0xc341b080b10afa 0xce42ba85870bbe 0x14c4141800506b6 0x16140008003068e) (w 0x160c1b6800e800f 0xd6c2ef839b051e 0xd1c2988283000a 0x3600380010006)) (q (w 0x10408c80f1026d 0xffc1b5826d077a 0xf241c9839f0446 0xd842c3857d051e) (w 0xa0c002835b0bbe 0xc00083470a62 0x1e0068589000e 0x160c011820f0951))))) (q (q (q (q (w 0x177c19a8007001b 0xa0c1a3800506b6 0x1600180010a62 0xc00284570c0d) (w 0x1541da40078b1e 0x6d4245810d012e 0x4b409c84270366 0x166426f817108c6)) (q (w 0x1ac25b8591094a 0x15dc2ba857d0966 0x1ac2898578801f 0x1442bb857d001e) (w 0xd84058860708b2 0xe241ad8339061a 0x16241a382830016 0x88c326822f0736))) (q (q (w 0x1c1218531051e 0x340008003000a 0xd1c002824303fe 0x1600185310506) (w 0x400283230011 0xc1a385310506 0x17c41c184a8800f 0x8a40ad858306da)) (q (w 0x185c110826d0082 0xd6c0038015012a 0x4002832306be 0xc1a385310506) (w 0xf9400e8580800f 0xc8c003815b0b06 0x14c41418001000a 0x3068e)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  intro h23 h55 h59 h61 h79 h87 h95 h97 h103 h107 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3963 u23 23) u79 79) u87 87)
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u43 := (R (R (R Z4023 u23 23) u87 87) u107 107)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have good : Claims4 f s225027 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1736 98),(R (R Z2910 u119 119) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z628,(R u103 Z2041 103),(R (R Z3199 u61 61) u64 64),Z628⟩,⟨(R u82 Z1009 82),(R Z2323 u125 125),Z3665,(R u82 Z1009 82)⟩,⟨Z1400,(R Z2642 u119 119),(R (R Z4028 u23 23) u87 87),Z1400⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1827 98),(R Z2961 u125 125),(R u65 Z232 65)⟩,⟨Z713,(R u43 Z2076 43),Z3327,Z713⟩,⟨(R u82 Z1115 82),Z2357,Z3760,(R u82 Z1115 82)⟩,⟨Z1439,(R Z2696 u114 114),Z1439,Z1439⟩⟩,⟨⟨Z387,(R u103 Z1894 103),Z3001,Z387⟩,⟨Z790,(R u98 Z2160 98),Z3521,Z790⟩,⟨(R Z1260 u17 17),Z2380,Z3829,(R Z1260 u17 17)⟩,⟨Z1507,(R (R Z2752 u119 119) u125 125),Z1507,Z1507⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R u103 Z1989 103),(R (R Z3092 u59 59) u64 64),(R u43 (R u15 Z519 15) 43)⟩,⟨(R u82 Z906 82),Z2262,Z3615,(R u82 Z906 82)⟩,⟨(R u82 Z1325 82),(R Z2486 u128 128),Z3868,(R u82 Z1325 82)⟩,⟨Z1541,(R u63 (R u55 Z2808 55) 63),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u43 Z1754 43),(R (R Z2934 u59 59) u61 61),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z650,(R u103 Z2045 103),(R (R Z3224 u125 125) u128 128),Z650⟩,⟨Z1058,(R Z2327 u125 125),Z3718,Z1058⟩,⟨Z1412,Z2647,(R (R Z4032 u23 23) u87 87),Z1412⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1839 98),Z2966,(R u65 Z239 65)⟩,⟨Z722,Z2100,Z3337,Z722⟩,⟨Z1202,Z2362,Z3765,Z1202⟩,⟨(R (R Z1470 u31 31) u61 61),(R u55 Z2701 55),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1911 34),Z3010,(R u1 Z417 1)⟩,⟨Z795,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3561,Z795⟩,⟨Z1271,(R u127 (R u103 Z2422 103) 127),Z3840,Z1271⟩,⟨Z1515,Z2781,Z1515,Z1515⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R (R u103 Z2007 103) u119 119),Z3099,(R u43 (R u15 Z530 15) 43)⟩,⟨Z951,Z2268,Z3619,Z951⟩,⟨Z1337,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3876,Z1337⟩,⟨Z1547,Z2859,Z1547,Z1547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u103 Z1779 103),Z2941,(R u65 Z126 65)⟩,⟨Z654,Z2052,(R Z3229 u128 128),Z654⟩,⟨(R (R Z1072 u81 81) u87 87),Z2331,Z3733,(R (R Z1072 u81 81) u87 87)⟩,⟨Z1428,Z2678,Z1428,Z1428⟩⟩,⟨⟨Z300,Z1860,Z2978,Z300⟩,⟨Z777,Z2117,Z3451,Z777⟩,⟨Z1225,Z2367,Z3774,Z1225⟩,⟨Z1490,(R u55 Z2716 55),Z1490,Z1490⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1932 98),(R u127 Z3045 127),(R u65 Z441 65)⟩,⟨Z815,(R u43 Z2224 43),Z3578,Z815⟩,⟨Z1280,(R (R Z2460 u47 47) u64 64),Z3854,Z1280⟩,⟨Z1530,Z2788,Z1530,Z1530⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z2011,(R Z3118 u128 128),(R (R Z564 u79 79) u107 107)⟩,⟨(R (R Z966 u81 81) u87 87),Z2276,Z3635,(R (R Z966 u81 81) u87 87)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u55 Z2595 55),(R (R Z3900 u23 23) u87 87),(R (R Z1364 u31 31) u59 59)⟩,⟨(R (R Z1631 u31 31) u64 64),(R u55 Z2866 55),(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Z194,(R u34 Z1800 34),Z2953,Z194⟩,⟨Z674,Z2063,Z3318,Z674⟩,⟨(R u82 Z1103 82),Z2341,Z3741,(R u82 Z1103 82)⟩,⟨Z1433,Z2682,Z1433,Z1433⟩⟩,⟨⟨(R u103 Z330 103),(R u103 Z1881 103),Z2994,(R u103 Z330 103)⟩,⟨(R u15 Z783 15),(R u98 Z2151 98),Z3465,(R u15 Z783 15)⟩,⟨Z1235,Z2371,Z3820,Z1235⟩,⟨(R Z1498 u125 125),Z2745,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨Z486,(R u98 Z1943 98),(R u127 Z3057 127),Z486⟩,⟨Z820,(R u43 Z2231 43),Z3595,Z820⟩,⟨(R u18 Z1303 18),Z2476,Z3861,(R u18 Z1303 18)⟩,⟨Z1536,Z2795,Z1536,Z1536⟩⟩,⟨⟨Z617,Z2031,(R Z3123 u128 128),Z617⟩,⟨(R u82 Z999 82),(R (R Z2300 u47 47) u61 61),Z3642,(R u82 Z999 82)⟩,⟨(R Z1390 u95 95),(R u55 Z2613 55),(R (R Z4018 u23 23) u87 87),(R Z1390 u95 95)⟩,⟨(R (R Z1657 u95 95) u128 128),Z2901,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1739 98),Z2912,(R u65 Z24 65)⟩,⟨(R u15 Z631 15),(R u103 Z2042 103),(R (R Z3200 u61 61) u64 64),(R u15 Z631 15)⟩,⟨(R u82 Z1011 82),Z2324,Z3670,(R u82 Z1011 82)⟩,⟨Z1401,(R Z2643 u119 119),(R (R Z4029 u23 23) u87 87),Z1401⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1828 98),(R Z2963 u125 125),(R u65 Z233 65)⟩,⟨Z718,(R u43 Z2077 43),Z3328,Z718⟩,⟨(R u82 Z1120 82),Z2358,Z3762,(R u82 Z1120 82)⟩,⟨Z1440,(R Z2697 u114 114),Z1440,Z1440⟩⟩,⟨⟨Z388,(R Z1903 u97 97),Z3003,Z388⟩,⟨Z791,(R u98 Z2163 98),Z3524,Z791⟩,⟨Z1265,Z2381,Z3833,Z1265⟩,⟨Z1509,Z2753,Z1509,Z1509⟩⟩,⟨⟨(R u43 Z522 43),(R u103 Z1995 103),(R (R Z3093 u59 59) u64 64),(R u43 Z522 43)⟩,⟨(R u82 Z907 82),Z2265,Z3616,(R u82 Z907 82)⟩,⟨(R u82 Z1329 82),Z2488,Z3873,(R u82 Z1329 82)⟩,⟨Z1542,(R u63 (R u55 Z2811 55) 63),Z1542,Z1542⟩⟩⟩,⟨⟨⟨Z88,(R u43 Z1766 43),(R (R Z2935 u59 59) u61 61),Z88⟩,⟨Z651,(R u103 Z2046 103),(R (R Z3225 u125 125) u128 128),Z651⟩,⟨Z1059,(R Z2328 u125 125),Z3719,Z1059⟩,⟨Z1413,Z2652,(R (R Z4033 u23 23) u87 87),Z1413⟩⟩,⟨⟨Z244,(R u98 Z1841 98),Z2968,Z244⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2109,Z3339,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1222,Z2363,Z3767,Z1222⟩,⟨(R (R Z1471 u31 31) u61 61),(R u55 Z2703 55),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1916 34),(R Z3015 u114 114),(R u1 Z421 1)⟩,⟨Z796,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3572,Z796⟩,⟨Z1273,(R (R Z2456 u47 47) u64 64),Z3841,Z1273⟩,⟨Z1516,Z2782,Z1516,Z1516⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R (R u103 Z2008 103) u119 119),Z3105,(R u43 (R u15 Z531 15) 43)⟩,⟨Z952,Z2269,Z3620,Z952⟩,⟨Z1341,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3878,Z1341⟩,⟨(R (R Z1628 u31 31) u64 64),(R u55 Z2860 55),(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u103 Z1791 103),Z2946,(R u65 Z127 65)⟩,⟨Z663,Z2053,(R u127 Z3258 127),Z663⟩,⟨(R u18 Z1081 18),Z2332,Z3735,(R u18 Z1081 18)⟩,⟨Z1429,Z2679,Z1429,Z1429⟩⟩,⟨⟨(R u15 Z302 15),Z1872,(R Z2990 u50 50),(R u15 Z302 15)⟩,⟨(R u15 Z780 15),(R u34 Z2137 34),Z3460,(R u15 Z780 15)⟩,⟨Z1226,Z2368,Z3793,Z1226⟩,⟨(R (R Z1495 u95 95) u125 125),Z2732,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1936 98),(R u127 Z3049 127),(R u65 Z449 65)⟩,⟨Z816,(R u43 Z2228 43),Z3579,Z816⟩,⟨(R Z1282 u81 81),Z2463,Z3858,(R Z1282 u81 81)⟩,⟨Z1532,Z2789,Z1532,Z1532⟩⟩,⟨⟨Z612,Z2025,(R Z3119 u128 128),Z612⟩,⟨(R u18 Z985 18),(R (R Z2297 u47 47) u61 61),Z3637,(R u18 Z985 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u55 Z2600 55),(R (R Z3922 u23 23) u87 87),(R (R Z1366 u31 31) u59 59)⟩,⟨Z1646,(R u55 Z2869 55),Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u34 Z1802 34),Z2958,(R u1 Z207 1)⟩,⟨Z694,Z2064,Z3321,Z694⟩,⟨(R u82 Z1107 82),Z2343,Z3756,(R u82 Z1107 82)⟩,⟨Z1436,Z2690,Z1436,Z1436⟩⟩,⟨⟨(R u103 Z333 103),Z1886,Z2995,(R u103 Z333 103)⟩,⟨(R u15 Z784 15),(R u98 Z2154 98),Z3467,(R u15 Z784 15)⟩,⟨Z1248,Z2374,Z3821,Z1248⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z498,(R u98 Z1948 98),(R u127 Z3062 127),Z498⟩,⟨Z821,(R u43 Z2233 43),Z3596,Z821⟩,⟨(R u82 Z1316 82),(R Z2482 u128 128),Z3863,(R u82 Z1316 82)⟩,⟨Z1538,(R Z2802 u114 114),Z1538,Z1538⟩⟩,⟨⟨Z618,(R Z2034 u39 39),Z3177,Z618⟩,⟨(R u82 Z1000 82),(R (R Z2302 u47 47) u61 61),Z3651,(R u82 Z1000 82)⟩,⟨(R Z1392 u95 95),Z2623,(R (R Z4019 u23 23) u87 87),(R Z1392 u95 95)⟩,⟨(R u34 Z1719 34),(R (R Z2906 u119 119) u128 128),(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2922,(R u65 Z25 65)⟩,⟨(R u15 Z633 15),(R u103 Z2043 103),(R (R Z3201 u61 61) u64 64),(R u15 Z633 15)⟩,⟨Z1023,(R Z2325 u125 125),Z3690,Z1023⟩,⟨Z1404,(R Z2645 u119 119),(R (R Z4030 u23 23) u87 87),Z1404⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1836 98),(R Z2964 u125 125),(R u65 Z237 65)⟩,⟨Z719,Z2096,Z3333,Z719⟩,⟨Z1182,Z2359,Z3763,Z1182⟩,⟨(R Z1468 u31 31),(R Z2699 u114 114),(R Z1468 u31 31),(R Z1468 u31 31)⟩⟩,⟨⟨Z398,Z1905,Z3004,Z398⟩,⟨Z792,Z2166,Z3559,Z792⟩,⟨Z1267,(R u127 Z2411 127),Z3835,Z1267⟩,⟨Z1510,Z2761,Z1510,Z1510⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R u103 Z1997 103),(R (R Z3094 u59 59) u64 64),(R u43 (R u15 Z525 15) 43)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2266,Z3617,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1331 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3874,(R u82 Z1331 82)⟩,⟨Z1545,(R u63 (R u55 Z2817 55) 63),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1769 u33 33) u39 39),(R (R Z2938 u59 59) u61 61),(R u1 Z103 1)⟩,⟨Z652,(R u103 Z2047 103),(R (R Z3226 u125 125) u128 128),Z652⟩,⟨Z1069,Z2329,Z3722,Z1069⟩,⟨Z1424,Z2664,Z1424,Z1424⟩⟩,⟨⟨Z275,Z1850,Z2971,Z275⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R Z2112 u97 97) u107 107),Z3341,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1223,Z2364,Z3769,Z1223⟩,⟨(R (R Z1473 u31 31) u61 61),(R u55 Z2712 55),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1917 34),(R Z3016 u114 114),(R u1 Z423 1)⟩,⟨Z797,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3574,Z797⟩,⟨Z1274,(R (R Z2458 u47 47) u64 64),Z3847,Z1274⟩,⟨Z1527,Z2783,Z1527,Z1527⟩⟩,⟨⟨(R u43 Z532 43),(R (R u103 Z2009 103) u119 119),Z3106,(R u43 Z532 43)⟩,⟨Z953,(R Z2271 u107 107),Z3632,Z953⟩,⟨Z1344,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3879,Z1344⟩,⟨(R (R Z1629 u31 31) u64 64),(R u55 Z2862 55),(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1796 u97 97) u107 107),Z2947,(R u65 Z129 65)⟩,⟨Z664,Z2054,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z664⟩,⟨(R u18 Z1094 18),Z2333,Z3737,(R u18 Z1094 18)⟩,⟨Z1430,Z2680,Z1430,Z1430⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1875 u33 33) u39 39),(R Z2991 u50 50),(R u15 Z305 15)⟩,⟨(R u15 Z781 15),(R u98 Z2145 98),Z3462,(R u15 Z781 15)⟩,⟨Z1228,Z2369,Z3794,Z1228⟩,⟨(R (R Z1496 u95 95) u125 125),Z2733,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1937 98),(R u127 Z3051 127),(R u65 Z450 65)⟩,⟨Z818,(R u43 Z2229 43),Z3589,Z818⟩,⟨(R u18 Z1297 18),Z2468,Z3859,(R u18 Z1297 18)⟩,⟨Z1533,Z2793,Z1533,Z1533⟩⟩,⟨⟨Z614,Z2026,(R Z3120 u128 128),Z614⟩,⟨(R u82 Z997 82),(R Z2298 u47 47),Z3639,(R u82 Z997 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u55 Z2601 55),(R (R Z3943 u23 23) u87 87),(R (R Z1367 u31 31) u59 59)⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z2885 u64 64),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u34 Z1811 34),(R Z2959 u125 125),(R u1 Z212 1)⟩,⟨Z695,(R u43 Z2065 43),Z3323,Z695⟩,⟨(R u82 Z1109 82),Z2345,Z3758,(R u82 Z1109 82)⟩,⟨Z1437,Z2691,Z1437,Z1437⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R u103 Z1892 103),Z2997,(R (R Z347 u79 79) u87 87)⟩,⟨(R u15 Z786 15),(R u98 Z2157 98),Z3495,(R u15 Z786 15)⟩,⟨(R Z1256 u17 17),Z2375,Z3823,(R Z1256 u17 17)⟩,⟨Z1500,(R (R Z2748 u119 119) u125 125),Z1500,Z1500⟩⟩,⟨⟨Z512,(R u98 Z1950 98),Z3071,Z512⟩,⟨Z822,Z2242,Z3613,Z822⟩,⟨(R u82 Z1319 82),(R Z2484 u128 128),Z3864,(R u82 Z1319 82)⟩,⟨Z1539,(R Z2804 u114 114),Z1539,Z1539⟩⟩,⟨⟨(R u15 Z621 15),(R u103 Z2039 103),Z3195,(R u15 Z621 15)⟩,⟨(R u82 Z1007 82),Z2307,Z3661,(R u82 Z1007 82)⟩,⟨(R Z1393 u95 95),Z2630,(R (R Z4024 u23 23) u87 87),(R Z1393 u95 95)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2907 u119 119) u128 128),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1746,(R (R Z2933 u59 59) u61 61),(R u65 Z28 65)⟩,⟨(R u15 Z634 15),(R u103 Z2044 103),Z3223,(R u15 Z634 15)⟩,⟨(R (R Z1046 u17 17) u23 23),(R Z2326 u125 125),Z3716,(R (R Z1046 u17 17) u23 23)⟩,⟨Z1407,(R Z2646 u119 119),(R (R Z4031 u23 23) u87 87),Z1407⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1837 98),Z2965,(R u65 Z238 65)⟩,⟨Z720,Z2097,Z3335,Z720⟩,⟨Z1199,Z2361,Z3764,Z1199⟩,⟨(R (R Z1469 u31 31) u61 61),Z2700,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z405,(R u34 Z1906 34),Z3007,Z405⟩,⟨Z793,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3560,Z793⟩,⟨Z1268,(R u127 (R u103 Z2416 103) 127),Z3837,Z1268⟩,⟨Z1513,(R Z2776 u50 50),Z1513,Z1513⟩⟩,⟨⟨(R u43 Z528 43),(R (R u103 Z2005 103) u119 119),(R (R Z3096 u59 59) u64 64),(R u43 Z528 43)⟩,⟨Z917,Z2267,Z3618,Z917⟩,⟨(R u82 Z1332 82),Z2525,Z3875,(R u82 Z1332 82)⟩,⟨Z1546,(R u55 (R (R Z2829 u23 23) u39 39) 55),Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u103 Z1778 103),Z2940,(R u65 Z118 65)⟩,⟨Z653,Z2051,(R (R Z3227 u125 125) u128 128),Z653⟩,⟨(R (R Z1070 u81 81) u87 87),Z2330,Z3724,(R (R Z1070 u81 81) u87 87)⟩,⟨Z1426,(R Z2670 u50 50),Z1426,Z1426⟩⟩,⟨⟨Z287,Z1852,Z2972,Z287⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z2114 u97 97) u107 107),Z3385,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1224,Z2365,Z3773,Z1224⟩,⟨Z1478,(R u55 Z2713 55),Z1478,Z1478⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1924 34),(R Z3017 u114 114),(R u65 Z440 65)⟩,⟨Z814,Z2223,Z3575,Z814⟩,⟨Z1277,(R (R Z2459 u47 47) u64 64),Z3848,Z1277⟩,⟨Z1529,Z2787,Z1529,Z1529⟩⟩,⟨⟨Z546,(R (R u103 Z2010 103) u119 119),Z3111,Z546⟩,⟨(R (R Z964 u81 81) u87 87),(R Z2273 u107 107),Z3633,(R (R Z964 u81 81) u87 87)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2594,Z3881,(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R Z1630 u31 31) u64 64),(R u55 Z2865 55),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1799,Z2952,(R u65 Z130 65)⟩,⟨(R Z666 u79 79),Z2057,Z3317,(R Z666 u79 79)⟩,⟨(R u18 Z1095 18),Z2339,Z3739,(R u18 Z1095 18)⟩,⟨Z1432,Z2681,Z1432,Z1432⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R u103 Z1880 103),Z2992,(R (R Z323 u23 23) u39 39)⟩,⟨(R u15 Z782 15),(R u98 Z2148 98),Z3463,(R u15 Z782 15)⟩,⟨(R Z1229 u87 87),Z2370,Z3816,(R Z1229 u87 87)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2736,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1942 98),(R u127 Z3055 127),(R u65 Z452 65)⟩,⟨Z819,(R u43 Z2230 43),Z3591,Z819⟩,⟨(R u18 Z1299 18),Z2474,Z3860,(R u18 Z1299 18)⟩,⟨Z1535,Z2794,Z1535,Z1535⟩⟩,⟨⟨Z615,Z2028,(R Z3122 u128 128),Z615⟩,⟨(R u82 Z998 82),(R (R Z2299 u47 47) u61 61),Z3641,(R u82 Z998 82)⟩,⟨(R Z1389 u95 95),(R u55 Z2606 55),(R (R Z4017 u23 23) u87 87),(R Z1389 u95 95)⟩,⟨(R (R Z1656 u95 95) u128 128),Z2897,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u98 Z1826 98),(R Z2960 u125 125),(R u65 Z231 65)⟩,⟨Z701,(R u43 Z2067 43),Z3325,Z701⟩,⟨(R u82 Z1113 82),Z2356,Z3759,(R u82 Z1113 82)⟩,⟨Z1438,Z2692,Z1438,Z1438⟩⟩,⟨⟨Z383,(R u103 Z1893 103),Z2998,Z383⟩,⟨(R u15 Z787 15),(R u98 Z2158 98),Z3496,(R u15 Z787 15)⟩,⟨(R Z1259 u17 17),Z2377,Z3825,(R Z1259 u17 17)⟩,⟨Z1504,(R (R Z2750 u119 119) u125 125),Z1504,Z1504⟩⟩,⟨⟨(R u15 Z518 15),(R u103 Z1986 103),Z3085,(R u15 Z518 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2261,Z3614,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1323 82),(R Z2485 u128 128),Z3866,(R u82 Z1323 82)⟩,⟨Z1540,(R Z2805 u114 114),Z1540,Z1540⟩⟩,⟨⟨(R u15 Z622 15),(R u103 Z2040 103),(R (R Z3198 u61 61) u64 64),(R u15 Z622 15)⟩,⟨(R u82 Z1008 82),Z2320,Z3663,(R u82 Z1008 82)⟩,⟨Z1394,(R Z2641 u119 119),(R (R Z4025 u23 23) u87 87),Z1394⟩,⟨(R u98 Z1735 98),(R (R Z2909 u119 119) u128 128),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
