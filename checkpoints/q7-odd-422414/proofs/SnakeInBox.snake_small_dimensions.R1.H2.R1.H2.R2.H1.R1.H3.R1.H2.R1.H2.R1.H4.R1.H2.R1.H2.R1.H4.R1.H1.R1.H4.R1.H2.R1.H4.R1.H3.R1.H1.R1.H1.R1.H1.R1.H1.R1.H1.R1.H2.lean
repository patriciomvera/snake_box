import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2573906 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1277980) (lf 141838208024582) (lf 141838208024582)) (lf 32438747488267) (lf 936862535504150670) (lf 64329148424243)) (node (node (lf 3154239499) (lf 136354877866086) (lf 3154239499) (lf 3154239499)) (lf 106114751783081) (lf 16443482325) (lf 16980476124)) (node (lf 5838659591) (lf 1116998273120764072) (lf 8389369941) (lf 3309875)) (node (lf 4362346521) (lf 127007486173319) (lf 13282196226605859799080) (lf 3342697))) (node (node (node (lf 10134610055) (lf 1687630) (lf 10134610055) (lf 10134610055)) (lf 1053937981860438154) (lf 62128917192777) (lf 66528305913909)) (node (lf 927837190414786694) (lf 8855301943827497287824) (lf 53332287348809) (lf 3227907)) (node (lf 6789122479188201341064) (lf 35738222026781) (lf 1008927826794610844) (lf 3522881)) (node (lf 106113677893777) (lf 14564335817) (lf 130307900334251) (lf 3424627))) (node (node (node (lf 2885787659) (lf 133053390143546) (lf 2885787659) (lf 2885787659)) (lf 26941189349415) (lf 132505178579089) (lf 1990887)) (node (lf 7674638256168252833928) (lf 3825639475) (lf 123709622509769) (lf 3211543)) (node (lf 102814874558611) (lf 1581121) (lf 63229100089443) (lf 3490127)) (node (lf 56628003266567) (lf 129206509461643) (lf 13429788193594314162220) (lf 3359103))) (node (node (node (lf 7453250302387237781643) (lf 136353267253326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 5839151123) (lf 16712016089)) (node (lf 14161240211) (lf 35737953542169) (lf 9150562459341049888920) (lf 3326245)) (node (lf 990879889489084556) (lf 1745101) (lf 15638257831) (lf 3440993)) (node (lf 7046897705) (lf 14832771277) (lf 62129722499121) (lf 128652524994576)))) (node (node (node (node (lf 9799024774) (lf 117658213859356) (lf 9799024774) (lf 9799024774)) (lf 10994520702001000833034) (lf 1712209) (lf 1666395641519685682)) (node (node (lf 5301985295) (lf 138554169589866) (lf 5301985295) (lf 5301985295)) (lf 132504104607919) (lf 48934106488855) (lf 8658067569)) (node (lf 117657878806662) (lf 33539064487963) (lf 68725987057741) (lf 3309881)) (node (lf 6510092321) (lf 1035945575462789254) (lf 136905372803273) (lf 3506539))) (node (node (node (lf 13355901063) (lf 1917034) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 101553901283135817486237712) (lf 139104933028083)) (node (lf 88520417992845) (lf 63225878454323) (lf 66526426882073) (lf 3326211)) (node (lf 7969822190145161576584) (lf 33539064438813) (lf 12987084341976316379168) (lf 3293509)) (node (lf 123705863905425) (lf 14564270217) (lf 129758144315562) (lf 3309941))) (node (node (node (lf 2885902347) (lf 123158187999296) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417126) (lf 132506252353681) (lf 2039929)) (node (lf 3422740499) (lf 7852204085) (lf 119311441666201) (lf 3490077)) (node (lf 33537319477275) (lf 11806492703664571285536) (lf 15705358563) (lf 3359063)) (node (lf 127005338443943) (lf 128656686538890) (lf 139104127639757) (lf 3473791))) (node (node (node (lf 95118293082253) (lf 128657222615126) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622097) (lf 117661972979858) (lf 136905641107641)) (node (lf 86321931657363) (lf 66524816023593) (lf 6241804315) (lf 3326247)) (node (lf 1812127759) (lf 56630151028807) (lf 127008828350631) (lf 3162467)) (node (lf 12416589993) (lf 15906480269) (lf 13577380161132188794928) (lf 85772107743256)))) (node (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (lf 129204361732267) (lf 53331750412361) (lf 134706483716275)) (node (node (lf 96216999387271) (lf 136355683172466) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833297) (lf 1540279456911376406) (lf 8658034785)) (node (lf 84628054252200188107210760) (lf 1414162721943142426) (lf 139103322218709) (lf 3522875)) (node (lf 35736342732817) (lf 7047028807) (lf 1117020816129196200) (lf 3342701))) (node (node (node (lf 9740205152083657170950) (lf 2064508) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7315365933) (lf 123709085573321) (lf 139104933028021)) (node (lf 97316510998665) (lf 1378164161628233746) (lf 66526963769417) (lf 3547567)) (node (lf 3959660571) (lf 68723839311925) (lf 123709890896033) (lf 3342663)) (node (lf 1008894837687255184) (lf 7181279307) (lf 68727060930667) (lf 3424633))) (node (node (node (lf 10403029131) (lf 133053792796736) (lf 10403029131) (lf 10403029131)) (lf 97318524510375) (lf 8855446076609906966672) (lf 66527500640313)) (node (lf 5570453523) (lf 12416622771) (lf 136903762026649) (lf 3473695)) (node (lf 121506840682651) (lf 12953518240) (lf 57731273482311) (lf 3211609)) (node (lf 126455112851590) (lf 7315497035) (lf 132507057627309) (lf 85771570872336))) (node (node (node (lf 918828891648401546) (lf 126458870415456) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446957) (lf 6241820755) (lf 14020102025498824900700)) (node (lf 954848893111279762) (lf 11511308765289616048152) (lf 190221686292506) (lf 3359023)) (node (lf 157232310435854) (lf 12027664488512367419398) (lf 66528037642343) (lf 3408231)) (node (lf 15637881001) (lf 1504246261309063238) (lf 132507057660081) (lf 117657945423896)))) (node (node (node (node (lf 4765048839) (lf 131953073193006) (lf 4765048839) (lf 4765048839)) (lf 129204361715851) (lf 62127843434513) (lf 68727597867123)) (node (lf 113811198697607) (lf 132504104607889) (lf 1777753) (lf 8657838145)) (node (lf 101715094446217) (lf 12550750362) (lf 139103322218653) (lf 3375425)) (node (lf 53330676293657) (lf 14027399367) (lf 1630362445917470794) (lf 3457393))) (node (node (node (lf 756688309946753158) (lf 123157785346106) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906250925) (lf 123709085573265) (lf 1117027414004367540)) (node (lf 6493974569610265067656) (lf 102266662445202) (lf 103972048106303450790821912) (lf 3211535)) (node (lf 221203) (lf 68723570810909) (lf 123709823778976) (lf 3359055)) (node (lf 1482925) (lf 7181262859) (lf 68727060930637) (lf 3219847))) (node (node (node (lf 13624270987) (lf 123159127523406) (lf 13624270987) (lf 13624270987)) (lf 96768768688294) (lf 63227757764691) (lf 13872528070709319761976)) (node (lf 12013707411) (lf 16443187381) (lf 136903761928345) (lf 3195173)) (node (lf 121506572181645) (lf 630857) (lf 1612345848116297766) (lf 3490139)) (node (lf 7046766631) (lf 7315628109) (lf 1135039063399170220) (lf 113259361976336))) (node (node (node (lf 1140973575) (lf 136354475212896) (lf 1140973575) (lf 1140973575)) (lf 62126769446929) (lf 14832804051) (lf 139104664527069)) (node (lf 1677910035) (lf 106115288604825) (lf 6510321749) (lf 3522863)) (node (lf 2214830097) (lf 113812943986823) (lf 66528037642313) (lf 3178857)) (node (lf 32438747504683) (lf 114912858300559) (lf 132506990543024) (lf 131951596797976))))) (node (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 114363102478478) (lf 63228563054643)) (node (node (lf 5301723147) (lf 138553901154406) (lf 5301723147) (lf 5301723147)) (lf 97318524493969) (lf 14832803989) (lf 139104597410012)) (node (lf 10256777027746147745798) (lf 1116994424494424216) (lf 8389369933) (lf 3326259)) (node (lf 6509830169) (lf 1035945575865450695) (lf 136905372803303) (lf 3391851))) (node (node (node (lf 11208351879) (lf 1753174) (lf 11208351879) (lf 11208351879)) (lf 1053944578930204810) (lf 53331750363153) (lf 13724918087124272185396)) (node (lf 927837190347636870) (lf 8855301943827363070096) (lf 66526963769431) (lf 3260675)) (node (lf 7969714099905612644488) (lf 68723839311931) (lf 1135028616360984732) (lf 3178821)) (node (lf 123705863938193) (lf 15638077641) (lf 130307900137643) (lf 3473779))) (node (node (node (lf 1812062219) (lf 136351925076026) (lf 1812062219) (lf 1812062219)) (lf 26941189349391) (lf 132506252353737) (lf 1990871)) (node (lf 1204243) (lf 4094074931) (lf 136904298930391) (lf 3375385)) (node (lf 102814874558603) (lf 35738222010417) (lf 194620672491619) (lf 3211601)) (node (lf 1324083581899038726) (lf 128656686547147) (lf 139104396091627) (lf 3383707))) (node (node (node (lf 15944059559947) (lf 138552290541646) (lf 15944059559947) (lf 15944059559947)) (lf 35737416622125) (lf 63227757748243) (lf 16712016057)) (node (lf 14161436819) (lf 66524816023605) (lf 9150593986187843141784) (lf 3162407)) (node (lf 990878240020267148) (lf 14228750536) (lf 128108608413863) (lf 3490145)) (node (lf 11879653543) (lf 15906513101) (lf 62129454063665) (lf 131951059927056)))) (node (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 10994736874783114616842) (lf 53331750412365) (lf 1666395090623021106)) (node (node (lf 81605370723237347941498886) (lf 133057014022256) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849681) (lf 47834326425623) (lf 8658067553)) (node (lf 1253401) (lf 1414163272303001642) (lf 68725987057693) (lf 3359035)) (node (lf 18143888220177) (lf 1646665) (lf 136905372803241) (lf 3178861))) (node (node (node (lf 13356032135) (lf 1966192) (lf 13356032135) (lf 13356032135)) (lf 7315234859) (lf 123709085573325) (lf 139104664576213)) (node (lf 97316511015053) (lf 63225475784723) (lf 66526963769429) (lf 3350935)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 12987084341976047943712) (lf 3342661)) (node (lf 123708011454617) (lf 8560262142083443769480) (lf 1062978719843958954) (lf 3342709))) (node (node (node (lf 5033385995) (lf 126456722931776) (lf 5033385995) (lf 5033385995)) (lf 1360113478899417102) (lf 8855446076609906966728) (lf 66528306077785)) (node (lf 5570224147) (lf 4094074901) (lf 136903762043033) (lf 3359007)) (node (lf 51129505521691) (lf 11806492703664302850080) (lf 16242229475) (lf 3408215)) (node (lf 127005338427527) (lf 1679437) (lf 139104127639725) (lf 3506559))) (node (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 133055135768722) (lf 1121530463204868280)) (node (lf 99516339626131) (lf 66524816023577) (lf 6241738779) (lf 3162411)) (node (lf 1288047087359016974) (lf 56630687948871) (lf 15503777959) (lf 3260771)) (node (lf 11879653513) (lf 1695823) (lf 13577380161131920359472) (lf 1245208)))) (node (node (node (node (lf 4764852231) (lf 136349911810076) (lf 4764852231) (lf 4764852231)) (lf 129205167038635) (lf 62127843434569) (lf 16309313715)) (node (node (lf 113809185431687) (lf 138554706460786) (lf 113809185431687) (lf 113809185431687)) (lf 106114751733905) (lf 1540278906820018198) (lf 8658034753)) (node (lf 101715094462613) (lf 102816351084699) (lf 123709890928797) (lf 3277117)) (node (lf 53328528777233) (lf 5973352521) (lf 1117024664621220008) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 105565599039546) (lf 84122371432583) (lf 84122371432583)) (lf 11879686315) (lf 132505178595529) (lf 139104664330421)) (node (lf 114910844559501) (lf 102816485367955) (lf 53332287234073) (lf 3383707)) (node (lf 237595) (lf 35738221912093) (lf 123709622460577) (lf 3162443)) (node (lf 160532187676712) (lf 7181295691) (lf 62129722712109) (lf 3449251))) (node (node (node (lf 13624254603) (lf 136352327729216) (lf 13624254603) (lf 13624254603)) (lf 97318524510351) (lf 8855446076609906933904) (lf 13872528070710125199448)) (node (lf 82814444134824463330082835) (lf 12148170901) (lf 136904298930377) (lf 3490079)) (node (lf 86322065875085) (lf 12953452704) (lf 57731273482279) (lf 3359067)) (node (lf 1384489) (lf 5167996941) (lf 139104127393965) (lf 1179664))) (node (node (node (lf 918828892453707914) (lf 128657893703776) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695672337) (lf 7852433491) (lf 14020102025498824900668)) (node (lf 954862087250813074) (lf 106115288703129) (lf 190221686226970) (lf 3408175)) (node (lf 157231907782670) (lf 12027736546106405347334) (lf 62129454243913) (lf 3424615)) (node (lf 15637749897) (lf 1504246261309063182) (lf 132506789224625) (lf 123155503644696)))) (node (node (node (node (lf 9597689991) (lf 136351119769646) (lf 9597689991) (lf 9597689991)) (lf 129205167022219) (lf 62128917192781) (lf 66528306159701)) (node (lf 783705509597364358) (lf 7084346957107568115856) (lf 53332287348821) (lf 3162371)) (node (lf 119307280490633) (lf 102816283967642) (lf 139103053717661) (lf 3408193)) (node (lf 88521223381137) (lf 14564270279) (lf 1630362445917470762) (lf 3482023))) (node (node (node (lf 900812294115631238) (lf 126456320278586) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218125) (lf 132505178595473) (lf 2040051)) (node (lf 7674566190327676371080) (lf 133053390684339) (lf 123709622509781) (lf 3244303)) (node (lf 3959644171) (lf 68723570745373) (lf 123709555343520) (lf 3408207)) (node (lf 12081004712) (lf 12175328513094859710474) (lf 68727060930605) (lf 3375485))) (node (node (node (lf 11476885643) (lf 126457662455886) (lf 11476885643) (lf 11476885643)) (lf 96768768688270) (lf 7718215763) (lf 16712114409)) (node (lf 10403111059) (lf 16443154581) (lf 9150593986187843240136) (lf 3227941)) (node (lf 720662262378037388) (lf 178126521466952) (lf 1612345848116068390) (lf 3539291)) (node (lf 3825606697) (lf 14027432139) (lf 1974385) (lf 117657408552976))) (node (node (node (lf 3154255887) (lf 138553498501216) (lf 3154255887) (lf 3154255887)) (lf 91882494582086001678942224) (lf 14832836821) (lf 139104597410012)) (node (lf 1677910023) (lf 136902151184553) (lf 6510321741) (lf 3211569)) (node (lf 4362346525) (lf 127007083520135) (lf 66528037642281) (lf 3211625)) (node (lf 25841543503883) (lf 114912858267791) (lf 132506722107568) (lf 133051108442136))))) (node (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 114363102445710) (lf 1666395641519816786)) (node (node (lf 3154239495) (lf 131957099724906) (lf 3154239495) (lf 3154239495)) (lf 132503030849705) (lf 1761367) (lf 3129472)) (node (lf 117657945956498) (lf 1531963) (lf 8389369885) (lf 3391797)) (node (lf 4362346513) (lf 963883583378350214) (lf 132506789404873) (lf 3441003))) (node (node (node (lf 13355835527) (lf 1835104) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 62128917192721) (lf 13724936101522781667380)) (node (lf 1187857) (lf 1466419) (lf 53332287348761) (lf 3285391)) (node (lf 7969822190145161576596) (lf 33539064504349) (lf 1843297) (lf 3195205)) (node (lf 123708011454621) (lf 14027399305) (lf 129758144512202) (lf 3506547))) (node (node (node (lf 2885804043) (lf 138550948364346) (lf 2885804043) (lf 2885804043)) (lf 26941189316623) (lf 123709085524113) (lf 1892567)) (node (lf 1812111379) (lf 7852171315) (lf 123709622509721) (lf 3424537)) (node (lf 85772310036618) (lf 11806492703664571351088) (lf 194621209395299) (lf 3260753)) (node (lf 1324114368224616454) (lf 113263389532298) (lf 132507057873101) (lf 3408255))) (node (node (node (lf 24740957921293) (lf 123159664394326) (lf 24740957921293) (lf 24740957921293)) (lf 62125695688749) (lf 7718199315) (lf 136905641238745)) (node (lf 15944596496403) (lf 66524279119897) (lf 9150593986187708924056) (lf 3211559)) (node (lf 990879889489035404) (lf 1630279) (lf 15504007367) (lf 3514795)) (node (lf 12416524455) (lf 14027432077) (lf 13577380161132188991568) (lf 136349106503696)))) (node (node (node (node (lf 1006706695) (lf 126454307012636) (lf 1006706695) (lf 1006706695)) (lf 10994736881380184383498) (lf 62127843434573) (lf 16443662563)) (node (node (lf 96216999387275) (lf 136355548954736) (lf 96216999387275) (lf 96216999387275)) (lf 106114751766673) (lf 1540279456911474758) (lf 8658067521)) (node (lf 31337759301653) (lf 1414163272303001626) (lf 68725718556701) (lf 3391803)) (node (lf 35736342732825) (lf 5436416071) (lf 132506789159081) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 1982578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 132505178595533) (lf 139104664576181)) (node (lf 97317584773263) (lf 63225878437907) (lf 53332287332377) (lf 3482023)) (node (lf 1269787) (lf 68723570860061) (lf 123709890961617) (lf 3162439)) (node (lf 123708011454609) (lf 1663051) (lf 129207784521898) (lf 3252619))) (node (node (node (lf 5033517067) (lf 128655746220096) (lf 5033517067) (lf 5033517067)) (lf 1360113478899384334) (lf 8265082710607389065360) (lf 66528306077753)) (node (lf 3422773267) (lf 7852236853) (lf 136904298930389) (lf 3408159)) (node (lf 85835946946058649289785356) (lf 106115288670369) (lf 16242262243) (lf 3424599)) (node (lf 95668787273862) (lf 5436448843) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 112711552966797) (lf 133055269191766) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688721) (lf 1744981) (lf 2072701)) (node (lf 99516339658901) (lf 66524279021593) (lf 5570650139) (lf 3244331)) (node (lf 157232310468630) (lf 47834057990151) (lf 1044962122311188646) (lf 3309923)) (node (lf 15637815465) (lf 44535523139599) (lf 132507057856721) (lf 102264782405656)))) (node (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 62128917192783) (lf 1099011914909499570)) (node (node (lf 113811198713999) (lf 138555109113976) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607913) (lf 14564384967) (lf 8657969249)) (node (lf 101715094462601) (lf 12550815914) (lf 139103322218701) (lf 3309885)) (node (lf 53330676293661) (lf 7047094345) (lf 1925227) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 113262180548666) (lf 92919001391241) (lf 92919001391241)) (lf 15906218155) (lf 114912858284177) (lf 1135043461982863572)) (node (lf 97317584773257) (lf 133603213615283) (lf 66526963769369) (lf 3293449)) (node (lf 3959660571) (lf 68723839311917) (lf 123709823844560) (lf 3195211)) (node (lf 1417385) (lf 5302214667) (lf 68726792478797) (lf 3539321))) (node (node (node (lf 10403045515) (lf 138551351017536) (lf 10403045515) (lf 10403045515)) (lf 97318524477583) (lf 8855446076609772716176) (lf 13872528070710125199416)) (node (lf 10134659219) (lf 16443154611) (lf 123709622395033) (lf 3522847)) (node (lf 121506572230805) (lf 106115221553312) (lf 57731273252903) (lf 3391835)) (node (lf 3288670247) (lf 6241787981) (lf 1080994218401956012) (lf 102264245534736))) (node (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (lf 35737416572945) (lf 7852466261) (lf 14020102025498824769596)) (node (lf 954862087519248530) (lf 136902151184565) (lf 190221015138330) (lf 3457327)) (node (lf 1318945) (lf 118211393167559) (lf 66527500755017) (lf 3457383)) (node (lf 8560118009301034123400) (lf 1504246261309030414) (lf 132506990739664) (lf 126454038577176)))) (node (node (node (node (lf 11208302727) (lf 1523770) (lf 11208302727) (lf 11208302727)) (lf 837765199746654346) (lf 53331750395921) (lf 66528306159669)) (node (lf 927820697673220230) (lf 8855234388183685070992) (lf 66526426882133) (lf 3187075)) (node (lf 119309428007061) (lf 35738222026805) (lf 139103053652125) (lf 3440961)) (node (lf 106113677893785) (lf 15638012103) (lf 1630362445917274154) (lf 3539313))) (node (node (node (lf 900812294652502150) (lf 128655343566906) (lf 900812294652502150) (lf 900812294652502150)) (lf 1062946280693907596) (lf 132506252353741) (lf 2040039)) (node (lf 7674638247921714299016) (lf 133052988022930) (lf 136903762043093) (lf 3457297)) (node (lf 221195) (lf 95509714816837451367415836) (lf 1013430876934635680) (lf 3440975)) (node (lf 1368103) (lf 129206509478091) (lf 13429734148749316948012) (lf 3391869))) (node (node (node (lf 13624369291) (lf 128656685744206) (lf 13624369291) (lf 13624369291)) (lf 96768768655502) (lf 63227623530515) (lf 16712114393)) (node (lf 12013723795) (lf 1098979476296319124) (lf 8265118743802991411352) (lf 3260709)) (node (lf 8117288054694580748428) (lf 1679561) (lf 1612345298024710182) (lf 3318163)) (node (lf 3288670217) (lf 14832738507) (lf 70926084186217) (lf 123154966773776))) (node (node (node (lf 5301739535) (lf 128658296356966) (lf 5301739535) (lf 5301739535)) (lf 106114751783085) (lf 16443449557) (lf 16980541676)) (node (lf 5838675991) (lf 136902151184537) (lf 8389402717) (lf 3162419)) (node (lf 6509830173) (lf 127008023109831) (lf 13282160193960348811304) (lf 3260777)) (node (lf 58827026571307) (lf 113813078204559) (lf 1085497268139327664) (lf 136349643374616))))) (node (node (node (node (node (lf 1204363) (lf 113260167282716) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 113813011087502) (lf 1666395641519816754)) (node (node (lf 5301723143) (lf 136355146301546) (lf 5301723143) (lf 5301723143)) (lf 106114751783057) (lf 48934106587159) (lf 8658067577)) (node (lf 117657945956486) (lf 33539064487979) (lf 68725987057749) (lf 3211577)) (node (lf 6509830161) (lf 1035941177416278150) (lf 132506789404841) (lf 3457387))) (node (node (node (lf 11208417415) (lf 1884262) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 101553901350691461298487368) (lf 13724936103172250435636)) (node (lf 82208726765350394861289480) (lf 32439150206995) (lf 66526426882121) (lf 3293443)) (node (lf 7969822186296669536392) (lf 68723570860085) (lf 12987084341976316444704) (lf 3227973)) (node (lf 106113677861009) (lf 15638143177) (lf 129758144512170) (lf 3178869))) (node (node (node (lf 5033287691) (lf 117660629778496) (lf 5033287691) (lf 5033287691)) (lf 25841409253391) (lf 132505178546321) (lf 136355684073686)) (node (lf 1812127763) (lf 4094107701) (lf 136903762043081) (lf 3375389)) (node (lf 1286173) (lf 11806492703664571351072) (lf 133606435250403) (lf 3162451)) (node (lf 96218610196615) (lf 128656552321162) (lf 132507057873069) (lf 3441023))) (node (node (node (lf 86321394720907) (lf 126458199326806) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622121) (lf 12470512451469814947858) (lf 136905641238713)) (node (lf 46732801122323) (lf 35737953443865) (lf 6241804363) (lf 3309863)) (node (lf 2214813719) (lf 47834058006599) (lf 15504007335) (lf 3539297)) (node (lf 15637749927) (lf 15906611405) (lf 13577380161132188991536) (lf 138548129792016)))) (node (node (node (node (lf 1543626759) (lf 128653330300956) (lf 1543626759) (lf 1543626759)) (lf 102816082665643) (lf 44535523155985) (lf 16443662515)) (node (node (lf 113809185431691) (lf 138554572243056) (lf 113809185431691) (lf 113809185431691)) (lf 132504104607917) (lf 1540279456911474710) (lf 8658034801)) (node (lf 84628054252200188107210772) (lf 1414163272302936090) (lf 68725718491165) (lf 3506491)) (node (lf 53328528777241) (lf 5973286983) (lf 1117024664621465768) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 2031736) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 114912858316945) (lf 139104933028053)) (node (lf 114910844559503) (lf 1378133375302656018) (lf 66526426865689) (lf 3514795)) (node (lf 1946378251) (lf 35738221977629) (lf 123709890961569) (lf 3211591)) (node (lf 864779649611399312) (lf 5302231115) (lf 1941613) (lf 3375481))) (node (node (node (lf 80396297311661228071944203) (lf 131954281152576) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1360112928808026126) (lf 8855378520966094717072) (lf 66528305946681)) (node (lf 5570256915) (lf 93091568025198314593337364) (lf 123709622493337) (lf 3440927)) (node (lf 85837127663781805736280076) (lf 12953518256) (lf 1892455) (lf 3490135)) (node (lf 126455515512999) (lf 6241755211) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 918820095555379338) (lf 136353804124246) (lf 918820095555379338) (lf 918820095555379338)) (lf 35737416605713) (lf 5973385299) (lf 68726792364093)) (node (lf 117108525703317) (lf 11511056563710483300376) (lf 190221686292554) (lf 3309867)) (node (lf 157232310468622) (lf 56630151012359) (lf 1908841) (lf 3342691)) (node (lf 12416524425) (lf 43435743043599) (lf 132507057856689) (lf 105563317338136)))) (node (node (node (node (lf 4764917767) (lf 1425454) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 53331750412305) (lf 2007157)) (node (lf 113811198697611) (lf 132503030800529) (lf 972895731106496662) (lf 8657969217)) (node (lf 119309428007063) (lf 12550815898) (lf 123709890863261) (lf 3350935)) (node (lf 53328528744465) (lf 7047159881) (lf 59930564976683) (lf 3441009))) (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 132506252353743) (lf 1135043461982863540)) (node (lf 114910844690577) (lf 133603213598867) (lf 66526426767385) (lf 3391755)) (node (lf 3959644179) (lf 68723839311901) (lf 123709823844512) (lf 3342667)) (node (lf 1482921) (lf 58829174300683) (lf 68726792478765) (lf 3187075))) (node (node (node (lf 11476787339) (lf 117661569302606) (lf 11476787339) (lf 11476787339)) (lf 96218744414351) (lf 5839167571) (lf 13872528070710125068344)) (node (lf 10403094675) (lf 12416622741) (lf 136904298930329) (lf 3178789)) (node (lf 121506840682637) (lf 106115221553312) (lf 1612345848116297798) (lf 3473755)) (node (lf 3825541159) (lf 7315529805) (lf 1135037413930401964) (lf 105562780467216))) (node (node (node (lf 1140973579) (lf 133055940280416) (lf 1140973579) (lf 1140973579)) (lf 62126769446953) (lf 7852499029) (lf 14020102025498287898684)) (node (lf 1237015) (lf 136901614280857) (lf 1810525) (lf 3506479)) (node (lf 2214830105) (lf 127007486189767) (lf 66527500754985) (lf 3506535)) (node (lf 1400875) (lf 1504245711217672206) (lf 132506990739632) (lf 128653061865496)))) (node (node (node (node (lf 13355786375) (lf 1572928) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430763) (lf 62127843418129) (lf 68727329415221)) (node (lf 927837190414786698) (lf 8855301943827497320592) (lf 48934106603545) (lf 3195139)) (node (lf 119309428072601) (lf 35738222026797) (lf 1135030266232471756) (lf 3506497)) (node (lf 123705863938201) (lf 13490512009) (lf 1630361895557480490) (lf 3391859))) (node (node (node (lf 1138699) (lf 131953878499386) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 123709085556881) (lf 2040023)) (node (lf 7674638256168252850312) (lf 1482805) (lf 119311441764505) (lf 3424531)) (node (lf 483355) (lf 95509714830349899516968988) (lf 1859683) (lf 3457359)) (node (lf 56628003282983) (lf 113813212455051) (lf 13429788191944845393964) (lf 3416479))) (node (node (node (lf 13624500363) (lf 131955220676686) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 7718232147) (lf 16712114361)) (node (lf 12013756563) (lf 1515577) (lf 9150593986187843240088) (lf 3309861)) (node (lf 990879889489084564) (lf 1745097) (lf 15638257863) (lf 3375457)) (node (lf 7046832169) (lf 15906480331) (lf 62129722695729) (lf 126453501706256))) (node (node (node (lf 43433863553039) (lf 131956831289446) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849709) (lf 14564368533) (lf 16980541660)) (node (lf 5838659603) (lf 136901614182553) (lf 6510321693) (lf 3277107)) (node (lf 2214797329) (lf 118211393151111) (lf 13282196222757367775272) (lf 3309929)) (node (lf 58827831877675) (lf 114363102478534) (lf 1990771) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x100a44bc3a106c5 0x92a44cc4070732 0x1f0c365489b80f6 0x1c6244ec7190d97) (w 0x4fc0b6489f8f86 0x228e42181891143 0x100a452c0570135 0x1ac439048a7885e)) (q (w 0xd2c357871e8e43 0x4b418b48a98da6 0x22b63d987b09157 0x1ecc3cb48af8e3a) (w 0x13241b147978f62 0x1bc63e186f09163 0x1d863d887b30ec1 0x194a3d8c1890a55))) (q (q (w 0x1b2c3af48b38ae2 0x1acc3e08684916b 0x22de3e187c08d67 0x22ee34288b98ebe) (w 0x1f0c38548bd8a56 0x1dd635687748e17 0x22dc3d748bf8aba 0x22cc460c685116f)) (q (w 0x23161ed88969187 0x1f0c3ca48c7880a 0xd8a465c7c11193 0x1b52217c42f086a) (w 0x1eb43c644358d62 0x6cc2df86db119b 0x16fc4668726919f 0x85c12f45bf86b6)))) (q (q (q (w 0x2346135834a919b 0x1f32469c7cb0d09 0x1b5636a86850d62 0x235637a879b0da1) (w 0x5ba46bc3211021 0x231c20348d9827e 0x236e101824a918f 0x23760c481850fb9)) (q (w 0x14ac46fc6510bd5 0x1c643af87950696 0x238e15b800891c3 0x1bf2472c4390809) (w 0xac436b86fd8f6e 0x10b41b148e78366 0x16a2474c399070e 0x5ba475c25b00b2))) (q (q (w 0xb4415c48ed91aa 0x23be11a867c8573 0x6ca478c70b0e31 0x17d2352c6a50dba) (w 0x170c2d246dd8b86 0x23d617981ba91e7 0x14ea47bc4d70255 0x85400448f989aa)) (q (w 0x23f621b853a91f7 0x1d8a47fc70705e1 0x1c7e38f87638eca 0x14ea39fc79b0e7d) (w 0x1a643f949018886 0x1d943a049038fde 0x241645a85288e83 0x241e3de87bf0e35))))) (q (q (q (q (w 0x24260a081430011 0x1d7c3a9c7c30ea5 0x1c3e357870e9217 0x1b34386c7bf0e19) (w 0x1c3e3878758921b 0x1eea487c68d10f5 0x1aac39549118ea6 0x2456370835b1227)) (q (w 0x144448bc43106c5 0x246629b853b0a2a 0x1a1248dc37d07fd 0x10ac29c47c78f8e) (w 0x135426783630a2a 0x14441b1491d9232 0x8e41a9491f8a2a 0xbe447a49218d02))) (q (q (w 0x12fe25f88b091eb 0xd8a37ac6ad0de9 0x6ac48e48b18856 0x135426788b09247) (w 0x422492c5370a72 0x1ecc3a6492781b6 0x1244494c6cf0e9b 0x1d263e187489257)) (q (w 0xd4a37cc6b10df1 0x128c41747c384fa 0x1ef2496c8251046 0x1abc369492f8f7e) (w 0x208448e88308d5f 0x24c613e81ba923b 0x1b82499c72306b5 0x24c2355c1b30d56)))) (q (q (q (w 0x8cc18a46e18502 0x1b640d94931869e 0xc5c02d83148db3 0x1c7e38f8348926b) (w 0x16a249bc21704b1 0xa241a74939842e 0x24f6221891e9277 0x1d2c49fc7bf0ea9)) (q (w 0x250e1ba84049283 0x20aa47bc2fd11ed 0x214a49ec831127a 0x1b424a2c68f0d2e) (w 0x1a1c43c49478e7e 0x1a5443c49498d16 0x1a44429494b8d1e 0x1a4c43c494d9092))) (q (q (w 0x20924a6c94d0d32 0x21924a7c82f0d22 0x207a4a8c81f0d32 0xd4a4a9c8250d32) (w 0x16404d4955851e 0x5c24abc40507fe 0xc8440a49599256 0x227c3e0495b8646)) (q (w 0xcdc3e0c6850692 0x20ec190880c913f 0x257e2b8855a92bb 0x3d2454c8a902e1) (w 0x258606b848302aa 0x202a4b1c54110e5 0x85412d49658266 0x23540b84967812e)))))) (q (q (q (q (q (w 0x23a647485fa92d3 0x17e42fb83a30b21 0x1f2e3b287ca92d7 0x1b540b846d38da6) (w 0x21d4348888c92db 0xe9c2fd494b9296 0x1ab43cc496f8742 0x1e661c084048d5b)) (q (w 0x25c60da81b90605 0xaf24b9c2690695 0x25d618a831901be 0xf1a4bbc7b30f41) (w 0x16bc2fb497987b6 0x17dc1f185d692f7 0x25fe0f8897d8bf6 0xf8c4c0c5910bf5))) (q (q (w 0x260e4b585d706ba 0x19624c2c907068d 0x102420249878f5e 0x262e16883169313) (w 0x6ea4c6c63f1045 0x1c641a3498f8466 0x264e3db869a9323 0x26560d980010dae)) (q (w 0x1e7a4cbc1fd040a 0x80c12749998f7e 0x26762ff86469337 0x1dc63cf87bf0ee1) (w 0x1e7e440864510dd 0x1e7c31e863f10cd 0x18ec31f886c8f3f 0x2244321886e90cf)))) (q (q (q (w 0x190c416486790ce 0x2448c82310db 0xe2234dc69d0d36 0x15ac0e8469d8732) (w 0x1864304499f8056 0x101c34e84029343 0x268e3df86f28d3b 0xd3a478c8f1061d)) (q (w 0x80c40d49a5852a 0x10cc1b1481b9086 0x1ac63588710934f 0x16b2388c70b0f75) (w 0x19624d4c05b00ba 0x15c432c49ab8ec2 0x26be2e185a6935b 0x97239cc8c90e71))) (q (q (w 0x85c12d48c98056 0x26ce30b867e9363 0x20ba4dac5c30cf5 0x18ec2a549b7931a) (w 0xdd422a49b98c7a 0x18124ddc4070806 0x11f431c464b8c96 0x26fe3cd8786937b)) (q (w 0x18e24e0c1e304b5 0x1efc3c149c385aa 0x271e30b867c938b 0xaf24e4c4330809) (w 0x17c42ea49cb85aa 0x1e7c2a08866939b 0x273e2d7868090cf 0x16643d087b30f09))))) (q (q (q (q (w 0x1ac418547a18c0a 0x27462c285f48617 0x17ea3c1c9a30f05 0x120434049a384c2) (w 0x1c8c3db874693a7 0x1cce3db87328e8f 0x17a24eac4370a69 0x9a43f149d784c2)) (q (w 0x206611f826b1032 0x17a24ecc5b10ced 0x1ecc3b949db8b62 0x277619688048ee7) (w 0xffa4efc47b06c5 0x6e415149e186ea 0x17e40f6859093c7 0x11f41b149e58bea))) (q (q (w 0x12ec260836293cf 0x27ae269836293d3 0x195a4f6c39b06c5 0x6d414f49ef8952) (w 0x86412f429f8542 0x27c64df859c8543 0xffa4f9c4311161 0xa741a949f5886e)) (q (w 0x1c8a4fbc1b70372 0x1c8e1ad80011326 0x6ea15cc2b906a1 0x7a4181499383d2) (w 0xd8a4fcc35306a2 0xf8429b49fb8886 0xd8427089fd8a76 0x11141b149ff86ba)))) (q (q (q (w 0x245648a81b29403 0x280e29c83a10a6d 0x2152502c47d0cf5 0x149a503c68b0d32) (w 0x1094295471f8e3e 0x282e03d87d29413 0x3f40b64a0d902e 0x15a62b4854a941f)) (q (w 0x14e2508c7bf0d99 0x195a509c1ad087e 0x186445bc685116e 0x22ee45d8526942b) (w 0x13bc50bc93f0f89 0xbb40884a198d0a 0x19142a5402f805e 0xed43914a1b8c86))) (q (q (w 0x68c22743af875e 0xd841af85350a6e 0x28761f385d6876b 0x166250fc2950bed) (w 0x160c2fd4a218b62 0x28960ce83509447 0x1d52513c3231061 0x115c39147559422)) (q (w 0x133c1b14a1188c2 0x15bc2fd4a2989aa 0xbac1a5865904c2 0x27ae26689ea9457) (w 0x13ca4fdc43d13f5 0x28be1d98a2d8266 0x17ec2fa82391439 0x1e1c3cd8756943b))))))) (q (q (q (q (q (q (w 0xc523c3c59f09de 0x22d42954a3185aa 0x5b2519c16f116b 0x13f42794a358262) (w 0x27064e0825e946f 0x28e602e80550805 0x149a51dc189103d 0x5ba51ec4f11216)) (q (w 0x1cda369c6850da6 0x41dd86a90e2e 0xef42e485a4947f 0x15cc21085e49483) (w 0x290e2e381ba8ae7 0x2916247892902e1 0x5b2523c8b502d9 0x1044295492b9256))) (q (q (w 0x1a143e5874e9493 0x292e3e286848f97 0x22ea526c50b1175 0x1efc3e24a4f89fa) (w 0x19c43dec6850f7a 0x1cae395835a8f8b 0x1d3a528c7bb0ce5 0x1ac43e6474f8eca)) (q (w 0x2956342831114a7 0x295e201802507fd 0xd4252cc32d0619 0x295c1c44a5b8356) (w 0xb243124a5d87fe 0xf9c1f185348c4b 0x232e465868494bf 0x6ea530c5710aad)))) (q (q (q (w 0x1c9c1ad4a6385a2 0x2996314867a8e4f 0x2972533c13f0621 0xd8c4f98a69877a) (w 0x29b609f84f294d7 0x1ba2394c72906b5 0x1ba60e1835b1226 0x194a489c22f0b7d)) (q (w 0x1ea43114a6f8ec2 0x15740ec85808c47 0x115c1d74a718aae 0x1d1c1ad4a7388c2) (w 0x1d663b287588e8f 0xf12529ca530d09 0x29d62d385a500be 0x6ea529ca530619))) (q (q (w 0xa440dd4a77851e 0x1a1445c85288523 0x13c253cc4fd1173 0x14ea50bc685142e) (w 0xfc253dc53908f6 0x3740044a7d86d6 0x1c46388867481bb 0x5ba53fc5830be9)) (q (w 0x1a3c4594a8180fa 0x1ec634c87b09167 0x282247bc1ab11ed 0x144c1da4a838d2a) (w 0x1c7e34c871e876b 0x238244fc68d113d 0x1a9c00048e18d26 0x1aa635480008d4f))))) (q (q (q (q (w 0x234fc69f0001 0x1a8c00046a18d42 0x13e35b804e8003 0x6ca069c6bf01a5) (w 0x1b6c0d946a38dae 0x6ce36f81b28d6f 0xd6a167c705059d 0x1f34342435b8e4a)) (q (w 0x1a163e486848d7f 0xb3a027c7bf009d 0x1ecc36242cf8f7e 0x34e3d980d28d8b) (w 0x1b2235ec79b0d79 0x1edc3b446c98eca 0x1b6e3db872c8daf 0x1baa36fc7b70dc5))) (q (q (w 0x1ee439a46e38f6e 0x1a7e3dc869e8dd7 0xd6a36cc7b90db1 0x1eb4350435b8f72) (w 0x1ade3d686b68d43 0x1daa382c7ad0e4d 0x1e4c3a247258f26 0x1cb63c9877c8e4f)) (q (w 0x1ad2000c7930001 0x1d7435346b58eba 0x1ca63ae87288d4f 0x1aa2381c7170e05) (w 0xf8c4e646a98e2e 0x1cd63458a4e8e2f 0x1ca23a2c68b14f1 0xfda24ec4a7093a)))) (q (q (q (w 0x1cfc27a849302d2 0x1f1c342893f0e9a 0xecc53e44a79496 0x1d9649f873a8ebb) (w 0x175c11c81b51301 0x29623b5c9e50ed3 0xc841a3477d826a 0x1e6e1f385f88f27)) (q (w 0x24523d6c3931229 0x8823d9c5750aee 0x38418b47b780b6 0x1efe35987188f73) (w 0x1f2614782950375 0x5ba3e6c5cd13c9 0x1641e34981928e 0x175a4e6c40507fe))) (q (q (w 0x293e2fa85fb0472 0x296608080ff0d51 0xcd43554a7982e2 0x19dc48884f294fb) (w 0x24461968505026a 0x1dba542c505145d 0x68c29c476f8d52 0x2a2628b843f150f)) (q (w 0x1aaa545c0570441 0x22bc32c4a8d83be 0x9842b788af8696 0xfca547c5f90bea) (w 0x1f420c89819302 0x2a4e0998a0e9523 0x5b254ac5cd0d01 0x1cf254bc8d30d5e)))))) (q (q (q (q (q (w 0xeba54cc60512ee 0x1d643bb4a9b88ca 0xecc1b5855709de 0xbd417d81ba8eef) (w 0x2a7e3df8346953b 0x1012550c75509e1 0x2a8e02c80030712 0x2a9e52e8aa5878e)) (q (w 0x19d43be860109e1 0x2aa630086748efb 0x17624ebc5af13ad 0x1694555c5ad046a) (w 0x3f40bf8a44955b 0x1aa43c04aaf8952 0x2ace2e18a749563 0x8c42de87290f1d))) (q (q (w 0x16ec2dc89148f1f 0x1aa43988372956b 0x2ae6317867e956f 0x1df628281350ef9) (w 0x2aee099850509e1 0x2af609682a5062d 0x5940b080d701e5 0x2b061ee85a4957f)) (q (w 0x2862233c74708cd 0x7842be47478766 0x146c28e83628afb 0x2b0e35587909433) (w 0xd1a502c47b1409 0x16c433841998332 0x16f63c685bc958b 0xd4a563c64513c9)))) (q (q (q (w 0xe642fa4ac98532 0xe8c2fb4acb873a 0x3c1fb4acd8bf2 0x1692567c36d0922) (w 0x189432c4ad18a8e 0xf3c1f846258ca6 0x15f432b4ad387aa 0x1db42a1457d8ca6)) (q (w 0x17ac1ec891295ab 0x1662489c5710bca 0x1e0256bc3d9079e 0xb540dd47818d56) (w 0x2b6e30685a695b3 0x5b256ec6df0385 0xe9c36e4905920a 0x2b743514adf8742))) (q (q (w 0x2b860a1831895bb 0x1f02571c9fb0a71 0xdac2464ae58646 0x2ba6327867495cf) (w 0x2bae57184bb0a6d 0x1b7453a85850a95 0x35407a4aed8b86 0x22da06ac1290256)) (q (w 0x2a840b640f59366 0x1adc376820a9543 0x2bc62e6867a95df 0x2bce23180ff0925) (w 0xd8a57ac5c50b49 0x12f41b14af78b12 0x13441b144c7898e 0xf8444b44d189b2))))) (q (q (q (q (w 0x17142fa44d988f6 0x2be617f81ba912f 0x265257dc323068d 0x18c433f4afd855a) (w 0x1a8c371820895ff 0x1f1c4bb86049603 0x156e2b7855a9607 0xa6a582c6310375)) (q (w 0x27ec36e4b078466 0x2a6e22d8a9a9613 0x2b9a585c4090bf5 0x27ec44b4b0d88be) (w 0x1f2e3e58b0c912f 0x19d2586c4090bf1 0x16bc33e4985930a 0x2c46314867c961f))) (q (q (w 0x1df2589c5cf0cf9 0xe6c52e477d865a 0xd641b94b1587fe 0x31c3548a3f0e62) (w 0x13bc27880170096 0x1bea1acc48f091a 0x2213dc27b0db2 0xeea37dc093011e)) (q (w 0x189a398c9330e66 0x1cce302860b058a 0x19f258bc62f06c5 0x2ae41b14b198b96) (w 0xa400f81269637 0x5c1b9401f8712 0x1a02014c48f091a 0xd621b9c3630b92)))) (q (q (q (w 0x15c201435988be 0x2bd61de8af4963b 0x149a58fc6190ce9 0x1cbc1b847618ec2) (w 0x2c862ac835b0032 0x1482591c35b0e5d 0x9dc3554b2586be 0xd942ab4b2784e2)) (q (w 0x2cae0d083509653 0x277a311c7290c45 0xa3447a4b2d87ba 0x13ca597c35106a6) (w 0x229a598c8d30eb2 0xf7c2fa48a7877a 0x2cd61de83fe9667 0x27824d3c42d134d))) (q (q (w 0xd7453449e18866 0x2b7c502836294d3 0x7a42fd4b378b86 0xd741b084da9673) (w 0x2cf61ba89cc9677 0x293a3b4c3df0ed1 0x1da44f24b3f9666 0x287e2c38a1e8ed3)) (q (w 0x1d7c3a4875306b1 0x4f439843598a4e 0x2d0637f82ae8e93 0x1ea25a1c2a50c15) (w 0xe542ab4b458e52 0x2d26103859e968f 0x14aa0ecc1d90385 0xd842ea4a6f94de)))))))) (q (q (q (q (q (q (q (w 0x2d3622f848e9697 0x17aa5a7c45f0919 0x238c18b4b518ae2 0x291622f8a4496a7) (w 0x25042494b5581fa 0xc3a5acc4ef16af 0x247c1b9470f8e1e 0x2d6e1cd89cc86e7)) (q (w 0xd741cd8adf1399 0x2d7e269891e96bb 0x19fa5b0c53b0a72 0x18b433e4b638c5a) (w 0x2d9e358830e96cb 0x2da61b183e70be9 0x27aa5b5c5cf1539 0x1a9c3d44b6d8856))) (q (q (w 0x19ec33285f496df 0x8e433e46658b9a 0xa4c14681ba96e3 0x2dd609a84f096e7) (w 0x205a2d5c6110b55 0xbac417461184ba 0x2de610b831a96ef 0x205a5bdc3371061)) (q (w 0x15ec55a49b19362 0xcc41a3457b8af2 0xb2433a4b7d85c6 0x1a8a5bfc331068e) (w 0x205a5c0c26304ce 0x4f43534b83842e 0x144c1b14b858272 0xb841a34b878a2e)))) (q (q (q (w 0x99c0d94b89863a 0x14443404b8b84c6 0x2e3e048825c971b 0xc625c8c28b04b5) (w 0x25440b4b93842e 0x15842f9825c972b 0x27040e8825e972f 0x2e6e28288009733)) (q (w 0x97a5cec047147d 0x17fc2b44b9f8056 0x2e8613c87d28ad3 0x27aa4acc0fd12b1) (w 0x9725d1c4cd112e 0x5d41a94ba58516 0x149c48584ee974f 0x13d44a0848c9217))) (q (q (w 0x2ea615a83149283 0x16b42d383df0789 0x137c1af84e29757 0x138e5a2862489bf) (w 0xd52312c4390a71 0x1faa5a2c29305f2 0x5d45978bad8306 0xd425d7c189103e)) (q (w 0xa341a94bb185e6 0x2ed615b83169767 0x117c40e8bb7905a 0x5cc2478a6d025a) (w 0x234c357874f0eb2 0x24c1d6800901fa 0x10141ff8075011e 0x20bc411839b0d0e))))) (q (q (q (q (w 0x20c44f589e906c6 0x126453d85191512 0x189427b84390a76 0x2ee60ba8baf104a) (w 0x100c20283dd13d9 0x2eee0bb880093db 0x2cbc3f54bb99772 0x28a25dcc1751772)) (q (w 0x20043f58bbd9512 0x2ee440f817b0302 0x2ebc41284390a76 0x5040af4baf82ea) (w 0x18f4322892c9773 0x2f0634c88d2977f 0x26de25a84a5136d 0x1642075c0eb1771))) (q (q (w 0x157c1ce8a5d0c7e 0x9ac2b888ae9773 0x58406b8164915f 0x2f0e11c868082c3) (w 0x2aaa5e2c1e703a1 0x9622a3cad10a8e 0x37c18a4aab8392 0x13f42944bc78632)) (q (w 0x2f2e320882c9793 0x169a5e6c13302dd 0x1540044bcf9372 0xdfc049840497a3) (w 0x2f4e21983fe8127 0xc5a3b8c7710c09 0x845e84bd5857a 0x2f5e478834897a3)))) (q (q (q (w 0x19ca4bcc9790809 0x8a44ca4bd98b6e 0x2f7610a831897b7 0x2f7e41c820310e5) (w 0x2f8614e81e906a1 0x26523c1c7830b39 0x20a20dfc1c1037e 0x2c8c1b84be38406)) (q (w 0x2f964cc86089647 0xd3a5f3c6f90491 0xde44e44be9851e 0x2fae1ce84049393) (w 0x27ca527c433149e 0x14dc29d8bed8a26 0x2fc6596853897df 0x109e1ad8743084d))) (q (q (w 0x247a5f9c5d30d01 0xe741c44bf586ee 0x18c032899497ef 0x2fe62c485f480cb) (w 0x2fee2d383df0b59 0x2ff6044807b0fb1 0x25b25ffc4190bd5 0x237440f4c018112)) (q (w 0x300e285852691bb 0x148a602c5c70b4d 0x301e29a853b02a2 0x1bba185c30b0d7d) (w 0x302e1048c098d4e 0x16bc606c4f70d01 0x13cc3b283f2981f 0x1545e380089823)))))) (q (q (q (q (q (w 0xc6412d82590046 0x11aa60ac20f1827 0x120431c446b88f2 0x6ea60bc6810cfa) (w 0x1d8432b4c19841e 0x7a40f282588ec3 0x11a623c84689837 0x169a23cc9d30c71)) (q (w 0xb4418a49d38b96 0x11e623c8636983b 0x18de20b842510bd 0x307e40984b50fd1) (w 0x2002610c9fb0bf5 0x170c2fb4c2389fe 0x309e1d983f0984b 0x592614c3b307e5))) (q (q (w 0x30ae28b853907ca 0x2f52616c4fd1061 0x7a44c74bd59316 0x30be1b58820931f) (w 0x1752618c36b104d 0x19f410b8c3387ce 0xb6460e8c358cfe 0x2eae10b8baa986f)) (q (w 0x15b261cc2170b59 0x148a61dc6410a9a 0x280c291c35d06be 0x30fe17d8354987b) (w 0x185410b86410a91 0x2ed65da80e1178e 0x30ce33e8c330cfd 0x126429b4c4185b2)))) (q (q (q (w 0x96410b897c9887 0x30de61b8350988b 0x11a630a864308d1 0x28020e3c1c7171d) (w 0x9c12e443f887e 0x8d40dd4a018042 0xa1413f81ba988f 0xf8448f85209893)) (q (w 0x3052625c4811432 0xf543d64c158472 0x179411681db058e 0x1a242f386730ce2) (w 0x11441ae84528f5b 0x114e20a852888a3 0x313612e80570445 0x7a40f281b51836))) (q (q (w 0x313e2b885e69837 0x3241574c5184d6 0x170c3404c538582 0x19f4625868098ab) (w 0x315e318867c9897 0x14d262cc2fb069d 0x170c33e4c5b93f6 0x317e1d984f298bb)) (q (w 0x155a630c44706c5 0x80c2cd47718ee2 0x10e404a840298c7 0x21ec348889498cb) (w 0x243c42449499292 0x22fc342490f940e 0x117c5ac48bf8a82 0x2cc609a8b30940f))))) (q (q (q (q (w 0x2d6641784a90fd5 0x1fca633c3a30b25 0x21e2634c4a30952 0x31a663487fd094a) (w 0x21bc43284b50fe1 0x9f41a747f198d2 0x15e02b825890df 0xd8428885d50d05)) (q (w 0x23ae10c88ea98d3 0x240202bc05704b9 0x2ff2635c35d1452 0x972636c4370892) (w 0x293a637c1ed03ce 0xf1c44c4a4f86ba 0x162c4be4c7186ba 0x31d617e8a5a98e7))) (q (q (w 0x6ea63bc35d1399 0xd4263cc1e51316 0x85c5184c7b85fa 0x20ac20a882098fb) (w 0x3206098880098ff 0x320e29c84bb13e5 0x2082642c9e90a75 0x3f43f54c878112)) (q (w 0x1cac04086a89913 0x323631983629917 0x11aa38bc2390e2d 0x6745d8446b81c2) (w 0x2d160d38b449763 0x276a647c19d18f5 0x10cc5fc49db8d12 0x2c7e3438b1e9923)))) (q (q (q (w 0x2a4a4ecc68913b1 0xe845ae4a9382ee 0x2d763438b7c8743 0x3142229c69508a5) (w 0x1a640cc4b7d8d1e 0x2b1e31f8ac68333 0x30da4f6c47b13d9 0x6d46394c378372)) (q (w 0x230e34788c298a3 0x261250ac6871429 0x1a345bf49858d1a 0x29be3488a6e96ff) (w 0x28aa547c693151d 0xc0504a2b8d26 0x14083409f813e 0x1a542b940a1820a))) (q (q (w 0x41e15b8bb4820b 0x2bb215bc4d913d9 0x1a34572457386ba 0x22be34b88ae95cb) (w 0x1f02489c68f1225 0x8d42ea4aed8642 0x1a8435d808a976b 0x159c309854a8d43)) (q (w 0x31ce4b8834e8d77 0xf1a4e1c60f1385 0xa2c6104c9380ba 0x325e2d88830992b) (w 0x156264cc63d104d 0x158c5e24c9b8a82 0x8d411145638056 0x327e2d1805f193b))))))) (q (q (q (q (q (q (w 0x327612c80571939 0x3286431836b1105 0x2502651c05f0d39 0x25062018365075a) (w 0xbbe36c870705dd 0x872383c0470d4d 0x32962d385a500be 0x15fa653c6e50385)) (q (w 0x106442c457f8f02 0x25c00447818fba 0x32ae1968b1e9953 0x17662d38bfb0bb1) (w 0x219643b8b4d10c9 0x167a656c3b309e9 0xd7c1c34caf8766 0x32c610b8c12870f))) (q (q (w 0x6c2659c0db0289 0xecc4144cb582a2 0x10ec21b81b0996f 0x1ce1f480729973) (w 0x1a0265dc2ed1229 0x11e45894cbd8b9e 0x145c4f444798b9e 0x33060d68350997f)) (q (w 0x2c02661c33b0365 0x1a9438942298452 0x26446484068e27 0x331630c882e9193) (w 0x331e17d8281069d 0x1740a24cc98376 0x208a665c319178e 0x24e44144ccd96b2)))) (q (q (q (w 0x2c52667c5af0b62 0x15c432a4cd18a66 0x3356593872a99a7 0x19f2620c1b91881) (w 0xc0c1ae82d9176a 0x18e266bc1f10b26 0x2d2e6198c171696 0x117c3bb4cd985b2)) (q (w 0x1a1c3de8b1e8eef 0xbe40d5835499b7 0x337e3a083f699bb 0x236a3bbc5410eed) (w 0xeb440e82030f06 0x338623d85208f07 0x5c42cd8c8910cd 0x1bcc37b89c50d5e))) (q (q (w 0x2d543f646f38496 0x80c18c8841106e 0x2ff441486f303ee 0x33840a88c77102e) (w 0x19fc23d83630736 0x18fc24c84d113d6 0x1c5c2f7866b0c76 0x19f42d785c30b9a)) (q (w 0x24ec324835102ea 0x2c141a7829904c2 0x1bce1a7828f134a 0x2a7437946f796d6) (w 0x17dc3338b1290cf 0x1bdc433828f0de6 0x1fac2528b548de7 0x2f8c40e46f7904a))))) (q (q (q (q (w 0x2c1634888b890cf 0x5940af805100e1 0x2dae34888bc80a3 0xc011822304b5) (w 0x31de099880297c7 0x208a5f1cbe303a1 0x2082644c7eb01fa 0x2362670c8291852)) (q (w 0x235603d824b11aa 0x17ea5f3cbe70d7d 0x1a243424ce38876 0x339e04483f699cb) (w 0x934124804517b5 0x274e10989d299d3 0x2532675c26b0691 0x18d2487c90f0c62))) (q (q (w 0x1d3c432463588fa 0x9a403d88a890cb 0xdac1d9887c9153 0x20a2676c3f507e6) (w 0x1a4c44648db91b6 0x145c5144cef8d2e 0x33ce143835299e3 0xfd257cc2f715f1)) (q (w 0xa642fc4cf586d6 0x1c3c2794cf78b86 0x33e603d816e8e1f 0x1ca246ac20311a9) (w 0xbac0cc4cfb8a0e 0x29f61988a7c8333 0x1caa67ec0450419 0x93267fc5090a0e)))) (q (q (q (w 0x292267ec24919fa 0x142467d4a498962 0x15fe0f0857e99f7 0x92412580110389) (w 0x1360268b00838b 0x1c6c49784fd13b1 0x1342cd4d018692 0x1b7c0e2404d9442)) (q (w 0xf642df41c58d46 0x1b7e4df859a8b7f 0x340e25584b11569 0x1acc3dd8ae91175) (w 0x1a6a4c8c6b31322 0x1adc2de4ae98276 0x16c436f8ce48b7b 0x339622485f88d6f))) (q (q (w 0x25ea5b3cb670d7d 0xef42d4497b8ade 0x10e429d4d058b8a 0x10fa5decbbd1a0f) (w 0x342629d85370a26 0x2ffa685ca891452 0x165c2794d0d84f2 0x10945e445978cee)) (q (w 0x9841a44bc98d12 0x3446168893a9a1f 0x14da11bc23702b5 0x3a40844d139452) (w 0x335620d8cd49a2b 0x2a04517c755145d 0x2f160118bc49a2f 0x189a68cc9f30a69)))))) (q (q (q (q (q (w 0x1624610447388e6 0x2b8c26685368c4f 0x347623f81649a37 0x14dc29c84cf087d) (w 0x3486314867e9a3f 0x306a691c2f314b5 0x334a60dc1f1184a 0xd942ad4d258d1e)) (q (w 0x15741c885808ab7 0xf9c1b14d278ab2 0x338a1f3c5f912de 0x4dc5744d298532) (w 0xd42695c6a315d3 0x80c1854d2d85ea 0x27cc4f5853a8617 0x27aa697c5130a2e))) (q (q (w 0x34c629c853b0a2e 0x182a699c62f134d 0x1a9a239c60708e6 0x19fa69ac0850102) (w 0x18743554d378c56 0x34ee2e185f89a73 0x1892543c449150d 0x11ec1f34d3d835a)) (q (w 0x1854070846887cf 0x11a621b85fa81c3 0x14da30ac91f0a6d 0x1d4425c46698cd2) (w 0x8e42d444b986b6 0x9ac68047518466 0x2bda680c6990646 0x17462fc85fb0ba2)))) (q (q (q (w 0x306a220c44118c1 0xb6433e4af7850a 0x31862a0860a9837 0x17e469fcacd1895) (w 0x350e17488ce9a83 0x17026a2c44713a1 0x111c2fd4ac39586 0xeb42004d478b0a)) (q (w 0xf443c885c09a93 0x292c4e2859e8f23 0x353604488d89a97 0xd8a6a7cd351715) (w 0x27ac29b4d518b1a 0x3556222891e9aa7 0x20c268fc1a91a3d 0x13f444a4d578e6a))) (q (q (w 0x356e107897c9ab3 0x20b2570c21515c1 0x102405e4d5d91c6 0x358604c825c9abf) (w 0x20aa6b1c89d02dd 0x18426b2c1bb0b16 0x98403a81bd048a 0x35a62c585fa9acf)) (q (w 0xd2a6b5c3650801 0x1c4c19e4d6d84ea 0x1c4e27e8674867b 0x5ba6b7c09904bd) (w 0x1a2c4184d71941a 0x35d636a8bcc9ae7 0x18dc3ec84150fc5 0x1f6622f8aba8c6f))))) (q (q (q (q (w 0x25b26bbc0851709 0x1a2443a4d7980fa 0x35f627e85269af7 0x10ec2c582970bf5) (w 0x2dde5bb87ea9aff 0x3f46c0c08902e1 0x361613587c09b07 0x121e3ac848709e1)) (q (w 0x322a465c8cb0bd5 0x119423783cd010a 0x10d427884f3179a 0x1afc45d893f0726) (w 0x4cc27f8a4b1172 0x40c34f86c09917 0x22342e188868207 0x361e1b28b4e8d83))) (q (q (w 0x2a5a6c4c43b151d 0x121e45d88d3090e 0x2a5c3a784e9091d 0x2f1a6c5c8d31176) (w 0x363615e80070442 0x363e18a89350441 0x364605e84091209 0x5126c9c4fd0fcd)) (q (w 0x1a6c3c54d9580aa 0x36665178bcc9b2f 0x121a6cdc2e914f9 0x4fc54b4487827e) (w 0x1abc12188d89b3b 0xc8c4698ae516ce 0x34fc69d4d9f827e 0x368609c87229a7f)))) (q (q (q (w 0x19c433a83d70f1d 0x24fc1e684f28ceb 0x1e3e27d8a4b1172 0x368e00180050289) (w 0xd2a6d2ca7d19fd 0x4fc40e4da78f7e 0x36ae035815c9b53 0x121a6d6c26911a9)) (q (w 0x206c4434daf89fa 0x34fe2e18d3e9037 0x338a6a6cd4d1039 0x367a6d8c2970b1a) (w 0x1a5c6c24d9f8d1a 0x36ce2d083149b0b 0x4aa6dac2b5062d 0x1a9c3844db781de))) (q (q (w 0x18b42b942f185e2 0x160655885808e13 0x20126dcc4590e45 0x80c5334dbb82fa) (w 0x36f62e68a7e94cf 0x117c5a6816709e1 0x4f41dc84f482cf 0x20c454288009b7f)) (q (w 0x20926e0c8211052 0x4c40b74d739ae6 0xecc0998a909b87 0xd4c17c8a769523) (w 0x29de53b83529b8b 0x28926e3c2f905e6 0x37165d8819d1b8a 0x20ec41f8cd31085))))))))) (q (q (q (q (q (q (q (q (w 0x5f40c387d099a7 0x372e0dc8c329b93 0x223a6e6c1a706a5 0x22126e7c6950d16) (w 0x28926e8c83f0406 0x6e414e4dd391ea 0x4c45404dd5836e 0x23645e688029baf)) (q (w 0x3206640881c9bb3 0x202a476c8ed0495 0x24d40a24ddb82f2 0x60c3f74935862e) (w 0x35344104ddd8312 0x129407e8d8a9a9b 0x60c0be87e89b17 0x37861b5887e9bbf))) (q (q (w 0x30fa6f1ccb90bf1 0x2f326f2c2930342 0x379e40a88630112 0x2b226f4cbcd1009) (w 0x11dc2714deb8342 0x11e60dc847889c7 0x2282652c5c31949 0x22f2494cb4d1252)) (q (w 0xd3411b4ded882a 0x37be0d08bb2846f 0x2222272c36109c9 0x261a6f8c8450406) (w 0x2dc461949878d66 0x37ce2b8898696e3 0x138a1bec37d118d 0x230c3d7841b0842)))) (q (q (q (w 0x15c43598b6b1176 0x37d611c829c89c7 0x232a6fbc19d06ad 0x16c43e24df98ae2) (w 0x1fa425288089bf7 0x324e1ee8c929bfb 0x3432039c23b00e5 0x1bcc23c4d0d8d2e)) (q (w 0x296e17c8a5a9bff 0x313a468c69711a1 0x144433f4c4f8d1e 0x2ef60cd8bbc9c03) (w 0x342a313c35f0c4d 0x6144544d0b8336 0x2a460bc8a909153 0x29225e8c0db17a1))) (q (q (w 0x1a2c3894a498d22 0x380e3158e008e27 0xfca645c17d1915 0x8cc1104e05882e) (w 0x14ec53d84e09c0f 0x144c68e85369c13 0x382e0bc8bcc9a3b 0x2b8a706ca290a75)) (q (w 0x2362707c537099e 0x3822708c8d30d5e 0x33d25adc53b16b6 0x27fc5ad4e138832) (w 0x313c3cb88b293ff 0x20dc25188388f2f 0x22ce0008b40906f 0x2d066e48ddb0fb9))))) (q (q (q (q (w 0x1f7a5adc1771015 0x100a6e4c87f04da 0x38562d48ddb84a6 0x1eb270bca810fc5) (w 0x4c41864ab5956a 0x32ae2828caa9c33 0x14ec29c829907cd 0x387648f86809c37)) (q (w 0x96270fcb0f189d 0x20dc4214c4d989a 0x38861408354906f 0x14e41a987170d01) (w 0x61c5414e238a32 0x389e1b28a609c4b 0x35aa714c2eb115d 0x66c0ad4d6b8812))) (q (q (w 0x36ee0c48dba9c57 0x1aaa233c0cb08cd 0x1efc4b94e2d863e 0x2c7602f8b1c92e7) (w 0x3182046c08d1721 0xba46b64c6188be 0x38be3e683629adb 0x279223cc4791949)) (q (w 0x27341ff835d07be 0xd842168e2e9c63 0x38d6103830e9c67 0x49a71bc2d50cfd) (w 0xffa71cc39b073e 0x89c4734e3b934e 0xfe61fc83c491cf 0x36e271ec0951721)))) (q (q (q (w 0xe7c551446388c6 0x23c34e84050176 0x694711439f8876 0x97c0f48c189b73) (w 0x247c29a4e2384ba 0x12ec2608e2e9c7f 0x1a02720c4370986 0x27a2721c9e907c6)) (q (w 0x17144f44e45877a 0x1304722891b13ca 0x380c4f94e4793aa 0x392e1ba891e9c93) (w 0x11e2726cccb0b59 0x34344154e4f862e 0x2e62686c8210fa6 0x18ec4ba4e51842a))) (q (q (w 0x1a3c343888e9ca7 0x395e64e85f89cab 0x39664108a810fa5 0x396e410807d0fa5) (w 0x397634386891119 0x397e0c2817b0fa1 0x1d54730c13f09e1 0x28ec4124e639142)) (q (w 0x21240c087f29477 0x399e0f881ba9ccb 0x39a640281770fdd 0x147a735c1810fd1) (w 0x30fa28fc35d06be 0x1d5462f4e6d852a 0x39be0c488248eab 0x1f4a3cdc3e10f35)))))) (q (q (q (q (q (w 0x111429d4e719bd6 0x11d420886229ce7 0x188e72a889488eb 0x388272ac17b1cd5) (w 0x2ec43e181bb05f2 0x6a429d42f9833a 0x33bc4274e21888a 0x36ec4124945928a)) (q (w 0x2b362e18acc99df 0x2c926ddc2eb0205 0xb8c3514b2586ba 0x1a5434c884e9cd7) (w 0x39de6ee88249ceb 0x39e6430868f10bd 0x39ee42c869110c1 0x80c40d869110e5))) (q (q (w 0x20ba73ec305102e 0x39ca73fc82b0d1e 0x312c4f24e73835a 0x4fc1864e818b86) (w 0x33ce0d08cf29d07 0x213a742c4c1123d 0x2ddc1a548d791ae 0x30fe1498c3e9d0f)) (q (w 0x345a744c1331001 0x39547344d178266 0x22245178de69cab 0x2002517c863102a) (w 0x188a6f3c81f02f6 0x2f3440046239cba 0x39a655d88069cbb 0x39a41d98abb101d)))) (q (q (q (w 0xad460c4e8b89de 0x2b865708b529833 0x2d4e18c8c19062d 0x2b825c7c1cb171d) (w 0x1d540b74ae19212 0x30661478c728eab 0x3a3642c868b10c5 0x304a747cbfd11d9)) (q (w 0x6145404e9184c2 0x373c6bd887a9d27 0xb36166833c9af7 0x31ca6e7ce910695) (w 0x27e2748cc3316e2 0x2241fa49f793ee 0x222c37988929d2b 0x2a9274bc6950d16))) (q (q (w 0x10dc2fc8a5d07be 0xf7c32e867a9d33 0x2c6c2158a5d0a6a 0x222c3448893123e) (w 0xf744ea4e9b8c7e 0x2a8c59f83c70cc2 0x3a6c379843714ba 0x3a5e31f8e9710ee)) (q (w 0x275474dc66513d5 0x222c4498437123e 0x1a6434b868d10ee 0x2cca449ce9710a2) (w 0x2cce21b89eb0cc2 0x24aa74bca7f14b9 0x8c0e84e9d81fa 0x207c34688309d3f))))) (q (q (q (q (w 0x3a8e3a784909d43 0x3a96299834d0bf5 0x17e2753c289102d 0x13d23a8c5c70ea2) (w 0x20b2754c6cd127e 0x4d43874eab8c76 0x208439f83f28e1f 0x972756c1710da2)) (q (w 0x198c2fb4eaf813a 0x24ea331c235069e 0x96c3318eb1953a 0x314431e81d10046) (w 0xbd449d40238de6 0x8c12c86630376 0x96a011c6f318a2 0x17dc331c259178a))) (q (q (w 0x8c75885c70422 0x117c73440238c7a 0x21a242bc85710c6 0x2f161f983b319da) (w 0x117c4048a8510d1 0x8a404ca2f1d16 0x228463b40238512 0x2aec4064a2f82da)) (q (w 0x121442b8ca106d6 0xeb4277485788be 0x215c4ea89f509ee 0x2d34249849906ca) (w 0x1b34367893f0e9a 0x1bcc22f863d145e 0x32240ba81a51d56 0x215e4c681ab090a)))) (q (q (q (w 0x2a167568cb71041 0x5c4366893f1011 0x2aee0fb88ec9013 0x2022522ca451045) (w 0x19ac2f9853509ee 0x2ff44108a450932 0x368c02a869d0b5a 0xc6466582d5028a)) (q (w 0x5d418a8975178e 0x322437981ad034a 0x18fc0d58eab0bfe 0x92a404c857069e) (w 0x13dc503496992d2 0xd941d68b3313aa 0x2ff463684050806 0x20240fb896900ea))) (q (q (w 0x6b40ba834f04c2 0x18fc0d58eab1912 0x18fc411863d1372 0x32245424809902e) (w 0x84c6f18bfd161a 0x25d40ba81bb188e 0x202417d82f5069a 0x18fc0d681a5102e)) (q (w 0x6ac75585ff10ae 0xbd44ba40238046 0x1a244154809869e 0x83c54e834e90af) (w 0x1f40b848099012 0x2a1610b8e4c948b 0x12b625684b30e55 0x1012259c43d1b79))))))) (q (q (q (q (q (q (w 0xf9c29d408f811e 0x102c27d8528961b 0x31de07c86a89667 0xfcc67f804b0d51) (w 0x1ec4b44ca18a52 0x360420a88b4996f 0x11c40678722916b 0x33b60eb8248819f)) (q (w 0x12400a81d717b5 0x5bc126824b018e 0xb1c21a86f902e2 0x71667681c497b7) (w 0x1c841a58bdb0691 0x43c062816c97b7 0x23d41ab40c581f2 0x48c26c80c09b7b))) (q (q (w 0x39a605981649bc7 0x258629b89610245 0xfe2745c20314a9 0x1a546c543f987b6) (w 0x226e136889a9d5b 0x101a654cd6f1951 0x138452f497992f2 0x1ce639c83f29d67)) (q (w 0x387275ac45f142d 0x2c2275bc5c3159a 0x1d3c5a74eb99aa2 0x3af622f84f49d77) (w 0x3afe40f86971055 0x20ba760c285102d 0x2bfc0dd4ec38d26 0x365e6cb85c09d8b)))) (q (q (q (w 0xf12583c253160d 0x14c03943c587ba 0x6ba05ec403017a 0x6ea763c0ad05ee) (w 0x1a5c4244ec99836 0x3a8273ace7510ea 0x2a541b14ecb8cfa 0x2b3458385a69d9b)) (q (w 0x101471885c31d72 0x144428a891f06ea 0x251421b8e4113aa 0x286c322863f129a) (w 0x3b0c40f4a1b9d42 0xf1c6ed8220960f 0x245c6edc233163a 0x245e75085110a2a))) (q (q (w 0x18bc33581e91d91 0x8cc2f985f1134e 0x17341ee8e968be3 0x39d42f88ddb06ba) (w 0x2bc22f9cea1122e 0x39d42e685f50cb6 0x245e75085351bb6 0x19aa2f8c5f11d41)) (q (w 0x94c63781e9162e 0xa7c15184310856 0x17cc48b85f11cea 0x2c1c50d8ea10466) (w 0xd8c2888b1a853f 0x3a8473a84310856 0x18bc2e78eca8857 0x25c65145f19d42))))) (q (q (q (q (w 0x87e10f82230006 0x97403a88dd0ded 0x328a111ca1b12a2 0x17ce1108a8b0006) (w 0x1a7412b8af90445 0x17cc4b383c71192 0x17b431d88930cd6 0x10cc2f8821f1d96)) (q (w 0x18f43178a1b085a 0x3a8414f8437134e 0x212a111cb070856 0x2972215c8710d32) (w 0x2c742e68589078e 0x17c651185f90bf6 0x1bde445869710a1 0x23bc0dd82ff035d))) (q (q (w 0x14ec583866b1882 0x3a8473a85350a32 0x224e22f88469117 0x224c34b845f10d5) (w 0x124c00a8ab09127 0x1dd43a7855d14e2 0x1e1c3d187a50772 0x221443f85410c0a)) (q (w 0x177436f401590d6 0x150430287710f46 0x5434b884d1096 0x1bdc44586171126) (w 0x241c580c30c76 0xd9452b8a5d17ee 0x192458e89cd078e 0x14d428a84f703ee)))) (q (q (q (w 0xa7c11185f11cea 0x567508a1b160e 0x54061cbf51399 0x17c473a85350a2a) (w 0x286c750829f0446 0x29fc5344015960e 0x88e64889a706c6 0x2c1c111862f0cf9)) (q (w 0x3a8475f85c31436 0x213200ac015053f 0x254a2eec8730d32 0x30744ba45f1886e) (w 0x19ac2f68c4a8ee3 0x1e1e2c58b388bdb 0x17ec2e68589154d 0x1e8e69d85f91446))) (q (q (w 0xde45cc8ec71891 0x170c14d89cd0c7a 0x145448f8c910b9e 0x254c4ea88fd0a32) (w 0x17c43d180150f0e 0x1e1e7508a1b160e 0x19e4426c53512a5 0x222e75085ef0cd6)) (q (w 0x2132464c6811d41 0x2a8c4d783c707ba 0x324453f8a5d0a96 0x1e8c3c3863b1116) (w 0x2c1c50d8ea10be2 0x3af200acebf002a 0xbdc33545f1875a 0x2142426c90f0f0f)))))) (q (q (q (q (q (w 0x39d2428c8770d32 0xe8443bc94509a6 0x205a445c0151d42 0x12cc1b1491784be) (w 0x254c21b84cd14ba 0x286c00a888b160e 0x2a924b3cebf1d42 0x251421b829f1c66)) (q (w 0x222c50d8ea1129a 0x2cb43324a5792ce 0x544f58ea11116 0x1812534c96714ae) (w 0x2d343a58999138e 0x1bdc22f854101fa 0x21ac43f87f9110a 0x27ac1ef8a6514d2))) (q (q (w 0x286c7508b2d053e 0x1a5c4b3888b0932 0x295c00a84d7103e 0x222c00a84cd1162) (w 0x3a8214fc95314ae 0x5423e847b0cfe 0x251454a8ea08e97 0x286c2708a29165a)) (q (w 0x254c4b3888b002a 0x1a5c40240158e96 0x18f400a474b9022 0x1a5c3f74015853e) (w 0x1a5c435429f8ff2 0x2d5437b4847908e 0x231c1ef807514ca 0x211c74e836507fe)))) (q (q (q (w 0x12cc3a5829f0266 0x3a8426184cd13d6 0x68c0ba85350932 0x12ce00a85390352) (w 0x17e427080ad06f9 0xdf61ae83610b9a 0xe6c435c0ad118d 0x19fa445c3631a8e)) (q (w 0x25141be888b08fa 0x6a429a8ea10966 0xf1a1bec0150a72 0xd7c1b08aa3166e) (w 0x25147508e4119a2 0x12ce1be85390a6a 0x13841cd886b12dd 0x3a844a28e410966))) (q (q (w 0x5429c81a90a6a 0x117c37b44b386fa 0x3a8466883df14ca 0x283c367874d091e) (w 0x68c3a5813302ea 0x3f426984cd06c6 0x211c00a81a9053e 0x12cc74d84990986)) (q (w 0x3a8429a853906fa 0x6ec487867e86fb 0x35fc247c8c90b9e 0x541be894d1cea) (w 0x10e473a437d9d42 0x1012259c0150876 0x21ae2fc8acb015a 0x2c1c7558c89140d))))) (q (q (q (q (w 0xd9471084f71046 0x2b420183ad06ea 0x170c4e6839d08d2 0xe84480886b0a2a) (w 0x12cc1be8953123e 0x1bda445cea1002a 0x24fc27888930c76 0x13dc4238a0f0d9a)) (q (w 0x251214fc29f128a 0x4cc14f888b0c7e 0x21dc5b08e2102ea 0x222c4a283630e96) (w 0x254c28885150a32 0x12cc00a8ea106fa 0xa7e1ce89cc802b 0x365a1bec75918bd))) (q (q (w 0x1e82103c20703fe 0x25dc274873308ee 0x2b8a23bc5990f0a 0x10f44f544b3940a) (w 0xc3a274cb0712a6 0x207a115c2310456 0x145454a46f796ee 0x254c4f58b068e97)) (q (w 0x209c2a088288f43 0x14542748664908f 0x254c58387a11d42 0x199600a882089d3) (w 0x14da274c4e91d7d 0x2a623d0c5190346 0x21de22f875d0a82 0x117c1f8876509dd)))) (q (q (q (w 0x233440b476586d6 0x185648086149117 0x27ec62d86790be9 0x298a449c62f0cb6) (w 0x189c18b866b03d2 0x22c62e7891f0b12 0x2322487cc49102d 0x3a842d28ab307ba)) (q (w 0x10c34d48c9802a 0x102461383f306de 0x11dc27b87a70a6a 0x182c27a84ef019a) (w 0x1e244bb87410eb2 0x19242a085990f0a 0x14c42b940cd8766 0x251c5404477923e))) (q (q (w 0x33464c478587e6 0x19b448f8bf90b5e 0x3aac22f8ea109d2 0x3362988ebf160e) (w 0x1d3427a81690925 0x1d7439d873d127e 0x1f7a39dc3b306d6 0x1f422f873b0c7a)) (q (w 0x33429a84090892 0x3afc5838eab09d2 0x1f8458b89b4819b 0x10f4221844900fa) (w 0x11dc3f0473d8a6a 0xa2c313891e88ef 0x22403e881708ee 0x5475080cd0e7a)))))))) (q (q (q (q (q (q (q (w 0x2c1c75585ff09d2 0x13a475086151d7e 0x1a643eb40159d7e 0x18bc62e40cd8fba) (w 0x18ec3b2885088ef 0x10ac23b85dd0766 0x3a8420484410c7a 0x11de27b8ebf160e)) (q (w 0x177431d877710a1 0x17ec69d842b0ade 0x3a8427b84771446 0x11de75f828b160e) (w 0x17e42c585cf1d89 0x2c1c75f8ea10bf6 0x117c31d88508c4f 0x26d421585dd0e76))) (q (q (w 0x1024220862f0c7a 0x33414584770c4e 0x54044807d102e 0x565838ebf1d42) (w 0x54583863f12a1 0x1f431f87da819b 0x110464a88168883 0x144448f80890b12)) (q (w 0x14d4224844088ef 0x3a8400a80cd08ee 0x565838ebf09d2 0x2122066c5890bf5) (w 0x11064818ddd0302 0x4ac09480271a29 0xbfc01a863f03ea 0x2002013c58b052e)))) (q (q (q (w 0x254c0998537033e 0x540b8816f1912 0xecc2ee41f589d2 0xfdc20485350dba) (w 0x7d4368873f19ea 0x542748ea106d6 0x209c5838ebf0b16 0x18fc583863d1046)) (q (w 0x1cfc5e241f5960e 0x322420481710da2 0x7a417f85fb184a 0x18fc31e858b002a) (w 0xa5e7508ebf160e 0x17742fa840910ed 0x21444a8842b1192 0x19ac30b88930cf2))) (q (q (w 0x18ec31e854b052e 0x2c1c0fa863f0b16 0x7d675084e91d7e 0x237467780270881) (w 0x5d45838ebf09d2 0x7d40ba861503ea 0x9e75f84e91d42 0x3afc27486151d41)) (q (w 0xa442fd41f582ea 0x28642c48447109a 0x2c1c75f84e91d42 0x110467788dd004e) (w 0x3a840fa848f03ea 0x17d20fac0271d7e 0x2c1c4a985890886 0xa4675f8ea10b9e))))) (q (q (q (q (w 0x3a842e78e1d12a5 0x2fe2148c2911d7e 0x3b14288891f13f6 0x13c422f8868852f) (w 0x2f34366893f0c7e 0xa5c2e1880f0266 0xa5e76284f70a32 0x4cc09f88b11005)) (q (w 0x146433c8755025a 0x38021fbcc5b09ee 0x3a8458389530c5e 0x3aac148829707ee) (w 0x5401381f512a6 0x3a842748ebf160e 0x4fc75488d8802b 0xa4462b81ba83eb))) (q (q (w 0x3a845838015004e 0x14d420483f2802b 0x1d5436884f70e7e 0x1992013c3b302de) (w 0x236c40e4015802a 0xa5e6d18bd48523 0x21021fbc07512d9 0x2434187442b940e)) (q (w 0x19f2223c8a10883 0x18fc3d1865b0bde 0xe7c0ba8d9c88ef 0xc029825f0536) (w 0x14e00a83c707fa 0x399214dc01512d9 0xe7e0ba8ddd1232 0x100c1d680530855)))) (q (q (q (w 0x32241cf829b00ea 0x267c1b285cf0c76 0x208c17b89cd036e 0x17d42e68ddb183a) (w 0x13dc31f87a30dba 0x18c423b866b0cfe 0x205c4ba829080a7 0x1a1437a81bb050a)) (q (w 0x173c31d826100ea 0x173431f87a31bb6 0x1bd450682908537 0x35fc18d88170d0a) (w 0x6ec51c8b99057a 0x100c1e38003000e 0x18ec13080150536 0x1e8c2e68ddb0b9e))) (q (q (w 0x1b742fa80530c7e 0x202a029c63d08ee 0x5442488390f26 0x10cc2e78c4a8523) (w 0x286455c429b8376 0x14a18dc433134e 0x22e4148429b8536 0xa4616f80150f7e)) (q (w 0x25d42f983f704b9 0x102400a831b0522 0x6d421d843711ba 0x7a461281e50c76) (w 0x162c33582ff1912 0xa6c4d3862f0c7e 0x28ba148c63d00a6 0x10d4482812d1316)))))) (q (q (q (q (q (w 0xa6e20485290ece 0x209217fc63f1911 0x17b417b82ff0536 0x5414886310636) (w 0x10ec21b88dd0866 0x34cc33f429180a6 0x14e029829109ee 0x29d2148c5c31895)) (q (w 0x208214dc5a507b6 0x1741e242f780a6 0xbfe13c85e880bb 0x1a146d386ad11bd) (w 0xe7e0d283508637 0x292a1fbc74f0925 0x36fc6d0442b97ca 0x24fc281850109ea))) (q (q (w 0x292c3a3836d06ce 0x11de22f83b3094e 0x13d40b983ef0925 0xfbe21d85f882e7) (w 0x123e10b82891825 0x36aa274c9f10d09 0x2e1c70745018a2e 0x161c2fd458b98d6)) (q (w 0x83c13e8c128bbb 0x17ce01283848bdb 0x29422fac2f5069d 0x189e2d886890d66) (w 0x96612d8e9f04b1 0x388232dc4250a51 0x199668f891f09aa 0x1cee3b88235182d)))) (q (q (q (w 0x8cc11c8b110ee1 0x1d1e20a852a8e7b 0x14d433f862f13e5 0x1d760e58d6e8eab) (w 0x109432d8c0f0bd1 0xb546648b4a8ecb 0x30ca3bbc20f1866 0x15b23c4c1b90c62)) (q (w 0xfee12e85fb07f6 0x17ca3d1ca310cf9 0x177412e856d0732 0x162a2f9c5870392) (w 0x1d04469458b833e 0x1f6e319867c8f4f 0x30744c585c30f6d 0xecc27447b79836))) (q (q (w 0x202e4d58c0289d3 0x24ea420cd5b1825 0x343440f484d85e6 0x20a422f8cac90a3) (w 0x146462a48699042 0x1c243e448779b72 0x1a0475b891f127a 0x20c441585c30cfa)) (q (w 0x20740ba88d48e13 0x205c6c787d306a2 0xa2414782991836 0x24f42fc82610f92) (w 0x19f43408b8d1386 0x1a3c41586871062 0x20a400a894f105e 0x1fc0c58d989143))))) (q (q (q (q (w 0x348c40b87d30fd6 0x20043e482890532 0x1f4a458c4f710ee 0xd4c0ba81ad1a2e) (w 0x13dc43b88011162 0x25641448a0c9163 0x208c666817511d2 0xddc1bc839d1ce6)) (q (w 0xe6c1ba87eb13fe 0x2734491891f06ca 0x144449e88b11042 0x1734414894f002a) (w 0x1a3c41586871062 0x363c3c148b1905e 0xa2471d8a0d102e 0x270c4b7839b04c2))) (q (q (w 0x34f44ea847d06c6 0x16bc414894f002a 0x1a3c41585cd0b9e 0x1a1c41888b10cfe) (w 0x4c4476447d905e 0x1fc40e818b0406 0x205c6c787d30fd6 0xa2414c8d231c6e)) (q (w 0x21dc40082610f92 0x9a3c1c5cf1052 0x1f40f88ea50266 0x6b416c87d30376) (w 0x1e0c1a9834f02ea 0x22c433f847d1042 0x20c443b88010b9e 0x20bc347882b0d0e)))) (q (q (q (w 0x22844148015129e 0x152c6d18e4e804f 0x2744316847d92ae 0x33dc3e482891596) (w 0x10dc75b891f1386 0x1c2433e8681171a 0x20c443b80270b86 0x20bc347882b0d0e)) (q (w 0x19da013c015129e 0xd7414f45cf8f7a 0x191424a8e30853f 0x1f4c6eb88008cef) (w 0x1c260ba81ad034a 0x1e0e52e83dd1549 0x1c8a3dec3dd07fd 0x29b4065846f008e))) (q (q (w 0x3c3ac878f16ea 0x2a5c46986af02de 0x22e445d83930262 0x3c0ff89948e47) (w 0x2a5c0b7830f008a 0x292c38688d30d5e 0x126c250872a90ef 0x1e1603e87849143)) (q (w 0x20bc34789ad104d 0x1c643d78a2a9163 0x104c206872a9193 0xd4c4c78350881b) (w 0x236e37988308827 0x2b3421982530809 0x61c412443386ea 0x2752474c7d311bf))))))) (q (q (q (q (q (q (w 0x13dc412890393d2 0x14bc1d54905946e 0x1f021d5c531123e 0xd040c88321002a) (w 0x243675188d28323 0xb2c4ca493d86d6 0x43c0ee800d045a 0x5c4088834b018a)) (q (w 0x31619185ce801b 0x24e2087c6190f89 0x9d473541118b86 0x7761a4834704de) (w 0x24ca165ca110919 0x522e7c41d0846 0x16ac58c493986a2 0xecc3c245ab8b96))) (q (q (w 0x1e4e0bd87928f0b 0x292a006c00d068d 0x5ec44f4945802a 0x2544f68d06913f) (w 0x251e21c85390872 0x253621c84d517e1 0x341a4a8ca6d1005 0x28b44a8494d929a)) (q (w 0x1afa4a8ca4b127e 0x10d46f4495397b6 0x379c00a86bf12a6 0x1d45de8261102e) (w 0x253421c8403128e 0xa3469181ba928f 0x20fa4a3c9470526 0xf642de494d827e)))) (q (q (q (w 0x259e023869a92a7 0x15b2124c26b0491 0x1a24469437b86f6 0xd4c61b8dd492df) (w 0x15246d9867c931f 0x1526320860d0c26 0x88a306cb3705ed 0xc740d942238b8a)) (q (w 0x254e1178952933f 0x17a24d6cd630691 0xed422547398e72 0x34ec0f686dc876b) (w 0x270e03d88ec8897 0x271e28c819f0a71 0x14c421f8be106a5 0x78c46649f18a22))) (q (q (w 0x36524ffc21704b6 0xb442094a1b81be 0xea44ef4a2386a2 0xfe21d4c121024a) (w 0x13541b9405980b2 0x2dc7344373899e 0xf9e26c83e687f3 0x1c4a4b1c96310e1)) (q (w 0x276a483c349120e 0x68c6a949db84d6 0x2d824efcb871512 0xf1a515c91916da) (w 0x14545f94a2d8a2a 0x295e00a88d294a3 0x1e0443a4a639d46 0x85c2d346378c6e))))) (q (q (q (q (w 0x21cc1d989808f03 0x39f4348883890eb 0x1bcc7464a659036 0x10641fa4a699cf6) (w 0x20844f98d3094e3 0x15b42d08c3a94ff 0x287c0e485871556 0x281e1b28a06943f)) (q (w 0xc6471b81511995 0x1c5c6254a8b862a 0x2ed244cc8990806 0x2264649868107be) (w 0x97437082d5062e 0x1b862f682171866 0xf6e20383db0809 0x270a44cc62916e1))) (q (q (w 0xe8448f49c38262 0xe8621b89190a72 0x2a6673086010e25 0x1c3449f892f061a) (w 0x13f446c813f0d9a 0x2a9e04a8404954b 0x3082555c1b912e9 0x2aac2ea4ab99aa2)) (q (w 0x128c2934af9976a 0x10544898452960f 0x23e0478956962f 0x397c40281790fad) (w 0x225e1b08896900b 0x5217bc6f305ed 0x84c60240238046 0x29a6534801492af)))) (q (q (q (w 0x33aa57dc68d15f5 0x1a5432d46978d2e 0x2c663458d7c8cb7 0xa7a280c1a30a01) (w 0x1a543a3429f8746 0x251e0d489468e8f 0x1e0259cc6931ad9 0x2a8c52e4bbd982a)) (q (w 0x2f1621b8e469547 0x1eda3b0c6910ec1 0x18fc33b47b78372 0x1836379860c8cef) (w 0x362a047c003011d 0x1a246fd4be18306 0x2fc63458a4c97cb 0x22d25f9c68f1bf1))) (q (q (w 0x10ec43548b58d2a 0x202e348880a90d7 0xed22f9c2850be5 0x1a64483435f86be) (w 0x1a6634c8990876b 0x25423bbc2170eed 0x1a4c07a4907802a 0x1a4e3458ca081eb)) (q (w 0x25461a080150691 0x43a4c8c68f1be5 0x1a34062410f8d0e 0x2fd634a8dec818b) (w 0xd7a5fcc1831d59 0x14b4721435f86c2 0x1cee0dc873a8a5b 0x26b2601c6911915)))))) (q (q (q (q (q (w 0x124a4d6c07b04d2 0x1524070449386ca 0x1d82070c3170cfe 0x20944178c058946) (w 0x30166028824981f 0x30565d8819d0825 0x14da5ecc32b17b1 0x8d44b54c1b834a)) (q (w 0x1f9434787e292d7 0x310622f8e62984b 0x2682624c45f16e9 0x1a3c4084c8b88be) (w 0x1a3c4214c919026 0x1e9c7094c95907e 0x377c5ad87f29943 0x2d6e71b81ba8fe7))) (q (q (w 0x210a4d5c9ab1631 0xea651c7ed05d6 0xee0938125034e 0x2362093c19d0f85) (w 0x84412c44418882 0x14003809c99d7 0x61c20b88b899ef 0x1a044eb834e9a1b)) (q (w 0x1c8e27f872293af 0x2c5a68ac13f16cd 0x216258bc4b10956 0xecc360485990ea) (w 0x234c53486911302 0x21642ed816f0d5e 0x2166468882a8d83 0x20c243ac12d1725)))) (q (q (q (w 0x9ac6d349818e8a 0x345e27e886294d3 0xa542258acd0521 0x2b365d688248523) (w 0x24d25d6ccf3102d 0x2112083c2b5020e 0x256e4ad8803066e 0x97a1f6c3ed09e5)) (q (w 0xb1c661425f9952 0x12dc1728cba9953 0x378442f4cbb895e 0x11ec26c8b689987) (w 0x34ce1428d6896d3 0x12362468c2f104d 0x149c295841119fd 0x351e1138aee985f))) (q (q (w 0x277a6a8ca191d99 0xd7a222cd31088a 0x279a1afc43f0892 0x279e28c87a11406) (w 0x32144f4843906bd 0x3334458435f9512 0x19a633486829a63 0x20043e98a911051)) (q (w 0x214a548c8211056 0x54427884b16a2 0x213e588882c9097 0x1fc7094b518472) (w 0x1cfc413882b0fa6 0x1d5e22f8b750eae 0x354e11c865f0cf9 0xd9422f8b5716e9))))) (q (q (q (q (w 0x1d5e3ab8821139a 0x1d5c3e888d5101d 0xd440ba85311912 0x354c31e8bcf18ea) (w 0x1bcc146827d102e 0x146427b823304c2 0x2f0c11c8b510a2a 0x14ec21f87ce8eaf)) (q (w 0x6443e08175031a 0x1464400881f0642 0xd8a0c8c0150a22 0x35606a853b074a) (w 0x35416f87bf0689 0x144428c81b904c2 0x312206acbc30a2a 0x5d41a487190ea6))) (q (q (w 0x13dc130832101aa 0x64400a881f1786 0x146440082611786 0x3565a887571786) (w 0x8e458882331555 0x18fc41180d5103a 0x190c31c867c81ab 0x2f0c28882390372)) (q (w 0xb5c091419181aa 0x286c18a41298252 0x1edc73342d78632 0xd265c98816868b) (w 0xd4447a8bb30fa5 0x2ecc4aa8c248eaf 0x234c3578e588f7f 0x232625488c891ab)))) (q (q (q (w 0x17725a8c20316cd 0x6143e945dd852a 0x31bc40b4b75903e 0x312665888169787) (w 0x20aa6a9cda30631 0x106417f46978d2e 0x3ad455e842a85ff 0x225c4f4442b88be)) (q (w 0x2af65908556912f 0x104a590c2d90cfd 0x356e18b8319056a 0x1334269863d14d5) (w 0xf341eb8598899b 0x7840eb85589ac7 0x88e1b0822283af 0x23c619088f10f25))) (q (q (w 0x20ea28dc51b1a6d 0x22f269bc83d0a82 0x1c441874d698946 0x26604c88168e23) (w 0x2aca6b6c8e316f1 0x2ca2559c5c31582 0x4fc27a4b298ade 0x1ec5ed4d7d88be)) (q (w 0xe9c47e4d8b84d2 0x21921d3c58f0b22 0x2a822c7c8d3117a 0x362c35f486588be) (w 0xf0458e85a89543 0xc04b8e50963b 0x36560968eb4812f 0x312048c091102d)))))))))) (q (q (q (q (q (q (w 0x31657288b90bc2 0x2ad24f1c1b713c5 0x194617182e90ca2 0x24d22eccbbd0bb1) (w 0x32443b47b98f72 0x294c54b82750582 0x1a341918ae5153e 0x17e470a821c8d1b)) (q (w 0x34141de85c50ea2 0x21340dd421d885a 0x314417e8be90ea3 0x24b4405882e926b) (w 0xb7c32288251002 0x15bc107886f0cc6 0xd4c0ce81751082 0x3972405c66d126a))) (q (q (w 0x1d4463780750daa 0x67449a89491016 0x19b4420835302ea 0x9740e589088ea3) (w 0x1b54096816f00ea 0x7c44b889831292 0x1d441818d11062e 0x19b4420893b03e2)) (q (w 0x202e25a89aa8dab 0x5d43a886d50361 0x24ec1078a9c8dab 0x1b54628858304b2) (w 0x195236ac66d1082 0x202c3fd86191182 0xb640838825105e 0x15bc54e81bb1292)))) (q (q (q (w 0x1b540d38cf302ea 0x21040f8835305be 0x160c33141078cda 0x69c083820f12e2) (w 0x19b442083530daa 0x25ac33141079276 0x5b403c8ae88b07 0x68c1af407982e2)) (q (w 0x17846818a6e86bf 0x1a463445e18bbe 0x2a2421f89e71a3a 0x34aa36ac5190a72) (w 0x85c2ec47519712 0x1fee3438a4c8bb3 0x202e29b8a1313d5 0x369a460cd2d0825))) (q (q (w 0x14e249ac26705ce 0x251c1f34949961a 0xf9e0d48d1f1a0e 0x4aa018c031014d) (w 0x32c27a40a782b2 0x234c3ac8139152e 0x9840fb8968928f 0x28da4b5cd3b135e)) (q (w 0x2a2c61b49ab875a 0x293610b8c3912ea 0xfea1ebc3d7119d 0x7262c381c9050a) (w 0x2492083c289020d 0x27b429d42858356 0x6d40f38c4c87f7 0x233e1078aaa8b0f))))) (q (q (q (q (w 0x5ce23080ff02e5 0x17e203805f12f1 0x962230cc770959 0x27b62ea8bb5036a) (w 0x29f431382c9153d 0x12ac45d42c9964e 0x10740d98cfb0e52 0x2d7459c826f0846)) (q (w 0x1012537c6b30e32 0x158e2fd825d0ac6 0x38321bbc37717a5 0x17bc3314ab58356) (w 0xbac25480f4961b 0x1f361ae87cc964f 0xd0400a864d153d 0x298e2548a62976b))) (q (q (w 0x1c14155845d0c15 0x2b0c3c5878d0d36 0x8bc0ef85df0b82 0x2f9c1c880470026) (w 0x1afc37c8c9b049e 0x292c4cc86850eea 0xaae2a08d4b07a2 0x5260a58149163d)) (q (w 0x3d20a5c255102d 0x1c8468742558dee 0x13cc2d7875b0bf2 0xc8c2828911026a) (w 0x17061968cda88bb 0x2a52313c6190c4d 0x1e9c613475b923e 0x1e361a18e1e8f17)))) (q (q (q (w 0x2b92488c5190a6d 0x294a561c279030a 0x1382344c689065a 0x13862e18adf140a) (w 0x281627c84fb1265 0x1d963ca875f0ec9 0x2d2c0e486450be5 0x2b7e2a6873b0606)) (q (w 0x1b025deccd91865 0x17ec6108409134e 0x18ac18181f10bee 0xd4c0ba80e105b2) (w 0x1d41a785ed153a 0x32c46098313025a 0x1f94504888c8d83 0x252c3f889ef10f2))) (q (q (w 0x1b2c3af86cf115a 0x17541ae8eb29413 0xd9466684909843 0x282461086810756) (w 0x185c6098cd705be 0xb6418181ef0c56 0x208c65886c11866 0x1d341a785ed153a)) (q (w 0xd4c0ba816b0d9e 0x18ae6448075025a 0x6b44a589ef105d 0x5ac36788ad0c56) (w 0x1d41a9817505be 0x1b046198617025a 0x17b454e88231962 0x190c3f58c89069e)))))) (q (q (q (q (q (w 0x18ae3078c3282d7 0x18ac50f8c3112b1 0x208c3f58a9d16b2 0xd3c1a981750c86) (w 0x238c6b080251042 0x95c0b5831716a6 0x304c10a8cb100ea 0x18b4070416b8bda)) (q (w 0x31e40f283130376 0x18ac0b5825c8c57 0x23d41a785ed1826 0x30d20b5c34f0bda) (w 0x9f40dd8ba90c5a 0x5ae0b582890502 0x2e4c02a86bb0541 0x22150c217062a))) (q (q (w 0x2f1c52682a11aa6 0x30cc5c9821702a2 0x6ec61b816b0cfe 0x2352150c2890502) (w 0x30dc0ba82871296 0xb5418b812d0c62 0xa040dd82a10512 0x39e403e8b548bdb)) (q (w 0x33344168a97184a 0x17b40d587eb1912 0x5d4143882302d6 0x4b43188289186e) (w 0x6ec15082d5062e 0x94c12886e10502 0xa040dd82a11462 0x15ac20342a18512)))) (q (q (q (w 0x3224432882c8ad7 0x19fc27b81751046 0x2b7c4c582d9025a 0x1dc410b88f506a6) (w 0x5ac150834f1012 0x5ac15088090c8e 0x20920b5c16b119e 0x10ac150c82b0d2a)) (q (w 0x37fc411842b905a 0x23bc34084f70c2e 0x13c22f6caab046a 0xe41d5836516ae) (w 0x13c627b812d1b46 0x1e941d5874f0925 0xa9400286090072 0x117c278831717aa))) (q (q (w 0x17b40d281ad1912 0x305c1a7866705fa 0x104c11986170d02 0x20b455588ef046a) (w 0xe60da81b91046 0x23bc119862918e5 0x18a473f8a968927 0x18ec74844f19912)) (q (w 0x124c18c812d09e2 0x1cf44fc44f18072 0x17b60dc835106a6 0x1a046908df518e5) (w 0x5d42784609836a 0x332c2d544f18bda 0x6b4304815109e2 0x124c18c83150bda))))) (q (q (q (q (w 0x2582278c03902d6 0x2ad448f8a29074a 0x14645e38da30212 0x6ac6ad89210826) (w 0x16ae52880390372 0x16ac27886f31831 0x185c4748c0e89e3 0xbf411c84f70cfa)) (q (w 0xd4c5d9892105be 0x16ae278882306a2 0x1ed4314c4351ae1 0x209434884a30cae) (w 0x1a0427b8c048c57 0x18ac4114657846a 0x69c0ba84f102d6 0xc62315c2df0b56))) (q (q (w 0x208c315812d0cae 0xb7c2d5817509e2 0x2c1c31487668c57 0x252c18c812d104a) (w 0x19fc58988ef09ee 0x13c4411862b0c2e 0x16ac0d3817502d6 0xbf617e882f05fa)) (q (w 0xd3c11c860f0cf9 0x8e601c82fd1262 0x2fa41468cb50c11 0x17b4278816b069e) (w 0xe411c84930632 0x286c01e8d90851b 0x13dc1a68b251b46 0x6c46448b110476)))) (q (q (w 0x1bcc69082a102a2 0x4b40da81b90606 0x5d414684f10632 0x8e424983150bda) (w 0xe627888250072 0xeaa01ec4f70855 0x16941d6803d140e 0x13dc41686f31046)) (w 0x19e430b8c891372 0x6ec62c81eb03da 0x18ec4ba84130072 0x3d8c62))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,435608955239042172246866945141269950808074),(10,1572993),(15,569517707961641409315949715604),(17,1121528813467213953),(19,2031745),(20,846849518089030855946956030024),(23,693282995252667918627511648273),(24,370271081194294296269087961412092477669382),(28,1139528366422450349),(29,4381495708741934918596408827347078),(30,5132066197918814153159413125832856),(38,492749638781132747008986451359081129410600),(39,126033247002113479417102347),(40,66498447125093785481150608),(41,9335174030109896728768),(43,96768768655499),(44,14027415695),(46,121509860958363),(47,1053956125547126926),(50,15717511525130361974661126),(57,130302598029450),(60,14352854951277199802385),(70,1085463728873414795),(71,936862535235518603),(72,79724190687278),(73,968388282986668167),(75,1035941726299480203),(76,113809051148334),(79,113261375783055),(80,14362542231),(83,547234786147519752868272906376),(94,586846450401634976841080094856),(97,626468390562259068385643585740),(98,316950433158321367939996409888),(102,1121528812326690992),(103,28110587807869520008265734),(105,127242468005662085500534803),(106,9335174021313803460781),(110,98416425255046),(112,1139544862452310194),(117,8117409665079062012051),(122,9335043359741414219832),(129,3172948079714691530758),(130,13577312604388663763017),(131,72846414716920335800066173),(135,563016481593196636),(136,9335137998013403193519),(147,869290946961055897),(148,7969808679346279465096),(164,114852565094406978030247963),(165,97317987409966),(176,990879889489027212),(179,104584701487576381534167073),(181,1139528366422450351),(185,104584702257689168430972947),(200,9335065929974877135021),(204,11806461196059701379097),(217,222104838832168),(223,31131758528153741401669642),(226,747746613439932897057971732522),(227,792729753027223687),(228,8892371099300633370793),(235,1612345298024603689),(236,1324116017894711302),(238,960738189273935717818408632337),(250,369335855334293518),(259,2515296122368783587787465577086982),(270,8892389103253648261258),(271,70730646913613845308473515),(273,9187564045424532250829),(276,18438258805648117498970122),(277,1414190210337841178),(283,58337496888945382551404692),(292,11142342363015744405542),(298,626472621396650693239451091009),(300,1035924683063902376),(303,932341341542989970),(317,33851841631294956146851856),(322,1013430876330533017),(328,1139543212648046761),(331,8929066406521037013127),(333,1062978719844016334),(335,128658498511049),(336,16107962497),(341,21270163236108662985882585866734747686),(347,121510599188622),(348,869296994677686418),(356,8295822478326691569783517565222944),(357,846777586449307411857102946310),(358,37481017220918218510893084),(359,126034796609696959604080660),(363,102815746982031),(375,2361439975203838165016),(376,297122838540062315287765139462),(379,1139547611097399374),(380,106114617417881),(383,111225898279994890541080593),(389,4722848401019082522671),(397,316949224232465717916732882976),(414,37478951172067865624117276),(418,76473450470710353235132588),(420,129205166882862),(428,21269980672137193424543188070674579488),(429,216059672625224),(431,123709487816849),(441,1139539913442271385),(443,1085494517682487497),(445,8560329705973458714759),(446,1932103070188691482),(451,1035945026109628550),(463,123708011643037),(464,1139543211977072800),(467,74961998034796980729086112),(468,66800678634040638034854036),(471,3099408829990284967942),(474,37783211944467164335308832),(482,121509860958346),(491,37480722275687667310362664),(493,113813212414094),(499,1085491219147202705),(502,12765561274708250542095),(503,1085497266461343889),(507,1932092074401251350),(508,8117508742071639507089),(509,8302030243050049241230),(518,1837530776011939919),(521,106114953076896),(531,33853465102418673280843848),(535,116562259992721),(537,626470506329972302883050610859),(538,3547423),(543,123709286916241),(544,2213875024315052933134),(546,1121520013012082833),(547,2213875024315052933142),(549,1139543212648169641),(552,1080987069898670224),(553,12987016787981905813536),(558,4888575736226633537354317087113245),(560,29319734988387194905903110),(561,34759827421229969580310534),(563,34457559077345613054541847),(564,1085495068646301872),(565,133055739748507),(569,921139219441970303187357696050),(570,2434178864865358158090130040651828),(571,4722929496052166484047),(572,626472622208528154501192302766),(574,23112760262132899131142542217604169198663669874832),(579,4722803382616873984032),(582,12618608887587232473170),(583,1085496715766096047),(590,1824024375511933004),(595,4722758341122505392198),(598,1837521980254421017),(601,76473450484242045187334304),(604,36271058496239748084465688),(607,119311441690777),(611,136903762043084),(614,9187537018329411272911),(616,136903761952921),(620,14832836817),(623,1117015867454570648),(624,76473708761182572614697112),(625,2596455474971368998528150712025120),(626,9150593986187239162008),(628,576520133112619050),(640,8301958157414907936913),(653,139104530112669),(655,138553499295945),(657,138553297805468),(662,1139534415347245265),(675,76171292834334579537576138),(676,139104530227387),(685,1612416773058781222),(689,8892267506061763010702),(692,124807925784691),(693,1040445326933418126),(697,76473487400253687496032457),(701,37783396483989687744757812),(702,7627077366491404415415201427030088),(703,36271648864101102483046444),(704,297139463225581012236298698758),(705,614091105863399060789456642216),(707,8634125667475641458857),(709,132506251927705),(711,599230686755805444968831778838),(715,7708172342585058639872488351555610),(734,33853944816841031007174696),(735,37480722275694266527842348),(736,4612231017210392829981),(743,1747449987371507729),(744,9187564032779745624237),(748,9298240006267967332527),(750,1085494517749522601),(752,20771641892937597656682705808196436000),(758,9334921798841063964824),(760,1558357079218642970),(761,72846304045474638944657577),(762,136902151151792),(774,9335174030111171772494),(776,96768164479022),(778,1139543211977146528),(785,138555110064257),(786,1013430876330262673),(787,4612231017211802509372),(794,1135043461982863577),(795,1080987069696835665),(805,111830102944390724457275474),(808,517290344743233387603466977292448157933625),(813,12987016787981905428497),(817,1049465168827113642),(818,139103321661585),(820,76473745632147224539898016),(826,63140926257732844179407098236942032968),(827,8892384605152250298575),(834,3473536),(836,4612194957624229470234),(838,37782879758955349073412113),(841,3925385792954751072662623437688258224564846598),(843,11806997106822836772896),(844,37783396411922745173442592),(845,213856219643910),(846,8486466158039661658246),(847,216055242899462),(848,23575750664013640577925126),(849,213308745809960),(850,220455571390504),(851,222652312666118),(852,224851335921670),(853,224853617901608),(854,3481969),(855,3514655),(856,3547451),(857,3383424),(858,3318025),(859,563012083009732650),(862,3481873),(863,3539072),(866,3449113),(868,3514653),(869,3383583),(873,70370891874318),(874,76473413581746694486466705),(875,3187043),(876,216057524879400),(877,3187015),(878,1139543212648366288),(879,1914089222441812010),(880,5132043903511762050329466895646862),(881,3186987),(884,25390246441290881143463942),(885,3219787),(888,3383599),(889,139104932995265),(890,3481903),(891,136352327991353),(892,3547439),(893,113809252556943),(894,3186995),(897,3350835),(898,218258695880776),(899,1823999081979174918),(900,10552551026191699140667),(901,3383611),(902,3416379),(903,3394534208924291514397),(904,316950433268979296791528030234),(905,1711436585662947388),(907,130307833077937),(911,29319845722916825407553568),(912,3547457),(913,576514082577055773),(914,3285347),(915,3285329),(916,222656742391880),(917,224306009833544),(918,3285353),(920,32039633624114613744893962),(921,921139219441970303187357958226),(922,68725987016736),(924,316946806196318514975489785870),(925,9335169527058078834861),(927,3481935),(928,3514703),(930,68725986951200),(931,12987016787981637378080),(932,32039633624114613744893979),(933,139104395993293),(934,3449175),(935,3514711),(936,53171716140775940716398939242125008902),(937,3383643),(938,9335174021314072215759),(939,106113610752016),(940,3514715),(941,1139543211977056456),(942,1040445325121503367),(944,36574286124867380446691360),(945,3514721),(946,1020139061652119414769252040721),(948,623996742093032377856596467912),(949,623996742093032377856596476104),(951,195164521971718),(952,133053457834154),(953,3449191),(954,3481959),(955,626470808745795557089044979883),(958,940939013525417482116043071517),(960,1062978719843836079),(961,70730646945142892467445960),(962,3947963563176890679313),(963,9187577554574280925337),(964,1139547611030438069),(965,576519581544865862),(966,7464553205552632735953291902951481),(967,576514083785015322),(968,15053101672080754696236),(969,11806492703664504242205),(971,36574286196933771584536624),(972,1040445877024571527),(973,132505983885488),(975,8053899350),(976,1139534415279661201),(977,1139540460647653546),(979,2744448),(982,63145794036037720617211347521329856569),(984,1585320401054597185),(985,36573880323514957748928556),(987,9335137971623983227054),(988,116011027546268),(990,995409880751382726),(991,9150454350406514384912),(992,576496490458251296),(993,106114617548960),(994,576529479565672540),(995,3440768),(996,132504104632497),(997,4722884453457547944015),(998,9335169526511208890573),(1004,1558314198265159709),(1005,139104060350645),(1016,1117015867252736089),(1017,123155772538913),(1021,4612231007314519523357),(1026,105563586428961),(1029,9187491979582747443345),(1036,1080943079768596527),(1037,9150639005139001606187),(1051,9150593984536695742522),(1056,76171219020335034714685615),(1059,128658296430691),(1061,911198831170329078187952701488),(1062,1085473625216508057),(1063,139104932954226),(1064,13577884615423382650984),(1067,16107184253),(1068,11806997106822568337440),(1075,128655343083563),(1076,12766200854577230307354),(1077,8892393606853006991505),(1078,1761394),(1079,106115221545133),(1082,129205167054875),(1083,2596413366571885129873384928395282),(1093,1058448727910498350),(1096,933974),(1097,9335174032310597853400),(1099,8892389116998886039767),(1100,9335174031211019190449),(1101,1360149213027319825),(1102,2629919),(1103,68723839205405),(1104,1837521980254511180),(1105,86447346525242053827764246),(1106,783720353071489158),(1107,1058459725644046478),(1108,4722659247634904170513),(1109,12550815771),(1110,3449209),(1111,299615645461891771489036132384),(1112,13873068562588591915064),(1113,2140056527769685803014),(1114,34155733468823774910742550),(1115,576527280542253112),(1116,576514084792041504),(1117,576514084792107040),(1118,576514084523606048),(1119,4722884455657577693222),(1120,136902151069856),(1121,544999334170386520),(1122,119311240405195),(1123,977397681265098894),(1124,1020135437826175645975857856537),(1125,576522881690370096),(1126,1058448728514674830),(1127,133053457752237),(1128,11806425149669892284448),(1129,3506304),(1130,927820696665718810),(1131,8855301932278463569979),(1132,157234122457102),(1133,136905372475516),(1134,123158188392481),(1135,15032655889),(1136,1020099166546597742856454406176),(1138,1013423728900579470),(1139,34456304550111119189278738),(1141,1062978716488294539),(1142,1771099123350495248398),(1144,38688024570140882991554586),(1145,1139543212648317130),(1146,106115288629401),(1147,9187491964736656015496),(1148,1013424278857842841),(1149,842269349062525062),(1150,1085491219751624864),(1151,14462787817083144306712),(1152,1085491219751575712),(1153,8892344074404871397580),(1154,7018310474949814195114133919711258),(1155,864793393506254922),(1156,102814874558598),(1157,38689205310397982976852000),(1158,576509136654090262),(1159,132503232192558),(1160,1139534415279685789),(1161,61147003124512628533347499552801423432),(1162,3099395317540793450536),(1163,93469629595694),(1164,1139534415280070816),(1165,1040449725382910154),(1166,1013397887357255758),(1167,139103322218696),(1169,1139534414675976345),(1170,1013430876330262681),(1171,117658147283078),(1172,4243147501553120968726),(1173,3247018808625516986390),(1174,136354475982937),(1175,3416445),(1177,213310893555784),(1178,4722659242686699274265),(1179,1058448728581857446),(1180,12349341825),(1181,132504104665263),(1182,4722830402015615115286),(1183,3416411),(1184,515045625596326952285665640474),(1185,968388282987126926),(1186,3408064),(1187,70373710495763),(1188,1085491219214500000),(1189,136355549806721),(1190,131953878499355),(1191,16644833409),(1192,1441187618913386528),(1193,33853944816850376856051752),(1194,132504104575136),(1195,1085496717980688557),(1196,3247018808625516978190),(1197,1135009371148263485),(1198,8486340029205837258813),(1199,13208413754460270542886),(1201,8634112177563386011744),(1202,123155772080155),(1203,1751941487941246982),(1204,1771099123350495215630),(1205,5132046387855538938006499848536078),(1206,70370891841550),(1207,28723617905),(1208,136351858401432),(1209,4722659247634904252433),(1210,133053457793194),(1211,3449203),(1212,1053956125546889354),(1213,132502963200105),(1214,9298244509318241452204),(1215,76171219020309195453202601),(1216,138544975314976),(1217,623996742093032377854448730280),(1218,37783211921949166198521888),(1219,576527279736946744),(1220,113812742193233),(1221,102816753819802),(1222,2039894),(1223,76473413397078220452659344),(1224,544997684231733304),(1225,101716906614956),(1226,1918659564040838266886),(1227,32340684347767820887670790),(1228,3416435),(1229,11142315338119445266446),(1230,136354878636147),(1231,14905261979072161218600),(1232,13651153631026661179442),(1233,132506722107441),(1234,132504104665257),(1235,132505379938511),(1236,129207784136843),(1237,1558357079889813530),(1238,38688024574639534145486865),(1239,1139543212648317098),(1240,1058448728581586990),(1241,16980344949),(1242,1139544862318485724),(1243,6510288921),(1244,2040035),(1245,594278926635913260167079264398),(1246,1117027414004408500),(1247,3481963),(1248,96218677321870),(1249,17833426938439130822189073),(1250,3416427),(1251,1139534414742790297),(1252,1085481323139809415),(1253,134706416214162),(1254,1053956675907190982),(1255,16980344941),(1256,1085497268072218825),(1257,1139539913509134509),(1258,1085491220020134095),(1259,911200341589567195945001427024),(1260,14020088508102268911676),(1261,111225787599529898595065903),(1262,7084252354570109820987),(1263,1121520015696437393),(1264,1085485721589465289),(1265,1080969475833340048),(1266,9150670557827942711496),(1267,76473598008643490063556753),(1268,123709622509772),(1269,136904298930380),(1270,72544293987537459143377071),(1272,626470203729609540448304873644),(1273,123709286916303),(1274,1085491219147604166),(1275,74962256122552785749344400),(1276,1116998822540869784),(1277,132506252378321),(1278,123709555318944),(1279,1058448728514699406),(1280,96768768532615),(1281,123709823721632),(1282,213311766110280),(1285,9664061455),(1286,11678121999),(1287,1288077324331466777),(1288,3210107309380807507974),(1289,1013430876196315281),(1290,563016481593032760),(1291,70374918864922),(1292,139103053611165),(1294,9298244509318241820880),(1296,13356005721448725102666),(1297,106114885968032),(1298,106115221397657),(1299,138542827675707),(1300,123709622419609),(1301,1139547610023583904),(1302,9335106467319728660618),(1303,1288131758478589974),(1304,134702725243050),(1305,38689205292379183065022478),(1306,1288061931168702486),(1307,1558314197057093658),(1308,114363102093451),(1309,15033958433),(1310,38689205310397982976507930),(1311,32039412254177976394006534),(1312,1139539913509298381),(1313,1085497818096238760),(1314,1288072926284922897),(1315,38689205292379183065022486),(1316,12987052816778052313120),(1317,3408000),(1319,9298244509316563935374),(1321,576493741612089370),(1322,576493191252230170),(1323,3506368),(1324,224855966539786),(1325,123708011520153),(1326,8486466158589753508040),(1327,130307229155533),(1328,13208413754460270772294),(1329,7084094707692833284118),(1330,74962034901242087692312619),(1331,1414189110826254383),(1332,4722875425365424463904),(1333,71032878418060948539039944),(1334,190221686227003),(1335,2596457950850820235854112367050769),(1336,12322933991431280402446),(1337,3210107311030276784134),(1338,1062978719843991756),(1339,1085473625149341856),(1340,15090724729618744590346),(1341,123709354016928),(1342,1842040971433844776),(1343,9187491975182486315086),(1344,1288072926284955665),(1345,12987016787981636993041),(1346,1058470169796796572),(1347,1085491220019650705),(1348,123708816728209),(1349,9334966834837874622625),(1350,1842029975445053484),(1351,596758433233301074223644999712),(1352,1080992567255072912),(1353,157236001480729),(1354,139104395952333),(1355,70370891874326),(1356,7708172341677995295244046005919795),(1357,4243124979158011674630),(1358,136902151184556),(1359,576496490458316832),(1360,576496489585704977),(1361,8486466158589753491595),(1362,37783175050976268069896206),(1363,936862535235526801),(1364,940873120095320660024565923891),(1365,133053457735850),(1366,9298240006267967471818),(1367,4464503924086947323918),(1368,198463056855046),(1369,9335137998015014084814),(1370,1013424279059439769),(1371,30830486416546749686562822),(1372,8892344070006086434985),(1373,6309002671831451385870),(1374,7261360160768925175141195976376392),(1375,66498742309027761852973196),(1376,1062978719844114637),(1377,563012080190840849),(1378,114852675792886373922201692),(1379,1085497266998477000),(1380,132504104468625),(1381,132506990485703),(1382,15033630753),(1383,103375480398456633684475911),(1384,1094504467595583690),(1385,1504253408134668358),(1386,222108463186019),(1387,1630361895557636173),(1388,134702188298408),(1389,1103515515208163498),(1390,1918668573440592896006),(1392,1094477525533565062),(1393,1085491220020101280),(1394,562985691509030944),(1395,12618036865563303231567),(1396,213858971246598),(1397,1085491220020125856),(1398,4722659249284238802973),(1399,32038452888361113923944458),(1400,1139544862318362829),(1401,1540294300318351379),(1402,1085496717980852429),(1403,9335137971074227364009),(1404,8929305125893824938171),(1405,11806479192865622130720),(1406,284744042610167870445854998534),(1407,139104932823221),(1408,17531343052985563827470346),(1409,576524531696156754),(1410,544988887400448032),(1411,106390195037559124419862560),(1412,9335137998015416770772),(1413,132506721845329),(1414,8892398124748231794858),(1415,16980541549),(1418,8486479672687237652682),(1419,500954132654754361014874962027194406789152),(1420,1585335794821431328),(1421,1139547609688015048),(1422,1062978718636040331),(1423,14020088512500852293692),(1424,139102986379445),(1425,25995004526041467670028294),(1426,123160135016604),(1427,9335043359741347110937),(1428,1612416773058781282),(1429,106115221397649),(1430,121510599155912),(1431,106113610752145),(1432,576511334804840477),(1433,12987084341975443939360),(1434,1058460275534569670),(1435,1139543212648243404),(1436,11806461178465904492561),(1437,1117015867454570701),(1438,8634044614779057307849),(1439,9298244509318241714379),(1440,123155772473377),(1441,1666430276136091730),(1442,106114214731921),(1443,13208332681419164295238),(1444,13355924648406880313355),(1445,76473708765688922161709228),(1446,1540294300385599510),(1447,1540294300385599558),(1448,4722848401019082498074),(1449,1094477525533655194),(1450,4243147501551308972046),(1452,136349643120727),(1453,1139531664017686696),(1454,11806479223652350337056),(1455,1139547610023698649),(1456,1139547610023592096),(1457,139104530170037),(1458,139104530301109),(1459,576493741612023834),(1460,1085495068377948360),(1461,544988887132012576),(1462,1121520016837714127),(1463,205060126621702),(1464,1139544862251368625),(1465,106114953126033),(1466,12886081569),(1467,136349642924089),(1468,1058448728716075162),(1469,138542827675677),(1470,111225640025577860217970735),(1471,114859759342597481028821024),(1472,1747432393037717551),(1473,129205167022126),(1474,27179311110),(1475,123709890822301),(1476,96718788228419618550841369),(1477,1819489987075645487),(1478,139104060448981),(1479,1040428282691068039),(1480,1085463728873414798),(1481,129205167055002),(1482,113809185431598),(1483,8892380109248801398926),(1484,1035924132972314758),(1485,10470006877),(1486,32039412254177976394047494),(1487,896312544523829383),(1488,79172421034033),(1489,9187564045425740357849),(1490,1085463728604979342),(1491,12953452577),(1492,133603213615274),(1493,8670987641421523443850),(1494,106113409359918),(1495,13892722721),(1496,106115020071065),(1497,106114483224721),(1498,4464639044722836865056),(1499,102814673166450),(1500,8597119600884155211944),(1501,10469253145),(1502,76473708765688922161750188),(1503,15503982681),(1504,28723388481),(1505,128104447197230),(1506,74962293205220159091564751),(1507,12550750355),(1508,12987070839973862440977),(1509,1892466),(1510,157232310493198),(1511,136905037275306),(1512,10403111055),(1513,1085481323207401670),(1515,316932297315501115712523730970),(1516,114852675792886373519155245),(1517,130870942632526845019684878),(1518,102816082509963),(1519,8634085135073625366571),(1520,70375254450201),(1521,579425458483167335003517681831),(1522,563013732679901276),(1523,576487143736950822),(1524,132504104665261),(1525,1049453076279795854),(1526,1013431426220679325),(1527,1013428677307007133),(1528,563003285641101341),(1529,544997684231667760),(1530,508960090113040416),(1531,1049465171377447046),(1532,62128917241881),(1533,129207784546474),(1534,113259361722383),(1535,111225898279992691517685777),(1536,576504186167099414),(1537,544998783340371997),(1539,76170628643448889009602715),(1540,164378196393990),(1541,17531121683048928624328710),(1542,16980475997),(1544,3394561240968422703118),(1545,102816149790890),(1546,106114348982425),(1547,1139547061408858292),(1549,1013430876934512797),(1550,102816753819818),(1551,9150287705671201398812),(1553,10469777501),(1554,1117024658647949328),(1556,1504261104783187982),(1557,1013422626838913172),(1558,16912228445),(1559,1010265462251925877840346210336),(1561,1139544862251368620),(1563,76473413397078220452782240),(1564,1058470170803527855),(1565,1053969871657287846),(1566,1135030814645682332),(1567,1121502421430042769),(1568,4243165515951630450710),(1569,123709823385689),(1570,623994626140594960057253593254),(1571,130304208887976),(1572,129205167063086),(1573,139104060317896),(1575,13577348635934797389872),(1576,9298280541963685331113),(1577,1378133375638200343),(1578,139104396075228),(1579,139104932954293),(1580,136902151110825),(1581,1085491220020134100),(1582,139104597450987),(1583,1558304301116940314),(1584,13651108587333000814642),(1585,13355929156955920621615),(1586,1013423729169260689),(1587,1117024664621293736),(1589,1085491218744606873),(1590,1085491219280551951),(1592,1053956125748215946),(1594,136904298733721),(1597,136902150979737),(1598,1103511113872875695),(1599,131955220553809),(1600,12483526683),(1601,8302025744398761451680),(1602,1013428127618662560),(1603,13824811023),(1604,14362542103),(1605,13651153631026661220402),(1606,1139545409590984885),(1607,136902150955161),(1608,1117024659453255708),(1609,128657693171867),(1610,1117024661466521658),(1611,138546049294443),(1612,2039910),(1613,13208386729564038815782),(1614,8744810635517526139046),(1615,130305752514731),(1616,38689795655747387625971726),(1617,9150422813657874776121),(1618,76473450479738993033724076),(1619,1765436345381347334),(1620,14905532195049669197853),(1621,14020088512500852023325),(1622,1558304300445851674),(1623,1630361895557521450),(1625,85772310077578),(1627,1771099123350495215633),(1628,8892272009660383592600),(1629,4464512927989814886425),(1630,139104395952301),(1631,1013431426757615773),(1632,123708011643025),(1633,8855473096552094556231),(1634,136347831410803),(1635,136902151102633),(1636,1121502422168363180),(1637,111612980969628),(1638,136353804386393),(1639,7453326875124634099821),(1640,69521536640073127620591777),(1641,7626800101776549144912080545464376),(1642,279803768429039432424491483185),(1645,563016481593065532),(1646,1013416030842986649),(1647,1932087675817869326),(1648,1504330932227276814),(1649,1085495067438088337),(1650,1085497267669303441),(1651,1504245711217672239),(1652,6125438744705404038538038238920710),(1653,8671005639326553186472),(1654,11142090152090762821673),(1655,123158188490785),(1656,1013431426757140633),(1657,106114617417873),(1658,12322888959833724805134),(1659,113259563843727),(1660,1288055334098911249),(1661,1824026575072108616),(1662,747805852612901954708832616486),(1663,1837537373954220104),(1664,309519165923789298674753200160),(1667,1013428677307007121),(1668,1013428674152865937),(1669,123705595469969),(1670,576514084792033297),(1673,1013430876128936089),(1674,70372771192874),(1675,1135020362305347662),(1676,1013430876934668495),(1677,1121528813467697312),(1680,139104933011676),(1681,123708011618457),(1682,13872496542763753201720),(1683,891425031574052344718489354278),(1684,1085495067438227601),(1686,136902151151776),(1687,9187491980133442781341),(1688,113648177664781274600841272),(1689,1121528812326477993),(1690,222654258888719),(1691,8634112156672665083962),(1692,15089981652178473156648),(1694,1013430876330533009),(1695,139104396075184),(1696,139104396083376),(1697,2515318405289453831147565816905772),(1698,1085497268072161425),(1699,32038452901873012317683722),(1700,936862535235256395),(1701,576519582752784426),(1702,1288142755608256544),(1703,2398310943704054120463),(1704,1139543211104600221),(1706,1139534415615631505),(1707,138544975380512),(1708,1135043453593067613),(1710,842271545871089778),(1711,6493907013966452818001),(1712,932341891634348167),(1713,1630361895557537869),(1714,1121524412400894064),(1715,3288653839),(1716,4722911471756710117408),(1717,932356183070220359),(1718,73450914353572713774268550),(1719,932341341542989959),(1720,1288125160603516954),(1721,16913268865),(1722,70370891898894),(1723,222654258962447),(1724,576504185160384529),(1725,138554573062273),(1726,1558308698827866171),(1727,1121528812259319953),(1728,1288072927291637782),(1729,10551929466763308433433),(1730,508942496047685664),(1731,1540340481685913687),(1732,4888645084745856537483413293563936),(1733,15975456864322057404433),(1734,73148646005183659518574764),(1735,1053945129088696492),(1737,1134986277444886544),(1738,698128318704877655),(1739,307042983687456023622700843014),(1741,15089999668772650590265),(1742,70372703862806),(1743,562985691509022752),(1745,10470252679),(1746,37782510950181813489213480),(1747,576496490189815840),(1748,1523739),(1750,3947895998188370526225),(1751,4722929486155219427360),(1752,1085481323140030609),(1754,133603213615258),(1755,65289853400915678606860424),(1757,299607483810517188459437834246),(1758,869291496649785497),(1759,190222692925451),(1760,1558384025240453276),(1761,1288061931168702478),(1762,132504104444057),(1763,1085473625484820633),(1764,8855473062466562695215),(1765,1139544862251368629),(1766,106114684493969),(1767,792338148881836467957459779616),(1768,8855491099955487432747),(1769,106114416091289),(1770,1080963428250927248),(1772,1288131758478589966),(1777,4482848325663525781442146834940040),(1778,1121502421430018193),(1779,12886179873),(1781,132504104444049),(1783,106114483200145),(1784,9298212957725321977899),(1786,8855504605810728960144),(1787,869295894964707481),(1790,7895909108658951888924),(1791,1139543762806513837),(1793,139104530211029),(1794,12322861933837510909966),(1795,1053939631262097546),(1796,74961702814824861019668632),(1797,157232109068302),(1800,70372703862798),(1801,100949475365900790123339790),(1802,71335294263840300300902575),(1803,86447051188181290870636570),(1804,1414163272303001629),(1805,8892344067806324850833),(1809,6899915548466227757198),(1810,1585329197751664657),(1811,13208765039629923311714),(1812,299615645461891771488432029721),(1813,5792971277609987088524),(1814,15089729419809256800296),(1815,76473708761179823500034248),(1816,74962293200719307437891782),(1817,76473708761179823164465352),(1818,11585037196439035527179),(1819,139102986346675),(1820,7416487435122425118868),(1821,1085484072322023622),(1822,1085481321395208337),(1823,1139534415280079048),(1826,8670983143871089336523),(1828,1139544311488717007),(1829,9335065932723656450247),(1830,1058470169796755612),(1833,136901748490410),(1834,105563586494497),(1835,72846414644858892733243558),(1837,13825605647),(1846,1121528811319795872),(1847,15032918049),(1848,132504104443920),(1849,1013428676904624273),(1851,123158188458017),(1855,16644964481),(1856,9335169526511544615112),(1857,172627352576050),(1858,1139534415615697111),(1859,96723215838848410381058080),(1860,1277979),(1861,4722848400468722704410),(1863,62264992588645254304104474),(1865,1288072928499548177),(1866,1504246261309030447),(1868,596757829582516449792287637680),(1875,132504104607790),(1877,2039922),(1879,62266173752288552179286150),(1880,1121528811319845036),(1882,576523980396748826),(1883,1139543212648308912),(1885,1932107467966832710),(1886,1558308698827866138),(1888,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573906,get4 s2573906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x363c11080070579 0x5ac3188975007a 0x163a01ec63b0072 0x14bc15b82a10c6e) (w 0x19ac0ba809b0932 0x104c10d80050526 0xaf462c81e903da 0x5ac31d81bb12ea)) (q (w 0xe401e8c331912 0xb400441eb8de6 0x86c2018b250706 0x16b2050c0a10b46) (w 0x18f40e780a11516 0x68405b80ad016a 0xd3c1a88df5035a 0x7ac0db82d10566))) (q (q (w 0x30cc33e816b1372 0x2863798039007a 0x2b624180d701e1 0x6c205ac2f505b9) (w 0x7b4149866b0a5e 0x2d40dd8c5903d2 0xc544608151015a 0xe401e80a1062e)) (q (w 0x2865608520807b 0x1f8a056ccb70fb9 0x2d665b87cf17f2 0x2b432e87551d1d) (w 0x5d40fb867f016a 0x2bfc4ba812d0826 0xc5c64486f3102e 0x98431d816b1046)))) (q (q (q (w 0x2bfc0dd8c590526 0x25a2056c039007a 0x27ac68c8c8917fa 0x1c40b181b1102e) (w 0x1c06c82210b92 0xa4c05689cb0626 0x31640fb817504c2 0x18bc0dd89750826)) (q (w 0xf433f868115fe 0xf601c816b0c76 0x25d43b88dd5069d 0x179c30b8b0e80e3) (w 0x1b4445686ad0ca6 0x15c4347826d0d9e 0x1f4c415882702e2 0x32245ac8a0d105e))) (q (q (w 0x208c4fb8175102e 0x19fa056c03d02d6 0x25ac6c78a2d0c1e 0x27d4323808f0a92) (w 0xd941b588211972 0x28343f5882712b2 0xf401c882316b2 0x205c0d28175015a)) (q (w 0x27e2047cc8902d6 0x2b404783510f6e 0x191a047c03d02d6 0x27e416c82d101c2) (w 0xf404781ad06a2 0x18b415a80e0811f 0x2d63078646815b 0xd3a070c08f1049))))) (q (q (q (q (w 0x3c614c8d29068a 0x23c4a78be10fd5 0x23e01e80e11046 0x31542ee8b5b1b1d) (w 0x14ac41584f70812 0x1b2c3af8a830a4e 0x1f4c0cb8a0d02e2 0x2d64047803902d6)) (q (w 0x20bc34887eb1046 0xb5461940e1807a 0x208a0b1cd8f1696 0x3c441587eb17f2) (w 0x5ac01c882101c2 0x27e41d0898e81c3 0x2d52078c175175e 0x208c5ac816b141a))) (q (q (w 0x3c4320882d0fd6 0x20840708825011e 0x36544c540f1807a 0x34f41a889f909ee) (w 0x9c41680f1035a 0x208c07088250c82 0x386410808f007a 0xd444fc87b7131d)) (q (w 0x38664480e081e3 0x29ca0cbc6910a55 0x6ca0e7c36d06ce 0x4bc031804f03f6) (w 0x116423182bf0e52 0x19042ee882d0376 0x10640d288011056 0xfcc4128409081e)))) (q (q (q (w 0x1cfc01781cf1c0a 0x1b441b3836d0d8a 0x256455786cd0d9e 0xe40ba8c89148a) (w 0x20bc4118b59011e 0x205c03f87eb007a 0x1f4c07880e102d6 0x3ad2017c03d02d6)) (q (w 0x4b433f868f09ee 0x262c16c882b105a 0xd444fc8ac9015a 0xbc01e882f1046) (w 0x1edc2ee81ba809f 0xa64295834f0812 0x22d4365882b0ebe 0x20944a78c891b02))) (q (q (w 0xbc0278175035a 0x208c5ac881701c2 0x23c01e803902d6 0xf62d18a8a805f) (w 0x1a043ed83dd0a41 0x170c2d2803d807a 0x78c6d181cc809f 0xe447a834f1ba6)) (q (w 0xea031c02f02d6 0x368c4938e3916d2 0xb4c3d185ef0ada 0x13c6c783131c6e) (w 0xa540dd80ad0c8e 0x6ac1a78dd30de6 0xe447a835100c6 0x100a027c02f02d6)))))) (q (q (q (q (q (w 0x168c452838508aa 0x58c4ba856d0b92 0x2aec726408f8c8e 0x26c22a840517fa) (w 0x4b440b89a90b92 0x363c05a8c32815b 0x23c3208389015a 0x2b65fe8aba811f)) (q (w 0x35c2d18e39080e 0x26a404d8009178e 0x205c047835d0baa 0x2b2047c927025a) (w 0x229470385a30d3a 0x23c31e8e5300b6 0x37540968261102e 0x374c6d1829d03da))) (q (q (w 0x69c0d58175069e 0xe447a835100c6 0x13e027802f02d6 0x18e06f860f1395) (w 0x120403180a11b1d 0x374c02786810cfa 0xe447a83510356 0x2b2027c02f02d6)) (q (w 0x28c46ea803d1c76 0x1a0433e8c170902 0xd3c13088171ba6 0xd440d381ab02ea) (w 0xbc0b5803911ea 0x170c2d08070807b 0x26e42a58565007a 0x69c02785490a9a)))) (q (q (q (w 0x5ac01c88f506a2 0x1d9201ec12d005e 0x1f4c34a889b0de2 0x20ac18c81f7102e) (w 0xea027c261104a 0x1484592810908f6 0x31742e68e070006 0xb5415982d30cfa)) (q (w 0x13c14a87c916b6 0x69c01e8319062e 0xd3c1a881750356 0xe40178dd311ea) (w 0x80c4e1402f82d6 0x20043e98829103a 0x1a545ef4039902e 0x205c53286f31ba2))) (q (q (w 0x13e31f802e807b 0xf441c868b1be1 0x20a4101823f002a 0x17b42628190807b) (w 0x1dc415a81e90376 0xbc18a835106a6 0x1c60fb801510ce 0x20c2047c8571061)) (q (w 0xbd404dc82f0d0e 0x25fa050c01506a2 0x188c4aa81bb052a 0x29dc00a40ad802a) (w 0x28405682fb011e 0x23a056c071002a 0xd5403880a10f92 0x264a038c015015a))))) (q (q (q (q (w 0x25541a88353183a 0x22644ba40a1802a 0x35ec4a5878906a6 0x54038803d0142) (w 0x13c00a403d83ee 0x219c73f808f00e3 0x2b601180268143 0x20944a7868b11b5)) (q (w 0x28400a80ad016b 0x1bcc4a7403d807a 0x2b605a80148143 0x2d600a86f3004d) (w 0x38600a82d10f91 0xd44078c0230135 0x5405680b501c2 0x3752070c08f015b))) (q (q (w 0x226415d82f51982 0x270c6124163802a 0x5d40d281ad1922 0x5e44e14191802a) (w 0x8dc3df8c91039b 0x7a406f80d90376 0x6441a882b905a2 0x8fc00a8163192a)) (q (w 0x3840568261007a 0xbc31f8e7e82c7 0x384056801502c6 0x3632056c0ad0542) (w 0x38616882bb0e76 0x28615080a10029 0x5415d804f01c1 0x3aac01340e185a2)))) (q (q (q (w 0x541a780e10bfe 0x23a070c0ad047e 0x35220b1c09b0046 0x58c6b9419186ca) (w 0x384056801506a6 0x540788352815b 0x10dc20140e19ae6 0x3c469687c882c7)) (q (w 0x26c00a8d7301c2 0x37fc6c740b5816a 0x54321802e81c3 0xd3c0d5830281e3) (w 0xe20e7c01506a6 0x1f4c13688ed1156 0x2b401e823f1056 0x2d7c06a4039816a))) (q (q (w 0x7a46fa829d0cd2 0x202a01ec015069a 0x2b60d68b611aaa 0x1f4c0a381790071) (w 0xd4201cc23f141a 0x20040d28353007a 0xa84056823f0072 0x23c0138015016a)) (q (w 0x27c429b4027816a 0xa6c2e585c913d6 0x8fc00a8b611456 0x9c31e863b0a96) (w 0xbd45214039811e 0x23f44fe893914ea 0x18f42a580151cda 0x2e8a01eceab0bfe))))))) (q (q (q (q (q (q (w 0x9c01c803d0cc2 0x39423280d28073 0xf609880f9055a 0x2b619282a90619) (w 0x8040fc803d037d 0x9b4126881d039a 0x20b411f8a0d0fa6 0x18ec41680ad1932)) (q (w 0x1b3c368870d0dea 0x20746e181310d9a 0x23c4008a0d00e2 0x6b40ba823f1056) (w 0xe40118015034a 0xe604d80238fd6 0x8c0138d3f1cfd 0x1614565847c807b))) (q (q (w 0x2b644fd8b090ae6 0x2d945c68519123e 0x170c62a8c5d0532 0x9c0dc8023047e) (w 0xf601c803d002a 0xf4038c0231cfd 0x6ec1478d3e807b 0xf4013801500e2)) (q (w 0x1c2011c0230136 0x5401180390522 0x12cc30a4023804e 0x6ac2e18c6b123e) (w 0x9c73f80150046 0x540118c750136 0x35ca013c2a10047 0x5401180270de6)))) (q (q (q (w 0xe614c83ee804f 0x8e0118027129d 0x8c40b8be31939 0x28040158496804f) (w 0x205c00a828903a2 0x33dc14b403d8046 0x14d457c8437013a 0x18e44de893706c2)) (q (w 0x6b40788e2300ae 0x7943408353034a 0x253c33f82d9039e 0x540118817069e) (w 0x73c57b8e7e80af 0x540118817069e 0xd3c5908057129e 0xa7c7574057802a))) (q (q (w 0x164401e805b1b46 0x19143dc898b183a 0x8c40b81f102d6 0x9a01ec2d1002a) (w 0x6ec01e8e570ac2 0x34fc2fd85f903e2 0x6ac4b881a5035a 0xd4c298852f069e)) (q (w 0x15c00a8023102e 0x39fa013ce7f129e 0x8c40b80270512 0x174c4f64027802a) (w 0x197c33e8c3316e2 0x1bcc01188170c7a 0x6ea01ec015004e 0x331c3c4803d10de))))) (q (q (q (q (w 0x8c40b80270de6 0x2a74013403d802a 0x332440b4057802a 0x16e00a80270046) (w 0xbc6448c411039 0x5d463a863f1046 0x9c31d882d06a2 0x28433f84f7002a)) (q (w 0x15c013805b0c62 0x2a41ee806e804f 0x23ac2d4868102ae 0x8442e5825b047a) (w 0xf401387c304fa 0x5600a8023102e 0x384a011cadb0cf5 0xf7c4fa402780fa))) (q (q (w 0x2d4047403d8bae 0x2d1c3c54015802a 0x302c376836f0e0a 0x1dcc1d98d4b0412) (w 0x30a02bc0150f8e 0x1eec554405b8a2a 0x543598a53142e 0x1c65bc881680df)) (q (w 0x23e00a80890da5 0x300204dcd33102d 0x54465409d802a 0x2a600a896c8143) (w 0x1f3a05ac22f0b79 0x2352061c1850302 0x33d2069c0151b52 0x2c0a06ac0150f4e)))) (q (q (q (w 0x39600a845f0c32 0x3c609f83230619 0x5428185b90f89 0x5ae09c817282af) (w 0x5ce41f8a611075 0x15320e6c62d1059 0x184c41641cf8bfe 0x79600a834a83c7)) (q (w 0x149a0f5c5ff0579 0x5432c41ed802a 0x7e600a865283e3 0x17a20fdc0150ca9) (w 0x542f24201802a 0x84600a86708413 0x19ca11bc0150bcd 0x542944239802a))) (q (q (w 0x8f600a83468477 0x152a146c0150bd5 0x17fc4de428f8bfe 0xa5e00a88ba8523) (w 0x28f214dc015148d 0x380c416429d802a 0xad600a84a68543 0x22da15bc0150d65)) (q (w 0x542be42b9802a 0xaf600a86be8577 0x292a17dc0150f8d 0x5446942fd802a) (w 0xc3600a86848607 0x2a5a192c01514a9 0x543be4345802a 0xd2e568882c868f)))))) (q (q (q (q (q (w 0x2e221a6c0150f95 0x541ac4367802a 0xdb600a88bc86b3 0x11aa1c1c5471059) (w 0x5459843858bfe 0x103e00a88be8757 0x2ffa215c0151605 0x545764459802a)) (q (w 0x11ee00a88b888d7 0x2d2a23ec5ff182d 0x5452944938bfe 0x12ce00a8596894f) (w 0x1f02185c0150615 0x348441644f1802a 0x148600a8be68a07 0x19d2243c015090d))) (q (q (w 0x543c74527802a 0x14ae00a8b668a53 0x35e22a3c0151151 0x545f04549802a) (w 0x15362ff89748a97 0x138a2b0c01519a5 0x5470844e3802a 0x15ce2ff8dfe8acb)) (q (w 0x25ca2bec015130d 0x17fc23c458f802a 0x165e00a8d9c88f3 0x20b22d0c0151215) (w 0x5474345a595c2 0x16ae00a8dce8b53 0x285a2e5cb531059 0x5459945d5802a)))) (q (q (q (w 0x179600a8bda8bbb 0x1dc22f3c0151d69 0x546d345e98bfe 0x17b62ff89ca8bd7) (w 0x21da2f7c0150f25 0x540064609802a 0xc6e00a831a801b 0x24f20eec01503b9)) (q (w 0x5439c460f802a 0x11de00a84768c27 0x352a311c0151ae9 0x542744629802a) (w 0x18ae00a872289d3 0x2c1a316c5ff0eed 0x54486462f802a 0x18ee00a8dae8c73))) (q (q (w 0x328231ac5ff0c69 0x544d64641802a 0x191e00a8bd88c87 0x28ca329c5ff1555) (w 0x5446a4655802a 0x19665b1882c8caf 0xbfa32fc015153d 0x5474542ff802a)) (q (w 0x19a600a8ac48ccf 0x275a338c015185d 0x5468a4673802a 0x146e28d882c8ceb) (w 0x2a8233cc0151269 0x36d4416467b802a 0x1a1e5d4882c8d0b 0x29a2345c01516a1))))) (q (q (q (q (w 0x54062468f802a 0x1a4600a8d0c818b 0x20b234ac0150e21 0x546c5469d9ada) (w 0x1aee00a87508d67 0x23c235fce491059 0x544a346c1802a 0x1b3600a8bd68d8b)) (q (w 0xb22369c5ff119d 0x5453742c9802a 0x1bc600a8d688ddb 0x1172155c0150555) (w 0x17fc5de4015802a 0x3862ff80e088bb 0x20fa011c0231059 0x1e5c41545ff91ae))) (q (q (w 0x1c162a08cae8de7 0x1c465db88fb0631 0xdf6282837d0605 0x141419684b3061d) (w 0x102411d44b3826a 0x1ce65bb85ea8e47 0x1a0433f85cd1919 0xc342a086de8b9b)) (q (w 0x1cee42d885d0dbf 0x208239ec2df1275 0x326a3a8c82909d2 0x1d44c447558ae2) (w 0x1dc62108cd48ecb 0xa5a3bbc1350bcd 0x20c4742882502fa 0x126427b882f0b82)))) (q (q (q (w 0xa5a3bec81d1002 0x130c3f58825031e 0x126427b877d0996 0x13dc14b477d9002) (w 0x1e2674288250932 0x64c3f58757103d 0x1e240ba818f032a 0x2fc23c5ce85104a)) (q (w 0x14bc1a8418f831e 0x784177818f104a 0xcec3d7881f03f2 0xadc16f82c7066e) (w 0x20c46628a1519b6 0x13dc31f882f0f16 0x209a297c8010932 0x7dc41486df0c8a))) (q (q (w 0xa442d78a3118fa 0x32a23c5c67f0d02 0x15e4287850d0e52 0x15e60f086690c4e) (w 0x20ac1448be912f9 0xb7c41888290af2 0xa9418a45798ade 0x24ec2ec853f0c0e)) (q (w 0x25dc0fc8579042e 0xbec16f87af0f76 0x20c46628a15056e 0x14bc40084990f16) (w 0x13144124217905e 0x126450a8bf116ee 0xa5a29fc82f1002 0x19a624c857989fe)))))))) (q (q (q (q (q (q (q (w 0x20040bd84c5104a 0x3d2394c217103e 0x14fc418872916ee 0x20bc10b881f02f6) (w 0x85e29788010932 0x132c3f986691001 0x85c394c4c3104a 0x1e2e24c8296842f)) (q (w 0x6343e98a13103d 0x2834311418b8316 0x1d6c418478f9426 0x1264714853f1056) (w 0x1ca44178217102e 0x62c2608645104e 0x14bc4f484c50fd6 0x1e3c40f475b9002))) (q (q (w 0x13143f5818b0eb6 0x85c297880113d2 0x20ac56487d28eb7 0x1fec46181750326) (w 0x20bc4008499198a 0x17242e98d8e8327 0x98459b86f28ba7 0x174c0dc834f1b1e)) (q (w 0xa4416a85af05b2 0x20c433f86810c2e 0x64e41784990326 0x20bc24c84bf04a9) (w 0x185c3c642d9903e 0xadc4618d850f2a 0xb6454a882b115e 0x207c0ca853f1062)))) (q (q (q (w 0x209c3ad88250326 0x205c394882f0c8a 0x200424c852f042e 0x20040ca86688327) (w 0x1bdc0c5865e842f 0x130c28a84c50fd6 0xc841a08217104a 0x20c40c9881d1002)) (q (w 0x1bdc0ca865e85b3 0x27a426384bf104a 0x207440083210682 0x63429f45158326) (w 0x209426184c50fd6 0x200428a82d9042e 0x20043be818a831b 0x13143f589e90326))) (q (q (w 0x1434172857a8317 0x170450a823903f2 0x200424c832d198a 0xadc3dd87af105e) (w 0x14b44184217903a 0x2b8c29c882b042e 0x130c26287eb0976 0x18a210bc52f0326)) (q (w 0x2e64414884703ee 0x100c1bf83ad077a 0x1d4506864507b6 0x14cc38488211b86) (w 0x62c2978a13042e 0x20044f483030d5e 0x63440f8193103a 0x6361ae84e48317))))) (q (q (q (q (w 0x7b20c9cbf51055 0xadc3af84ff02fa 0x200424c818b104a 0x7b64e782008317) (w 0x20740ca802f103d 0x12646118777052e 0x6560c588231002 0x208210bc6650fa5)) (q (w 0xf8c1ef82ff07fe 0x1d2c340882b0b5e 0x28a4332891f0fa6 0xd9415b879509aa) (w 0x1264181874f169e 0x62c0ca88251046 0xc0c3a78b4d1912 0xb660c588230932))) (q (q (w 0x3224491837310d1 0x207c017881d026a 0x1d3c3ac8b4d05b2 0x208c40084990606) (w 0x4d60ca88250316 0x2d320cac1ab1911 0x208c181874f0932 0x5f45f842d98316)) (q (w 0x20c44008499104a 0xb9426b8c8885cb 0xb660c5813505b2 0x17f2172c505163d) (w 0x177c2d7882b087a 0xcdc44f823904c2 0xcec17742ff8ade 0x28a417f82e50672)))) (q (q (q (w 0x1eec4008c8901fa 0xadc3d781f903c2 0x28540c58823198a 0x4d441882d9105e) (w 0x5242f342e58932 0x200424c8bf10a16 0x4d441882b70f76 0xb64417818b1046)) (q (w 0x20941728b4c826b 0x1264181874f026a 0x289209ac18b1046 0x4d424c8a1505be) (w 0x2ba471a85428293 0xaea0c5c6d70d36 0x62c3bc86a30b76 0x189a0c5c3230472))) (q (q (w 0x1a942a182bb066a 0xabc37f87250e5a 0x268421585510316 0x25dc3dd848b0722) (w 0x78415e86b105f6 0x186415b87af03f2 0x40424c8a1505c6 0x2d3c411418b81fe)) (q (w 0xb640c58b4c85b3 0x13144118149103e 0x52624c83030e9e 0xb7c0a4839f0ded) (w 0x4d424c8649142a 0xc0c3a78b4c8293 0xb664118c890317 0x52441784c309ae)))))) (q (q (q (q (q (w 0xefc4bc41498932 0x396c5b68b350802 0x18e4054836500ea 0x134c4ef89eb0932) (w 0x5fc2618823026a 0x134c4ef8c890fa6 0xb963f581350986 0x207a16cc49905b1)) (q (w 0x14b429c81a504aa 0xb9441785190932 0x4d40a4883105b2 0x10243a08c2884ab) (w 0xc0c48e88291cb6 0xdcc3328925138e 0x20c428c8255033e 0xc5a0a4c1350292))) (q (q (w 0x1724414425585a6 0x281434d86811b7e 0xa5c1c6883109ee 0x207c0c487b10e6a) (w 0x4d424c84d1191e 0xadc3af8149104a 0x3af216cc3030eb2 0x4f40b782e5808e)) (q (w 0xa5c1c68a050d36 0x62c07f810116d6 0xbfe18187590d5e 0x207c27e802f1061) (w 0x20bc17f818902ce 0x1d3c3ac8b4f05b2 0x62c181810101fe 0x209424c882308be)))) (q (q (q (w 0x2ecc6e942d98292 0x61c40f87d30673 0x52441281350312 0x1bec08d80ba8677) (w 0x1f4c035816102ca 0x20ac3a38e251042 0x20c420484f7152a 0xcec39a8b6b052e)) (q (w 0x132c41783030ec6 0x4d424c82d9097e 0x2afa08dc149104a 0xd840c6806b15fe) (w 0x3cc16d867e8677 0x4d40b0816508fe 0x54e0a9825481e7 0x1a6c04180931041))) (q (q (w 0x4b41a2816f01f2 0x24005815302be 0x137c079806701d6 0x2dac20482bd086a) (w 0x1fac0c18499105e 0x2e09a8149104a 0x7e400583951409 0x1ebc33f86170522)) (q (w 0x12644178b6b056e 0x52441287eb0306 0xcec263400b89ee 0x208c09a84f70016) (w 0x52441287eb0a96 0x1fac0c18499052e 0x2afa005c149104a 0x14743408aff07d2))))) (q (q (q (q (w 0x142075c4c7097a 0x19fc14882db0372 0x2c075818d0f12 0x152c4118183026a) (w 0x2e0a488250fd6 0x355a028cccf102d 0x46c3f581830016 0x2e0a488250932)) (q (w 0x6243f58c7b103d 0x1e2c41240eb8306 0x209407584f70292 0xc9c17740f38292) (w 0x336c0fc81e10656 0x20bc24c8cc5142a 0x13240b388228237 0x1fac08d88311432))) (q (q (w 0x1d3c3ac81830312 0xadc18182970f5e 0x4d424c84f701e6 0x2c40e8149104a) (w 0xb7c4d982b881e7 0xd4208dc49906a2 0x46c4188a1505be 0x54e4178499103e)) (q (w 0xa40b0c6451045 0x1aac397872b08e2 0x209c4a8831f0db2 0x20ac46187470bc6) (w 0xadc3af8719103a 0xa5c1ea83030e9e 0xe5424c8149104a 0x20bc32682e905c6)))) (q (q (q (w 0x1cac716895082cf 0x19d20f0c4210ee2 0x12fa12ac1ff063e 0x2d3c41186450f9a) (w 0x954355872b071a 0x78441589b51052 0x185c30d86191062 0x7e437b82e305d2)) (q (w 0x1c64417881d03e2 0xd04181874f0f5e 0x1ec414b83d50812 0x62415b875f0932) (w 0x17aa0f0c149104a 0x1934395831f151a 0x7c630d861d176a 0x153c21586dd108d))) (q (q (w 0x33fc15d84711062 0x1b64355877b0e56 0x1ebc0a488250932 0x254212ac5db056e) (w 0x59c12a831f1346 0x7c415c82e305d2 0xf540f0856f072a 0x6243d882970812)) (q (w 0xadc38c875f02a6 0x5244128499105e 0x54e079800b103a 0x2eea0b3cdef11e9) (w 0x1fac0c188250a32 0x5e410b88248313 0x85e0c481e182fa 0x85c400851911bd))))))) (q (q (q (q (q (q (w 0x39bc19c881e84ab 0x146412a87d30523 0x5d40c482171002 0xbcc5b98dcc8313) (w 0x19940ba8290842f 0x9540f0880084ab 0x7845dd87ea83c3 0x2a244f3867e84ab)) (q (w 0x1fac12a8183104a 0x60e0c4817503c2 0xd44514811d1855 0x61c3f588250a6e) (w 0x6240ba8b7502fe 0x20020c4c1830fa6 0x60c3e9818902f2 0x5e43ab87ea8307))) (q (q (w 0x5de400817502ee 0x5e61b084830751 0x20040bb817b103d 0x28a4053853c82ef) (w 0x207c5d88b72814f 0x28ea0c4c1771cde 0x6220f0c0ed16e6 0x2ec05f806b014e)) (q (w 0x28ea05fc17702ea 0x9560ba818986ae 0x36dc21f40b38166 0x5d41f280b31452) (w 0x13641fc40b382ee 0x7840bb81750256 0x2fc05980b91a16 0x622059c17702ea)))) (q (q (q (w 0x5dc68580b3015e 0x140451440af82ea 0x6267158176817f 0x207c0c480ab06ad) (w 0x2406d80bf1cde 0x484010812b02ee 0x21b2055c0b302ea 0x154084815d01e6)) (q (w 0x84055800700ce 0x5dc0ba812b0242 0x342c73740678166 0x5dc5b980ab903e) (w 0x1ac05382548167 0x2bc0bb81750182 0x5dc07680b2814f 0x592033c067014e))) (q (q (w 0x5d41798b731bc6 0x29e08e811702ee 0x5dc0ba851702c9 0x207c033811d1cde) (w 0x2ce5148e6e815f 0x2ca057c81f015e 0x5dc40f80af00d6 0x23d403480a680d7)) (q (w 0x1ae033817700d6 0x5dc03488f50155 0x144c0b240a780ce 0x29c737817702ea) (w 0x56a055c0670226 0xbcc5b980b917a2 0x2be089817702ea 0x5dc00480db1c55))))) (q (q (q (q (w 0x2ce03380a70226 0x8405980551c55 0x19c053811302ee 0x2ec21f8e6e8043) (w 0x2bc40f80ab0042 0x86053806702ea 0x10fc18081e90181 0x19c1a08e6f088a)) (q (w 0x48c0778129014e 0x5dc03581750042 0x207c0b380668043 0x5da010c1770042) (w 0x4541a840559a16 0x5d402a8e6f103e 0x59c09240678042 0x154737881f01e6))) (q (q (w 0x1ae0ba817700ce 0x85c01d817909b5 0xcc035886d02ea 0x5d441280eb006a) (w 0xdc02a8e6f103e 0xd5a019c0670042 0x5d4076811916e6 0x2c46de403582ee)) (q (w 0xd4019816500d2 0x8402a8e6f103e 0xd42010c17702ea 0x344c412403382ea) (w 0x23d40b2806d030e 0x1f4c0bb81750066 0xce0108b750042 0xd62d883b30c25)))) (q (q (q (w 0x2b5201bc02116e9 0x208c0728157093a 0x2f2c3228cc5142a 0x9b45f98035104e) (w 0x20bc093881700fe 0x4ac47b82df11ea 0x20ac228844f074a 0x5dc0c1883102ea)) (q (w 0x102401087d3006e 0x208401983e109b2 0xe946e3812a806b 0x5d401a858b089a) (w 0x136401b802102ee 0x237a01ac03307c2 0x115201dc17511fa 0xec1f081830a3e))) (q (q (w 0xd45f687d309b2 0xd6019802102ee 0xd446f85171569 0x1f4c0bb8033006e) (w 0xeb460840338042 0x27c40e8061027e 0x6ec60a81270632 0x296c27b815902aa)) (q (w 0xcc07681750a6e 0x20ac20c8b751cb6 0x5dc0c388250b16 0xd601087d31042) (w 0xcc01a811d1449 0xd60bb802116ea 0x6f412686f90579 0x205c04f826d005a)))))) (q (q (q (q (q (w 0xe9447a8113024e 0x14ec5c383510732 0x2dd472d81750a6e 0x61c412858b1056) (w 0xd400480210fa6 0xd60bb803301d2 0x2dd401a811d06a1 0xd6019802102ea)) (q (w 0x3bc4f981750a71 0xde01a81770066 0x27cc01b88f9170d 0x5dc01980ef02ea) (w 0x843e988df006a 0xce0c0881e8043 0xd601087eb174e 0x1fac01a8b730065))) (q (q (w 0x6043f540338042 0x5fc3e940378042 0xce01087eb0066 0x1f4c50a835f1999) (w 0x1fac0c1883102fe 0xbd441782df0042 0x207c0ba817706a2 0x285201dc033006e)) (q (w 0x20bc01d8825096a 0x207c1a882df05ea 0x60c4188175006e 0xde01980210fd6) (w 0x209a01dc0211599 0xd7c66689911796 0x20bc16f803b006e 0x20ac0ba835105ea)))) (q (q (q (w 0x5fc3e980350532 0x843f58181103e 0x32010c1770066 0x4f4679881f0dee) (w 0x12a46c18a0f102e 0x20bc010810b01fa 0xce14580cc801b 0x3201ac1a31a11)) (q (w 0xc0c38c86c30d5e 0x208c006c7eb056e 0xd7c0d184451a16 0x2a201bc4391042) (w 0x15603a803b9912 0x840068821118e 0x32242cb400d9046 0xe6c00640618042))) (q (q (w 0xd401b8a7b1c12 0x68c685835f088a 0xd9404b8978801b 0x1d450684911796) (w 0xc0c0c580a90e9e 0x21d450640378042 0xdc01080a9068a 0x346448061103a)) (q (w 0x197a01bcccd1046 0x207401088310646 0x9e44ea882a80cf 0x8407a85eb0932) (w 0x6946418c1a80d3 0x145c2188c8480d7 0x1ae0d2806b170e 0x1f4c033851900d1))))) (q (q (q (q (w 0x21b2033c82f001a 0x9e42f540698292 0x8403489d51056 0x2e4c4e6406d8fa6) (w 0xdd4603858f102e 0x145c2898cbf0862 0x19c0368519170e 0xdc035881f0dee)) (q (w 0xde00687d30042 0x3382033c6451911 0x1ae32088270696 0x144c53f80271319) (w 0x52400685370fa6 0x9841aa40279056 0x20ac1f5845910a2 0x2fbc410406d814a))) (q (q (w 0xb7c2b8879500da 0x20ac15b87af1a4a 0x1b400687d280db 0x524013882f198a) (w 0x209c415896f0e82 0x211c2d8804c804f 0x207419a85d91052 0xb9c170881712a2)) (q (w 0x19ec13c8ac303ca 0x68c40f87eb0fa6 0x26fc01381a5033e 0x20c415b830d0e32) (w 0x9e415828f0042 0x9e415b879503d9 0x14d43e9881f0812 0x9c28c87a11836)))) (q (q (q (w 0xeba013c1491056 0x1d041f983f506d2 0x2a418180fb01f2 0x10244108e5b08da) (w 0x13629a89d518b6 0x1fac00680210a32 0x1fac010804c80db 0x1fe61c881c809b)) (q (w 0xfac03e8ce10aca 0x1540b1409f8042 0x8404f882113c2 0xf0a04fc3030e82) (w 0x117c5c98823167a 0xeb453684ef103a 0x20842db8056814b 0x211c4f08d630b32))) (q (q (w 0x116c5c988231052 0x13bc40e813d08be 0x8453686c509e6 0x26fc1818759104e) (w 0x20a202bc817061a 0x396c1d9856500fe 0x2d5203fc0211042 0x109c4118075093e)) (q (w 0x1fc1f589e102c6 0x29404f8057079a 0xc0c33d8759102e 0x176c14785250042) (w 0x5441c587eb0fa6 0x13dc5c385170a62 0x207c0368831009a 0x209c0a481a5033e))))))))) (q (q (q (q (q (q (q (q (w 0x2e1a026c027001a 0x9c02685371202 0x162c03340278292 0x8400687d3148a) (w 0xc0c3578821004e 0x182c16288b2809b 0x2e143b685430c0a 0x31c09e801709da)) (q (w 0x29c42b28c2907e6 0x1f4c72d8a451502 0x1d0435788210042 0x106417d89770606) (w 0x20ac00688210fa6 0x136013854f009a 0x15e0cf863d006d 0x2e1c01381490a6e))) (q (q (w 0x14ea036c04d0862 0x1b4013814900ae 0x3c3834027809a 0x15e0138eaa809b) (w 0x67c4928cf117dd 0xc0a01bc03700db 0xf8c035407f8d5e 0x14e44158409118a)) (q (w 0x208c26787d30b16 0xdc72d8821098a 0x28a4186873f09ae 0x1ae0068537004e) (w 0x17ac16383350afd 0x208c32084f10142 0x396c436841904f2 0x323c6978a7f103e)))) (q (q (q (w 0x1f4c01380210c92 0x20c45c3838b0a26 0xe0a04fc82b0a32 0x209c67083f3075a) (w 0x208c18680d50e7e 0x208472d886d0832 0x162c415809f006e 0x1f4c03585190a2e)) (q (w 0xea035c027001a 0x8401b8e5b10da 0x15c0358027001a 0x21b464485488077) (w 0x67c3e980270042 0x3401b88210076 0x962006c0271d56 0x23a01dc1b5041e))) (q (q (w 0x19ca02bc17b0266 0xc3423d86ad09ee 0x27e2b2881c80d7 0xdb2050c77f0575) (w 0x209424c80210812 0x152c41140a58292 0x209426887eb098e 0x117c01440a78292)) (q (w 0x33ec66280a08053 0x1b6c01440a1905e 0x1a6c5024029940a 0x208459b86768157) (w 0x1f4c21284171056 0x46c0ce81a109be 0x13dc052836d026a 0x20c4053882f052e))))) (q (q (q (q (w 0x12640a488250e6a 0xbfc5a740a58042 0xe540f882cc815f 0x15f415c81df045a) (w 0x1fac37b85a90332 0x207c0578823097e 0x1d3438c882f014a 0xdb4053873509f6)) (q (w 0x126414b82fb056e 0x209409a81470042 0x66c0a940a58292 0x2940a4818d026a) (w 0x63431f84dc814f 0x2941b0835d0292 0x36943768950815f 0x20bc7198b391062))) (q (q (w 0x208441582d90996 0x1c6420b84250846 0x126414b82b706da 0xd740a488250042) (w 0x207c0cd87d3014a 0x2c609a80af033a 0x2940a486451675 0x2cc26582d88167)) (q (w 0x2e00580af0162 0x3fc49989671d79 0x13e409f838d002e 0x24fc5a7818b0aca) (w 0xbec17e836d0e9a 0x8424c8823052e 0x2941e58149104a 0x20a2058c00b103a)))) (q (q (q (w 0x13d445386030c52 0x11c3e988210622 0x4fc03b8083008a 0x1d417e893f0e1a) (w 0x2ba059c0210aca 0x396a057c0b10996 0xdb420480a70806 0x2c40e856500ea)) (q (w 0x12640578149104a 0x1b1434d40b18042 0x1f4c1d685cf0173 0x13e400780a70162) (w 0xdb42b285970166 0x2c40e80af052e 0x52441280210932 0x3640f5400b814a))) (q (q (w 0x29618b815f05a6 0x8441081931049 0x2be6ab8824814f 0xa72058c4a1075d) (w 0x308c2f340b389fe 0x2fe6ac88788177 0x2152060c2d1069d 0x1b7a066c95b13ba)) (q (w 0x102410440d58b62 0x20fc347883281b3 0x3961fb830281b7 0x336066895b1065) (w 0x214a074cd61102d 0x364c11d40eb9146 0x196c41240ed8fba 0x205a077c7d31056)))))) (q (q (q (q (q (w 0x23d46fb40f39732 0x4260ce89550512 0xba089c28906a5 0x16c29a41158c8a) (w 0x4661908e18822f 0x46e041813d02dd 0x47642d8e930fbd 0x48613c81850bd5)) (q (w 0x48e0b7889d03c9 0x49613182670d55 0x205c46689ff03a1 0x4a671b81ea824f) (w 0x1f5a095c1b519d5 0x30e06187ef02fe 0x207209ac283102d 0x152c3f541538b2e))) (q (q (w 0x355a0aac823104a 0x56e4128159925a 0x1a5a0aeca1313d1 0x17920afc2b70e32) (w 0x9ac0b2c2bd0112 0x5b20b3c82b1042 0x2ada0b8c1711aee 0x128402181390026)) (q (w 0x62c054834501ca 0xe3c0fc404388be 0xba072c5750aae 0x2acc62a417790da) (w 0x5fe10d89ae82f7 0x65a0c0c27f0ba1 0x13ac70241838946 0x61618187410d22)))) (q (q (q (w 0x61e74a874114ad 0x14820c4c3d3147d 0xc3437a899b1a9e 0xfc42738ae6831b) (w 0x330c18187410e9e 0x13320c9c85f10fe 0x5f431541978c7e 0x666098852a82fb)) (q (w 0x13c20cdc4f1103d 0x211c305419d9742 0xc0c3578d70834b 0x7463048888836b) (w 0xc320f0c1851d25 0x8720f4cc9b0eea 0x7b621685c5163a 0x8da0f8cbd314b9))) (q (q (w 0xadc29087950aa6 0xcd417486a2842f 0x1c645ae84f10bd6 0xedc5a4421d856e) (w 0x39c15382ce845b 0x1b6418e82e30c42 0x70c372869f06b6 0x9560228aee81cf)) (q (w 0x1d0c03b80830851 0x13ec502835b0d36 0xaac36f428389f2 0xa762768b428523) (w 0xad4250849b075d 0xdac1a6845f02d6 0xc0c3ac874f0d5e 0xdac66f830282d7))))) (q (q (q (q (w 0x11c2328a3e854f 0x218c68b8a370baa 0x1732155c3030eb2 0x11c35042b59432) (w 0xb84161823c8573 0xe3c05542bb855e 0x13ac1f883f30026 0x1d42055c11b0272)) (q (w 0x246c1d342c58b5e 0x130c5b48b2d052a 0x23f457589490982 0x2e6c66d4295886e) (w 0x5760ae8536859b 0x20c2167c5c707dd 0x1c8415e42d18c4e 0xb6e71e881685b3))) (q (q (w 0x205a046c08d102d 0x2dfc23a42e78516 0x1cd4389806f0d32 0x14a419184fd0e8a) (w 0xadc38c82fd125e 0x9ac2f282bc85e7 0x41e083881685eb 0x198c2c38583043d)) (q (w 0xc0609c8344843f 0x460088013081d 0x4e024804b0c51 0x205a188c1db19d9) (w 0xc7c0e2420f841e 0xc9e2d58816838b 0xcae0068e890689 0xbfe5e082ff1d75)))) (q (q (q (w 0xa219cc01302dd 0xdb43a78b4f071a 0x4aa014c303052e 0x36fc34d412b84fa) (w 0x5bc02582a684fb 0x104457384630106 0x10d43a6873f15a6 0xc3414b836d0202)) (q (w 0xdac30782bd05f6 0x3af45ce816e8097 0xc0c3ac86af0a52 0xbfe25182fe8677) (w 0x10c2948a591141 0x12c410434b8052 0xee13f803a8097 0x9fe42d8bf510fd))) (q (q (w 0x281407f810104f9 0x3ac443845f090e 0x208c25084a3106e 0x9f6210836c81d7) (w 0x7a2025c04b04fd 0x7dc0de86df12f6 0xd3623b882884ff 0xd4e00687d91001)) (q (w 0x3440043559062 0xd2c172856486af 0x1d64412881d1b52 0x29a172c8230606) (w 0x2ec412434b925a 0x5f440040bb9046 0xd6e412817d903a 0xe0e251863b09c5))))))) (q (q (q (q (q (q (w 0x20ba1c6c4a309c5 0x20ac1c7c82709c6 0x31721cdc92d0733 0x18bc43041cd839a) (w 0x1dbc2a2439f88a6 0xe9e1f6847a874b 0x1a0427b85e702c1 0x21a40b043a98b86)) (q (w 0xfac6d483a9075f 0xe9a1d4c945127e 0xc0c357816f185a 0x24fc1d48da9104a) (w 0xea65e58021128a 0x20a449983b30171 0x2e618186af0236 0xe9c41784f91492))) (q (q (w 0x5bc04387630bba 0x208a08dc3030d5e 0xa2c67243a786be 0xfac1d785c31cb6) (w 0x23c49f8817027e 0x4fc1d48565128a 0x76c6a3428b903a 0x66c33a865f0552)) (q (w 0x251438680cd1d06 0x20c41a68dba876f 0xedc32f82ad0b2a 0x165c00680cd1d06) (w 0x21c041813f011e 0x207c4a2870d0aca 0xea440e828b105e 0x17ba145cbcb0042)))) (q (q (q (w 0x396c400866516ee 0x11240d189488753 0x2cdc4e88e3e876f 0x1f521dfc74b086e) (w 0xefc17243c38cca 0x153c2e188210c8a 0x191417243bf8516 0x52408b43cb8a9e)) (q (w 0x20841e58437079b 0xb921dfc28b077e 0x24fc322882306aa 0xa2c2a783bf128a) (w 0x1d346c383fe8517 0x195436783ad0812 0x117c09f88d903ea 0xd564a0840483eb))) (q (q (w 0x77459c831f133d 0x1c840eec69b0d4e 0x60c3e9876700ee 0x1d41aa84090876) (w 0x209407f810103ea 0x117c09f892d1252 0xac469a870083eb 0xd563de89cc8563)) (q (w 0xac616180c90561 0xa2e010828b1795 0x20aa1dfc3bb0d89 0x1bc40b0428b8516) (w 0x2084417828b082a 0x9c1d44161904a 0x9c166883087a7 0x159439083d3144e))))) (q (q (q (q (w 0x58440e882f057a 0x9e421288e082c3 0x5841f583ca859b 0xc8401388008797) (w 0x17c4411419d833a 0x1d6403a86450806 0x10e409f83030aca 0x584145881d033a)) (q (w 0x2f2c40f80210796 0x6761ef868082c3 0x3fc3958e2d0c11 0x165c29484f90842) (w 0xba441484870de2 0xa2e09f882505c6 0x8ea1e5c5190c49 0x20c211dc40b0a12))) (q (q (w 0x302410543d395ca 0x18bc1cf888c8417 0x1cac2558670873f 0x7e211dc23b1492) (w 0x1822050c0a1072a 0x28d40fcc2c10192 0x20040ed81310232 0x1abc066865f09e2)) (q (w 0xe5615e86b10606 0x46a1eac4e90e75 0x1d6441288211b52 0x584147817b0606) (w 0x66619081988237 0xf6e27f83210e1d 0x26bc62a84331431 0x7d441143e1851e)))) (q (q (q (w 0x20bc1ed880107c2 0x26bc0fb8479104a 0x207414788f3075a 0x81a0fac11b02c2) (w 0x3c31485990d8a 0x12e2103c5970aca 0x3ac2308397090a 0xd941b6846d0aae)) (q (w 0x100c2038409134e 0x271410383ad0772 0x3c35787590ee6 0xbec4a2852900ea) (w 0x15942cb83030a82 0x5844408887027e 0xf6410340eb8bb6 0x1ba21cbc59914da))) (q (q (w 0x155c6d68b390aea 0xd943ee846d081e 0x100c203843b134e 0x27141cb83ad0762) (w 0x1c8403a800f0ee6 0x165c17d89450eb2 0x21c418182bd0aca 0x176c4b1887310f2)) (q (w 0x155c273864a872f 0x10241b28b0516d6 0x81c1d68403080e 0x14a43b98977138a) (w 0x27c03a82fb128a 0x209c6d48829108e 0x19b40b0839701d6 0x20740fa811b0bb6)))))) (q (q (q (q (q (w 0x46e156810281d7 0x20840538b171055 0x3ac336882f104e 0x58415b87950ebe) (w 0x3fc19d41f5904a 0x18040728abc840f 0x13d419284f90c06 0x1ebc023804514da)) (q (w 0x1dcc1818759056e 0x1bac1dd432585f6 0x1a8404586c50d72 0xc7418f8d428117) (w 0x22c0af868f16fa 0xb340078207064a 0x15c42b285970a52 0x1e544138da91056))) (q (q (w 0xfac4178161056e 0x3fc1e78b9c840f 0xe5e00785e71afa 0x19b40fa82071049) (w 0x81e40e859501d6 0x114c52484ab1225 0x20841ddc41517ea 0x3ac41543db904e)) (q (w 0x2b5c1b780e687c3 0x9c413b822d0aae 0x1d5418d85710a82 0x10545fa8453104e) (w 0x292440e81f507c2 0x1d7c0b38821105e 0x271417d8773056e 0x39e0b080eb128a)))) (q (q (q (w 0xfc1d686c50d41 0xfac11f8979080e 0xbac08d403f80ea 0x1a3c53380810516) (w 0x441b2803f102e 0x211c04f859714c2 0xbec3b98829104e 0x20ac16682bd0d62)) (q (w 0xadc073881d105e 0x39e0758161040e 0x1b1434d845b1265 0x39e073882481d7) (w 0x46e11c82e90169 0x1cd425584b10a4d 0xadc3dd84fd0e8a 0x24bc54c80f083eb))) (q (q (w 0x1c6438d870b0ea6 0x39c41840f18646 0x2d741748aee840f 0x3c44c28045044e) (w 0x13f455283b50d2a 0x367c1918619027e 0x20744178595040e 0x19440fd40f1904a)) (q (w 0x1ebc3dd84ab0962 0x186415b88c30f2a 0x20fc422883b0ae2 0x1bb4214422d9086) (w 0x874087847b0b6a 0x1bf43938cfb0476 0xabc37f87010e06 0x2d74072860701a2))))) (q (q (q (q (w 0x1d8c3d7877312ee 0xadc17d85db0e42 0xaf430c83030856 0x211441d8d37045a) (w 0x632116c843107a 0x4ec09b82a9037e 0x205c40d868b0616 0xb8c08d4137910e)) (q (w 0x1a6432f87bb0a12 0x46e19182b715ca 0x211c41380e51229 0x141c17182e90c8e) (w 0x1ebc3dd87730a12 0xbec34c865f0236 0x20bc30c8323056e 0x3c411685db040e))) (q (q (w 0x33fa08dc16101ce 0x276416485b1020a 0x1e544408887111a 0x221209dc2b70f76) (w 0x1504072418d8bc2 0x634313887f122a 0x8e42848507045e 0x4ec30c8b5d0d32)) (q (w 0xc8c5728afb03b6 0x1ebc3dd87731062 0x46c15b82fb0e32 0x3c40738161045a) (w 0x4ee23889148237 0x39432381db15ae 0x271432f8cdb16ba 0x1c643d787bb0ee6)))) (q (q (q (w 0x25141918ae50856 0x21ec30c82b705f6 0x21cc41c887910e2 0x39c078811b12c6) (w 0x8bc2cd40e782c2 0x7540f440f183fe 0x5bc02686288237 0xab41848307068a)) (q (w 0x1aac0d987ab08e6 0xc0c357831d063e 0xf12026c2fb12ee 0x94c2218acb080a) (w 0x170c75b8e810d02 0x11e44d788f30432 0x6360738161051e 0x1a9c0eac07702dd))) (q (q (w 0x1e407d80f90d76 0x1e60d986a304f6 0x15f43f384990069 0x1f9a0ffc57704ea) (w 0x7fc03c867b076e 0x1ffc17585eb04c2 0x33418e831f0b16 0xadc38c88450bb6)) (q (w 0x20c20ffc3030d5e 0x1f46ec418d831a 0x179c41142078b16 0x247c1aa8c8106ea) (w 0x1f3451489d509ee 0x1f441038807086e 0x1fac103c58b0cca 0x8660b083030d5e)))))))) (q (q (q (q (q (q (w 0x862116c6650fa1 0x86619080e705d6 0x1fa403c85770235 0x176c006880f101a) (w 0xc0c35782b70e32 0x1abc103823f0bd6 0x1e44314411b8606 0x150410186ab18c6)) (q (w 0xa2e407880d040f 0x2a1c3f082070fbd 0x9a4133828b0a32 0x8642f5811b102e) (w 0x39c190831d063e 0x27140c685db105e 0x46e40e8161128a 0x2bf2103c2ad0c11))) (q (q (w 0x4641138045001e 0x20040cc8a351b86 0xaf435883030d5e 0x197c17482e309e2) (w 0x86400680e68433 0x46e417881d0236 0x4c408c82ad03a1 0xba43ff858b102a)) (q (w 0x7fc32f82e305d6 0x211444182bd0d62 0x39c0b0818d0236 0x8c41eb411b905e) (w 0xba41a18c4f051a 0xae20c6c57105c6 0x3ec07c8907081a 0x376427b87ed0412)))) (q (q (q (w 0x19943d085af145e 0x1f54355867d0cfe 0x185c30e861b0932 0x2644090827104ee) (w 0x63406d85eb0ac2 0x1abc15b87af0f2a 0x20fc2b880e70606 0x58441d882f0236)) (q (w 0x9e41e140fb8b2a 0x74632f84f11946 0x1f542d9867b15b9 0xba41a18665189e) (w 0xadc3ca8ca305c6 0x187456e41ff83a2 0x17ac2b0827104ee 0x5cc00c81ff01b6))) (q (q (w 0x3ec41e8d370eaa 0x39c41d883f03a2 0xadc3d7811b105e 0x36e0b082fb0ee6) (w 0xbac3fc818d0fe9 0xdcc0cf891081f7 0x17fa0e8c80d02e7 0x3ec0e88173031a)) (q (w 0x2c9c1d340fb8b2a 0x1fd409085190fbe 0x1e20e8c87f101a 0x1e843fc85771032) (w 0x185c24c8d2503f6 0x200428c867f01ea 0xadc3d7871903a2 0xc7419083030d5e))))) (q (q (q (q (w 0x8b20e8c5eb063e 0x3d20ffc5ff0242 0x7fc28c819f1886 0x1e5419080fb03a2) (w 0x9546e140f5856e 0x3ee18186af0332 0x14e406cc5af01b1 0x200428c81a30d02)) (q (w 0x9ac13887cf01f6 0x1fe43fa857104f2 0xbac17182b70f2a 0x9e411641d185d2) (w 0xab410542199022 0x90c1138045001e 0x66451a8dc30232 0xaf435883030d5e))) (q (q (w 0x82c0b982188417 0x3d432f84f103a2 0x58408d882f0b2a 0x70a07ac0db01ce) (w 0x643e886e50cf6 0x1d5433286d914c2 0x17fc4ae880f0a82 0xba43f582fb0ee6)) (q (w 0x4fc08e417385d6 0x179a08ec66500da 0x1b64a6806d0326 0x47403685710519) (w 0x102424c84c51046 0x14640cf89c70a6e 0xbac1a187eb02e6 0xc0c35782b70f2a)))) (q (q (q (w 0x5ce18f831d0642 0x155c00cc019194d 0x9dc3aa85410db2 0x2574407857111a2) (w 0x68c36a41938bfe 0x1f8c13a80788387 0x7463fc81c31032 0x1a0a0e1c1c30fbd)) (q (w 0x126430b853501b2 0x70c2b889911a4a 0x64c28c81d10242 0xadc3d787950e32) (w 0xbec3b983030d5e 0x17ac18f831d0642 0x1b441140d982e6 0x47424c84c51322))) (q (q (w 0x67c4e385370812 0x5cc06c81ff0a32 0x1b618186af0642 0x9ac36c801914c1) (w 0x1fd42a0875501e2 0x82a00cc7f70ff2 0x8640988119040e 0xba417182bd0d62)) (q (w 0x6400684f10cbe 0x13c417182eb05d2 0x36c07a806d0cbe 0x1dcc08d882f01ce) (w 0x5844a289c505f6 0x89c03c40199062 0x1abc09f8d9f061e 0xc8c15e86b10606)))))) (q (q (q (w 0xd9c57d8ae503b6 0x162c3fe82b70e32 0x210c572820b1026 0xf3c1f9406d8bb6) (w 0x20d42d7807d021e 0x11a42fb87d50812 0x15bc3d980350bf6 0xcd41308499095e)) (q (w 0x17ac50a81fb019a 0x19b465187ed0cbe 0xc0c3a087af01ce 0xadc38c8b5d0c32) (w 0xd60b0883b0032 0x8e4174850f0169 0x200c32f84f119b6 0x19b401a858b019a))) (q (w 0x2d7430c87bb0bb6 0x1c64073859500da 0x254a01ac019056e 0x2bec66d823903b6) (w 0x2d7401a832315ca 0x1c643dd806d0c32 0x39c2ed8019056e 0x358b2a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,1777779),(6,1843357),(8,517972787932028935),(9,58830448975883),(10,596749967690192573756363505693),(12,74960485203569021429489696),(15,569517707961641409315949715604),(16,33),(17,9335115480016474161266),(19,15100780659),(20,34760380886609173727002656),(23,139102583791803),(24,370271081194294296269087961412092477669382),(25,9187564030580252598417),(26,614091105937014905791985492000),(27,136354543034525),(28,1085497266461483153),(29,1085493966584275117),(30,623994626325274096917018099884),(31,579418507602421826429613367302),(33,34760380886608623366832150),(37,594280739692186898786828345376),(38,20605468108577185647626643623637221408),(39,139104932602043),(40,7453326847636038066222),(41,9335174030109896728768),(42,117657945890848),(43,43435071758365),(44,14027415695),(45,76473192207307015183794383),(46,121509860958363),(47,1053956125547126926),(48,14362542139),(49,16443138203),(50,15717511525130361974661126),(51,15503392791),(52,15101272279),(53,76471679362562207540445216),(55,4612203982966097403930),(56,1058448728715903022),(57,130302598029450),(60,3568508533403167699953619082723466814752555033),(63,287),(69,2150128559604493401518013673455622),(70,1085460978416574510),(71,43433863675930),(72,79724190687278),(73,968388282986668167),(75,1035941726299480203),(76,113809051148334),(77,1121528812326428718),(78,43433863675926),(79,12482510862),(80,4192877678203384614502672933163984582332842065),(82,8117409653533988569203),(83,131956429406296),(84,2147663886),(85,6775032938642011780032444294758427),(86,11585073224685896048666),(87,138553498206240),(88,240187269430962013459471024134),(89,3579064712148986077210),(92,70725259856286346761207814),(93,1008923974745088026),(94,586846450401634976841080094856),(95,1135043460572577885),(96,106115020251312),(97,105563317993505),(98,37783101264017565820608544),(102,1135012671697158205),(103,28110587807869520008265734),(105,113262181089312),(106,4612203994514123972650),(110,98416425255046),(112,626470506292979724547169566835),(114,113652235457531251960594505),(115,74961665822245421465477152),(116,932341891030114350),(117,284751297050632871943017152518),(118,106394770293986003725320208),(119,12987588814957059997728),(120,13355924648405873598509),(121,1035921382314131502),(125,2150096368025758672263366442221597),(129,3172948079714691530758),(130,13577312604388663763017),(131,72846414716920335799656494),(132,1085473624813707417),(135,563016481593196636),(136,9335137998013403193519),(137,132504104591520),(138,139103724642491),(139,76473192207307014848250063),(145,2398328957551801221134),(146,1842007985212497967),(147,8671005645371652227118),(148,1139531664017473651),(149,1058472369222705325),(154,97318121644078),(155,337598991677406690229849861601009112408108),(157,28110587807869521686265896),(164,15101272179),(165,97317987409966),(169,12482510870),(170,15034138776),(171,68727262289997),(172,9298276029016866299936),(173,1135043460573347872),(174,8302025743297773043857),(175,1080899648723738656),(176,136354945564858),(177,1085491219147604110),(178,355820107911782432),(179,1080977164629041184),(181,4243215061046969098246),(184,1824115082402201622),(187,139101174456434),(188,8154420248466060157078),(189,1139543212648317134),(190,12483526753),(191,9335137998015013806219),(192,9187564032779745616045),(193,12987052816778589241376),(194,436892596376313870),(195,864735114222420015),(196,32039412249643040349700102),(197,63227824889878),(198,7464233779847732975262144062267449),(199,563003285641076761),(200,936862531476611143),(202,1013427576855863319),(203,1121525514932789455),(204,35738087669789),(205,105557143191584),(206,139102986543307),(210,13651644583309428277298),(217,222104838832168),(218,95667175555098),(223,31131758528153741401669642),(226,50180425807610790075323052444025741354),(227,792729753027223687),(228,8892371099300633370793),(230,1139543212647948402),(231,15705333875),(234,1288047087358976011),(235,1612345298024603689),(236,1324116017894711302),(238,6490670674305263026353152637091846),(240,10551974502760789975054),(241,15235178610),(242,1441187618644951072),(244,517972787999858726),(245,98968060182643),(246,1085496716705767610),(248,72846267097939997529555142),(250,37783396497502135961526304),(252,2170366398229201978841100374458391),(253,1693419988130267192),(256,1657386792527724592),(260,1657386792527921232),(261,34760528316430629858443293),(263,102815948431406),(264,1711436585663037532),(267,34156139364758386114945066),(270,14315236417676849315872),(271,41210956509473238913606868997055578287),(273,9187564045424532250829),(276,18438258805648117498970122),(277,1414190210337841178),(283,1657386792527921200),(284,1711436585663037500),(285,123323420671536547729367072),(286,1441187618913452064),(292,11142342363015744405542),(300,1035924683063902376),(303,932341341542989970),(317,33851841631294956146851856),(318,508960090112991264),(319,72844274655902706757886055),(321,277327888682510065198310744070),(322,1013430876330533017),(326,1657386792259289136),(327,15436898419),(328,307043890308155370335036063782),(330,8892344071655555342496),(331,53332488683552),(333,3579064711049474424854),(334,13651396822106863394843),(335,128658498511049),(336,139103322153074),(339,463918595677175822),(341,41874860328361451389454179286298779654),(344,4206132396423748182031),(346,1139543210299138205),(347,413),(349,792374110366181861467627921426),(350,432),(354,130307833053226),(357,846777586449307411857102946310),(358,124523824041332731275378705),(359,8892389103251701997713),(360,9297704011934028619836),(363,102815746982031),(364,321),(365,1085481321059459118),(370,67707741942615540926890016),(371,132503030603822),(375,2361439975203838165016),(376,297122838540062315287765139462),(377,37782510887127570012438554),(378,508942495175147534),(379,1139547611097399374),(380,106114617417881),(381,420),(382,416),(383,4464630033127012048928),(384,2147663891),(385,428),(390,424),(392,1360118426701742121),(397,36574175408367542557081632),(402,1349351631681939605335548982137672200410488843),(403,96720965417101575888158752),(405,15099756566),(412,10552019549200209526795),(413,2332739577027931809794160326754310),(414,37478951172067865624117276),(418,2147696662),(419,114860719424487788795879453),(420,129205166882862),(421,1117024664017354958),(422,1053911039999664207),(425,1558369174517866583),(426,1053963822799904966),(427,1843228),(428,2332739578539458082275106189066272),(429,15033909404),(431,123709487816849),(438,53332220182560),(443,1085494517682487497),(445,8560329705973458714759),(446,563008782595235866),(449,299615948062349128209197916192),(450,121510196109427),(451,1035945026109628550),(454,307045703955184262902547406880),(455,614087777295482460293917507616),(458,623979815102064576539602149408),(459,7017998481112257908718682608164879),(460,614090803520786277039308734496),(461,5030631862445970980695566952701984),(463,871584749913088770774127009824),(464,1139543211977072800),(466,4206335084793312657414),(468,6490997545790115716849687006240783),(469,50582501416989),(471,12766200868327232790554),(477,61151627521332319459823603763085172768),(479,99740291179273087862595594),(482,121509860958346),(485,9335065925023383658641),(486,76473192207307014311370867),(489,1134942844185083936),(490,70730646877534465519607850),(493,61151627783801297867886962025844973600),(499,1085491219147202705),(503,1085497266461343889),(508,8117508742071639507089),(509,8302030243050049241230),(519,517972787932479526),(521,106114953076896),(533,63779392733266),(535,116562259992721),(538,3547423),(543,123709286916241),(544,2213875024315052933134),(546,1121520013012082833),(547,2213875024315052933142),(549,1139543212648169641),(553,12987016787981905813536),(558,76473708756678421083684979),(560,29319734988387194905903110),(563,34457559077345613054541847),(564,1085495068646301872),(565,292766414593589277),(569,921139219441970303187357696050),(573,53332488618016),(574,1139547061005746291),(579,436899747228770336),(582,12618608887587232473170),(583,1085496715766096047),(585,76473708756678420748140659),(595,32989308665882),(598,1837521980254421017),(601,114860719424487788259008541),(624,76473708761182572614697112),(632,35738154827808),(641,139104932823154),(653,139102516387954),(657,138553297805468),(660,53331481591834),(661,32989308600346),(675,292764765258956817),(677,6510272537),(678,102816418185331),(685,1612416773058781222),(689,8892267506061763010702),(690,3959685134),(692,124807925784691),(693,1040445326933418126),(697,1139543209829310579),(700,53332219789341),(704,297139463225581012236298698758),(709,132506251927705),(715,3959685142),(720,3579082729849386254368),(722,842269348122902642),(734,33853944816841031007174696),(735,37480722275694266527842348),(741,842269348861263986),(742,1139543211641471157),(746,6174687258),(748,9298240006267967332527),(750,1585320400450592800),(754,15975173128199684227086),(755,63228093325338),(756,102816753729651),(757,35737886392352),(758,134702188085363),(761,72846304045474638944657577),(762,136902151151792),(774,9335174030111171772494),(775,463919145969901590),(776,96768164479022),(778,1139543211977146528),(785,2147721230),(788,58830449360938),(790,626470202548864780849680572531),(791,12987052816778924843040),(794,1135043461982658675),(795,1080987069696835665),(796,48384350666774),(797,563003285574213664),(801,2398346971400554889233),(809,102815948423283),(811,113259361599514),(812,139102986346610),(813,12987016787981905428497),(815,35738154893344),(817,1049465168827113642),(818,139103321661585),(819,481917599077490714),(827,8892384605152250298575),(828,292759817054060569),(829,35737282281489),(834,102816485163122),(835,102816485294194),(836,4612194957624229470234),(837,481918149437284378),(838,37782879758955349073412113),(839,508942495779250208),(841,3925385792954751072662623437688258224564846598),(842,37783211921946417352228890),(844,37783396411922745173442592),(845,213856219643910),(846,71031291772857637833588850),(847,216055242899462),(848,23575750664013640577925126),(849,213308745809960),(850,220455571390504),(851,222652312666118),(852,224851335921670),(853,224853617901608),(855,3514655),(856,3547451),(857,1950094375933706257),(858,3318025),(859,563012083009732650),(862,3481873),(863,1139534414810308722),(864,2398342472749400956954),(866,4966318099),(868,3514653),(869,3383583),(870,19647258443765338347929626),(873,102816082665587),(876,216057524879400),(878,1139543212648366288),(879,517973337956999210),(880,5132043903511762050329466895646862),(881,3186987),(888,544988887064903712),(890,3481903),(891,136352327991353),(892,3547439),(898,13355960682153647923242),(900,10552551026191699140667),(904,842269347921576050),(907,130307833077937),(911,29319845722916825407553568),(912,3547457),(913,1585381974309830688),(917,224306009833544),(920,32039633624114613744893962),(921,921139219441970303187357958226),(922,68725987016736),(924,1116976274834063392),(926,132504104591417),(928,3514703),(930,68725986951200),(932,32039633624114613744893979),(933,139104395993293),(935,3514711),(936,128656685760554),(937,3383643),(938,108203325485551235583762470),(940,3514715),(942,1040445325121503367),(944,36574286124867380446691360),(945,3514721),(946,113812741693455),(948,623996742093032377856596467912),(949,623996742093032377856596476104),(953,3449191),(954,3481959),(960,1062978719843836079),(961,70730646945142892467445960),(962,3947963563176890679313),(963,9187577554574280925337),(972,1040445877024571527),(973,132505983885488),(975,8053899350),(977,1139540460647653546),(982,63145794036037720617211347521329856569),(985,36573880323514957748928556),(996,132504104632497),(998,9335169526511208890573),(1005,139104060350645),(1016,1117015867252736089),(1026,105563586428961),(1056,76171219020335034714685615),(1059,128658296430691),(1061,911198831170329078187952701488),(1062,1085473625216508057),(1063,139104932954226),(1068,11806997106822568337440),(1075,128655343083563),(1076,12766200854577230307354),(1077,8892393606853006991505),(1078,1761394),(1093,1058448727910498350),(1096,933974),(1097,9335174032310597853400),(1099,8892389116998886039767),(1101,1360149213027319825),(1104,1837521980254511180),(1106,783720353071489158),(1107,1058459725644046478),(1110,3449209),(1112,13873068562588591915064),(1113,2140056527769685803014),(1121,544999334170386520),(1124,1020135437826175645975857856537),(1128,11806425149669892284448),(1134,123158188392481),(1138,1013423728900579470),(1139,34456304550111119189278738),(1142,1771099123350495248398),(1145,1139543212648317130),(1146,106115288629401),(1149,842269349062525062),(1150,1085491219751624864),(1151,14462787817083144306712),(1153,8892344074404871397580),(1154,7018310474949814195114133919711258),(1156,102814874558598),(1159,132503232192558),(1160,1139534415279685789),(1163,93469629595694),(1164,1139534415280070816),(1166,1013397887357255758),(1167,139103322218696),(1169,1139534414675976345),(1173,3247018808625516986390),(1174,136354475982937),(1177,213310893555784),(1181,132504104665263),(1183,3416411),(1185,968388282987126926),(1186,3408064),(1188,1085491219214500000),(1192,1441187618913386528),(1195,1085496717980688557),(1199,13208413754460270542886),(1202,123155772080155),(1207,28723617905),(1211,3449203),(1212,1053956125546889354),(1214,9298244509318241452204),(1216,138544975314976),(1217,623996742093032377854448730280),(1221,102816753819802),(1222,2039894),(1226,1918659564040838266886),(1227,32340684347767820887670790),(1228,3416435),(1230,136354878636147),(1232,13651153631026661179442),(1234,132504104665257),(1235,132505379938511),(1236,129207784136843),(1237,1558357079889813530),(1239,1139543212648317098),(1240,1058448728581586990),(1243,6510288921),(1244,2040035),(1245,594278926635913260167079264398),(1247,3481963),(1248,96218677321870),(1250,3416427),(1252,1085481323139809415),(1254,1053956675907190982),(1257,1139539913509134509),(1258,1085491220020134095),(1261,111225787599529898595065903),(1264,1085485721589465289),(1265,1080969475833340048),(1266,9150670557827942711496),(1268,123709622509772),(1269,136904298930380),(1273,123709286916303),(1281,123709823721632),(1285,9664061455),(1286,11678121999),(1288,3210107309380807507974),(1290,563016481593032760),(1292,139103053611165),(1294,9298244509318241820880),(1296,13356005721448725102666),(1297,106114885968032),(1298,106115221397657),(1306,1288061931168702486),(1307,1558314197057093658),(1308,114363102093451),(1312,1139539913509298381),(1316,12987052816778052313120),(1319,9298244509316563935374),(1323,3506368),(1326,8486466158589753508040),(1327,130307229155533),(1328,13208413754460270772294),(1329,7084094707692833284118),(1331,1414189110826254383),(1333,71032878418060948539039944),(1340,15090724729618744590346),(1342,1842040971433844776),(1344,1288072926284955665),(1346,1058470169796796572),(1348,123708816728209),(1349,9334966834837874622625),(1351,596758433233301074223644999712),(1352,1080992567255072912),(1353,157236001480729),(1357,4243124979158011674630),(1358,136902151184556),(1361,8486466158589753491595),(1363,936862535235526801),(1366,9298240006267967471818),(1368,198463056855046),(1370,1013424279059439769),(1372,8892344070006086434985),(1379,1085497266998477000),(1381,132506990485703),(1383,103375480398456633684475911),(1387,1630361895557636173),(1388,134702188298408),(1394,562985691509030944),(1400,1139544862318362829),(1401,1540294300318351379),(1402,1085496717980852429),(1405,11806479192865622130720),(1408,17531343052985563827470346),(1413,132506721845329),(1414,8892398124748231794858),(1418,8486479672687237652682),(1420,1585335794821431328),(1421,1139547609688015048),(1425,25995004526041467670028294),(1426,123160135016604),(1428,1612416773058781282),(1429,106115221397649),(1431,106113610752145),(1436,11806461178465904492561),(1439,9298244509318241714379),(1440,123155772473377),(1442,106114214731921),(1447,1540294300385599558),(1454,11806479223652350337056),(1460,1085495068377948360),(1463,205060126621702),(1467,136349642924089),(1469,138542827675677),(1471,114859759342597481028821024),(1472,1747432393037717551),(1473,129205167022126),(1474,27179311110),(1477,1819489987075645487),(1479,1040428282691068039),(1480,1085463728873414798),(1482,113809185431598),(1483,8892380109248801398926),(1484,1035924132972314758),(1487,896312544523829383),(1490,1085463728604979342),(1493,8670987641421523443850),(1494,106113409359918),(1500,8597119600884155211944),(1503,15503982681),(1504,28723388481),(1505,128104447197230),(1506,74962293205220159091564751),(1507,12550750355),(1508,12987070839973862440977),(1509,1892466),(1510,157232310493198),(1511,136905037275306),(1518,102816082509963),(1522,563013732679901276),(1525,1049453076279795854),(1529,544997684231667760),(1530,508960090113040416),(1531,1049465171377447046),(1533,129207784546474),(1537,544998783340371997),(1539,76170628643448889009602715),(1542,16980475997),(1545,102816149790890),(1551,9150287705671201398812),(1561,1139544862251368620),(1563,76473413397078220452782240),(1565,1053969871657287846),(1566,1135030814645682332),(1567,1121502421430042769),(1570,623994626140594960057253593254),(1571,130304208887976),(1572,129205167063086),(1573,139104060317896),(1576,9298280541963685331113),(1577,1378133375638200343),(1579,139104932954293),(1580,136902151110825),(1582,139104597450987),(1583,1558304301116940314),(1584,13651108587333000814642),(1586,1013423729169260689),(1587,1117024664621293736),(1590,1085491219280551951),(1592,1053956125748215946),(1598,1103511113872875695),(1599,131955220553809),(1600,12483526683),(1602,1013428127618662560),(1603,13824811023),(1604,14362542103),(1605,13651153631026661220402),(1609,128657693171867),(1611,138546049294443),(1613,13208386729564038815782),(1615,130305752514731),(1617,9150422813657874776121),(1618,76473450479738993033724076),(1621,14020088512500852023325),(1622,1558304300445851674),(1625,85772310077578),(1628,8892272009660383592600),(1629,4464512927989814886425),(1630,139104395952301),(1634,136347831410803),(1637,111612980969628),(1640,69521536640073127620591777),(1645,563016481593065532),(1646,1013416030842986649),(1649,1085495067438088337),(1651,1504245711217672239),(1652,6125438744705404038538038238920710),(1655,123158188490785),(1657,106114617417873),(1660,1288055334098911249),(1662,747805852612901954708832616486),(1663,1837537373954220104),(1664,309519165923789298674753200160),(1667,1013428677307007121),(1675,1135020362305347662),(1676,1013430876934668495),(1677,1121528813467697312),(1681,123708011618457),(1682,13872496542763753201720),(1683,891425031574052344718489354278),(1684,1085495067438227601),(1686,136902151151776),(1688,113648177664781274600841272),(1689,1121528812326477993),(1690,222654258888719),(1691,8634112156672665083962),(1692,15089981652178473156648),(1694,1013430876330533009),(1695,139104396075184),(1696,139104396083376),(1698,1085497268072161425),(1700,936862535235256395),(1702,1288142755608256544),(1704,1139543211104600221),(1710,842271545871089778),(1711,6493907013966452818001),(1714,1121524412400894064),(1715,3288653839),(1717,932356183070220359),(1719,932341341542989959),(1727,1121528812259319953),(1730,508942496047685664),(1731,1540340481685913687),(1732,4888645084745856537483413293563936),(1735,1053945129088696492),(1739,307042983687456023622700843014),(1741,15089999668772650590265),(1745,10470252679),(1748,1523739),(1752,1085481323140030609),(1759,190222692925451),(1760,1558384025240453276),(1761,1288061931168702478),(1762,132504104444057),(1764,8855473062466562695215),(1765,1139544862251368629),(1766,106114684493969),(1770,1080963428250927248),(1772,1288131758478589966),(1778,1121502421430018193),(1779,12886179873),(1781,132504104444049),(1790,7895909108658951888924),(1796,74961702814824861019668632),(1797,157232109068302),(1802,71335294263840300300902575),(1803,86447051188181290870636570),(1805,8892344067806324850833),(1810,1585329197751664657),(1811,13208765039629923311714),(1815,76473708761179823500034248),(1816,74962293200719307437891782),(1823,1139534415280079048),(1826,8670983143871089336523),(1829,9335065932723656450247),(1833,136901748490410),(1834,105563586494497),(1837,13825605647),(1848,132504104443920),(1849,1013428676904624273),(1851,123158188458017),(1856,9335169526511544615112),(1868,596757829582516449792287637680),(1875,132504104607790),(1877,2039922),(1880,1121528811319845036),(1886,1558308698827866138),(1888,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b60ed82e100f1 0x1ff403cc58b0729 0x3c409b823f00da 0x197c3578719138a) (w 0xc0c15b8541128a 0x210c443832315ca 0x19b407381611102 0x1b601a85db0032)) (q (w 0x1bfc11c85b70d49 0xba42c582af019a 0x43a05ac66d1946 0x11bc3d985b515ae) (w 0x197c50a81fb066a 0x2d7430380d1016a 0x1ebc3dd8977138a 0xbec4a2842b0e32))) (q (q (w 0x20ec41e8d37056e 0x1e42de40b58c32 0x8e41ec822f0fd6 0x1eec0ed82e305d6) (w 0xadc572865f19b6 0xc8c30c85db0cda 0x39c01a806d016a 0xd5a01ac01902c2)) (q (w 0x4ea036cae50416 0x21fc2a0842b01ca 0xf64117806d0b62 0x1dcc0ed82e30472) (w 0x197c66d87af0f76 0x186415b82fb15ca 0x39c417881d0646 0x207c00c8161006a)))) (q (q (q (w 0xd60fb86948033 0x1b620a80ab08a5 0x68c21f8a031c11 0x1e628c866506be) (w 0xe62055c9a70809 0xd8a05ac8230946 0x2792066c42f1286 0x32b441040d9873a)) (q (w 0x292416540db9052 0x20c412892d0a52 0x209c410866506d6 0x21b44118c890cae) (w 0x3c3a782b70ebe 0xd1418186af02de 0x772073c1610032 0x36436e40f180ee))) (q (q (w 0xe2c14140d98b86 0xf1c31781831546 0x101441280d90f9a 0x1f4c21d83e70806) (w 0x208c64480ff01e2 0x1d400780e710da 0x1c643af86af02de 0x176c15b8303068a)) (q (w 0xea206cc01902c2 0xadc38c8825001a 0x39e18186af02de 0x39c292886d0695) (w 0x207441780d90032 0x6443640e79b52 0x20bc06c8019016a 0x2d60b08da9103a))))) (q (q (q (q (w 0x247407881a90fa5 0x208c64480ff104a 0x5bc00780b510da 0xc0c1a287190d5e) (w 0x6407383eb056e 0x20c4417881d1b52 0x36648f8d18816b 0xbac06480450205)) (q (w 0xc8c57d84a70a56 0xd140b7800f103a 0xc0c38c86af1b52 0x20bc05a8485056e) (w 0x14ac07f88e6808b 0xba46d48345094e 0x207419183d315f6 0x208c15b871916ba))) (q (q (w 0x19b400c882f008a 0x1da40b14019816a 0x872022c437149e 0x20469a869b1716) (w 0x2d615b871916ba 0x207a073c07502dd 0xa9a00cc0210032 0x18f400c40f18766)) (q (w 0x34cc0c081ba81eb 0xaac17988308233 0x159409f800f0a52 0x16540bd881d0b2e) (w 0x18fc00c411b851e 0x3fc0588820823b 0x208c75e804b0936 0x159409f811d001e)))) (q (q (q (w 0x1d6408d881d0b2e 0x62058c0f50606 0x2c605880f59d56 0x4fc08dc8691319) (w 0x6440e83030eb2 0x209400c8eab0162 0x32941198d3e8163 0x12b447f411d935e)) (q (w 0x39cc48f41218db2 0x4de72d85371062 0x20046ec87091956 0x9c0a48821103a) (w 0xc0c3dd86af105e 0x4ee31e8bcb056e 0x15940478bad1cb5 0x20746d4882106b6))) (q (q (w 0xdb209dc13b02c3 0x24720b1c0a90eca 0x1d6417283530356 0x153c03388230606) (w 0x19e09d864507d6 0x24b431c836502c5 0x28d4400800d104a 0xc0c357881d00ce)) (q (w 0x18f409d86451046 0x28940be40679796 0x19e01080668277 0x20ac43386b71061) (w 0x1c520b1c8471052 0x324154833f0d4e 0x1a2c11580850102 0x1b7c0a3859714ce)))))) (q (q (q (q (q (w 0x209c1ad8da9013e 0xaf435882030682 0x58c33680670042 0x1a2a0b1c82900ce) (w 0x27c2cb86670562 0x58c41481739b52 0x2e620b1c021102e 0x1faa0bec407173e)) (q (w 0x389403b846105f2 0x1d7c0078cf30fa6 0xd6c04f85970a52 0x20ac0b18825056e) (w 0x18643cf41639b52 0x21fc27e8be510da 0x840b141819106 0x12c413985be82c7))) (q (q (w 0x3894146820909f2 0x22c2128bc90cb6 0x5842b883eb064a 0x1d7c411863f105e) (w 0x209c00782b70f2a 0x1abc0b788250a52 0x8fc03383450606 0x5ac19d408b8b2a)) (q (w 0x2094415808b01fe 0x1abc0b7800f104e 0x16540338303068a 0x2242045c13f02c6) (w 0x209c415882f0706 0x20940458eab00ce 0x586258827c8117 0x1cac39886c50d51)))) (q (q (q (w 0x11b431f882f02c2 0x14a41cb8823019a 0x1d40428081114e 0xd140b788210fa6) (w 0x1d646d4808f19f2 0x205c2ca83030d5e 0x2094436816b9056 0xe6a0c1c1630116)) (q (w 0x18ec27b88310a06 0x5ac0c18823090e 0x19c0b1808b104a 0x1224591408b8042) (w 0xdb423683d10722 0x1b7c314840f1936 0x7dc0de8409134e 0x396c12d825d0ac6))) (q (q (w 0x5bc5408075001e 0x1abc3b98da9068a 0x211c3e9830305f6 0xa244148067104e) (w 0x32240a941638116 0x4c4400886d0212 0x60e20b878482d7 0x20bc10f8b0b0de1)) (q (w 0xa2443688231d56 0x5ac0c1882100ce 0x22c41481630fa6 0x2e9413f8b9082c7) (w 0x33cc4008dc300ea 0x19c41383030d5e 0x2542b141838512 0x373464440958876))))) (q (q (q (q (w 0x5ac1a2828910da 0x20a404581630306 0x6d401c882082c7 0x1b7c2d7813f011e) (w 0x19c41388170406 0x20a40b1881702e6 0x327c33140398116 0x58e2fc85fb03e2)) (q (w 0x9620b5c73d0ec1 0x20044d2832d006a 0x26dc3f5810911ea 0x20c427e8cc502d6) (w 0x3ac441780670512 0xd41448d3e806b 0x36a401c812b0116 0x23d449d403580ce))) (q (q (w 0x426033812b1912 0xd9420481631041 0x424495829b0c1e 0x3aac4368891125a) (w 0xa244138da9006a 0xd6045803900ce 0x1d421d89ab0805 0x33e40b788210fa6)) (q (w 0x1abc3ac8da9011e 0xa3c08e83031062 0xd44368109902e 0x47601c80670116) (w 0x1f4c47a8299059d 0x20846448cf90276 0xc0c04783450d5e 0xd440b813f023a)))) (q (q (q (w 0x84412808b0072 0xec450885d4806b 0x16c451b84fd020a 0xc0c3ac82b70f2a) (w 0x22e09781d48073 0xa3201ac0351039 0x24cc4af841f1ace 0x15c425b84af06e2)) (q (w 0x1a8c194814c820b 0x22c4176810d00ca 0x1a6c34f872f020a 0x6b407c87d300ee) (w 0x246431f87eb105e 0xd1c41188311246 0x1ac40078397015a 0x1ebc3dd87590ee6))) (q (q (w 0xaf42b286c70f2a 0x200415b830305f6 0x52441580271b52 0x20742ca8035104e) (w 0x1960a9806707d6 0x159450681ad1a0d 0x5e453540ad8292 0x23d44918285187a)) (q (w 0x3dc644800d0356 0x54c033812b006a 0x622082c06510da 0x3240a7800f0102) (w 0xcb42b283ab0d92 0x247427b896f0d12 0x20ac1f581ab050a 0x3222086c00d1002))))))) (q (q (q (q (q (q (w 0xd46d4810d10da 0x205c032881d0b2a 0x19640e8597020a 0x15941a38709026d) (w 0x52401388011042 0x1eec35787590d62 0xd415b8303057a 0x2982082c065103a)) (q (w 0x1dcc041882f074a 0x3fc17d85651d56 0x21b4411836b0202 0x414413882b1042) (w 0x19c032881d0b2a 0x158a032c81d0b2e 0x2b42b2828900ea 0xd4032881d086e))) (q (q (w 0x2b649d88168107 0x2074030808310d9 0xd421b81ed156a 0x1414037406180ca) (w 0x36a44008831065a 0x5ec01a881d004e 0x1940308067051e 0x1be2248e1a804f)) (q (w 0x19443681950cae 0x18401a8da9004e 0x9e010881d0b2e 0x1f4a030c00d0069) (w 0xc5cc40659136 0x3222001c97900be 0x20c448e891900d2 0x207441488010966)))) (q (q (q (w 0xd143ac86b10f76 0x9c18182bd056e 0x18464083eb006a 0x103c0ec855680d3) (w 0x21b41b286e7108e 0x283407c80030d4e 0x33e40458075001e 0x27c40087d30fd6)) (q (w 0x1dcc0ca88271052 0xc0c17d83450d5e 0x6ac640802700ce 0x1840348035035a) (w 0x57464440038042 0x20c462f866509ee 0xcac181837d0eb2 0xd441488211002))) (q (q (w 0x1846408003004e 0x18400180271522 0x1a40d68a9080d3 0x1840018027006a) (w 0x1bc01a40618042 0xff458a406980c2 0x23f429c835507f6 0x34a037c437052a)) (q (w 0xd4030806f00d2 0x9e0108067004e 0x5d40d6800301a5 0x7d2001c035004e) (w 0x2fd444740278c32 0x345c05f84a31632 0xa1c40b4035873e 0x19e0e5881680c3))))) (q (q (q (q (w 0x882034c23f1149 0x85440b406f847e 0x22e14088168107 0x28a05fc257102d) (w 0x94c40b40a3847e 0x416128881681a7 0x205a086c9c1102d 0x2f7440b411d972e)) (q (w 0x4de61b8816825f 0x205a09dcc13102d 0x2eac40b4149988a 0x53e6328816829b) (w 0x205a0a9cb91102d 0x8fc6ea415d9ade 0x5ae70a881682c7 0x205a0b9c5cb102d))) (q (q (w 0x198c40b4179971e 0x62654288168307 0x205a0c9c84d102d 0x1e0440b4195891e) (w 0x6ae2f98816833f 0x205a0dac259102d 0x44440b41bd9082 0x70e31688168223)) (q (w 0x205a0e5c75d102d 0x97c40b41d18dc2 0x71e0e3881683ab 0x205a0eccc7d102d) (w 0x1a7440b41c98392 0x25e04b881683bb 0x205a0f6c5d9102d 0x8fc07041f18da6)))) (q (q (q (w 0x7fe586881681c3 0x363a101c5a5102d 0x23ec40b4207847e 0xee01d8816842b) (w 0x205a019c033102d 0x44c40b42198e22 0x4ae09588168227 0x205a084c23f0211)) (q (w 0xfc40b4095812a 0x8765538816807f 0x205a0bec17d102d 0x24446f341198232) (w 0x2a2472a421f82ea 0x87c26b89eb0186 0x8860d18444843f 0x8ae1f58a410c19))) (q (q (w 0x10b41de816b0bf1 0xb9c04a416b8b8a 0x8b62048402812b 0x207a117c26b046d) (w 0xeec43e42338006 0x21cc442888710ba 0x8fe15b87950ebe 0x2bc20d1c1a30795)) (q (w 0xce2128c35d16d2 0x1de15e843500ee 0x16bc33787230bf1 0x31440da81f70dbe) (w 0x1c6411e85eb04c2 0x25220dac2b70ebe 0x201211ec44905ce 0xc00c42538b16)))))) (q (q (q (q (q (w 0x20c427e80c484ab 0x207c40e882b104a 0xe5c41140c58006 0x36a41a2816f0c7e) (w 0x20945e086af0eb2 0xfac001881f103a 0x1cca12bc59504aa 0x3fc27c8dbf16de)) (q (w 0xbec4bb848708be 0x27c008898d0b2e 0x209440e86490cda 0xc0c3ac88471052) (w 0x31412b8255104e 0x952008c2551d56 0x84008809f8c7a 0xc84105819a8023))) (q (q (w 0x316001881d103e 0x89c13b82c101f5 0x66427884a70cbe 0x3aaa07dc1310642) (w 0x165400c80c5818a 0x4400688010006 0x177c2ab419b8042 0x23941d683650b32)) (q (w 0x9e43e9814f172a 0xbf42358773138a 0x2004413854105f6 0x20ac41480f5001a) (w 0x66c001881f103a 0x31c41c440118022 0x8400840f592f2 0x95c7554011813e)))) (q (q (q (w 0x297204fc0030032 0x148c00a863f075a 0x1834418881d103e 0x10dc400853507d6) (w 0xc00c816b13d6 0x18f404f800d0022 0x1a3200ac0030032 0x2c17b8831027e)) (q (w 0x64414881d103e 0x2543e98eab0006 0xc00883eb0032 0x632008c021002a) (w 0x57c34782b70f2a 0x662048190802b 0x1a3c37c831d0389 0x27e13582bd1b0a))) (q (q (w 0x1a3c02686f90621 0x8442382bd1b0a 0x9543248eab1052 0x20ac40e8003103e) (w 0x27a026c01110ce 0x20a4680804d0a9e 0x207440f819b10ce 0x4441580030042)) (q (w 0x20041908d84809b 0x20ac0268825001a 0x44010881d103e 0x18f4084404d8006) (w 0x95401080111d56 0x2b9413083ee813f 0x16bc33d88310fa6 0xfac00586df05ee))))) (q (q (q (q (w 0x207c75588270042 0x219c12a881d0006 0x18f404f88290022 0x1654062409f84aa) (w 0x3440082550042 0x2652062c09f104a 0x21404080f905c2 0x111c360826304ce)) (q (w 0x31443386cd0882 0x190c3e983e70fd6 0x3440083210262 0x84026809f104a) (w 0x44001881f103a 0x22cc3d484728023 0x13604280811a6a 0x27e1f582230c19))) (q (q (w 0x207a062cb3f0805 0x2c600880030162 0xc07cc167103d 0x9dc0fc41098022) (w 0x11ac1a284a70cbe 0x200407d81310642 0x207c40e882b001a 0x8408480b10006)) (q (w 0xb04540827a81f7 0x129c21a822703b6 0xaf40cc865f09e2 0x208440081310642) (w 0x3ec2ed8011103a 0x2c611980b1001a 0x295c35780111a99 0xe01080b10006)))) (q (q (q (w 0x5dc0014011860a 0x1ac70b885e8163 0x18408281d10c6e 0xc5c1a7812d01a6) (w 0x209410781c308ba 0x30ca030c0030042 0xc545e3806b8bda 0x18600180610ca6)) (q (w 0x223444080d51129 0x20c406a882681f7 0x4165bd881e81ab 0x20aa027c04f0005) (w 0x7dc06a410981aa 0xa06ac8291056 0x84c00141318566 0x53e10d8002827f))) (q (q (w 0xa0b3cb830005 0xc4c001416b9aba 0x50e0a1800282ef 0xa0a0c1410005) (w 0xc640014191862a 0x66e18b80028333 0xa0e1c0110419 0x20c00141c5841e)) (q (w 0x7464c580028107 0xa0edcbc70005 0x4dc001412f825e 0x4ee09d8002826f) (w 0xa0a4c1490005 0x44629414d829a 0x82e445800283f3 0xa028c0510005)))))))) (q (q (q (q (q (q (q (w 0x44580420d9996 0x84e0088228841f 0xcf210dc01119f9 0x242400142238022) (w 0x8a61938002844f 0xa0b9c1730005 0x153400142338bd2 0x6260c4800284ab)) (q (w 0xa12bc3490005 0x1e8c001407180e2 0x6560ca800284b3 0xa0cfc19f0005) (w 0x6f4001425b9892 0x4460888002837b 0xa12ece530005 0x26c4001425f93a6))) (q (q (w 0x9ce4ab800284e3 0xa13aca8b0005 0xb5c00142778ca6 0x9ee342800284f3) (w 0xa13ec6870005 0x41c00141d983b2 0x7760ee8002820f 0x22ca04bc0970005)) (q (w 0x7b4001427f8022 0xbe017800283db 0xa0f8c1f10005 0x80c00140e181c2) (w 0x81e10380028407 0xa10ac2150005 0xec00140a5814a 0x86610c80028077)))) (q (q (q (w 0xa08ac1150005 0x5fc0014127824e 0x5fe00882ba8007 0x6ea008c0110099) (w 0x32c0d2404d821a 0xeb40be40c98192 0x4d609a81c68197 0x5f6411892d0919)) (q (w 0x211c4188cc50c09 0x71e0988492834b 0x95c0e282818336 0x25e2142c2150507) (w 0x26407482878056 0x95c097828501d3 0x7140e38214850b 0x2d3c24c801e8513))) (q (q (w 0xdfc0f5882305a6 0xb7c0cd8289000a 0x1c8440f873903ca 0x10d403083030e9e) (w 0xd946388261057a 0x95c14280d312f2 0x2864052401f825e 0x31c400f817519de)) (q (w 0x184097828501a6 0x66412b82bd086a 0x534144819a803f 0x29600f812f051e) (w 0x714052800500d5 0x4bc147814d0336 0x20aa00fc199003e 0x42441440a585a2))))) (q (q (q (q (w 0x7c0f680d48213 0x325c415401f851e 0x6620f2c82907aa 0x128c1c7401f803e) (w 0x4d43e942859046 0x8640b9881f059a 0x7c41582b70162 0xa264128021105e)) (q (w 0x7c0acc86d02b1 0x7e41280210512 0xfa144cc7f1301 0xd14530800f06ca) (w 0x10d4413884702de 0xb341868775057a 0x20ac0b382b7025a 0x10d4030881f105e))) (q (q (w 0xfe0b3801f057a 0x1d42a08e2712f1 0xaf421a816f0302 0x25c411830d0eea) (w 0x25e42518d8680c3 0x25c0b7807500c2 0xc0c3a782bd086a 0xfc41480fb1056)) (q (w 0x59c00f81f7025a 0x1864368284807f 0x208c1dc8039104d 0x3c2d8886d0b3a) (w 0x7dc0b7834500c2 0xc344df82bd086a 0x20a401f801f025a 0x84415882f02ce)))) (q (q (q (w 0x95413a81368073 0x87427b83f8807f 0x278c169802b09e6 0x76c12a81d50012) (w 0x1d6412d81890322 0xfc1d680970606 0x4b414781ed0b5a 0x240a5828680c3)) (q (w 0x25c0ed813b03aa 0x18601c801f00c2 0x1fe03a807f02dd 0x4b413e812b009a) (w 0xdb418d884a81f7 0xac20284091056 0x9840b581d50132 0x1e5412d819103b6))) (q (q (w 0x3ec4178097056e 0xae00f803900c2 0xa1a07dc1e30321 0x76c0b581d50132) (w 0x25c030802b0322 0x2082015c0210072 0x8fc01cc8270e0a 0x7dc0b381e50cda)) (q (w 0x186015830d137e 0x642095c9a90299 0x9dc09bc1db00d6 0xac147812b00c2) (w 0x1860158289003e 0x1e543af859507b5 0x52e336882b056e 0x20bc0a580351121)))))) (q (q (q (q (q (w 0x18401582b70ebe 0x12ac29484668297 0x209c05380db071a 0xc0c3ac866d068a) (w 0xac417882b02c2 0x7c096814b00c2 0x2094010802b0512 0xc0c3ac8ebc803f)) (q (w 0x95c096802b9046 0xa3c0b385ad075a 0x29e152819a80c3 0x25dc411882918c2) (w 0x186030882705f6 0x1aa429488a11c49 0x3fc080882b0d42 0xac0b6816f008e))) (q (q (w 0x1d7c15e84351046 0x1840968047856e 0x1861f58eab0c7e 0x36e095812f0299) (w 0xa7431441019372 0x25dc42e85410336 0x66442d81f705f6 0x4bc036882a825f)) (q (w 0x18fc411804b10d2 0x10d43af87410eb2 0x40415e82b70606 0x12e00f8eab00c2) (w 0xc0c3ac812d0235 0x12c75580610202 0x4b412b401f803e 0x7e010801e8097)))) (q (q (q (w 0x3aac027828f03d9 0x7e00f882480c3 0x6ec02680590895 0x59c2e1811104b2) (w 0xeb402584f2809b 0x13f410887bb0ea6 0x16b42d788310c32 0xec026828f0b4e)) (q (w 0x32a025c167105e 0x1d4c0b78a3700ea 0x18bc3b3875f086a 0x20c427e886d1046) (w 0x1340258199025a 0x59c417801f0076 0x1fac0ec87868097 0x13f42d084a504ba))) (q (q (w 0x3aac005883108be 0x16b41d6863f1046 0x2f3c0ff81671372 0xec02681670096) (w 0x2372025c825003e 0x7c025819505b6 0x174038404b82ce 0x44414781e30046)) (q (w 0x8e0b389af0b86 0x8a2026c28f01b5 0x1cd40fa87210c9e 0x20c4417881f057a) (w 0x59c2ca85db032a 0x209400f804b0046 0x8e025804d1d56 0x54c048822703b9))))) (q (q (q (q (w 0x8c67788dd011a 0x59c025804d032a 0x1b7c4134023803e 0x350409d85af03ee) (w 0x8c75380b11052 0x312c563404b803e 0x167c2d783ad13c2 0x17618689bf0b36)) (q (w 0x83c109826f09e1 0x1740fb822905c6 0x1dc15e87211672 0x20bc423881f0fa6) (w 0x12c4ce80951052 0x3542025c01f0046 0x80c28d80991392 0x2004496857880bb))) (q (q (w 0x12c436805d00db 0x2c755404b803e 0x209202ec3eb05ee 0x12e00f805d0096) (w 0x1cac3908b3914f9 0x207c25884ab0d32 0x13f43a2841d057a 0x20c43e981070e6a)) (q (w 0x12c00f8095105e 0x2a74056405d8046 0xf7c5dc83fe80e3 0xec4be85f90bae) (w 0x29f409040778136 0x1dc13084f1066a 0x10740eb8b7f0812 0x6d439a84fd0e8a)))) (q (q (q (w 0x211c41887d3103e 0x1eec3ba88271052 0xaf415b830d0e42 0x1740388649012a) (w 0x7c01d80230096 0xee412805d1d56 0xec0ba811311b9 0x4ea01dc01f012a)) (q (w 0x26fc414803903ee 0x12e011803b061a 0x20843e9807d03c1 0x12c75382e7103e) (w 0xec15e8435003e 0x177456780b8803f 0x20844968a490766 0x1d7c4118829105e))) (q (q (w 0xc0c3a78741056e 0xc0c3a7817d08ae 0xec00f886d1046 0x29e200fc8250046) (w 0x123445086a9010e 0x4e409e812f0bba 0x1d3c15b875f08be 0x10d44118869025a)) (q (w 0x20941818759057a 0xec00f8eab0c7e 0x101200fc0210046 0x1504011c0c51652) (w 0x36fc0b48a788077 0x1012025c5e71142 0x1764f9836306f2 0x273203bc18308d1))))))) (q (q (q (q (q (q (w 0x10dc3a589031c96 0x2641bf805e80fb 0x267403e8283042a 0x2ae202fc01f04ae) (w 0x6ec4878497070e 0x66c09880e301ba 0xa043a5899d13d2 0x71400f8257042a)) (q (w 0xf5441440878106 0x66c2f6867d0b5e 0x95c02f8087000a 0x95c06a805f83ee) (w 0x175c33b8a5e810f 0x34c0a485f917ee 0x1147188099017e 0x7c12b8087086e))) (q (q (w 0x184202fc05f038a 0x21e4be898303ce 0x7dc01cc0391051 0x17c18689bf011b) (w 0x3040f5405f84ae 0x26e143815c8123 0x3d202fc05f0331 0x59c43680e900aa)) (q (w 0x1443a840558106 0xf24028c8311056 0x22c66e80b100aa 0x17c00f827b0376) (w 0x59c04181c503ee 0x20c074821880ab 0x672045c05f02ce 0x3d4201805d123e)))) (q (q (q (w 0x20c04580d318e2 0x21b40b386bf0542 0x2a4202ec05f003e 0x86402e8135001a) (w 0x9ec0dd801f02ce 0x86202ec1c500be 0xcdc4a8408b80be 0x207c00688011062)) (q (w 0x22c0748261015b 0x1c6402a8083003e 0x1560b3805d056e 0x59c1e481f700a1) (w 0x14602e80550106 0x156234858d1d31 0x2f3464486651cb5 0x1abc00688010656))) (q (q (w 0x3b0402a886d0606 0x7140b3827b0376 0x17c00f805110da 0x5bc099835680ab) (w 0x1d402ec3030d5e 0x21e00f80870117 0x1540438ec102e5 0x17c0b381c500a2)) (q (w 0x1560068dc080a3 0x1440cc405f803e 0x31c424a80d880a3 0x39c041816712f2) (w 0x30cc2498633133a 0x1440e2812d003e 0x21e0b383030d5e 0x21c0fb81670211))))) (q (q (q (q (w 0x2641bf8404810f 0x34c3cd876a8173 0x19dc022837513aa 0x10dc4ce807d1c62) (w 0x1f60b3801f010e 0x1f418689bf0071 0x20a201cc1f702ce 0xa8a03ec82f014a)) (q (w 0x4341388da30346 0x14640c44087824e 0x391404380590a6a 0x7b401f81f1133a) (w 0x125a01fc28f0b5a 0xe140a883fd1966 0x2e444b8bc501e6 0x10dc0ff899d190a))) (q (q (w 0x16b45fd819f007e 0xfe04b828f003e 0x25c079837f12f1 0xc0c357899d01ce) (w 0x25c04d80f280b3 0x4b401f8058810f 0x4da01fc03900a2 0xfc026803903e2)) (q (w 0xc0c3ac805e80b3 0x16602c803f009a 0x5bc03a81531cb5 0x17e18186af025a) (w 0x14401c803f00b2 0x18c28c867e8073 0xfe0ed8191028a 0x7c0ed800d0289)))) (q (q (q (w 0x16604b805102ce 0x1d40068da301e9 0x21b404b812d02de 0xe418186af003e) (w 0x21a02cc05900a2 0x3ea031c12d00fe 0x14409581670072 0xb64056407f80b2)) (q (w 0x6c00e820a8137 0x322433280548037 0xc0c3ac8657068a 0xe601c886c803b) (w 0x14409680590039 0xe601c807f003e 0x5d411e82530185 0xe6010803880a3))) (q (q (w 0x71402780710211 0x66401c81f700b3 0x1d6402a407184ae 0x1c4755407f8606) (w 0x59c02c40718072 0x1da02cc03903ee 0x7c030812b1d4e 0xa3c02c806300c3)) (q (w 0x13c03f803900e2 0xa3c02c8061003e 0xe2027c03900e2 0x95a027c04f1d56) (w 0x1340f683c1007e 0xa3c00f81670b5a 0x12641b08d18807f 0xd9448f8b4f1636)))))) (q (q (q (q (q (w 0x18fc411897918e2 0x1d3c00f80390116 0x35404b803f0606 0x22c0434059807e) (w 0x16601f801f00b2 0xfc4a289c50119 0x1860cc8059009e 0x72031c93f00a9)) (q (w 0xe400f80590c7e 0xfe030812d007e 0x27ac330865d04a1 0x4643c381ae80b3) (w 0x144429880330b12 0x224c33f8519123e 0x7c01c80590c2a 0xe2019c03f009e))) (q (q (w 0xa7c50e40598c7e 0x198459f40618f06 0x18468d89d519a2 0x7c01c8033086e) (w 0x83202cc059007e 0x95c60389d50a26 0x59c2d68bfb032e 0x7c01c843700b2)) (q (w 0xfe019803f051e 0x1344a2803300c5 0x3aac00f804f007e 0x20aa00fc0210072) (w 0x21a441140339a62 0x5bc00783448073 0x2d3a007c3030d5e 0x1f201fc365125a)))) (q (q (q (w 0x34400804d820a 0xe8c5e18592809f 0xe0404c84050ada 0x319c61d405980ce) (w 0xe0404c8799036e 0x7c10a81eb00ce 0x322c418406182ce 0xa9417d8977105e)) (q (w 0x191441181150336 0xd44124063803e 0x7c0318bca806b 0x4c40b3849280c7) (w 0x1860e2819b00c2 0x13a038c64502b5 0x18c030807102ce 0x714035404f803e))) (q (q (w 0x59c0e281c702ce 0x191401a882280c3 0x18403f83030ec6 0x7c0cd8167009e) (w 0x66400f8bcb0042 0x15b408e8404806b 0x13e03383810132 0x13c10a81310335)) (q (w 0xd400f81c90376 0x1860b381cf038a 0x208c418834d1041 0x2004099837c80c7) (w 0x1ae41488311042 0x19f2038c58506f5 0x19140d58ad9058a 0x7140fb8035003e))))) (q (q (q (q (w 0x66c0308167039e 0x7c3228062806b 0x59c030803500c7 0xbfc41240358332) (w 0x2f2a03bc82300c3 0xa201ac01f006a 0xa64118825125a 0x30cc31989f30799)) (q (w 0x19141f5854f0052 0x7c0b381c50053 0x11e023882480fb 0x11c6918c890689) (w 0x1fe28285e6808f 0x1f440080470099 0x16410a814107d6 0x59c0e7801f0c8a))) (q (q (w 0x20c2023c035025a 0x11c249880100fe 0x208c02c82150282 0x714096801f0c8a) (w 0x11e0b381cf006a 0x1d6401c8645003d 0xd409680470606 0x2ca01cc02102ce)) (q (w 0x20045df882508be 0xddc2e640479046 0x1d2c21b83c700b6 0x6ec041812d008e) (w 0x50432281c50392 0x59c0e7804f042a 0x11e01a801f0072 0x17e40d8855f0079)))) (q (q (q (w 0x3a9c0c98cb9037a 0x207a01ec01f0226 0x2872026c82f00ee 0xb7202cc3550abe) (w 0x14e431a81af023e 0x13421b805913aa 0x50406b8047007a 0x13c32281bb042a)) (q (w 0x71400f80950392 0x59c0e7803502ee 0x19c038403d8072 0x7c0a082b5042a) (w 0x4b400e80ba808f 0x19140d581bb008e 0xe40e2801f007a 0x18c01a8167039e))) (q (q (w 0x85200ec167007a 0x23740a082e702f2 0x5d4089805119de 0xd400f8039003a) (w 0x5bc03a802c803b 0xc0c1a286af01ee 0x7c00e8bca805b 0x7542b48406803b)) (q (w 0x6240ed8279041a 0xd400f81cb044e 0x159c1054039803a 0x7400f822704f2) (w 0xe601a80390256 0x6c48b80250059 0x4b400f803900ce 0x2200dc01d006a))))))))) (q (q (q (q (q (q (q (q (w 0x960a081430396 0x6c13b80290925 0x43a014c01f003a 0x20a441885b10a0a) (w 0x9401488011056 0x7401a801f105e 0x4b41d740258036 0xd400f83030eb2)) (q (w 0x245a00dc01b004a 0x89c13c820d0ad6 0x7c00e80350396 0x6c02f8034804b) (w 0x2f2c0108025003a 0x6e00f863d003e 0x11ec1b684ff183d 0x1cac69c81fa803b))) (q (q (w 0x106c21082650bc6 0xd8c415882f08da 0xffc03a83750496 0xb7c00e84090806) (w 0x6841498825069e 0x74c0178021168a 0xc3437a82b70f5e 0x1a44dd401f8036)) (q (w 0xbc0fb801b003e 0x37242b887e4803f 0x1024100820904da 0x20ac0d680690806) (w 0xadc3ca8005003e 0x7bc6af401f8036 0x2094039834f003a 0x845a281a10526)))) (q (q (q (w 0x1bd4032882a803b 0x6b400e4025861a 0x172400f80a3004a 0x311c11a806f0b46) (w 0x7dc00d847d0b5e 0x7ac31f8007000a 0x160cd802f1446 0x20ba00ec1a10825)) (q (w 0x209400e88011806 0x104a00ec1f7004a 0x7dc012801d035a 0x4cc6fe401d8036) (w 0x6b40c5834512ca 0x2d1461f8c8902ea 0x9431f88231bca 0x7dc00d813f0376))) (q (q (w 0x7dc0028109003a 0x5441340058332 0x7640f8015905e 0x6c00285950cda) (w 0x124a00fc0211056 0x7c012c47d046a 0x34d40ab83be803f 0x6cc04086190e6e)) (q (w 0xcc4125882f0d56 0x57c00a826b066a 0x20ac18686f5103e 0x74c01080f907d6) (w 0x6c2ca813f0376 0x7dc08481f7000a 0x1440f4015803e 0x5600a8198803f))))) (q (q (q (q (w 0x42014c1f70331 0x8bc10b855515e6 0x92413582b70f2a 0x5c2016c30d0dea) (w 0x8c40d981bf01fe 0xc3437a8249005a 0x2046c2868f058e 0xa413582bd0bca)) (q (w 0x18fc0dd882303a6 0x1924147882704be 0x1d3c357866d002a 0x144a2899914ae) (w 0xc02016c01b003e 0x179442380110192 0xaf433680150c92 0xb1c00289451332))) (q (q (w 0x7c1358d850d1e 0x46415802d0036 0x106c1d680eb09dd 0x2ab43a284fd0842) (w 0x321c05688a7104a 0x1f4c03a80850102 0x207c33d82f504d6 0x295c3ac828f1062)) (q (w 0x321a00ac2b70e32 0x91c20780750032 0x20a417a89db1442 0x20c440f88470212) (w 0x1e544a289c5104e 0x444158015056e 0x1601080050036 0x7ac69f800700dd)))) (q (q (q (w 0x6640cd85730f92 0x142e1847c800f 0x1b7c2d7847c8023 0x91c12085e4802b) (w 0x1bfc0bf86068033 0x265c00081030c3a 0x2084064801706d6 0x9841218ce30152)) (q (w 0xbec4bb82b70e32 0x20a410286b30fa6 0x15642bb856f0aba 0x1dd442382bd0032) (w 0x1012000c827061a 0x179441080750876 0x15741b2800102ca 0x1acc3e980150032))) (q (q (w 0x209c423882f1052 0x6c1868775057a 0x140038011103e 0x8ac0bd40018036) (w 0x7041e88d968023 0x1bd412786df0c52 0xdbc5584015861a 0x54120840f1a4e)) (q (w 0x31c009826704c6 0x23c04e808902ca 0x2c423882905ee 0x192433685db104e) (w 0x4440f830d0eea 0xa3c00d80070002 0x7cc05e4001800a 0x10ec1f781bb000f)))))) (q (q (q (q (q (w 0x2002008cdeb19c6 0x7d43118825006e 0x20c4662882f0b2a 0x7ec16f834e802b) (w 0x10ac54d8ce6803f 0x7c2ba85530aaa 0x1ebc18187410382 0x541278821056e)) (q (w 0x20c4662882f0bb6 0x282a00ac30d0dea 0x5403a8c870022 0x209c3e4819903ee) (w 0xa3c13980010036 0x7045c24011800a 0x93c02481c2802b 0x2e043718015003f))) (q (q (w 0x5bc2f282631716 0x1abc15e881f0b2a 0xb618686f50606 0x10ec20183ad0d89) (w 0x21464380b5006b 0x1f4c5ae802d00ea 0x20bc15b867b0e32 0x444138831103e)) (q (w 0x4600080050036 0x336c11c83d9019d 0xde068827f0586 0xdc0e08017081d) (w 0x1abc054816f0026 0x25dc30387bb0606 0xc343ba80e505f6 0x336a01bc2b70f5e)))) (q (q (q (w 0x1aa441282c319fe 0x204643804504fe 0x34401b8075010a 0x3314414860701ca) (w 0x6944188847105e 0x1ebc3ba8977104e 0x4415b830d05f6 0x4600080050036)) (q (w 0x1024636843b01d9 0xe603a801b080a 0x1a4a01ec7c918b1 0x61c4128369002e) (w 0x9842fd84090892 0x2a40b780c70bca 0x1d8c3a086af057a 0x207c33d87d30606))) (q (q (w 0x1f4c6bf8821190e 0x359401e881f0cf6 0x1162ed82730376 0x6fc30f80a70c0d) (w 0x11e17d8977044a 0xf413085e5103d 0x160201ec1bb18a2 0x93400b839103be)) (q (w 0xf2024c40f03d2 0x3240098049008e 0x19242ed80a902de 0xc0c35782bd1062) (w 0xbec4bb830d0dea 0xf64148847104e 0x321c505843b0075 0x20a401e803b80ea))))) (q (q (q (q (w 0x20c41868775008a 0x6c0008011104e 0x60108005051e 0x92c05b8093190d) (w 0xd3c130816306a2 0xbba002c1f7005e 0x1eb42dc85bb1976 0x3494461831108de)) (q (w 0x20bc66285711342 0x20044db818e8023 0x6b40d087eb104a 0x20c40088d2d034e) (w 0x226c00487d3000a 0x7dc0a782a50262 0xd040cc81d10336 0x1eec3d78795057e))) (q (q (w 0x25dc18686f5056e 0x8da002c82b05f6 0x18c42d7866b0ade 0x19b40c6882f18ae) (w 0x1b140df400985be 0xcd40fb83ad0492 0x244188199155a 0x2046438a0b114e)) (q (w 0x361417a88d100ea 0x20ac002881f04d6 0xa3c2ca88270016 0x1e5438c8001057e) (w 0x6c18686f5056e 0x81c16a8dca800b 0xa408440118372 0x352431440298022)))) (q (q (q (w 0x2fcc12383650812 0xc343ba875514c2 0x14014403d80ea 0x92a002c0010036) (w 0xe2014c30d0dea 0x92a01ccce30ab6 0x7dc022c2991416 0x86a023c1990bea)) (q (w 0x1b145c281bf0dde 0x100c27e83ad09e6 0x20464383350876 0x20943e98075010a) (w 0x2b433d85e509e2 0x165415f8047103e 0x1c641818759057a 0x6c18686f5056e))) (q (q (w 0x5400d40479062 0x16540b7801f104e 0xc3437a83030d5e 0x91401c40158036) (w 0x1f4c3718015190e 0x19ec5c58b8104c6 0x11c13085f5103e 0x1d8c0028001057e)) (q (w 0x209c18687750606 0x1141a740158036 0x7e0cc81d103ee 0x7c05680271049) (w 0xadc38c85950bb6 0x20bc00d830d0dea 0x7441a740399062 0x282c01a8d34808b))))))) (q (q (q (q (q (q (w 0xb45c58075190e 0xe41308045103e 0x1400082bf002a 0x2aa00ac01b104e) (w 0x3a0403a8c871596 0x315c13086330496 0x170c69f8c5d03ee 0xc3437a8015135e)) (q (w 0x14000828f0036 0xb614c85f4802b 0x8140fe80c9037d 0x1bd4014824d0152) (w 0xd617d8977061a 0x20a418687750075 0x207c13181be8073 0xafc32485f50092))) (q (q (w 0xda01dc2610bb6 0xec41781a5198a 0x5bc01a80c90026 0xafc41880390152) (w 0xc3437a83030d5e 0x211c41382fb12ee 0x6420740379052 0x10141d683650b3e)) (q (w 0x282c40f843b0806 0xd400f8075190e 0x26fc37a82bd057e 0x20a44238827061a) (w 0x6fc00b855c8033 0x5bc06480130d4e 0x1dd418186af0152 0x4e17d8977061a)))) (q (q (q (w 0x91412182910ab9 0x207c1318b8b0026 0x19b400c8261008a 0x209c4238829006e) (w 0x1400a830d0eea 0x8400082bf0036 0x10ec5f585908003 0x1f4c03a8d29005a)) (q (w 0x20843578cf902de 0x4b400d808f0606 0xfba002c1b70002 0x34a46f5843b000e) (w 0x6ec3e488210fa6 0x23c67c816f00ea 0xa3c1398001025a 0x6c18186af000a))) (q (q (w 0x13dc69e8824800b 0x2ab41d684f3146e 0x20c441087d3114e 0x1d6467c816f00ea) (w 0xa3c181808f0d5e 0x6c0028001025a 0x13cc482802a800b 0x5bc03a8403075a)) (q (w 0x1abc3ac8af50876 0x19ec52b88210fa6 0x6c418881f011e 0x14000812d051e) (w 0x20944d58aac800f 0x321c50580ad114e 0x207c17a826b00ea 0x1d6438c88311056))))) (q (q (q (q (w 0x6c0038a57056e 0x14000812d051e 0x101403a8028800b 0x9841b189a71596) (w 0x34fc1ee83c50902 0x23cc0fb86810cfa 0x6c4d785c30006 0x2cac1064003851e)) (q (w 0x11f2003c2330b5a 0x8b410440138fb6 0x15c400985af0b46 0x18fc066882f000e) (w 0xc4158827005e 0xbc2003c28f1482 0x74c41180ff01fa 0x2441781bb0c7e))) (q (q (w 0x1a3c6c282c7031a 0x204003881f04d6 0x5bc12f87d300ea 0x2084357879519f2) (w 0xc0c15b8345001e 0x1654096828f011e 0x6c413800b0cda 0x400280031056)) (q (w 0x1c5c2018c868007 0x4a404882591926 0x38406f817703d6 0xf4239400580ea) (w 0x361413581f9058e 0x25dc15b871911a2 0xf1c201400785f6 0x14c21d8a390f9a)))) (q (q (q (w 0x211c40f80071056 0x1f4c41488270016 0x1d4047882119f2 0x32469a87a90e02) (w 0x5bc17d8977068a 0xaf421a8001025a 0x1e33680030036 0x4412a863f0049)) (q (w 0x5bc003802f000a 0x4b400d82bd086a 0x1572002c0030002 0x90c10083ad1ad6) (w 0x4242d88a21048e 0x1dcc15b87951056 0x211c17e89c505f6 0x20c403a8829104e))) (q (q (w 0x1c21d8022800f 0x1f4c4108075000a 0x209c67c808f02de 0xbec21a8773108e) (w 0x4001812d057a 0x199403040018036 0x19144118c890007 0x6c33d87d30152)) (q (w 0x18f408a882f103e 0x45440f40058002 0x1e415801b05ea 0x10ec08b803f0809) (w 0x1d3c50580750c7a 0x321c32288230606 0x6c0058001000a 0x20bc0018b768013)))))) (q (q (q (q (q (w 0x18f4001c01b0d1e 0x208c40f80091056 0x145058645022a 0x2004c0010036) (w 0x9840b2400f8c7a 0x208464380071a7e 0x2408a881f0036 0x30341ac40078002)) (q (w 0x38fc4118825125a 0x20ac2e1843b1a8a 0x208c0028a0b0006 0x3c00383eb0c8a) (w 0x165408a800b103e 0x42a7801b0012 0xa2402e88248007 0x9c31e882e800b))) (q (q (w 0x20c441285db0b2a 0x492003c00500ba 0xaf4390816516ba 0x1ac0c28e708013) (w 0x321c11d8009103e 0xc0c3b1808f105e 0x2641888210c7a 0x1d6400480551049)) (q (w 0x321c00380050606 0x1600180010036 0x179c24d874909dd 0x1cd422f83930836) (w 0x1d641f5874509fa 0x1432288230606 0x165400188310002 0x1c1a98824800f)))) (q (q (q (w 0x191441183030eb2 0x1e00188310002 0x117c021841b0095 0x20943a280af09fa) (w 0x1d6435783eb0a9e 0x1914411882b0606 0x1c1a988291062 0x20c441583030eb2)) (q (w 0x1432288230006 0x28431740058002 0x208c412892d0de2 0x1d641a98cc5105e) (w 0xadc181875f0f5e 0x208c00285db0c7a 0x153c00188310c8a 0x21405a40018002))) (q (q (w 0x1607f83008007 0x21b4000c0210001 0x30c28d8078800f 0x2f2a004c0011bce) (w 0x27400d400b8002 0x3e0038c891042 0x3a008c0571001 0x4755400f8042)) (q (w 0x1c7445680328027 0x207c00986f710b2 0x56003800b0036 0x5e3f7854b1091) (w 0x662e18a8f105d 0x6421d854b0fb9 0x1ff46c487ce8033 0x1fc400b85470032))))) (q (q (q (q (w 0x1bdc64488230b86 0x21ac28c81ae802f 0x10dc1d089d513ca 0x1c04f84e1002e) (w 0x6c00580150b86 0x1c0aa4017801e 0x1fac531882e8033 0x6435f8e3106ca)) (q (w 0x322400a800b0026 0x3c00b80071046 0x87c00440158002 0x33a2004c0151cee) (w 0x2041708335037e 0x361418086f9010a 0xaf405486790d1e 0x9ac3f588271062))) (q (q (w 0x56644882b0036 0x1f4c21d82b71191 0x2400a87eb105e 0x32242a388230016) (w 0x3c00986f7000e 0x26010801b103e 0x24007c0010161 0x5625a87348013)) (q (w 0x20044368a931045 0x1abc00a8825001a 0x1fac41788310606 0x8400080090026) (w 0x6c2ca801c8013 0x5633680130016 0x361420d8d9b0e55 0x1d1425884ab0d1e)))) (q (q (q (w 0x2094418882f0e6a 0x20ac00a801b103e 0x442740158026 0x13ac15340178b86) (w 0x321c4968297011e 0x208c41288271042 0x5c005801b000e 0x6ec11282228033)) (q (w 0x112c38f82e905c6 0x1a044d384f7151e 0x440081cd0a36 0x1a0200ec5c30cda) (w 0x740a38e81164a 0x24b4412800b0b86 0x1f4a00ec017000e 0x74130826907de))) (q (q (w 0x6c40f8019105e 0x5600a80170b86 0x4c00a800702b5 0x340088820802b) (w 0x4640f80150036 0x70c1c580410061 0x1ad43718e810382 0x6cc351882b049a)) (q (w 0xba40c686bd0dea 0x1e743688333065e 0x382c321812311da 0x1f4c50582690d66) (w 0x24085866d0cca 0x6c413882f0b2a 0x5e00688010266 0x9a40af83e70fa5)))))))) (q (q (q (q (w 0x5c418809b066e 0x207c008800d1002 0x400d80131796 0x4601080150012) (w 0x5664380f11041 0x146c7178db10375 0x13dc2048cbd0cb2 0x18bc37880151056)) (q (w 0x1c411806d071a 0x19ec15b87d30ebe 0x2094414882f104e 0x6c000866d103e) (w 0x2e009800b0022 0x400581591049 0x1f4a005c0210026 0x199400d881f0cf6))) (q (q (w 0x1aa009c00b0012 0x440d482211a0e 0x2c00484d70026 0x1c643658e0a8023) (w 0x9a400680ad1002 0x172006c7d300f6 0x3440f40159416 0x6c009800b0022)) (q (w 0x20c40028002801b 0x1c411805d105e 0x2c00d800d103e 0x3c001c0210026) (w 0xc0d38b2e800b 0x371400440078012 0x13f407740038006 0x1c41883030ec6)))) (q (q (w 0x160108825000a 0x44368eab00d9 0x2d040028003104a 0x600280070006) (w 0x400380150035 0x42 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h27 h31 h55 h61 h79 h91 h94 h95 h109 h119 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3964 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2573906 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3944 u27 27) u91 91),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1037,(R Z2007 u119 119),Z2922⟩,⟨⟨(R u15 Z314 15),Z4156,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1213,(R u98 Z2160 98),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z530 15),(R Z1442 u91 91),(R u45 Z2335 45),Z3560⟩,⟨(R u15 Z783 15),Z1791,(R Z2673 u50 50),Z3800⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4038 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1072 u81 81),Z2028,Z2981⟩,⟨(R Z351 u79 79),Z1233,Z2228,Z3321⟩,⟨Z612,Z1503,(R Z2377 u109 109),Z3619⟩,⟨Z817,(R u98 Z1836 98),Z2733,Z3837⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4062,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1130,Z2053,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z405,(R u18 Z1290 18),Z2254,Z3424⟩,⟨Z650,Z1606,Z2499,Z3686⟩,⟨Z936,Z1894,(R Z2779 u50 50),Z3880⟩⟩,⟨⟨⟨Z244,Z4112,Z244,Z244⟩,Z1182,(R u45 Z2077 45),(R u123 Z3105 123)⟩,⟨(R u65 Z450 65),Z1406,Z2273,Z3496⟩,⟨(R Z721 u94 94),(R u98 Z1739 98),(R u123 Z2629 123),Z3760⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),Z2875,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3950,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1044 u17 17),Z2011,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u15 Z320 15),Z4161,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1217,Z2179,(R u63 Z3266 63)⟩,⟨(R (R Z564 u79 79) u91 91),Z1453,Z2343,Z3586⟩,⟨(R u15 Z787 15),(R Z1796 u97 97),Z2690,Z3808⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4045 u27 27) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),Z2034,Z2992⟩,⟨Z381,Z1242,Z2233,Z3327⟩,⟨Z616,Z1508,(R Z2459 u47 47),Z3639⟩,⟨Z821,(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z3848⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4070,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1151 u31 31) u55 55),Z2057,Z3071⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),Z2258,Z3456⟩,⟨Z674,(R Z1630 u31 31),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3716⟩,⟨Z950,(R (R Z1904 u97 97) u109 109),Z2787,Z3884⟩⟩,⟨⟨⟨Z287,Z4119,Z287,Z287⟩,Z1190,(R (R Z2112 u97 97) u109 109),Z3113⟩,⟨Z486,Z1412,(R u45 Z2283 45),Z3506⟩,⟨(R u15 Z735 15),Z1752,Z2636,Z3765⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),(R Z2883 u55 55),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3957,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1053,Z2016,Z2947⟩,⟨⟨Z332,Z4165,Z332,Z332⟩,Z1224,(R (R Z2195 u47 47) u59 59),(R u63 Z3270 63)⟩,⟨Z590,(R (R Z1473 u31 31) u61 61),Z2367,Z3596⟩,⟨Z791,(R u34 Z1802 34),(R Z2697 u114 114),Z3817⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z4049 u27 27) u91 91),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1094 18),Z2042,Z3004⟩,⟨Z391,(R (R Z1259 u17 17) u27 27),Z2240,Z3339⟩,⟨(R u15 Z621 15),Z1513,Z2476,Z3651⟩,⟨(R Z825 u79 79),(R u45 Z1860 45),Z2755,Z3860⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4076,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1156,Z2061,Z3091⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),Z2265,Z3464⟩,⟨Z701,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2597,Z3726⟩,⟨(R (R Z967 u81 81) u91 91),(R u34 Z1911 34),Z2795,Z3896⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4135,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1197,(R u34 Z2122 34),(R Z3198 u61 61)⟩,⟨(R Z507 u66 66),(R Z1418 u27 27),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3536⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R Z1768 u33 33),Z2652,Z3786⟩,⟨(R u82 Z1011 82),(R (R Z1979 u47 47) u55 55),Z2901,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1065,Z2021,Z2966⟩,⟨Z345,Z1228,Z2223,(R u63 Z3274 63)⟩,⟨Z605,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2371,Z3614⟩,⟨Z796,(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4056,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1115 82),Z2046,(R Z3015 u114 114)⟩,⟨Z400,(R (R Z1282 u81 81) u91 91),Z2247,Z3384⟩,⟨(R u45 (R u15 Z631 15) 45),Z1519,(R (R Z2485 u111 111) u128 128),Z3680⟩,⟨(R u82 Z910 82),(R u45 Z1872 45),Z2767,Z3868⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4105,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1177 u95 95) u119 119),Z2067,(R Z3096 u59 59)⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),Z2269,Z3489⟩,⟨Z715,(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3739⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R Z2805 u114 114),Z3906⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4139,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1202,(R u98 Z2148 98),Z3220⟩,⟨(R u15 Z513 15),Z1437,(R u45 Z2330 45),Z3543⟩,⟨(R u15 Z779 15),Z1779,Z2664,Z3793⟩,⟨Z1025,Z1988,(R (R Z2909 u119 119) u128 128),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3945,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,(R (R Z2008 u111 111) u119 119),Z2932⟩,⟨⟨(R u15 Z315 15),Z4157,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1214,(R u98 Z2161 98),(R (R Z3229 u94 94) u128 128)⟩,⟨(R Z536 u27 27),(R Z1444 u91 91),(R u45 Z2337 45),Z3561⟩,⟨(R u15 Z784 15),(R Z1793 u97 97),Z2678,Z3803⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4039 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1074 u81 81),Z2029,(R Z2989 u50 50)⟩,⟨(R Z352 u79 79),Z1234,Z2229,Z3323⟩,⟨Z613,Z1504,(R Z2380 u109 109),Z3632⟩,⟨Z818,(R u98 Z1837 98),Z2736,Z3839⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4063,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1132,Z2054,(R u127 (R u123 Z3056 123) 127)⟩,⟨Z406,(R u18 Z1293 18),Z2255,Z3432⟩,⟨Z652,Z1617,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3690⟩,⟨(R (R Z938 u17 17) u27 27),(R (R Z1899 u97 97) u109 109),Z2781,Z3881⟩⟩,⟨⟨⟨Z249,Z4113,Z249,Z249⟩,Z1184,Z2080,(R u123 Z3106 123)⟩,⟨(R u65 Z452 65),Z1407,Z2274,Z3498⟩,⟨(R Z722 u94 94),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2630,Z3762⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z2878,Z3914⟩⟩⟩,⟨⟨⟨⟨Z88,Z3952,Z88,Z88⟩,(R Z1046 u17 17),Z2013,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z323,Z4162,Z323,Z323⟩,Z1218,Z2185,(R u63 Z3267 63)⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),Z2345,Z3589⟩,⟨Z788,Z1799,Z2691,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4046 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1083 18),Z2039,Z2997⟩,⟨Z382,Z1245,Z2235,Z3328⟩,⟨Z617,Z1509,(R Z2460 u47 47),Z3641⟩,⟨Z822,Z1850,(R Z2751 u125 125),Z3849⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4073,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1153 u31 31) u55 55),Z2058,Z3085⟩,⟨(R u1 Z421 1),(R u18 Z1305 18),Z2259,Z3460⟩,⟨Z675,(R Z1631 u31 31),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3718⟩,⟨Z962,Z1905,Z2788,Z3885⟩⟩,⟨⟨⟨Z288,Z4120,Z288,Z288⟩,Z1191,(R (R Z2115 u97 97) u109 109),(R Z3123 u128 128)⟩,⟨Z491,Z1413,(R u45 Z2285 45),Z3517⟩,⟨(R (R u15 Z746 15) u47 47),Z1763,(R u123 Z2640 123),Z3771⟩,⟨(R u82 Z1008 82),Z1958,(R Z2884 u55 55),(R (R Z3923 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3959,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1058,Z2017,(R u123 Z2953 123)⟩,⟨⟨Z333,Z4166,Z333,Z333⟩,Z1225,(R (R Z2196 u47 47) u59 59),(R u63 Z3271 63)⟩,⟨Z594,Z1490,Z2368,Z3602⟩,⟨Z792,(R u34 Z1810 34),(R Z2699 u114 114),Z3823⟩⟩,⟨⟨⟨Z172,Z4050,Z172,Z172⟩,(R u82 Z1103 82),Z2043,Z3010⟩,⟨Z395,Z1267,Z2241,Z3341⟩,⟨(R u45 (R u15 Z622 15) 45),Z1514,Z2479,Z3661⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u45 Z1866 45),Z2757,Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4077,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1158,Z2062,(R Z3092 u59 59)⟩,⟨Z429,(R u82 Z1322 82),Z2266,Z3465⟩,⟨Z702,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2598,Z3733⟩,⟨Z970,(R u34 Z1912 34),Z2799,(R (R Z3901 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4136,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1198,(R u34 Z2125 34),(R Z3199 u61 61)⟩,⟨(R Z509 u66 66),Z1432,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3538⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z1769 u33 33),Z2653,Z3787⟩,⟨(R u82 Z1012 82),(R (R Z1982 u47 47) u55 55),Z2904,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1069,Z2025,Z2968⟩,⟨(R Z347 u79 79),Z1229,Z2224,Z3317⟩,⟨Z606,(R (R Z1499 u95 95) u125 125),Z2374,Z3615⟩,⟨Z814,(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4059,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1121 82),Z2047,(R u127 (R u123 Z3045 123) 127)⟩,⟨Z401,(R (R Z1283 u81 81) u91 91),Z2250,Z3385⟩,⟨(R u15 Z632 15),Z1520,(R (R Z2486 u111 111) u128 128),Z3682⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1875 u33 33),Z2768,Z3873⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4108,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u95 95) u119 119),(R u45 Z2070 45),(R u123 Z3099 123)⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),Z2270,Z3491⟩,⟨(R Z718 u94 94),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2619 u55 55) u59 59),Z3741⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),Z2859,Z3907⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4140,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1205,(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z517 15),Z1438,(R u45 Z2331 45),Z3546⟩,⟨(R u15 Z780 15),Z1782,Z2665,Z3794⟩,⟨Z1026,Z1991,(R (R Z2910 u119 119) u128 128),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R (R Z2009 u111 111) u119 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u15 Z317 15),Z4158,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1215,Z2170,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R (R Z561 u79 79) u91 91),Z1447,(R u45 Z2339 45),Z3564⟩,⟨(R u15 Z785 15),(R Z1794 u97 97),Z2679,Z3805⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4041 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z2031,(R Z2990 u50 50)⟩,⟨Z353,Z1235,Z2230,Z3324⟩,⟨Z614,Z1506,Z2435,Z3633⟩,⟨Z819,(R u98 Z1838 98),(R (R Z2747 u119 119) u125 125),Z3840⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4064,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1135,Z2055,(R u127 (R u123 Z3061 123) 127)⟩,⟨(R u1 Z411 1),(R u18 Z1297 18),Z2256,Z3434⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1628 u31 31),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3692⟩,⟨(R (R Z941 u17 17) u27 27),(R (R Z1900 u97 97) u109 109),Z2782,Z3882⟩⟩,⟨⟨⟨Z261,Z4115,Z261,Z261⟩,Z1186,(R u45 Z2083 45),Z3111⟩,⟨Z460,Z1410,Z2275,Z3500⟩,⟨(R Z723 u94 94),Z1746,(R u123 Z2634 123),Z3763⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),(R Z2880 u55 55),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3955,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1048 u17 17),Z2014,(R u123 Z2940 123)⟩,⟨⟨Z329,Z4163,Z329,Z329⟩,Z1222,(R (R Z2191 u47 47) u59 59),(R u63 Z3268 63)⟩,⟨Z568,(R (R Z1470 u31 31) u61 61),Z2348,Z3591⟩,⟨Z789,(R u34 Z1800 34),Z2692,Z3813⟩⟩,⟨⟨⟨Z139,(R (R Z4047 u27 27) u91 91),Z139,Z139⟩,(R u18 Z1087 18),Z2040,Z2998⟩,⟨Z387,Z1254,Z2236,Z3335⟩,⟨Z618,Z1510,Z2472,Z3642⟩,⟨Z823,Z1852,(R (R Z2752 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4074,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1154 u31 31) u55 55),Z2059,Z3086⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),Z2261,Z3462⟩,⟨Z692,Z1649,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3719⟩,⟨(R (R Z964 u81 81) u91 91),(R u34 Z1906 34),Z2793,Z3886⟩⟩,⟨⟨⟨Z293,Z4121,Z293,Z293⟩,Z1192,Z2117,Z3177⟩,⟨Z497,Z1414,(R u45 Z2294 45),Z3521⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1764,(R Z2643 u119 119),Z3773⟩,⟨(R u82 Z1009 82),Z1962,Z2897,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,Z2019,(R Z2963 u125 125)⟩,⟨⟨Z336,Z4167,Z336,Z336⟩,Z1226,(R u123 Z2204 123),(R u63 Z3272 63)⟩,⟨Z599,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2369,Z3603⟩,⟨Z793,(R u34 Z1811 34),Z2700,Z3826⟩⟩,⟨⟨⟨Z184,Z4053,Z184,Z184⟩,(R u82 Z1109 82),Z2044,(R Z3012 u114 114)⟩,⟨Z396,Z1268,Z2242,Z3357⟩,⟨(R u45 Z628 45),Z1515,(R (R Z2482 u111 111) u128 128),Z3663⟩,⟨(R u82 Z906 82),(R u45 Z1867 45),Z2761,Z3864⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4078,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1161,Z2063,(R Z3093 u59 59)⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),Z2267,Z3467⟩,⟨Z704,(R (R Z1657 u95 95) u128 128),Z2604,Z3735⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),(R Z2802 u114 114),Z3902⟩⟩,⟨⟨⟨Z300,Z4137,Z300,Z300⟩,Z1199,(R u34 Z2131 34),(R Z3200 u61 61)⟩,⟨(R Z510 u66 66),Z1433,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3540⟩,⟨Z777,Z1777,Z2655,Z3789⟩,⟨Z1021,(R (R Z1983 u47 47) u55 55),(R (R Z2906 u119 119) u128 128),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4034 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1070 u81 81),Z2026,Z2969⟩,⟨(R Z348 u79 79),Z1231,Z2226,Z3318⟩,⟨Z607,Z1501,Z2375,Z3616⟩,⟨Z815,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4060,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1126 u94 94),Z2051,(R u127 (R u123 Z3049 123) 127)⟩,⟨Z402,(R (R Z1285 u81 81) u91 91),Z2252,Z3395⟩,⟨(R u45 (R u15 Z633 15) 45),Z1525,(R Z2487 u128 128),Z3683⟩,⟨Z917,Z1881,(R Z2776 u50 50),Z3874⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4109,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1180 u95 95) u119 119),Z2074,(R u123 Z3100 123)⟩,⟨(R u65 Z446 65),(R Z1337 u94 94),Z2271,Z3493⟩,⟨Z719,(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3756⟩,⟨(R u18 Z982 18),(R u98 Z1936 98),Z2870,Z3909⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4153,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1210,(R u98 Z2157 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z519 15),Z1439,(R u45 Z2332 45),Z3553⟩,⟨(R u15 Z781 15),Z1789,(R Z2670 u50 50),Z3797⟩,⟨Z1027,Z1997,(R Z2911 u128 128),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3949,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,(R (R Z2010 u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u15 Z318 15),Z4160,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1216,Z2174,(R u63 Z3265 63)⟩,⟨(R (R Z563 u79 79) u91 91),Z1452,Z2341,Z3582⟩,⟨(R u15 Z786 15),(R Z1795 u97 97),Z2680,Z3806⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4044 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),Z2032,(R Z2991 u50 50)⟩,⟨Z374,Z1241,Z2231,Z3325⟩,⟨Z615,Z1507,(R Z2458 u47 47),Z3635⟩,⟨Z820,(R u98 Z1839 98),(R (R Z2748 u119 119) u125 125),Z3842⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4068,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1141,Z2056,(R u123 (R Z3068 u91 91) 123)⟩,⟨(R u1 Z417 1),(R u18 Z1299 18),Z2257,Z3451⟩,⟨Z671,(R Z1629 u31 31),Z2525,Z3697⟩,⟨Z949,(R (R Z1903 u97 97) u109 109),Z2783,Z3883⟩⟩,⟨⟨⟨Z275,Z4118,Z275,Z275⟩,Z1187,(R Z2088 u33 33),Z3112⟩,⟨Z469,Z1411,(R u45 Z2281 45),Z3505⟩,⟨(R u15 Z725 15),Z1751,(R u123 Z2635 123),Z3764⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R Z2881 u55 55),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3956,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1051,Z2015,(R u123 Z2942 123)⟩,⟨⟨Z330,Z4164,Z330,Z330⟩,Z1223,(R (R Z2193 u47 47) u59 59),(R u63 Z3269 63)⟩,⟨Z588,(R (R Z1471 u31 31) u61 61),Z2349,Z3595⟩,⟨Z790,(R u34 Z1801 34),(R Z2695 u114 114),Z3816⟩⟩,⟨⟨⟨Z158,(R (R Z4048 u27 27) u91 91),Z158,Z158⟩,(R u18 Z1089 18),Z2041,Z3003⟩,⟨Z389,(R (R Z1256 u17 17) u27 27),Z2239,Z3337⟩,⟨(R u15 Z620 15),Z1512,Z2474,Z3644⟩,⟨(R Z824 u79 79),(R u45 Z1854 45),Z2753,Z3858⟩⟩,⟨⟨⟨Z218,Z4075,Z218,Z218⟩,(R (R Z1155 u31 31) u55 55),Z2060,Z3087⟩,⟨(R u1 Z424 1),Z1311,Z2262,Z3463⟩,⟨Z695,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2594,Z3722⟩,⟨(R (R Z965 u81 81) u91 91),(R u34 Z1910 34),Z2794,Z3895⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4122,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1196,(R u34 Z2119 34),Z3197⟩,⟨Z498,(R Z1415 u27 27),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3524⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1765,Z2647,Z3774⟩,⟨(R u82 Z1010 82),Z1971,Z2898,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4017 u27 27) u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,Z2020,Z2965⟩,⟨Z342,Z1227,(R Z2218 u111 111),(R u63 Z3273 63)⟩,⟨Z601,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2370,Z3613⟩,⟨Z795,(R u34 Z1813 34),Z2710,Z3828⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,(R u82 Z1114 82),Z2045,(R Z3013 u114 114)⟩,⟨Z399,Z1280,Z2243,Z3363⟩,⟨(R u15 Z630 15),Z1516,(R (R Z2484 u111 111) u128 128),Z3670⟩,⟨(R u82 Z907 82),Z1868,Z2762,Z3866⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4103,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1167,(R u45 Z2065 45),(R Z3094 u59 59)⟩,⟨(R u65 Z437 65),(R u82 Z1328 82),Z2268,Z3488⟩,⟨Z712,(R (R Z1658 u94 94) u128 128),(R (R Z2615 u55 55) u59 59),Z3738⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R Z2804 u114 114),Z3903⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4138,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1200,(R u34 Z2134 34),(R Z3201 u61 61)⟩,⟨Z512,Z1436,Z2329,Z3542⟩,⟨(R u15 Z778 15),Z1778,Z2656,Z3791⟩,⟨Z1023,(R (R Z1984 u47 47) u55 55),(R (R Z2907 u119 119) u128 128),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4035 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1071 u81 81),Z2027,Z2972⟩,⟨(R Z350 u79 79),Z1232,Z2227,Z3319⟩,⟨Z610,Z1502,(R Z2376 u109 109),Z3618⟩,⟨Z816,(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3835⟩⟩,⟨⟨⟨Z194,Z4061,Z194,Z194⟩,Z1129,Z2052,(R u127 (R u123 Z3050 123) 127)⟩,⟨Z404,Z1288,Z2253,Z3405⟩,⟨(R u45 (R u15 Z634 15) 45),Z1526,Z2488,Z3684⟩,⟨Z924,Z1882,(R Z2778 u50 50),Z3875⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),(R u45 Z2076 45),(R u123 Z3101 123)⟩,⟨(R u65 Z449 65),Z1394,Z2272,Z3495⟩,⟨(R Z720 u94 94),(R u98 Z1736 98),(R u123 Z2628 123),Z3758⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z2872,Z3912⟩⟩,⟨⟨⟨Z310,Z4154,Z310,Z310⟩,Z1212,(R u98 Z2158 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z525 15),Z1440,(R u45 Z2333 45),Z3559⟩,⟨(R u15 Z782 15),Z1790,(R Z2671 u50 50),Z3799⟩,⟨Z1032,(R (R Z2005 u111 111) u119 119),Z2912,Z3939⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
