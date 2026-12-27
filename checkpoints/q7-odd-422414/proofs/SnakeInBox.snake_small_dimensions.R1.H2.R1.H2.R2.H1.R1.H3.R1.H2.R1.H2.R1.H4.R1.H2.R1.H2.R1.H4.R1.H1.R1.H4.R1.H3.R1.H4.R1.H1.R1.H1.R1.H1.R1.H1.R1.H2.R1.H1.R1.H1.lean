import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2574513 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133056611369066) (lf 141838208024582) (lf 141838208024582)) (lf 9150449853405299277976) (lf 120960977617098) (lf 3490073)) (node (lf 1794235) (lf 12953551032) (lf 16242229475) (lf 3539287)) (node (lf 4094009387) (lf 14832771277) (lf 139104396091565) (lf 3408255)) (node (lf 4094074931) (lf 16443449557) (lf 139104664330421) (lf 119858981978166))) (node (node (lf 110512261243017) (lf 68723839311931) (lf 68725718491165) (lf 3440943)) (node (lf 1417385) (lf 12027736546106405347334) (lf 1044962122311188646) (lf 3162467)) (node (lf 1433647) (lf 1712209) (lf 62129722695729) (lf 1917034)) (node (lf 9002857885867424759956) (lf 118761685926086) (lf 136905574121688) (lf 136351925076026))) (node (node (lf 1728659) (lf 139101174472891) (lf 8265136760400524181660) (lf 3473723)) (node (lf 127005875298439) (lf 99135754527527676485877768) (lf 136905372803241) (lf 3309933)) (node (lf 62125695688745) (lf 63228026200147) (lf 64329148424243) (lf 133051108442136)) (node (lf 66524279136309) (lf 66526426865689) (lf 139104597409980) (lf 128656685744206))) (node (node (lf 31337759285257) (lf 4362592303) (lf 106389051217826615441096736) (lf 3293509)) (node (lf 15637881001) (lf 120410416455883) (lf 15772442795) (lf 3342709)) (node (lf 63225878470707) (lf 1089988771796639890) (lf 68727597867123) (lf 100067235512366)) (node (lf 106115288719529) (lf 123709622493337) (lf 8657969249) (lf 131956025983066)))) (node (node (node (node (lf 2617319431) (lf 136355548954736) (lf 2617319431) (lf 2617319431)) (lf 1414164371881812018) (lf 68725987057755) (lf 3211553)) (node (lf 10478164998020239958036) (lf 178126521466952) (lf 57731273482279) (lf 3440987)) (node (lf 7315267629) (lf 15906480269) (lf 1974503) (lf 3539327)) (node (lf 7852204085) (lf 16443416725) (lf 1135043461982617780) (lf 131953610063926))) (node (node (lf 13691617421) (lf 68723570860077) (lf 123709890977949) (lf 3162419)) (node (lf 1368103) (lf 127008023109831) (lf 62129454243881) (lf 3359079)) (node (lf 1360121175547961382) (lf 62127843434569) (lf 13577380161132188991536) (lf 2064508)) (node (lf 11437260579666835947558) (lf 14497276102) (lf 1121530463204868280) (lf 119859653066816))) (node (node (lf 99516339658901) (lf 106115557138589) (lf 6510338139) (lf 3350935)) (node (lf 3288670247) (lf 13490512009) (lf 1117024664621220008) (lf 3408241)) (node (lf 106114751783085) (lf 63227757748243) (lf 1666395641519685682) (lf 102265050841116)) (node (lf 66524279136297) (lf 66526426767385) (lf 1139544861982818492) (lf 138552290541646))) (node (node (lf 119309428007061) (lf 1581121) (lf 123709890961617) (lf 3375433)) (node (lf 58827026571307) (lf 128656686547147) (lf 62129722712141) (lf 3424633)) (node (lf 102816619602099) (lf 6241820755) (lf 68727597867093) (lf 119858445107246)) (node (lf 136901614297257) (lf 136904298930329) (lf 3187075) (lf 126458870415456)))) (node (node (node (node (lf 1122439) (lf 138555109113976) (lf 1122439) (lf 1122439)) (lf 12685107379) (lf 51133398229021) (lf 3227941)) (node (lf 990895282651824268) (lf 14228750536) (lf 1612345298024710182) (lf 3318163)) (node (lf 15906218155) (lf 1504253957957607498) (lf 1925327) (lf 1490998)) (node (lf 12148170901) (lf 52232775720983) (lf 66527500640313) (lf 113262180548666))) (node (node (lf 13825851526) (lf 68723839311917) (lf 139103322218709) (lf 3408183)) (node (lf 30239724199943) (lf 1035941177416278150) (lf 66528037642281) (lf 3539303)) (node (lf 11879702695) (lf 123709085573325) (lf 16175177937) (lf 105563317338136)) (node (lf 101717107957927) (lf 66526426882133) (lf 14020102025498824900700) (lf 131954281152576))) (node (node (lf 30238247673875) (lf 139101174472861) (lf 6376087631) (lf 3473729)) (node (lf 7046897705) (lf 15638143177) (lf 1630362445917470762) (lf 3506545)) (node (lf 132504104607913) (lf 120410953392339) (lf 134706483585203) (lf 119857237147676)) (node (lf 66524279119897) (lf 119311441764505) (lf 210015311609918) (lf 128657222615126))) (node (node (lf 972878684850651272) (lf 35737953509409) (lf 15101264080) (lf 3490127)) (node (lf 58827026554891) (lf 7315497035) (lf 68727060930605) (lf 3219847)) (node (lf 133603213631667) (lf 7852466261) (lf 13724936103172250435636) (lf 131953073193006)) (node (lf 136901614280857) (lf 9150562459341049888920) (lf 3326211) (lf 136354475212896)))) (node (node (node (lf 1630343) (lf 1548349) (lf 68725987057741) (lf 3162407)) (node (lf 53330676293657) (lf 56630687948871) (lf 15504007367) (lf 3473761)) (node (lf 12684992653) (lf 14027448519) (lf 1695919) (lf 1753174)) (node (lf 16443187381) (lf 12617996333166656897094) (lf 13872528070709319761976) (lf 126456320278586))) (node (node (lf 5570453523) (lf 95509714816837451367415836) (lf 139103322218653) (lf 3277113)) (node (lf 100617059377319) (lf 7047028807) (lf 136905372803303) (lf 3359083)) (node (lf 1450033) (lf 132506252353737) (lf 132507057660081) (lf 123155503644696)) (node (lf 12349530278) (lf 66526426882121) (lf 139104664527069) (lf 117661569302606))) (node (node (lf 47832446984211) (lf 9298023808194401697964) (lf 53332555800609) (lf 3178821)) (node (lf 15637749927) (lf 50033081294923) (lf 15906726091) (lf 3424627)) (node (lf 32439284441139) (lf 133605361377491) (lf 134156727763122) (lf 131951865233436)) (node (lf 94298575369917379513745432) (lf 136903762043081) (lf 8658067521) (lf 138552827412566))) (node (node (lf 1794205) (lf 96718788228421268019740704) (lf 194621209362531) (lf 3408215)) (node (lf 129205167038635) (lf 7315628109) (lf 139104396091627) (lf 3441021)) (node (lf 1089973376620331187) (lf 14832804051) (lf 139104664576213) (lf 102266795671606)) (node (lf 136901614182553) (lf 1558297154291458122) (lf 3482023) (lf 133056342933606))))) (node (node (node (node (node (lf 1204359) (lf 136355146301546) (lf 1204359) (lf 1204359)) (lf 1531963) (lf 1810525) (lf 3375389)) (node (lf 119859250954386) (lf 12953551024) (lf 16242262243) (lf 3211609)) (node (lf 7315234859) (lf 15906513101) (lf 139104127393965) (lf 3441023)) (node (lf 7852171315) (lf 14564368533) (lf 1135043461982863540) (lf 123157516910646))) (node (node (lf 109962438189190) (lf 33539064504349) (lf 123709890978005) (lf 3457327)) (node (lf 1482921) (lf 118211393167559) (lf 1908841) (lf 3260771)) (node (lf 34637770743847) (lf 53331750412365) (lf 62129722499121) (lf 1966192)) (node (lf 1499191) (lf 118761685926086) (lf 136905574121656) (lf 138550948364346))) (node (node (lf 14161436819) (lf 139100906021045) (lf 9298167940976811344028) (lf 3506491)) (node (lf 819750800968704134) (lf 14027399367) (lf 136904835670185) (lf 3342701)) (node (lf 62126769446959) (lf 63227623530515) (lf 63228563054643) (lf 136349643374616)) (node (lf 35737953558569) (lf 66526963769417) (lf 139104597278908) (lf 131955220676686))) (node (node (lf 48932092911641) (lf 4228341815) (lf 106390194929471084095537184) (lf 3342661)) (node (lf 8560118009301034123400) (lf 129207314784459) (lf 1062978719843958954) (lf 3252619)) (node (lf 63225610002451) (lf 1089990970819895442) (lf 66528306159669) (lf 102266258800686)) (node (lf 106115288719513) (lf 136903762026649) (lf 8657969217) (lf 133055537627226)))) (node (node (node (node (lf 2617434119) (lf 138554572243056) (lf 2617434119) (lf 2617434119)) (lf 1414164371881812010) (lf 53332555816989) (lf 3244321)) (node (lf 10478164998020239958028) (lf 1679561) (lf 1612345848116297798) (lf 3473755)) (node (lf 7315365933) (lf 8707854109071898132620) (lf 1974479) (lf 1245208)) (node (lf 7852236853) (lf 1761367) (lf 2039929) (lf 136351656640566))) (node (node (lf 1433735) (lf 68723570860061) (lf 139103053766869) (lf 3277107)) (node (lf 30239724216359) (lf 118211393151111) (lf 66527500755017) (lf 3408231)) (node (lf 1360121175480811558) (lf 62128917192783) (lf 13577380161132188794928) (lf 85772107743256)) (node (lf 11437260579666835947542) (lf 14430126278) (lf 2072701) (lf 123158187999296))) (node (node (lf 954848893111279762) (lf 139101174472885) (lf 6510338135) (lf 3375425)) (node (lf 3825541159) (lf 14564335817) (lf 1925227) (lf 3441009)) (node (lf 106114751783081) (lf 63228026183699) (lf 1666395090623021106) (lf 105563585773596)) (node (lf 66524279136281) (lf 103972048106303450790821912) (lf 1056863) (lf 119861129461846))) (node (node (lf 101165338624136) (lf 35738222010417) (lf 123709823844560) (lf 3359055)) (node (lf 58827831877675) (lf 1679437) (lf 68726792478797) (lf 3449251)) (node (lf 133602945179827) (lf 7852433491) (lf 68727597867061) (lf 123156980039726)) (node (lf 136901614297241) (lf 136903761928345) (lf 3195139) (lf 128657893703776)))) (node (node (node (lf 11208302727) (lf 12685107371) (lf 68725718605853) (lf 3260709)) (node (lf 35736342732825) (lf 1630279) (lf 15638257891) (lf 3375457)) (node (lf 12685025453) (lf 1504253957957607494) (lf 1925295) (lf 1523770)) (node (lf 16443154611) (lf 48934106488855) (lf 13872528070710125199448) (lf 117660227125306))) (node (node (lf 1204243) (lf 68723839311901) (lf 123709890928797) (lf 3424567)) (node (lf 56628540203047) (lf 1646665) (lf 13282160193960348811304) (lf 3211625)) (node (lf 1450159) (lf 123709085573321) (lf 16175177905) (lf 113259898847256)) (node (lf 101167352135846) (lf 53332287348809) (lf 14020102025498824900668) (lf 133053792796736))) (node (node (lf 47830433718291) (lf 139100905971869) (lf 6376054863) (lf 3506497)) (node (lf 11879653543) (lf 14564270217) (lf 1630362445917274154) (lf 3539313)) (node (lf 864788446912544936) (lf 133605092925651) (lf 133605898215603) (lf 123155772080156)) (node (lf 35737953443865) (lf 123709622509769) (lf 8658067577) (lf 131955757547606))) (node (node (lf 118759605084296) (lf 96718788228421268288241712) (lf 1859683) (lf 3162451)) (node (lf 58827831861259) (lf 6241787981) (lf 13429734148749316948012) (lf 3375485)) (node (lf 133602945163411) (lf 5973385237) (lf 139104933028083) (lf 133052584837166)) (node (lf 106115288604825) (lf 9150593986187708924056) (lf 3350935) (lf 138553498501216)))) (node (node (node (lf 13356032135) (lf 35738222026805) (lf 53332555702301) (lf 3162411)) (node (lf 1297071879269613592) (lf 47834057990151) (lf 15504007335) (lf 3490145)) (node (lf 15906349229) (lf 1712335) (lf 1080992568866095278) (lf 1785946)) (node (lf 12685058197) (lf 12617996333166656897046) (lf 136905641238713) (lf 128655343566906))) (node (node (lf 1220755) (lf 106115557187765) (lf 139103053717661) (lf 3359035)) (node (lf 100616656707719) (lf 5973352521) (lf 136904835915977) (lf 3391851)) (node (lf 35737416622125) (lf 1080978823360118984) (lf 132506789224625) (lf 126454038577176)) (node (lf 12282380454) (lf 66526426882073) (lf 139104664395965) (lf 119860592590926))) (node (node (lf 47832446984199) (lf 9298010295745849426076) (lf 53332555735073) (lf 3195205)) (node (lf 12416589993) (lf 58829979639883) (lf 130307900334283) (lf 3506547)) (node (lf 63225610018867) (lf 133605092909203) (lf 1099011914909499570) (lf 133051376877596)) (node (lf 106115288719541) (lf 119311441666201) (lf 8658034801) (lf 123159932829786))) (node (node (lf 12550643859) (lf 96718788228420168508112928) (lf 194621209395299) (lf 3424599)) (node (lf 102266259734699) (lf 14027432139) (lf 139104127639757) (lf 3539325)) (node (lf 1089971177462849682) (lf 16443416787) (lf 139104664576181) (lf 105565330604086)) (node (lf 7084382990303170461848) (lf 1558297154224275530) (lf 3514795) (lf 136354877866086))))) (node (node (node (node (node (lf 1196166) (lf 138554169589866) (lf 1196166) (lf 1196166)) (lf 33539064487979) (lf 53332555817045) (lf 3490077)) (node (lf 1286173) (lf 12953518256) (lf 1892455) (lf 3359067)) (node (lf 4094042157) (lf 14027432077) (lf 1080994218401956012) (lf 3473791)) (node (lf 4094107701) (lf 16443482325) (lf 1117027414004367540) (lf 126456051843126))) (node (node (lf 5033517067) (lf 68723570860085) (lf 123709890977997) (lf 3506479)) (node (lf 1482925) (lf 127008023060679) (lf 66528037642343) (lf 3309923)) (node (lf 11142112670088899674150) (lf 62127843434573) (lf 62129454063665) (lf 1982578)) (node (lf 34638441930803) (lf 14497276114) (lf 136905573990584) (lf 113262583201856))) (node (node (lf 29139004497941) (lf 139100906021037) (lf 9298167940976811278492) (lf 3522875)) (node (lf 1035923583082487942) (lf 14564270279) (lf 1080992019110232232) (lf 3285391)) (node (lf 62126769446957) (lf 63228026216531) (lf 1666395641519816786) (lf 138548666662936)) (node (lf 35737953558553) (lf 53332287234073) (lf 139104060407996) (lf 133054732320846))) (node (node (lf 84628054252200188107210772) (lf 4228341807) (lf 106390194929471084095471648) (lf 3162439)) (node (lf 1400875) (lf 129207314800843) (lf 1941613) (lf 3375481)) (node (lf 11289668611578937106450) (lf 1744981) (lf 68727329415253) (lf 105564793733166)) (node (lf 136902151184567) (lf 136904298930377) (lf 8657838145) (lf 136354072559706)))) (node (node (node (node (lf 4764917767) (lf 136355683172466) (lf 4764917767) (lf 4764917767)) (lf 1414164371814629418) (lf 51133398294557) (lf 3178789)) (node (lf 12684861589) (lf 1745097) (lf 1612345848116297766) (lf 3490139)) (node (lf 11879686315) (lf 1695823) (lf 1974447) (lf 1277980)) (node (lf 12416622771) (lf 52232775721043) (lf 66528306077753) (lf 138550679928886))) (node (node (lf 1695879) (lf 35738221977629) (lf 139103053766861) (lf 3309875)) (node (lf 56628003282983) (lf 127008023044231) (lf 66527500754985) (lf 3424615)) (node (lf 97318524510375) (lf 62128917192781) (lf 13577380161131920359472) (lf 100065759117336)) (node (lf 11437260579666835849238) (lf 1777753) (lf 68727329366109) (lf 126456722931776))) (node (node (lf 954862087250813074) (lf 106115557073053) (lf 6510338127) (lf 3408193)) (node (lf 3825606697) (lf 15638077641) (lf 59930564976683) (lf 3457393)) (node (lf 132504104607919) (lf 12470404365078758055954) (lf 134706483716307) (lf 113260167282716)) (node (lf 35737953542169) (lf 123709622509781) (lf 1056831) (lf 123159664394326))) (node (node (lf 118757524668552) (lf 35738222010401) (lf 15101296856) (lf 3440975)) (node (lf 32438747488267) (lf 5436448843) (lf 68726792478765) (lf 3473785)) (node (lf 133603213615283) (lf 5704933397) (lf 13724918087124272185396) (lf 126455514972206)) (node (lf 106115288703129) (lf 9150593986187843240136) (lf 3285391) (lf 131956428636256)))) (node (node (node (lf 13355786375) (lf 12550824107) (lf 68725987057749) (lf 3309861)) (node (lf 53328528777241) (lf 47834058006599) (lf 128108608643271) (lf 3408225)) (node (lf 11879686285) (lf 1504253957890457670) (lf 1892559) (lf 1572928)) (node (lf 12685090997) (lf 52232641470487) (lf 13872528070710125199416) (lf 119859250413626))) (node (node (lf 3422740499) (lf 68723570810909) (lf 139103322218701) (lf 3506487)) (node (lf 56628540137479) (lf 5436416071) (lf 13282196222757367775272) (lf 3309929)) (node (lf 11745452199) (lf 132506252353743) (lf 16175145169) (lf 117657945423896)) (node (lf 101167352135846) (lf 66526963769431) (lf 14020102025498824769596) (lf 136352327729216))) (node (node (lf 47830433718279) (lf 139100905906333) (lf 1843297) (lf 3522881)) (node (lf 12416524455) (lf 15638012041) (lf 1630361895557480490) (lf 3359091)) (node (lf 1080961229026328744) (lf 118211795902611) (lf 134156727894226) (lf 126454307012636)) (node (lf 66524816023593) (lf 136904298930391) (lf 8658067569) (lf 133055269191766))) (node (node (lf 1286291) (lf 96718788228421268288241696) (lf 63229100089443) (lf 3293523)) (node (lf 10994520702001000833034) (lf 7315529805) (lf 13429788191944845393964) (lf 3391869)) (node (lf 133603213598867) (lf 7852499029) (lf 136905641320661) (lf 136351119769646)) (node (lf 136902151184553) (lf 12765570287955625001034) (lf 3416479) (lf 128658296356966)))) (node (node (node (lf 92919001325703) (lf 35738222026797) (lf 68725987057693) (lf 3359023)) (node (lf 1297089473536073752) (lf 56630687883271) (lf 127008828350631) (lf 3514795)) (node (lf 15906218125) (lf 13893198023) (lf 1974385) (lf 1835104)) (node (lf 16443220149) (lf 12617996333166656798742) (lf 136905641107641) (lf 131953878499386))) (node (node (lf 12013707411) (lf 106115557187757) (lf 139103053652125) (lf 3391803)) (node (lf 100617059360903) (lf 7047094345) (lf 136904835915945) (lf 3457387)) (node (lf 62125695688749) (lf 1728595) (lf 1085497268139327664) (lf 128653061865496)) (node (lf 1515577) (lf 66526963769429) (lf 139104127525053) (lf 123159127523406))) (node (node (lf 1253401) (lf 4362592315) (lf 53332287299617) (lf 3227973)) (node (lf 11879653513) (lf 50033081278475) (lf 130307900334251) (lf 3277173)) (node (lf 63225878454323) (lf 133605361344659) (lf 133605831098546) (lf 136349911810076)) (node (lf 101717107974297) (lf 136903762043033) (lf 8658034785) (lf 126458467762266))) (node (node (lf 1532051) (lf 106115557171377) (lf 133606435250403) (lf 3473751)) (node (lf 128654538801323) (lf 14832738507) (lf 139104127639725) (lf 3359103)) (node (lf 1089973376486105234) (lf 14295916693) (lf 139104933028053) (lf 113261912113206)) (node (lf 9150449853405433594024) (lf 14832853203) (lf 3547567) (lf 138553901154406))))) (node (node (node (node (node (lf 1105927) (lf 133057014022256) (lf 1105927) (lf 1105927)) (lf 11584834534455804051498) (lf 53332555817037) (lf 3522845)) (node (lf 51131384602653) (lf 630857) (lf 57731273482311) (lf 3391835)) (node (lf 3288702989) (lf 15906611405) (lf 1974507) (lf 3506559)) (node (lf 3825639445) (lf 14832803989) (lf 1135041812513849524) (lf 128655075131446))) (node (node (lf 112711552966797) (lf 33539064438813) (lf 139103322218715) (lf 3522863)) (node (lf 12081004712) (lf 118210990497927) (lf 62129454243913) (lf 3342691)) (node (lf 1360121175547961386) (lf 53331750412361) (lf 13577380161132188991568) (lf 2031736)) (node (lf 31339772796967) (lf 118761685926086) (lf 136904768684216) (lf 117660629778496))) (node (node (lf 46731190542357) (lf 139100906021021) (lf 9298154428528259072156) (lf 3277117)) (node (lf 1384489) (lf 15638012103) (lf 1117020816129196200) (lf 3375473)) (node (lf 62126769446953) (lf 50033618214931) (lf 1666395641519816754) (lf 100066027552796)) (node (lf 66524816023607) (lf 66526963769369) (lf 1139544861982818492) (lf 136353267253326))) (node (node (lf 84628054252200188107210760) (lf 4228309039) (lf 106390194929471083827036192) (lf 3211591)) (node (lf 32438747504683) (lf 119860593524939) (lf 68727060930667) (lf 3408249)) (node (lf 11289920815357093109778) (lf 5973385299) (lf 68727329415221) (lf 113261375242286)) (node (lf 101717107875993) (lf 123709622395033) (lf 3162371) (lf 138553095848026)))) (node (node (node (node (lf 4765048839) (lf 138554706460786) (lf 4765048839) (lf 4765048839)) (lf 103916399648939) (lf 68725718605901) (lf 3195173)) (node (lf 14832345237) (lf 1745101) (lf 1612345848116068390) (lf 3539291)) (node (lf 12684992683) (lf 12322848423588720623686) (lf 1925351) (lf 1425454)) (node (lf 12685058227) (lf 48934106587159) (lf 66528305946681) (lf 105565599039546))) (node (node (lf 1695919) (lf 68723839311925) (lf 139103053766813) (lf 3359031)) (node (lf 56628540153895) (lf 963883583378350214) (lf 66528037642313) (lf 3457383)) (node (lf 11879702695) (lf 62128917192777) (lf 16175177961) (lf 102264782405656)) (node (lf 11437260579116744491030) (lf 53332287348821) (lf 68727329235005) (lf 128655746220096))) (node (node (lf 954862087519248530) (lf 139101174472877) (lf 6376087639) (lf 3440961)) (node (lf 7046832169) (lf 14027399305) (lf 1630362445917470794) (lf 3482023)) (node (lf 132504104607917) (lf 12470512453668838203410) (lf 134706483716275) (lf 117658213859356)) (node (lf 66524816023605) (lf 136903762043093) (lf 778303) (lf 126458199326806))) (node (node (lf 118759605084308) (lf 35738221944865) (lf 15101296848) (lf 3457359)) (node (lf 58827831894059) (lf 6241755211) (lf 68727060930637) (lf 3187075)) (node (lf 102816619585683) (lf 6241853525) (lf 13724936101522781667380) (lf 128654538260526)) (node (lf 136902151184565) (lf 8265118743802991411352) (lf 3293443) (lf 133055940280416)))) (node (node (node (lf 1368199) (lf 103366643826858) (lf 53332555767837) (lf 3326245)) (node (lf 53330676293661) (lf 56630151028807) (lf 15638257831) (lf 3440993)) (node (lf 15906250925) (lf 14027448519) (lf 1892527) (lf 1687630)) (node (lf 12416622741) (lf 47834326425623) (lf 13872528070710125068344) (lf 123157785346106))) (node (node (lf 5570224147) (lf 68723570745373) (lf 123709890863261) (lf 3522871)) (node (lf 10847144907794660253702) (lf 5973286983) (lf 13282196226605859799080) (lf 3342697)) (node (lf 1433767) (lf 132506252353741) (lf 132507057856689) (lf 119856968712216)) (node (lf 12349530290) (lf 53332287348761) (lf 14020102025498287898684) (lf 138551351017536))) (node (node (lf 47832447000599) (lf 7084401006900703232156) (lf 53332555800657) (lf 3547567)) (node (lf 11342766217) (lf 1663051) (lf 15906726115) (lf 3391859)) (node (lf 1466419) (lf 133605361361107) (lf 134156727894194) (lf 128653330300956)) (node (lf 66524816023577) (lf 123709622509721) (lf 8658067553) (lf 136353804124246))) (node (node (lf 1532061) (lf 96718788228421268288176160) (lf 194620672491619) (lf 3359063)) (node (lf 102816082665643) (lf 5436448781) (lf 13429788193594314162220) (lf 3416479)) (node (lf 837769598330101906) (lf 14564368595) (lf 136905641320629) (lf 138550143057966)) (node (lf 136902151184537) (lf 1558297154291458130) (lf 3449251) (lf 131956831289446)))) (node (node (node (lf 110511187370119) (lf 35738222026781) (lf 68725718556701) (lf 3408175)) (node (lf 160532187676712) (lf 12027664488512367419398) (lf 15503777959) (lf 3539297)) (node (lf 8707709976289488486540) (lf 1695943) (lf 70926084186217) (lf 1884262)) (node (lf 16443154581) (lf 12617996332616565440534) (lf 136904835801273) (lf 133053390143546))) (node (node (lf 1466515) (lf 106115557187741) (lf 9298167940976811344076) (lf 3440955)) (node (lf 127005875364007) (lf 7047159881) (lf 136905372803273) (lf 3244397)) (node (lf 35737416622121) (lf 50033618231379) (lf 1990771) (lf 131951596797976)) (node (lf 35737953558581) (lf 53332287332377) (lf 139104597410012) (lf 126457662455886))) (node (node (lf 31338296188951) (lf 4362592311) (lf 106390194929471084095537232) (lf 3260741)) (node (lf 15637815465) (lf 58829174300683) (lf 15772442827) (lf 3309941)) (node (lf 32439284424723) (lf 981902380739747986) (lf 2007157) (lf 138548935098396)) (node (lf 136901614297269) (lf 136904298930389) (lf 8658034753) (lf 128657491050586))) (node (node (lf 1794195) (lf 106115490054320) (lf 15705358563) (lf 3490135)) (node (lf 1417261) (lf 15906480331) (lf 139104396091597) (lf 3383707)) (node (lf 3825639475) (lf 14832836821) (lf 139104933028021) (lf 117659958689846)) (node (lf 9150418326558640242840) (lf 14832853195) (lf 3383707) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c3c409c1430e29 0xcac226830e902b 0x20661658290902f 0x1882354c6ff0d51) (w 0x1fc240dc6ad0dd6 0x1cea40ec7e9094a 0x1bfc325481f878e 0x1fb41e3873e9043)) (q (w 0x17f432a48239012 0x20961e3870a8cab 0x207e3fd881f0fd1 0x193c413c6eb0dd1) (w 0x209641287269053 0x1872415c3db0521 0x97c3b0461d8dfe 0x1bac34b476184c2))) (q (q (w 0x20be233882d8dd2 0x1742418c4a50b25 0x1b94419c5ff0dfa 0x20de37f86e4906b) (w 0x1ba62fb86e90b2d 0x1bf241cc6ff0d25 0x20ee2e886930dfe 0x1bfc31d483d88ce)) (q (w 0x1abe2fc86ae8c77 0x20d4418483f8922 0x20de41b862e9083 0x1652421c2e50801) (w 0x6f40db4845906a 0x212616684c8908f 0x1b1a425c2fb1031 0x213e37e884d8dfe)))) (q (q (q (w 0x1844428c6e30d7d 0x214432e485389ea 0x49232ec28909ea 0x50c13c48518166) (w 0x1f84205875890ab 0x20d641a859690af 0x1d6242cc7070ba1 0x9943b2485b843e)) (q (w 0x217e077812690bb 0x2186130825d0ec5 0x9e423385910a59 0x218e32586930d8e) (w 0x18a2432c1750009 0x71c0d446298dde 0x21a6110827290cf 0x16ca435c1990b11))) (q (q (w 0x21b62e9856b044a 0x21be0a084b10a51 0x21c616182cb0751 0x192a439c18d02ed) (w 0xf742d348758c76 0x21e60f680a690ef 0x11c243dc3e708e1 0x17fc379487d866a)) (q (w 0x220612e827690ff 0x194c441c69d0d35 0x19be367866e910b 0xa122d4c3e90b51) (w 0xce4238488782a2 0x19c634e86709113 0x92c05346258c4a 0xa0408981511117))))) (q (q (q (q (w 0x17dc319488d850a 0x1bd437b864c8c67 0x224637f8684911f 0x17ec32148938d26) (w 0x225e37b863c912b 0x1ea244ac8950d19 0x1bca44cc7db0bca 0x1d4002489b9122)) (q (w 0x227e089825a913b 0x198a450c281050a 0x228e30b82890be6 0x10c4452c3330521) (w 0x11b4453c471086a 0x229621288a49153 0x11ba381c7030ba1 0xf8414884350662))) (q (q (w 0xa42455c8a907ce 0xa0a456c4350862 0x22be12785c5022e 0x20aa43cc1f310f1) (w 0xd641d0482b87a2 0x114422987ca9163 0x22d62fc86229167 0x1d9245bc6510252)) (q (w 0xa4245cc7a50a32 0x1fc00248bb8662 0x18be37f862e917b 0x192a45fc8290b2d) (w 0x55c10448c18c5e 0x11bc42584009187 0x1bac33d48c5884e 0x19de37f86768cf7)))) (q (q (q (w 0xa442c283030b7d 0x188c3678704918f 0x232609486238ba2 0x189a465c1e300d5) (w 0x19ec33646278bfa 0x23360a482828cdb 0x10b414848cf849e 0x234e37b86f491a3)) (q (w 0x1e0c3d581c70fe1 0x17ec34d846491ab 0x235e0a580a68bf7 0x18aa46cc149014d) (w 0x17b630981670bda 0x29a315c6590511 0x93c14148db83e6 0x27c2f9861691bb))) (q (q (w 0xa240c386630be7 0x185e2b985a4830f 0x85a46fc14b11b1 0x238611e827f021a) (w 0x12471c88504ed 0x99c3b248e580fa 0x6dc01f80048ecb 0x214e429809e91cf)) (q (w 0x9da474c5730aad 0xce445648eb916e 0x23be37b868691db 0x23ce1fb88f18cf2) (w 0x23d62ec85d30f69 0x1f5a47bc6ad091d 0xcd440548f98bbe 0x15cc2d048fb8f92)))))) (q (q (q (q (q (w 0x176c2f187b491fb 0x17de2fb88f691ff 0x23de2eb85d30fe1 0x24062ed85e10fe1) (w 0x240e3d585dd0f69 0x240c2f285df0fe1 0x29c46f88dc9207 0x24160a7828291bb)) (q (w 0x63c0da4907849e 0x242e46f81311213 0x242605f890911bd 0x66c01d808d009d) (w 0xa0446580730706 0xd143ee490d83c6 0x1d7a488c7f9121f 0x1bf2489c221043e))) (q (q (w 0x20862e882771042 0x87c3aa49158466 0xd143d949178f32 0x8cc40249198f52) (w 0x1294247491b8eae 0xe1c047804e923b 0x11d43f5491f8076 0x248e0c8804e9243)) (q (w 0xd561e883550749 0x2022383c69d0e0d 0x240648087ed0bba 0x249611d8169042d) (w 0x1b32493c16f036d 0x104c3ed49298bf2 0x1ae2495c7530fe6 0x3bc10546b98dfe)))) (q (q (q (w 0x2940ff492d8456 0xfc0bd492f8142 0x1bac36c4931842e 0x1bfe37f86d48db3) (w 0x1c6a0a9c0db02a5 0xb400249338892 0x16d44478274926b 0x1e0405987dc911f)) (q (w 0x24e637f86c6926f 0x1b5249dc6f70c61 0x65412d487f90fe 0x24fe3728598927b) (w 0x16c44a0c8d30dcd 0x43405349438b2a 0x9d443a8208928b 0x252606d80a6928f))) (q (q (w 0x18344a5c6ef0bcd 0x3c44a6c09f0002 0x20438d494f81d2 0x254e37b86d692a3) (w 0x25562a386ff0dc9 0x18c42cb83910355 0x1b5c2ff85f50dca 0xe462e785cb0daa)) (q (w 0xe340d588370b2d 0x172c1c88549072a 0x3bc095438d8b9e 0xe0e1c1804e8723) (w 0xa0403580730476 0xb4e1698022872b 0x17d640181c70f5d 0x2a4318c1570365))))) (q (q (q (q (w 0x17a42f380008dab 0x17a637486f88bcf 0x152236bc8d30d91 0x20dc2cc46e98ac2) (w 0x1bdc30f46f9835a 0x71c3a1463d8c7a 0x21d41054837838a 0x173c2e5822104ea)) (q (w 0x54412d827e92af 0x256e05080a312b3 0x25763d080ef0ee9 0x257e2e781610419) (w 0x257c2fec5fd0c89 0x15842da46458df6 0x257e05984908df7 0xe324b0c63b0de5))) (q (q (w 0x71c13c438d8ac2 0x14b4426866a92c7 0x17e62fc86508cd7 0x16fa426c9330e39) (w 0x87c4a349338abe 0x1b324a3c5cf0b96 0x8642e145f98bf2 0x251a4b2c55f0d9b)) (q (w 0xac002496782c2 0x234621588d092d3 0x6aa4b5c3810b09 0x170a460c2751182) (w 0x157c2e1496d8326 0x1af24b8c40312df 0x6742df46bd8d9e 0x6742c246cf8b8a)))) (q (q (q (w 0x8224b9c5c50b7e 0x3bc269497582c2 0x1aee37b86ba92ef 0x9fa4bcc18f02ed) (w 0x64c0bd497b83c2 0x14e629c850492fb 0x6a24bfc5fd040d 0xe142e249818166)) (q (w 0x19ce37786729307 0x15843e449858cb2 0x262612780a6930f 0x11c4452c4231149) (w 0x113c38d498b88da 0x263e0a18722931b 0x16da4c8c8150e45 0x16242ab499389ce))) (q (q (w 0x265e0e587b4932b 0xe9415183cd0521 0xb1415849998756 0x26761d583a51337) (w 0x14aa4cfc0410009 0x1bac35649a189ce 0x1bae0be81b68d5b 0x1d2a4d1c4250521)) (q (w 0xdfc14849a58456 0x26a649a87a4934f 0x26ae1e683d30521 0x1dea4d6c11304ad) (w 0x26be0de81cb0372 0x1a1a4d8c3e50521 0x28410046879276 0x24ee077878e8403))))))) (q (q (q (q (q (q (w 0x26ce271850f0901 0x253a4dac3790521 0x6642c3429d853a 0x268a4dbc5a10b4e) (w 0xeec2cb49b98846 0x1eb423a87ae9377 0x169407084c4937b 0x37c2d349bf8b42)) (q (w 0x270e35e84d29383 0x170c4e2c11b0a09 0x22ea4e4c5bf138f 0x35406248bb8666) (w 0x6ec4e6c1b71397 0x274609c8284939f 0x26d619983311369 0xc5e23883170741))) (q (q (w 0xa0a4e9c4510e35 0x5544eac285032a 0x1c5a4ebc0a3014a 0x1bcc2db49d393a6) (w 0x252c32c45ff8bfe 0xa0232cc2890002 0x252e4398177031e 0x145c4ecc51308fd)) (q (w 0x5640af894c93b7 0x16ec0ce858893bb 0x24bc0cc894893bf 0x27864ef82830502) (w 0x278e3e384510fc9 0x63c4f2c9db0aad 0x252c2ab49e793ae 0x11b24f4c9db11ca)))) (q (q (q (w 0x27ae14883a506f2 0x267c1d549ed9356 0xc428b82b113df 0xd8a4f8c31b10e2) (w 0xeac435804113d2 0x145c09982b1050a 0x16d44b0820693d3 0x15840b080ef0456)) (q (w 0x1e543ef87e70ea2 0x172c3c087e30ed2 0x19142da47698b9e 0x1e442b080ef0456) (w 0x1d9c3e087c90e9a 0x1da4228877d0f8a 0xeac2ac82b10a1e 0x10403e803f13c2))) (q (q (w 0x22b421b89e9000a 0x100c2e589e313da 0xf4c1eb846f06fe 0x27ba322c9f108e2) (w 0x312322c645063e 0xeac0dd849f026e 0x239c020803f03c2 0x267c1d24769800a)) (q (w 0x1da432283d511cf 0x1da609982828c8b 0xa0c14080db03fd 0x24bc0898284933f) (w 0xa424f0c99f04b6 0x22f432249e98672 0x27840be81ba8c8b 0x26ac19b89d7118e))))) (q (q (q (q (w 0x1e41ac83fd08de 0xf5c1ea83770102 0x93404848c787a6 0x1ccc228873693db) (w 0x27c6239855693df 0x5c1d588c713a5 0x641d480030056 0x6ea322c645005a)) (q (w 0xc0423648c782e2 0xa3c1f889f388e2 0x113c3dc49f58516 0x1c62459c8b30f76) (w 0x27de03f898d0c8a 0x27e6237884b08d9 0x27a4fdc4530e2d 0x44c14048a39146))) (q (q (w 0x27ec38c49fd850a 0x11b2322c64513f7 0x17124ffc46f0596 0xe042df4a018432) (w 0xcdc29882911407 0x27dc49a86448a63 0x27de28587168c8b 0x1eda502c0b30e75)) (q (w 0x118a503c5d70bca 0xa3c22248e391c6 0x1a7436844438886 0x1b461ac83a4888b) (w 0x1552504c82b0751 0x109c2e14a0b870a 0x168407085a4941b 0xeac16283a4941f)))) (q (q (q (w 0x17b62f6809e9423 0x237a509c3810b11 0xf544044a1583b6 0x285e2f285df0fda) (w 0x118a50cc5611069 0x23bc3804a1b9076 0x287e2e883f5143b 0x5841fb86870355)) (q (w 0x1962343c263068a 0xe92510c2d905ba 0x46c2df4a2387aa 0xba61748400944b) (w 0x9d2513c11b014d 0x1612514c5d90466 0x9d2515c1930aa2 0x11aa45fc5df117e))) (q (q (w 0x17fc3424a2d8676 0x139c26745ff87ea 0xd1c19f86588d0b 0xf9c1f08290945f) (w 0x26c61ef89b09463 0x85a4f4c33713d1 0x1662519c193033a 0x20be25283c7105e)) (q (w 0xfe251ac2a90755 0x224c2314a378812 0x111434d4a3987ee 0x1a6e0b88556888b) (w 0x28ee253832f0a4d 0x28f62af81570ab1 0x149a51fc1f5014d 0xc9c2334a418656)))))) (q (q (q (q (q (w 0x29161e384629487 0x19fa523c2510501 0x1742383c5d10e0e 0x107450d4a498e02) (w 0x2ec0f381b89497 0x293e2048a1a949b 0x1bd637a86f70e01 0x1c062d886f78ba2)) (q (w 0x29a331c6630511 0x1bcc2d94a5183c2 0x1bf441c845e94a7 0x19fe34e867e8dfb) (w 0x1bd62e886f50b6d 0x83441cc5fd0e11 0x195c31b4a558ba2 0x17440d587090c6f))) (q (q (w 0x296602b81cb14af 0x286a52dc22b0de9 0x8ac1044a5d8132 0x29860de828494bf) (w 0x1b2531c0e10509 0xeb41d24a658022 0x29a6195852a94cf 0x11aa535c3d5137d)) (q (w 0x21ac0db4a6d87aa 0xc1c181846a94df 0x213e42785d094e3 0x122a539c1e9014d) (w 0x7840da4a75894a 0x29e60c680a694ef 0x29ee2bb816b0aad 0x168253ec20f02ed)))) (q (q (q (w 0x15cc2df4a7f86f6 0x2a0e06f84c49503 0x2a1617184250801 0x16d206cc0d90989) (w 0x19841444a878abe 0x2a2623985548cc3 0x15542ae81930b11 0x2a36084865c9517)) (q (w 0x1742547c6df0ad9 0xcfc51046fd8dfa 0x26141444347868e 0x2a461f185a4930b) (w 0x1742346c69d0d19 0xa3c19d48399072 0x1d8e13187629527 0xe92215c42b0b7d))) (q (q (w 0x24c4a34a95879a 0x20e641c8208928f 0x15e454bc4310b7d 0x2a6e0a780a69533) (w 0x2a7609c83210a59 0x28762e88a1d07ed 0x2a7e237837f08e1 0x16fa550c0e104fd)) (q (w 0xa641874aa3915a 0x205e14c8816954b 0x28b2553c2a90741 0x2a42464a2d86f2) (w 0x2aae0e282789553 0x248a556c1e50b49 0x9a44c84923807a 0x277e1c289de9323))))) (q (q (q (q (w 0x20c250bc5e3142d 0x112451b48318bb6 0x21be2ed886e946f 0x219a434c25d10d1) (w 0x9f4484486784be 0x26be0eb89ae9213 0x238a298c4690a61 0x112452748e38bca)) (q (w 0x28e62248a38949f 0x20ba48ac5d91229 0x177c431482f8bba 0x17be2f7800090c7) (w 0x22f8c5f10001 0x183404f40018bd6 0x1836307809e8bd7 0x27a307c611013d))) (q (q (w 0x185404f46118c26 0x184e32d8288813f 0xb02144c65f0511 0x1c242e842c18cd2) (w 0x174638285d08c2b 0x1812300c69d0c01 0x195c30346058d3a 0x195e37786a08c0f)) (q (w 0x186232dc6ef0cc9 0x1bbc30d46198dde 0x637880008c37 0x184a306c6f10c19) (w 0x1b8c30746138de2 0x197e36286a28c1f 0xa22308c6c50c21 0x1a4433a42898d8a)))) (q (q (q (w 0x17be34885ee8ccb 0x17c2330c6910cc1 0xdec51545f18c92 0x14e618185388c93) (w 0x242a334c5d910d1 0x994496467584fa 0x14c619c85308d23 0x1a1a34ec5d7149d)) (q (w 0x6744f34687889e 0x1a8e2bb80a68d43 0x6ea362c2db1549 0x87c13a46e3802e) (w 0x12ac25688a28ddf 0x1c1600189ce8de3 0x14aa384c8330c95 0x17e42954869909e))) (q (q (w 0x24b60a880a69217 0x19b418a49e7829e 0x282e1bc8a0a8cdb 0x28ae2ab837b0ab9) (w 0x17ca4e3c9c7152d 0x226c1fc4a4f8462 0x2a5e11584130b6e 0x2922552c0c10009)) (q (w 0xcf45444aaf91de 0x2ac6021835e9513 0x9da559c5f10d4d 0x1c2413c490b9216) (w 0x9e44148598956b 0x2ade19e85589053 0xc0414ab982ae 0x27c60ab89f09577)))))))) (q (q (q (q (q (q (q (w 0x1bd206bc0d70045 0x5cc0db46f589ce 0x554051825a957b 0x211e0ab8846957f) (w 0x12434c4e710d1 0x2b0603f83ab055a 0xeaa561c2fb0801 0xab41d54ac586b6)) (q (w 0x4e410c8282958f 0xd2e1a58a209593 0xfda355c8d30d55 0x1bcc2da489b9136) (w 0x2b360de82809597 0x17fe27382db0bfd 0x9d251fc1ef147d 0x4e45304acf8e12))) (q (q (w 0x8ac44d85b494c3 0x297c2a083f69137 0x21e41404ad18b6a 0x288256ac8af15a7) (w 0x151256bc29b052a 0x198435a4ad98abe 0x1b0633086c08d6b 0x1acc2594adb89e6)) (q (w 0x1af433e44b38c1a 0xa6423a8399099e 0x11ba33ec34505b6 0x104c44d46b38642) (w 0x2b7612480a69137 0x2b7e27884ef1145 0x163414281390a59 0x44c0aa4ae1837a)))) (q (q (q (w 0x1662571c2850502 0x164c36386e515c2 0x8641404ae18dca 0x2b9e11e828295cb) (w 0x213c2934ae9829e 0x29fe29a8a7e95d7 0xe92576c57d0b7d 0x104c5684aef867a)) (q (w 0x2bc60f0815495a3 0x132382c0430e09 0xeaa579c0910076 0x3740aa4af58526) (w 0x78c14082850226 0x641d54af7921a 0x2bee04b88e295f3 0x1bf250fc2db143d))) (q (q (w 0x10f41484afd8656 0x236c1424aff8876 0x2c062f986c291b7 0x25cc501c37f1405) (w 0x2c1604c82749607 0xe82583c4e70b61 0x13ca584c293067a 0xcf41fb44f38d7e)) (q (w 0xa6e14d83149617 0x2c362cc81890add 0x2c3e2bc83530aa9 0x155a586cb0d0b25) (w 0xbbc1874b118af6 0xdc1a74b1385e6 0x29a58ac399073a 0x22bc0534b1781a6))))) (q (q (q (q (w 0x151401c834c9633 0xbe454640398a8e 0xd3625285270a5a 0x133a546c2930751) (w 0x1ada58dc2f905de 0x22142314b1d8be6 0x2c865058a8a963f 0x6ea583c561160d)) (q (w 0x64c0534b238182 0x2bee10f8afa964b 0xa42593c2ad0751 0x192c13c4b29854e) (w 0xd8602083609657 0x6da596c28f150a 0x27a42374b2f807e 0x230e46185589663))) (q (q (w 0x2cce0a381d50cd1 0x1c2611087091101 0x3f259ac2990731 0x13bc2934b37821a) (w 0x11b2192c3251673 0xea259dcb31079a 0xcf42a442a5854a 0xba259fc157167b)) (q (w 0x5c40da4b4186c2 0x2d1612280a69687 0x2d1e41a896504e9 0x198a5a4c2431689) (w 0xa9c1d44b4b8832 0x17ee2fd8858969b 0x9fa5a7c6b50969 0x13fc2df4b5183ca)))) (q (q (q (w 0x6e40c6817c96a7 0x2d5e0608b558376 0x6f45acc3ad0b49 0xf641e7829096b7) (w 0xfac1f1829096bb 0x2d860fb828496bf 0x20661bf83011031 0xa021b0c3610801)) (q (w 0x88413a4b6383ee 0x2d9e0de863096cb 0x2da62bf81df0b45 0x2dae27e82450b89) (w 0x13ec2e2821309c5 0xb344db4b6d85c6 0x186c07a4b6f851a 0x1b642a240f58bd6))) (q (q (w 0x5bc0dd461b8e06 0x2dce12a85c496e3 0x7a42d34b7589fa 0x2de62bf80a696ef) (w 0x2dee26280a30b0d 0x29a5bec2d709c5 0xd041a54b7f84aa 0xd2e0b480a68683)) (q (w 0x2e0614a80591441 0x1c1c59ac3451669 0x2e0e50780a68e0f 0x10025c2c8d11501) (w 0x2a0217fc30705fe 0x93456e4b87885a 0x2e2e08a80909713 0x2e361ac82ff16b9)))))) (q (q (q (q (q (w 0x15625c7c1eb0b49 0x2e1a5c8c57702da 0x17025c3cb5d171a 0x13fc5404b8d8a02) (w 0xd5e1ab88d10522 0x2ac62aa8ab10aad 0x6da5c9c23d04fd 0x8ac5684b9582e2)) (q (w 0x210c1bb836095a3 0xb8617083609087 0x2e5e146857d137d 0x15142a581830ae1) (w 0x2e6e27e85c09733 0x16e45cec2cd0b41 0x234457682908b73 0x2e7e06e807295db))) (q (q (w 0xe6c1cc800d0541 0xa4427d89728543 0x20b641684629743 0x184c0078667053d) (w 0x93c445400f891a 0x2e8e14684409117 0x2e960a281470be5 0x2e9e25680af0919)) (q (w 0x2a3a5d4c1e50501 0x1a341fc4a8f8cc2 0xdc45474bab90b2 0xd6c1d24a8f8316) (w 0xd4c2ba8554975b 0x16dc54785b0975f 0xa2c14783ec951f 0x2ece0ce82809763)))) (q (q (q (w 0x13525dac6610dbd 0xddc1b14bb781e6 0x2eee0208a349773 0x2ef614784ff12e5) (w 0x30a5dfc0f31299 0xc0c4e240c381a6 0x14124e2c5c30b7e 0x149413c4bc1851e)) (q (w 0x209c32584670b32 0x216438188331106 0x2f0e222852c8a4b 0xe625e2c3450735) (w 0x158445f4bc7868a 0x225644a820a917f 0x16925d0c8ad1741 0xe141484bc98afe))) (q (q (w 0x16fc40c85a09797 0x2f3e1f288ac979b 0x170a5e8c47108de 0x15ec2e04bd38af6) (w 0x2f5e2fe820a97ab 0x26c2343c0570d0d 0x7d42d34bd98662 0x2f7608b85c097b7)) (q (w 0x2f7e14280df15c5 0x29a5f0c13904fd 0xe042c34be38476 0x5525f3c5a317cb) (w 0x5925f4c0a3014a 0x15142a38343034a 0x17ac353862908ee 0x16d20b2cadf0be6))))) (q (q (q (q (w 0x6962e685610bd2 0xd0e2b5856915bd 0x8ac25884af02c9 0x164c4188237046a) (w 0x16d458385b10b2e 0x1a4c37f85cd0ac2 0x1a5c413869511a6 0x1cc06e8ae282cb)) (q (w 0x16c611e8a3e846b 0xea22f4c8d50b29 0xdcc0c342ab8556 0x224066810705ee) (w 0xf5c1d4408b8116 0x61e0eb878a820f 0x16da17bc2330f19 0x12c456f43738456))) (q (q (w 0xef44514629895e 0x73c117827497d7 0x9d40c485b497db 0x4fc2f54bef845e) (w 0x10cc1484bf18276 0xbd427b4bf3886e 0x2fde2058afa97eb 0x2fe609d813f013d)) (q (w 0x1d1a5fdc4310b89 0xbde21b843505ee 0x30e00b812f0185 0x1552097c40b1471) (w 0xd7a5fec38106ee 0x63c2e14bff86ee 0x2f1c1a288f29803 0x210e172884291e7)))) (q (q (q (w 0x10024d1c37f1345 0x19b459a4c038082 0x5b410b466d8532 0x2c365da8b0c980b) (w 0xa02603c1f30509 0x302e1248c0983da 0x20a2606c2490501 0x1712414c143094a)) (q (w 0x15dc2ab4c0f822e 0x641d44c1182da 0x2a2654486849827 0x85a5f1c23d17c5) (w 0xf7439c4c15807e 0x1c5260bc1c511aa 0x2dec4df4c1984ee 0x1a143f949b7936e))) (q (q (w 0x172c0e288c096f7 0xea2460c21f0b9e 0x64c0bb4c1b9772 0x29a60ec55d0aaa) (w 0x13b42d94c1f8222 0x308e1ac855c9843 0xd642aa81930ab9 0x30940bb855c984b)) (q (w 0x2fc0dc4c2786b2 0x2ace559847a9853 0x1e0a615c0ef0fd5 0x30ac3cb4c17982e) (w 0x30b623984d49857 0x24d2617c63d040d 0x1c5c4268c3180fe 0x1baa426c71d089a))))))) (q (q (q (q (q (q (w 0x2d5406280a301aa 0x170418384408dd7 0x155c1088c338b86 0x30de0b08548986b) (w 0x49261cc9530a91 0x5840d44c3b8c4e 0x2aae0a18aaa987b 0xea261fc14f1725)) (q (w 0x266a620c2d1058e 0x266e1d583a50032 0x310e375801716a9 0x2a32617cc2f0255) (w 0x15842ca4c45875a 0x31264898712988f 0xe32625c1290e1d 0x1b54103438d82c2))) (q (q (w 0x313631385fd024a 0x1fa24a0c9410b65 0x8941034c4f8166 0x22ea112c26302b2) (w 0x314623684710866 0x11ba629c5030b89 0x5844604c5597b2 0x315e27385b29183)) (q (w 0x1a6a62cc4750a8d 0x13f40534c5b8ae6 0x63c53e84e298bb 0x13ec2df85c105fa) (w 0xff410885c294fb 0xb4455885a310e6 0x10c53e829116ba 0x2ff42b985570aaa)))) (q (q (q (w 0x13f412285c094fb 0x283c439818d014e 0x15540218a7d0b4a 0x20f253ec5730aae) (w 0x1d2c503832b012a 0xc4a62fc7ab0e62 0xcac38b4c618532 0x4aa503ca070a5a)) (q (w 0x1d943bd46238c46 0x313c3c147618ec2 0x281e503871c8ecb 0x2ac2627c2670e21) (w 0x8cc3a94c638102 0x1ec462f89a898cb 0x317e20483f69353 0x2cc3ee87e90ffa))) (q (q (w 0x1b1c31388910252 0x317c3c646d38da6 0x1b4c44887810f06 0x281c39146d38d8e) (w 0x1dc4d489910da6 0xf541ee8761075a 0x2ff419e8a7d1562 0x155402180a302ee)) (q (w 0x128c040870f0aae 0x5dc108827f0a22 0x37c2ab80430146 0xb44289859f098a) (w 0xf5463146d38aaa 0x5dc36989a9909a 0x10c16884c50146 0x1b4e5fe85570aaa))))) (q (q (q (q (w 0x21ca4d4cbfd1351 0x10c36985a30102 0x1c3a503c5550aae 0x99c38749819302) (w 0x1dc3af4c5f9302 0x117c4a884090816 0x1c0a4a8c5e10656 0x1dc440582670bae)) (q (w 0x17543814c6792a2 0x1fb43b587f304ce 0x178413387028ed7 0x1dac63387c30ece) (w 0x317c31a86331106 0x22441fb4767875a 0x1dae20489510d26 0x1e043c487830f1a))) (q (q (w 0x1ff24a8c8730efa 0x1f743f487f70ed6 0x144c4a887670f7e 0x281c55883d50a22) (w 0x168c0de88731352 0xcf40ab8a7d0da6 0xeb42ab85550086 0x1b4e283850f17fa)) (q (w 0x26fa3b3c5e31015 0x1684283850f1882 0x1784520476b8da6 0xa343b58c6292a3) (w 0x21cc283850f137e 0x155402186d30b4a 0x25fc30a46d38aae 0x1d8a4bfc2210ed7)))) (q (q (q (w 0x78c388476384ce 0x26a413187129353 0x1b6e44186da9353 0x29a503c51905d1) (w 0x29060f981ed15ce 0x26a2573c23d014d 0x7b446c49a99482 0x1c3a46cc9a903e6)) (q (w 0x78c46c89a9989e 0xff41bc836291b3 0x17041c285849483 0x25564aa8594989f) (w 0x317e2e689410b29 0x317a46cc8d90e29 0x21aa62fc4e7094a 0x165a631c5571456))) (q (q (w 0xbc062482d905a 0x21743c74c67802e 0x1eb414c87a690bb 0x226e1a2889a98d3) (w 0x2daa635c195042d 0x2dae12284fd189e 0xd7a627c2451261 0x260c2c24c6d86f2)) (q (w 0x31be01f81ba9307 0x2364638c2610e1d 0xa6184802898e7 0x160a635c18d18d5) (w 0x102c3af45839306 0x1f438949838812 0x2364015800504ba 0x31d6563899a91b3)))))) (q (q (q (q (q (w 0x1246cc8d918e5 0x31ce03e82150dc6 0x1c4a63bc3590105 0x29a63cc70f04ca) (w 0x2fc0184c7b83b6 0x28d46334c7d9336 0x1cbc04a8748946b 0x35451a8c7c98cf)) (q (w 0x14020803f0376 0x4be2e6812e81ab 0x28d63ae83c70e55 0x31f63f283c70e6d) (w 0x131a42ec86110b9 0x93405348619882 0x31e2640c28318ff 0x155206ac0d50056))) (q (q (w 0x1c4263cc3a50b3a 0x354389826384c6 0x1e5c205874881ab 0x17cc35384789907) (w 0xc3e16d830e990b 0x10dc23783050121 0x32261ad899c990f 0x354645c07d12d1)) (q (w 0x323e05e81ba991b 0x3234638cc710e29 0x6460d8c749923 0x2040028c1b805a) (w 0x325613087149927 0x152264bc0190009 0x7bc05346ff8dfe 0x32440f289a89933)))) (q (q (q (w 0x78463d4c9b991a 0x304270847e993b 0x5c4463821718c6 0x1d4420e87e6993f) (w 0x1bc43fe49839306 0x328e2b088009943 0x329639485610e49 0x329e2e785cd1059)) (q (w 0x5540cc85330b81 0xd8c463892f03fe 0x2041d583a906ee 0x36c03e8019002e) (w 0x23641208283000a 0x1f464d8c91191a 0x327c5dc4ca981aa 0x31ac4cf83ab0752))) (q (q (w 0x1f464d8c9111b2 0x35404080191952 0x55428380fc9937 0x326c14180db021a) (w 0x11fa648cc91191a 0x26a264dc5070a12 0x5c64882110376 0x111a646c0d5191a)) (q (w 0x327e2368c9193e6 0x2392654cbfd1515 0x251206ac0d5191a 0x15cc2e04c8d81b6) (w 0x32b623a87849957 0x74039838300d5 0x32be11d82808707 0x85a658c3070a09))))) (q (q (q (q (w 0x3740354cb38486 0x1f44b489a8996b 0x32de1d684709353 0x1c5255bc55f156d) (w 0xa342234cb984be 0x260c4954cbb8516 0x32f665d89fe9257 0x170a65fc1f50509)) (q (w 0x11b2658c5c11962 0x330e2018cc1875a 0xc0445688d10881 0x362662c38515fe) (w 0x331e2d185a505a2 0xe0414680d90b4d 0x11c206cccc70b0e 0xcac23245878642))) (q (q (w 0x332e25285289993 0x90413f4ccd8286 0x334625f853c999f 0x33162e08cc50b89) (w 0x334e29e8509098d 0x333a66ac0db0a79 0x27a42354cd783ea 0x336e16d83f899b3)) (q (w 0xd8c1d480030561 0x17542738aea99bb 0x337e12985c295d7 0x384670c2d10991) (w 0x3bc2684ce38b3e 0x339e312812899cb 0x2042674c4bb0521 0x23de47b87f30bba)))) (q (q (q (w 0x33ae57f82550b91 0x2642f281c51569 0x11d441f85d099db 0x2eae1328baa907f) (w 0x33be3d083bb0e5d 0x33c65c488cd014d 0x169a33ac6750501 0xeec39c4cf383ca)) (q (w 0xedc3f84cf5876a 0x1cd267bccf50e86 0xa1267cc7cd078e 0x2f2a67dc14b03c2) (w 0x11c44f9846d059a 0x33f62d28bcb8b4e 0x1f5a549c28d1525 0x201267bccf719f2))) (q (q (w 0xedc3dc4cff85b6 0x64c0da4d018e66 0x341636385269a07 0x123243fc87f0b65) (w 0xedc39e46ab8d56 0x11fc2ae4d078fd6 0x524127827e9a13 0x3436190846a9a17)) (q (w 0x2222687c2cf0045 0x2bea688c28b1462 0xa545a74afb84ba 0x1e24195877c969f) (w 0x11bc1e688ba9a27 0x345e4d584709a2b 0x268a68cc9e902a9 0xa3c1f74d1b87a6))))))))) (q (q (q (q (q (q (q (q (w 0x45c29c4d1d8516 0x1916322884c8a73 0x33e2520c0411481 0x15e42154cf599ea) (w 0x26862ea89a08857 0x264a37dc5d30df5 0x113c5e24cf98baa 0x1b1622886c4978b)) (q (w 0x2fb259ac4511669 0x9a460b4bed8ba6 0x33262f08cc8982f 0x33325b5c0a516d5) (w 0x17945824ccd8bb6 0x2d5e0018b56960b 0x2fda383c4510e0d 0x97c5554bf784ba))) (q (q (w 0x230604988c09557 0x281a1c1c0a30705 0xa645a74a078a26 0x21062ed8840969f) (w 0xa6a50cc5d31431 0x178457e429b88a6 0x223e2ec888e95fb 0x2fba336c4510cd9)) (q (w 0x9743844bef8bb2 0x97612e897e8e13 0x20a24bfc25f19d9 0x179452e482984c2) (w 0x2b862ed8ae094bb 0x28ea626c2651899 0x17541924a3b8bc2 0x2f1e2278bc6864b)))) (q (q (q (w 0x2c1a664c44d1991 0x10b45b64b078bb6 0x2fde2248bf696db 0xe0a555c5e31555) (w 0x113457e43838006 0x287e2288a1e95fb 0x1c22479c44f11e5 0x176412e47098bb2)) (q (w 0x19f6229867c84bb 0xd32414c5e31051 0x87c410434d8bb6 0x90411d858899db) (w 0x2e4e4978b929a3f 0x2d524caca2b1329 0x8cc4474d21817a 0x4be1a2812e9a47))) (q (q (w 0x1232692c10b1145 0x14343874d2788ea 0x34ae0ed827e9a53 0x123a54bc2db152d) (w 0xbec1734d2d8532 0x19b616d866c9a5f 0x3272698c18f036d 0x34ce1428283049a)) (q (w 0x34d60be80030189 0x34de3e482990ff9 0x29ca69cc2b10751 0x2fc6634a7383be) (w 0x25a269dc1b9017f 0x1aca131c26318de 0x12944084d3d8806 0x4dc1314d3f8ffa))))) (q (q (q (q (w 0x11bc4d3847084c7 0x102c38d4d4193ea 0x3516252871e9a87 0x28b6146828f1459) (w 0x98e13282630e1d 0x6e2132cb1d0969 0x303405344b581a6 0x6e405e80049a8f)) (q (w 0x352e11586fa9a93 0x35363fc84a51019 0x353e3fa84a51005 0x168a6a8ca150f59) (w 0x2f143e64bb39766 0xfea6a9c7ef0fb6 0x156c3924d5585b6 0x16d41a185b69aaf))) (q (q (w 0x1f542b087d89ab3 0x357616d84d49ab7 0xe926afc0d5036d 0x98c3894d6186f6) (w 0x29407e89249ac7 0x25ee0a8897a9acb 0x17126b3c17118c5 0x160c5c64d698a02)) (q (w 0x10746534b8d8a02 0x10dc4d54ca7878e 0x11d435585b29ad7 0x14b2355c5cd09ce) (w 0x8dc04f4d3d9a7a 0x35b611e8c9c846f 0x201a6b7c2850506 0x1f926b8c80b0ac2)))) (q (q (q (w 0x9fa6b9c75d0826 0x4b611d8925025a 0x12942a389390a51 0x3d2492c5cd08ea) (w 0x184432341018202 0x24e61c289b68c8f 0x15526bac4a50b29 0x2ec0d94d7786b2)) (q (w 0x2a1e54385a49af3 0x85a36bc6d71341 0x43464e4d7b82e2 0x2ec1a581b69afb) (w 0x36065d286629aff 0x25526c1c5830b81 0x17cc5a549558b9a 0x173c2e68a449697))) (q (q (w 0x192452085c2948b 0xeac16289a69b0b 0x35ec5b549a7874a 0x16125b5c23d01f2) (w 0x2f066588d831782 0x361e2be837f0b49 0x169a6c4c0170371 0x126c5c2cd0596)) (q (w 0x12943554d8d9b12 0x45c6c146ab8ac2 0x1bdc37d4d8f9782 0x2adc2da4d918ba6) (w 0x1a343798ab787ee 0x33ca6c9c8591066 0x20cc5654be797ce 0x168c5f285a69597)))))) (q (q (q (q (q (w 0xa125f2c1f5097a 0x15c37c4b9f973e 0x168a37cc1cb0776 0x5840d54cf383ea) (w 0x21fe43f85469b2b 0x32662d18cf31931 0x33ce42c86710629 0x15626cbc1fb0b49)) (q (w 0x28942e14d998082 0x1efc059877c944b 0x36760a8827e9b37 0x1c7a6cfc0ef0e25) (w 0x368e3888da18166 0x9fc2e085370b45 0x9fc0a78d9d16f2 0x15cc2d145379116))) (q (q (w 0x1e54336879296f3 0x19b63cd879f0f32 0x12da6cec0ef0e41 0xb6c3ed46b58d6a) (w 0x54465f4da58f7a 0x85a29bc5371b4f 0x28fc29b4da98482 0x36ae12085c08a6f)) (q (w 0x1e1a29bc9070a6d 0x17ea6d6c77901de 0x2543854daf8bba 0x36ce2ee883c9b63) (w 0xa0261ec2631879 0x18941884db58496 0x30ec30a4625824e 0x1e2c05987fa9877)))) (q (q (q (w 0xb0c16588b09b6f 0x98c2ea85d09b73 0x20e613188389b77 0x27c26dec0b30e1d) (w 0x1654433848d0abe 0x27c641386330d5a 0x35ea6dfc16d1621 0xe044354dc181f2)) (q (w 0x37160a182769b87 0x6d20afc15f035d 0x12f45ed4dc783ca 0x30de1a28c369b93) (w 0x2d6267ec3e919f9 0xb6c3fa4b598abe 0x372e18983110532 0x37364c788150f61))) (q (q (w 0x1e1c6e7c0b30fe9 0x9ca6e8c12910be 0x20223b3c6690ece 0x33926e9c5e30bbe) (w 0x71c55a4dd589ce 0x2db428980fa956b 0x5c42ac4b6d89c6 0x37661c083f09baf)) (q (w 0xfe2100c0a50401 0x10543304895912a 0x37760eb8b049bb7 0x293a6efc4590b69) (w 0xcb459c4a4f845e 0x37865d286e09673 0x378e20c84150cc5 0x6260c48de10ad9))))) (q (q (q (q (w 0x376a521c3c31485 0x15ac6424ddb8832 0x3441324de18ac2 0x2e00580b684cb) (w 0x2de0e481c10be5 0x9407a4de589e2 0x14a42c685b281eb 0x1294059848c8b1b)) (q (w 0xbe617c865c9bcf 0x151a32ec6bd09a1 0x2dc400246db8db6 0x1400b88c696e3) (w 0x37ae1f485a49bd3 0x36ea279c60f09e5 0x18526f6c4e70cba 0x1bc42464bd797ae))) (q (q (w 0x1574515835e9bdf 0x16dc26683f89457 0x234c4778ab6899b 0x37c66ed809e956f) (w 0xb86147842505c1 0x37ce2bb81ef0b49 0xb4a6fac3311461 0x66c037806b0026)) (q (w 0x23bc5854013832a 0x37e613188329bef 0x28c26fdc3eb15fd 0x102c1fb4dfd8606) (w 0x15c61b585709bff 0x2cf230cc6190bd5 0xf7c2364b3d8abe 0x33dc41a4e019662)))) (q (q (q (w 0x98c4ba4e03909a 0x38162b985c292eb 0x381e131840b0bf5 0x123424882b9096d) (w 0x382e0a186689c13 0x37aa706c4eb0de1 0x2ac0d44bcb9796 0x10944d84deb8392)) (q (w 0x384623d848c9c1f 0x3b405880ab13b9 0x7bc1404e1381ce 0x2e2470bc0a71c2b) (w 0x98c077876a9c33 0x386e0a083428ed7 0x11c270ec9b11111 0x10dc4d84e1f9362))) (q (q (w 0x152a710c46f08e2 0x11dc2b8c5470ae2 0x17ac2f986570dc2 0x388e23e8a7c88ef) (w 0x5da712c0e70249 0x15e42e14e278086 0x11b46fe8b029c53 0x11b26fec42708de)) (q (w 0x16742364e2b915a 0x143c24184a09c5b 0x38c66ed8bf89c5f 0xf2e30986830795) (w 0x82a309c0ef040d 0x11d46f6420b84c6 0x331c0c980d88d07 0x6640ca85c081b3))))))) (q (q (q (q (q (q (w 0x37b623a854a998f 0x2a0a719c3c30699 0x2a0e30b8b7905a2 0x15fc26282d10b49) (w 0x5ac5884b6996d2 0x16641b8856e9c6b 0x2c0427b4e378b2a 0x13de17884f69603)) (q (w 0x11d452486bb09a9 0x17cc35b8e089c73 0x38f614b848a9c77 0x25da71fc1430e11) (w 0x2e40dc497785b6 0x11bc70784709c83 0x28c00981b29c1f 0x7940db4013831e))) (q (q (w 0x1d6c2b0875e9c87 0x391e0e387469c8b 0x1f92724c3450dd1 0x1c7a725c8110812) (w 0x102438d4dbd9b7a 0xecc1d788a29c9b 0x8e632382389c9f 0x59e330862d02cd)) (q (w 0x257a316c2330e99 0x8cc38646478532 0x1c5c66487229ca3 0x39561da87269ca7) (w 0x10743944e5788c6 0x396e72b8e598e1a 0x397638b832b0e45 0x1fb272fc8df0e1d)))) (q (q (q (w 0xb441f74e618baa 0x398e2d285a306fe 0x1c44732c1c50e15 0x2b2e2048aca9ccf) (w 0x61e41b81870e59 0x265e41b89970e61 0x1c2a734c0570e15 0x50c4104e6b876e)) (q (w 0x15fc0f885a49cdb 0x39c62b98ab09cdf 0x14b25c1c5731705 0x179438a484f909e) (w 0x13fc2e24e738e3a 0x232273acaff0522 0x71c39348c98166 0x1c8c27c87209cef))) (q (q (w 0x2cc14c883e9cf3 0x39f607e82169cf7 0x1c326b4c2451ad1 0x1c6c41d8e570816) (w 0x395e0e387109077 0x3a0613a8e7f8e4e 0x3062534c14314d1 0x332260cc69f0caa)) (q (w 0x3322222ca69088a 0x28da5e1c32b1786 0x39343944a3785b6 0x1d64119880a9c9b) (w 0x332444288549d07 0x106c20b8662910b 0x106e0de85a6882f 0x339e0598ce718c1))))) (q (q (q (q (w 0x118a742c2210e51 0x55c41c4e879c9a 0x3a2e10f870c9d13 0x2a4746c1bd0371) (w 0xfe2747c12904f2 0x29242fd88ef05da 0x21547414e91880e 0x293c6f14e9384ea)) (q (w 0x3a5e11987289d2b 0x3a663ae82331021 0x1aa08fc219023d 0x25744014e9b8092) (w 0x13f412a8caa92bb 0x177c0a18ab49d3b 0x3a86314852c9d3f 0x20e2736c5e31cd9))) (q (q (w 0x25c3864ea382c2 0x2a9603e8aa49d4b 0x3a9e0f885770b49 0x1662696c0b31a59) (w 0x3aa62f281c7076a 0xe1e1bf838700d9 0x1f0a755c2990921 0x1d72756c7c109ce)) (q (w 0x71c3e34e479c8e 0x12f42d14eaf8efa 0x9844754eb183f2 0x3ace0778d5c91d7) (w 0x33b275ac0970e99 0x1c92676c5e5012e 0x10c4394eb796f2 0x168a75cc5550aae)))) (q (q (q (w 0x102c3a54ebb8aee 0x3afe0598d269d7b 0x3b06120892d1781 0x17ba761c24f1719) (w 0x14dc4014ec580b6 0xa0a763c8050ffe 0x3b2e4c48ec99536 0x1e643ce8d750f41)) (q (w 0x3b3e2528d2c9d9b 0x200a768c4bd1115 0x279a769c7a101de 0x36743894ed58af6) (w 0x2941258cb09daf 0x3b6e0ce85569db3 0x200c40886910eb9 0x292c38646918f42))) (q (q (w 0x175c4054edd8e52 0x3bc3ff4edf8bc2 0x24b446d4ee18f3a 0x3b8e1258c0891b7) (w 0x3bc6174ee5814e 0x3b9e6058c7e985f 0x24b2774cae9014d 0x1ec2775c285049a)) (q (w 0x1fda776c73f0132 0xf1c3d04eef8532 0x209641284629de3 0x36d2779c1df1791) (w 0x7841404db583b6 0x350e6a1870c9deb 0x3bde77a82410e25 0x20426d8cdb10e19)))))) (q (q (q (q (q (w 0x1cba77cc745078e 0x10743ae4ef19de2 0x1d3420e87c89df7 0x202c20e87589dfb) (w 0x1d141db87d89dff 0x3bee77d88109e03 0x34c06f8b4317cd 0x31fa781c1e10146)) (q (w 0x3b22782c281181a 0x3c140ed8ec99712 0x221e0f088869e0b 0x1d32783c3b70e75) (w 0x1bf2784c733012a 0x115467b8e5d1c9a 0x1cfc04a87589e17 0x3c3e5f182809e1b))) (q (q (w 0x1f9c3f081650fc5 0x16d20b2c7e50ea2 0x356e3ec87d71ab6 0x185c5fe84c307dd) (w 0xdd458643ef96f2 0x210419782f3104e 0x36cc50d8703094a 0x3b0e0528ec28987)) (q (w 0x3c465ca8c9b1acd 0x2672789c23d1b81 0x3c560dc83ab0036 0xe9224fc49f0755) (w 0x20f2435c86b0702 0x39344124f178656 0x3c6e1e387269e33 0x7946b3849b08fd)))) (q (q (q (w 0x3c760b881b7118e 0x3c7e4058a19100d 0x391672288310ea9 0x3c863d180ef1009) (w 0x200c4ae86831011 0x1e84408880d0ff6 0x2d5400d86ea8d07 0x1bae1d283a90e0a)) (q (w 0x30fe0db8c3f0695 0x20c278fcf1f1011 0x1c9c38f8723194a 0x3c9641986e51e47) (w 0x3312793c2a90751 0x14040a7853d10e2 0x326c71a80a7049e 0x2186284853710c2))) (q (q (w 0x25b249fc833127d 0x125c0dc496d8496 0x2c3c1f9449796f2 0xe941d582c50932) (w 0x2f765ee8cb09e53 0xfca5cdc24f1735 0x3cae1d283ab058a 0xba2796c4a5127d)) (q (w 0x17142c2850306f6 0x25b40be45038b86 0x13f42c18b9a92db 0x320c3ca4583849e) (w 0x25ac6b085849e5f 0x29c0f08b949ac3 0x146c78984e11c6a 0xd2a798c2411af6))))) (q (q (q (q (w 0x333c0db81b901a6 0x20cc2d68d049e67 0xcac252884115fa 0x370423f8d669a0b) (w 0x1c4c0ab876a9e6b 0x3ce60da8f378e42 0x14aa79dc11702a9 0xed438c4ea19d42)) (q (w 0x2fa40ce8b509e7b 0x12d625a828496a3 0x396c38c4f3f95c6 0x28ea7a0c8330d26) (w 0x18e4308828909e2 0x24fc2b4856b03b2 0x129459c86e51062 0x213a0ecc8330d8e))) (q (q (w 0x34d40dc4639894a 0x34c79c484f836e 0x316251dc2850432 0x34d640387ff1ae2) (w 0x315a651c4e71945 0x1ff43fc87f50ac2 0x139c3804c578fee 0x8f478180a69e73)) (q (w 0x3cf47924f038476 0x3bac1404f3d8b16 0x36240624eeb981a 0x14240908f438372) (w 0x3d1405089589e8b 0x256677581b702d6 0x30341428151109d 0xeb46b18edc9dd7)))) (q (q (q (w 0x256c4278193155a 0x256e0908eeb036e 0x3d1677c841d1469 0x1a4c6d88edd104a) (w 0x1b6c5224f479066 0x1e8423a841d0ac2 0x1e6c3cc87490f3e 0x3d1c131872f0f46)) (q (w 0x36c40db815712b6 0x141c4ac81211dd6 0xedc3e946db8a12 0x33e43f049598e7e) (w 0x291668387d092b7 0x3cfa683cd631e15 0x1e4a36dc1210db6 0x3d1a775c72f076e))) (q (q (w 0x48428d4f0b9ac6 0x1cac1db874e9e93 0x3d360908f3e9e97 0x2d465f38b510b45) (w 0x6e255ecabd1b19 0x21027a7c0050182 0x1d46c64f518ac2 0x36365978d8c9ea7)) (q (w 0xa041428013113d 0x83236dc6db1ea6 0x18542fe87131b3a 0x6ec0ab85071ac6) (w 0x78c683889d002e 0x227403c802d03ca 0x2e2c141489f8db6 0xa2c21f80a7049a)))))))) (q (q (q (q (q (q (q (w 0x2be41a983f3009a 0x76c22a889f0752 0x1d40f081e503c6 0x1b6c44e801900f2) (w 0x1a4c6b1883287e7 0x1d3244fc463087f 0x2e2e3a8875712ee 0x11fc6bb835910d5)) (q (w 0x794785486b8a0e 0xfce36d81e307e6 0x12683c5530941 0x31ba5ddc0311776) (w 0x24fa062c003018a 0x15846534f0b84c6 0x1e8c3cf87a10e92 0x2412653c2630e5e))) (q (q (w 0x329c76e4905849a 0x2eec67b889d1b62 0x6f422a812116ae 0xfcc36d81e503c6) (w 0x3d5e0628c429eab 0x1b6c0f081211eaa 0x319c65343f387e6 0x4468746db84c6)) (q (w 0x329e0908dcc98cf 0x832104c2630411 0x98c103420d84c6 0x297e1318a5e840f) (w 0x3182687c26310bd 0x11441874c6188a6 0x37362248dfe861f 0x160a6ffc5371d85)))) (q (q (q (w 0x28c5f24583814a 0x2e7e0f98b9e97cb 0x2ce242ac5e310a9 0x11345214b398baa) (w 0x290e2ed8cca889b 0x34c24e3c431138d 0x2945c64ccb832a 0x28b61bb8a2c971b)) (q (w 0x1d9a44ac2631129 0x5d46cc476784c6 0x4e0ca80129b33 0x3a7a464c2671191) (w 0x98c52a4e9f84ce 0x37461318dd094ab 0x2ad2227c44f1b95 0x175c5654ab584be))) (q (q (w 0x22162f288849597 0x39ea5ebc26317ad 0x7945f34dcb88a6 0x2b461318ad097cf) (w 0x286a679c45119e5 0x112c72d4e7b8bae 0x230e13188c28897 0x365272dc5d31d41)) (q (w 0x98442a4d9584c6 0x11362ee844c90ab 0x336a6f5c2671bd5 0x98c3094cdb88a2) (w 0x271e2bc89c68c27 0x2f0a5b7c2cb16dd 0x178c5344bc38bc2 0x4b60ed812c94d3))))) (q (q (q (q (w 0x21a255ac5df1569 0x112456548698baa 0x11162f184448893 0x372a442c2611109) (w 0x13ec5b64acb84ce 0x339e1338ce696db 0x372e18383010a79 0xa04142823b1259)) (q (w 0x24b65748c9d15d2 0x1f46494ea187e6 0x16dc6518d709927 0x1fda761c7270b6a) (w 0x3c8a69ac8091a6a 0x33dc2318697104e 0x3d561a287249e47 0x224479d8b7d07f1))) (q (q (w 0x33dc349816501a6 0x36478c8f4104fe 0x6dc0dc8211042a 0x143c24084551256) (w 0x11544958f2281b3 0x14a42738720842b 0x1f4c6b889ba96fb 0x1c62791c73f1012)) (q (w 0x3d3c10a4f419eaa 0x2b9476142159d42 0x1a544698ea10e52 0x1a5622a892b1d0e) (w 0xeb403980110009 0xfcc03e82150d2a 0x140088394842b 0x20410a8db100fa)))) (q (q (q (w 0x2d4210ac3f300ee 0x3a84090821517be 0x85409080d8842b 0x2b8a06cc3f31d42) (w 0x36410ac8e50706 0x36675083f30242 0x48406c82151b61 0xfcc0408ea100ee)) (q (w 0x28e206cc3f3172a 0x3b7449581651e82 0x36c422a8cf71d0e 0x78c0f28ea100ee) (w 0x5961f9808101b2 0x8f46bd810d0505 0xfcc06c8165193a 0x36464983f281b3))) (q (q (w 0x8f45528f3481b3 0x231c0db8c9d03ca 0x3661f980d902e2 0x35946c181171d81) (w 0x350c50d41658482 0x76c5b580a6842b 0xa0c5d4816503c2 0x36409082410502)) (q (w 0xe565f48d8e82cb 0x1210acd630429 0x85403f817d1af2 0x36452381650146) (w 0x33da10ac12115c6 0x8d614283ad046a 0x6cc01d891f12d9 0x34c06e8db11196)))))) (q (q (q (q (q (w 0xa041258285148e 0x93c11a8215014e 0x36422a82810496 0x2c6206ec12102ca) (w 0x33dc6b18a1b0806 0xe54141421588aa 0x78c10a8db104a2 0x48406e81e103b6)) (q (w 0x3d3206ec16501b2 0x36406e8583193a 0x7840ed8eca81bb 0x36406e8165911a) (w 0x92c5f48d2a81bb 0xe5621f8466842b 0xfce1278b170371 0x2ea421fc2850496))) (q (q (w 0x37606c80dd03ca 0x1c9a1cace5d0729 0x135c23f46958b2e 0x35ec59b8282911b) (w 0x28ec14048cb8482 0x227c2018b1903c2 0x36406e88cb042a 0x78c11a42158242)) (q (w 0x31449a423599ee 0x397437e489f8a36 0x22bc201889f0a2a 0x36c4128828302aa) (w 0x98c79f81e103c6 0x115411a82150e26 0x48406c80dd1196 0x14ce2998282842b)))) (q (q (q (w 0x241c37ec887014d 0x3646da821512db 0x1a5c4138694842b 0x2e6c201855f08be) (w 0x944141815516ea 0x6f40f081e31b62 0x3cc472e83951e7e 0x141c11a850f0a22)) (q (w 0x115406c80dd042a 0x125c54142158242 0x8540f28537050a 0x3cca06ec0d901ba) (w 0x2bc210acb6b14a2 0x360c1408283022e 0x2cba11acdb50482 0xe567ab8c4303c2))) (q (q (w 0xe5424bcb571775 0x8544654235846a 0x3cec14142159b6a 0x20c2a882510b82) (w 0x2be400b83590376 0x1a566c681e1000a 0x1a541ad8f290189 0x78c0f08235042a)) (q (w 0x36d405342159b1a 0x8560b28214846b 0x36406e8d8d03ca 0x1faa06cc12108aa) (w 0x18a42d940dd89ce 0x209c469841f0b26 0x1c0c5248d9103a2 0x1584131822b1432))))) (q (q (q (q (w 0x164c243854483a3 0x23cc34488270db2 0x14f220fc34507ee 0x36438e44878946) (w 0x226e44d87368c53 0x11aa465c3bb0e89 0x48c24648f3884e 0x3432091c47509a2)) (q (w 0x55c1044a398806 0x1ae409188329477 0x139c52186c70d52 0x2a965978f4e8247) (w 0x48a572c1db195d 0x78444f4af1894a 0x26ca44fc1211e9a 0x227c173c51105ce))) (q (q (w 0xa0c0aa810d1e76 0x18a44fa808115ce 0x4847a681db03c2 0x350428a833a913f) (w 0x20444f8077197a 0x18a40908af713ea 0x27d419d8d40913f 0x1f4c57887d095cf)) (q (w 0x2c1a58bc7d90f9e 0xeec20f46d78dae 0x1b5c3fa873d0fbe 0x26843cd441f8ac2) (w 0x165c41382630d96 0x100c23683ad1432 0x2f5a20fc561083e 0xc6c19d46d78456)))) (q (q (q (w 0xc6e65e8d4113ea 0x8646c88cc31431 0x4e4389828304c6 0x98c3368790960f) (w 0xb423883ad1432 0x107e002841f0642 0x1e747918df90dc9 0xc6c03a841e8cdb)) (q (w 0x6f43368b07162e 0x1a0c3148af71e9a 0x3c2a18dc89f0242 0x1d143d18d3f0776) (w 0x1a0c18d87d9083f 0x227c7a681bd0cda 0xcea18dc12115ee 0x27d465e8d410a22))) (q (q (w 0x4341734b1995ee 0x2e2414181551e76 0x2bdc4fa831b1632 0x3d340f081210c52) (w 0x1e64578879a8637 0x1cf42c389a095e3 0x20d449483ad0776 0x158457882631b76)) (q (w 0x1ca220fcb17083e 0x19b4341841f160e 0xffc4d9441f8242 0x161e0aa8f3b021a) (w 0x694336ccef0f25 0x138a0d2cd9104c6 0x24f4087811b07fe 0x27fc21485870506))))))) (q (q (q (q (q (q (w 0xc6c20f851115ce 0x227c090862915ee 0x3d340f081bd0902 0x98c6a6893e8637) (w 0x20343cf88070776 0x6f418d87410faa 0x227c0908af71e9a 0xffe5ab88bc8637)) (q (w 0x1454573889d1979 0x4845ab8af707fe 0x33bc44d872a87ff 0x2aba20fc5610776) (w 0xffc18d448184c6 0x290a18dc629113e 0x104c3a443ff9252 0x12041fb45878f2a))) (q (q (w 0x35cc3d083450903 0x4401146838fca 0x221c688890d1137 0xa0c0ed8a9a913f) (w 0xc6c443890d8502 0xa1408986fc95e3 0x1a0e34188108dfb 0xc6c5788ccb0df9)) (q (w 0x20d413185868dfb 0x107e2b0841f034a 0x98c38385090ff9 0x1e8c3f388fb0776) (w 0x1a0c6a0841f0e8a 0x14740538905197a 0x104c0d2441f8432 0x1f5c3e58b890e9e)))) (q (q (q (w 0x69610c841f0fb2 0x3bc16b89b31001 0x1d6c2098bd71756 0x1f8c482810f0236) (w 0x6943cf880f014e 0x227c44381bd03b6 0x864314831b125a 0x27a20d2c6fd15e2)) (q (w 0xb446a0441f8846 0x310a211c4710a7a 0x69403f800516ae 0x696090831b125a) (w 0xc6e49f8a191a7d 0xd822c3c4130e19 0x11c2314c46f1096 0xf8459846fd9462))) (q (q (w 0x2f9a44fc46d0eb7 0x2b8a47dc0a301be 0xa1447d8af18242 0x390a583c1a503ca) (w 0x12e44274b17831e 0x23ec5838b1717ce 0x7945d482851e06 0x1f720d2c121034a)) (q (w 0x12e61ce8bc50532 0x10fe0d2843f0501 0x13f460f834b1b51 0x217a47dcd831b1e) (w 0x160c2e887eb116a 0x217e3cb80a704c6 0x2c1e236896b0b85 0x160c218858517b9))))) (q (q (q (q (w 0x4e442f8b07014e 0x78414188fb01b2 0x222c21f81a51b6a 0x25b40d2843f03c2) (w 0xa1221fc1a51b6a 0x10fc0f28ba907e6 0x35ea0d2c1a51b6a 0x22d468743f39afa)) (q (w 0xeec796443f8ba2 0x200c39e87f510bf 0x139c5214b19887e 0x1f643eb87cf0fa2) (w 0x2c6641986c71632 0x3754437886d1909 0x1b1c394886d89ce 0x292435d88330de6))) (q (q (w 0x2c643908727090a 0x24fa58cc7130e46 0xeec38c4b519a8a 0x2d46393870b16a2) (w 0x358c58c850f0e46 0x4e429f8c7b01fe 0xa040de81e307e6 0x24340d28ef50506)) (q (w 0x3cdc53b43f39dea 0x9f45ca821901a6 0x9f457181a507e6 0x3562486c3f30242) (w 0x2dae15989ff0806 0x1bcc57b8ae70e4e 0x31c28881211066 0x1c7410c872904c6)))) (q (q (q (w 0x2e54486871301b2 0x1c8c0d283f304fa 0xfcc090827d15c6 0xa146b68712921b) (w 0x2c6257bc3f3121a 0x3fc0de853f04c6 0x35b457b81e118f6 0x243414281e3034a)) (q (w 0x3b841054b1987e6 0x1c8442f886c96eb 0x1bcc36387190e16 0x98c52486bb1066) (w 0x2f7e210837290bf 0x217c5f3cf210415 0x86429f813d0e4e 0x292444b81e3037a))) (q (q (w 0xfcc1428d6d04c6 0x225c58c8b75034a 0x86457b82631492 0xfcc48682851ada) (w 0x2a2c5fe847090bf 0x14b419e84730642 0x1aa4494839914ea 0x166437286ed0cee)) (q (w 0x1e643c884a50532 0x1e4c3cb87a119de 0x33d440e893e95ef 0x2bdc1318b509633) (w 0x35b40f181bd01b2 0x14441f9890d050a 0x2bde0d2885f0a1e 0x19825a8cb6b15cd)))))) (q (q (q (q (q (w 0xdcc5b5c09f0842 0x2c643798b5096eb 0x78c0de82191066 0x1c9c3948263050a) (w 0x36457b81410e26 0xfcc48682851ada 0x2bde42f850f0a22 0x179c1a782dd1755)) (q (w 0x14c02a86650842 0xe6404f85eb1146 0x12ac2b58569073a 0x24fc41a867b095a) (w 0xeec14c87030eb2 0x1f0c13180ff049a 0x1e74053873f0fee 0x2bdc404880b0fa6))) (q (q (w 0x35b442f850f0a22 0xa140de81e103c6 0x69429f890d13aa 0x3c44389405387e6) (w 0x11b202ac1a500a6 0xb7623f8bfd1416 0x86430a8d9d1899 0xfcc142813904c6)) (q (w 0xd3e02a80530a0e 0x46c21182dd13d1 0x221c0d2850718f6 0xd3c13e81e300a6) (w 0x3bc5eb427d87e6 0x86406c827d0fd6 0x154029850707e6 0x1f441dd873c80ab)))) (q (q (q (w 0x14c284805484fb 0x55c41c8ef700a7 0x86414280d314ee 0xa0a02ac1e10502) (w 0x36d41208d7b128a 0x69402a871305bb 0x98c21f434f80a6 0x200c13e883487e7)) (q (w 0x6f41a7826307e6 0x157c09c828103c6 0x2624029828317ba 0x1560298db500aa) (w 0x1c2a1a7c1e10969 0x1f3a1f9c7271376 0xfcc3eb87d31aea 0x2e6c2af88330dca))) (q (q (w 0xfce131812102aa 0x1c4a211c42708dd 0xa0c0de81e307e6 0x143c2888f310502) (w 0x48402981a500aa 0x36d41a78989069e 0x14c6da896d00a6 0x2a4318887e80a7)) (q (w 0x1aac2b084e708ea 0x69628b870e80ab 0x1e5a1f9c9411061 0x353225ac793076a) (w 0x1cea18dc93f0636 0x315a318c7cf0776 0x1f62355c7fd0456 0x3294420485f9196))))) (q (q (q (q (w 0x1d046a5874490ff 0x8ac6ad48cb8e56 0x232c1dd87d90e9e 0x14b4190846b0806) (w 0x129441986c70de6 0x1e5a486c3ad04c6 0x1fb439c875303a2 0x358c79e87f30fde)) (q (w 0xfca4a0ccf717c6 0x1e642738cef0ac2 0x1e4c3d1879f0f3a 0x1b6c3cb43f38f36) (w 0x8ac39546db84c6 0x1e4a4b6ccef0776 0x25b64b6874f0456 0x52c5f18a150501))) (q (q (w 0x2bde029870f1ade 0x285414089410e4d 0x76c14049418296 0x5240a580a71212) (w 0x4e009825a9213 0x24244a081e30502 0x3bec4c949418292 0xc6c3f888111006)) (q (w 0x144c4198f1f0de6 0x145c67b86db0432 0xa0c14281bd03c6 0x28546a346db9282) (w 0x34cc0a4814b0db6 0x14c3878af70db6 0x202c20186fa8db7 0xeb4486846d100e)))) (q (q (q (w 0x24a469e86fa921b 0x20c437386ed11a6 0x1e646778561094a 0x1e4c3d1879f0f3a) (w 0x22f43f0479384c6 0x202c3ac879d15a2 0x225c477887f100e 0x1e4c4198a490de6)) (q (w 0xa046c481390432 0x14c3878909142a 0x1e6243fcaf70db6 0x1fdc39d875503a2) (w 0x242443f87fd0ff2 0x74657b80530e1e 0x100c4868cef1ab5 0x18c437b83ad08da))) (q (q (w 0x4e436d879303a2 0x242450a82810432 0x1c9c0298af70e1e 0x52c50a82811712) (w 0x4a0e8c0530e1e 0x3b9c0f182810292 0x14c57b870f0296 0x4e0e881e30502)) (q (w 0x746131851307e5 0x232a1f9c31b1e3d 0x1bdc6ad8cef0776 0xfcc1d6846d0806) (w 0x281a0e8c21903a2 0x11b44ff83f106ee 0x200c67c840313ea 0x1a0c41986f30a26)))))))))) (q (q (q (q (q (q (w 0x204440487a104c6 0x9340e8880d0fae 0x2bdc38786db14a2 0xa0c10c89d500a6) (w 0x4c14281e3037a 0x34a4029870f0a2e 0x4b45a1401380a6 0x276c6b3812d932a)) (q (w 0x6d20e8c1710e1e 0x1c3c72f816b0262 0x33e2098c0530026 0xeb44b68aeb1472) (w 0x3cb4252827d10be 0x14c0e88d6284fb 0xed438e46838026 0x1fcc1da87d88db7))) (q (q (w 0x4c609882848def 0x3cb458c8a4b0ea9 0x33dc3418131037a 0x1fc477d8a1a8263) (w 0x4c667b86830262 0x2b723c9c4a516f9 0xa14140814b0292 0x29c07f809e8fb3)) (q (w 0x12c42578a1b1bb6 0x380c2cc8b190ad6 0x1f640de81db03c2 0x217e67b88330dca) (w 0x20f419585190f8d 0x1c3c098885f0fe2 0x4c667b868300a6 0x1fcc42fc4c30ff9)))) (q (q (q (w 0x4c29f81311022 0x3972098ccf70d06 0x4c43f6883d0a32 0x33dc34180530e1e) (w 0x1fc40de8b188263 0x139c2948139050a 0x20cc36387eb103a 0x3cb46a88c8090ff)) (q (w 0x1f640de81db03c2 0x36c43938cf704d2 0x1ca4029870f10fe 0x1a0c029870f0a26) (w 0x96a098c7230262 0xa1414081490d42 0x4c02981d10e1e 0xdcc07f8b6a90ff))) (q (q (w 0x1e643aa8343014e 0x12c4257856b0ad2 0x7842cc85971e5a 0x1b9443f81bd03b6) (w 0x14c0e888330de6 0xfc2465c6830026 0x11b44ff88c306ee 0xdcc2d984030abe)) (q (w 0x200c3ae84e70456 0x9f431848c38f42 0x230c43f88cb037a 0x225c41986f30a26) (w 0x74438786831492 0x230e098801300a6 0x1ff443f81bd04f9 0x1bcc28988c31022))))) (q (q (q (q (w 0x14c0e8870f1066 0x4c609886830026 0x76c0f08a151901 0x1c3c098827d8fb2) (w 0x13ac5ef413180a6 0x15ac2b480ff0de2 0x7844dd80a70b32 0x1d6443f81bd03b6)) (q (w 0x1a0c41986f30dca 0x1ffc3ce87f71016 0x14c0e8870f0a26 0x202439f83bb0026) (w 0x2332009c1310fa6 0x9f40094131849a 0xa12009c0530e1e 0x145c00981e30cea))) (q (q (w 0x6da009c0530e1e 0x141c23f81711ace 0x4c0298d2883a3 0x1fac40e81228027) (w 0x1fb43f487f10fe6 0x2aa40da41238fde 0x1b1c0ab86a904fb 0x32f44f989ea8ceb)) (q (w 0x3541f98081075a 0x3640918013037a 0x1a0e6c687270272 0x32c01281850201) (w 0x133c26885b30b2a 0x1ae44698827091a 0x1b1c36486cb0d52 0x139c23a85610a52)))) (q (q (q (w 0x1db43b9876f094a 0x963b887750eee 0x11b421988710521 0x321a065c9f308e2) (w 0xf4c148807b009a 0xa040ed80cb079a 0x3643418123047e 0x80c0098139004a)) (q (w 0x1c7c6528d74804b 0x960128d6e80f7 0x1fcc2b0881d1089 0x4063f787ed0fe2) (w 0xd8a091c9ab08d9 0x1f44cd8081145a 0x6f400980d50202 0x144406c8d8d0d07))) (q (q (w 0x2652012c70f004a 0x1b260b8847f1aca 0x1b247898c9d1729 0x5bc6a44025804a) (w 0x1a0a0b7cd5f01aa 0x363401780771e8e 0x5be012801302de 0x5bc6b381710259)) (q (w 0x96012851308fe 0x6e414280d31e1d 0x213a012c02503c6 0x290a069c1b901a6) (w 0x129427389250cea 0x1e6c3cc856108ea 0x98c3d1879f0f3a 0x1b1c3c9871e825b)))))) (q (q (q (q (q (w 0x1aac3aa416f9066 0x5bc39446758f32 0x1a0e52489531a6a 0x20143fe8d3f1a4d) (w 0x1a0a0b7c16f101e 0x1c8a341c13902ae 0x1a0c0da80a902de 0x4e409687030d5a)) (q (w 0x1e62096c727004a 0x1e7c3ce879b00aa 0x2bd4247405584c6 0x6e40be80a90086) (w 0x12940db816f831e 0x86402a87030d5a 0xda40548dee8d07 0x55c0ae861b036a))) (q (q (w 0x16cc27584ed08ea 0x1ffc69a879d1b22 0x315c34188071ae2 0x1c0c37989530d5a) (w 0x86402a88331492 0x1ab40b7827c80ab 0x1e8c23a82630e06 0x202c40287fd1a7e)) (q (w 0x129c451416f901e 0x6e4054848d0952 0x159c2b28b1b01d6 0x1af42d985b709a2) (w 0x139c23a86f30d5e 0x1e844018df91b76 0x15440688090ff6 0x9413f821902de)))) (q (q (q (w 0x198202ac12d0026 0x3bc04f84d305da 0x1e7c43785270792 0x15ac65187411002) (w 0x228a096c3710ac2 0x134424684e9015a 0x3c842b184750792 0x4b440788050e8a)) (q (w 0x4b6252859506e2 0xf040ae8e0d19c9 0x34d43ce859508ea 0x202c6b887ff0e7e) (w 0x32c33a812d100e 0x1ab41d680a701fe 0x1b9437986bb12a6 0x1c0c1f981010d8e))) (q (q (w 0x36406a88331492 0x6f401280130e1e 0x1540f081e303b6 0x290c06480f4825b) (w 0x24a424684cf09a2 0x1bb40c086a90d72 0x3fc76689550dca 0x1294273847518be)) (q (w 0x1e6c3cc80a70ac2 0x98c3d1879f0f3a 0xc84238810081eb 0x328c3a08527078e) (w 0xfcc1d686c70ac2 0x5be41986e50b2a 0x201423a8a8d14e9 0x4c252816f101e))))) (q (q (q (w 0xeb438186ad03c6 0x4b409080f507e6 0x6f401281db03c2 0x32c33a416f80aa) (w 0xeb441986f3103e 0x13ac2108700836b 0x57406586f10eb2 0x1e7441185950782)) (q (w 0x35c43ff873f1a6a 0x6d40b788071016 0x254c1d680a701fe 0x20cc52483f30dca) (w 0x4c096812101ea 0x78c0ed81bd004a 0x156393805503c2 0x290a07ac0251ac5))) (q (q (w 0x1ca439084e713a2 0x1c7c07a88330d8e 0x3743f940f58e46 0x14b41d6832108e2) (w 0x1b1c2528f2d1486 0x10fc3fa412d9066 0x35406c812d0f32 0x9400988df0e1e)) (w 0x3d409c81db037a 0x25b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(5,10847144907794660253719),(7,59485062437019035034756677438475403335),(9,76171477184658633355427934),(18,5111781310923742043900258867478622),(20,15906209933),(28,916177787583101432530488442964),(41,74961296891865898507026479),(42,41875712504042078808148152644327702622),(61,931007080798501718328731377720),(69,47189460052425859839010432891090108445),(79,222104838832168),(91,1842038771873669164),(95,75264635363083714307678375),(97,12215263399),(98,1035928531287474323),(101,123709555400861),(105,599232499111769452597506089134),(106,14429921343),(107,109962371080326),(108,7121267441558950232111),(110,8634085101539662078048),(122,343045836792533033898283981842658920177758),(128,343045836833112708387202193137012033699896),(131,123709488152729),(143,8707655931444491026493),(145,123709823836364),(150,2810231495004430613694742342334552128913023070),(151,284755528844466903999616122909),(152,106114617548957),(169,864792845160399020),(175,93694038682141518159069203),(178,139104395731127),(179,282275719203508000156018958354),(195,1116992773347090489),(196,297140974715081595626671513649),(210,1892398),(232,76171477315289413982838967),(236,11693407059937574534078880853847474556664293949464),(256,1116998273120706712),(259,1414163272303001642),(260,172627352576050),(261,172627352576042),(262,172627285393450),(266,76473708684610382222254254),(274,11585118260682304167978),(282,1139516820879147176),(283,14905532195049333653533),(284,37478951172067865624117276),(302,4612109392530448465962),(305,516155),(306,36271648864101102483046444),(324,220457719136328),(333,1504250109599760391),(334,2170472869535577772188658445910034),(336,6937391252185562137352696987500616),(338,127008090284233),(341,118761685901447),(352,124523196739434889154707464),(361,119308287025286),(366,9335146982121907085480),(368,8929237562002467578061),(371,8929287110394730086570),(372,8634067138824709456076),(379,68010231737541454230691894),(380,37480722275694266527842348),(383,130306826453197),(391,12322906976431257542726),(395,1013428677844287695),(397,343045836833087918755007988524191603736632),(402,13577366650333038239821),(416,34759974995184208725999622),(417,37783396502006285545832488),(419,27506272503543844001349638),(421,842273747646120104),(422,61147003124512628533347499552801423432),(423,12953510057),(426,118211795427475),(427,76473745663681217957617864),(432,8929215044004330766538),(441,114852675792881974466011165),(449,828755250638954631),(451,121510330310792),(454,309521584070567438007828676663),(456,11142315339769518088230),(458,8929260065705074024622),(485,36271058496239748084465688),(503,5132066197314019215469570044534936),(505,343045836833112708383660386748562493915192),(511,15680277460337686274096),(523,1837521980522823709),(525,136904768684089),(527,1085491220087267537),(529,139103322202320),(533,1139544312226996437),(545,1135030266232520860),(546,279807093454708262015361998880),(548,4612208489316584243260),(549,871585959133831127644051791904),(550,12987052816778052313120),(551,100953940049925980071526479),(571,61479310120983581885907971940762877992),(576,4722789871818260496443),(579,1085497266528452713),(587,8929264581399329300654),(591,127008023134375),(601,33853797224871843798024232),(602,8265105217604838694970),(604,6937153602757642903437406078885910),(609,174245177351909006016041866308099236151328),(614,63145347830456800377844449370605846571),(633,33853944816841031007174696),(635,13429788193594314154028),(641,42041866003513379386973340070493716653),(658,21270102383924464616588045829473239072),(664,1139543211977154769),(665,132507057529020),(667,139104932995265),(668,130307833077937),(696,921139219441970303187357696050),(705,9335169527061300125869),(707,85770296336475),(710,63145794043468081231188187460934246448),(724,9187577554574884929689),(728,1121502422772441273),(732,76473745636648624875774153),(744,233105055793214),(755,213856219643910),(756,62478746394127924395127306217507848288),(757,213308745809960),(758,34456525915544702910005266),(759,222652312666118),(760,224851335921670),(761,224853617901608),(762,9150639008432972570679),(763,1896072624640409638),(764,3023169),(765,38689205319407381120532512),(766,3547451),(767,21270183513565901537836806884918157372),(768,3514649),(770,3514653),(771,3547421),(774,216057524879400),(775,218256548134952),(776,220455571390504),(777,11585037196439035723823),(778,237503102304318),(779,1139547611231617208),(780,162181455118376),(781,38689906390261073732845630),(782,3383599),(785,4722789855322632962086),(786,232756908816962648371146121258),(787,3547439),(788,73148314112430563477078228),(789,213310893555784),(790,7600761188634916823101),(791,3383607),(792,8486466127797655748697),(793,3449143),(795,3547447),(796,316949224232528776009104212016),(797,3383611),(798,2580783),(802,1581151),(803,108202661326189092844003375),(804,136355885244595),(810,3547457),(811,3187043),(812,3099395317538511470598),(813,3187015),(814,1914089222441812010),(815,3285347),(816,222656742391880),(817,224306009833544),(818,3318099),(820,11806479192865622130736),(821,12359895052267089952816),(822,9150548933144977547322),(823,3481935),(824,3514703),(825,3187027),(827,3383639),(829,3449175),(830,284758853980834210783664201807),(831,3514711),(834,13356005721448725102666),(835,284754017687187866719888007193),(838,3514715),(840,777502516148493539412450148399),(842,5132051341126447458198696085536914),(845,1099011914909311159),(846,4612122917624927993888),(848,1094506663799922869),(849,1121531013698519208),(854,3449191),(855,3481959),(857,15101296721),(858,36271907132035531643879464),(860,3383659),(861,3416427),(862,3481963),(864,200666509836360),(866,100949254004974105169363023),(870,139104597278781),(871,139104060407989),(872,133605361385687),(873,9187577560622870315190),(874,101167351095335),(875,4722929484504072798237),(876,3449203),(877,123153423212631),(881,12282380423),(884,13651153631026661179442),(885,73148498561854700959228078),(887,792320313167227029267520159773),(888,36573880323514957748928556),(890,316950433158366405037593706556),(891,9298167937122211668057),(892,316949223900415307494430392345),(893,14020088512500852293692),(894,123709018439833),(895,1860050425496617010),(897,230906032537662),(898,1035943925054292115),(899,316947410474810426097557692478),(900,4612109392530448449568),(941,1085491220020142233),(944,105565331505215),(945,102266258841655),(946,8486511180284925698087),(947,792357796324009019919118565424),(948,12953551023),(949,38689574254271261716135983),(1033,105560699969583),(1034,105564794134577),(1035,100949475365906288218857546),(1036,14832836817),(1037,2941231),(1038,9150621011627119288416),(1039,9150621011629736509529),(1040,38689094508322055652769824),(1041,9150666047626010296409),(1042,871584746666110533030445285408),(1043,3449209),(1044,299615645461891771489036132384),(1045,119311441690777),(1046,2596448045819348736855267885908000),(1047,2454451367624149564049094705676313),(1048,13872496542763753201752),(1049,227057741840446),(1050,38690090862203211029659704),(1051,1116976274834137143),(1052,576512433376944178),(1053,5030577370715572459293028536270880),(1054,38689205319405182097276960),(1055,316947410622438425180156444710),(1056,36574286196931022201487422),(1057,73148683047312037668110543),(1059,12281389107),(1060,1117024664621293736),(1061,119311240405195),(1062,1835103),(1063,599232499111769452597506064552),(1064,91277699689437103546294314),(1065,37480722275684918531293224),(1066,11806425149669892284448),(1067,8855419025868775497821),(1068,235304079048766),(1069,8855139778499468304443),(1070,105565599940671),(1071,2810206976062589030185341642908118162386436128),(1072,76473524293730838792036520),(1073,68457696234288978104637167672406442016),(1074,133603213598854),(1075,11437526296992653131814),(1076,37783101309054662612598832),(1077,623996742166850879349564563641),(1078,4237642543515028428393852329292736487647207468),(1079,13577348635934796931113),(1080,14430118089),(1081,837771247731761298),(1082,2629947),(1083,1121523864993988761),(1084,106115288629401),(1085,123709018415257),(1086,132506252411087),(1088,96718788228420168709439520),(1089,3514721),(1090,279803768724178326555694850080),(1091,132504104657065),(1092,132506252411081),(1093,139101174472872),(1094,15906685155),(1095,309520072064607570598071566368),(1096,3383643),(1097,2892123),(1098,28413151371721600211050538),(1099,3416379),(1100,1008926176184377434),(1101,13423149193),(1102,1286278),(1103,132506252443801),(1104,9298028310144627409052),(1105,3099395317540793450536),(1106,1013431426891784399),(1107,1139534415615688911),(1108,139103322177743),(1109,139103322103961),(1110,139103322218696),(1111,139102986444973),(1112,1094495120471548102),(1113,119861130412127),(1114,3481903),(1115,1445689568468000806),(1116,105558351282222),(1117,123709286916303),(1118,1794182),(1119,2535600816705830098665558319235104),(1120,284754923422195782868470538262),(1122,9335065931624279081170),(1123,133603213631654),(1124,4722830405312002261039),(1127,139101174358189),(1128,139103053766856),(1129,3416445),(1130,9150593972441799458873),(1131,869293696008708268),(1132,12416393279),(1133,1085473625149374617),(1134,1139516820677845160),(1135,106114953126063),(1136,869297544769192109),(1137,1967626492090138453476072975892512),(1138,1532038),(1139,14497276038),(1140,1139547611231699122),(1141,38688024574640084908032032),(1142,1139543211977187537),(1143,3416411),(1144,2842967),(1145,1139534415481471184),(1146,136352327803005),(1147,138555109933185),(1148,1117010363989803073),(1149,344406966300796451057163960318324695769256),(1150,1139547611231748312),(1151,136352327802993),(1152,136355549806721),(1153,136354475802753),(1154,132504104575133),(1155,139104395731117),(1157,2596428236360241211622221278478368),(1159,8486484121853924925523),(1160,8929260079443331440723),(1161,1134992872366907451),(1162,37782400143611082966302749),(1163,8486340029205837258813),(1164,8929206021953145167936),(1165,9298212941231439749181),(1166,13208413754460270542886),(1167,14832533653),(1168,8634085096041432768608),(1169,116560246309013),(1171,102816686727315),(1172,3481969),(1173,1135030266030686301),(1174,132504104689847),(1175,1116994424628682904),(1176,8929070911221921120426),(1177,139104060407925),(1178,1695890),(1179,8486484158686758821927),(1180,5111783788315420822729688700616904),(1181,7084387452663326171179),(1182,9298010295746184970396),(1183,38690090808160015501213752),(1185,316950433453554850310979813432),(1186,98967926169768),(1187,28714386558320192837099545),(1188,101716906614956),(1189,869296994879168658),(1190,1918659564040838266886),(1191,32340684347767820887670790),(1192,13577312604388730871887),(1193,3416435),(1195,37782437037097581654917152),(1196,8855401009271242760281),(1197,940906973449409311594649436220),(1198,9150639005139001606187),(1199,13208332681418425950255),(1200,3121467),(1201,792320315233275877971072516128),(1202,139102985822269),(1203,284754923422195783419971239965),(1204,1433746),(1205,1117027414004408500),(1207,139102986403957),(1208,139100838338653),(1209,9335169527061367455956),(1210,1414193508939948087),(1211,109411771653779054783848495),(1212,851282596369686674),(1213,1085473625686335657),(1214,1103514961828012178),(1215,3579091724402445123609),(1216,93698170950976262201860146),(1217,1135026963334570077),(1218,186372858675272),(1219,9298086821201158496334),(1220,1139516821281865896),(1221,123709756735695),(1222,14630510679),(1223,131945757810735),(1224,131953072807985),(1226,9298276039463032750258),(1227,1116998270905163831),(1228,1013428127752904908),(1229,126458267320526),(1230,1035946125889749126),(1231,9150454358654328406168),(1232,13577366650333239574576),(1233,1013431426891849928),(1234,7084252354570109820987),(1235,121510464995532),(1236,12550848575),(1237,123709622509772),(1238,7084401006900703273116),(1239,864782396040880153),(1240,136904298930380),(1241,1090000867967975594),(1242,1013431426354913487),(1243,623997044361407791259610415304),(1244,123709890977992),(1245,113643749955257344492765209),(1246,8634112159971199967296),(1247,9187577558973267247304),(1248,1121515066820534441),(1249,1914089222441615402),(1250,9335151511563212128465),(1251,76473524289237686672859340),(1252,9335151511563212128460),(1253,1035929630799093894),(1254,8486326530506415726726),(1255,1035928531555958918),(1257,14631419999),(1259,131954348826798),(1260,15436898479),(1261,1859759),(1262,17833685210871661313736710),(1263,136355885326525),(1264,623996740321928747608207229080),(1265,1117012568180719711),(1266,134156727500975),(1267,132504104632497),(1268,132506252378321),(1270,8117436682278578323596),(1271,981897978665754648),(1272,69955552220664109067963232467118645286),(1273,15101264077),(1274,1117016417008984216),(1275,1974350),(1276,123709823811787),(1277,14362984543),(1278,12953518253),(1279,15101296841),(1280,139104060407869),(1281,139104060383445),(1282,8486186851289478258712),(1284,118211191816345),(1285,133605831188693),(1286,1139544861244612796),(1287,136905573990569),(1288,14430126281),(1289,1135043461982658740),(1291,1080983222009995329),(1292,37783396492988639521259576),(1293,38689205319407381657403424),(1294,4722789871818260496446),(1295,38689574245281106435366974),(1296,27506161805062804009533446),(1297,136904298914002),(1298,139104597278893),(1299,130304812941480),(1300,96718677547956825762299933),(1301,8966135553199758000274),(1303,27506272503542194532073478),(1304,123709622419609),(1305,134702725243050),(1306,9150287705671201398812),(1307,12765709907790813421647),(1309,172635338539067),(1310,133604756594739),(1311,136902151184556),(1312,16242155731),(1313,13577348635934797389872),(1314,8634085150470546735193),(1315,139101174431901),(1316,228707009282110),(1317,316950432568012044583183843357),(1318,100616656593031),(1319,1842040971433844776),(1321,15200693646216236204092),(1322,576512433309761578),(1323,38689094494807957900247062),(1324,316949223531480426020239458329),(1325,316950432973840416403817455645),(1326,29319919527920163474620441),(1327,1414199006430904349),(1328,12952477745),(1329,128106058088617),(1330,118757524668551),(1331,14430126169),(1332,111225344855148633803726895),(1333,75264635363109005894017224),(1334,1121520017039089872),(1335,9298276040561604878514),(1336,130307229155533),(1337,136901614297260),(1338,13208413754460270772294),(1339,869295345343209638),(1340,101716839465128),(1341,1121529913046130869),(1342,9335174031210683580598),(1343,9187564034979104710865),(1344,1139547611231781084),(1345,76473745663680668939780273),(1346,1058469622188753101),(1347,940909693458982192140555878460),(1348,896342341883292443312474710090),(1349,9298276039463033012434),(1351,63140926257734053179022696360545189960),(1352,1121530461929537689),(1353,131955691233486),(1354,123709488275666),(1355,2596457946922180315549132560752669),(1356,1139544312227045589),(1357,1085473625149415592),(1358,13577744987887720341608),(1359,15101239504),(1360,1049444828667314345),(1361,1139544861982859464),(1362,15503655095),(1363,1040450275608510671),(1365,96718234826095207838384153),(1366,1121530462130938039),(1367,190773858123838),(1368,9003105606939157643476),(1369,4206335084793312657414),(1370,4464535439940503601184),(1371,8458366497383761163935109322858556),(1372,134156726722611),(1373,119859250954375),(1374,16308961463),(1375,623994322322715563010999812252),(1376,127008291610834),(1377,990912328639324365),(1378,133605092802707),(1379,127008023134343),(1380,12952510513),(1381,316947410622438421332469669935),(1382,12953550905),(1383,38689094508322055652835360),(1384,63145348290971402350547985950191345693),(1385,106115489955993),(1386,1139531664957341849),(1387,27506272508047443628711954),(1388,1666466560019808338),(1389,33853944816845430664527916),(1391,37783101318056363772248104),(1392,124526480408516941180502096),(1393,1080970025790455976),(1394,106115422937269),(1395,74962256266689967145156760),(1396,132504104689837),(1397,37783101309060161110409278),(1398,9335174027361318961352),(1399,14497275987),(1400,1080970025790406703),(1401,66498742345067553988214924),(1404,14430126215),(1405,240188780772721979183889514525),(1406,4169401060405654708286),(1407,139103053611165),(1408,37480832969660159670714408),(1409,9335169527061367455961),(1410,96717644530288698296041497),(1411,76473708765680674885042356),(1412,118761684885575),(1413,1558361475855908955),(1414,62476312257366017395436919340032163912),(1415,1139544311555875029),(1416,1139544311555596466),(1417,12322848430735546228806),(1418,6937420966373282454330931436748870),(1419,1121502422772408501),(1421,1630361895557636173),(1422,198465338834984),(1423,97021019827457707991564320),(1424,9298276039463033086162),(1425,127005875388551),(1426,134702188298408),(1427,127008090284167),(1428,968390481809039495),(1429,124524082079557739037982752),(1430,8929282601297611768013),(1431,12349530259),(1432,132506252443860),(1433,96718677800186443045756969),(1434,103367400792108542938767439),(1435,128654740144299),(1436,13577366650333038387277),(1437,132506252443863),(1438,1666466566462398514),(1439,1666447872617250931),(1440,599233709292125307270466224332),(1441,1094477526137757862),(1442,1139514622124392616),(1443,435603470956614993224499058610609563566112),(1444,139100906021032),(1445,309514329703943463146852024360),(1446,118761685852295),(1447,297137346941367964621597106216),(1449,1139544862318362829),(1450,1089973376687325330),(1451,1089998115900416135),(1452,136901546647641),(1453,136905572950073),(1454,136903762043084),(1455,136903761952921),(1456,136902151110809),(1457,136902151209113),(1458,792320315380849830561017430048),(1459,100616454479923),(1460,626472924366146514227314466984),(1462,76473229078273864857370796),(1463,1135044011537080521),(1464,102816619479174),(1465,1139540462862180509),(1466,517250467903327644013339118136831903072285),(1467,1121523865061089449),(1468,1139547611231748280),(1469,896344759033901351275193958474),(1471,1139514621654532253),(1472,1845914700889494800026899499376646),(1473,9335174031209408135340),(1474,9335174031210750632136),(1475,9335174031209609765079),(1476,106115557032093),(1477,7342811698354348181614135569932316),(1478,9335169527061702738093),(1479,1121530462130856089),(1480,1121529911972421813),(1481,74960522101592658407694488),(1483,9335174029561080512725),(1484,921139219441970303187357958226),(1485,1139544861915488429),(1486,1121530462131069129),(1487,118760209195161),(1488,76473708765686172778922184),(1489,8265136760399987286172),(1490,1842034374364004401),(1491,13208413748962376736809),(1492,136902151209143),(1493,38689094629935189449990191),(1494,133605160050835),(1495,1121529913046393045),(1496,1117015867454570701),(1497,1121523863517593781),(1498,205064556347464),(1499,13355924648406880313355),(1500,1089990971155439762),(1501,127008022839430),(1502,9335169527061703000269),(1503,264937001981570260300321669126),(1504,626472622208523650349258932396),(1505,34155991763780352463994912),(1506,12618090910408166268950),(1507,12618090910408166268998),(1508,1139547609419415733),(1509,1121520016770400409),(1510,9335174031760506552529),(1511,1139547610023698649),(1512,139104932864208),(1513,1139544311153000629),(1514,1139544312226742453),(1515,576512433376944170),(1516,1121520016837714127),(1517,1121523865061171369),(1518,9335151511563211866289),(1520,106115490054193),(1521,106115557187752),(1522,9298280542513239957673),(1523,777502515631768498475165507631),(1524,131953543487662),(1525,299610809242050439560963653672),(1526,96718677800160054565314592),(1527,940931148534558564588705980448),(1528,1747432393037717551),(1529,123709890822301),(1530,13429788193594314203180),(1531,29319808829428677921341469),(1532,1819489987075645487),(1533,1139540463198052540),(1535,981904030141407378),(1536,1139544860908757171),(1537,120960977551507),(1538,1094478076094881962),(1539,106114684625049),(1540,106115490029721),(1541,106115020071065),(1542,106115221594269),(1543,1139531664621707437),(1544,1121529913046163637),(1545,14497276039),(1546,103366643761299),(1547,67707852753721205614714937),(1548,106694787707210170326450208),(1549,1089990971020689543),(1550,8966135548799832473746),(1552,114852675792886373519163437),(1553,1094498968963571890),(1554,1094498968963571893),(1555,73450582456316567458594962),(1556,127005942538415),(1557,8634085135073625366571),(1558,1630427866859126826),(1559,32341053341204886998868006),(1560,1794255),(1561,76473561110659443088392348),(1562,5132053817913626361669021955743900),(1563,111829918476942290041921591),(1564,1878064824006098994),(1565,38689094494803559316799526),(1566,11437499272096421175334),(1567,8892199941072773111976),(1568,15638126793),(1569,8929260061856581927058),(1570,14429134919),(1571,113643749973274493660758072),(1572,1135009371148263485),(1573,1360182749138649126),(1575,76473487157030168680571050),(1576,123709555335325),(1577,1139531665762648237),(1578,1121520017039106255),(1580,13651113095330943262770),(1581,9335174031210079281335),(1582,1139541013624684712),(1584,1504258906229702735),(1585,9298276039463032791218),(1586,8264843975289668640829),(1587,14027128969),(1588,8486466149785069477952),(1589,102816753819818),(1590,995415378779332754),(1591,12282282131),(1592,12886327359),(1593,12550856875),(1594,118211594535047),(1595,8966086009753686999186),(1596,9187573047676051800249),(1598,9150566928848098377817),(1599,869298644012302493),(1601,8264979100320718872634),(1603,1013422628717961364),(1604,8966153565948462915718),(1605,1532079),(1606,101716906614955),(1607,100617260753031),(1608,76170628665970186218274972),(1610,12885418031),(1611,1630354),(1612,1121530463204679852),(1613,1974499),(1615,9298172442927037055132),(1616,5111736710019457214804648511569964),(1618,138554706436213),(1619,131954280636463),(1620,9298276039463033053394),(1621,1139547611231781052),(1622,8486321992267675230262),(1623,106115422945461),(1624,9335151511563211866284),(1625,1139513522210095274),(1626,828759649557880980),(1627,15101198425),(1628,12885418039),(1629,1135028616763613340),(1630,1135030815786868892),(1631,136902151110825),(1632,15101296729),(1634,1139540462124204220),(1635,139104060121269),(1636,12987016787981905813536),(1638,111225640025577860217970735),(1639,1139516821147680944),(1640,9187564045973885362352),(1641,74962293209714411527602344),(1642,8892393620597372297385),(1643,9335174003719671251113),(1644,1085491220020134100),(1645,1558304301117038671),(1646,4908912642396202648349303235002568),(1647,1139544860908757149),(1648,1117024664621359272),(1649,131957033476281),(1650,13355929156955920621615),(1651,255044061059643080644877484079),(1652,1121524415823773900),(1653,9335151509361906786461),(1654,29319919406308679481688093),(1655,9150422813659485626426),(1656,869293695874433181),(1657,4722776353871411855422),(1659,1117015867252736089),(1660,14020088508102268911676),(1661,106115154436265),(1662,136904298659993),(1663,9298212923638247186507),(1664,7896134288640320413774),(1665,1103483076057931942),(1666,21270183533374755887196226201645080638),(1667,73450803871286449283686566),(1668,1094503367748239538),(1669,1139516820946280621),(1671,1360145915297792047),(1672,132506252288153),(1673,8855364996965891448886),(1674,1013430877001801935),(1675,123709488234700),(1676,68009899714159784504950952),(1677,1013431426891849943),(1678,1008925627905581208),(1679,9150688559029829476539),(1680,8929061901823173083271),(1681,309520072064607570597802934301),(1682,32946327979816186408239144),(1683,13208386729564038815782),(1684,1974318),(1686,108202698242195238399959087),(1687,119860794867915),(1688,103916198355125),(1691,9298194954321929101383),(1692,8486475169637231820934),(1693,9187577558970179969199),(1695,9298276032309361516649),(1696,9150598488137800417432),(1697,119857237205085),(1700,101167352111250),(1701,114852565094406981989916701),(1702,9150675058121249792105),(1703,9150639029324163661929),(1705,846824135148410040490903928854),(1706,12765628835850292445263),(1707,1099002567986659442),(1710,13355924648408021327914),(1712,1117027414004392116),(1713,1523775),(1715,76171477315281164759933111),(1716,1139543211641364653),(1717,1013431426757615773),(1720,9298249016208954138736),(1723,1099011914909573335),(1725,1094478076094898346),(1727,6899911046515666509959),(1728,34155253799430815851380785),(1729,9335169527061367193780),(1730,9335169527059689472179),(1731,1139547609755197624),(1732,12349530247),(1733,136903225057464),(1734,1507511),(1735,626472622208523650349258932401),(1736,37783396492988639789695036),(1737,4929066279031579845472555744346172),(1738,11437499272096421175318),(1739,616567892008974100318041473176),(1740,134156727574675),(1741,8486430115490425069607),(1743,102261762416683),(1744,126447528566823),(1745,126456051392551),(1746,8265123242997524987979),(1747,136905372475561),(1748,1139516821147631786),(1749,1139544861982597307),(1750,8633913996085943459883),(1751,36573585135081780064796704),(1752,85772108308513),(1753,36573585135079581041541152),(1754,139101174423733),(1755,9150620988537844391975),(1756,1094495120404390089),(1757,1909594969065898043),(1758,126455514587175),(1759,1139544311555645621),(1760,8966176069101918019757),(1761,1135043461982658745),(1762,792320314938127972792055226400),(1763,1121502422369714342),(1764,1121523315305357481),(1765,1085495068377850032),(1766,1558298803491717149),(1767,8634112112688173015079),(1768,91282533493058972573630511),(1769,136355549028417),(1770,109412398870107956040917039),(1771,1099011913835569335),(1772,9150688561780017922200),(1773,1824026575072108616),(1774,96718530118121073832067097),(1775,940873120095325166373375016993),(1776,37783396502000237560561704),(1777,1837537373954220104),(1778,123617277286611945135743031),(1779,108203325476538538166509615),(1780,133603213631634),(1781,11437526291494759424041),(1782,13651108587333000773682),(1784,37782510950181812616658984),(1785,1121529912375124149),(1786,1013429227197423769),(1787,1878117049399214171),(1788,227057741840443),(1789,9335174019114847150233),(1790,9335169527060629250201),(1791,1139543762806513837),(1792,136905372737756),(1794,1139547611231649980),(1795,316941969976580762539573641245),(1796,891425031574052344718489354278),(1797,96718677764131257345048623),(1799,136904298946768),(1800,108211921663782136115421222),(1801,2176963526717933445159),(1802,136902151209141),(1803,1121502422705209512),(1804,1121502421631434909),(1805,309521584144435491191459815471),(1806,1121528813467566281),(1807,136904298856652),(1808,136904298856605),(1809,9335174031210683621558),(1810,91276187042908412123127846),(1811,950361788171845811),(1812,1139544311153205436),(1813,139103322177736),(1814,1121531012490952889),(1815,1089998668676251814),(1816,309514329703889416103032922159),(1817,500916249596007452945182734355896176640080),(1818,1139544311555612853),(1819,7627107077052457967525339045756980),(1820,316947410622438425180424880170),(1821,7261399777570449922909246547361830),(1822,13208337187768711635017),(1823,37783101250491923128770592),(1824,101167352111273),(1826,7626810005901326202649757012918300),(1827,9150404801458388541468),(1828,111830250545370408986271794),(1829,9298276025712023183453),(1830,138553095626845),(1831,29319735037954830299922472),(1832,85770296107069),(1833,12987588805058301231136),(1834,136345952133207),(1835,100063678832697),(1836,138548934877277),(1837,911161652310523858267926855728),(1838,131955220553809),(1840,1080987064529297504),(1841,75264635291046463315312792),(1842,83567246254135),(1843,100065759207481),(1844,83568722632727),(1845,83569393999959),(1846,34155622684767196247613472),(1847,1139547609419391129),(1848,76473745663672971553325268),(1849,15033958529),(1850,9335137985368885264541),(1851,136343804387383),(1852,139104126632042),(1853,37782510954696409776373792),(1854,8633923006042299809964),(1855,136351656190009),(1856,792356585258650822265140641824),(1857,9298239962829606625341),(1858,138542827675707),(1860,806214708352221243),(1861,85766269542459),(1862,12282282041),(1863,6491118844265341811969377731731488),(1864,38689205319406831163392032),(1865,53174231592875126823705870541974265888),(1866,37782510950181813489213480),(1867,138542827675677),(1868,9298275991627162460221),(1869,828761847775830152),(1870,9335174031210683146397),(1871,36574175430877293685628960),(1873,4722884448507866341431),(1874,85768417058849),(1875,1121529912375025817),(1876,113643491624268673533354039),(1877,13208332681419566997542),(1878,8855491110951476633678),(1879,9150512902143969075257),(1880,1121530463137374361),(1881,109411734719758510718410799),(1882,7600761173241754034209),(1883,1139547610493157490),(1884,9003105606937009922230),(1885,1121529913448792245),(1886,7084252339178893434944),(1887,108203104088588605979025455),(1890,14942254543110431457290),(1891,8633945489401927565418),(1892,1085473625149341853),(1894,7626800101776549144912080545464376),(1895,886401642303803698614343491631),(1896,9335174025712856735933),(1897,9150639005135377129515),(1898,9335156016812576481457),(1899,128655343083563),(1900,9335151511563211907253),(1901,1094498966950027442),(1903,138554572284001),(1904,8855491099955487432747),(1905,139101174407321),(1906,1139516820140916889),(1908,1085473625619202216),(1909,7896044216647773003834),(1910,8855301930079440609313),(1911,8855473044873370263623),(1912,9150422813660022513722),(1913,1139547609419407541),(1916,9298275989428407902297),(1917,9298275991627162722397),(1918,9298086840441269624910),(1919,9298239962829606887517),(1920,9298122867041077305433),(1922,1085473625350668445),(1923,8486186877131357364311),(1924,7600761203479598972961),(1926,8855139800492855271457),(1930,8486470663288825249975),(1931,316946805790553200696800821280),(1932,7140032177226632102028646422396960),(1933,136345952133145),(1934,9298253516514879037623),(1936,9298212957725321977899),(1938,5111781311528574055189792292536382),(1939,127008090284239),(1941,9150593985088197378200),(1942,316949224232528776009641082936),(1943,8265123232005697019962),(1944,5132051341127000919071551087108270),(1948,316950433269073898224575283262),(1949,1080994214576505000),(1951,1080970025790529710),(1953,1035929081647317160),(1954,76171476923427309207920729),(1956,1080992568866095151),(1957,7895909108658951888924),(1959,127005942538386),(1960,309521584070648511599563440190),(1961,12349530269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574513,get4 s2574513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24aa0b7c0250e25 0x11c410c8cf918fe 0x16542af8d770506 0x1b9437983ad0642) (w 0x98c4198f2d15d6 0x15423f801302de 0x3d40f081db037a 0x156a0dac4a5025a)) (q (w 0x1d5c1a98a5f02ae 0x27cc236824d088e 0x1fac2af8d770506 0x1b941d683c70b2a) (w 0x18544198f2d0bfa 0x1e6c39e80a704c6 0x9423f8013036a 0x78c0ed81bd00aa))) (q (q (w 0x129409680f503c2 0x1c9c391871f0e52 0x44c698825a80ab 0x3d60128281050a) (w 0xa044fe89d704b5 0x20cc372807a825b 0x3d40de816f04c6 0x386c293407b8e46)) (q (w 0x5be25285950a5a 0x17cc35280ad1c21 0x2b62b586630cc2 0x1b94238832102dd) (w 0x20cc1d683c90d8e 0x1cbc3cb81b59e5a 0x165213ec1bd0f32 0x1abc3728325015a)))) (q (q (q (w 0x20cc1e483c11252 0x1ef479680ff1b76 0x1fa40538739103a 0xe941a98290815b) (w 0x27cc190816f0566 0x1b9479683ad08e2 0xd0c5ba416f9066 0x12c425785690ad6)) (q (w 0x20cc379893f106a 0xd0c0a08e5a84ff 0x100c2da83730ad6 0xf04238846d0642) (w 0x3fc13f83ad0792 0x1d54053873b0456 0x20cc49486f302de 0x2ae41fb427f9b76))) (q (q (w 0xdc631d88910412 0xe921e0c3530749 0xd641e4ca851356 0x9f413f80ac887f) (w 0x78c0ed81bd0996 0x354288853f03c2 0x1c3c06c801301ea 0x9402a807b0a26)) (q (w 0x34a03dc7290e46 0xa14126824911ae 0x9403d80d38502 0x364678870e81eb) (w 0x1c3c06a81b484ff 0x1cbc3cb80a70262 0x32a0dac1bd0f32 0x98c18d8101075a))))) (q (q (q (q (w 0x9403d827f036a 0x78c0ed81bd0026 0x32e39180f503c2 0x4042388a9d0505) (w 0x29c1d68ef9049a 0x76c0f181e10b32 0x1b1c37280d3037a 0x34fc3d182631bf2)) (q (w 0x1ec01280cb1016 0x11c46b5846e8197 0x24a429683210e3a 0x4e406c84a51b76) (w 0x1c3c389871f050a 0x2b43cb40d38e46 0x24a40b740ad8fda 0x36413e871f1b76))) (q (q (w 0x3540f181bd0e1e 0x2b439180130a26 0x76c0f181e101aa 0x1ec26580d3037a) (w 0x36400985110a7e 0x15406585130e1e 0x963938729004a 0x100202ac50f1e39)) (q (w 0x12641d5407b86b2 0x31d45dc8b26815b 0x145403e80811776 0x92065c013004a) (w 0x32e0658013092e 0x2be2069c113157d 0x156a06cc00318ee 0x5cc1d5849d1b86)))) (q (q (q (w 0x141ad8c6f175a 0x15409680d981b2 0x145c01280130196 0x341c0dd40f5804a) (w 0x304156810199c6 0x1d40028af9164e 0x94009816f9b1a 0x9428b80f50196)) (q (w 0x36340b780d8804b 0x3661d68aee8197 0x1c8207ac92d0049 0x3d41ca416f88ea) (w 0x352a07ac0250a12 0x21ac04141b58826 0x7444438d8d018a 0x3c1400980f5004a))) (q (q (w 0x942848025110e 0x23ea009c0250a1a 0xa0c572828103c2 0xb72012c0130482) (w 0x3cc428880fd0142 0x4c12080251af6 0x29c0ed8c3e804b 0xb74120897b171a)) (q (w 0x4c120802512f6 0xa0c5728d8e804b 0x4c01285130482 0x3dc53b80a681eb) (w 0x35ec23f8b11026a 0x143407a851302e2 0x960098241004a 0x2e6c05340f5872a)))))) (q (q (q (q (q (w 0x784062869481ef 0x1c3c02980f51b1a 0x1fb2012c013004a 0x31640487d3076a) (w 0xa1207ac4b50f41 0x33ec05341d18296 0x1f920edc8cf1b6a 0x2a448e41e38816)) (q (w 0x224c66d427d8526 0x9213fc40b1992 0x4a012c01303b6 0xb72012c02502ca) (w 0xa0c1408d8f03c2 0x14a0b2cdb50482 0x76e012870f092e 0x78621c8251160d))) (q (q (w 0x94287816503b5 0x127c63741db8026 0x1c3c029869506b6 0x76c012850f02ca) (w 0x14e42e240538026 0x10e4128846f0506 0x9428b805282cb 0x1e7a012c0250a12)) (q (w 0x1e8c3ce87991ea2 0x1d042528c4680a7 0x207c77c88230dca 0x76e1f98833078e) (w 0x3c9216ec32b18c1 0x1eca18dc45519ee 0xc6a1cac7b71ea2 0x31c218dc02518e2)))) (q (q (q (w 0xe543d84497804a 0x322c18d43958f5a 0x1d042b088308637 0x1b9439f87450e76) (w 0xc6e18d8d62893b 0x76c41981d70939 0xc6c1ca845519ee 0x76e012845519ee)) (q (w 0xc6e3c780990e5d 0x26545a181351465 0x5c44ed89e51ace 0x5c44e688c6826b) (w 0x76c09ac135093b 0x127e28c879083b7 0x1cbc0eb882f0656 0x21743c7879d0f32))) (q (q (w 0x1c52274c02504c6 0x1ca465387130e12 0x13ae0ed80250e1e 0x1ccc2adc2211bb9) (w 0x146445c87910f92 0x20cc3258f170242 0x9427581db09d2 0x1cfa275c45519ee)) (q (w 0x1ec4405879d0ab6 0x13a4419864b09d6 0x31ba0edc02503b6 0x14274cb2f1396) (w 0x1403a8db089d7 0x1044cd41db83b6 0x76c275802f12d2 0x2364493800483b7))))) (q (q (q (q (w 0x156e79284eb83b6 0x15961d28b3f139d 0x1edc3d987a70ac2 0x75469285288ceb) (w 0x21540c2832d0b22 0x19d40a18e6d10c6 0xf0c1de83b5075a 0x20cc363864b0e1e)) (q (w 0x198a341ca4912a6 0x12c42778d91149e 0x14b42958d4d1a7e 0xeb433a44ef8286) (w 0x11742774675876a 0xf0c1de868308b2 0x19d441986c70e1e 0x11660128a4912a6))) (q (q (w 0x35c440385650189 0x1154524895308b2 0x322c2ad83ad09d6 0x227472240c5826a) (w 0x82a09ac14319da 0x106420a86f101ce 0x35c411085b50b26 0x73c09a880b0fee)) (q (w 0x1c3c029839507e6 0x17f441986f30dca 0x314012885d0c2a 0x16540548b66826b) (w 0x129448e85610a92 0x11663d687b70f66 0xeb41da86eb0e31 0x16ca09ac0c5026a)))) (q (q (q (w 0x88438485610a46 0x2082275c7fd0ff2 0x198c04f8ba5043a 0x13ac42083750cc2) (w 0x7540e7832d065e 0xfcc6d98a1b0de6 0x1d44b444eb9066 0x1b9404b8e4509df)) (q (w 0xe54029883309d6 0x9406281351ac6 0x40e081820a89d7 0x10542c985b30de2) (w 0x1bcc2fe81cf0832 0x18541f98d910dca 0x201c6b887f71066 0x941ca880b0442))) (q (q (w 0x3146b1805309d6 0x9d4110879e80a7 0x15221cac58f0ac2 0x13ae3cf8ecd108e) (w 0x8840a28b4b0b69 0xe5427587091666 0xcf41e183bd17da 0xed438c83ad074a)) (q (w 0x20cc37986e50c96 0x2d521caca4912a6 0x377a275c1bb0086 0x1fe41ca82210ac2) (w 0x116448e87fd0f32 0x1b9437989530d5a 0xcf44198a490e06 0x13ac05483a90526))))))) (q (q (q (q (q (q (w 0xed438c83ad074a 0x3140298d63004a 0x20fc28987fe872b 0x2a41ca87f7100e) (w 0xe941d4829309d6 0x14c1d683b50e32 0x14e06281351ac6 0x21bc27385110f5d)) (q (w 0x36ec0ec87a51252 0x1eb43db878f1a0a 0x14b41978342826b 0x1b1c25288411486) (w 0x3cb40ea87291066 0x4d40a1871f072b 0x1c3c0d1802500ba 0x4d60ed80c51ac6))) (q (q (w 0x36ec27380cd07fd 0x1e3c3d781d91e5a 0x127a0ecc7ad0f6e 0x228a1ffc7991a0a) (w 0xcbc0a3814517da 0x1c243258419082a 0xffc4198a1b1b66 0x3cb4138839487ff)) (q (w 0xffc42f43958e3e 0x4d428981d9072a 0x358c29f805d0346 0x940ed80c500a6) (w 0x18e438f405d8e46 0x12062c14308ba 0xeb41da8719175a 0x125a029c05300ba)))) (q (q (q (w 0x1c2a02ecd631916 0x13942e3413583ae 0x1b1c2af8403199a 0x86441988411436) (w 0x73c69241d99cda 0x2154666832d03aa 0x39b432586c710c6 0xef41e181431066)) (q (w 0x9438a871f03b2 0x14e029805d0e1e 0xed40ecc3a50e31 0x31438741db875a) (w 0x4a436a8208818b 0x9b431385fd0e26 0x50c7968615037a 0xffe03a8754872b))) (q (q (w 0x31404b8395000a 0x239438a80530e1e 0x14e391802500ba 0x17cc410810b1485) (w 0x73c1ba8663174a 0x1b1c796884103aa 0x286c196832f1066 0xd4c2ac40c59b66)) (q (w 0xea413e84ea872b 0x1c640028bad03b6 0x1c5406283ad076a 0x31638f87030d5a) (w 0x31213ecebd0f51 0x316012805d11ca 0x1ebc3d48d550f49 0x1bc169806a88b3))))) (q (q (q (q (w 0x1d40d980b91b62 0x6f4002803f0076 0x14c06283b51e5a 0xbc4cd405d80ba) (w 0xbe38c80050082 0x1eb4002809707fd 0x14c062802f00ba 0x14e3938723004a)) (q (w 0xcbc1b3817f1b01 0x9d450d8e911072 0x102c6768e071b9a 0x1a34419864b043e) (w 0x157202ec26310b2 0x34e20bfc17306ba 0xb4e1b1828d06ee 0x26721aec3451bd9))) (q (q (w 0x141c02942d385a6 0x5cc382855c86cf 0x75c4dd43ff800a 0x20cc3258b4688bb) (w 0x127e28387ae892f 0x1c22adc1931801 0x1e92162c2c50592 0x4bc3a4456598d2)) (q (w 0x20ec131879f0f2a 0xbc4e7412f8e32 0x1d4097803f0716 0x2394002804103b6) (w 0x11fc1ff402f917a 0xbe029850d005e 0x4be01f80410ab9 0x1c2a017c367005d)))) (q (q (q (w 0x3a9438a41db8132 0x94002807506cf 0xf54593402f805e 0x145445943ff909a) (w 0x251c39945c787fe 0x55c229874d0f22 0x7ac0dd87150e32 0x3d3c03c81bd03ca)) (q (w 0xffc2e380810a2a 0x8221ffc0030182 0x95c2e145c790ea 0xb44fd4639944a) (w 0x1a0e4c5884c8ceb 0xa444db8a711989 0x2d5234ac84d19b2 0x8440dd46a98006))) (q (q (w 0xa9c53686950d52 0xea41fe83510036 0x19d41ea83a50da2 0x1c621ffc3ff109a) (w 0xffe1ff8695931a 0x21341ff83d51825 0xf34462858887ff 0xd643688c251aee)) (q (w 0x162633a83ff109a 0xe941d483511651 0x146a355c84d1356 0x310a364c02d0056) (w 0x143423f85890006 0x6e22c4c0810d92 0x120c250850919c6 0x2b1c59382ad06b2)))))) (q (q (q (q (q (w 0x162633a85890182 0x21341ac8a850d55 0xac0408c428d57 0x19d42c486ab0006) (w 0x2ca22c4c5890a1e 0x26ac1d283a906a6 0x11443df46ab909a 0xc60d46cb8fba)) (q (w 0xa2c27d8aa28dab 0x1f8422887c28dd7 0x24c643870c88a3 0x1bac026882904b2) (w 0x5ac4f78201075a 0x6ec08383a90c92 0x6457c81bd118e 0x21343878d89002e))) (q (q (w 0xffc4f1828f0006 0x144422886450e2a 0xac2c486750d56 0x1b242c485110d96) (w 0x96633a85890daa 0x38429e830708dd 0x8040b580a702a6 0x646c48645020e)) (q (w 0x1aac19b80170376 0x96433a83ff109a 0x19d42c486d50056 0x3040808f4e81c3) (w 0x2c9c1e68363055a 0x2b1c0018589109a 0x384284867501c2 0x4060bf800501c3)))) (q (q (q (w 0x54e4fd851108fe 0x213408083c908fd 0xe52080c15306b2 0xd4c4cc41538af2) (w 0x15720bfc3311176 0x14100c17306b6 0x966080869501c2 0x96612c851108fd)) (q (w 0x1a544ce835b0009 0x406080825901c2 0x140a12cc5190e09 0x25cc28280a50236) (w 0x213421382e906a2 0xffe1108712872b 0x29408d896b1419 0x1412228c4271606))) (q (q (w 0x109c58184511086 0x1f1a170c84d05c2 0x22f2228c7d708a6 0x162634a850381c2) (w 0x1412c831f0755 0xb4a12cc58901c2 0x964459899d0082 0x38607081010a06)) (q (w 0x12080c2c70561 0x14a212cc483158a 0x140c4e942c78286 0x26ac1818b028a07) (w 0x1926236858987aa 0x38607085150a05 0x2a14372833d0dfd 0x172c1d689ab0b2e))))) (q (q (q (q (w 0x2b0c1744503909a 0x25cc53883948ceb 0x22ea1cac9e9109a 0x1aae19a8331138e) (w 0x250a364cbe10a51 0x24e44df46cb8b96 0x1bfe237884c8ddb 0x1e8a380c0b310cd)) (q (w 0x1db648982330102 0x2e844d583591509 0x346c426476f879a 0x395a37fc6ff13a6) (w 0x56c433477181c2 0x1bfc235884c8ee7 0x213237fc84d1372 0x1bfc4e9477591e6))) (q (q (w 0x114c3e446ff93f6 0xeec39947938e32 0x1f66049870c8f67 0x11fc545835b1269) (w 0x1bfc4268a9f0a2a 0x1fe632287148fdf 0x11bc42688ad0fdd 0x129436547ef909a)) (q (w 0x3a0c3ab875509ce 0x173c652888f0466 0x1b2e38584030fb2 0x1ff43bb80931051) (w 0x61c365875f1016 0x1fe428c870b01c2 0xf5c28a850b17e6 0x2134238846f075a)))) (q (q (q (w 0x1b2e39387ef0dfe 0x21343bbc8ad08dd 0x144437f46cb8d96 0x1ca4691870c8dff) (w 0x1b2a3f7c5cf194a 0x11ba365c6950dfe 0x1b2e365884d1372 0x1b2c42683d308e1)) (q (w 0x20064c687190dff 0x1d32411c7ef0e4d 0x1f12414c74f08a6 0x27ea3eac7d508a6) (w 0x1b2c426847107a6 0x33e241dc515105f 0xb843ba48438466 0x1dd6285882e85c3))) (q (q (w 0x11fc21383fd1515 0xa34426851113fe 0x20ec400882f0d96 0x20ec3ec87ee9077) (w 0x200442684290806 0x230404087a08fdf 0x1e2c406875d00ae 0x3840c387ef0fae)) (q (w 0x2134214883b0dfe 0x11bc3fc870b1002 0xb8440047d7909a 0x20ec3ba86ff105e) (w 0xb8443d87d685c3 0x1df2170c84d0d96 0x1b2e070877f08a6 0x1bfe39984530e69)))))))) (q (q (q (q (q (q (q (w 0x114c02b88c10f21 0x1e8a39ac6cb0e32 0x1d243cd879d1086 0x11c41ea86948eeb) (w 0xb8234ac2e1109a 0xb8634a884d1c1e 0x1a5642683d708d9 0x208a3bfc3531445)) (q (w 0x1fbe0c387d78fb2 0x213423489b50749 0x48a400c9d305c2 0x21344e982e10662) (w 0x48e4c687191002 0x29aa400c9ab1151 0xf541bc8385154e 0xd644dc8674901b))) (q (q (w 0x48c170884d1b72 0xce44dc8b3a9047 0x48c39182e1109a 0x20be16183a08673) (w 0x1b9c46983ff0b65 0x139c2e585610b2e 0x28243f7870a87ff 0xc0421489b90586)) (q (w 0xb84070884d0806 0xffa2e5c8230246 0x1dc4390884d1982 0x172c39280810e4e) (w 0x1fe419c88230246 0x24bc49e43398e52 0xe521ffc2850506 0x19d41ac83510b12)))) (q (q (q (w 0xb844268339084e 0x26ac34143398246 0xce4170884d0662 0x36e45b743398246) (w 0x213417084271372 0xce41ea846d072b 0xce64fd8123109a 0x1c3a1c6c38d0f21)) (q (w 0x30c409145cb8a32 0x9ca19cc3390247 0x36e44fd45f98bf2 0x19d642682e11372) (w 0x1a0e41487350fa9 0x61c38584030fad 0x19d4426842901c2 0x72c1c6467593a6))) (q (q (w 0x1c6422887d508a6 0x1fe21c6c6cb0f26 0xe544fd44518cea 0x1b421cac45113a6) (w 0x213403d82e31356 0xe544e989fb0672 0x1e7c3b688be88a3 0x173c4ab87a10e92)) (q (w 0x1e8c4b3880e88a7 0x394229878d0ebe 0x212c18189b30fb2 0x1e41d683cd1356) (w 0xce4170884d08da 0x11441c6839513a6 0xe363fc80e1030e 0x21340c3850308d9))))) (q (q (q (q (w 0x5843a185610672 0x1d043fc80e10e5a 0xe3437f87450e5e 0x3861ca89d308a2) (w 0xe3642683d508d9 0x2cb4229c9b108d9 0x213419c838d0a07 0xe544e980e108a2)) (q (w 0x38404089d281c3 0xe361bc83a481c3 0xac2070c12301c1 0x41c438850f0032) (w 0x22cc426833905c2 0x1a54070410781c2 0xff464b83a2872b 0xe5442683d700fe))) (q (q (w 0x41e08389fb01c2 0x1b40398197009d 0xf5c18c83a8872b 0x41c42680e105c2) (w 0x300c49a40e18e32 0x3844c682e5114a 0xce4170884d020e 0x213432482e081c3)) (q (w 0x10fc4e9410781c2 0xb864fd884d0672 0x3844e98427020d 0x1a0a083c2e1109a) (w 0x191438a808100f2 0xb8408386ff13a6 0xb9608784e2820f 0x41c34a85031bf9)))) (q (q (q (w 0x21344e9842705c2 0x386091833901c2 0x1d22083c7d90e15 0x20ca091c72f0126) (w 0x265c3bd42e181c2 0x176c2e9880a8673 0x1f2466d87e688a3 0x2abc66d4503900a)) (q (w 0x140c2ec82748b9f 0x190c31d868d0c96 0x256c3ef46438416 0x23bc28183f70c8b) (w 0x2a5a324c0e111a6 0x1e943db84e70baa 0x1ec43a587a90f5e 0x1754404467581c2))) (q (q (w 0x20dc13a46838ba6 0x39746d746958e22 0x1b9e1318b648d97 0x133237fcac919f1) (w 0x192c326889111a6 0x1ccc0eb86430dce 0xf5c11085d90f8e 0x1f243dd87a507aa)) (q (w 0x98c20187bd0f82 0x384384464381c2 0x1ccc049874c8e13 0x1e941eb83d317e6) (w 0x38455747358f7a 0x1cdc04987508e83 0x3bc2e986d68edb 0x1f043e487c70e9a)))))) (q (q (q (q (q (w 0x8ac44a46d781c2 0x72c49f477181c2 0x3843ae872b0e8e 0x1dc616d87708f27) (w 0x1f843a884e714b5 0x1e7e070868304c6 0x3842ea82630b9d 0x1f5e36e856c8fab)) (q (w 0x1fbe3d482210c89 0x26823fcc1ef1819 0x22245f946ff8dfe 0x27cc1c68446901f) (w 0x98c7448d92871b 0x28ec55b482381c2 0x20de60980049053 0xc241dca1f0e41))) (q (q (w 0x76c38e48439826 0x211616d889483b7 0x188e07080b30c45 0x192c326863b1051) (w 0x20a60de8a868c77 0x3862426c5d70e39 0x2dda42fcda7120a 0x1f543ab48638982)) (q (w 0x3842ff486b8eb2 0x208e11588228bff 0x18ea41bcbad106d 0xd6c0bb463b81c2) (w 0x1d64770877090df 0x211243fc2030ffe 0x38410187ff1dc2 0x43e08780fa911f)))) (q (q (q (w 0x21ba449c0e11bf1 0x16942aa855703de 0x270465f48a5955a 0x144c38748b383ea) (w 0x22fe647870e9173 0x190a460c4511021 0x18ec3b346438e6a 0x21fc1108143030e)) (q (w 0x1c3c28486750196 0x23d41eb84030a2e 0x1154287864307aa 0x1fba065c203106e) (w 0x28a432688d30a12 0x1ea43a881d70126 0x143c06587e50e6e 0xf5c1ea82630806))) (q (q (w 0x32e41b8d6b106e 0x80c4cd835b0105 0x32e41b8d6b0196 0x1424341882310d5) (w 0x1f7c284879e8c77 0x100c28786d70c76 0x20dc28b870f07aa 0x1d342e988228c77)) (q (w 0x2e2a321c7bb0f8e 0x1bc4387875709da 0x15ac2b4850d0a0e 0x72c25285970eb2) (w 0x1d1c3c986bb0dca 0x20cc3ae87550e56 0x98c01288231492 0x1dc4401464d81c2))))) (q (q (q (q (w 0x1434283895d0eba 0x80c32686830ba6 0x13b43ef46438c86 0x12ac3f088a30a0e) (w 0x3cb42b58569095a 0x72c1b985b50b32 0x20cc3c088d30dca 0x174c11580251492)) (q (w 0x1f9439b87510fba 0x26ac31d82eb0c86 0xf541eb80cb1ad6 0x20dc1d682630806) (w 0x3743f640cb81c2 0x18ee0a58cbe81bb 0x145248df715f1 0x1d438d80e10c87))) (q (q (w 0x32c221871d0bae 0x3b22065c40304c6 0x139c4bb464d9b4e 0x384585899a8ceb) (w 0x1eec19587e08daf 0x220c36b845f0de3 0x141c524885911de 0x2bf43f0476781c2)) (q (w 0x7460f981d08f27 0x302c098879f814e 0x1a1616d86848263 0xfda065c0cb0e51) (w 0x38424043f781c2 0x14f44d685c08903 0xcf4240871a8fdf 0xb0c5044823874a)))) (q (q (q (w 0x100c411483790f6 0x1e942ef87c69047 0x257410f884490d7 0x80c2ef875d1006) (w 0x1ea2422c71501c2 0x211243fc7e50bbe 0x211621c84030a1a 0x230e47f8dd30f61)) (q (w 0x208c435887f108a 0x2eb404148458196 0x297439948c58406 0x1cdc63e8a5c9197) (w 0x233607087a90fb6 0x1f6a41dc4031075 0x23663d48751012e 0x240c131883b0e2d))) (q (q (w 0x1c6c1d2833d108a 0x211628388c29077 0x1c72479c28b1745 0x211441148fb8872) (w 0x76c38a48239076 0x21160a182729077 0x22b447fc2cd17a1 0x2bfa484c5730b42)) (q (w 0x15cc2d088c51882 0x1ec2411c0cb1046 0x1552486c5e10bca 0x145c23f89e510de) (w 0x14ce128853290df 0x32c41182510b82 0x2f741414913918a 0x244c4628251124b))))))) (q (q (q (q (q (q (w 0x1f1a489c0cb1046 0x14f2493c7bd0bba 0x279c496ccd31542 0x21864bd88609273) (w 0x24f639185db0e4d 0x2824164808f00d9 0x23e57f843d133e 0x3bc4ae85dd0fd5)) (q (w 0x208a164c2030e1e 0x23142bd89df011e 0x24024a0c9130196 0x10e44a0802510c2) (w 0x208c48989df118a 0x23a430c0e10196 0x2314283825113ae 0x218406588230a26))) (q (q (w 0x2316283893c811f 0x208c430808f004a 0xde41d0408f81c2 0xc1c25d84950522) (w 0x222c5cd8cab08fe 0x283c45281ef014e 0x23c2b986170b42 0x23e06582031046)) (q (w 0x1e9224ac3d31159 0x14244cd48239d6a 0x100c4818481067a 0x218604780cb092a) (w 0x1f6c3a880971435 0x125448188610f52 0x23c1d682630806 0x30b2430c0e10196)))) (q (q (q (w 0x157c387855501de 0x20d435d850d067a 0x1ef41318a49143e 0x75c07087eb1b4a) (w 0x1fc43d5882b0e72 0x10f404783ad0806 0x32c43084391206 0xeb441d8a1a914b)) (q (w 0x100c13189031056 0x229421c843d01c2 0x2296430808f0196 0x141c452882b1199) (w 0x100c4308439087a 0x218604780cb04c6 0x23bc3f58cdb0f79 0x98c2018a49092a))) (q (q (w 0x32c04788a581c2 0x1ec404b8758919b 0x38450d882315fa 0x1ffc0a18bf69227) (w 0x1ec24a0c7af0eae 0x244c466485b90b6 0x230c1d682630806 0x20e2466c08f10c2)) (q (w 0x87c19e8841147a 0x1d4c3f684810fd2 0x230c13187f10f56 0x2334287891301c2) (w 0x230c1d682630806 0x23c065849510c2 0x6e405e80c4919b 0x6f40e387811852))))) (q (q (q (q (w 0x1a7c387865504ea 0x87c57d84630286 0x1f6c3a887e1012e 0x125446687e50f52) (w 0xeb406582630806 0x38443088c3011e 0x31606588fb017b 0x3bb457e88cb0f49)) (q (w 0x3841d68a1b1056 0x230c04782630806 0x32c05e843d10c2 0x53c66940bd818a) (w 0x25dc58080c7014e 0x1a2c61986bd0af6 0x336c10c82270446 0x36941758307112a))) (q (q (w 0x23cc22087530592 0x206424a87bd0fd6 0x100c286870f114a 0x2f4047837f0b56) (w 0x316070851d0196 0x291c2998cc7133d 0x23ec062422384a2 0x240445240c58196)) (q (w 0x32c04780c5092a 0x2c342398e3c818b 0xdac37286ad0aaa 0x210441987030abe) (w 0x1fa440e82eb067a 0x100c28784410902 0xeb42d582630a7e 0x1fb448087f106fe)))) (q (q (q (w 0x31424a87bd0a0e 0x89e07080cb011e 0x1b1c2e084e50d91 0x3cb4419855f037a) (w 0x143c3f4881d1082 0x24043f6822704a2 0x31424a87f10a0e 0x2f404783ad04c6)) (q (w 0x1b5a062c0e10196 0x100c113ca4911de 0x1206070850904c6 0x8646198ed51259) (w 0x249c40182db112a 0x143424085dd0592 0x23cc06580bd0806 0xdfc22083070602))) (q (q (w 0x3840628455011e 0xd6c056812e8903 0x98c11382030106 0x120407084551202) (w 0x88a113c0c50806 0x31422a850d042a 0x20ac05e80cb044e 0x23c11380cb087a)) (q (w 0x267c2bd8bdc842b 0x240401282510506 0x89c21e882b042a 0x115406580bd011e) (w 0x1d9a05ec0e1018a 0x143c28384551202 0x23c1d682630806 0x2f638d80bd018a)))))) (q (q (q (q (q (w 0x55c474851708fd 0x3bc2fe870f0412 0x369466d88950d1e 0x3841ea87bd0fd6) (w 0x13042868f42818b 0x1fbc0bb859f042b 0x23a42aa818f06b6 0x30cc101850908fe)) (q (w 0xc1c18080cb0ae6 0x2f41ea837f0882 0x17f41054223811e 0x1206077869f044f) (w 0x208c299c32b1dd9 0x384486846308be 0x1a2e24089408b3f 0x145c23f8b0b0aa9))) (q (q (w 0x1a4c448868b0e1e 0xf741d682230b3e 0xdfc6198219018a 0x23c05e83d50ae6) (w 0x88e07084030196 0x1f04784848108c5 0xdc4349448181c2 0xcac786468b81c2)) (q (w 0x384240846308be 0x178444787c28903 0x34ea240c68b0902 0x14dc76c886f03ca) (w 0x12f464c46c98ae6 0x1c3a36bc0a708fe 0x88c29b84810d92 0xeb41018403018a)))) (q (q (q (w 0xdfc619821907ba 0x2f41ea80cb0ae6 0x142410a40c5811e 0x7143c081bd16f2) (w 0x118c34f8655160a 0xeb43a880951132 0x8643ed82630806 0x32c2b9837f1866)) (q (w 0x2f41ee873707aa 0x85607087a9011e 0x50c111cd3b0e1d 0x7143c082150fc2) (w 0x1a7c32a8b05037a 0x1ea444c88e308c6 0x8641d682630806 0x32c2b9837f1866))) (q (q (w 0xf7439b8751012a 0x2f41ea80c50fb6 0x1e4a240c0e1011e 0x1eec3ed84810a6e) (w 0xeb41318403018a 0x32c05e808f07aa 0x2f41ec80cb15fe 0x129c16040c5811e)) (q (w 0x1843318329052e 0x285c4408275174a 0x11402385070fda 0xdc432586030112) (w 0x1d4c3f487ab0126 0xeb413187bd0e72 0x8641ee857307aa 0x3841b8404781c2))))) (q (q (q (q (w 0x141c345859e80c3 0xf742b983ad008e 0x397423040478432 0x1843498db101c2) (w 0xeb402385370e3a 0x8641ee857307aa 0x1f840a188b8808f 0x98c3d4821511c6)) (q (w 0x1d4404a8219075a 0x11c3ed83dd0e6e 0xdfc619844105d6 0x32c062850f0ae6) (w 0x23c05e83d50806 0x114044406181c2 0x42427a86bf0c1e 0x24a425189511786))) (q (q (w 0x1a7c34c8b790c0e 0x29c66480c703ea 0x14dc5cd824b0fc2 0x1cdc3a8809500c2) (w 0x86402387bb0fb6 0x143c2208c3305d6 0xf541bf85ab0806 0x2f41ee80cb0ae6)) (q (w 0x2bfc06284cb011e 0x32c04780bd07b2 0x11e0708820808b 0x23d440885df0f6d) (w 0x143442e8a1e80c3 0x5c45374089867a 0x327c221408f8d36 0x3161c68442817b)))) (q (q (q (w 0x142423f80891515 0x18420187910f36 0x23c3b08a1c8113 0x11fc545850d067a) (w 0x3141bf80890a12 0x38403080450806 0x2a2c23986848113 0x17fc379833d0d72)) (q (w 0x1e3c3ce82330eea 0x1e443cd87a30e92 0x61c56740c580c2 0x1bd43d740cb81c2) (w 0x18406587b70f62 0x3a7c74c40cb81c2 0x8560708e8305ee 0x1e94160c5cf0f5d))) (q (q (w 0x100c3b080cb042a 0x2eea065c0e100c2 0x32c17bc1711646 0x31428b870f088e) (w 0x110c0448403008a 0x38408382c08197 0x1cd417b80610ec2 0x115428b80bd0196)) (q (w 0x11404480c50886 0x26a432140bd8806 0x32e0708a8b06b6 0x18405e847f011e) (w 0x100c0228089018a 0x2f631687c8811f 0x2392160c1070e29 0x2a2217bc3d71826))))))))) (q (q (q (q (q (q (q (q (w 0x3ce450f86bb0abe 0x23a1b8c2db1492 0x11420180c505ee 0x2a52044c0890886) (w 0x110c044808f86f2 0x31602287128113 0x3cb210ac2150d29 0x1ed43d887ad0672)) (q (w 0x26a430a8655042a 0xf5c6f480e100c2 0x1c3c03e8c9f075a 0x141c22184470a26) (w 0x224287808f018a 0xf5c16040618886 0x110c0478061193e 0x2261308dc480c3))) (q (q (w 0x173a030c0610e35 0x1e54201850d0ec6 0x384022879b0f22 0xbde0708370842b) (w 0x35445086a10501 0x1de410a879d05ee 0x1e8c3d085d30026 0x100c3ca87910f36)) (q (w 0x8560708061008a 0xbde6698a630a79 0x28cc0b68c6b0341 0x54407e80a70476) (w 0x327c1eb804b05ee 0xc04183835b15d2 0x326c04784471516 0x18410a8cbb0a1a)))) (q (q (q (w 0x1264590404b8886 0x2b454541a18742 0xde41e681a0815b 0x23bc5858443015a) (w 0x1544d484031492 0x1a0c460405581c2 0x32a02ac055015b 0x11fc04780e10026)) (q (w 0x100c02580ad00aa 0x1c6c2218061042a 0x3cb40e5872e8097 0x27cc3b183ad07ae) (w 0x1e743bc80e10a26 0x2b400987a10f32 0x15a40b3405581c2 0x6b42558183006a))) (q (q (w 0x2cc49f8981106a 0x1cfc3fb87890396 0x185431b83ad1012 0x8dc2db40cb81c2) (w 0x15ac2b483430cc2 0x20d43aa84af0962 0x20cc3798f2d127e 0x379c39d416781c2)) (q (w 0x11cc38881a18396 0x85607087030d5a 0x854271820f0aad 0x59c0de828113be) (w 0xeaa0b3c9a90806 0x11cc24882931616 0x2c2c545420f81c2 0x83c3fd421581c2))))) (q (q (q (q (w 0x59c065420f9b6e 0xeb44d485130a7e 0x1e340d08f2c8197 0x83c06587fd1016) (w 0x23bc356821508e6 0x1142018a490e06 0xc1c289870f05d6 0x4c4d4844705fa)) (q (w 0x110c1eb83ad015a 0x141c02a8c9f01c2 0x23c223804500c2 0x1c6c221804b0a1e) (w 0xf543bf8c9e8027 0x1ca2009c4430026 0x1c8a022c7150bb2 0x304463404b8baa))) (q (q (w 0x1866b5880e80ab 0x312047ca1f0fd5 0x4e00980ad80ee 0x18cc60b81571301) (w 0xcf438183a50aba 0x1eac3f48783011e 0x1342065c0e108fe 0x59e3e487c11d5a)) (q (w 0x1ccc04c8b1f1555 0x1ef43d287c30efa 0x3743f941a181c2 0x83e0a18bc281bb) (w 0x8560708c1908c9 0xe9211bcc410b41 0x27c217bc37906fe 0x2cc3c44371838e)))) (q (q (q (w 0x22cc053438d8fee 0x3b7c73087f28743 0x2e445078d9687b3 0x1c0a230c379070a) (w 0xa9c002448181c2 0x12544568bad0752 0x177c39344918026 0x208c36544a78e2a)) (q (w 0x13d607087bd0f8e 0x3a7c3f68a671225 0x3844818a1f067a 0x1ffc44287ea8b3f) (w 0x100c0d281c70b3e 0x38420185ce8b3f 0x1d5c04b87ea8b9f 0x167e481859f0b9e))) (q (q (w 0x17fe19580970bf5 0x3843ae88090fe2 0x180c2cf871a8c07 0x2bf22cfc9030806) (w 0x1ec450f833d14ce 0x167c3d487af0f56 0x100c27a89030806 0x167e38885090922)) (q (w 0x1c0c09c848706e1 0x1efc6cd8823156a 0x1ef43d287c70efa 0x286a301c0e11206) (w 0x3660708a1f01b2 0x71c05988b704f1 0x36606c87208c0f 0x25c3d7462d8806)))))) (q (q (q (q (q (w 0x18b42e786438eae 0x1c6c48184030196 0xc1c286870f0c06 0x11fc58784410602) (w 0x32e2cf84910026 0x23c19e8a671e59 0x1fc43f488d50fda 0x364047c0e11206)) (q (w 0xf0c5f540d99206 0x209c13a8599045a 0x1a5c0a281470caa 0x71c6648bc30d3e) (w 0x1f743f087db094a 0x3643a887e50f52 0x190c04740d99206 0x236448184030b9e))) (q (q (w 0x2c3c22082eb01b2 0x32c27a801308fe 0x23e20184910b3e 0x1e0c3bd85ff0f11) (w 0x32c27a808f0e8e 0x38424889030806 0x193a047c0c51352 0x1df46cd885506e2)) (q (w 0xdc2065c7bf094a 0x1c7c0598727094a 0x264413c864f0e46 0x1c3c4618837132e) (w 0x141c2898435115a 0x1c54009808f0a1e 0x20dc08340d98e22 0x1c540098435115a)))) (q (q (q (w 0x23c289876101b2 0x3abc06587c281b3 0x329c30340cb8f8e 0x8b648188090fee) (w 0x207432780b306e1 0x71c44288550fd2 0x32c201822d0e4e 0x1294107422d9206)) (q (w 0x1e2c3c187850f12 0x1c3c28380cb045a 0x23c28784030a26 0x1ef2065c0d91206) (w 0x3a9438e420f9046 0x32e38a80d90196 0x23c06585130ec1 0x9043b4408f815a))) (q (q (w 0x4c062808f015b 0x32c45ee8b928197 0x15ec4cf40d98482 0x8b6284824101b2) (w 0xab457c8d071b51 0x7cc002810d0992 0xa0c14080c310f2 0x904284822d00fa)) (q (w 0x30e00980c5011e 0x110418083071271 0x11fc17b851b1b7e 0x30c0098241115a) (w 0x30e062808f0196 0x20dc065c9d7133d 0x145c284822d8516 0x20dc4cf43718482))))) (q (q (q (q (w 0xdc423f8dbf0516 0x31412080c311e6 0x36aa061c013011e 0x138426b8da90a9e) (w 0x12460708a1c86e3 0x144c120822d1159 0x31404780c30a0e 0x9044cf422d8026)) (q (w 0x138c07c824115a6 0x2c3c220830705fa 0x30c1b88dbf045a 0x1dc009808f018a) (w 0xf54484408f818a 0x8b606d8a828187 0x145c23f8b0f1869 0x23c0618573018a))) (q (q (w 0xdfc23042fd8026 0x1ef448681a086e3 0x36c472e82148343 0x1c3c38e8ca7121a) (w 0x130466a8b78842b 0x9141808215014e 0x110410c85bd0486 0x31420183711866)) (q (w 0x4c04780c30ae6 0x2d14619421585fa 0x23c2b980c505ee 0x185c50781f10026) (w 0x15cc061821507ba 0x30d20f8c013011e 0x145c0618d8708fe 0x3140f8876101aa)))) (q (q (q (w 0x356009808f0ae6 0x30e00980c3011d 0x2cc50b81db11d5 0x329c3c187ab0fd2) (w 0x36c4471871483e3 0x38465383ad03e2 0x141c10c87610e1e 0x283c1ee85130806)) (q (w 0x30cc1218245014e 0x314061850f05ee 0x23c009857301aa 0x7bc07b89248187) (w 0xc1c5ae8617141e 0x30c29b82411b56 0x4c0478573018a 0x15cc5ae82368187))) (q (q (w 0x23c0618aff087a 0x31cc6bd408f8026 0x30e64d869b13be 0x31402ac0550009) (w 0x323c00240d5811e 0x30c0b880d50a36 0x2672061c08f018a 0xd6c10082590932)) (q (w 0x30e04780c30006 0x35646380170939 0x35207bc2451b81 0x314061850f0a26) (w 0xd6c02a40c3811e 0x6da02ac5731bae 0x15423f80f714e6 0x30c0628c5b02e2))))))) (q (q (q (q (q (q (w 0x3372009c013011e 0x15600983a505ee 0x23e0da896114bd 0xe62061c0e11059) (w 0x38423340c581c2 0x3de070846281ab 0xfd20dac0e107f1 0x38423241f181c2)) (q (w 0x856070845e8403 0xe7a11bc0e10739 0x3841cd425981c2 0xdc607083fa85fb) (w 0xc4a188c0e10621 0x38418a431381c2 0xe660708914862b 0x238a1cdc0e11435))) (q (q (w 0x38450c439d81c2 0xfd60708a56873f 0x20d21fcc0e114b1 0x38430a43fb81c2) (w 0x11860708a4888bf 0x1742231c0e110b1 0x38452a446581c2 0x12660708b1488cf)) (q (w 0x2c4a264c0e115a1 0x38415044e181c2 0x13d6070883c8543 0x2eaa12ec0e104b9) (w 0x384575454f81c2 0x16f6070883e8b3f 0x25fa2e7c0e10c35 0x3842fd45d181c2)))) (q (q (q (w 0x17fe07088408bf7 0x3642301c0e10c49 0x38441c460781c2 0x186e0708d928c2b) (w 0x36ba312c0e11569 0x3846dd462d81c2 0x133607084cc8c87 0x21a2327c0e10ed5)) (q (w 0x38471f468381c2 0x1a560708ab68d17 0x38e234bc0e11c0d 0x38473d469981c2) (w 0x1a860708c3a8d37 0x339a35cc0e11191 0x3845eb46bf81c2 0x1b2e07088248d93))) (q (q (w 0x3a7a37ac0e119d9 0x384736470381c2 0x1d860708ea28e6b 0xfca261c0e10985) (w 0x38479643f381c2 0x12e607084b88ec7 0x24fa3b3c0e11e31 0x384525476981c2)) (q (w 0x9607080248ed7 0x1162017c0e1005d 0x384029445981c2 0x1dd60708f1680a7) (w 0x172292c0e10a49 0x38424b405d81c2 0x1564dc805481c3 0x8da24bc4c117b5))))) (q (q (q (q (w 0x1a8c558477f8cfe 0x1e4e0ca8b828d47 0x1fbe59883df08d5 0x15d43f785350b41) (w 0x14d63928b3107be 0x10c42138c9b1561 0x12fc45647ef8ae6 0x15cc3f783d50b42)) (q (w 0x1d5411587988fdf 0x1a8c4828c90901f 0x326c50589b90026 0x11424b88890a16) (w 0x125e39285350fde 0x15dc2ce89fd014d 0x11464d8da71562 0xf541ef87250fde))) (q (q (w 0xf944d18535092e 0x1f4224bc535092e 0x1f2a227c2db089e 0x1ca229ac7dd18c2) (w 0x7dc571404b8096 0xefc1e286628d47 0xb6c0778602877f 0xccc40688ba878b)) (q (w 0x77c68185a48c07 0xc8c20382009043 0x209662084c49047 0x1c1600187051339) (w 0x20b632a86271d1d 0x27c0df821b04e5 0x2c407380ed0bde 0x189c09481270156)))) (q (q (q (w 0x85212fc25f0caa 0x17741da84631106 0x11b448f806c9067 0x20de18189b2906b) (w 0x1cd241cc8d308c1 0x3bc233473584c2 0x20f6119808888cf 0xd2e053834b1965)) (q (w 0x1242371c6e3139d 0x7740db483f868a 0x21661a283709083 0x16940cac1950b85) (w 0x3cc51748618afe 0x21a66a4870e81e7 0x15466c8a7f08d5 0x21be2858509074a))) (q (q (w 0x1e72442cc6b1261 0x178c391488f82c2 0x226638a850b112b 0x229640185df0f5d) (w 0x1fea45bc8f90f4d 0x39cc3d685df1362 0x39cc1ef84a69183 0x39cc2348b309187)) (q (w 0x15c3bd48c39186 0x15c3c548c78e62 0x230c54f48c98e86 0x42c08148cb9ce6) (w 0x61e0c383388207 0x7c219cc4271681 0x13944778b030806 0x2cd433e83450cf2)))))) (q (q (q (q (q (w 0x22dc19c887f05b6 0xeb402289ab1182 0x229444c886b1ce6 0x19e621a8bbc83e3) (w 0x19e4283850903e1 0x39cc39288cb008a 0x1144618bd083e3 0x129a0f8ce7303e2)) (q (w 0x39cc0f8853f092e 0x129e44a871483e3 0x124c23f41f183e2 0x21ae027806c8cfb) (w 0x11b243fc40319b5 0x222471548958872 0x7c42538e731113 0x14045b94045808a))) (q (q (w 0x129e1708b2a83e3 0x1c4c44ccd0f0e41 0x1ae43bc48a5916a 0xfda45bcdd10f32) (w 0xd1412c48c1868a 0x1e5c37787529187 0x192a465c0450f56 0x236613a88cd85c2)) (q (w 0x238e6d881db0f55 0x23ae2bf8c6b0b49 0x1e9247ac92908c9 0x104c34a48f99d5e) (w 0x96633f82588d2b 0xc4247dc143094d 0x30e4230444f889e 0x24261498e2e9207)))) (q (q (q (w 0x227a486c9c308c9 0x3da489cd1117e6 0x6640fe49158812 0xb2c43549258b3a) (w 0x7bc75d42cb851a 0x249e35e846490d7 0x139c2ea82e114a5 0x24e65af8616925b)) (q (w 0x24fe44281111b05 0x43408b8cab1109 0x250e01a85ec9283 0x3524a3c1810bd9) (w 0x15fc65849518656 0x33c2594955814a 0x255e0d38e088967 0x385a4adc67108c5))) (q (q (w 0x25865748da717c6 0x331c63584f901f9 0x243616d890c89f3 0xde41fe804106bd) (w 0x326c76d8e7c86bf 0xde60b680a50a0e 0xdc222cc91908b1 0x1df43c3834505b6)) (q (w 0x20e42db49198f02 0x259e76b812a9073 0x25b61d783b30cc5 0xa02362c95b0d89) (w 0x17ea4bdc283191a 0x118a4bfc5d7083a 0x20e23bfc2990efe 0xf4c3b748398442))))) (q (q (q (q (w 0x201420987568edf 0x249e49384d49303 0x26363d081c70f1d 0x1c9a4c9c1430249) (w 0x15b24cbc70b0396 0x88441c85b306ea 0x11ba2b6c2e10de6 0xf9c5d049998872)) (q (w 0x397438e49a387c2 0x26de1958682935b 0x1f043df835d0f71 0x1fa23e2c7bb0f8a) (w 0xa6446149219242 0x22a45ec8bd09187 0x10d41228c529377 0x20de17d88369383))) (q (q (w 0x1f7a47ac8f50a59 0x1d5a3f1c7e318b2 0x325423149c398b2 0x37416349cb808a) (w 0xb1e02287ab0fda 0x1f8a4acc9590fd9 0x1eea3f1c549068a 0x102c2fd44b98972)) (q (w 0xdee1bd8362939b 0x1ca24e7cc650f55 0x177406149d19ca2 0x21060b588408187) (w 0x34024e9c1490509 0x274a4eac9590656 0x17743cb49d383ca 0x992164c95d0592)))) (q (q (q (w 0x5ac0db49df857a 0xfa42d3416b83be 0x15c11b49e383d6 0x2dc24f5c3b713cb) (w 0x9209bc02b026e 0x6745d449d393a6 0x79405c80bf014e 0x131205cc9d3004a)) (q (w 0x64c2d182d10a2e 0x7940a588df1042 0x2e414280251b8e 0x2f7205cc02503ca) (w 0x79479f40bf8ae6 0x2e605c80250297 0x2e206fc0df0509 0x52e0a58821927a))) (q (q (w 0x342c053857f1db1 0xd3c0a5851303ca 0x1c8c2ea87291042 0x213439440b98172) (w 0x1ca42e987268297 0x1c9c2ee871c869f 0xa1458b8a9a8bab 0x7960f288871752)) (q (w 0x1272154c2a91589 0x6ec09789db0936 0x5c66f481710006 0x336224dc0a5189d) (w 0x3da24ec4271356 0x79c0d94821876a 0x7a40dc41e78176 0x1624314484d8176)))))))) (q (q (q (q (q (q (q (w 0xe0623684230702 0x2342314c42708d9 0x15cc2aa44bb8976 0xde6286837891bf) (w 0x2ef24e3c28f138d 0x176437349d3885a 0x2262f180888dcf 0x2452428c26710a1)) (q (w 0x17844a849158bae 0x27be1318c2e92a3 0x1dc2017c5dd005d 0xa3440647718826) (w 0x178e2f1883c901b 0x264a377c2630ddd 0xb8c5b6483d84c2 0x1bd613186f49327))) (q (q (w 0xf12274c00309d1 0x98c41c43c584c6 0x13e605284f89073 0x2502165c2cf0595) (w 0xfa44d149418226 0x1dae2eb876a9347 0x3a4a4f8c2611d01 0x179429249fb84c2)) (q (w 0x24fe122893e8a4b 0x20b21f9c45107e5 0x25c02e426184c2 0x3862ef80e080bb) (w 0x9de134804504ed 0x1d8a017c58b005d 0x99c31144518bb6 0x17662ec883884cf)))) (q (q (q (w 0x1dd22edc1df16d1 0xf543b745df8bc2 0x162623485888c47 0xfca3b1c0a5127d) (w 0x179402e43f38b16 0x179625e847e80bb 0x2b02061c3b50185 0x24bc470476f86b2)) (q (w 0x20b61148c208eeb 0xba21a8c3510939 0x2cc419b83770a0e 0x150c6ae43378846) (w 0x1034330449d86e2 0x113c29a440d8822 0x113e1258bd28823 0x8d64438235069d))) (q (q (w 0x24f411a8907069d 0x23bc43f4025804a 0x343c190861f08de 0x178438e4235878a) (w 0x3c044bf8f4a878b 0x794012453589ea 0x39641cd40258172 0x254c3f189108173)) (q (w 0x102439b41e59206 0x35410083b71e02 0xc6c3cb47e38716 0x20e60e583fa8637) (w 0x1572426c84d014d 0x1f9a43fc35b02ea 0x374486488799fe 0xf643ed87bd0fd6))))) (q (q (q (q (w 0x38145138a8081bb 0x1fc440e85e891c3 0x1de22f4c9010fda 0x71c404490d931a) (w 0x2022488c7890f62 0x24fe3e387f10bbe 0x2636702811b1501 0x1f22503c1c70dcd)) (q (w 0x15ec66f4a158812 0x28663128810942f 0x31250aca150f75 0x3bbc3e14a1b8532) (w 0x3dc2998214943b 0x1e1402b873a8a67 0x1c72513ca1b05fa 0xcac3d2436786ce))) (q (q (w 0xcac3ce4a298f62 0x15dc53d86d2945b 0xb5616a80708da7 0x3dc06a83271bc5) (w 0x22e15d808a945f 0x5cc1ad82a91a11 0x23e0b0808e82e7 0xaa61ea887d00a9)) (q (w 0x19ae252866b18c1 0x10d443ec8711a2d 0x1afc38b4a33915a 0x172251cc7110e3e) (w 0x14ec2624a3d9c5a 0x258c401453b859a 0x303a4b1c7af0f0e 0x10c46744a498226)))) (q (q (q (w 0x29465248a4b886a 0x284528853b08e1 0x294665587248a77 0x1c42529c113022e) (w 0xfdc34486d9186e 0x16842af871b068a 0x14ec52484270806 0x9ca52aca53004a)) (q (w 0x4e42d381bd119a 0x1c5410f82630a76 0x58448148cd808a 0x23343a88747068a) (w 0x157c52484270872 0x114131853b0b42 0x1cac3ec84a6919b 0x292421c81390e96))) (q (q (w 0x6f44f1804504c6 0x1f6629d88cd0b4e 0x295e1318403107d 0x1cdc3d48093094d) (w 0x169c0de87d914ae 0x295402288cd13c6 0x294c29d813904c6 0x1c6a049ca49084e)) (q (w 0x1e6a3ecca49084e 0x145c289891708ea 0x15140ab821710ba 0x151601287150a92) (w 0x55c13d82170245 0x195436c85490a8a 0x1c541fb868f0d12 0x1142488025008a)))))) (q (q (q (q (q (w 0x4e43ec8345004a 0x157c21c8403021a 0x278c0898a490b42 0x48e29d85a7037a) (w 0x45c655810d0935 0x24c09187130226 0x11c2049c71914a6 0x24c1d488ad0586)) (q (w 0x28cc52440939492 0x48e3a08cda821b 0x29d213dc2db0621 0x1b2161c29908ea) (w 0x267a29dc073032e 0x29412782830126 0x15cc5074545804a 0x1d3410f87a48a93))) (q (q (w 0x1a3e07787c08d13 0x1166022874108b1 0x30da3a0c0ef0d91 0x254c44b897512ca) (w 0x217601287108fb3 0x23360128251133d 0x259639b81c50f51 0x1cda4f1c95b0821)) (q (w 0x1f2c3d487e508ba 0x224488445d808a 0x14aa044c04504ea 0x270422945f98bf2) (w 0x1ffc1ae87f688a7 0x1f4e3e988070fc2 0x11b2403c1430a55 0x2894052845312d6)))) (q (q (q (w 0x91460a893488a7 0x229c2294a0f8222 0x2945078d831362 0xb9a453c9c1048a) (w 0x109c4e084fd01f2 0x4dc28d42e788a6 0x1f2c16187dc826f 0x4da161c7e50fbe)) (q (w 0xa9209bc8a705ce 0x31c441f42a59356 0x9402285170806 0x1c9438c8453026e) (w 0xb9e22984270e36 0x4dc17382a51159 0x334209bc4531382 0x24c21888ad13d2))) (q (q (w 0x4dc5c685011362 0x5c412289c108a6 0x33844248470826f 0x3e007848a854b) (w 0xfda0cac1990329 0xb9e1a28bc511e2 0x3222229c21f0d91 0x350c1cd48498006)) (q (w 0x23c615b8662914f 0x70c5f88e250bd5 0x3b41334a0f837e 0x57e02c815e9467) (w 0x133a314ca310c51 0x185a176c2ed05ea 0xe92267ce050f26 0x38a21e8c35307a2))))) (q (q (q (q (w 0x69c33447938876 0xb8432786a10c96 0x1692524c22101de 0x316c12b4a539d72) (w 0x95e71a898d1c0a 0x29563cd84750f31 0x13d252bccad0f0d 0x3bc4284a59876a)) (q (w 0x29765f9846e94b7 0x1218ac6710629 0xd6457c4a6395f2 0x133e4c684ce94cf) (w 0x2dc3b483930359 0x1abc246847b0d4e 0x2de22f863708ca 0x1b22537c23b1809))) (q (q (w 0x335a538c6151c26 0x29ce53780a7045a 0x24e430b89b11cc5 0x102441949398ae6) (w 0x1b61bb806c94ef 0x1fb43f5892116f5 0x1ff4119875494f7 0x2a0e09c84a694ff)) (q (w 0x1c6c3938e490e51 0x7960f28460950f 0x1c6c38f835d0e41 0x26464c884a69513) (w 0x1e5c3f6868b0fe5 0xbf633f82fc951b 0x47a54ac0031a41 0x47e13c82750272)))) (q (q (q (w 0x1b20eec1dd1d35 0x4742e4406d86fa 0x3b1a08ec2550122 0xdf602285dd0bae) (w 0x17622eec2991239 0x148e38485fb0a46 0x16ca54bcca90749 0x11b22d9c2730a42)) (q (w 0x326254ec46f1bea 0x170c512847f1da2 0x15cc21a8e710dd6 0x26b2550c9b107be) (w 0x11c2553c32114da 0x53c5b04aa987aa 0xf061e783c0955b 0x1bfa1e7cd5d02cd))) (q (q (w 0x9c4f64aaf8812 0x27b63738728804f 0x358a55acf070fd1 0xc4a55bcc711916) (w 0x26a46b149099212 0x1fc24d4cab7004a 0x1be63c187390df2 0x2ade3f581230f79)) (q (w 0x2ae62eb84090bf5 0x98c5d286e10ad9 0x2cec20f8d1684c7 0x15b670a897a883f) (w 0x2b3255fc3e9173d 0x29c41fa8ac18432 0x189c09381291c26 0x29c40d64ac388be))))))) (q (q (q (q (q (w 0xa0c1428219037a 0x117c31b8ac30272 0x236e60588da9587 0x2b1668889b9113d) (w 0x38042128e1d1371 0x101419386629593 0x208c1df839b09ea 0x129a567c4631106)) (q (w 0x8da0e9c13f03a6 0x22a568c299076a 0x1dac4bf88d90c0a 0x1ad256ec41d08c6) (w 0x34606882bf0b22 0x6b217ac2f510a5 0xcac4bf45918396 0x214e1dd89e48d6b))) (q (q (w 0xc4a4f2c1eb036d 0x25c4e643938726 0x75c1dd80e0939b 0x2bae6538d0e95cb) (w 0x2bd622f86270255 0x181a06cc02501b1 0x15844964af78456 0x256e4ad830e95f7)) (q (w 0x292e2678a4b11f9 0x1b9a582cdb91371 0x1a12414c2211052 0x23ac0534b0788ea) (w 0x9042b688b30a8a 0x23ae58280128a8b 0x2c1618088710675 0x2e0c5298b9b08fd)))) (q (q (q (w 0x37cc0128a4b0ae6 0x2c3627289769617 0x2c46364826f0d41 0x1c92589ca7d0e49) (w 0xf143914b159846 0x1e242f08782878b 0x944bd849a962f 0x267a24dc0a50482)) (q (w 0x9414082831282 0x22b24a0c0a50482 0x250437e807d0596 0x2944e08077115e) (w 0xfb453288649633 0x85c2e088f30af2 0x7dc08b891f0102 0x22bc140828312f6))) (q (q (w 0x126c052824100ee 0x29ca1f6c9411632 0x32c47118a7d09ba 0x90401285731956) (w 0x333a24dc53707da 0x1376051818d1e76 0x247e120856d042d 0x944a0c97b1261)) (q (w 0x36ac48f84dd0482 0x15fc4a044dd8a6e 0x2b4120802509ba 0x94065449b8936) (w 0x1fb425286f88197 0x24043f887650fd2 0x1cfc02b878889bb 0x1ce402b8d528aff))))) (q (q (w 0x2b427c80ca8df3 0xa0424d8025133e 0x9041f68ad30482 0x3b842f08c2a815b) (w 0xb2638782c90a6e 0x38821bec5e106f9 0x2cea1f6c43313d2 0x222224ac889092a)) (w 0xcde213850b066e 0xb243cb85d71e41 0x1c840778121008a 0x593))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216055242899462),(5,10847144907794660253719),(7,7261360160768925175141195976376392),(9,1094496220117393614),(18,1581239),(19,8117490736470296862868),(20,15906209933),(23,1035928528602734689),(28,916177787583101432530488442964),(34,1572993),(35,4722659250934311682080),(37,16913399937),(41,74962256289190918019350625),(42,69521536658088626178605256),(46,4169401059854355226653),(48,1085491220087234717),(54,117112149581960),(61,1094495670428688586),(68,53174150463247594541649066376441487392),(69,5760432135305891039584357900877853),(71,37783396492986988307603485),(73,9335174021313803460781),(79,222104838832168),(86,139102583791803),(91,1427412408315198748150301729971113497651937318),(92,76168082596386719910051872),(94,9298086840439994327101),(95,76473745663680669208248497),(97,36574286124867380379582496),(98,1540279456911474758),(101,9150666030585996492952),(104,4132543599405718667321),(105,76171181924159614625366172),(106,12987084341976047943712),(107,109962371080326),(108,626472622282310626644432740504),(110,5111761502069503500065462410526762),(111,128106058154153),(112,626464155262989642046774902816),(121,2170443158975077753019965922172934),(122,9150593984536695742522),(123,12987084341976316444704),(128,1049465170840576134),(129,172630640910381),(131,85772108046369),(134,1139534415212716205),(135,103916332499115),(142,9335151500564001693844),(143,53173906908441734816112367946806263840),(145,4722848418613416288318),(150,76171181942174013604610204),(151,16309305491),(152,106114617417881),(154,83571004416057),(155,1139534413333717165),(165,16913268865),(169,1139544310817661106),(175,93694961032858202682998803),(178,1139539363686260893),(179,896344759624742151614636867626),(181,136905506611381),(183,128650578813027),(184,16308986039),(185,8966171580347039801491),(191,1094498418939273423),(195,1116998272919207993),(196,297140974715081595626671513649),(202,139102986379445),(208,39881383643388025501506792008601681967),(210,1892398),(218,190221686366282),(232,106114617516185),(233,38688024583646734004256793),(236,14497235030),(237,123155503390753),(238,824258248148459656),(240,76473708765680673073037469),(241,9150566911255912357917),(242,40213893525859268897552254628077748274),(243,824256599686324359),(248,1139543211641249949),(256,12987084341976316379168),(259,1414163272303001642),(260,172627352576050),(261,172627352576042),(262,172627285393450),(263,8265069192108703334433),(266,12987084341976316444752),(273,9187577558970179969070),(274,11585118260682304167978),(275,238048294428714),(278,76473745663680668939722921),(282,68006025366425665681096751),(283,1540279456911376406),(284,37478951172067865624117276),(299,626472924476808984062875590812),(300,1932092074401251350),(302,562985691509047338),(303,1072094762045709458396280119314),(304,130872972058111075510771744),(305,21270183530899178409064774434367635505),(306,36271648864101102483046444),(307,576517380843626538),(315,11806208975238779502624),(317,1504261105521393743),(318,8043645193034236928064),(319,34156102444244244965359645),(324,220457719136328),(333,1504250109599760391),(334,2170472869535577772188658445910034),(336,846849518089030855946956030024),(338,1117024664621424808),(340,75264524637605818315497672),(341,118761685901447),(352,105563586494497),(353,59487983428382150590640564383324520527),(354,905332938857717908),(355,7464550728467797809687260811755567),(356,8634085135075839959083),(357,7711644345302210781330),(361,73148498570861901555843206),(362,8597155626381430956180),(366,12322934004627232448591),(368,27717009470),(370,8707921672961711906989),(371,4243165518152600313878),(372,8634067138824709456076),(374,1630361895557537869),(378,37480722275687667310362664),(379,14832820437),(380,37480722275694266527842348),(382,1932092624492707862),(383,130306826453197),(391,12322906976431257542726),(392,183623811194954),(393,183623811194950),(394,235850546364486),(395,1013428677844287695),(397,8265006138415116664865),(402,13577366650333038239821),(411,139104395993307),(412,5132048863433349210006662137102540),(416,34759974995184208725999622),(417,37783396502006285545832488),(419,27506272503543844001349638),(421,9334894775044209459368),(422,61147003124512628533347499552801423432),(423,16913465473),(424,76473450434699150415782092),(426,118211795427475),(427,76473745663681217957617864),(430,111829881547431942942285874),(431,14832812243),(432,8929215044004330766538),(435,123158188490785),(440,190221619183690),(441,114852675792881974466011165),(444,133606837543093),(445,1103514964244193426),(446,128651518361697),(448,9335156016261747146971),(449,828755250638954631),(451,121510330310792),(454,8855473083357954695207),(456,11142315339769518088230),(457,12322825909438941618199),(458,7969948288735704662152),(460,4611978786491248934941),(461,4722803382616941117472),(462,240188176162134634838995894304),(463,4612231017210124419128),(464,1121515067424538796),(479,1837521980254421017),(480,136905506873557),(482,16107962497),(484,1058469622188794066),(485,36271058496239748084465688),(487,7342856270845887706032054364495914),(488,133605092925593),(492,138554573062273),(502,1121528813467705501),(503,5132066197314019215469570044534936),(505,623994928667391393435467890744),(506,4722645736836559159318),(507,190221686366290),(508,38690090731581227435180057),(509,4722911482202137542712),(511,623996740321928747607938793624),(518,1824008982483238941),(520,100953940049995807582715983),(523,1837521980522823709),(525,136904768684089),(527,1085491219953017036),(529,139103322202320),(533,1139544312226996437),(543,1094503917168582871),(545,1135030266232520860),(546,279807093454708262015361998880),(548,4612208489316584243260),(549,871585959133831127644051791904),(550,12987052816778052313120),(551,1139544311153041589),(552,4464621029226359275576),(553,576496490391093277),(556,599233709218279772077454524478),(558,931005870987166365753912754266),(559,28992077886),(560,27918336062),(561,28723642430),(562,28455206974),(563,576519580135342127),(571,61479310120983581885907971940762877992),(576,28186771518),(579,1085497266528452713),(584,576511335945879614),(586,139104395993303),(587,1121528813466951794),(588,846853145309220565352855535686),(590,7343088965789655503642499542835242),(591,132504036917312),(595,4722659250934043246624),(601,33853797224871843798065196),(602,8265105217604838694970),(604,6937153602761000305435512970862614),(605,9335174025712856965339),(609,21270163250965454835942610632910028832),(612,7708172398800220013494626989596701),(614,7708172342585058639872490432069675),(615,1139547611231650008),(622,41210936217157393093392554652414230575),(624,1504253408134668358),(628,126456119541907),(629,1089987120784138406),(631,1433757),(633,33853944816841031007174696),(634,4722803380417380991008),(635,13429788193594314154028),(641,104581381609640746623664220),(657,2596457948432968646164450791350304),(658,299615645240530842604924239904),(664,1139543211977154769),(665,7140002449738292699976076913999951),(666,5111697105610750441275393653063712),(667,139104932995265),(668,130307833077937),(669,118759403757704),(674,76473745582602679024574616),(676,1139547611231617193),(679,4722780864068108902447),(685,139102986346675),(690,8486466157489234174016),(694,136902151209131),(696,921139219441970303187357696050),(703,8855256894083166822423),(705,9335169527061300125869),(707,85770296336475),(708,9335142496116479287505),(710,63145794043468081231188187460934246448),(712,93696215411453014768295958),(719,4612194984016132833342),(724,9187577554574884929689),(728,1121502422772441273),(729,517282369436115810439498920811275429052472),(732,76473745636648624875774153),(734,38689869460746876463071270),(739,176475643273266),(741,1695790),(743,4722888963654916128830),(744,436884901674221593),(746,16644833409),(748,563009333223759931),(749,76473745650164369345388712),(750,108203325476538537428508710),(751,4169401058206027333664),(753,96718677764131256539545629),(754,1121524965713928361),(755,213856219643910),(756,7626800101776549316084055187292256),(757,213308745809960),(758,34456525915544702910005266),(759,222652312666118),(760,224851335921670),(761,224853617901608),(762,9150639008432972570679),(763,1896072624640409638),(764,2596428236360241211622221278543920),(765,4722803382616404246560),(766,3547451),(767,4464634545523806371902),(768,3514649),(769,75264487721597473333584079),(770,3514653),(771,4612231017210392854588),(774,216057524879400),(775,218256548134952),(776,220455571390504),(777,11585037196439035723823),(778,70372771192882),(779,1139547611231617208),(780,162181455118376),(781,601692661014597148005957615676),(782,3383599),(785,9335110970919221928151),(786,544971292731113504),(787,3547439),(788,1139534415481372825),(789,213310893555784),(790,4464548965584470523936),(791,3383607),(792,8486466127797655748697),(793,3449143),(795,3547447),(796,76473561092630749182853276),(797,136902151102633),(798,2580783),(801,233104854622267),(802,940906974040123966614305194044),(803,108202661326189092844003375),(804,8458388799046729633446774136520764),(806,1121528811319885981),(807,4722848401019082522671),(810,3547457),(811,3187043),(812,3099395317538511470598),(813,3187015),(814,1914089222441812010),(815,3285347),(816,222656742391880),(817,224306009833544),(818,3318099),(820,11806479192865622130736),(821,316949224232528772160813654064),(822,9150548933144977547322),(823,3481935),(824,3514703),(825,3187027),(826,896306371543924372040243961903),(827,3383639),(828,9335169527061703041229),(829,3449175),(830,15705383139),(831,3514711),(833,4612194984014522073136),(834,109412398870107956041179215),(835,284754017687187866719888007193),(836,7600923335263932358715),(837,4612194960923368480800),(838,3514715),(839,8634004010904221769771),(840,777502516148493539412450148399),(842,1032515441575166157706720935965),(843,38689205305889983759122461),(844,38689869460746876731506730),(845,4612122918174683807776),(846,4612122917624927993888),(848,4722645732437975711782),(849,9187559518732476022937),(852,1089973376687325319),(853,9335147004664445804751),(854,3449191),(855,3481959),(857,15101296721),(858,37783101264010418793480221),(860,576517380843634735),(861,3416427),(862,3481963),(863,31133049948876931300982831),(864,200666509836360),(866,316944992623171196288982704190),(868,70372771192874),(869,106394622395765445926551584),(870,139104597278781),(871,139104060407989),(872,133605361385687),(873,1121529913650462901),(874,133055538454663),(875,75264635336085756714582188),(876,3449203),(877,123153423212631),(881,126456119574702),(883,11806479192865622130720),(884,13651153631026661179442),(885,1139544861915750605),(886,623997044361407791259945992392),(887,96718788228419618752167965),(888,8855419053355559501905),(890,436884901942657053),(891,9298167937122211668057),(892,56829405717592269223790770980137918519),(893,14020088512500852293692),(894,123709018439833),(895,940945658153299779342303985744),(896,93696215596106098189680687),(897,4464621008333423632416),(898,8486470661088258408595),(899,316947410474810426097557692478),(900,562985691509030944),(922,508942496047685664),(928,576519580202524719),(941,1085491220020142233),(944,576523978249035831),(945,76473708765659781815255213),(946,8486511180284925698087),(947,871585959134110364017168752672),(948,4722911475605067776056),(949,4612122915973915475997),(950,8043483061248158343201),(951,133606166716631),(952,37782879876059936313393181),(953,93696215650149293718151206),(954,74960522101592658541912216),(955,139103322112200),(959,38689426653311919024750614),(969,1139544310683238557),(975,869293695874465945),(985,7600743172038122463310),(994,7505090787060779112545627602010162),(1001,7505090788874315469965556129333298),(1002,37783101309053563839307835),(1003,14757935755252007075892),(1004,1032518465439183130984138104887),(1009,7140032168157253376597763792961568),(1015,9335174031211086225629),(1020,136902151151773),(1024,1139534415212961996),(1027,111225898279994890608189487),(1030,75264487721597473333616847),(1031,8486340029207381065789),(1033,105560699969583),(1034,105564794134577),(1035,100949475365906288218857546),(1036,14832836817),(1037,2941231),(1038,9150621011627119288416),(1039,9150621011629736509529),(1040,106390195037559124419862560),(1041,106390194929469433955590176),(1042,1080992019110355112),(1043,3449209),(1044,63144820787416098778774548763889852448),(1045,119311441690777),(1046,114852675792886373519155245),(1047,972895731106586825),(1048,13872496542763753201752),(1049,4464548965584940433470),(1050,1013428675495010440),(1051,1090000316467355818),(1052,38690090862199910749888537),(1053,123158188458017),(1054,11142342363015744405542),(1055,4722884447410435317822),(1056,133602945179801),(1057,118761685893294),(1058,792320314938127972792055300143),(1059,12281389107),(1060,1094501167718318227),(1061,119311240405195),(1062,1121496924610199687),(1063,599232499111769452597506064552),(1064,11142297321521979711530),(1065,12618117929805699014681),(1066,11806425149669892284448),(1067,8855419025868775497821),(1068,1558308699096408138),(1069,8855301932278463569979),(1070,1581110),(1071,136905372475549),(1072,1139547609688113333),(1073,1121528812863414441),(1074,133603213598854),(1075,11437526296992653131814),(1076,101167351873582),(1077,1121529913448865973),(1078,4237642543515028428393852329292736487647207468),(1079,9187564039927108395208),(1080,14430118089),(1081,837771247731761298),(1082,2629947),(1083,1121523864993988761),(1084,106115288629401),(1085,123709018415257),(1086,123709488201929),(1087,1094498968694907027),(1088,96718788228420168709439520),(1089,3514721),(1090,8929070911222122463402),(1091,9298212975317508284491),(1092,139104395993304),(1093,139101174472872),(1094,15906685155),(1095,8855274888140710928435),(1096,3383643),(1097,27717009467),(1098,139103322177693),(1099,3416379),(1100,1360215734286155823),(1101,13423149193),(1102,1286278),(1103,132506252443801),(1104,9298028310144627409052),(1105,3099395317540793450536),(1106,1914158496975552559),(1107,65892213129662371925049376),(1108,139103322177743),(1109,139103322103961),(1110,139103322218696),(1111,139102986444973),(1112,1094495120471548102),(1113,136903694753961),(1114,3481903),(1115,747786514375157185347024453679),(1116,1925166),(1117,123709286916303),(1118,1794182),(1119,100617260425262),(1120,1558308699163549783),(1121,103367400792108542871592982),(1122,16644923521),(1123,7084369463005371957271),(1124,9150404799263056519191),(1125,6490925728341436618938218147414048),(1126,9335169500119573962904),(1127,139101174358189),(1128,139103053766856),(1129,3416445),(1130,9150593972441799458873),(1131,869293696008708268),(1132,4722659250934311747616),(1133,1085473624612380825),(1134,1139516820677845160),(1135,1139547611231699154),(1136,9335174031209676570792),(1137,1008911880117485601),(1138,1532038),(1139,14497276038),(1140,1139547611231699122),(1141,8966131051249465434318),(1142,1139543211977187537),(1143,3416411),(1144,1837517581872365639),(1145,1008927827197239452),(1146,4722875446807511941168),(1147,138555109933185),(1148,9150512907648506642489),(1149,38689795484596856347287584),(1150,1139547611231748312),(1151,1139547610560602313),(1152,136355549806721),(1153,4722888963653842223154),(1154,132504104575133),(1155,139104395731117),(1156,100954235206915329794637903),(1157,2596428236360241211622221278478368),(1158,9150449853955188408377),(1159,8486484121853924925523),(1160,9150666030035837517881),(1161,132506251927705),(1162,12987070831177367224352),(1163,8486340029205837258813),(1164,856725237389638863760793460790),(1165,9298212941231439749181),(1166,13208413754460270542886),(1168,8634112177563386011744),(1169,116560246309013),(1170,9039881982802352586920),(1171,4722848421910810181674),(1172,3481969),(1173,1135030266030686301),(1174,4612208498113751007292),(1175,1116994424628682904),(1176,8929070911221921120426),(1177,139104060407925),(1178,1695890),(1179,8486484158686758821927),(1180,76473745663670222505738424),(1181,7084387452663326171179),(1182,16644964481),(1183,614090803299794646622169186336),(1185,34456525915544702910005271),(1186,98967926169768),(1187,34456636623030742931537938),(1188,101716906614956),(1189,869296994879168658),(1190,1918659564040838266886),(1191,32340684347767820887670790),(1192,12987016787981637378080),(1193,3416435),(1194,9335174029561348718773),(1195,59822521210098784730594229708680224808),(1196,8855446079355061403737),(1197,38689574240771459292643390),(1198,9150639005139001606187),(1199,13208332681418425950255),(1200,136905372475579),(1201,53174150448392314070508254043566374944),(1202,8043645190834743615543),(1203,11142887365092116389926),(1204,1433746),(1205,1117027414004408500),(1206,1837521980254511180),(1207,139102986403957),(1208,139100838338653),(1209,9335169527061367455956),(1210,1414193508939948087),(1211,109411771653779054783848495),(1212,851282596369686674),(1213,106115490021547),(1214,1103514961828012178),(1215,4612122911575868964893),(1216,9298212941231439978587),(1217,1135026963334570077),(1218,186372858675272),(1219,9298086821201158496334),(1220,1139516821281865896),(1221,123709756735695),(1222,1139547611231649965),(1223,131945757810735),(1224,72541969220311891998867488),(1225,9335110971468977643692),(1226,9298276039463032750258),(1227,136349642858551),(1228,139103322112157),(1229,126458267320526),(1230,1035946125889749126),(1231,9150454358654328406168),(1232,13577366650333239574576),(1233,9335142501614574313625),(1234,7084252354570109820987),(1235,121510464995532),(1236,63),(1237,123709622509772),(1238,131956429406289),(1239,864782396040880153),(1240,136904298930380),(1241,1090000867967975594),(1242,1013431426354913487),(1243,37783101309056311812931632),(1244,123709890977992),(1245,139104932864207),(1246,8634112159971199967296),(1247,9187577558973267247304),(1248,1139534414541709485),(1249,916146356987535491015058538524),(1250,9335151511563212128465),(1251,9335147007963584798933),(1252,9335151511563212128460),(1253,28724166703),(1254,38689205305889984162021405),(1255,8265006121920630620221),(1256,138548934615101),(1257,9335169527061702992077),(1258,594278926599015239825683587153),(1259,131954348826798),(1260,15436898479),(1261,1859759),(1262,17833685210871661313736710),(1263,36271648864106050285371436),(1264,623996740321928747608207229080),(1265,579425459663930066662071066686),(1266,136901480038553),(1267,132504104632497),(1268,132506252378321),(1269,12618009843414642122777),(1270,11807051150018298183712),(1271,3947873480190435123238),(1272,792356585258650822265006317600),(1273,15101264077),(1274,1117016417008984216),(1275,1974350),(1276,123709823811787),(1277,6490995067489639504846907622416416),(1278,12953518253),(1279,15101296841),(1280,139104060407869),(1281,139104060383445),(1282,8486186851289478258712),(1283,96718677800160054364004384),(1284,118211191816345),(1285,133605831188693),(1286,1139544861244612796),(1287,7870322661647908724924154431004710),(1288,14430126281),(1289,1135043461982658740),(1290,9298140911124588765262),(1291,1139544311152943261),(1292,76171476779264289557315616),(1293,12618036865563303231567),(1294,8855473096552094556231),(1295,38689574245281106435366974),(1296,27506161805062804009533446),(1297,136904298914002),(1298,139104597278893),(1299,846820506821127387566534443087),(1300,8855365002463449587776),(1301,8966135553199758000274),(1302,8855274878243026100282),(1303,1010265462251925877840346210336),(1304,123709622419609),(1305,4722830386070548766731),(1306,9150287705671201398812),(1307,12765709907790813421647),(1308,69520835506102512187211823),(1309,172635338539067),(1310,76473745632147224539922617),(1311,136902151184556),(1312,16242155731),(1313,13577348635934797389872),(1314,8634085150470546735193),(1315,139101174431901),(1316,2596457946618399190010501792137263),(1317,9335174031210415136984),(1318,100616656593031),(1319,1842040971433844776),(1320,1139547610761625714),(1321,75264635376617605148655798),(1322,8634112156672665083962),(1323,8634112154473641828406),(1324,38690090776630969282052128),(1325,91277847448039477437923375),(1326,123709018407069),(1327,1414199006430904349),(1328,12952477745),(1329,14430126226),(1331,133605361377415),(1332,111225344855148633803726895),(1333,75264635363109005894017224),(1334,1121520017039089872),(1335,1094480824873951402),(1336,4722636731286571835431),(1338,13208413754460270772294),(1339,37783396411922196894187582),(1340,101716839465128),(1341,7342856270845887814182767992504394),(1342,9335174031210683580598),(1343,9298194926832661831741),(1344,1139547611231781084),(1345,6530723898583773806624),(1346,1058469622188753101),(1347,111834936590378910347878450),(1348,111834272426527463511351346),(1349,9298276039463033012434),(1350,623994323613987603633131610144),(1351,63140926257734053179022696360545189960),(1352,1121530461929537689),(1353,131955691233486),(1354,1089973376687399047),(1355,9298276039463033037010),(1356,1139544312227045589),(1357,1085473625149415592),(1358,123709823770777),(1359,15101239504),(1360,626472924476804479365414568129),(1361,1139544861982859464),(1362,15503655095),(1363,9187559533578634772561),(1364,136904298914000),(1365,96718234826095207838384153),(1366,1121528811319828633),(1367,7708226831591831792372154586849360),(1368,9003105606939157643476),(1369,4206335084793312657414),(1370,8486511163792654278743),(1371,579423645832091459789945266238),(1372,4612122917624391122976),(1373,119859250954375),(1374,16308961463),(1375,1121520015226773657),(1376,12952510521),(1377,58335393442144343506149398),(1378,132506252435609),(1379,127008023134343),(1380,136905372737755),(1381,316947410622438421332469669935),(1382,12953550905),(1383,1010197761262176193751890001945),(1384,103367622153040725921095702),(1386,1139531664957341849),(1387,27506272508047443628711954),(1388,1666466560019808338),(1389,33853944816845430664527916),(1390,2596457943596084640974478208401437),(1391,37783101318056363772248104),(1392,124526480408516941180502096),(1393,1080970025790455976),(1394,626464155262985138447147335705),(1395,74962256266689967145156760),(1396,132504104689837),(1397,11142914389991435493423),(1398,9335174027361318961352),(1399,14497275987),(1400,1080970025790406703),(1401,66498742345067553988214924),(1402,576494840318345254),(1403,37783396492987538264776733),(1404,14430126215),(1405,37783396492999086156791868),(1406,4169401060405654708286),(1407,139103053611165),(1408,37480832969660159670714408),(1409,9335169527061367455961),(1410,1080985421033906382),(1411,896306371617738378730550288463),(1412,118761684885575),(1413,76473745663672421663121594),(1414,109416530913750071848165423),(1415,1139544311555875029),(1416,316932297389288091457606172705),(1417,9335174026812032729202),(1418,1017933926738837618),(1419,1080987068086100022),(1421,1630361895557636173),(1422,198465338834984),(1426,134702188298408),(1427,127008090284167),(1430,8929282601297611768013),(1432,132506252443860),(1435,128654740144299),(1436,13577366650333038387277),(1437,132506252443863),(1438,1666466566462398514),(1444,139100906021032),(1446,118761685852295),(1447,297137346941367964621597106216),(1449,1139544862318362829),(1450,1089973376687325330),(1451,1089998115900416135),(1452,136901546647641),(1453,136905572950073),(1454,136903762043084),(1455,136903761952921),(1456,136902151110809),(1457,136902151209113),(1463,1135044011537080521),(1468,1139547611231748280),(1471,1139514621654532253),(1472,1845914700889494800026899499376646),(1473,9335174031209408135340),(1474,9335174031210750632136),(1475,9335174031209609765079),(1476,106115557032093),(1478,9335169527061702738093),(1479,1121530462130856089),(1480,1121529911972421813),(1483,9335174029561080512725),(1484,921139219441970303187357958226),(1485,1139544861915488429),(1486,1121530462131069129),(1487,118760209195161),(1490,1842034374364004401),(1491,13208413748962376736809),(1494,133605160050835),(1495,1121529913046393045),(1496,1117015867454570701),(1497,1121523863517593781),(1498,205064556347464),(1499,13355924648406880313355),(1500,1089990971155439762),(1503,264937001981570260300321669126),(1504,626472622208523650349258932396),(1506,12618090910408166268950),(1507,12618090910408166268998),(1508,1139547609419415733),(1509,1121520016770400409),(1510,9335174031760506552529),(1511,1139547610023698649),(1512,139104932864208),(1514,1139544312226742453),(1516,1121520016837714127),(1518,9335151511563211866289),(1522,9298280542513239957673),(1523,777502515631768498475165507631),(1524,131953543487662),(1526,96718677800160054565314592),(1527,940931148534558564588705980448),(1529,123709890822301),(1530,13429788193594314203180),(1532,1819489987075645487),(1533,1139540463198052540),(1535,981904030141407378),(1539,106114684625049),(1540,106115490029721),(1544,1121529913046163637),(1545,14497276039),(1547,67707852753721205614714937),(1550,8966135548799832473746),(1555,73450582456316567458594962),(1561,76473561110659443088392348),(1566,11437499272096421175334),(1569,8929260061856581927058),(1570,14429134919),(1572,1135009371148263485),(1573,1360182749138649126),(1576,123709555335325),(1578,1121520017039106255),(1580,13651113095330943262770),(1582,1139541013624684712),(1584,1504258906229702735),(1585,9298276039463032791218),(1587,14027128969),(1589,102816753819818),(1590,995415378779332754),(1596,9187573047676051800249),(1598,9150566928848098377817),(1601,8264979100320718872634),(1603,1013422628717961364),(1605,1532079),(1610,12885418031),(1612,1121530463204679852),(1613,1974499),(1615,9298172442927037055132),(1616,5111736710019457214804648511569964),(1618,138554706436213),(1619,131954280636463),(1623,106115422945461),(1624,9335151511563211866284),(1626,828759649557880980),(1627,15101198425),(1628,12885418039),(1629,1135028616763613340),(1630,1135030815786868892),(1631,136902151110825),(1635,139104060121269),(1636,12987016787981905813536),(1641,74962293209714411527602344),(1644,1085491220020134100),(1645,1558304301117038671),(1650,13355929156955920621615),(1653,9335151509361906786461),(1655,9150422813659485626426),(1656,869293695874433181),(1657,4722776353871411855422),(1659,1117015867252736089),(1660,14020088508102268911676),(1662,136904298659993),(1664,7896134288640320413774),(1671,1360145915297792047),(1672,132506252288153),(1673,8855364996965891448886),(1674,1013430877001801935),(1675,123709488234700),(1676,68009899714159784504950952),(1677,1013431426891849943),(1678,1008925627905581208),(1679,9150688559029829476539),(1683,13208386729564038815782),(1684,1974318),(1686,108202698242195238399959087),(1687,119860794867915),(1691,9298194954321929101383),(1695,9298276032309361516649),(1696,9150598488137800417432),(1697,119857237205085),(1703,9150639029324163661929),(1707,1099002567986659442),(1710,13355924648408021327914),(1712,1117027414004392116),(1713,1523775),(1716,1139543211641364653),(1723,1099011914909573335),(1727,6899911046515666509959),(1729,9335169527061367193780),(1730,9335169527059689472179),(1732,12349530247),(1733,136903225057464),(1734,1507511),(1738,11437499272096421175318),(1740,134156727574675),(1741,8486430115490425069607),(1743,102261762416683),(1744,126447528566823),(1745,126456051392551),(1746,8265123242997524987979),(1747,136905372475561),(1748,1139516821147631786),(1750,8633913996085943459883),(1752,85772108308513),(1755,9150620988537844391975),(1758,126455514587175),(1764,1121523315305357481),(1765,1085495068377850032),(1766,1558298803491717149),(1767,8634112112688173015079),(1770,109412398870107956040917039),(1772,9150688561780017922200),(1773,1824026575072108616),(1776,37783396502000237560561704),(1777,1837537373954220104),(1778,123617277286611945135743031),(1781,11437526291494759424041),(1784,37782510950181812616658984),(1785,1121529912375124149),(1789,9335174019114847150233),(1790,9335169527060629250201),(1791,1139543762806513837),(1792,136905372737756),(1794,1139547611231649980),(1797,96718677764131257345048623),(1807,136904298856652),(1808,136904298856605),(1809,9335174031210683621558),(1811,950361788171845811),(1815,1089998668676251814),(1816,309514329703889416103032922159),(1817,500916249596007452945182734355896176640080),(1819,7627107077052457967525339045756980),(1821,7261399777570449922909246547361830),(1824,101167352111273),(1827,9150404801458388541468),(1829,9298276025712023183453),(1830,138553095626845),(1831,29319735037954830299922472),(1832,85770296107069),(1833,12987588805058301231136),(1834,136345952133207),(1837,911161652310523858267926855728),(1838,131955220553809),(1841,75264635291046463315312792),(1842,83567246254135),(1843,100065759207481),(1844,83568722632727),(1845,83569393999959),(1847,1139547609419391129),(1848,76473745663672971553325268),(1850,9335137985368885264541),(1851,136343804387383),(1852,139104126632042),(1854,8633923006042299809964),(1855,136351656190009),(1857,9298239962829606625341),(1858,138542827675707),(1861,85766269542459),(1862,12282282041),(1866,37782510950181813489213480),(1867,138542827675677),(1870,9335174031210683146397),(1875,1121529912375025817),(1876,113643491624268673533354039),(1877,13208332681419566997542),(1880,1121530463137374361),(1881,109411734719758510718410799),(1883,1139547610493157490),(1887,108203104088588605979025455),(1890,14942254543110431457290),(1892,1085473625149341853),(1895,886401642303803698614343491631),(1897,9150639005135377129515),(1899,128655343083563),(1900,9335151511563211907253),(1905,139101174407321),(1906,1139516820140916889),(1908,1085473625619202216),(1909,7896044216647773003834),(1912,9150422813660022513722),(1913,1139547609419407541),(1917,9298275991627162722397),(1918,9298086840441269624910),(1919,9298239962829606887517),(1930,8486470663288825249975),(1933,136345952133145),(1936,9298212957725321977899),(1939,127008090284239),(1941,9150593985088197378200),(1943,8265123232005697019962),(1949,1080994214576505000),(1954,76171476923427309207920729),(1956,1080992568866095151),(1957,7895909108658951888924),(1961,12349530269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a24dcabb0061 0x22140b680db021a 0x2b46d482810506 0x1140128ed70482) (w 0x7bc1a7416d81ca 0x13e6022823b0502 0x7d40258ee90089 0x5b402284f9069e)) (q (w 0x13e44f3804a8baf 0x1142eb828502da 0x156284805482db 0x5b6390816d1b3d) (w 0x252227cc9610089 0x904140828318d6 0x11457484f911ee 0xa0c05f893089f3))) (q (q (w 0xf64480824112aa 0x940b682c909f2 0x8a0b6c0e5008a 0xe8c03882c5002a) (w 0xb1629b814a8047 0x3afa164c37d0fd5 0x1121bec8511036 0x29e414043d98502)) (q (w 0x13e60228151029e 0x174e3c685d30f15 0x175e012803f10e5 0x5e240dc4f90095) (w 0x43443c417997d2 0x2b40128281133e 0xf542a2410d808a 0x175c08680ad16c6)))) (q (q (q (w 0x206c0228281031a 0x255459b8930821b 0x5e405f8045004a 0x940868901017e) (w 0x206c27c8121008a 0x22c42858012821b 0x13e629b85d482f3 0x4342ebc2830089)) (q (w 0x38c00a82ae821b 0x9401f897881c7 0x942e942af808a 0x84415745d3808a) (w 0x298461e410d821a 0x18fc45a863310a2 0x1140b082070c82 0x318c39242af8166))) (q (q (w 0x5b42e982af0c7f 0x174e242847f021a 0x1dc440dc50b0ef9 0x2e2456487470f02) (w 0x7d439082af0f1a 0x5b401285d3092e 0x1c4c02282190296 0xa12157c045050a)) (q (w 0xd3c02282af0b62 0xabc284871e855f 0x14246d142af8bae 0x206a2d8c045004a) (w 0x2b2426a878105b6 0x114012878714ae 0x7bc5d945d3892e 0xdf425180a7008a))))) (q (q (q (q (w 0x174c390871f092e 0x16c4092861f0d76 0x53c0a885cd0a12 0x114157814b0272) (w 0x1c920a5c34f02da 0x13e40a542af8aba 0x90473e434f808a 0x2f5454d85d686fb)) (q (w 0xd7c2ac4497808a 0x15ec2278a0d0026 0x27dc1868045021a 0x1404053814b069e) (w 0x126a24bc14b092e 0x39f429c830d1332 0x175c2808121021a 0x13e60a589f7069e))) (q (q (w 0x11ac4d585810671 0x29c27c8427141a 0x140427f85d70a72 0xd3c4fb830d0296) (w 0x331c1404339892e 0x14dc5fd85c10b0a 0x125c022814b069e 0x1140a5888b0672)) (q (w 0xc34090849a8673 0x114128824113ee 0x52c1a783370296 0x11419c81510bae) (w 0xce659b8da88297 0xd3e3ce85e10f2d 0x1c941a781610419 0x944808b17017e)))) (q (q (q (w 0x49c30f88970296 0xce40b685cd0272 0x114090810d0bae 0x2fe05f87248673) (w 0x3462235c14b1279 0x15f42ce84710126 0xce414080db08d6 0x48402285d717ba)) (q (w 0x52c02543398296 0x81a19cc33908d7 0x150c157449793ba 0x2de2157c33d08e6) (w 0x1c5a27cc8e90cfa 0x145425e89ad1212 0x2a4059866f0e3e 0x58410389ef0c82))) (q (q (w 0x29c0fa84f90e4a 0x941648b17069e 0x8640a5810d02da 0x11ac125824f0482) (w 0x38ba164c0450672 0x49c054813901c6 0x1c4a071c5cd0256 0x38c30f88970416)) (q (w 0x372427c83d507ca 0x864086816d03ea 0x11419c846b0482 0x93c05382c90a2a) (w 0x11419c846b0496 0x17346d1812a81c7 0xb260b68045004a 0x1e64268851f1d7d)))))) (q (q (q (q (q (w 0x1e743cd877914aa 0x225c35d86ad0416 0x1c94164861f0c42 0x94071847f11d2) (w 0x8640a5810d02da 0x11419c846b0482 0x29c0fa80de81c7 0xce4235824b049e)) (q (w 0x52c49e80e3008a 0x38e79d85c881bf 0x55451e8bcf0125 0x1b5a049c0db1e76) (w 0x43639288e90ae6 0x13120a5c57b1db1 0x37cc36983e508fa 0x55602280a310d6))) (q (q (w 0x16fc5e884691705 0x15cc0aa84d71736 0x556022802514fa 0x26c405680fb106d) (w 0x37c0aa812107aa 0xe840258bd1008a 0x556022812113ae 0x93c4fe80930505)) (q (w 0x114025812102aa 0x37a049c0df0a0e 0xbf2049c093118a 0x100c3ec40df867a) (w 0x5b60a88c0682ab 0x24c16280930789 0x4c54041f5808a 0x24c0fa85d4858b)))) (q (q (q (w 0x175c0a6893c8127 0x7d602280930e1e 0x7d2164c1ef1791 0x233c1ec8045147e) (w 0x7d602280930e1e 0x93c04988d70e1d 0x92e02281f50496 0x7d6022888b03e9)) (q (w 0x1140fa824b197d 0x114286893c808b 0x143402580930e1e 0x1c92022c0930e1e) (w 0x9c43b4404b9092 0x1b1c25783290a5a 0x1632049c04505c2 0x9cc0e781d515be))) (q (q (w 0x7d63318ba5008a 0x1cc2125c1db118d 0x26dc3ce432983b6 0xce63d1879b0f22) (w 0x23d21a7c0451089 0x44c57943a1808a 0x353c3ff43c5822a 0x11a656b831087b3)) (q (w 0xe6a0f7c1ef195d 0x1141e3883912e2 0xd661ac872488d7 0x1c920bec53f02f9) (w 0x15ec392447d8aee 0x13162ab8724897b 0x1c9226bc5550e49 0x14fc2c244f98ab2))))) (q (q (q (q (w 0x14e643287248a3f 0x1c92241c53f0905 0x153439245438aa6 0x9e602282788a9b) (w 0x5ea139c04504e5 0x14fc1b1417b8a7e 0x35602280d486c7 0x1c9207bc04501ed)) (q (w 0x15e439245538ae6 0x155e02285968aab 0x164a2acc0450b31 0x1142ca455d808a) (w 0xd4e1a987248ae7 0x1c921adc35b0e49 0x11429545518aa2 0x149e02285268a57))) (q (q (w 0x14a22bbc0450b6d 0x1141004529808a 0x85602282148403 0x1c922bcc0450b69) (w 0x5d439245758aea 0x9d6022827482eb 0x2202296c0450a59 0x14fc4b5457b808a)) (q (w 0xe6e022839a8afb 0xfd22c0ca8b0e49 0x2a0439243f5808a 0xfe602283f88b0b) (w 0x1c922c9c53f12e5 0x271c39245959532 0x166658787248b2f 0xfea170c04505c1)))) (q (q (q (w 0x11422f43fb808a 0x1206022848088bf 0x118a230c04508c1 0x1142324463808a) (w 0x16c60228a1e88cb 0x1c922daca0b0e49 0x114264442b8856 0x16de5d787248993)) (q (w 0x2d5a2e6c045151d 0x2e1c39245d38a7e 0xd8629f83608bab 0x1c922ebc53f16dd) (w 0x2ac4392435786ae 0x187e29f8b2c8bc3 0x2c0a310c0450e0d 0x11444946418a7e))) (q (q (w 0x1b4e61387248cfb 0x13d236bc53f16a9 0x304439244f5808a 0x1dc629f8c428e0f) (w 0x290240dcc790e49 0x1142a748458a7e 0x16f602285bc8a9f 0x1c922e7c0450b9d)) (q (w 0x14fc652484991d2 0x21ae4ca872490cb 0x17ea439cd770e49 0x14fc5c645fb808a) (w 0x224e29f8d829103 0x3612458c53f1781 0x14fc5f248c58a7e 0x235e5c88724918f))))))) (q (q (q (q (q (q (w 0x1c92474cc1d0e49 0x11430a48f5970a 0x11430d87248c2b 0x23de6cc87248c37) (w 0x26ca480c04519e5 0x11426649098a7e 0x193e022864e899b 0x1c92023c045008d)) (q (w 0x185c392491f9c0a 0x24f651587248c2f 0x38da4a0ce230e49 0x11434b4949808a) (w 0x1a6602286988d2f 0x1ae2350c0450d41 0x11436446b9808a 0x112e022844a8d93))) (q (q (w 0x1b2a4b0c0451595 0x14fc49846cb808a 0x1d8602287609263 0xfca261c0450985) (w 0x14fc42743f38a7e 0x25ae29f8d60909f 0x1c922c1c53f0b05 0x10fc3924971957a)) (q (w 0x25ce29f8dfe887f 0x1c923b3c0450ecd 0x1143b443ef87de 0xdce02283728ed3) (w 0x1c92029c04500a5 0x14fc4e9415382a6 0x1b5629f86d4932b 0x1c92275c53f09d5)))) (q (q (q (w 0x14fc169417f82fe 0x162629f858885a7 0x1c920f0c53f03c1 0x4c392412f825e) (w 0x99e02282668027 0x1c9203dc07b0e49 0x11424849b39d3a 0x26de5d687248923)) (q (w 0x1c92376c53f0dd9 0x14fc354422d845a 0x19e629f86788d53 0x20fa411c0451045) (w 0x14fc717483f808a 0x221629f8884938f 0x982253c045094d 0x11412f4261808a))) (q (q (w 0x22de02288b684bf 0x1c924e9ce710e49 0x23f439248df91be 0x1fbe3f7872491fb) (w 0x25f24f3cdf30e49 0x114377497d8a7e 0x27be02289f08ddf 0x1dfa3b1c53f0ec5)) (q (w 0x114493477f808a 0xde61bc8724924f 0x2082362c0450d89 0x1143f14821808a) (w 0x5c60b887248fc7 0x14d23e2c53f0f89 0x11434a4535808a 0x14fc41b46958e4a))))) (q (q (q (q (w 0x27c629f8bb8906f 0x268a1c0c53f0701 0x1dbc39249a38a7e 0x2e602280b88edf) (w 0x27ea481c0451205 0x14fc1bd49fb808a 0x20b6022882c86f7 0x1f4a0b5c16b0e49)) (q (w 0x263439247d38a7e 0x278e02289e2931b 0x229a4fec53f1bf9 0x14fc22c48a7808a) (w 0x14ce022853288b3 0x1c92505cb830e49 0x113c39246d18da2 0x283650b8724889f))) (q (q (w 0x114a470c8e10e49 0x11446c4453808a 0x19ae022866a91b3 0x119a485c0451215) (w 0x11441c4467808a 0x15262a487249073 0x1c9250bc045145d 0x21fc392417382e6)) (q (w 0x17e602285f890ff 0x28ca4b1c04512c5 0x1145414a1f808a 0x1e4e3c987249457) (w 0x1c920e9c04503a5 0x29bc39249399272 0x1d060228740945f 0x2ada519c04514e1)))) (q (q (q (w 0x11447d4a3d808a 0x2646022899091f7 0x148a091c0450245 0x1140f24523808a) (w 0x11456741e58a7e 0x298629f8a949483 0x1c922d9c0450b65 0xf4439244cf899e)) (q (w 0x201e022880687a3 0x2b0a08fc045023d 0x294c3924a65808a 0x29be54b872494a7) (w 0x2922355c6ab0e49 0x95c3924a49808a 0x98e022826284af 0x1c92538c04515b9))) (q (q (w 0x2a8439243c18782 0x299e533872494e7 0x273205bc045016d 0x11452c49cd808a) (w 0x29e60228af494b3 0x16324adc04512b5 0x292c392458d808a 0x20a602288289497)) (q (w 0x1c92475c8eb0e49 0x1145884a7d9616 0x14fe29f86f8808b 0x1c920bcc1790e49) (w 0xb14392414b8296 0x1be67538724858b 0x312a392c8410e49 0x39fc38a4815902a)))))) (q (q (q (q (q (w 0x216e42d879c9083 0xf400180d700e1 0x2a343d540d78362 0x35c01e82d48363) (w 0x7ac77985a702fa 0x35e03a8366807b 0x1fc20bec6330901 0x11d46ae41e383c6)) (q (w 0x127616d849c85ab 0x29ea13ec27d19b5 0xb843794a7b9b4a 0x26a420981229503) (w 0x2a2e0e288d89507 0x104c11584cd0415 0x119423a865c8417 0x1f6c1da87e4899b))) (q (q (w 0x1d5c2de87548cbb 0x1e6c2de8798951b 0x1fc46e6875c951f 0x2a5e2528d26952b) (w 0x277e29589df0a51 0x1de22edc0a30bb5 0x2a663cd87991d7e 0xe6a54dcebf0ef5)) (q (w 0x1eba550c7971e5e 0x1e4254dc7ad1536 0x2ac63ce87970bbe 0xfea55bc16108cd) (w 0x2ec255ec4f90abe 0xddc1b04ac3886a 0xac3874acb8802 0x1202569c005159f)))) (q (q (q (w 0x1ca56bcbc50cf6 0xfa40fb847118ce 0xfc27c4abf957e 0x2b7e0ab84f895bb) (w 0x345a57acd1508d9 0x2bd45f984370666 0x38845ec8c508667 0x171427d8a30886f)) (q (w 0x9442368165133e 0xc0c2e24af58872 0x91e12389991607 0x11541b38e550735) (w 0x30e42080c29617 0x68c06186250f55 0xd9c2e0855f0e4e 0x140409c814f0226))) (q (q (w 0x30e213842f0806 0x1ab41908487091d 0x100c14c84811066 0x143438780b31972) (w 0x83c1cd44878a02 0x25c1cd420f876a 0x83c24387550f5a 0x241c65c871d076a)) (q (w 0x30c28585090e4e 0x109c21784030e32 0x30c1ac89a68187 0x4bc47440c3885a) (w 0x71c2b280c4841f 0x120433d871907f6 0x1d941c840c59972 0x3141da84b50fd6))))) (q (q (q (q (w 0x117c31381a30e32 0xeb466c44879972 0x1c3c39380c5090e 0x83c19e83590a1a) (w 0x10ac28585071936 0x35a4512855f049e 0x140406185c50346 0x2f3429e40c38a12)) (q (w 0x10b40898aed097e 0x30c4c6855314a2 0x6f408f40c38a02 0x251408a85a70e2a) (w 0x2942fd83210a7a 0x117c32a84bf0142 0x14f420d8a2a818b 0x1c7208fc4bf0a02))) (q (q (w 0x100c21388d1018a 0x30c4b98cb90a02 0x1eac0e28a2a841f 0x2d7c07b853d0e72) (w 0x10b410783ad1032 0x100c21388d1097e 0x32e417086930a02 0x109c1b380c312e6)) (q (w 0x83e0618973085e 0x1c4c0b0864f0e41 0x864283850d0e1e 0x140410785c51ad2) (w 0xcdc3cb420f8186 0x1d2448688d9012e 0x1c043fa441b8f1e 0x81c327895d0f5e)))) (q (q (q (w 0x18dc2fe841b02c2 0x1434283870f08be 0x8644b98cb90346 0x83c4408255048a) (w 0x1ba061c5090186 0x2840d180a503fa 0x1b945e2845c83fb 0x365431a862f0cfe)) (q (w 0x7f418d8cf70496 0x23ca0fec1a30e32 0x83e2c9888104aa 0x222448380c303f9) (w 0xa34280820e83fb 0xd9a125c0c3041f 0x29428f828d99d6 0xa3218dc9070a02))) (q (q (w 0x7f4125831b0712 0x7f644489070a02 0x222448385010519 0x222410781fd0abe) (w 0x44c44041fd8186 0x2b0c14882d10a7a 0x2894280881906fe 0x7f605281fd0afa)) (q (w 0x83e05282451125 0xd9a0fec50103fa 0x1b6c2ab424b84aa 0x32e4146c481104e) (w 0x17042af8719029e 0x1c9a18dc7270a02 0xc6c1418cb9051a 0x14042e0855f0e32)))))))) (q (q (q (q (q (q (q (w 0x14f41688470851b 0x10d414842d199a6 0x11c41d683fa8637 0x32e4146872713d2) (w 0x17042af8555120e 0xb42146c1fd0a02 0x1404050859513d2 0x954127811306ce)) (q (w 0x92a0fec1fd051a 0x4a125c495049e 0x140444085c50a16 0x7f606181fd0496) (w 0x92e0d189071081 0x14dc1b341fd83fa 0xb460fe8255051b 0xdfe70088ed17a1))) (q (q (w 0x7f2168c1fd05a2 0xd140ec428d851a 0x16842af8903067a 0x10f457f8b5f097e) (w 0xca4389816103e2 0x1dc2808a510132 0xa3465c82d10e36 0x1c540fe85370186)) (q (w 0xdfc38e81fd0a6e 0x10e42e241d983fa 0x1eaa0fec2550a02 0x14dc280811f018a) (w 0x14dc65c81d915fe 0x3160f8840303fa 0x100c08fc5fb0e39 0x32e40ec80c50642)))) (q (q (q (w 0x3160f881fd0a6e 0x12041cd867b0a7d 0xeb45ae8b5f0e32 0x7c4201843d018a) (w 0x14dc5288cb903fa 0x9540ec80c30a02 0x1e8452d87fa818b 0x31412a888083fb)) (q (w 0x4c1518178851b 0xe6c41083ad0e32 0x1a4c3c987ab1cea 0x1714201843905c2) (w 0x76412a8501051a 0x1c720bcccb90186 0x128c29e83210402 0x5e40e385731456))) (q (q (w 0x120417088270d26 0x171421c840303b2 0x140412a85c10abe 0x241c06287271972) (w 0x129c58587aa818b 0x12d455041799972 0x2a543f242558f42 0xa8e0d18840851b)) (q (w 0x17ec52c81e30eb9 0xe2610f876085a3 0x1b7435b89570ae1 0x6fc0e186110be6) (w 0x142c09187908837 0x236410c85c50806 0x14743cd87950836 0x76428080ff0b56))))) (q (q (q (q (w 0x32e424086d90d5a 0x38ea091c0c3120e 0x143438780b3027e 0x1ab407f851d094e) (w 0x56c20d8cb90902 0x9142e0855f0a8e 0x3fc2d5851d0246 0x1b6435681d90a02)) (q (w 0x5bc4838cb90902 0x24c2091c5070b16 0x27dc3d78d5d01ca 0x1e3c3d7824508ea) (w 0x68c28381230f52 0x32e423286bd014a 0x1e3a091c0c3120e 0x83c486821911b2))) (q (q (w 0x1c7a107c5011102 0x7640d1820f0246 0x1eb2091c9071972 0x25d2107c7550712) (w 0x32e422f85fd043e 0x241c38a89070246 0x10ae23a87568713 0x17042af85071385)) (q (w 0x10ac20d445d8a02 0x86446c8507038e 0x83c1c4874b08ba 0x58424086ad0db2) (w 0x3fc2d5851d0246 0x241c65c80c503b2 0xeb452941238a12 0x154c107cc9b0736)))) (q (q (q (w 0x23621c4c98d0806 0x17d446c442b838e 0x1c3c2838741093e 0x241c65c81d90a1a) (w 0x1fac3a0870e88bb 0x80c283850d041e 0x11744c684030aa6 0x241c65c81d90346)) (q (w 0x4e4023420f8246 0x16d426384411b96 0x236222eccb911e6 0x1c5422e8d69121a) (w 0x2840d185091936 0x32e406281d90186 0x11761078123120e 0x294412283890f2d))) (q (q (w 0x14040d1820f08ba 0x48c4838cb903b2 0xe263f7898c841f 0x241c65c842b0e29) (w 0xa8c46c442b83b2 0x83c1c4842b0f6a 0x7644838cb90246 0x14f45158714841f)) (q (w 0x209c39385730946 0x157c65c81d90902 0x17142e0838513d2 0x1404107821914a2) (w 0x68c42089070246 0x8640918a51120e 0x92a151c501041e 0x1404107821914a2)))))) (q (q (q (q (q (w 0x5e438c424b8246 0x4e4125850b0026 0x23cc220830119a6 0x294420183850546) (w 0x83c10c85c50b82 0x76406289070246 0x30e05085010186 0x6b401a81830bd9)) (q (w 0x2c0d440c58352 0x1444009400b8356 0x5e61da84508247 0xfd456b81610f29) (w 0x7660de8a468357 0x6ac6ca83b70f2d 0x358c22f863703b2 0x94056871100ae))) (q (q (w 0x10e421787190e16 0x298a0d5c4391076 0x10bc21d807506c6 0x76616081ab8356) (w 0x15c343806305cd 0x1c4438c80ad0e26 0x100c456887d004a 0x109c38d843503b2)) (q (w 0x36c438e40638e16 0x18e0d58063041f 0x86412087610e25 0xd9c01287110502) (w 0x58423387208357 0x1c3c151c7130497 0x29c46785830ec6 0x6ac0f981f703da)))) (q (q (q (w 0x18c1b380250e22 0xf9c01088348357 0x10c403180a70636 0xb3c29d40218356) (w 0x8418d83e710f6 0x860d5843100c6 0x21ec16780a51069 0x18c010831b07ce)) (q (w 0x1d52010c1ab0862 0x6ae3f487ad012e 0x2b7a173c12f0da5 0x26a406e43018abe) (w 0x1f940e5839e81bb 0xc6e02b8ad70fce 0x3b8c1c2c1d111b9 0x7600e806a8713))) (q (q (w 0x102c4c187d90e8d 0x118441f84031906 0x10c6735871c8857 0x9d221dce4b0fe1) (w 0x964231445d838e 0x117c32a827284b3 0xa040ce88a0890f 0x31244d287b6833b)) (q (w 0x12d620988c0893f 0x1722263ca8119f1 0xf5c1d245018806 0x71c1da85248a3f) (w 0x102427384448a4b 0x14fe09c86b8888b 0x1e3a2aac6f71021 0x80224fc49f1892))))) (q (q (q (q (w 0x17ea2b2c71d1c9a 0x154c4df457d9c9a 0x2a744da84708b27 0x17d60b086e88b83) (w 0x4a317cda30d41 0x130443b463586c6 0x326c0c6863e8983 0x2fcc598463f8502)) (q (w 0x1642145c28f0516 0x8642c6428f80ae 0x6f414282810272 0x11c1ba81888b1b) (w 0x62649684c711b2 0x6e2189c4690625 0x11a605281df1afe 0x2d722c8c22108b9))) (q (q (w 0x1a1e2a984cf16a6 0x213235bc3ad1051 0x244c19d446988d2 0x27fc455824708de) (w 0x157c5ad42478872 0x240c1fa8ad70da7 0x1a1e00986868db7 0x5ea22cc4590f4d)) (q (w 0x179475b455b8ab6 0x4fc58043ef87de 0x17ca2f2c1090286 0x23640e9813b0302) (w 0x7142e88a4107ea 0x16443ce41818132 0x202c3d887891012 0xb8432580888b23)))) (q (q (q (w 0x39fc47d4089992a 0x81410b879c8def 0x6a40ab812b01ca 0x1bdc3c4838d1222) (w 0x119445a84810c66 0x22613480890432 0xffa095c98f0c49 0x5340128ac900f2)) (q (w 0x238421389d28def 0x322c38747018b2e 0x156625285588ec7 0xee41d88a211201) (w 0x26a40be43b19352 0x1f3e55a87ce82fb 0x1f9e4d484310171 0x1fbe4d48a590f8d))) (q (q (w 0x117a231c9a908c5 0xedc06a445f9352 0x13d64d484f49053 0x26a43d8885b11b1) (w 0x1fb44ac8532909b 0x216e4d48a8a8a67 0xc243bc4750ffd 0x5ca43ec0031156)) (q (w 0x2cc14741738a22 0x10d423748819352 0x26a409448939a2e 0x49e4d481268253) (w 0x9e2092c9a90249 0x26a413b42799352 0x9ce4d4827284ef 0x9d20d6c9a90359))))))) (q (q (q (q (q (q (w 0x26a40d442759352 0x6be4d481ae8353 0xe6a1ccc9a90731 0x26a41ce439b9352) (w 0xe7e4d4839e873b 0xfd234ec9a90d39 0x26a41fc43f59352 0xb864d482e087f3)) (q (w 0x2bf21fdc9a907f5 0x26a424048d19352 0x11864d484608903 0x16c2232c9a908c9) (w 0x26a431045b19352 0x23b64d48bee8c43 0x167a479c9a917d9 0x26a42de459f9352))) (q (q (w 0x173e4d485ce8b7b 0x17fa2fdc9a90bf5 0x26a430345ff9352 0x186e4d4861a8c0f) (w 0x1a0a316c9a90c59 0x26a402346839352 0x1a664d48698808f 0x1a8234dc9a90d35)) (q (w 0x26a422446a19352 0x130e4d484c28893 0x11421f9c9a907e5 0x26a43b444519352) (w 0x1dae4d4876a8ed3 0x3822efc9a90bbd 0x26a424840e19352 0x20fe4d4883e8923)))) (q (q (q (w 0x129a419c9a91065 0x26a446544a79352 0x24064d489669197 0x24b23bfc9a90efd) (w 0x26a4493490d9352 0x24b64d4897e924f 0x14d2362c9a90d89 0x26a405c45359352)) (q (w 0x240e4d489028173 0x229a4a2c9a913c5 0x26a449f48a79352 0x23664d488d8927f) (w 0x20e2485c9a91215 0x26a40af48399352 0x17e64d485f882bf 0x283a4abc9a912c5))) (q (q (w 0x26a40e949599352 0x258e4d48a3c83a7 0x264247dc9a911f5 0x26a429149679352) (w 0x7964d481e48a47 0xe824b9c9a914ed 0x26a42d943a19352 0x25fe4d48a648b67)) (q (w 0x29c24c8c9a91491 0x26a405b49a59352 0x1ad64d486b4816f 0x27324dac9a915c9) (w 0x26a402249c39352 0x27364d48a78808b 0x7d219cc9a90671 0x26a426e41f59352))))) (q (q (q (q (w 0x256e4d4895a89bb 0x296240ac9a91029 0x26a457d49e39352 0xd3e4d4834e93d3) (w 0x24a235c9a908d5 0x26a454640939352 0xb464d482d093ef 0x1492317c9a90c5d)) (q (w 0x26a422e45259352 0x5e64d4817888bb 0x10aa507c9a915ed 0x26a412c442b9352) (w 0x28864d48ad684b3 0x47a512c9a91541 0x26a4558411f9352 0x28f64d48ab89457))) (q (q (w 0x1332263c9a9098d 0x26a455e44cd9352 0xe464d483909483 0x312524c9a9151d) (w 0x26a424340c59352 0x2e4d4800a890f 0xc6a12ac9a904a9 0x26a4147431b9352)) (q (w 0x6264d48188851f 0x116236dc9a90db5 0x26a42be44599352 0x6064d481808afb) (w 0x2222c8c9a90b21 0x397410a40899352 0x117c31b81ac9353 0x1e24387838d14a7)))) (q (q (q (w 0xfec18083f494b3 0x252e012894a8603 0x267a31ac63518d9 0x2941e2499f804a) (w 0x95e0128256878b 0x380219ac3350c05 0x943ba43ed87da 0x1dd601289e08c07)) (q (w 0x1b5a1ffc02507fd 0x1cd439149e18182 0x2042532c71514c7 0x39fc13a4a719342) (w 0x200a53bc45f0caa 0x1e1c3d7879b140e 0x5bc38f4a07900a 0x368c2de871e82df))) (q (q (w 0x311448e4a798e42 0x150c5634a8188a2 0x1abc2324a8b88fe 0x150417e4a8d9a4e) (w 0x15c41c83f508c6 0x5cc02545418396 0x27b64f6871282e7 0x2a3e3a281d71021)) (q (w 0x25a254ac2df176d 0x86c2f585e70066 0x1b6420d40338f3a 0x129c23a821d0d5e) (w 0x1c2402384650902 0x15da54ec7ff0c4a 0x2092550c2290206 0x1eba558c8fd0a92)))))) (q (q (q (q (q (w 0x317405f493b9276 0x9443fc853714a2 0x1cca06dca4701b6 0x1255ac7c70396) (w 0x11a55cc02d01ae 0x118a4d2c233134a 0x214a18ac299062a 0x113a55ec73f143a)) (q (w 0x223c3c44ac3884e 0x61415f8264911f 0x1a4c13b827912a2 0x12242a342658c96) (w 0x122620180e0857f 0xc8c18882ef0bf5 0x832177c4630ce2 0x129c38a4311893a))) (q (q (w 0x2b1e1de839a893b 0x25e456bcc9b10d5 0x25e601280750492 0x36c44bc863f133d) (w 0x265c05981a88c7f 0xde4435875502ae 0x322c23f870f00ee 0x254283863f0a12)) (q (w 0x94388845f0c6e 0x393478d89a8812b 0x2561708693012a 0x25604a80791b61) (w 0x65427c80790c69 0x23344a58793097a 0x1d4523807704a2 0x172204ac0951b62)))) (q (q (q (w 0x65c0cc80910052 0x291c12888cd125e 0x20e2014c02500c6 0xa43938865078e) (w 0x36c404a80250e22 0x25603a89348053 0xa601481979b62 0x58461e805f035d)) (q (w 0x1d8456083f480bf 0xf041e2419982c2 0x1fe45c480a70506 0x36c72688d0878b) (w 0xf144598cbf075a 0x193439187170026 0x1b5400240db8ff2 0x65c03a80db078b))) (q (q (w 0x36c403c80291b62 0x291c0ca88cc8053 0x1c74014870a81b7 0x65e6d089008053) (w 0x1c9c4cb84510e3d 0x11c41d683d50a2a 0x1c7c29f83fe878f 0x20042368f27101a)) (q (w 0xf1c45d8331079a 0x72c22843318a16 0x142c1988722878f 0xcc601480250e22) (w 0x12f62368b0508e1 0x34e06580d307fd 0xc0c551855f1071 0x26ac39380d31126))))) (q (q (q (q (w 0x12f41d683d307aa 0x48401287110a3a 0x34e198870b0052 0x346c00986d50061) (w 0x27cc20f849a8c7f 0x34c3918b3b0c7e 0x34e09080290662 0x1e742b585691cb5)) (q (w 0x4e40948a330f46 0x189c17086c7050a 0x3b44ee433188be 0x82436480ed81ce) (w 0x1c4c20fc45f0bfa 0x7fc0638005000e 0x86401288390662 0x107a0ffc1210196))) (q (q (w 0x29c198c007018e 0x9340ff80050f42 0x32c10c82510492 0x26ac52e828b0642) (w 0x4841d683d307aa 0x18d441741ff80ea 0x11c42198bf30852 0x1d419981ff08da)) (q (w 0x1c2c012871101a6 0x161c30340d38052 0x143c6d180c483ff 0x13c40538721018e) (w 0x161c2bb84c70af2 0x18dc17086f30396 0x7fc012871108be 0x8f410c82030e36)))) (q (q (q (w 0x90439487230476 0x4842c580cb047e 0xe7a062c70b01a6 0x641d181ff875a) (w 0x211439481210062 0x4c01287110396 0x31428584951676 0xa406980810e16)) (q (w 0x32ec02a833a818b 0x27cc2388545066a 0x20439383d508da 0x1dc062802901a6) (w 0x15458240c581a6 0x283c38640558bae 0x18c39480550e4e 0x322c277871311d6))) (q (q (w 0x100c23880c50e1e 0x1c3c28c802908da 0x23c3864055818a 0x1ca468d80130e36) (w 0x322c389889308de 0x1c4427783d50e4e 0x1c3c02a8519004a 0x20e2031c029018a)) (q (w 0xffa047c3ad1266 0x2064181808f0266 0xf544d5872700c6 0x9438884ef00aa) (w 0x1c3c64580290e16 0x170418b4029818a 0xf5c238846d11d6 0x18e0598a8080ab))))))))) (q (q (q (q (q (q (q (q (w 0x1a82062c3dd1cdd 0x7405340d38eca 0xd6c1d5401d90f2 0x4ce016831f000a) (w 0x8fe0188a670025 0x8fc04089db05cd 0x92601281330026 0x7443c8a47009d)) (q (w 0x4cc018428b8006 0x22bc227879f0516 0x4ce01483d10492 0x29c60381f31969) (w 0x291c1c1403b8076 0x24d40188879014e 0x25ac07142498076 0x93c48386a30506))) (q (q (w 0x269a071c2490142 0x38c4228021087a 0x38e09980291dc6 0x38a099c03b0009) (w 0x38e0148ee3070a 0x1f6a124c35b15b9 0x9c4958491042a 0xeb44d68ae300d2)) (q (w 0x9e17086930142 0x9c4828ae90105 0x2824533800300aa 0xac016823f0032) (w 0x9e6098af9067a 0x21e4027808d0501 0xf440018027003a 0xf7450984f8803b)))) (q (q (q (w 0x141ad803f136e 0x7601480e3003a 0x1bc03583db1135 0x7b405182810336) (w 0x7600e80278052 0xa0414281130265 0xc7418c830a807f 0x266c28b803080df)) (q (w 0x29c08d811900de 0xeac013803f03e6 0x110c50883550522 0xa403a80410a3e) (w 0xc2046c07f01c6 0x45c08a814900de 0xa44221808d0506 0xd5428f8a110756))) (q (q (w 0x1fc03a80a70082 0x38c013803f03e6 0x304a01fc0050052 0x1d82037c1bd03fe) (w 0x1bc3d0875d0456 0xf5c41a406f9142 0x44e0718728811b 0x1ba087c10f12f5)) (q (w 0x20403c88a103ee 0x9c01f81130daa 0x1c4401480e3003a 0x1b41b1401d804a) (w 0x1c6c7268490804f 0x1e457c871d067a 0x368a014c01d06ce 0xdc416d87210a1e))))) (q (q (q (q (w 0x1c6c0948af9067a 0x117c31389cb0d1a 0xfea01fc01d0e2e 0xeb42af8715038e) (w 0x8fc6098a0916a6 0xfc65386d50032 0x1c4400e870f0e4e 0x1b61ee8c12807f)) (q (w 0x15441a986350239 0x1aa46098069014e 0x6e452681bb15f2 0x1e403b8029007e) (w 0xc00e808d06ce 0xb400b80110056 0xc242e4403f80da 0x2bfc03589250122))) (q (q (w 0xa402481dd04a6 0xf6c41583d706ce 0x7401f80a30a76 0x27c41d540298022) (w 0x1da4393403f8752 0x271c1ea84a3030e 0xa400e80171076 0x1261568b27075a)) (q (w 0xfc02480810ba5 0xb02001c2ad0006 0x126014801d00ee 0x1c5c38d82350e41) (w 0x2cec3878ca70e26 0xb441d80130056 0x1260248029003a 0x1a62438e850e25)))) (q (q (q (w 0xeac1ac850f0091 0x11b2001c003055a 0x1b52036c3a7108a 0x11ba037c9ab084a) (w 0x329c09380e5106e 0x117c313806f1676 0x1be00e883b1356 0x5c45b84eb15f1)) (q (w 0x329c040802b0e1e 0x189c1e989b91676 0xac387806f08be 0xa441d801900da) (w 0x1b636a8003003a 0x117c3138da30251 0x12407284e280df 0x1b8c57c81270a86))) (q (q (w 0xc22f862700de 0xcec17d807b0606 0x2cec3878ca710e2 0x20ec036817f11d6) (w 0x1142024c01d0052 0x1c8c38f8727135e 0x304c59d8a6d075a 0xc0168013002e)) (q (w 0xac024806d0e16 0x1be00e80291076 0xf541e6847f0b01 0x1bc3688359087e) (w 0x20ec01580491126 0x74014800300da 0xa600e82c08007 0x1d82024c0031179)))))) (q (q (q (q (q (w 0x741b3406d893e 0x1be5088290803b 0x74046c0031139 0x20c020851e803b) (w 0x12404680290123 0x21141d2401d803a 0x1261ee84ce8053 0x15ca046c15707e9)) (q (w 0x239400e40e38b66 0x7140d640038006 0x44e27d8584803b 0x2de05b85f70901) (w 0x27c22d81050aed 0xd0c33085270a52 0x149a082c5691672 0x41419788330b5a))) (q (q (w 0x1b940e481c10aba 0xb843b488d30d8e 0x97a082c3b508c2 0x15ac6f8411584e2) (w 0x3b8c06180a6822f 0x4660b680250f0e 0x25b411b82b501a9 0x23f206ac4191bc6)) (q (w 0x216a08ec4cf0976 0x55c15741278442 0x4ce0598647035e 0x1df43c086210f09) (w 0x5fe244839a8293 0xc020cdc21d0af5 0x37e0e5846301be 0x105419389850931)))) (q (q (q (w 0x13d433d866f09c2 0x70624084650736 0x12e20e4c9ad09e9 0x120402b867b1442) (w 0x2fc14141498292 0x9ac4ba40bf849e 0x7b610c876083bb 0x1e640ffc2dd0f21)) (q (w 0x188438d42358f3a 0x1efc2ef87f6847f 0x254c44787d2849f 0xcbc27a425388c2) (w 0x1c7c11f8716855f 0x118c33882dc847f 0x1c240ee86e6856b 0x118444b82e10c96))) (q (q (w 0xbee07a8a2a83bb 0x622180c3b50985 0x129408241898442 0x200c19586c4820b) (w 0x1f1c3f288090ff6 0x332441087c68613 0x2d7c27d88f48617 0x1864005431787d6)) (q (w 0xc6611087408017 0xc763cb8a370f35 0x1c7218fc0c90015 0x3d448a43339a86) (w 0x99429643358f2e 0x2c2418742658656 0xc8c20c8200861f 0xd4e1df8a168687))))) (q (q (q (q (w 0x7361a181cd0be6 0x9921aac841094d 0x51c00542658d8e 0x992005c21d0436) (w 0x129a0cdc64b0336 0x87c53b4265837a 0x2084185880886b7 0xd8e4b68a168617)) (q (w 0x1312005c00b08b9 0x157c268837188e6 0xe16075882d09da 0x108a1d1c0ef044d) (w 0x109c19b8381138a 0x20246ea8810877f 0x1aac21143d19006 0xf6e4b187da87a7))) (q (q (w 0x10563ed8da510b1 0x1faa20cca610e1d 0x29840294429882a 0x1b1c1de8e328867) (w 0x11341de834c8887 0x122619585df1992 0x18940e387030015 0x192c3fb878502c2)) (q (w 0x2e240863305c2 0x126e07584ed09a1 0x81426884f7124d 0x17cc36186e10ae2) (w 0x120436c821b043a 0x3ac08484d08973 0x33c0648a8c81d7 0x11d446c84a70972)))) (q (q (q (w 0x1d54489873a8193 0x14b408582f48213 0x73c0ea826b1486 0x1cfc39d810b894a) (w 0x14b43ff41d583ae 0xef436042f587b2 0xe6c17682bb17ea 0x42c47d42bb8bf6)) (q (w 0x132c289870f0e6a 0x1fa2085c2e10d8e 0x1b844a441098212 0xeb407042ed8be6) (w 0x12e61d6845081c3 0x12ee4a883ad0da1 0xed456889510fed 0x1c2c0eb88d889a3))) (q (q (w 0x177c221862c83af 0xbcc1a6444385c2 0xee40494287850e 0x38a049c0030e32) (w 0x264a071c1cf0ad6 0xd3654286eb0a9a 0xee632988830ac9 0x9e2278c9ad0af9)) (q (w 0x28f43d14279828e 0x28b43c844f78f2a 0x12600980488a3f 0x133a13cc1c304f1) (w 0x3902294c11316ba 0x150e470853b83d2 0xe6a2a2c5d50239 0x276446f455d92da))))))) (q (q (q (q (q (q (w 0xd642ea83a48acb 0x324075841a8aef 0x774402441b88ea 0x97612e87fc83bb) (w 0xe944df833d15b1 0x106e20d8a9c8af7 0xcf44e482ff0b7d 0xbfe2a3854b0abe)) (q (w 0x15f63e0820b0e99 0x1b420e4c3ad0391 0x15d4548458787ba 0x16b63d987c68aeb) (w 0x234c47788970af9 0x262c4dc8c548afb 0x170625a870c8b67 0x172623789ff0675))) (q (q (w 0xa1e19682870bf5 0x1c62157c3c3055d 0x2732082c003020a 0x12a40b1815b053a) (w 0x2cc54c81af1492 0x18cc3cd87790f32 0xa1a14ec4810d5a 0x355a143c2e10d8e)) (q (w 0x16b42ac43c389b6 0x1f0c3df87c7156a 0x10e45068af489b7 0x230c3c84559804a) (w 0x1e822d6c7990f2a 0x1756059872f051e 0x1e820a6c14d07fd 0x1e643ce872f078e)))) (q (q (q (w 0x1eec2be87c8878f 0x17de55b87128afb 0x30f40de81ed0501 0x1e5419a87a28c0f) (w 0x14640cb870e866b 0x14440cbc45f0c4e 0x237c021894a8c33 0x145430c46359092)) (q (w 0x18fe480870e8c33 0x3bac4f38aad014d 0x1e543d18915075a 0x189c1c8464d9b4e) (w 0x21e44cf46a388be 0x6565238251032a 0x29a360c61910b9 0x100c45788b310c2))) (q (q (w 0x110c66483ad0f42 0x1e643ce8a2b0a3e 0x118c44185ab0f22 0x1b464d685fa8d87) (w 0x1b0c30385131b79 0x1b04265845f0c6e 0x1b8601588bc8d87 0x181c3b287938e1e)) (q (w 0x1b0c3cb845f0c6e 0xeb460946c3804a 0x1fc00280790172 0x1d523e9c6c30f67) (w 0x20063fe86b500f2 0x181c0598d9b071a 0x1c3c3e98719046a 0x118c33880250a26))))) (q (q (q (q (w 0x1b04361845f0c6e 0x181c3b288b8846b 0x1e5c22f8637004a 0x368c3034235846a) (w 0x8d628382348d87 0x1b5400280411339 0x43c05280fa8083 0x1b0411a804081f7)) (q (w 0x13de28f84f68fa7 0x13dc22f86370d85 0x10ac37844f7804a 0x100c012819505a2) (w 0x160c23188830616 0x1e5449b8606832b 0x1b0e22f8637004a 0x100c52388af147d))) (q (q (w 0x1a3401288c10856 0x1c3c0ca86c308c6 0x260a0cac7190a26 0x26b42fd87e30262) (w 0x65438c84631106 0x1c3c36082350fa6 0x8d43e9819509ee 0x143c283871d0d82)) (q (w 0x8d603c844a832b 0x1e8454b80b30f25 0x2b4a215c7990f3a 0x1204356842b156e) (w 0x10ae03f81950e42 0x1e543c8851f04f5 0x1014157800e8897 0x1f1c23a84a5080e)))) (q (q (q (w 0x1ab43df87bb0f86 0xeb4473400f8902 0x3c391802b0bbe 0x112c55b870f0da2) (w 0x1c8423186710716 0x1f1415a824e880f 0xbec1848161076a 0x10ac203871904a6)) (q (w 0x1b0424086d9004a 0x261c62c42b5832a 0x332217dc7bf0f8e 0xcf44ce44079c9a) (w 0x11d4387854b0056 0x1e443df8161156e 0x2e62015c4810db2 0x168419e84a30b3e))) (q (q (w 0xe2215c58b074a 0x10ac2af85cf061e 0x18ac14486730dba 0xdbc58d857b0566) (w 0x28ac28f8cc9075a 0x220c338879d14aa 0x1aec24086d908c6 0x237201cc38b08c2)) (q (w 0x22cc3708e4d0592 0x220c2ef8cc9075a 0x2adc387872308c6 0x1c8415a802b0072) (w 0x32c2015c6c1032a 0x2efa01cc8cf03da 0x1f240b3849b0ace 0x152c2af83490072)))))) (q (q (q (q (q (w 0x2bc05a870f0a8e 0x58455b860708ea 0x117c31b87910f7e 0x118435d84810db2) (w 0xb743ce40398e32 0x2be23186710f32 0x177c19583930331 0x2bc39184630ce2)) (q (w 0x1c8401587190072 0xae38e81950d82 0x69201cc9ad0fdd 0x1c4c39080af956e) (w 0x34a2015c02b032a 0x6543908713156e 0xb7438c402b8056 0xa1c31541958976))) (q (q (w 0x66615784c3077a 0x2ce46ed8ac70cc1 0x11ec35286570332 0x144c38780b3091a) (w 0x1f0c3e382af094a 0x132c01586c10f7e 0x120435682e10d8e 0x7b64d689e28333)) (q (w 0x118c44184bb0e45 0x177c1d68842850f 0xa2628986c10e46 0x16c1b48a1f0cb1) (w 0x286c28f832300b2 0x278c18584d1049e 0x220c226867f076a 0x26b451e42b588c6)))) (q (q (q (w 0xc3e3f0880b0593 0xa2438c4323880e 0x1b04289870f056a 0x7cc06d42898332) (w 0x6540f142b5948e 0x118c4418cc90ce2 0x22bc15a80a683c7 0x1e421d4349889e)) (q (w 0x100c0f1875d0692 0xa243fd88091992 0x118c441802b0332 0x10b44d341998e3a) (w 0xb9c1ac84df00f6 0x8b465f407b804a 0x18d44468a511116 0x7dc03c812c83c7))) (q (q (w 0x8b603c8efc825b 0x1ecc0968d010736 0xb243dd412d8a26 0x2d82096c7c9025a) (w 0x20043fb42898a7e 0xb7439f42898512 0x19fc338829913d6 0x1f3c12742c988c6)) (q (w 0xa1c38c82890592 0x78c09685130e1e 0xa1e360802b0332 0xa2623188830645) (w 0x2acc02d813304b1 0xa643238a1f02be 0x117c31b84cb0166 0xa22099c4810d5a))))) (q (q (q (q (w 0x78c360812d050e 0x143c38e802b0332 0x1dbc23f412d8a0e 0x4e4317419985ce) (w 0x301c387895d04b3 0x29c67b802503a2 0x22bc0a581ed127e 0x220c38c830b0806)) (q (w 0x2e7c05341d188c6 0x22bc4d684f5075a 0x118c441830b0806 0x8643a0879c850f) (w 0xa1c67b899f0bbe 0x74428b870f0072 0x1c8401281990e32 0x2fc08640398296))) (q (q (w 0x1b0403f894b0072 0xe6015812d0296 0xad43a689ad0d2d 0x22bc3c887bb014e) (w 0x31f413f8a34821b 0x1e7c01841d1919a 0x252c0a981d10516 0x4342ef83ad136e)) (q (w 0x1c8400988af0e46 0xcac16841538296 0x43405382b510ae 0x1c641858403115e) (w 0x52c231888302a6 0x124c05f8c98821b 0x2fe31a855303c6 0x2fc36080390219)))) (q (q (q (w 0xe638e802b025a 0x26b44f180791df5 0x220c3d987190616 0x43601c86c108c6) (w 0x279a0a9c0250331 0x26b445084f5075a 0x1dac3ac419983ee 0x14d419589d51016)) (q (w 0x54c38b80790332 0xe401586c1021a 0x82c3ac410d825a 0x332428f86f11016) (w 0x220c34689830bf6 0x1bcc22f85fd08c6 0x434278415385c2 0xe638e80390d82))) (q (q (w 0x1c3a086c16d1dc9 0x5b428687331102 0x2084201844f014e 0x220c38c87c70f7e) (w 0xb9c22f863708c6 0x1424061847f004a 0x2cc35141998a6e 0x436061810c83a3)) (q (w 0x33dc513833d11d1 0x118c33f8199021a 0x94173871900fe 0x666284847f0a6e) (w 0x8643a08ef11449 0x113c06d870f133e 0x43429b80130a1a 0x9fe10c874083c7)))))))) (q (q (q (q (q (q (q (w 0x36c387899f04aa 0xe6c201850d089e 0x66408681e319ee 0x1c620ccc5370e42) (w 0x7dc3f341e3846a 0x131423e8ec9033a 0x220c38c81e31b4e 0x252c23f8463162a)) (q (w 0x1c740cc807f0a12 0x1b04015812d0072 0x241446d876683c7 0xa1e2be8790846b) (w 0xe6c1d689b70105 0x118c44182351306 0x118c44182348513 0x82c3ae42358e3a))) (q (q (w 0x1bcc2aa83b50cba 0x9541cd868d0bfa 0x1c64231845f05c2 0x1c8414482351306) (w 0x14f211ac71d0332 0xa0c08d84c50b36 0x252c23f80a7029e 0x279c4db85091142)) (q (w 0xe6c2fd83ad0642 0x46e42f89831b4e 0x1c3c3268da10d45 0x118c286811b1106) (w 0x6640f182350a12 0x4b439080390e3a 0x94388802b0d82 0xe634e81c08057)))) (q (q (q (w 0x46e1d68f27103d 0x15e2096c2ab0009 0x1074115876b16b2 0x237a0a7c2e10de6) (w 0x1b2a0ccc8491c4e 0x118c44180b91e8a 0x1c34105871a8173 0x46c67b41c18e52)) (q (w 0x30f415f85728237 0x20a0f1c1610ac2 0x3b8c0f0803b8076 0x11b20f0c58313fa) (w 0x11b211ac4270c46 0xa644985890052 0xe042df84d91595 0x289a12ac42708da))) (q (q (w 0x1b9426d860719de 0xd1401280b305c2 0x18dc231867f0d86 0xeec2a0428988be) (w 0xa2439d87fb0517 0x144c288870f04aa 0x7860f080290e32 0x1bac2af88390e4d)) (q (w 0xeb41eb870b1356 0x78403d812308da 0xddc1e1840080f7 0x28c41488dd91406) (w 0x22bc03f834d02ee 0x109c561846d13fe 0xe3c1fd4177804a 0x2e6c0de855f035a))))) (q (q (q (q (w 0x100c0538ae307ee 0x1a34771846d173e 0x95622f863708c6 0x11cc144ca1d12bd) (w 0x13ec2af84e31062 0x28c445689f90dd6 0x9541d683e707c2 0x1c3c07d80b30e36)) (q (w 0xb8437287190a26 0x144439384810d5a 0x3ee0f0807b02ee 0xaae01582558e3e) (w 0x25fa15ac91d1579 0x1e843a182bf80ae 0x144c38780b3056a 0x1b9435684db0532))) (q (q (w 0x118c17084810cfe 0x103436f42b58e32 0xdb41a3856f036a 0x194513828f0012) (w 0x1a3431b84af00ce 0x5643b486010cfe 0x72c41c846308be 0x1efc318805707f2)) (q (w 0x1d5439d87fb0fba 0xaac15a87990fee 0x1c6428881770ab2 0x7842d5802500f6) (w 0xefc1e940098056 0x2adc6e7860680cb 0x22a2033c45f0c6e 0x22ac03383c7075a)))) (q (q (q (w 0x178203dc5190e1e 0x267c23788930b76 0x165c0a588ab0d56 0x19623f806500f6) (w 0x20c01d88cf10f9 0x19c389403b9dc6 0xe240a5c70f00f7 0x78666d87f482ef)) (q (w 0x1e643d084a51531 0x1ab401280670f3a 0x100c41f428f8902 0xd1451383ad08da) (w 0x1c6412984db0586 0x19fc1df81770052 0x1ab417086e508c6 0xa603280250902))) (q (q (w 0x27fc1f883890a35 0x11fc21382e708da 0x200a0bbc597004a 0x23c3e387e504f6) (w 0x1c2c4d583210606 0x4c01d846d08de 0x5dc0b284630ce2 0x1c8201dc0650052)) (q (w 0x1c4c6d1808f8d46 0x59601283890e1e 0x1c9a155c66d078d 0xb2614c870b10a6) (w 0xb240f0c1e10fb9 0x136c14889ff0806 0x1c640b2c16513ea 0xa42cb81770076)))))) (q (q (q (q (q (w 0x19fc34686e500ca 0xac004846305c2 0xee0aa883e8013 0x44a032ca7314f9) (w 0x109c11a85c90c3e 0xf54582846c82ab 0x144c08742359552 0x172427d88370d9e)) (q (w 0x1c3c41f86c2821f 0x55408784030a26 0x2f444dd82350e32 0x26ec11a815500ca) (w 0x1cbc3ec873680cb 0x9423683ad0292 0x1cbc02b85ac821f 0x14141668bcc82ab))) (q (q (w 0x11840878435115a 0x157c03d870f119e 0x1c640aa816103ca 0x2fc1df867f157e) (w 0x118c5e889bb046a 0xac004806580ca 0x1ba419e83c88013 0x1c3c0598db70ffa)) (q (w 0x1c4c0b086070dc2 0x1b6422f8637004a 0x3b3c3c8407b8902 0x43e3ce87990f42) (w 0x275c19d80790595 0xfe439d807f0dfa 0x58430380b31b6e 0x187c289870f021e)))) (q (q (q (w 0x18dc012807b0e32 0x144424086ad08be 0x55616484da80f7 0x1ab42528d2d0e2d) (w 0x79639187270902 0x1c3a164c05b1565 0x1c6437082cb83ca 0x1c7c288807b087e)) (q (w 0xb36004802b00f7 0xc8e05986070e25 0x12f21a3c45f0c6e 0xc8465b434987ae) (w 0x12940e5852d0ed2 0x1f921b6c2e10d8e 0xe063d088110992 0xa6402c805b0761))) (q (q (w 0x1e543c885ad0c42 0x2a1a1d8c4630cfe 0xec43d043bd82c2 0x120436c8719077a) (w 0x243c2fa87fc8763 0x1c641d887990ff6 0x10602084810db2 0x93405383310009)) (q (w 0x1dd410c83c70492 0x15406583ad1426 0x144c23689d70e1e 0x1c62020c0410026) (w 0x144c38f80410596 0xac00482cd0083 0x4e445b42498a22 0x252c49e424d87fe))))) (q (q (q (q (w 0xb36059808e8597 0x1ab44b4870f021e 0x1c6438f807f0902 0x2b4a087c1970692) (w 0x11fc173807f051e 0x55438c4331804a 0x1b94231867f0662 0x556087819705c2)) (q (w 0xcc64f48079101d 0x252c520833d144d 0xb9c03f87190c62 0x1ff439d81cb0662) (w 0x1fdc3fd87bf0fea 0x19fc23f810f02aa 0x43e012819708c6 0x16341908cb708a1))) (q (q (w 0x129439484e70b3e 0x1c9c17086f30d8e 0x1c3a0aac7210e46 0x82c33a87550262) (w 0x1f743df87f50ffa 0x1a340aa87990fee 0x1bcc22f85fd08c6 0x65c23086bb05c2)) (q (w 0xcec2384131821e 0xfcc1d6833193e6 0x32f438683810396 0x118c346870b09de) (w 0xb84379845f0bfa 0x43c0cb828f0e1e 0xdb4538428f8262 0xffc09c82f50e46)))) (q (q (q (w 0x1c2c17086c709de 0x4c23783210262 0xbd60cb810f051e 0xf1c17a82cd0e1d) (w 0xa3c009846d075a 0x1c7c0988197021e 0xa6c14a80f2851f 0x214c513840f09a6)) (q (w 0x18c43ea82db09ce 0x1f743fa87fd0e76 0x136c0aa87f70ff6 0x4c414787190556) (w 0x19fc3388197021e 0x1aec17086e508c6 0x924079c02508c2 0x1c3a087c0090056))) (q (q (w 0x117c31b85130646 0x1c4c09987328263 0x2cc0de81ad00ae 0x275c38c870f1142) (w 0x4c421f80790a26 0x2afc288845f0c6e 0x4c23641558e3e 0x4cc38b419787aa)) (q (w 0x1c3c38981970e32 0x55428881310a26 0xf942d941318e3e 0x212c56541559316) (w 0x926236846f07be 0x26e421285d71c3d 0x5560aa82350492 0x6742ce835f08d9))))))) (q (q (q (q (q (w 0x1fc4a588e9098a 0x55423f802505ce 0x18fa0aac13100f2 0x67628c845f0c4e) (w 0x1fd43fe820b0ea9 0x67405989370f32 0x9421b85190e1e 0x117c2fe84630d1a)) (q (w 0x55409882e10de6 0x18ec3fc8cf0833b 0x201452f87568493 0x9240e08720851f) (w 0x1a3438982cd0e1e 0x1bcc22f85fd08c6 0xa560aa813105c2 0x1d54124c2490e1d))) (q (q (w 0x1fd43fe820b0cea 0x1e643fb87dd0f7e 0x1a340aa819d052a 0x1bcc22f85fd08c6) (w 0x4c423086bb05c2 0xac004810f02ab 0x43402b872e8013 0x1cf2087c7910efe)) (q (w 0x4640cec8031102 0x117c31b810f03a2 0x2cc2087c50d0e1e 0x13940f085950806) (w 0x1efc3fa806712ee 0x1c3c08787990fba 0x118434686bb0a1a 0x142c1d6871908c6)))) (q (q (q (w 0x141c4448495066e 0x2208cc0090056 0x93438742958a0e 0x189c56286f700f2) (w 0x1e6a126c02508be 0x2b6a14dc79519b6 0xdcc55082d9067e 0x1d5c3ef854f07ee)) (q (w 0x12ac14d86a3100a 0x2cc04887191a5a 0x1434143870f0d22 0x147444f89130806) (w 0x17f4231868d08c2 0x1ab417086f308be 0x246126850b0902 0x52a030c0611675))) (q (q (w 0x2cec0098061029a 0x672030c24d0a16 0x18dc05985d50d46 0x18438c8d2908be) (w 0xa5438f80618122 0x24608c80090056 0x197c2bc833f0fad 0x11ec11583f702b2)) (q (w 0x20143ab87df051e 0x7840e880670c8e 0x1bcc35682870536 0x1a3438787190bfa) (w 0x117c170848108c2 0x32ec231850d0552 0x38042858ac90806 0x14dc2c5850707da))))) (q (q (q (q (w 0xac004809100cf 0x7e00f83948013 0x3f2018c1210061 0x4844eb40918242) (w 0x466090877081fb 0x13a20a5c121109d 0x484371414d8242 0x7860908704833b)) (q (w 0x259a143c1211cf9 0x484065428f8242 0xa56090837c8197 0x296214dc1211029) (w 0x13bc38741218242 0xce019870e8553 0x1c3a166c4330e1d 0x150c38742d98a76))) (q (q (w 0xc8e2b2870e85eb 0x1c6219bc3890e1d 0x182c04d433f8006 0xa0c60389888137) (w 0x10bc06d436d9dc6 0x287c16440db841e 0x16c4bf42c98c8e 0x1ab450f86471566)) (q (w 0x18dc059815f0902 0x7fc3ce437388be 0xdcc38b41ff8f2e 0x19c426581ff068e) (w 0xcfc28888b908c6 0x7fe38f85070056 0x31821a2c3450db5 0x1c7c19f84630ce2)))) (q (q (q (w 0x172c6948717135a 0x74438943478056 0x7fc39083470e3e 0x7fa1a3c50f03ff) (w 0x9240e04373834a 0xe140ab864e8493 0x183c04d42298452 0x89431b83f91bd6)) (q (w 0x3bc19f845f0bfa 0x89641987268137 0xa8e1b983470545 0xdb41bec1391a1d) (w 0x189c38980db06db 0xac1b9872108be 0x112c3cb40db868e 0xe161be82828703))) (q (q (w 0xdb46d8425184a2 0x19c41c082510e3a 0x36c22f84630c4e 0xd1c39085150a12) (w 0x36e0ff802b06e6 0x12bc2c6811707f5 0x2b84273813d0282 0x1e8c28f83391066)) (q (w 0x3d43cb87a10f3a 0xb8437986c70006 0xdcc1a3872101b6 0x142428a802b067e) (w 0x11783fe 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,216055242899462),(1,1761313),(4,1035934029649993760),(5,4868347812305061599175295669592096),(7,2765619113909768324651338066499130726038487072),(9,995415378846400626),(14,11437274089914821189654),(15,65289816583986525561307271),(16,1139532212229529633),(17,65289927304998758634430612),(18,1581239),(19,8043730759781178212467),(20,42041865998561619598793714895892144183),(21,123158255845408),(23,1035928528602734689),(24,13825523759),(25,39880612679051971493016952066006925318),(28,309519467786268800557179781152),(29,126039851265290379261861943),(30,5132066189152294008878099034480755),(31,981902929555505267),(32,343045836792535509779543297358962206654519),(34,2398342467801598705697),(35,35738154827808),(36,76473745551076932749303922),(37,1035946125620830322),(41,9150666050926625734753),(42,123709487784050),(46,4169401059854355226653),(47,93695994037013331371630617),(48,41875712501564385193251499563155251255),(49,886430052355757592370125135919),(50,626472924366146536767973965879),(51,75264524637605816436211767),(52,1135009365041283120),(54,76169411023201242790191159),(55,118211728785612),(61,41875712499088807346135656964772282423),(68,74962256289190363632361504),(69,5760432135305891039584357900877853),(70,98410049232918),(71,128646820257830),(72,128654404575279),(73,4464621016031213133857),(74,1695901),(77,170161290204281780333707444204925043875868),(79,222104838832168),(86,139102583791803),(87,1040394743022313527),(91,2454453844411180794473893188698150),(92,9298275991629310205984),(94,9298086840439994327101),(95,76473745650166569039773810),(97,139104395567159),(98,1139547609352282265),(100,492749472769627473792103545255422111186976),(101,9150666030585996312623),(104,4132543599405718667321),(105,69521499588894111385903146),(106,8276094731445308140653526317793302),(107,123158188417057),(108,626472622282310626644432740504),(109,9335169517162876846135),(110,623994323983093688972834766890),(111,36574212297355937968234518),(112,76472675635365371458289696),(113,7708246677015855167253122675867701),(117,13355924648405873598509),(118,17833685210873310782750726),(121,5111781310923889784506926149091383),(122,9150593984536695742522),(123,1585320401323098144),(125,344406966260219263633396683187700793925687),(126,131954348826671),(128,1049465170840576134),(129,172630640910381),(130,37783396483986388672765985),(131,85772108046369),(132,8892366527523834789912),(133,71028967239887428214333472),(134,1139543209829146679),(135,344406966280499190102234241971774301069367),(137,9335174026811630264434),(138,1072075721242680591902941913106),(139,9150593972991823396919),(140,8486340044052197433391),(141,9150593980686123450457),(142,9335174024612539990130),(143,123151476981792),(144,72544035498868365467181078),(145,1058467423098429554),(146,1360113478899417126),(147,4611978784842451255321),(148,166029477404710),(149,8854982126673315880992),(150,118761685901458),(151,15167807602),(152,5111783786804005248755623366443063),(153,581866276650408881920485548079),(154,83571004416057),(155,1139534413333717165),(164,569518312129322200471960215577),(165,569508639911113083534466506799),(166,126456119320623),(167,75262421235833074935398429),(169,41875550185333850068399038789860319264),(170,623997044287575776218175717431),(175,11437373171306787553299),(178,154694805502440157931502441295479765842415332784785576332981100599),(179,896344759624742151614636867626),(181,136901480063090),(182,132504104542361),(183,128658296430691),(184,12550856818),(185,1035946124077326450),(186,102816350888050),(187,344406966260216787753318229531739108622450),(188,4464621029226963460152),(189,819754100241612915),(190,311),(191,76469022639588679740751904),(192,240187873598638334005766987798),(195,1116998272919207993),(196,309521281802300121991927521312),(202,7140235190624525613766207412494368),(203,9187491978484712587378),(204,76473745587089785239273586),(205,68457675951880885720917222854052151328),(206,126456119574575),(208,39881383643388025501506792008601681967),(210,1892398),(212,1396146674501828646),(213,8486511185786510819361),(214,1396146674501730326),(215,1396146124410372118),(216,623994323614014674710999457824),(218,190221686366282),(224,940939013525975979599879561275),(228,8855446081007952601120),(230,58488567355921001171205125268318715929),(232,481941788937347119),(233,292759817054060569),(234,61149356153909368382234678588799950905),(235,684613668176363552),(236,9335047902377999753249),(237,123155503390753),(238,623992506203507668607664840736),(240,8486470661088258187311),(241,62481221061005004897964556338986418231),(242,74962256181060543342633007),(243,824256599686324359),(246,72543814246030822563569696),(247,136902151200949),(248,1139543211641249949),(250,4237642536536581450522740695042061408007585844),(254,6125901788082387373775800200724527),(255,1035951072551059511),(256,1585320401323032608),(259,1414163272303001642),(260,172627352576050),(261,940939013525403961419945697309),(262,172627285393450),(263,123155772538913),(266,1585320401323098192),(273,9187577558970179969070),(274,1116946040076558416),(275,238048294428714),(276,940943842255763620476385353773),(278,9298145414724216135758),(282,1121528263711842510),(283,1540279456911376406),(284,37478951172067865624117276),(287,8486484171882576412759),(291,1139534413333504153),(292,63145348291008883626212494923094515758),(293,1053905538683166767),(294,5111781311226121239410585187655866),(295,72544035606949261717733408),(297,4868357730336064831845895062315120),(298,42041865998561921830248618553186132023),(299,76473745587108477003858034),(300,1035927981731995690),(302,76170812597398444479758378),(303,130868618315755808209887250),(304,15975704562301630013472),(305,2535598340524442603861469882122289),(306,101709188038688),(307,56628540203050),(313,1441187618913452080),(314,1441187618913452064),(315,1441187618913386528),(316,11806425149669825126432),(317,1504261105521393743),(318,7018253522754801600077295279267904),(319,103911029956655),(323,8633923006042299793455),(324,59487821159194543596866790298415980591),(325,544998782669348889),(326,104581233990652157318070354),(327,1080899648455303200),(330,76473192036149335736811567),(333,1360192648165842982),(334,38884584291486334148847883814657450006),(336,846849518089030855946956030024),(337,1008912431886262327),(338,1117024664621424808),(340,1286190),(341,614090803521191640591881420855),(343,544997683828957216),(346,337599989592380277193200826576202172784695),(349,492749472789902454848825116186344350384160),(351,7120835058058752548889),(352,105563586494497),(353,59487983428382150590640564383324520527),(354,76473745632143375913828466),(355,7464550728467797809687260811755567),(356,487303293079914274662962598292387327565842),(357,68312352552519121348214898),(358,614090803521065538150564896814),(360,614085967374930066595136536608),(361,69521278376644494291419251),(362,109412029908202684592807978),(364,136901479964718),(366,12322934004627232448591),(368,413),(370,8707921672961711906989),(371,8338914727845095194738),(372,8634067138824709456076),(374,7626493056676983223108830841110568),(375,53331616178208),(378,76473745560066538072850478),(379,14832820437),(380,37480722275694266527842348),(381,7505115550092805134704699698167858),(382,1932092624492707862),(383,7505118023555179703296150748282930),(384,307045703955184262902547406880),(388,5030631863655118179298559530901591),(389,871584749913088770774127009824),(391,623994323614131779297501519904),(392,7343089025934010249439671780597802),(393,100948663637102303665315858),(394,56630687948874),(395,76473745627640326176055410),(396,563008781655957551),(397,623996741243946144036853047321),(398,856725237610909689315068600378),(399,51509653781110971594074648733632790567),(401,9335174024062179360814),(402,13577366650333038239821),(404,1008911879848075288),(408,1080987620124246216),(409,123159933321309),(410,7140032177226853760242391315857440),(411,139101174177838),(415,704545),(416,34759974995184208725999622),(417,12987070831176561827872),(418,75259875432023017860251670),(419,1058469070687911991),(420,1080987620057137305),(421,9334894775044209459368),(422,76473229073770265229754482),(423,11806425149670160793647),(424,76473450434699150415782092),(425,1010265462141119302712112185369),(426,9150449851748313333792),(427,76473745654661923538010226),(428,120410953375858),(429,9150404751430206619677),(430,111829881547431942942285874),(431,14832812243),(432,8117553798412569755763),(433,1010265462141119307110360383520),(435,123158188490785),(440,134152364900451),(441,1008912431885770798),(444,132503701987442),(445,1103501769634365555),(446,1360184401426079791),(447,139104932995297),(449,828755250638954631),(450,11142702718609925824559),(451,121510330310792),(454,8855473083357954695207),(456,1360145915297783846),(457,12322825909438941618199),(458,7969948288735704662152),(460,562985690770702365),(461,53332488683552),(462,29319845722916825407553568),(463,563016481593032760),(464,62129386946608),(465,1950117466550525999),(476,11843944725587562201120),(479,1139539363686473843),(480,136903627808882),(481,73753219811644692762083442),(482,119861197029491),(485,36271058496239748084465688),(487,7342856270845887706032054364495914),(488,7342856273263960832298133620219951),(492,9150666053128802877545),(493,8634085152673193787484),(502,136905372737693),(503,5132066194593862289307869608345714),(505,76171182108771461058199608),(506,30790016974870),(507,190221686366290),(509,66528238829624),(515,106394770266947364672102432),(520,100953940049995807582715983),(522,856722215075089790353680367703),(523,1837521980522823709),(524,837770145065492526),(525,2268364313744760512468502519635505475591025628531971776544),(527,2213875031462885261318),(529,139103322202320),(532,856725237611053849034976133207),(536,123155503587415),(539,136904298848413),(545,2515318406498379772376978660384800),(546,2535581007247682051848164851703840),(548,563013731606028348),(550,12987052816778052313120),(551,1139531664957284466),(552,544997684231733304),(553,35738087669789),(556,70730204191755526925606976),(558,11806461178467179749408),(559,432),(560,416),(561,428),(562,424),(563,58827831918639),(564,1121499123834781831),(565,76471494611385895008600089),(571,61479310120983581885907971940762877992),(576,420),(577,15705333875),(579,35738154893360),(580,61151627521332319459823603763085172768),(584,6174761042),(586,139104395993303),(587,6368825186185023938097789209231366),(588,846853145309220565352855535686),(590,105556874756128),(591,1135012671697158205),(595,35737886392352),(601,33853797224871843798065196),(602,12765709912188457246749),(604,977347647177023544),(605,871575984278145038657843224608),(608,9187564034427402395801),(609,307045703955184262902547415072),(610,134155586650226),(611,563012083009683516),(614,517973337956999210),(615,1139547609688113266),(619,134155586912370),(622,5030631862445970836595770831593519),(624,1504253408134668358),(629,950361788238839923),(633,33853944816841031007174696),(634,53332220182560),(636,134154512908402),(640,1139544861982556253),(641,104581381609640746623664220),(655,8855364999164914704442),(657,37783101264017565820608544),(658,36574175444400187866800160),(659,1657386792527921232),(660,9335174026811630346354),(661,1657386792527724592),(662,1657386792259289136),(664,1139543211977154769),(665,7140002459411986941418864359735375),(668,102816350781554),(674,9335174024612539981938),(676,1139547609419292786),(678,134705409843314),(680,134704335839346),(681,139104933027954),(683,1693419988130136120),(685,9335043393282626437235),(686,15052980063894223028256),(694,136902151209131),(696,921139219441970303187357696050),(698,1121513417552896114),(699,1139547609620996210),(700,1711436585662906428),(703,8855256894083166822423),(704,9298276030116244635762),(706,1139547610761887858),(707,1121516718168154226),(712,6490995069910590485377454237941792),(713,76473745650164371560136818),(714,1139540463198052466),(715,9335133493865563725938),(716,1139534964968824946),(724,9187577554574884929689),(728,481935743771099215),(730,124259646742642),(731,1121520566459342962),(732,76473745636648624875774153),(734,517972787932479526),(736,12765849529276074516567),(739,176475643273266),(740,1080987620392681676),(741,1695790),(742,7707625170669437038695704552898632),(743,63779392733266),(744,436884901674221593),(745,1040433780785995891),(747,1135044009322422387),(748,563009333223759931),(749,9335174029561080242357),(750,108203325476538537428508710),(751,508960090113040416),(752,9003029041347177382002),(753,96718677764131256539545629),(754,37480722140570882396266543),(755,213856219643910),(756,7626800101776549316084055187292256),(757,213308745809960),(758,34456525915544702910005266),(759,222652312666118),(760,224851335921670),(761,224853617901608),(763,837732759790608431),(764,34156139261156903793131568),(765,53332488618016),(766,3547451),(767,544999334170386520),(769,9150454358104304099480),(770,3514653),(774,216057524879400),(776,220455571390504),(777,11585037196439035723823),(778,4027015218),(779,1139547609419415666),(780,13893058615),(781,6567603902872359231548),(782,3383599),(784,4243215057748501389391),(786,544971292731113504),(787,3547439),(788,1139534415481372825),(790,544988887400448032),(791,1035927973074952234),(793,3449143),(795,3547447),(796,76473561092630749182853276),(798,2580783),(800,9335169523761758806131),(801,233104854622267),(802,940906974040123966614305194044),(804,8458388799046729633446774136520764),(807,481918149437308975),(810,3547457),(813,3187015),(816,222656742391880),(817,224306009833544),(818,3318099),(820,11806479192865622130736),(821,36574175471421786637852720),(823,3481935),(824,3514703),(827,3383639),(828,9335169526510873321587),(829,3449175),(830,3383355),(831,3514711),(833,563012083009585200),(834,109412398870107956041179215),(835,76473745654661374050680946),(836,7600923335263932358715),(837,4612194960923368480800),(838,3514715),(839,8634004010904221769771),(842,126037084298727963754987549),(844,517972787932512298),(845,563003285909995552),(846,563003285842886688),(848,26391433527334),(849,58827831894054),(852,837770147146031219),(853,9335106467318923386994),(854,3449191),(855,3481959),(857,15101296721),(858,4612194978516896579613),(859,7708108006273021775885082789634080),(860,56628540211247),(861,3416427),(862,3481963),(863,31133049948876931300982831),(866,3948067152569081397327),(868,4027015210),(870,139104597278781),(872,8855446074953323741216),(873,136897050124345),(874,119861196939379),(875,837770147146121331),(876,3449203),(883,11806479192865622130720),(884,13651153631026661179442),(885,1139544861915750605),(886,623997044287575774020696080499),(887,11806208973589243494429),(890,436884901942657053),(892,1121515066619011186),(893,14020088512500852293692),(895,940945658153299779342303985744),(896,42041886280971223102890197797936889970),(897,4464621008333423632416),(899,1121520564580032626),(900,562985691509030944),(914,100617461899378),(922,508942496047685664),(928,58827899101231),(941,1085491220020142233),(944,63225945612343),(945,1531950),(946,8486511180284925698087),(948,66527433523256),(949,563003285641101341),(950,8043483061248158343201),(953,93696215650149293718151206),(955,139103322112200),(959,463919145969901590),(969,1794094),(994,7505070978810781986970028349177906),(999,8486511197880870289497),(1011,76170591479711771149393952),(1027,13577312604387119996975),(1033,105560699969583),(1035,100949475365906288218857546),(1037,9187496480434736799858),(1038,9150621011627119288416),(1040,12987052816778924843040),(1041,12986944727088460570656),(1042,1080992019110355112),(1043,3449209),(1044,12986944724889504055321),(1050,1013428675495010440),(1051,1058460825155879027),(1052,544999332492271641),(1053,123158188458017),(1054,11142342363015744405542),(1055,63228093358167),(1056,136352328237113),(1059,12281389107),(1060,1139547610090455154),(1062,72542633564357355064721440),(1064,11142297321521979711530),(1066,11806425149669892284448),(1068,1558308699096408138),(1069,292766964819165209),(1070,1581110),(1073,1121528812863414441),(1075,11437526296992653131814),(1076,101167351873582),(1077,9298276030114096889970),(1078,4237642543515028428393852329292736487647207468),(1079,9187564039927108395208),(1081,1099002568590942322),(1082,2629947),(1083,8855491060922825105507),(1084,106115288629401),(1085,123709018415257),(1087,1017931725836279922),(1088,93696215596118192817561625),(1089,3514721),(1090,6936818046562150465651),(1091,9298212975317508284491),(1092,139104395993304),(1094,15906685155),(1095,8855274924974552252467),(1096,3383643),(1098,139103322177693),(1100,1360215734286155823),(1102,1286278),(1105,3099395317540793450536),(1106,1914158496975552559),(1107,981870487184015392),(1108,139103322177743),(1109,139103322103961),(1110,139103322218696),(1112,626472622134709627167352127603),(1114,3481903),(1116,1925166),(1117,123709286916303),(1118,1794182),(1119,100617260425262),(1120,1558308699163549783),(1122,9335169510015715663987),(1123,9298280536463375671411),(1124,9150404799263056519191),(1125,792349332072929274772731658272),(1128,508960090381549647),(1129,3416445),(1130,9150593972441799458873),(1131,1121511768487010418),(1132,35738154893344),(1135,1139547610090717298),(1136,9335174018562608398450),(1137,1008911880117485601),(1138,1532038),(1141,8302030246898474532978),(1142,114859759342597481028821024),(1143,3416411),(1144,1837517581872365639),(1145,11806479223652350337056),(1147,134152969150578),(1148,9150512907648506642489),(1149,508942495779250208),(1150,1139547610493419634),(1151,1139547610560602313),(1153,63779392602162),(1156,1062978718233084019),(1157,34156139261156903793066016),(1158,563013732679901244),(1159,8486484121853924925523),(1160,9150666030035837517881),(1161,132506251927705),(1162,12987070831177367224352),(1163,8486340029205837258813),(1164,856725237389638863760793460790),(1165,9298212941231439749181),(1166,13208413754460270542886),(1167,1139547609687883890),(1168,8634112177563386011744),(1169,116560246309013),(1171,58830449360938),(1172,3481969),(1173,1135030266030686301),(1174,563003285104230429),(1176,6936818044912748806259),(1178,1695890),(1179,8486484158686758821927),(1180,76473745564587181741637746),(1181,8633941019883402027051),(1182,8338910223695174844530),(1183,74962256262181963698995232),(1184,9335174026812368273522),(1185,34456525915544702910005271),(1186,8634112174271494750287),(1187,34456636623030742931537938),(1189,106115355795602),(1190,1918659564040838266886),(1191,32340684347767820887670790),(1192,12987016787981637378080),(1194,9335174029561348718773),(1195,792356587177400500631468638240),(1196,960732746783178471124440047654),(1197,481935193277063238),(1199,13208332681418425950255),(1200,34760565381070958293868591),(1202,8043645190834743615543),(1207,139102986403957),(1208,12349530226),(1209,4612231007314721300560),(1211,109411771653779054783848495),(1213,106115490021547),(1214,1103481976277581939),(1216,9298212941231439978587),(1217,1135026963334570077),(1222,1139547609687761010),(1223,131945757810735),(1224,37782879758955350617096239),(1226,9335169526510470668403),(1228,139103322112157),(1230,1035946125889749126),(1231,1116998823077904536),(1232,13577366650333239574576),(1233,9335110970919087186035),(1234,563003284097597469),(1237,123709622509772),(1238,131956429406289),(1240,136904298930380),(1241,9335174026808475754610),(1242,76472675203001115532853273),(1246,8634112159971199967296),(1248,1139534414541709485),(1249,436899197003243549),(1252,9335151511563212128460),(1253,28724166703),(1254,3154460710),(1255,8265006121920630620221),(1256,138548934615101),(1257,76473745587107379573063794),(1262,17833685210871661313736710),(1263,7464223873909382567510261274902572),(1264,8523233532199616700531),(1265,544988887064903712),(1266,136901480038553),(1268,4612231017211802509372),(1270,11807051216539154317344),(1271,96723215973921764250345504),(1273,15101264077),(1274,1117016417008984216),(1275,70730646652354481600380956),(1277,792357796324418850233786949664),(1279,15101296841),(1280,139104060407869),(1281,139104060383445),(1282,8486186851289478258712),(1283,6490995069910369124448569723273248),(1285,9335174016363585175666),(1286,1139531664151781490),(1289,1135043461982658740),(1290,9298140911124588765262),(1292,76171476779264289557315616),(1295,463903200903553035),(1296,517963990832963606),(1297,136904298914002),(1298,67707889516590669651984416),(1299,846820506821127387566534443087),(1300,8855365002463449587776),(1303,869297544567799922),(1304,123709622419609),(1305,270248416926621735),(1306,9150287705671201398812),(1307,12765709907790813421647),(1308,69520835506102512187211823),(1309,172635338539067),(1310,563003285842821152),(1314,8634085150470546735193),(1316,70730646787462470421659686),(1317,9335174024612942643314),(1318,100616656593031),(1319,1842040971433844776),(1320,1139547610761625714),(1321,30790016876566),(1322,8634112156672665083962),(1323,8634112154473641828406),(1325,91277847448039477437923375),(1329,1080899648723738656),(1330,1080969467712102432),(1332,111225344855148633803726895),(1333,75264635363109005894017224),(1334,1121520017039089872),(1335,9298276030116445962354),(1338,13208413754460270772294),(1339,1116992767508578336),(1340,8634112154473641590831),(1341,492770742851743850281249112283767907377248),(1343,9298194926832661831741),(1345,563008783400951837),(1346,1058469622188753101),(1348,111834272426527463511351346),(1349,8634098661820996837490),(1351,9298275989428407640121),(1353,131955691233486),(1354,13355924648407215857675),(1355,108203325485551235583762470),(1356,7261682063565781206096727329161263),(1357,7261682063566002567025611843829807),(1358,39881586242154793436902133908132724768),(1359,15101239504),(1361,1139544861982859464),(1362,15503655095),(1363,9187559533578634772561),(1364,136904298914000),(1365,96718234826095207838384153),(1367,7708226831591831792372154586849360),(1368,76473745650164371560259698),(1371,517972784979566639),(1372,123159195418657),(1373,119859250954375),(1375,136904298733721),(1378,132506252435609),(1380,136905372737755),(1381,8117553800061971415155),(1382,12953550905),(1383,1105966),(1385,1196078),(1386,1139531664957341849),(1387,9298276038360434098290),(1392,124526480408516941180502096),(1395,74962256266689967145156760),(1396,132504104689837),(1397,11142914389991435493423),(1399,14497275987),(1400,1080970025790406703),(1401,66498742345067553988214924),(1404,14430126215),(1409,1139531666031222972),(1411,896306371617738378730550288463),(1414,109416530913750071848165423),(1417,9335174026812032729202),(1421,1630361895557636173),(1422,198465338834984),(1426,134702188298408),(1427,127008090284167),(1437,132506252443863),(1438,1666466566462398514),(1444,139100906021032),(1446,118761685852295),(1447,297137346941367964621597106216),(1455,136903761952921),(1456,136902151110809),(1471,1139514621654532253),(1472,1845914700889494800026899499376646),(1479,1121530462130856089),(1483,9335174029561080512725),(1486,1121530462131069129),(1490,1842034374364004401),(1491,13208413748962376736809),(1498,205064556347464),(1507,12618090910408166268998),(1509,1121520016770400409),(1512,139104932864208),(1523,777502515631768498475165507631),(1529,123709890822301),(1532,1819489987075645487),(1535,981904030141407378),(1539,106114684625049),(1540,106115490029721),(1547,67707852753721205614714937),(1561,76473561110659443088392348),(1566,11437499272096421175334),(1590,995415378779332754),(1598,9150566928848098377817),(1603,1013422628717961364),(1612,1121530463204679852),(1613,1974499),(1615,9298172442927037055132),(1616,5111736710019457214804648511569964),(1619,131954280636463),(1624,9335151511563211866284),(1630,1135030815786868892),(1631,136902151110825),(1636,12987016787981905813536),(1645,1558304301117038671),(1650,13355929156955920621615),(1659,1117015867252736089),(1662,136904298659993),(1664,7896134288640320413774),(1671,1360145915297792047),(1672,132506252288153),(1673,8855364996965891448886),(1678,1008925627905581208),(1679,9150688559029829476539),(1684,1974318),(1686,108202698242195238399959087),(1687,119860794867915),(1691,9298194954321929101383),(1695,9298276032309361516649),(1696,9150598488137800417432),(1710,13355924648408021327914),(1716,1139543211641364653),(1727,6899911046515666509959),(1732,12349530247),(1733,136903225057464),(1734,1507511),(1738,11437499272096421175318),(1741,8486430115490425069607),(1745,126456051392551),(1747,136905372475561),(1748,1139516821147631786),(1750,8633913996085943459883),(1752,85772108308513),(1755,9150620988537844391975),(1766,1558298803491717149),(1772,9150688561780017922200),(1776,37783396502000237560561704),(1777,1837537373954220104),(1778,123617277286611945135743031),(1789,9335174019114847150233),(1797,96718677764131257345048623),(1808,136904298856605),(1816,309514329703889416103032922159),(1827,9150404801458388541468),(1830,138553095626845),(1831,29319735037954830299922472),(1832,85770296107069),(1833,12987588805058301231136),(1834,136345952133207),(1838,131955220553809),(1841,75264635291046463315312792),(1842,83567246254135),(1843,100065759207481),(1844,83568722632727),(1851,136343804387383),(1852,139104126632042),(1857,9298239962829606625341),(1858,138542827675707),(1861,85766269542459),(1862,12282282041),(1866,37782510950181813489213480),(1867,138542827675677),(1876,113643491624268673533354039),(1877,13208332681419566997542),(1880,1121530463137374361),(1881,109411734719758510718410799),(1883,1139547610493157490),(1887,108203104088588605979025455),(1890,14942254543110431457290),(1897,9150639005135377129515),(1900,9335151511563211907253),(1909,7896044216647773003834),(1919,9298239962829606887517),(1930,8486470663288825249975),(1936,9298212957725321977899),(1941,9150593985088197378200),(1956,1080992568866095151),(1957,7895909108658951888924),(1961,12349530269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574513 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86454a80ff092d 0xa0c6038473014e 0x36c407e837d10d6 0x117c2fe86270e2e) (w 0x252c28484610d76 0xa8c0ff851500fe 0x1a8c05580b101de 0xd1c39080db022e)) (q (w 0x50603c83730056 0x1fb4114c22910d9 0x45c0a087f10fe6 0x7fc15184850a12) (w 0x1aec17086f30d8e 0xd1c39080db08c2 0x277404d411786e6 0x2a5426a8103110e))) (q (q (w 0x17f41e88ce502ce 0x3bc23086bb08be 0x50603a82ca8137 0x9a404a809b08e6) (w 0x2c408b82a30006 0x36c38986a30156 0xdcc01583470e42 0x14540ff4095810a)) (q (w 0x7fc28480948137 0xb8437981c0812b 0x17f4389846111de 0x2541a3872108be) (w 0x2fa04ac11701b6 0x7fc28487210bee 0x36e1b98347012a 0x147c3a4841d0dfd)))) (q (q (q (w 0x45e3cb87a30f3a 0x36c4128c37d16c1 0x45c38e845f0c4e 0x1c8403c809b01b6) (w 0x1bcc36381ff0a12 0xdcc1a3809505c2 0x147c55741178056 0x1e5c3ca87a30f3a)) (q (w 0x117c313825084d3 0x3934218821484a3 0x3bc06e89ad04a2 0x1c8406d809b04d2) (w 0x1b1c34981ff0a12 0xd1c04a82e10de6 0x45c015833f06e6 0xaaa015c0250e22))) (q (q (w 0xc015879901f6 0xad438f40958012 0x240018619066e 0x36e12a802a8137) (w 0xad406ec2bf0e75 0xcfc30c809501b6 0x25604d80090006 0x1ee04a807b0055)) (q (w 0x25403d80410055 0x10628785070c32 0xac03380650261 0x592020c0410a1e) (w 0x1864014859702ee 0x1a3433f82e10dca 0xc015804108c6 0x372014c009067e))))) (q (q (q (q (w 0x43c6948799021a 0x18640148889075a 0x2419f802b0082 0xeec6f088388053) (w 0x3574055810909da 0x3bc351820b12ee 0x1fd43df87dd0ffa 0x18469487990ff6)) (q (w 0x186422a80f3049a 0x118c34682e10de6 0x118435d845f0bfa 0x2419f802b0082) (w 0x280451940098052 0x6942e4808f0606 0x2430c84270846 0xa6389802b0082))) (q (q (w 0x92c030c1a50011 0x17ca03dc7130082 0x1a9c233810302b2 0x1c6c4bb8d5d08f2) (w 0x2ac38b872101de 0x117c2fe8619011e 0x1c4c24284610d76 0x2403d81a50052)) (q (w 0x142400440298082 0x10439040298052 0x3fc16f89dc812b 0x96c49381670c9e) (w 0x21ac14184730432 0x117c31380fd06fa 0x1e401484610d76 0x3bc30c807f1296)))) (q (q (q (w 0x25435180ab0162 0x240d287130082 0x11cc1e7407f80f6 0xd2407781410e36) (w 0x1bcc30c81c10056 0x17f4231868d05c2 0xa423086bb08be 0x10404a807f00f6)) (q (w 0x32a014c71300c2 0x18404a802904fe 0x4c59d40298e26 0x24284802880c3) (w 0x1cf402b83448013 0x1c4c0b080af0fbe 0x2fc1df82350e32 0x10430c8065157e))) (q (q (w 0x23a014c0090056 0x1d5c11581a51466 0xa40aa8041100a 0xac00480790e26) (w 0x86431383848083 0x69407786c908be 0x2401481550082 0x922020c7130056)) (q (w 0x118c34682e10de6 0xe12032c45f0bfa 0x19407786c90432 0x10404a845f0c4e) (w 0xa600480290e26 0xac014850900cd 0x110a004c85d0012 0x1c52014c179067e)))))) (q (q (q (q (q (w 0xb7419f402b8012 0x1e9423184430ce2 0x1eb43d587b11452 0xa43c840418012) (w 0x1e5c3cc879d0a3e 0x22e2014c041038e 0x6aa032c1a30112 0x1943c980b300f2)) (q (w 0x58422f863710ce 0x1c74221871680cb 0x68c00589ad0e46 0x24da033c5ab0996) (w 0x19c19f88b90076 0x118431b886700ca 0x104014816108be 0x16ac26581a30012))) (q (q (w 0xa628387270a22 0x189c073813d0249 0x2cc252845f016e 0x51410d82ec8077) (w 0x189446c86e5028e 0xaa020c1c705c2 0xa82032c8b90256 0x1b74333856f06d6)) (q (w 0x87410d86110c1a 0x5e425784b1069e 0x192c3918067876a 0xb843b483fb0cfe) (w 0xcfc1da830d1396 0x71c2d5800900f7 0x1fa401d87ec80ff 0x19419f807f011f)))) (q (q (q (w 0x1c4c01484cb1172 0xd6c3ae40658056 0x196032872680ff 0x1ec451484430f49) (w 0x132c00487ad0f56 0x1942d581a30112 0xec3d840959172 0x26e004878f0f5a)) (q (w 0x29a4468837505f1 0x12bc1a78067043a 0x57c16440af876a 0x1fdc1c687c30242) (w 0x1b1c31b86ad015e 0x1da41fd867f0c96 0x272c170845f0902 0x71c0d180090e26))) (q (q (w 0x26c2d580af876a 0x19445c8095067e 0x1e5a032c4cb0052 0x25419f8065011e) (w 0x1c9c45c80290996 0x88446c40298a0e 0x12ec6f281e280cb 0x18dc36c8de30a4e)) (q (w 0x24a43d386930dca 0x117c24082af0c5a 0x190c3d481ed05c2 0x1edc3d284a5147a) (w 0x1eb43d587b11452 0x144401480090f1e 0x1f2424487fc811f 0x1a4c363880b0fe6))))) (q (q (q (q (w 0x1c4c46c82e10442 0x132c288808f038e 0x4143db408f8052 0x243d687ab0f62) (w 0x1ec4c78668812b 0x71c19f83b507e6 0x1ee45c82e10c96 0x1fb43b28c3d0075)) (q (w 0x18dc45c807b0fd2 0xcfc26581a308be 0x2540048713038e 0x3b1203dc08f0052) (w 0x48404f815f143e 0x4ec09f87f7071a 0x884334856b069e 0xfcc1fd88b9015e))) (q (q (w 0xcfc26581a3076a 0xa40478095038e 0x18dc170864b0e26 0x7d204dc07b08be) (w 0xc9411085690ad6 0x20743f985e90126 0x1bcc04d87ed0f7a 0xb8432586c70dca)) (q (w 0x2540d180090e26 0x1ee03d8029011e 0x452047c1a314ed 0x1ec393409b82be) (w 0x1ca4032871280f7 0x19601581c70052 0x11204fce8511b1 0x219c0d6805b01da)))) (q (q (q (w 0x117c3b48637095a 0xcfc3d187fd0166 0x4ec2434045838e 0x6b401a85ed0462) (w 0x18dc256856b10ce 0x117c3b4839f07f6 0x2be0e387990166 0x2cc0d6805b083d)) (q (w 0x121c09f845f0c6e 0x126205bc1c70163 0xae415e866512e6 0x4ec05b84b317f2) (w 0x121c33f85690ad6 0x118c3b4839f07f6 0x2fe11081c7076a 0x14740148045015e))) (q (q (w 0xac45c833f076a 0x22e2022c07b00ca 0x1fa43f98221016e 0xcfc02287970f56) (w 0x1c9c014800900ca 0x16c09f841e8053 0x117c31b81ad090e 0x225421c80e0808b)) (q (w 0x71c032c6ef0e1a 0x1c4c01480090e2a 0x27b203dc2e10c96 0x192c03d802b038e) (w 0xe9c3d3407b85c2 0x17fc19e8397075a 0x5842b086e9035e 0xa4c36c845f0c6e))))))) (q (q (q (q (q (q (w 0x2be24086ad123a 0x22ac45484b90e7d 0x117c31b888103ca 0xac0e3807b067e) (w 0x141c38f80291172 0x17142a682e48053 0x13ec54282e3069a 0xf0a06dc4270dd6)) (q (w 0x170c31c8401031e 0xa446ec83770b2a 0x11b44ff80db0c52 0x36e004842700f2) (w 0x1edc01d80b3015d 0x243c787ad0f62 0x121c10281248077 0x189c0048ca70e26))) (q (q (w 0x117c31b80b30352 0x22e4265803b038e 0x2be03d833f0052 0x1e643fb8e0b0ff9) (w 0x192c01d81c7015e 0x1ec19f84cb05c2 0x1c9c28388b90052 0xee11089ee8053)) (q (w 0x1ee2d28b3d0749 0x2be4d986f91415 0x37629485770025 0x3862018219123d) (w 0x2bc5af843d0225 0x3ce059812881db 0x11da07dc6b90f31 0x3ec0b0821d01e6)))) (q (q (q (w 0x1cd413c88fb030a 0x189c170864b0286 0x3ce24086d908be 0x8640de8939123d) (w 0x1c6207ec73511f6 0xeb41c981bd00f6 0x2cc2ef81a9035e 0x1ec43d28a2902c2)) (q (w 0x243c787ad0f56 0x118c338845f0c6e 0x3ca07fc4810db2 0x40e07f85ab0b16) (w 0x179a082c3dd00f5 0x41438c815f00b6 0x287c0de81c50e7e 0x223c61e81af12b2))) (q (q (w 0x40c3fb879d071a 0x18dc31381a301fe 0x3fe24086d908be 0x1e3c3d681330f49) (w 0x13ec52841038012 0x3f639a80fd0432 0x3f4082c2890fed 0x11cc06e87190206)) (q (w 0x68c28880ff1626 0x22e424086ad0996 0x2ac23b40fd8052 0x58410e8c3d0436) (w 0x50c1a786b90f32 0x81c07384768157 0x1ec416e87a481ff 0x19c400487ad0f56))))) (q (q (q (q (w 0x50c35c410988c6 0x70c0df80fe821b 0x1e640b080ab04da 0xa42c584cb021a) (w 0x26c61e40ff8b56 0x3fc3ce809b871a 0xb8432581a30212 0x1b6422f85fd0c6e)) (q (w 0x3f419f88b90902 0x37ec2c240ff8a22 0x29a40ed84e5015e 0x1ae43f481ab0f7e) (w 0xb8436380090286 0x414014833f0206 0x144407f8b1308e6 0x120435680fd067e))) (q (q (w 0x2be01481a31172 0x3ca03dc3d500f5 0xa42d5858b0996 0x22e400487150e46) (w 0x1e740a180fa81fb 0x11da07dc0090f1e 0x6fc10380e70d72 0x50c055826d0386)) (q (w 0x1c5404d80ab82c2 0x2407e833f0e26 0x16ac2c584cb0346 0x17f431b82e10c96) (w 0x22e424086d908be 0x23fc47e409b8052 0x154c37589b10b26 0x26e01480af0136)))) (q (q (q (w 0x2be2c5868b01e5 0x202c073c22114c5 0x2438a80af01fb 0xa426580fb0136) (w 0x144408440af9172 0x202a07fc0af067e 0x18dc170864b0156 0x120436c845f0bfa)) (q (w 0x2ac11087608157 0x22e407f87130157 0xa42c584cb015e 0x175c37640ff8136) (w 0x4161ea8aa908da 0x16c04e80010c11 0x17c0af81af143e 0x115400487ad0166))) (q (q (w 0x58419f845f0c6e 0x3fc45c80af01f6 0x22e405780fb0156 0x26c014858b0996) (w 0x17e25d87188003 0x1ff440581950f91 0x19c417086930fe6 0x101c3e4409d88c6)) (q (w 0x17c3d240ab9016 0x6c400087b10206 0xb84349809b0012 0x1c6202fc5111172) (w 0x1f0c39f81330b0e 0x17c34581270fee 0x404d8511013a 0x17e01488b901f6)))))) (q (q (q (q (q (w 0x1edc5148a3d0f51 0xb8434980aa813b 0x102427985d88157 0x4ec09f81bf0686) (w 0x1c2437387c30fc2 0x144404e80ab0d16 0x192c34980fb00be 0x2445c81b105c2)) (q (w 0x22e202fc09b0996 0x26c03c849f14ca 0x65c38c40ab8012 0x2ac2888103015f) (w 0xa4000805f1172 0x1f2409980ae81ff 0x3fc07388b90ffa 0x22e407d80ab0a22))) (q (q (w 0x4014809b00be 0x11413886b88003 0x88438f833f0166 0x2438987150e52) (w 0x645c80010136 0x192c20486b70d39 0x2014c2e10de6 0x17c41b140018a0e)) (q (w 0x17e1a1815f00b6 0x26e4d683330bf5 0x30f410e821b063d 0x117c31b88d9094e) (w 0x2b1416040ab82c2 0x1854137825e815f 0xcfc22f83f500b2 0x2073c71302c2)))) (q (q (q (w 0x2743d540018a1e 0x1e47458760813b 0x17ec20182fe81ff 0x1b643d58a29137a) (w 0x12243fa41038902 0x1fac3ff88030f82 0x42617086c70d26 0x40a005c00b0ff5)) (q (w 0x1c4c0b085cb01fe 0x253207fc0090002 0x2d401b81450436 0x30f46ca84a711b2) (w 0x192c13c845f0c6e 0xa5c4ad403785c2 0x163c0e287e50796 0x25441958a95006e))) (q (q (w 0xdac1708693001e 0x120436c85470a96 0x118435d8b1b02c2 0x3e0d1800b08ea) (w 0x3e00785250611 0x158c22680eb1145 0x202454e87c3174e 0x1a4c3688b1b001e)) (q (w 0x118435d86ad05c2 0x11d42a3854b06d6 0x120436c81a30016 0x2a5401b400f82c2) (w 0x23543f687bd0207 0x2c23a854b001e 0x120436c81a30212 0x3e0b084610d76))))) (q (q (q (q (w 0x1f7c02e82a90ead 0xe9202ec7eb0ffe 0x120436c87c50392 0x15c41d98bb48213) (w 0xdc1d281bf0e32 0x332454a83ad1636 0xcf41b5810912a2 0x1a4c23a854b0a8e)) (q (w 0x58423086bb05c2 0x4262c584810db2 0x208c4ad840511e1 0x6fc1958cc9174a) (w 0x93c3df819b0fba 0xb8434981090156 0x1fda084c05d0b16 0x118435d86ad0836))) (q (q (w 0xe92087c4810db2 0x1c6419e8037182e 0x24841ae854b152a 0x4243f487bd0fb6) (w 0x3c2c5805d021e 0x16ac2e580ff0e2a 0x120436c81a30012 0x58400084610d76)) (q (w 0x1e4036400f8e26 0x3c389805d8012 0x1f24154815280db 0x148a07fc00103ba) (w 0x172c04e80ff1c9a 0x1c4c007800900da 0x3c03685cb061e 0x172c04e81dd14f6)))) (q (q (q (w 0x24389800f00da 0x3e00084610d76 0x19c43e289ad0821 0xc24086d908c6) (w 0x1c4c2e5879302c2 0x5ba007c001001e 0x21dc3fb406d8002 0x109c03682fe81ff)) (q (w 0x3c00084810db2 0x40a036c71302c2 0x118435d82fb1cee 0x120436c84750a96) (w 0x1b402e410382c2 0x4390405d8e26 0xadc54a829e80db 0x29d42288037016a))) (q (q (w 0x1b742b881c7152e 0x1ab42f586110cb6 0x192c13c84610d76 0x1b6423a854b05c2) (w 0x87410d81610902 0xd7416187c48213 0x2c04781090716 0x120436c86ad0346)) (q (w 0x16a2047c1610002 0x122c0de89650946 0xd7454a8299006e 0x157c51187190f8a) (w 0x11d42a58547067a 0x1aec24086d90d5a 0x16c201bc16108c2 0xfa4236890f0806)))))))) (q (q (q (q (q (q (q (w 0x71403d873b0e32 0x2ac3df87dd037a 0x1b64036808f006e 0x1c542d581610902) (w 0x3c02e87130b96 0xca036c0090002 0x11744338a95016a 0x43c07f80eb174e)) (q (w 0x1fdc3ff8a9d0f86 0x242d5871500da 0x117c31b82e10c96 0x118435d84810d5a) (w 0x172c38981610002 0x1ea458387ae8067 0x1eb43db87b10f4a 0x68c081800a80db))) (q (q (w 0x2c01b871e8017 0x172c03681dd001e 0x2423086bb00ba 0x2e38980010066) (w 0x2c12981050b21 0x68c004805d0066 0x3c00082e10c96 0x58402e8a888017)) (q (w 0x1b64005833f0e26 0x3ec005c0010902 0x296c2908ce4801f 0x1ec43d789bd1536) (w 0x1ffa019c1a30f5a 0x2c007803301e6 0x120435684610d76 0x24000845f0c4e)))) (q (q (q (w 0x1ffc38188030b16 0x1aec005800f0066 0x189c24086ad08c2 0xde004800108be) (w 0x2cc52d826b1879 0xda02ec1610c9e 0x16ac005800f156e 0x24019878e806f)) (q (w 0x1204356845f0c4e 0x2c00084610d76 0x152c0c185ce8067 0x16441e8397129e) (w 0x2cc4af84a900b6 0x2a643cd879d053a 0x189c0d1879914aa 0x120436c86ad08be))) (q (q (w 0x1b6019800b0002 0x43ff810d0fe9 0x1b455b80330016 0xde0058037067e) (w 0x584077805d04b9 0x2014110820880bb 0xdc007816100ba 0x18dc2fe800b0066)) (q (w 0x694000845f0c4e 0x3e06b8ad28017 0x277a019c9e90e4d 0x255a01bc4e70462) (w 0x202202ec7ff0286 0x189c44c406d8256 0x1ee0a1800108be 0x1c4c03d8ab70ffd))))) (q (q (q (q (w 0x2e000800b0056 0x21240cc818f12a9 0x1ee00580010346 0x1bcc74a85cd0d35) (w 0xb84197832d0386 0x50c34188fb0e6a 0x102047c4e70e06 0x37343a540ab894a)) (q (w 0xe943d4833d0552 0x130c38c83ad05ce 0x1eb43d587b50602 0x200a05ac5ab0012) (w 0x1c7a06bc3d90082 0x2d439380ab8156 0x68c23f84630d1a 0x400587130b56))) (q (q (w 0x50c0fe40b58e46 0x2c38a870301ae 0x117c31385ab0e26 0x35e00480b50002) (w 0x2d406b806d0f61 0x24007406d8012 0x140206bc06d016b 0x86453488d109ca)) (q (w 0xfec1a7855f00ce 0x7f475483b5038e 0x68c38a814301a6 0x1b1c32585ab0016) (w 0x117c31382e10dca 0xcfc00484630cfe 0x1c8438980d701de 0x296a033c00100da)))) (q (q (q (w 0x1ec440480b704de 0x1c8406b80670fee 0x117c313806d067e 0x19e00080090e26) (w 0x71c37782a90e19 0xac39382e10c96 0x69c233406d8e26 0x23ec02e8ed3107a)) (q (w 0x192c313802b0e06 0x68c03682e108be 0x1c8c00487130002 0x19e0d2806680bb) (w 0x189c036c1431a1d 0x1b438a40d388be 0x19c390845f0c4e 0x1c8c00080090e26))) (q (q (w 0x1ec0d2847e80cf 0x19c06bc00100db 0x1ec28a847e81d7 0x1ea2079c00100ce) (w 0x234416d83ad023a 0x3ee3d887ab0f4a 0x179413981a70d41 0x184c0ac80f301f6)) (q (w 0x161452884030432 0x1aec67284e505e2 0x1184493864b0bfa 0x1c8407782e108be) (w 0x1ec239847f01d6 0x400485ab00ce 0x102033c7130016 0x39dc39386e71a7e)))))) (q (q (q (q (q (w 0xb8432585910016 0x1c5400487130346 0x127a020c00900ce 0x3ae73b88d90552) (w 0x3ce00480670e2a 0x3ee3db82290f69 0x121407d8e7711f5 0x1aec2c88a070082)) (q (w 0x118432586c70de6 0x2c0d180f305c2 0x2400080670e26 0x1ed2079c0b50083) (w 0x1040338009012a 0x50c4c887fc812b 0x202207fc72702f2 0x1c4c07f880b017e))) (q (q (w 0x207416340bf9cee 0xcfc04a80bf0fda 0xb8436380410e42 0x24000806701e6) (w 0x25607d87b08083 0x1aec020848501a6 0xb8436386f308c2 0x19c000872101e6)) (q (w 0x2fe004800b0e26 0x25405f83191015 0x118435d8041090a 0x1c8417086c70de6) (w 0x4033800b0e26 0x1ca2020c0f30012 0x624390409580ce 0x2c02087230b16)))) (q (q (q (w 0x4389802b012a 0x34e4c78990817f 0x1d7a079c80b0ffe 0x56430a40fb8552) (w 0x131c22d868304c6 0x3ec391822109ce 0x25e38e8721012e 0x25c39080d30129)) (q (w 0x1c4c020858b0056 0x2fc00080670016 0x68c055807e8083 0x19c488884c80cf) (w 0xac0d285ab0552 0x2c00481a30e26 0x1fe17e846280cf 0x19e000806d00cd))) (q (q (w 0xac033800901d5 0x1cf40c4873e80db 0x6f45e54095824e 0xfa4154849f11b2) (w 0x25439440978012 0xac0208713012e 0x1b42c5800100ce 0x298c3d740678016)) (q (w 0x247c272821919ca 0x292c1f288ad1546 0x1ec2a9847308fe 0x10400587130012) (w 0x19c02e84610d76 0x27cc19d406d8002 0x10dc71083e91b16 0x23ec24f8745037a))))) (q (q (q (q (w 0x2439a868b1556 0xb8432580410e26 0xac036806700ba 0x1b4033871301fa) (w 0x26043ef405d8056 0x1c7c362871680cf 0x21ec3bb406d867e 0x1c6c390806d0642)) (q (w 0x27fa04ac1a50f26 0xc0838ae70872 0x35c0158095012f 0x17400080410b96) (w 0x24c21081f4812b 0x38c1ba87170e1a 0x127c39484c7121a 0x2439085cb0552))) (q (q (w 0x1b1c325802b0e4e 0x17417086f30dca 0x24e3918001012a 0x1ca411084c70e41) (w 0x2ae1f4846d0806 0x1c4c05582a9020d 0x17401580930082 0x24e3918001012a)) (q (w 0x10e44cc8b030b91 0x86410f870d012b 0x2ae39381c7069e 0x22ac3558999020d) (w 0x192c00587130156 0x402e804105c2 0x2a8a02ec0930056 0x292c40383e509ca)))) (q (q (q (w 0x154c5e8847f0642 0xac005805d00f6 0x24c02082e10d8e 0x1c82005c7230002) (w 0x1c4c0a187291322 0xac04980010016 0x24c015800b01e6 0x34a4005c0010e26)) (q (w 0x26541a882e88083 0x2cc3b9405d884e 0x30f203dc7990472 0x68c03d80939b46) (w 0x18dc0e388d90b56 0x189409f813b08be 0x1424042802b0082 0xaec266407b8016))) (q (q (w 0x12ac0068417129e 0x292401a815b0be6 0x1e6c52a87491532 0x2cc61e81ad10ce) (w 0x147400081a3122e 0x18dc0e388d90016 0x1aec24086ad08be 0x189409f813b08c2)) (q (w 0x16ac03d88cb0a12 0xb843258009038e 0x1ee01580410016 0x1c5c38d8b0d0b89) (w 0x68c17380130e42 0x5fa042c0410002 0x1d941c840ab876a 0x21438c80ab0fd6))))))) (q (q (q (q (q (q (w 0x40d1847f0c32 0x118435d845f0c4e 0x10403d87130432 0x142401581c711b2) (w 0xe4203dc7270016 0x117c313864f034e 0x253c09d86a0810b 0x60c01a805b0bda)) (q (w 0xfec2568867035a 0x1e6407a8ea90166 0xb8437281c70f2e 0x1c7a01ac45f0c6e) (w 0x2de19f805b816e 0x2dc1378a5b0e3d 0x39c01a845f0c4e 0xac001833f038e))) (q (q (w 0x104000807b0e42 0x9bc52d8916806b 0x33940ab837080f7 0x16fc10c84e50c9e) (w 0x142401a40b78b86 0x24a01ac7270016 0x24e22f86370346 0xb8432580650e25)) (q (w 0x1c9c01581c7006a 0x170c10c805a80cb 0x22541d683fb0abe 0x1d0202dc1c70872) (w 0x1c4c02d872100f6 0xac032833f0082 0x401a845f0c4e 0xd6393800b0a12)))) (q (q (q (w 0x214202dcb1d096d 0x1a1a032c0e90276 0x7443d6407b8aee 0x24c02040bf8f5e) (w 0x9ac10440938e26 0x58422f85fd0d72 0x34c23387f481a7 0x240b080bf0126)) (q (w 0x24e02087130002 0x634528852f1d6d 0x24c4248199031e 0x2c00081a308fe) (w 0xd60058509006a 0x6b4117813f1285 0x192c13a84a70352 0x2fe22f863705c2))) (q (q (w 0x1ca2069c2990071 0x68c01d80d7806a 0x10438982e10c96 0x3542ae403b8056) (w 0x2cc1a18a1f00be 0x1fac3fa87c10be6 0x19fc22f86370d26 0x1c2409f813b08c6)) (q (w 0xb8432586e7037e 0xb9c38c850b010a 0x24c005847f0346 0x35c37380410442) (w 0x1c4c00082e10c96 0xa43ef405f8056 0x17c04280938fd6 0xec06b82210dce))))) (q (q (q (q (w 0x1c4c00082e10c96 0x1d7a02fc02b0082 0x2c79083ed08a6 0x1043898001006a) (w 0x21601d805f0056 0x3560058ac50e15 0x35439083ed0381 0x17c01d8085024e)) (q (w 0x1bcc00587130056 0x1a3422f85fd05c2 0xee000803508c6 0x11202fc0b1067d) (w 0x296c059826f04e2 0x1c7a022c33f0ffa 0x8844c8827100be 0xac3898041008a))) (q (q (w 0xd422f86270e42 0x1c6a000c03b0002 0x1424000403580da 0x2e38880018016) (w 0x1c9a01dc1bd013d 0x1061478a6303aa 0x1c4a022c0091275 0x117c313872115d6)) (q (w 0x17e00485cb0a22 0x102c4e1808b01ed 0x181410f86f50dde 0xb8432584631106) (w 0x17e285805e80db 0x133a01bc185006d 0x2012042cbff18da 0x884364408b8126)))) (q (q (q (w 0x2c6130845e8127 0xb3206ac1eb19f9 0xd8206bc00b034a 0x8b450a40e385ae) (w 0xb74154875481cf 0x17ec0738729125a 0x26b2075c4630ce2 0x138438b40f380be)) (q (w 0xacc0ae8ba50cc6 0xac448184a71492 0xea42af81bd0526 0xeb41b785a10b4e) (w 0x118c27a85fb0ce2 0x26b402f899d067a 0x267441284eb0152 0x22e406b82d90056))) (q (q (w 0x694005841900be 0x279401e81b881eb 0x3404073803d83d6 0x17c27a85fb075a) (w 0x17c07a800b135a 0x38c39b40e781ae 0x29143e786c5102e 0x19c40d28b97007a)) (q (w 0xeb4195871908c6 0x3324414840301d6 0x1a4c073832b0bbe 0x3d438c81a505c2) (w 0x2c06b805f1172 0x2a01ec71d0e46 0xf401581430162 0x17c3478790807b)))))) (q (q (q (q (q (w 0xf601e87228163 0x14a06bcca704c1 0x38e0d28053959e 0x22fa073c5db05e9) (w 0x267440d88b91516 0xc7207ac3591e2a 0x332434988911172 0x1e443d187950812)) (q (w 0x21d413a40fb80be 0x55c11081bd0412 0x1445f872910d2 0x3d400980e701f6) (w 0x38c015805f02e6 0x38e0d2803d0016 0x14e0d280530015 0x88c0f483fd11c1))) (q (q (w 0x398c47040e78aa6 0x39c04240f587de 0xc8c23f84c50086 0x10e45c85530bb6) (w 0x17c38c80f301d5 0x38c00580530086 0x117a01ec1a5007a 0xac01e800901ae)) (q (w 0xf638e87230016 0x1852021c9b50e15 0x87c3778053908e 0x1c4c170864b0e1a) (w 0x2c0158419113a 0x11fc0978ad281af 0x1b5a06bc0d71172 0x78401f82d30036)))) (q (q (q (w 0x25448b401b80be 0x1c9c3948f490216 0x17c01e87350432 0x1c8c06b87130d16) (w 0x67c2d140e38056 0x128c643830515e6 0x362c1d0829117e6 0x388467e83211526)) (q (w 0xf4389821f0e1a 0xa3c0de8009194e 0x38c0158a630432 0xf6391805f01ae) (w 0x6f455240d7834a 0xac005803d11f6 0x19aa01ec72301ae 0x1c7c4d6800f1026))) (q (q (w 0x17c00487170e4e 0x1aca007c03d067e 0xaa439080350042 0xcc39040d7877e) (w 0x1c4c06b87290442 0xce01e805f0056 0x11fc019812f0009 0xce0078acf1172)) (q (w 0xa6c01880a90d51 0x24000871100be 0x35e0198465116a 0x1404a8a4d16fd) (w 0x36c04b87250106 0x534015800300be 0x20e000803d0e22 0x146c481bd00d1))))) (q (q (q (q (w 0x1a60008711029a 0x1a204ac1350e4d 0x2465380d70106 0x3d2400780330056) (w 0x2292007c05f0066 0x69465384650a1e 0x3e391800f0012 0x21a44b88aa50231)) (q (w 0xd9c41d807503d6 0xce00087110012 0x321c39481d90b91 0x9cc38982190442) (w 0x6f40048ca70056 0x1d47a981df009a 0x2a4c000871101aa 0xb8432580331c42))) (q (q (w 0xaa402f800f007a 0x88427385f8809b 0xac38987290e42 0xc84001847f0e02) (w 0x77c0f481bd1c42 0x1341548ca71ea6 0x1c4400780330e46 0x1a60048001007a)) (q (w 0x1ca411085c70cd1 0x26cc0ce871502ae 0x1a41548ca7014e 0x6f43898009009a) (w 0x3c7a981df03d2 0x832026c0010e22 0x6ec0ab8d0f0c7a 0x1c8407780050182)))) (q (q (q (w 0x1342878ad3194e 0x1c44389800900ea 0xcc06a82c10002 0xf43888009001e) (w 0x38c437d400f8002 0xf638488f30442 0x3a026c34306a5 0x73c2f240699a52)) (q (w 0x1e43a386ef0dea 0x135416a82f10f02 0x295c3c38dad19ca 0x1af4226803d0a0e) (w 0x119432586930de6 0x1df43c2878b0cfa 0x243bd87790f06 0xf602f800f0002))) (q (q (w 0x81a041c507001d 0x1c3410f86ef108e 0xb84325872101de 0x1c4c060c45f0bfa) (w 0x1c4c03c80c081af 0x1a401e80830056 0x248475987ea8183 0x1e5c3de87db0a0e)) (q (w 0x17c23286bd001e 0x1c9c1da823e81b7 0x30400d871901b6 0xf602f8069007a) (w 0xf4060c509001d 0x36e24f81d6807b 0x141c02e80430e31 0x3c562802b084e))))))))) (q (q (q (q (q (q (q (q (w 0x2406d805f007a 0x3c56280790056 0x1882021c727007a 0x1ea43d687310776) (w 0x17602f80090f4a 0x251206dc135013d 0x36c28389990642 0x244c02e87170e26)) (q (w 0x6c38c800f00be 0x10c034803d0016 0xac28380d6807b 0x2c034800f007a) (w 0xf42e9889c807b 0xc443d7405d8016 0x1e943d4850f008a 0x11602f80090f1e))) (q (q (w 0x1c82071c4530e19 0x1c4c07180ef0a1e 0x1a3401e805d008a 0x119423185fd0d7a) (w 0x1c9c021806908be 0x10e0048366807b 0x462022c9e10009 0x1a4000871100ea)) (q (w 0x43888075008a 0x114021803c808b 0x1a402f80308087 0x240578aba80bb) (w 0x10c02e80af801e 0x116201ec03d008a 0x1d5a021c05f0012 0x1b43dd405d8192)))) (q (q (q (w 0x17c3c887bd0e9a 0x6dc0c9814a80db 0x32600788630b4a 0x1a400581e10231) (w 0x5742f240e380be 0x3394327869905e2 0x1f0405886f508ea 0x1ef43df874d0d12)) (q (w 0x119435e80090f22 0x1aa445e40b180be 0x1e6414c8a490152 0x1743aa40e78e32) (w 0x1af4170864b0dde 0x5742f9405d88ca 0x11c327813f0276 0x245c3aa87f5082e))) (q (q (w 0xc9c56582d7062a 0x1c641cd84f50806 0x248475540eb875a 0x2a407580f38fd2) (w 0x1740de80c90372 0x14742d580b101ce 0xac23286af0b16 0x2c638c800f0106)) (q (w 0x1ef43a6876b0f91 0x201469b85bc81cf 0xa644fb40eb8ffa 0x1dac07940fb8eaa) (w 0x3a3405480eb01f6 0x6f406483ad01ce 0x1c64058849f11b2 0x1194357800901c6))))) (q (q (q (q (w 0x2c041802b00be 0x2c601e804500d2 0x1745128eeb1195 0x147400481bd03d6) (w 0xb84325858b001e 0x87c51d81b680bb 0xeb40548a2501f6 0x117c2fe80c90372)) (q (w 0x23642d5849e8153 0x1b405481bd00ba 0xac058801b0e32 0x1a402280090106) (w 0x3a02ec00b007a 0x17602e803d1592 0x10e00785070085 0x141c005801b01ae))) (q (q (w 0x114034805d001e 0x2b2408380428037 0x6c001803301aa 0x114007803d0016) (w 0xe8a00dc00f0a12 0x1c343898721043e 0xac283803d88be 0x10e03c800f1a52)) (q (w 0x15442df80b71cf1 0x293405d8f2b0376 0x1c4c2cc802f014e 0x34a40f88c9b0e4e) (w 0x1af4007851d141a 0x6c021801308ca 0x3632022c00b00be 0x1c7201dc7130076)))) (q (q (q (w 0x2c015803b008a 0xa3455d802e8077 0x229c1d683a5067a 0x14a022c4630d1a) (w 0x1e5c3a988cb043e 0x24015803b008a 0x2c170864b0086 0x2dc05d8b248077)) (q (w 0x1c8438981f10372 0x20840558403037a 0x1af41708693005e 0x141c015871908ca) (w 0x34a403a8c9b127a 0x6c0058043001e 0x25c2017c7270076 0xbc19a809f037a))) (q (q (w 0x2c17086930086 0xbe015803b0036 0x10c0178e55114d 0xbe38e803b0e32) (w 0xee4cc85311129 0xac393871301b6 0xbe007802f1226 0xbc015803d00d1)) (q (w 0xbe060800f0a0e 0xf6004849f17cd 0x20c39084670e25 0x1400b81bb02ae) (w 0x2d4000871100ea 0xbc0048367005e 0x1163a087208003 0xec38987290442)))))) (q (q (q (q (q (w 0x428382a90056 0xc4034403b801e 0xbc000803b015e 0x38407b400180be) (w 0x206c78a402f84ea 0xff446f403b86b2 0x2c0078c9b04ae 0x14e03c801b0002)) (q (w 0x33409d88ed1c9d 0x11c20e876b0686 0x14c24f87a311b2 0x243cb87910e92) (w 0x1c64694802b0066 0x17c2848c9b0076 0xb8437986930c96 0x4007801b0016))) (q (q (w 0x3d2c1cd404780f2 0x6f40f588cb0dde 0x95c201842d1272 0xec01580330012) (w 0x192c02f85091936 0x3c00d800b05c2 0xee02380790002 0x3c2838f21044d)) (q (w 0x1fac0a7875680a7 0x6f4029809301de 0x11c01d849f11b2 0x141c004845f00f2) (w 0x4694802b0066 0xa4394403b801e 0xcc03d871b0e3a 0x17c007803b0056)))) (q (q (q (w 0x237a014c0010036 0x24c3944047810a 0xa4023808b01de 0xcc283847f0e26) (w 0x3c000803b0056 0x142403480750036 0x1b4c2244029801e 0x1e5451287a311b2)) (q (w 0xac00080330f2e 0x24014849f0076 0x154c5c78eea80a7 0x289402983ad00f6) (w 0xa401d80330f2e 0x17c00780010016 0x16d44e940538036 0x1ec2a986391936))) (q (q (w 0x6c0b5805f0012 0x2e005800f0002 0x2c01e83190115 0x1a422f85fd00a6) (w 0xcc00785070052 0x6e01d802b0002 0x1a428380450e25 0xfb4021800b093e)) (q (w 0x2400780010036 0x2004c2030003 0x8ec000400b82d2 0x6e1218000801f) (w 0x2014c0f90001 0x204000402b8a72 0xee10880008067 0x201ec0770001))))) (q (q (q (q (w 0x85c000404380fa 0x14e1208000808b 0x202ec23d0001 0x914000405f82ea) (w 0x1b6109800080d3 0x203ac8e50001 0x1c1c000407795d2 0x1f668f800080f3)) (q (w 0x2040cd7f0001 0x36a4000408391ae 0x22e47b8000810b 0x2049cb490001) (w 0x2214000409f81b2 0x2be49880008153 0x2058c2870001 0x270400040b586f2))) (q (q (w 0x3060b88000816f 0x2064c6030001 0x21fc00040cd826e 0x35e517800081ab) (w 0x206ccd690001 0x7bc00040ad815a 0x38614a800081b7 0x2071c7630001)) (q (w 0x91c00040eb88d2 0x61a5800081df 0x2fa079c009128d 0x1ad43e040098012) (w 0x1d6205fc8050eae 0x1ec43f6880b134a 0x3e61ac8a6e81ef 0x11207dc9cf0fe5)))) (q (q (q (w 0x28f43c640fd8432 0x1df207fcd130f02 0x40e3c2878105aa 0x1f943d481c70155) (w 0x426205883e820b 0x2aa085c83f0e35 0x4363e387a511f2 0x1d3c087c40b19b5)) (q (w 0x4563e887cb0f72 0x4263dd81090e99 0x302208bc3b70291 0x40c3c34119801e) (w 0x4965ce8a6a8207 0x42a093ccbd15cd 0xb6c4c0412b8806 0x1eda097c83f10b2))) (q (q (w 0x1e943d4874b1506 0xd043dc41318f5e 0x23040da84910566 0x118c3468403115a) (w 0x2c01d88b08267 0xed44a88efe826b 0x12d43d441378616 0x1f9c38e413d8f6e)) (q (w 0x28d42058c7c8283 0x2320a2c5fb09ea 0x22438a408d837a 0x56c0df81a8828f) (w 0x5360fc84c08297 0x99c06780e900b5 0x50c094405b8d72 0x3b62074c0b3019f))))))) (q (q (q (q (q (q (w 0x29605280e10326 0x6b40b1800d0bdd 0x2fe402d81c710ce 0x189c0a581290286) (w 0x2734078845f0c6e 0x12043568ebf0572 0x6e2006c0b30b7a 0x1b1c01b405b8102)) (q (w 0xde17088fb0e6a 0x9d200dc01b12a9 0x4ec09f81cd149e 0x1b3413a404d809a) (w 0x2d340de837b115a 0x26ac169805b074a 0x2c458405b819a 0x2042005c0cd0162))) (q (q (w 0x2063f887e5122a 0xfa078c00f0501 0xcc1e2413f855a 0xcc01e809a8297) (w 0x332407d409b8e3a 0x3dc4418735017a 0x276495809d08c6 0x3ee01980f7807a)) (q (w 0xde3f980370fd5 0x1d1439f85e30e55 0x1d20a7c9fb038a 0x55604d8153805a) (w 0x5540acc03d06cd 0x56e653835482ab 0x74399415d8e2a 0x39442bc401d9b36)))) (q (q (q (w 0x2584390415f8abe 0x40e08187170e3e 0x29e20b0c50702a9 0x142c0aa41638526) (w 0x10c019813e82cb 0x59e4d28750827f 0x864058812b0ab5 0x117c32a80c313de)) (q (w 0x1a3438c891908b2 0x14240aa412b88c6 0x1ea413e87ae82d3 0x1cea0b5c7ab0f4a) (w 0x30ca0b7c73d001a 0x2c44be855b05ee 0x30c0b7885b0432 0x1e04087878682e3))) (q (q (w 0x29a087c77d0e8e 0x30c0b8814d018a 0x43e0878782818b 0x11ac0ab8db70351) (w 0x5bc46c82190162 0x53622f8637030e 0x231405181910045 0xeb405880af0152)) (q (w 0x5344f788a70432 0xcc22f8655007a 0x343f440238122 0x31406180230fd6) (w 0x1a34087816b0086 0x36019803d08c6 0xeb4577849102cd 0x24ac28183db0736))))) (q (q (q (q (w 0x118c346816b001a 0x1982006c033007a 0x9dc0df8bf905de 0x8e22f865511b2) (w 0x100c696883f0fb9 0x2a42d3855b0946 0xebc01182190162 0x42445383ad0766)) (q (w 0x4ac06184810d5a 0x10a408180e5021e 0x5ac23086bb0e32 0x59a011c4630d1a) (w 0x8c4958503025e 0x3438c84290212 0x5a4231868d02d6 0xf40aa80e302c2))) (q (q (w 0x52a006c0330086 0x42c08a40238086 0x28e231868d07b6 0x4541688457114d) (w 0x1f32054c4630d1a 0x2a2062c7eb082a 0x3144c180d901d6 0x1a3403a80a30806)) (q (w 0x340b0802308c6 0x594019803d02aa 0xf40a0400d82b2 0x38a011c719015a) (w 0x24ac08f40c59e92 0x39412c4103935a 0x1c6c20585fa8213 0x141c4d6870d0e3a)))) (q (q (q (w 0xfa08ac033007a 0x38c09f811502c6 0xcc021800d004a 0x17ec3ed411580ea) (w 0x3c208fc9ad107e 0x5b403b80a710f2 0x1cda08fc11f01e3 0x45e41f87db022e)) (q (w 0x47c08b850f0145 0x45405687191256 0x340128033007a 0x42c19f40a382a6) (w 0x2b4019803d1256 0x3600680a30006 0x28e3178507194d 0x2362085cda30359))) (q (q (w 0x45e0de811593a2 0x1c4208fc1150e29 0x399c08a412b829e 0x1c520a0c715027f) (w 0x6f408f412b8256 0x25604a8114823f 0x1e0439b828b0fc9 0xcec2dc85c88297)) (q (w 0x141c41b89091362 0xcc0068bd11a5e 0xa407580a2829b 0x143c071814d01ca) (w 0x141c160812a8147 0x28c071845f0caa 0x3622095c03d00ea 0x28c0958715022e)))))) (q (q (q (q (q (w 0x4ae01e82c100ea 0x12720a0c2c10281 0xf4160814d994e 0x10438a4155830e) (w 0x143c28382e10d8e 0xb0426580e30b56 0x2a3a020c12b007a 0x1c3438a81150732)) (q (w 0x58601e82c1194e 0x58209ec13d0e95 0x38c09580410a0e 0x2c9c099871a8083) (w 0x4444d8862f0b8a 0x2c402280b701ca 0x5ec38a8a630432 0x329c03a801b000e))) (q (q (w 0xf4160800d0086 0x2de07180410066 0xf541d482a710dd 0x15c0854111801a) (w 0x1c6448c816f038a 0x2dc28480050222 0x1a3438a845f0c6e 0xcc02180411396)) (q (w 0xb0438a813f01c6 0x3ac03a40b7807a 0x3ae05b800d019a 0x4c408a81bd1b19) (w 0x2dc075803d0066 0x2de020803d0582 0x30c05884030ab5 0x1c6c388821919b6)))) (q (q (q (w 0x1c5446c87210e2e 0x61c4e5868d02aa 0x38c02080330086 0x3ae01e82c1016e) (w 0x44606681350375 0x1c9c38d81331369 0x1c64019800d0e16 0x117c32a871500b6)) (q (w 0x2ec08885090cf2 0x24403a80070002 0x10c00680eb019a 0x2dc07180410066) (w 0x4c202dc03d0582 0xcc01e82c1012a 0x10602080b700b6 0xe1a02dc0a300e9))) (q (q (w 0x24603a8c9f0022 0xcc1f4846d00b6 0x16e0068041007a 0x1d4549801f0675) (w 0x268c44489f308e2 0x340208043007a 0x8cc50c8710803f 0x4544f78e4704d6)) (q (w 0x117c32a8715012b 0x1ca42e0871a8147 0x28c34680b7867e 0x4f43d340a39396) (w 0x6cc1f089228177 0x452075c07300d6 0x2ec07581bd016e 0x28c57c89cb0d1a))))) (q (q (q (q (w 0x1d40088017004e 0xf4071805b003e 0x3402080330086 0x1cc1328458803f) (w 0x846538235059e 0x2f442368889115a 0x7c019803d07d2 0x9e006804101c6)) (q (w 0x3444486791461 0x190418185c880b7 0x56c010846d08de 0x34071803d0e2a) (w 0x86020802700b6 0x1b401881e70001 0x8400580cd0076 0x104071802700b6))) (q (q (w 0x11b2000c01f001a 0xcc01e83e90122 0x2e000800d0082 0x8622f86550129) (w 0x1c6c25a812f0e99 0x84013c33f0e52 0xf409889cb0d1a 0x1a3401340218066)) (q (w 0x11640de89cb022a 0x4400b803f01d6 0x2c01080310032 0x38c020801f0002) (w 0xcc021803d001a 0x125411a80ca8003 0x407180ad00a6 0x12d43a2400b801a)))) (q (q (q (w 0xeb40a4870d0e6e 0x9411a83310e32 0x7e231868d197a 0x369c010c077014d) (w 0x1742b680ae804f 0xf400f88c7014e 0xcc005802501b6 0x36c0138001001a)) (q (w 0x2e04399401f8002 0x1c4418d8a21178e 0x20fc201846d075a 0x19fc346814b10b2) (w 0xd94012871908c6 0x3465e89f50522 0x1d4003801f007a 0x1b54019800b0002))) (q (q (w 0x2ba003c03300ea 0x1ac43c805d0052 0x4441a83e1009e 0x94021803d00ea) (w 0x400680070232 0x1ae4250871e8017 0x1dc14182a50272 0x1ac0f9887900ba)) (q (w 0x20d41f08711009e 0x2afc00c8011002e 0x464005848300ea 0x38c0008025000e) (w 0x54c021803d001a 0x1e036856c8003 0x133c0fd835f0105 0x1ff2005c6170a92)))))))) (q (q (q (q (q (w 0x154c07a400d809a 0x660008544802f 0x7e42d82310011 0x37400180f701c5) (w 0x1102013c0010066 0x280c2c2803d0066 0x2c4c005888d1a3a 0x264194400b9282)) (q (w 0xc60e28a528053 0x27201fc1810fc1 0x2c019803d11c6 0x2e0718001004e) (w 0xc013c50f0111 0x10600580e30e2a 0x1374014808901c5 0x2c38a80e30a1e))) (q (q (w 0x242a005c0410e32 0x13942e18219154e 0x154c00c82c50026 0x439181430006) (w 0xee442a402981c6 0x3fa020c32b0006 0x1cda026c003038a 0x1343a2873d088a)) (q (w 0xc07180330082 0x2c38e80290e46 0x39744d040418e2a 0x1f0455586511252) (w 0x1ef4399877d0f92 0xc00580290082 0x38c38a87230286 0xa600580e31e92)))) (q (q (q (w 0x68444188fb0a65 0x272413a84030ca6 0x32c41d68d1d0432 0x6f40fd80a10a92) (w 0x38c2a9801b002e 0xa441d80010e2a 0x50c01b400b8016 0x20ec00580fa8053)) (q (w 0xc253400b81c6 0x61c38a80e30286 0xfa01bc7230016 0x1fb439f857f0066) (w 0x20ec47d87c30f12 0x2c0c380370e32 0x3ca005c71501c6 0x2cc0d681a900a2))) (q (q (w 0x74c42d813b0e3e 0x407181c50ba2 0xde22f86370006 0x1d1439e8a370e6d) (w 0xfe231868d006e 0x1ec28480330e22 0x7a020c0010a0e 0x1e0c3b287f3038a)) (q (w 0x7e00080e30e72 0x10439980370ef9 0x1424001807b003e 0x1a4c01740418002) (w 0x289c34086770caa 0x7ec19e8549075a 0x1c6400b88df037a 0x192c349800c802f))))) (q (q (q (w 0x15c17085d10efe 0x344004400d876e 0x123c1a18065075e 0x220c31386ad0072) (w 0x117c24082990166 0x1d1439e873b08c6 0x260718001001a 0x1e143c683b701a5)) (q (w 0x147400b80090e5a 0x20ec38c80b51936 0x142438a80410a0e 0x72004c00b0002) (w 0x1ccc3be805702fa 0x10438c80e30012 0x2600585090e2a 0x1e0c3b280570061))) (w 0x10438c80090e72 0x2c38a80e30a12 0x13 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,1761313),(3,16711688363),(4,9187487468286471749784),(5,8855446074959699820696),(7,12953559221),(9,995415378846400626),(12,1139547610426335447),(13,1139547611030438069),(15,623991301299420583450091462688),(16,132504104632488),(17,1008923977228419104),(18,1581239),(19,74962256311708361769213984),(20,41875428505705514031211508686951669792),(21,12013584498),(25,219),(26,8486484171882039476257),(27,8486470601156954873881),(29,1548467),(30,157),(31,41875428520590416948577601969334001719),(33,147),(34,12617924778),(35,76473745587107379572523122),(36,76473745551076932749303922),(37,1035946125620830322),(41,16980123837),(42,123709487784050),(46,12953559213),(47,12013690994),(48,8892344073305359761522),(49,886430052355757592370125135919),(51,9298212975319655989341),(52,16980091053),(55,118211728785612),(59,16174817453),(60,136904365744242),(61,9335174030109829611634),(62,1117027411990945981),(63,48384350765078),(64,871585959134137421898279747616),(66,139101174382762),(68,74962256289190363632361504),(69,16375767154),(70,101716838506518),(71,2535583484941518313926033114783776),(73,16980091048),(75,626472622134669104664430518305),(77,131956429406240),(79,76473708774696121416556696),(82,9335133493863415980079),(84,41210814507842678504050873809664450592),(85,76469022639588129984938016),(86,16980295873),(88,1053945678844493871),(90,16174719090),(92,9298275991629310205984),(94,9298086840439994327101),(95,623992509561040296395605286944),(96,1499250),(97,139104395567159),(98,131957100691662),(100,1116998822406758552),(101,9150666030585996312623),(103,1360149214235320358),(106,124259243548786),(107,106115020177522),(108,139104395952301),(109,16711688373),(110,9335174026811294728306),(111,36574212297355937968234518),(112,9335106449724656681007),(113,46),(115,76170591704893950937120800),(116,11142342383907673399343),(118,9335174026807401980018),(119,139103321694361),(120,16174817433),(124,9298276030116714438770),(126,11946770493),(128,1049465170840576134),(129,76171182081803195715387424),(130,5132063713876899321495246747394080),(131,85772108046369),(132,1035927981733011503),(133,93700237342093589631852566),(134,5132063710250122245461175840653344),(135,856725237611053849039472918582),(137,9335174026811630264434),(138,1134992872366866464),(139,1135008821392449568),(140,12953493657),(141,9150593980686123450457),(142,9335174024612539990130),(143,1135012671630049312),(144,72544035498868365467181078),(145,1058467423098429554),(146,616567892894588976283856330961),(147,5111781310923557689064357406933144),(148,166029477404710),(150,118761685901458),(155,479159448337180436596334804150485313511456),(160,1135012671428722840),(162,74961444299168257460011040),(163,74962256289195869042237472),(166,1080969467443666976),(167,6490995067489639612933298612199456),(169,207),(172,15033958433),(173,74962256118053577792282656),(174,9150666030035836985376),(175,14020628963698261327937),(182,132504104542361),(190,311),(195,1116998272919207993),(203,9187491978484712587378),(212,1396146674501828646),(214,1396146674501730326),(215,1396146124410372118),(256,1585320401323032608),(263,123155772538913),(274,1116946040076558416),(283,1540279456911376406),(315,1441187618913386528),(317,1504261105521393743),(327,1080899648455303200),(352,105563586494497),(368,413),(393,100948663637102303665315858),(394,56630687948874),(395,76473745627640326176055410),(408,1080987620124246216),(415,704545),(423,11806425149670160793647),(427,76473745654661923538010226),(447,139104932995297),(449,828755250638954631),(458,7969948288735704662152),(461,53332488683552),(462,29319845722916825407553568),(480,136903627808882),(493,8634085152673193787484),(502,136905372737693),(506,30790016974870),(507,190221686366290),(509,66528238829624),(551,1139531664957284466),(559,432),(560,416),(561,428),(562,424),(576,420),(579,35738154893360),(595,35737886392352),(619,134155586912370),(636,134154512908402),(641,104581381609640746623664220),(661,1657386792527724592),(662,1657386792259289136),(676,1139547609419292786),(678,134705409843314),(680,134704335839346),(681,139104933027954),(683,1693419988130136120),(698,1121513417552896114),(703,8855256894083166822423),(704,9298276030116244635762),(715,9335133493865563725938),(716,1139534964968824946),(728,481935743771099215),(731,1121520566459342962),(750,108203325476538537428508710),(752,9003029041347177382002),(765,53332488618016),(781,6567603902872359231548),(782,3383599),(787,3547439),(791,1035927973074952234),(793,3449143),(795,3547447),(802,940906974040123966614305194044),(804,8458388799046729633446774136520764),(810,3547457),(823,3481935),(829,3449175),(833,563012083009585200),(834,109412398870107956041179215),(838,3514715),(842,126037084298727963754987549),(846,563003285842886688),(854,3449191),(861,3416427),(863,31133049948876931300982831),(892,1121515066619011186),(922,508942496047685664),(941,1085491220020142233),(946,8486511180284925698087),(948,66527433523256),(950,8043483061248158343201),(1011,76170591479711771149393952),(1040,12987052816778924843040),(1043,3449209),(1053,123158188458017),(1054,11142342363015744405542),(1056,136352328237113),(1060,1139547610090455154),(1070,1581110),(1081,1099002568590942322),(1088,93696215596118192817561625),(1092,139104395993304),(1096,3383643),(1107,981870487184015392),(1109,139103322103961),(1110,139103322218696),(1117,123709286916303),(1124,9150404799263056519191),(1129,3416445),(1132,35738154893344),(1135,1139547610090717298),(1136,9335174018562608398450),(1141,8302030246898474532978),(1143,3416411),(1149,508942495779250208),(1150,1139547610493419634),(1158,563013732679901244),(1161,132506251927705),(1165,9298212941231439749181),(1167,1139547609687883890),(1172,3481969),(1173,1135030266030686301),(1178,1695890),(1182,8338910223695174844530),(1183,74962256262181963698995232),(1207,139102986403957),(1213,106115490021547),(1222,1139547609687761010),(1231,1116998823077904536),(1238,131956429406289),(1240,136904298930380),(1255,8265006121920630620221),(1265,544988887064903712),(1271,96723215973921764250345504),(1273,15101264077),(1274,1117016417008984216),(1282,8486186851289478258712),(1285,9335174016363585175666),(1289,1135043461982658740),(1304,123709622419609),(1308,69520835506102512187211823),(1317,9335174024612942643314),(1320,1139547610761625714),(1329,1080899648723738656),(1334,1121520017039089872),(1343,9298194926832661831741),(1345,563008783400951837),(1353,131955691233486),(1359,15101239504),(1363,9187559533578634772561),(1364,136904298914000),(1365,96718234826095207838384153),(1368,76473745650164371560259698),(1372,123159195418657),(1375,136904298733721),(1378,132506252435609),(1382,12953550905),(1386,1139531664957341849),(1387,9298276038360434098290),(1392,124526480408516941180502096),(1395,74962256266689967145156760),(1400,1080970025790406703),(1447,297137346941367964621597106216),(1455,136903761952921),(1535,981904030141407378),(1561,76473561110659443088392348),(1612,1121530463204679852),(1616,5111736710019457214804648511569964),(1619,131954280636463),(1630,1135030815786868892),(1631,136902151110825),(1645,1558304301117038671),(1659,1117015867252736089),(1662,136904298659993),(1672,132506252288153),(1687,119860794867915),(1691,9298194954321929101383),(1695,9298276032309361516649),(1696,9150598488137800417432),(1745,126456051392551),(1755,9150620988537844391975),(1832,85770296107069),(1833,12987588805058301231136),(1838,131955220553809),(1842,83567246254135),(1844,83568722632727),(1857,9298239962829606625341),(1867,138542827675677),(1880,1121530463137374361),(1941,9150593985088197378200),(1956,1080992568866095151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574513 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1ba006c5090015 0x5e05884ff0aa2 0x30c2cc85c50b86 0x1cca00ec00101c6) (w 0x11fc00e803f006e 0x236410c80330026 0x141c38880010006 0x1e0c00e801e805f)) (q (w 0x8640198013005e 0x141c006847f11b2 0x2c38a80010006 0x3282006c009030e) (w 0xbcc1ba85af0316 0xfec3b488210276 0x2364253801f13c6 0x38c17086930102))) (q (q (w 0xbe283800a803f 0x6a446480ab0ec9 0x864058815707ea 0x30c22f88d90c6e) (w 0x7a018c0e30a12 0xcc38880310a12 0x1c6467b802f1076 0x2c0048187001a)) (q (w 0x42c07140098e2a 0x3946d1883c8017 0x14ac2728d2f09c6 0xe9430e89290a9a) (w 0x2a9c3258651024a 0x4c555814314da 0x1c5438583d50e46 0x38c00485070a1e)))) (q (q (q (w 0x482006c0330002 0x1c6473288fb0afe 0x141c2878715001a 0x15c005400d81c6) (w 0x1c2c22f8637067e 0x143c38a800d1cca 0x9c071400b8e22 0x2e00587150a0e)) (q (w 0x41a006c0970e29 0x1c54005801f807a 0x247c10c8a628017 0x3d2452583e5115a) (w 0x53a013c00101c6 0x9c170864b007a 0x38c00580090e2a 0x2f466d891a804f))) (q (q (w 0xc601e82c0805f 0x502013c711004e 0x2401383ed06fe 0x1c5414780e2804f) (w 0x2201bc027030e 0x260138037001a 0x1db43868087005d 0x1a34391834f007a)) (q (w 0x2417084630c96 0x38c0058715006e 0x2601381870066 0x236438882190039) (w 0x61c01987150026 0x4284847f004e 0x2812006c00b0012 0x55c1fa81a900ae))))) (q (q (q (q (w 0x18dc07180c30162 0xb6c18a402f88be 0x1df43c387810f0a 0x1c6446c8219005e) (w 0xcc0058715001a 0x9c0048509030e 0x2401e81148013 0x7c01381870e2a)) (q (w 0x406040098e2a 0x2e28a80098012 0x368c0e280cf0e7d 0x1c4422f8627051e) (w 0x2c07180010182 0x26004850b0e2a 0x22005c17d1101 0x6400940098062))) (q (q (w 0x382006c001123e 0x6600480e30192 0x46c3f4869d0fb9 0x113c4cf401f8ffa) (w 0xcc00480530246 0xcc0cb40278002 0x40a018c511005f 0xf406e80378066)) (q (w 0xe600085070a22 0x141c01c80ad006d 0xde004803d0a22 0x1ce43f881cb00c5) (w 0x141c28881028073 0xdc01e8033004e 0x1fa400587f0807f 0xf43f3400b8e72)))) (q (q (q (w 0x2c0048719015a 0xfc38c850f0017 0x3201bc0e3006e 0x17ea006c51500a6) (w 0x1c6a01fc3db1cba 0xab41d5833d07ee 0x394c3498891000a 0x24ac28485150086)) (q (w 0x1c74006803d0066 0xcc495803e801b 0x142428a800d015a 0x360048037007a) (w 0x14c2a988731865 0x2a0c38d403f8b6e 0x1041fb87ba8083 0xe94281870d067a))) (q (q (w 0x11841cd88ef075a 0xfc019892b0e42 0xf401b800d08fe 0x24ac1ed80010012) (w 0x3423f803f0066 0x4004803d006e 0xe6c1d6812c8083 0x24ac23f800101aa)) (q (w 0x10438e804d807a 0x401e803f0066 0xdc006847f0012 0x512006c0090046) (w 0xf4019871d135a 0xfe28485150047 0x6a200ec0530039 0x1ce43b287f10396)))))) (q (q (q (q (q (w 0x7456b81570172 0x8c05a80330026 0x1204319803d004a 0xfc23f80e30012) (w 0x760008037001a 0x27c2cc85511e55 0x3401f847f0032 0x2400e850b006e)) (q (w 0x13401c40198002 0x1c8c00c80f9003e 0xfc23f801d0a16 0x3424086ad0002) (w 0x37a00cc0e3006e 0x24fc09b873900ae 0x1454170869301ce 0x2b4000803d0a12))) (q (q (w 0x6467b80090e32 0x6438c800b001a 0x186a005c0e3001a 0x2b341fa400d81fa) (w 0x104c00681570076 0xcc41d682371a6e 0x1c3868cbd0e36 0x1204734867b0066)) (q (w 0x141c01880ad0e32 0x2401e850f0a22 0x145401740198002 0x2d3c3e4401d8002) (w 0x11200fc90d0a5a 0x7a011c281011a 0x157c0638cbf0272 0x86402e8c99014e)))) (q (q (q (w 0x8dc03f83690046 0xb8436380db0b16 0x7e24984810cf6 0x1d143958a830e6d) (w 0x7c391402f8e66 0x1424201846f0642 0x34322401f8a2a 0xec49e801f0a06)) (q (w 0xbc02b80230432 0xeb44d882eb0e42 0x32f402180070662 0x118437988ef0066) (w 0x74056871905c2 0x2401e85090a2a 0x23aa006c0190002 0x2aa42db846d1176))) (q (q (w 0x1cf200ec00107aa 0x8c02b802d005e 0x1c49e803b0056 0x2b438c80330086) (w 0x64006847f003a 0x1e0048001007a 0x19c38d827b0e2d 0xec27c833d0c92)) (q (w 0xc8410c805300fa 0x11b423783cd0196 0x142428a80330026 0x118401e80e30a1e) (w 0x2400084650cde 0x34fc570400d800e 0x86401d86951022 0x32c386871b0642))))) (q (q (q (q (w 0x4c236846f075a 0x141c01980270e46 0xb8401e80e30a22 0x1c004800108c2) (w 0xcc0304019801a 0x24d400080e31e92 0x36021800d0032 0x142428a8033024d)) (q (w 0x6600480ad007a 0x76003800d15cd 0x267c141810901ad 0x24012800101c6) (w 0x1ccc1898736803f 0x368c0d6805700b2 0x29c0a88285037a 0x7403b801f001e))) (q (q (w 0x120423286330cde 0x64012871901c6 0xa441b28d410642 0x2b401e8033197a) (w 0x24003800d13ea 0xec49e400f8a22 0x10c00c847f003e 0x34000800f0066)) (q (w 0x21740058007800e 0xf4107400b8012 0x9438880070016 0x13f452840078012) (w 0x1be42a48a0b0126 0xc5c004c0070002 0x22005c0070002 0x3b2006c00707d2)))) (q (q (q (w 0x2382007c0070002 0x154c5af8eb1085a 0x1c000801b023a 0xfac25f88fc8033) (w 0x1c00088df06ae 0x11c1ee8ab0803b 0x1c000884900be 0x8e08687bc803f)) (q (w 0x1c00083e91495 0xbe0778006804f 0x2cc6db81c70f59 0x120431983f5035e) (w 0xde74b87348063 0x124c1838b5f11f9 0x2634034804714a2 0x22c28a80a70092))) (q (q (w 0x642a9801b1d62 0x1ca200cc001000e 0xf40a180bf0d06 0x121401489ad01c6) (w 0x143c00c87150b16 0x1c8c021893501c6 0x56428480e302ba 0x1c541ce871c8033)) (q (w 0x30cc2018219194e 0xeb45af83e30226 0x38c007800b0012 0x260008553000e) (w 0x2423f8033003d 0x26071815d0032 0x9dc53f80e90e21 0x80434f86550c4e))))))) (q (q (q (q (q (w 0x298a005c03d01c6 0x24ac00587f3139e 0x24653803d0066 0x26b438a80e30032) (w 0x1d7a005c5110e46 0x246c3888037011e 0x3e0718a630002 0x38c00780370ea5)) (q (w 0x1c54531803d1d06 0x26071800b0012 0x329c38b89ad0d7d 0xcfc3888ab90e3e) (w 0x2600c80e30012 0x2e000801d008d 0x3e38a88410229 0x141c004401b807a))) (q (q (w 0x154c045800a803b 0x402005c00100f6 0x45c2d38071002a 0x12c1d4804f0e2a) (w 0x1c01e83dd0782 0x11fc005800100f2 0x56004801d0032 0x15d4495815f0bc1)) (q (w 0x11840de88d30066 0x40038715022a 0x11fc00580150e52 0xf400c8009003a) (w 0x36400b85c48017 0x8640198c330026 0x117c32a871513de 0x11fc07180010b32)))) (q (q (q (w 0x2400c800b003a 0x2ac3934015807a 0x27bc317826b0e3a 0x5e071845f0caa) (w 0x414054838f0b61 0xc438e8721114e 0xcc0228157021e 0x27bc10c801701ca)) (q (w 0x118422f88ef0caa 0x5438c87150046 0x2c00e80e3007a 0x142c005801b0032) (w 0x3d22004c1590012 0x38c013837f001a 0x38c284815c8017 0x2400388ab0016))) (q (q (w 0x2224456875a801b 0x1c5404480159a22 0x38c455800b001a 0x1c62006c0070012) (w 0xc844758ca71472 0xfa4283846d08e2 0x2428780070002 0x51c071401781c6)) (q (w 0x3a00cc50f002e 0x2400b80191226 0x53200bc00d000e 0x2467e8509037a) (w 0x38a00cc0e3000e 0x142438a801902b6 0x6400b80c48033 0x244c08f8cfc802f))))) (q (q (q (q (w 0x5c489800f000e 0x24d400680070012 0x10d44b7400d8086 0xe541d68a310aae) (w 0x86441380050022 0x329c0e384870902 0x142428785970e2a 0x1c44021800101c6)) (q (w 0x3e0048007005e 0x368c38b85dd0e3d 0x189c09440118e46 0x329c6d180110d62) (w 0x1c9c071800f067e 0x5400680090016 0x111a005c0070012 0x11c45498033007a))) (q (q (w 0x1c1f4846d13e6 0x71c7288486801f 0x3c01e87290e4e 0x38c0058711194e) (w 0x141c007c0090e2a 0xfa45ff8580802b 0xd41908471153e 0x142400a847f0e42)) (q (w 0x4005800f158a 0xc00380090086 0x3040218935001a 0x2b5400340038002) (w 0xcc009800300a6 0x2600180ad0002 0xb44bd802b0109 0x24288850b014a)))) (q (q (q (w 0xc00080e300a6 0x2bc41c180048013 0x10c01e80e303ee 0x1c7411280070006) (w 0xcfc019892b135a 0x3c401e80090136 0x160a98003000e 0x1c82004c16d0041)) (q (w 0x1ca438b871b0d0a 0x143c23086bb0e46 0x46450984d708e6 0x32f41988bff157e) (w 0x10c019803d015a 0x4002800300aa 0x44393400b800e 0x38c24086ad0e32))) (q (w 0x2afc012800100aa 0x2c0018007000a 0xc00381190012 0x43126a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  intro h8 h55 h59 h61 h72 h75 h79 h80 h95 h111 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2574513 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4159,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1446,(R (R Z2323 u111 111) u125 125),Z3437⟩,⟨(R u79 (R u77 Z660 77) 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3724⟩,⟨(R u18 Z1081 18),(R u98 Z1942 98),Z2794,Z3882⟩,⟨(R u18 Z1293 18),(R u98 Z2157 98),Z3010,Z4040⟩⟩,⟨⟨Z187,Z1504,Z2349,Z3539⟩,⟨(R u82 Z906 82),(R Z1769 u33 33),(R Z2644 u123 123),Z3765⟩,⟨Z1129,Z2011,Z2872,(R (R Z3913 u8 8) u72 72)⟩,⟨Z1337,(R (R Z2217 u111 111) u123 123),(R (R Z3118 u123 123) u128 128),Z4063⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z1530,Z2377,Z3594⟩,⟨Z963,Z1824,Z2691,Z3816⟩,⟨Z1189,Z2070,Z2922,Z3937⟩,⟨Z1398,Z2239,(R (R Z3225 u125 125) u128 128),Z4109⟩⟩,⟨⟨Z579,(R u63 Z1562 63),Z2457,Z3639⟩,⟨(R u82 Z1011 82),Z1880,(R u119 Z2739 119),Z3849⟩,⟨Z1248,(R Z2114 u97 97),Z2966,Z4017⟩,⟨Z1425,Z2262,(R u63 Z3272 63),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4163,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1470 u13 13) u61 61),Z2332,Z3470⟩,⟨(R Z694 u13 13),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2598,Z3737⟩,⟨(R u18 Z1089 18),(R u98 Z1950 98),(R u127 (R u119 Z2837 119) 127),Z3886⟩,⟨(R u18 Z1303 18),(R u98 Z2163 98),(R Z3017 u114 114),Z4046⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z1509,Z2359,Z3553⟩,⟨Z917,Z1789,Z2654,Z3784⟩,⟨(R (R Z1154 u7 7) u55 55),Z2017,(R Z2881 u55 55),(R (R Z3917 u8 8) u72 72)⟩,⟨(R Z1363 u59 59),(R (R (R Z2221 u75 75) u111 111) u123 123),(R Z3123 u128 128),Z4069⟩⟩,⟨⟨Z497,Z1538,(R u63 Z2385 63),Z3613⟩,⟨(R u18 Z971 18),(R u98 Z1829 98),(R Z2699 u114 114),Z3827⟩,⟨Z1210,Z2080,(R (R Z2935 u59 59) u61 61),Z3945⟩,⟨Z1403,Z2243,(R Z3229 u128 128),Z4113⟩⟩,⟨⟨Z607,Z1606,Z2472,Z3652⟩,⟨Z1027,(R (R Z1901 u69 69) u97 97),Z2756,Z3860⟩,⟨Z1262,(R u34 Z2122 34),Z2977,Z4024⟩,⟨Z1429,Z2268,Z3318,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4167,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u77 Z1479 77),Z2338,Z3491⟩,⟨(R Z723 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2620 u55 55) u59 59),Z3756⟩,⟨(R u82 Z1109 82),(R (R Z1982 u7 7) u55 55),(R u127 (R u119 Z2846 119) 127),(R (R Z3901 u8 8) u72 72)⟩,⟨(R u82 Z1322 82),Z2177,Z3091,Z4053⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u72 72),Z1515,Z2367,Z3574⟩,⟨Z934,(R Z1795 u97 97),Z2665,Z3792⟩,⟨(R u119 Z1162 119),Z2039,(R u119 Z2888 119),Z3925⟩,⟨Z1369,Z2226,(R Z3198 u61 61),Z4075⟩⟩,⟨⟨Z515,Z1542,(R u63 Z2396 63),Z3617⟩,⟨(R u18 Z985 18),(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),Z3831⟩,⟨Z1226,Z2091,Z2948,Z3951⟩,⟨Z1410,Z2253,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4119⟩⟩,⟨⟨(R Z615 u75 75),Z1623,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3686⟩,⟨Z1039,(R u34 Z1911 34),Z2768,Z3868⟩,⟨Z1274,(R u34 Z2131 34),(R Z2991 u50 50),Z4030⟩,⟨Z1436,Z2273,Z3327,Z4139⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1500,Z2343,Z3498⟩,⟨Z796,Z1763,(R u119 Z2632 119),Z3761⟩,⟨(R u82 Z1119 82),(R u71 Z1991 71),(R u127 (R u119 Z2852 119) 127),(R (R Z3907 u8 8) u72 72)⟩,⟨(R u82 Z1329 82),(R Z2191 u59 59),(R Z3096 u59 59),Z4059⟩⟩,⟨⟨(R u1 Z426 1),Z1525,Z2371,Z3585⟩,⟨Z948,(R u34 Z1802 34),Z2678,Z3801⟩,⟨Z1182,Z2054,Z2901,Z3931⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z2231,Z3220,Z4103⟩⟩,⟨⟨Z528,Z1548,Z2448,Z3632⟩,⟨(R u82 Z1000 82),Z1854,(R u119 Z2729 119),Z3837⟩,⟨Z1236,Z2102,(R (R Z2961 u123 123) u125 125),Z3957⟩,⟨Z1415,Z2257,(R u63 Z3268 63),Z4123⟩⟩,⟨⟨(R u79 (R u77 Z648 77) 79),Z1631,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3718⟩,⟨Z1058,(R u34 Z1922 34),Z2781,Z3876⟩,⟨(R Z1283 u81 81),(R u98 Z2148 98),Z2997,Z4034⟩,⟨Z1440,(R (R Z2300 u13 13) u61 61),Z3335,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1447,Z2329,Z3451⟩,⟨(R u77 (R Z669 u69 69) 77),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3726⟩,⟨(R u18 Z1083 18),(R u98 Z1943 98),Z2799,Z3883⟩,⟨(R u18 Z1297 18),(R u98 Z2158 98),(R Z3013 u114 114),Z4041⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1506,Z2356,Z3540⟩,⟨(R u82 Z907 82),Z1777,Z2647,Z3771⟩,⟨Z1140,Z2013,Z2875,(R (R Z3914 u8 8) u72 72)⟩,⟨Z1341,(R (R Z2218 u75 75) u111 111),(R (R Z3119 u123 123) u128 128),Z4064⟩⟩,⟨⟨(R u65 Z452 65),Z1533,Z2378,Z3595⟩,⟨(R Z964 u81 81),(R u98 Z1826 98),Z2693,Z3817⟩,⟨Z1191,Z2074,Z2932,Z3938⟩,⟨Z1399,Z2240,(R (R Z3226 u125 125) u128 128),Z4110⟩⟩,⟨⟨Z584,(R u63 Z1566 63),Z2458,Z3641⟩,⟨Z1021,Z1886,(R Z2751 u125 125),Z3854⟩,⟨Z1251,(R Z2115 u97 97),Z2969,Z4018⟩,⟨Z1426,Z2265,(R u63 Z3273 63),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4164,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1471 u13 13) u61 61),Z2333,Z3471⟩,⟨(R Z695 u13 13),(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3738⟩,⟨(R u18 Z1094 18),Z1955,(R u127 (R u119 Z2840 119) 127),(R (R Z3895 u8 8) u72 72)⟩,⟨(R u18 Z1306 18),Z2170,Z3071,Z4048⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z1510,Z2361,Z3559⟩,⟨Z922,Z1790,Z2655,Z3786⟩,⟨(R (R Z1155 u7 7) u55 55),Z2019,(R Z2883 u55 55),Z3918⟩,⟨(R Z1364 u59 59),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3177,Z4070⟩⟩,⟨⟨(R Z507 u66 66),Z1539,(R u63 Z2388 63),Z3614⟩,⟨(R u18 Z972 18),(R u98 Z1836 98),Z2700,Z3828⟩,⟨Z1213,Z2083,(R (R Z2938 u59 59) u61 61),Z3946⟩,⟨Z1404,Z2247,(R u63 Z3235 63),Z4114⟩⟩,⟨⟨(R (R Z612 u75 75) u80 80),Z1617,(R (R Z2482 u111 111) u128 128),Z3680⟩,⟨Z1032,Z1905,Z2761,Z3861⟩,⟨Z1265,(R u34 Z2125 34),Z2978,Z4025⟩,⟨Z1430,Z2269,Z3319,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u77 Z1481 77),Z2339,Z3493⟩,⟨Z789,Z1746,(R u119 Z2621 119),Z3758⟩,⟨(R u82 Z1113 82),(R (R Z1983 u7 7) u55 55),(R u127 (R u119 Z2847 119) 127),(R (R Z3902 u8 8) u72 72)⟩,⟨(R u82 Z1323 82),Z2179,(R Z3092 u59 59),Z4054⟩⟩,⟨⟨Z406,Z1516,Z2368,Z3575⟩,⟨Z935,Z1799,(R Z2670 u50 50),Z3794⟩,⟨(R u119 (R u71 Z1165 71) 119),Z2042,(R u119 Z2889 119),Z3928⟩,⟨(R (R Z1388 u75 75) u95 95),Z2228,(R Z3199 u61 61),Z4076⟩⟩,⟨⟨Z516,Z1545,(R u63 Z2399 63),Z3618⟩,⟨(R u82 Z997 82),(R u98 Z1840 98),(R (R Z2724 u55 55) u61 61),Z3832⟩,⟨(R Z1229 u72 72),Z2093,Z2958,Z3952⟩,⟨Z1411,Z2254,(R u63 Z3265 63),Z4120⟩⟩,⟨⟨(R (R Z616 u75 75) u80 80),Z1628,Z2488,Z3697⟩,⟨Z1043,(R u34 Z1916 34),(R Z2776 u50 50),Z3873⟩,⟨Z1277,(R u34 Z2132 34),Z2992,Z4031⟩,⟨Z1437,Z2275,Z3328,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1501,Z2344,Z3517⟩,⟨(R (R Z798 u8 8) u15 15),Z1764,(R u119 Z2633 119),Z3762⟩,⟨(R u82 Z1120 82),(R u119 (R u71 Z1994 71) 119),(R u119 Z2855 119),(R (R Z3908 u8 8) u72 72)⟩,⟨(R u82 Z1331 82),(R Z2193 u59 59),Z3112,Z4060⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z1527,Z2374,Z3589⟩,⟨Z951,(R u34 Z1810 34),Z2681,Z3803⟩,⟨Z1184,(R Z2060 u72 72),Z2904,Z3934⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z2233,Z3222,Z4104⟩⟩,⟨⟨Z532,Z1551,Z2450,Z3633⟩,⟨(R u82 Z1007 82),Z1866,Z2732,Z3840⟩,⟨Z1239,Z2106,(R Z2962 u123 123),Z3958⟩,⟨Z1421,Z2258,(R u63 Z3269 63),Z4124⟩⟩,⟨⟨(R u77 Z650 77),Z1632,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3719⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1932 98),Z2787,Z3879⟩,⟨(R Z1285 u81 81),(R u98 Z2151 98),Z2998,Z4035⟩,⟨Z1441,(R (R Z2302 u13 13) u61 61),Z3337,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z4161,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,Z1452,Z2330,Z3456⟩,⟨Z671,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2594,Z3733⟩,⟨(R u18 Z1087 18),(R u98 Z1944 98),(R Z2802 u114 114),Z3884⟩,⟨(R u18 Z1299 18),(R u98 Z2160 98),(R Z3015 u114 114),Z4044⟩⟩,⟨⟨(R u1 Z213 1),Z1507,Z2357,Z3542⟩,⟨(R u82 Z910 82),Z1780,Z2652,Z3773⟩,⟨(R Z1151 u55 55),Z2014,Z2878,(R (R Z3915 u8 8) u72 72)⟩,⟨Z1342,(R (R (R Z2219 u75 75) u111 111) u123 123),(R (R Z3120 u123 123) u128 128),Z4067⟩⟩,⟨⟨Z471,Z1535,Z2379,Z3596⟩,⟨(R Z966 u81 81),(R u98 Z1827 98),(R Z2696 u114 114),Z3823⟩,⟨Z1197,Z2076,(R (R Z2933 u59 59) u61 61),Z3939⟩,⟨Z1400,Z2241,(R (R Z3227 u125 125) u128 128),Z4111⟩⟩,⟨⟨Z588,(R u63 Z1568 63),Z2459,Z3642⟩,⟨Z1023,Z1892,Z2753,Z3858⟩,⟨(R Z1256 u17 17),Z2117,Z2971,Z4019⟩,⟨Z1427,Z2266,(R u63 Z3274 63),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4165,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1473 u13 13) u61 61),Z2336,Z3488⟩,⟨(R u77 Z703 77),(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3739⟩,⟨(R u82 Z1103 82),Z1958,(R u127 (R u119 Z2841 119) 127),(R (R Z3896 u8 8) u72 72)⟩,⟨(R u82 Z1316 82),Z2171,Z3086,Z4049⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z1512,Z2363,Z3560⟩,⟨Z924,Z1792,Z2656,Z3787⟩,⟨Z1156,Z2025,(R Z2884 u55 55),Z3923⟩,⟨(R Z1366 u59 59),Z2223,Z3194,Z4073⟩⟩,⟨⟨(R Z509 u66 66),Z1540,(R u63 Z2390 63),Z3615⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),Z2710,Z3829⟩,⟨Z1217,(R Z2086 u33 33),Z2946,Z3949⟩,⟨Z1406,Z2250,(R u63 Z3236 63),Z4115⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),Z1618,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3683⟩,⟨Z1037,(R u34 Z1906 34),Z2762,Z3862⟩,⟨Z1268,(R u34 Z2126 34),(R Z2989 u50 50),Z4028⟩,⟨Z1432,Z2270,Z3324,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u77 Z1490 77),Z2341,Z3495⟩,⟨Z790,Z1751,Z2623,Z3759⟩,⟨(R u82 Z1114 82),(R (R Z1984 u7 7) u55 55),(R u127 (R u119 Z2849 119) 127),(R (R Z3903 u8 8) u72 72)⟩,⟨(R u82 Z1325 82),Z2183,(R Z3093 u59 59),Z4055⟩⟩,⟨⟨(R u1 Z420 1),Z1519,Z2369,Z3578⟩,⟨Z937,(R u34 Z1800 34),(R Z2671 u50 50),Z3799⟩,⟨(R u119 Z1168 119),Z2045,(R u119 Z2891 119),Z3929⟩,⟨(R (R Z1389 u95 95) u123 123),Z2229,(R Z3200 u61 61),Z4077⟩⟩,⟨⟨Z521,Z1546,Z2435,Z3619⟩,⟨(R u82 Z998 82),(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3833⟩,⟨(R Z1231 u72 72),Z2094,(R (R Z2959 u123 123) u125 125),Z3955⟩,⟨Z1412,Z2255,(R u63 Z3266 63),Z4121⟩⟩,⟨⟨(R u79 (R u77 Z645 77) 79),Z1629,Z2499,Z3704⟩,⟨(R Z1044 u17 17),(R u34 Z1917 34),(R Z2778 u50 50),Z3874⟩,⟨Z1280,(R u34 Z2134 34),Z2994,Z4032⟩,⟨Z1438,(R Z2297 u61 61),Z3331,Z4153⟩⟩⟩,⟨⟨⟨Z175,Z1502,Z2345,Z3536⟩,⟨(R (R Z802 u8 8) u15 15),Z1766,Z2636,Z3763⟩,⟨(R u82 Z1121 82),(R u71 Z1997 71),Z2859,(R (R Z3909 u8 8) u72 72)⟩,⟨(R u82 Z1332 82),(R Z2195 u59 59),Z3113,Z4061⟩⟩,⟨⟨(R u65 Z440 65),Z1528,Z2375,Z3591⟩,⟨Z960,(R u34 Z1811 34),Z2682,Z3806⟩,⟨Z1186,Z2064,(R Z2911 u128 128),Z3935⟩,⟨Z1394,Z2235,Z3223,Z4105⟩⟩,⟨⟨Z565,(R u63 Z1557 63),Z2453,Z3635⟩,⟨(R u82 Z1008 82),Z1867,Z2733,Z3847⟩,⟨Z1242,Z2109,(R (R Z2964 u123 123) u125 125),Z3959⟩,⟨Z1423,Z2259,(R u63 Z3270 63),Z4127⟩⟩,⟨⟨(R u79 (R u77 Z656 77) 79),Z1643,Z2525,Z3721⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z1936 98),Z2788,Z3880⟩,⟨(R Z1286 u81 81),(R u98 Z2152 98),Z3003,Z4038⟩,⟨Z1442,(R u77 Z2309 77),Z3339,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z88,Z4162,Z88,Z88⟩,(R Z1469 u61 61),Z2331,Z3458⟩,⟨Z687,(R u34 Z1719 34),Z2597,Z3735⟩,⟨(R u18 Z1088 18),(R u98 Z1948 98),(R u127 (R u119 Z2834 119) 127),Z3885⟩,⟨(R u18 Z1302 18),(R u98 Z2161 98),(R Z3016 u114 114),Z4045⟩⟩,⟨⟨Z293,Z1508,Z2358,Z3543⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1781,Z2653,Z3774⟩,⟨(R (R Z1153 u7 7) u55 55),Z2016,(R Z2880 u55 55),(R (R Z3916 u8 8) u72 72)⟩,⟨Z1343,(R (R Z2220 u75 75) u123 123),(R (R Z3122 u123 123) u128 128),Z4068⟩⟩,⟨⟨Z472,Z1536,Z2380,Z3602⟩,⟨Z970,(R u98 Z1828 98),(R Z2697 u114 114),Z3826⟩,⟨Z1200,Z2077,(R (R Z2934 u59 59) u61 61),Z3944⟩,⟨Z1401,Z2242,(R Z3228 u125 125),Z4112⟩⟩,⟨⟨Z590,(R u63 Z1571 63),Z2460,Z3644⟩,⟨Z1025,(R (R Z1900 u69 69) u97 97),Z2755,Z3859⟩,⟨(R Z1260 u17 17),(R u34 Z2119 34),Z2972,Z4022⟩,⟨Z1428,Z2267,Z3317,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4166,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1478,Z2337,Z3489⟩,⟨(R u77 Z704 77),(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3741⟩,⟨(R u82 Z1107 82),(R Z1979 u55 55),(R u127 (R u119 Z2843 119) 127),(R (R Z3900 u8 8) u72 72)⟩,⟨(R u82 Z1319 82),Z2174,Z3087,Z4050⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1513,Z2365,Z3572⟩,⟨Z926,(R Z1794 u97 97),Z2664,Z3789⟩,⟨(R u71 Z1161 71),Z2028,(R u119 Z2886 119),Z3924⟩,⟨(R Z1367 u59 59),Z2224,Z3196,Z4074⟩⟩,⟨⟨(R Z510 u66 66),Z1541,(R u63 Z2394 63),Z3616⟩,⟨(R u18 Z983 18),(R u98 Z1838 98),(R (R Z2721 u55 55) u61 61),Z3830⟩,⟨Z1223,(R Z2089 u33 33),Z2947,Z3950⟩,⟨Z1407,Z2252,(R u63 Z3246 63),Z4118⟩⟩,⟨⟨(R (R Z614 u75 75) u80 80),Z1620,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3684⟩,⟨Z1038,(R u34 Z1910 34),Z2767,Z3866⟩,⟨Z1273,(R u34 Z2128 34),(R Z2990 u50 50),Z4029⟩,⟨Z1433,Z2271,Z3325,Z4138⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1495 u95 95) u125 125),Z2342,Z3496⟩,⟨Z793,Z1752,(R u119 Z2627 119),Z3760⟩,⟨(R u82 Z1115 82),(R u119 Z1990 119),(R u127 (R u119 Z2850 119) 127),(R (R Z3906 u8 8) u72 72)⟩,⟨(R u82 Z1328 82),Z2185,(R Z3094 u59 59),Z4056⟩⟩,⟨⟨(R u1 Z421 1),Z1520,Z2370,Z3579⟩,⟨(R Z940 u17 17),(R u34 Z1801 34),(R Z2673 u50 50),Z3800⟩,⟨(R u119 (R u71 Z1174 71) 119),Z2051,Z2898,Z3930⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2230,(R Z3201 u61 61),Z4078⟩⟩,⟨⟨Z522,Z1547,Z2446,Z3620⟩,⟨(R u82 Z999 82),Z1852,(R u119 Z2727 119),Z3835⟩,⟨Z1235,Z2096,(R (R Z2960 u123 123) u125 125),Z3956⟩,⟨Z1413,Z2256,(R u63 Z3267 63),Z4122⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),Z1630,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3716⟩,⟨Z1051,(R u34 Z1918 34),(R Z2779 u50 50),Z3875⟩,⟨(R Z1282 u81 81),(R u98 Z2145 98),Z2995,Z4033⟩,⟨Z1439,(R (R Z2299 u13 13) u61 61),Z3333,Z4154⟩⟩⟩,⟨⟨⟨Z176,Z1503,Z2348,Z3538⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1768 u33 33),(R u119 Z2639 119),Z3764⟩,⟨Z1126,(R u119 (R u71 Z2003 71) 119),Z2870,(R (R Z3912 u8 8) u72 72)⟩,⟨(R u82 Z1334 82),(R Z2196 u59 59),Z3117,Z4062⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z1529,Z2376,Z3593⟩,⟨Z961,(R u34 Z1813 34),Z2690,Z3813⟩,⟨Z1187,Z2065,Z2912,Z3936⟩,⟨Z1395,Z2236,(R (R Z3224 u125 125) u128 128),Z4108⟩⟩,⟨⟨Z571,(R u63 Z1560 63),Z2456,Z3637⟩,⟨(R u82 Z1009 82),Z1868,(R u119 Z2738 119),Z3848⟩,⟨Z1247,(R Z2112 u97 97),Z2965,Z3960⟩,⟨Z1424,Z2261,(R u63 Z3271 63),Z4128⟩⟩,⟨⟨(R u79 (R u77 Z657 77) 79),(R (R Z1654 u95 95) u128 128),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3722⟩,⟨Z1076,(R u98 Z1937 98),Z2793,Z3881⟩,⟨(R u18 Z1290 18),(R u98 Z2154 98),Z3004,Z4039⟩,⟨Z1444,(R u77 Z2311 77),Z3341,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
