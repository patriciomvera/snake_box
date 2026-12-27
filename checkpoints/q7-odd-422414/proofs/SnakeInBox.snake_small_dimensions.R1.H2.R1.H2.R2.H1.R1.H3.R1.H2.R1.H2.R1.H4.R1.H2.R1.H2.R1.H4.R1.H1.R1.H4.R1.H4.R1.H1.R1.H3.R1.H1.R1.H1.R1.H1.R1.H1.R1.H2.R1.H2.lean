import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1314592 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369355310) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992653) (lf 66526426882133) (lf 136905574121688)) (node (node (lf 96216999387275) (lf 131956025983066) (lf 96216999387275) (lf 96216999387275)) (lf 12013854871) (lf 139103053652125) (lf 3350935)) (node (lf 32437539397651) (lf 1745097) (lf 136905372803303) (lf 3457393)) (node (lf 1008893188419813520) (lf 1504246261309030414) (lf 16040911023) (lf 10940022812))) (node (node (node (lf 10134560903) (lf 128655343566906) (lf 10134560903) (lf 10134560903)) (lf 131403384938639) (lf 136903762026649) (lf 139104597278908)) (node (node (lf 10035389090457605734408) (lf 16242221170) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 103916399648923) (lf 15101321425) (lf 3408207)) (node (lf 120409073901723) (lf 109964519030918) (lf 59930565173323) (lf 3473785)) (node (lf 1876149) (lf 62128917192721) (lf 1085498367919390896) (lf 102265185058846))) (node (node (node (lf 1138699) (lf 15705071722) (lf 1138699) (lf 1138699)) (lf 11879702673) (lf 122610245066955) (lf 3375377)) (node (node (lf 29139004497941) (lf 136355683172466) (lf 29139004497941) (lf 29139004497941)) (lf 16980091067) (lf 860261) (lf 3490139)) (node (lf 12684861595) (lf 8560262142083443769480) (lf 1071986469458690250) (lf 10939924496)) (node (lf 7046766601) (lf 63227623530515) (lf 1099011914909499570) (lf 11678277678))) (node (node (node (lf 9887797121270329483274) (lf 16912449614) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 102816485367955) (lf 53332555702301) (lf 3227941)) (node (lf 711652314142883974) (lf 1540272) (lf 131407277777063) (lf 3506535)) (node (lf 122606218043535) (lf 6241755211) (lf 132507057873101) (lf 10939990040)) (node (lf 129204361715851) (lf 14832804051) (lf 134706483601589) (lf 15704809578)))) (node (node (node (node (lf 1597575) (lf 133052584837166) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 66526426882121) (lf 2072701)) (node (node (lf 6420178585566483398790) (lf 15033213024) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11946737814) (lf 15101321375) (lf 3293509)) (node (lf 87421711769747) (lf 1876181) (lf 136904835915945) (lf 3359091)) (node (lf 1368227) (lf 62127843434573) (lf 1657386792527921232) (lf 10469621788))) (node (node (node (lf 13355835527) (lf 138550948364346) (lf 13355835527) (lf 13355835527)) (lf 1071953480082833550) (lf 1117015867454554312) (lf 3162371)) (node (node (lf 1812127763) (lf 16913309820) (lf 1812127763) (lf 1812127763)) (lf 103366643826842) (lf 1013431976714764496) (lf 3539279)) (node (lf 8043492070650799079562) (lf 7047028807) (lf 1630362445917470762) (lf 3219847)) (node (lf 11745435815) (lf 132506252353737) (lf 64329148555347) (lf 10603905054))) (node (node (node (lf 11476770955) (lf 16643981379) (lf 11476770955) (lf 11476770955)) (lf 132503030833297) (lf 999920078253801626) (lf 3211543)) (node (lf 1237015) (lf 139100906021021) (lf 1908965) (lf 3440993)) (node (lf 8117414155484147122316) (lf 58829979639883) (lf 1062978719843958954) (lf 9664315408)) (node (lf 15637815465) (lf 102158438020455122562727954) (lf 66528306159701) (lf 639011))) (node (node (node (lf 1171471) (lf 1876054) (lf 1171471) (lf 1171471)) (lf 133603213598867) (lf 123709890978005) (lf 3309863)) (node (lf 10330573011789929414664) (lf 811075) (lf 1071984270166999206) (lf 3359083)) (node (lf 1302681) (lf 7315628109) (lf 130307900154029) (lf 10201186328)) (node (lf 8633913990596238000266) (lf 16443449557) (lf 9298276040563618513076) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 13087752250) (lf 1335443) (lf 1335443)) (lf 11142049619144025096206) (lf 53332287332377) (lf 1711436585663037500)) (node (node (lf 783713206245908614) (lf 131956428636256) (lf 783713206245908614) (lf 783713206245908614)) (lf 66524279021593) (lf 1585320401323098192) (lf 3424585)) (node (lf 120407060603027) (lf 56630151028807) (lf 132506789159081) (lf 3506547)) (node (lf 10773348927599370633250) (lf 62128917192783) (lf 132507192107185) (lf 15369207836))) (node (node (node (lf 1122313) (lf 14630469699) (lf 1122313) (lf 1122313)) (lf 62125695672337) (lf 1117015867454455960) (lf 3326211)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 33539064504349) (lf 106994141352965631956762658) (lf 3408215)) (node (lf 1286173) (lf 99135754527527676485877768) (lf 131407546245323) (lf 3441021)) (node (lf 11745419399) (lf 1008921229187940496) (lf 1666395090623021106) (lf 15369224222))) (node (node (node (lf 11476885643) (lf 14630469710) (lf 11476885643) (lf 11476885643)) (lf 16174686353) (lf 53332555817037) (lf 3522845)) (node (lf 47830836371475) (lf 16980091053) (lf 57731273482311) (lf 3539297)) (node (lf 2080563215) (lf 99740291233316286277107722) (lf 62129722712141) (lf 15369109520)) (node (lf 102816082665643) (lf 1089987672217763986) (lf 68727597867093) (lf 14630469667))) (node (node (node (lf 25840603766799) (lf 16241279062) (lf 25840603766799) (lf 25840603766799)) (lf 4094107701) (lf 139103053766861) (lf 3309875)) (node (lf 10268893333) (lf 1859779) (lf 1908841) (lf 3506539)) (node (lf 1286297) (lf 15906480331) (lf 8855504637150434525356) (lf 15369175064)) (node (lf 7315267629) (lf 9003002018649834406036) (lf 2039929) (lf 102266258800686)))) (node (node (node (node (lf 4764852231) (lf 123157785346106) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 66526963769369) (lf 139104664527037)) (node (node (lf 26939175837705) (lf 15435874405) (lf 26939175837705) (lf 26939175837705)) (lf 4094124075) (lf 193520556769360) (lf 3244363)) (node (lf 102815008776339) (lf 56630151012359) (lf 8855486620552901755048) (lf 3375481)) (node (lf 1482921) (lf 62127843418129) (lf 132507057856689) (lf 138548935098396))) (node (node (node (lf 92918464454791) (lf 1876035) (lf 92918464454791) (lf 92918464454791)) (lf 97318524526737) (lf 1558296054712582170) (lf 3514795)) (node (node (lf 12013756563) (lf 138554169589866) (lf 12013756563) (lf 12013756563)) (lf 11658617006051033448476) (lf 8929260084949279064226) (lf 3359067)) (node (lf 10478164980977407000588) (lf 15638077641) (lf 130307900137643) (lf 3383707)) (node (lf 1384489) (lf 1728595) (lf 133605898215603) (lf 133051511095326))) (node (node (node (lf 1155085) (lf 15704342606) (lf 1155085) (lf 1155085)) (lf 11289668610479358230546) (lf 68725718605901) (lf 3473695)) (node (lf 10671562903) (lf 483359) (lf 1612345848116068390) (lf 3359079)) (node (lf 14966579355) (lf 129207314768011) (lf 68727060930637) (lf 133050571571216)) (node (lf 129205167038635) (lf 5704933397) (lf 136905641320661) (lf 1876003))) (node (node (node (lf 43433863536651) (lf 14630559834) (lf 43433863536651) (lf 43433863536651)) (lf 12685058227) (lf 139103322218701) (lf 3522875)) (node (lf 1269787) (lf 1646787) (lf 66527500755017) (lf 3285391)) (node (lf 1253521) (lf 15906480269) (lf 16175194343) (lf 133051108442136)) (node (lf 12684992683) (lf 1540279456911376406) (lf 1693419988130267192) (lf 11677646894))))) (node (node (node (node (node (lf 1138823) (lf 126455514972206) (lf 1138823) (lf 1138823)) (lf 15906349229) (lf 53332287348809) (lf 16712106216)) (node (node (lf 96217938927759) (lf 133055537627226) (lf 96217938927759) (lf 96217938927759)) (lf 11946737814) (lf 8265136760400524181660) (lf 3547567)) (node (lf 50029725442067) (lf 1876169) (lf 132506789404873) (lf 3482023)) (node (lf 319523) (lf 1504245711217672206) (lf 1080995317913796782) (lf 95667980976156))) (node (node (node (lf 13355786375) (lf 131953878499386) (lf 13355786375) (lf 13355786375)) (lf 792729753094504590) (lf 136904298930377) (lf 139104060407996)) (node (node (lf 14026940559) (lf 16643981413) (lf 14026940559) (lf 14026940559)) (lf 102816351084699) (lf 15101305049) (lf 3440975)) (node (lf 120409073868947) (lf 126457193447558) (lf 59930565173291) (lf 3506553)) (node (lf 1026919682631073954) (lf 132506252353741) (lf 1085498367650955440) (lf 10603749406))) (node (node (node (lf 5033287691) (lf 16107044931) (lf 5033287691) (lf 5033287691)) (lf 16174686383) (lf 122610245001371) (lf 3457297)) (node (node (lf 46731190542357) (lf 138555109113976) (lf 46731190542357) (lf 46731190542357)) (lf 139100906021045) (lf 893029) (lf 3318163)) (node (lf 14832345243) (lf 1663051) (lf 1071986469458690218) (lf 95667175669776)) (node (lf 11879653543) (lf 63228026216531) (lf 133605831098546) (lf 12482723875))) (node (node (node (lf 95117487743115) (lf 14630469718) (lf 95117487743115) (lf 95117487743115)) (lf 12550824083) (lf 68725987057693) (lf 3260709)) (node (lf 1253401) (lf 581699) (lf 128108608413863) (lf 3211625)) (node (lf 999886538786652302) (lf 7315497035) (lf 132507057873069) (lf 95667712540696)) (node (lf 129205167022219) (lf 16443416787) (lf 139104933028053) (lf 16107044899)))) (node (node (node (node (lf 1204363) (lf 136351119769646) (lf 1204363) (lf 1204363)) (lf 3288719375) (lf 48934106505241) (lf 68727329366109)) (node (node (lf 711647915559436422) (lf 15369764960) (lf 711647915559436422) (lf 711647915559436422)) (lf 1360022) (lf 14967070879) (lf 3342661)) (node (lf 87421711769739) (lf 1026937276964864194) (lf 128108608430249) (lf 3391859)) (node (lf 1400995) (lf 53331750412361) (lf 1657386792527921200) (lf 10469687324))) (node (node (node (lf 11208417415) (lf 1597518) (lf 11208417415) (lf 11208417415)) (lf 1071952929991475342) (lf 1008925627771322520) (lf 3187075)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 103366643761306) (lf 1859683) (lf 3342675)) (node (lf 8043618172539944263826) (lf 4899528713) (lf 1630362445917274154) (lf 3375485)) (node (lf 11342766215) (lf 123709085524113) (lf 1666395641519816786) (lf 119857371365406))) (node (node (node (lf 10403045515) (lf 16644595832) (lf 10403045515) (lf 10403045515)) (lf 11879653521) (lf 990912328639266970) (lf 3473689)) (node (lf 47830433718291) (lf 12685058205) (lf 1941733) (lf 3473761)) (node (lf 1302559) (lf 50033081278475) (lf 1071985919098699946) (lf 9664380944)) (node (lf 15637749897) (lf 133605361361107) (lf 66528306159669) (lf 1335374))) (node (node (node (lf 17043571204107) (lf 15435874390) (lf 17043571204107) (lf 17043571204107)) (lf 8929061900174174208146) (lf 123709890977997) (lf 3522863)) (node (lf 10330573028832560988180) (lf 1630403) (lf 1044962122311188646) (lf 3391851)) (node (lf 1302673) (lf 7315496973) (lf 139104396091597) (lf 10201251864)) (node (lf 8633913991695749628042) (lf 14564368533) (lf 9150688575524852891828) (lf 16644333688)))) (node (node (node (node (lf 1597587) (lf 12482887738) (lf 1597587) (lf 1597587)) (lf 97318524510375) (lf 66526426865689) (lf 1711436585662906428)) (node (node (lf 1187857) (lf 133055940280416) (lf 1187857) (lf 1187857)) (lf 1405154423310975000) (lf 1585320401323098192) (lf 3457353)) (node (lf 102814874558603) (lf 56630687899719) (lf 136904835670185) (lf 3539315)) (node (lf 1384611) (lf 53331750412305) (lf 132507192074449) (lf 126454307012636))) (node (node (node (lf 13745036271623) (lf 14631329882) (lf 13745036271623) (lf 13745036271623)) (lf 62125695639569) (lf 1794139) (lf 3350935)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 68723570860061) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 51131384569877) (lf 14564270279) (lf 131407546245291) (lf 3473789)) (node (lf 15503581351) (lf 1080978823225868432) (lf 134706483716307) (lf 126454441230366))) (node (node (node (lf 13624369291) (lf 15033172046) (lf 13624369291) (lf 13624369291)) (lf 8855234388183685070992) (lf 68725987057755) (lf 3359007)) (node (lf 47830836371463) (lf 16980091037) (lf 57731273482279) (lf 3162467)) (node (lf 1288046537603203086) (lf 129207314784459) (lf 62129722712109) (lf 126453501706256)) (node (lf 96218878664843) (lf 1744981) (lf 68727597867061) (lf 14631067738))) (node (node (node (lf 43432789811215) (lf 16643981398) (lf 43432789811215) (lf 43432789811215)) (lf 3825639445) (lf 139103053766813) (lf 3506485)) (node (lf 119307280507029) (lf 630857) (lf 66528037642343) (lf 3178861)) (node (lf 1286289) (lf 14832771277) (lf 9298226494919463764140) (lf 126454038577176)) (node (lf 7315365933) (lf 48934106587207) (lf 66528306077785) (lf 11677491246)))) (node (node (node (node (lf 2617434119) (lf 12483076154) (lf 2617434119) (lf 2617434119)) (lf 131403519221927) (lf 66526426767385) (lf 139104664395965)) (node (node (lf 44533509398541) (lf 15436914790) (lf 44533509398541) (lf 44533509398541)) (lf 4094124059) (lf 1585320401323098192) (lf 3293515)) (node (lf 120407194820755) (lf 56630687883271) (lf 9150634525732254580904) (lf 3408249)) (node (lf 1876137) (lf 62128917192777) (lf 132506789224625) (lf 10603487262))) (node (node (node (lf 756688309946753158) (lf 1876163) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030849709) (lf 1558295504352788506) (lf 3547567)) (node (node (lf 14161240211) (lf 133057014022256) (lf 14161240211) (lf 14161240211)) (lf 12685107381) (lf 8929278099347788546210) (lf 3391835)) (node (lf 10478164998020038606868) (lf 15638143177) (lf 131407411962059) (lf 83572547584016)) (node (lf 3825606697) (lf 50033618231379) (lf 134156727894226) (lf 136350046027806))) (node (node (node (lf 15944059559947) (lf 16107044942) (lf 15944059559947) (lf 15944059559947)) (lf 12550840499) (lf 68725718605853) (lf 3522847)) (node (lf 10268893319) (lf 385055) (lf 1612345298024710182) (lf 3408231)) (node (lf 10671546511) (lf 981896882577490058) (lf 68727060930605) (lf 136349106503696)) (node (lf 129204227498123) (lf 6241853525) (lf 136905641320629) (lf 1876131))) (node (node (node (lf 43432789794823) (lf 15369715802) (lf 43432789794823) (lf 43432789794823)) (lf 16443154611) (lf 123709890863261) (lf 3277117)) (node (lf 17044376608787) (lf 1679555) (lf 66528037642313) (lf 3375473)) (node (lf 15100747921) (lf 44535523139655) (lf 16175194287) (lf 136349643374616)) (node (lf 15906218155) (lf 1540278906820018198) (lf 1693419988130136120) (lf 119858445107246))))) (node (node (node (node (node (lf 1204359) (lf 128654538260526) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 66526963769431) (lf 16712106200)) (node (node (lf 96217938911371) (lf 136354072559706) (lf 96217938911371) (lf 96217938911371)) (lf 1458342) (lf 9298167940976408625308) (lf 3178821)) (node (lf 32437539397643) (lf 1745101) (lf 132506789404841) (lf 3506545)) (node (lf 417827) (lf 1712209) (lf 1974385) (lf 102265050841116))) (node (node (node (lf 10134610055) (lf 133053390143546) (lf 10134610055) (lf 10134610055)) (lf 1071953480082866342) (lf 136904298930329) (lf 1958111)) (node (node (lf 7674638247921714299016) (lf 16644874360) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 846779546229620890) (lf 15101305041) (lf 3457359)) (node (lf 120409073868939) (lf 1646665) (lf 59930564976683) (lf 3539321)) (node (lf 1368103) (lf 123709085556881) (lf 1085497268139327664) (lf 13087522846))) (node (node (node (lf 5033385995) (lf 16107724912) (lf 5033385995) (lf 5033385995)) (lf 11879686289) (lf 999920078253867210) (lf 3490065)) (node (lf 954848893111279762) (lf 103916399599773) (lf 958565) (lf 3375457)) (node (lf 121506572230805) (lf 50033081294923) (lf 8781713157805590528170) (lf 102264245534736)) (node (lf 11342766217) (lf 50033618214931) (lf 2007157) (lf 12483584058))) (node (node (node (lf 918828891648401546) (lf 15033172054) (lf 918828891648401546) (lf 918828891648401546)) (lf 16308986035) (lf 68725718556701) (lf 3309861)) (node (lf 31337759301641) (lf 614467) (lf 131407143526567) (lf 3309929)) (node (lf 10671595673) (lf 5167996941) (lf 139104127639757) (lf 102264782405656)) (node (lf 6862972516324592599178) (lf 14295916693) (lf 139104933028021) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 138550143057966) (lf 1335435) (lf 1335435)) (lf 3154468903) (lf 66526426882073) (lf 68726792364093)) (node (node (lf 783705509597364358) (lf 126458870415456) (lf 783705509597364358) (lf 783705509597364358)) (lf 11946737814) (lf 123160269373598) (lf 3211591)) (node (lf 102815008792731) (lf 1630279) (lf 136905372803273) (lf 3424627)) (node (lf 1466531) (lf 62127843434569) (lf 1657386792527724592) (lf 119857237147676))) (node (node (node (lf 13355901063) (lf 704579) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 1117015867454554264) (lf 3195139)) (node (node (lf 5570256915) (lf 131956831289446) (lf 5570256915) (lf 5570256915)) (lf 102816283967642) (lf 63229100089443) (lf 3391829)) (node (lf 8043618172539944263818) (lf 5973352521) (lf 1630361895557480490) (lf 3391869)) (node (lf 15503532199) (lf 132505178546321) (lf 1666395641519816754) (lf 123155906297886))) (node (node (node (lf 11476787339) (lf 16913031292) (lf 11476787339) (lf 11476787339)) (lf 16174686377) (lf 999919527894007962) (lf 3522841)) (node (lf 47830836387863) (lf 16980091061) (lf 2007269) (lf 3490145)) (node (lf 2080595991) (lf 99739700883462732043010058) (lf 1941613) (lf 119856431841296)) (node (lf 1044931881915957384) (lf 133605361344659) (lf 68727329415253) (lf 704547))) (node (node (node (lf 43431850270731) (lf 15704342614) (lf 43431850270731) (lf 43431850270731)) (lf 1482805) (lf 139103322218715) (lf 3211569)) (node (lf 10330573028832560988168) (lf 1663171) (lf 1071984270166769830) (lf 3441003)) (node (lf 15100797073) (lf 14027432139) (lf 139104396091565) (lf 119856968712216)) (node (lf 1417261) (lf 16443482325) (lf 9298262528114529304756) (lf 16912449571)))) (node (node (node (node (lf 873787397950750854) (lf 12482953274) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524510351) (lf 66526963769417) (lf 1711436585126035516)) (node (node (lf 26939175854093) (lf 136354475212896) (lf 26939175854093) (lf 26939175854093)) (lf 1531963) (lf 193520556802136) (lf 3490121)) (node (lf 120407060603019) (lf 56630687948871) (lf 9150666052579048063176) (lf 3309941)) (node (lf 1482915) (lf 62127843434513) (lf 132507192074417) (lf 131951865233436))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 11215841098488869093392) (lf 1558296054712647754) (lf 3449251)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 68723570810909) (lf 133606435250403) (lf 3473751)) (node (lf 51131384569869) (lf 15638012103) (lf 130307900334283) (lf 3506557)) (node (lf 15503515783) (lf 1080987069898653840) (lf 134706483716275) (lf 128653464518686))) (node (node (node (lf 13624500363) (lf 1876046) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 53332555816989) (lf 3408159)) (node (lf 10256524826167014998022) (lf 9298010295745849426076) (lf 1612345848116297798) (lf 3309923)) (node (lf 10671579287) (lf 120410282221707) (lf 68726792478797) (lf 128652524994576)) (node (lf 129204361732267) (lf 5973385299) (lf 112434676543674628493180980) (lf 15033172003))) (node (node (node (lf 43433863553039) (lf 16912449622) (lf 43433863553039) (lf 43433863553039)) (lf 7852204085) (lf 139103322218709) (lf 3522869)) (node (lf 14563877015) (lf 696397) (lf 62129454243913) (lf 3244397)) (node (lf 15100780689) (lf 15906513101) (lf 9298240007367613317292) (lf 128653061865496)) (node (lf 7315234829) (lf 1540279456911474758) (lf 66528306077753) (lf 13087653934)))) (node (node (node (node (lf 4764917767) (lf 15369453626) (lf 4764917767) (lf 4764917767)) (lf 96218744414351) (lf 136904298930389) (lf 139104597410012)) (node (node (lf 10035389090457605750796) (lf 15705350250) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11584825526706189451290) (lf 15101321437) (lf 3342667)) (node (lf 102815008776331) (lf 98531217821732469624815622) (lf 9150666052578913616040) (lf 3424633)) (node (lf 1482925) (lf 53331750363153) (lf 1085498367919587536) (lf 10940039198))) (node (node (node (lf 900803498022609030) (lf 15435874371) (lf 900803498022609030) (lf 900803498022609030)) (lf 11879702697) (lf 122610379350171) (lf 3383707)) (node (node (lf 14161436819) (lf 136355548954736) (lf 14161436819) (lf 14161436819)) (lf 12685107373) (lf 1876069) (lf 3440987)) (node (lf 10478164998020038606860) (lf 14564270217) (lf 131407411962027) (lf 85771570872336)) (node (lf 7046832169) (lf 63227757764691) (lf 134156727894194) (lf 138549069316126))) (node (node (node (lf 24740957921293) (lf 16241279054) (lf 24740957921293) (lf 24740957921293)) (lf 12148170899) (lf 68725987057749) (lf 3178789)) (node (lf 10671546515) (lf 174826241507358) (lf 131407277777123) (lf 3424615)) (node (lf 14966579351) (lf 1053954476615417994) (lf 110016824868412175078228012) (lf 138548129792016)) (node (lf 102816082649227) (lf 102762974726248130400632852) (lf 139104664576213) (lf 15435874339))) (node (node (node (lf 43433863536647) (lf 126458467762266) (lf 43433863536647) (lf 43433863536647)) (lf 16443220149) (lf 139103322218653) (lf 3162431)) (node (lf 17044376608779) (lf 1745091) (lf 66528037642281) (lf 3408241)) (node (lf 1843353) (lf 1504246261309063238) (lf 16040943847) (lf 138548666662936)) (node (lf 12685025453) (lf 1777753) (lf 1693419987324829752) (lf 123156980039726))))) (node (node (node (node (node (lf 1335431) (lf 131953073193006) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 53332287348761) (lf 16712007896)) (node (node (lf 96217938911367) (lf 138553095848026) (lf 96217938911367) (lf 96217938911367)) (lf 1458326) (lf 15101321435) (lf 3227973)) (node (lf 50031738724379) (lf 1876173) (lf 136904835915977) (lf 3539313)) (node (lf 811043) (lf 53331750412365) (lf 62129722695729) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 136351925076026) (lf 11208351879) (lf 11208351879)) (lf 1071953480082866318) (lf 136903761928345) (lf 1949918)) (node (node (lf 1204243) (lf 16912449637) (lf 1204243) (lf 1204243)) (lf 103366643826858) (lf 15101272273) (lf 3490127)) (node (lf 6862900449933387776138) (lf 5973286983) (lf 1630362445917470794) (lf 3187075)) (node (lf 10846892702916925472774) (lf 132505178579089) (lf 1990771) (lf 10603839518))) (node (node (node (lf 5033517067) (lf 16241942642) (lf 5033517067) (lf 5033517067)) (lf 16174686381) (lf 999920078253867162) (lf 3522833)) (node (lf 954862087519248530) (lf 139100906021037) (lf 1876195) (lf 3408225)) (node (lf 14832345237) (lf 43435877294091) (lf 1071986469458493610) (lf 13087408144)) (node (lf 15637749927) (lf 63227757748243) (lf 68727597867123) (lf 1597603))) (node (node (node (lf 918828892453732493) (lf 827478) (lf 918828892453732493) (lf 918828892453732493)) (lf 16308920467) (lf 68725718491165) (lf 3326245)) (node (lf 48932092846089) (lf 680003) (lf 1071984270166999238) (lf 3342697)) (node (lf 1302685) (lf 6241787981) (lf 139104127639725) (lf 13087473688)) (node (lf 8633859947400709554314) (lf 14832836821) (lf 136905641074869) (lf 16241680498)))) (node (node (node (node (lf 1597579) (lf 12482797626) (lf 1597579) (lf 1597579)) (lf 3154436111) (lf 66526963769429) (lf 1711436585663037532)) (node (node (lf 783713206245908618) (lf 128657893703776) (lf 783713206245908618) (lf 783713206245908618)) (lf 66524279119897) (lf 1843297) (lf 3375433)) (node (lf 102814874558611) (lf 47834058006599) (lf 136905372803241) (lf 3473779)) (node (lf 1859747) (lf 44535523123217) (lf 1657386792259289136) (lf 123155772080156))) (node (node (node (lf 13356032135) (lf 1597526) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 1117012018828214424) (lf 3293443)) (node (node (lf 10134659219) (lf 133056342933606) (lf 10134659219) (lf 10134659219)) (lf 1548349) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 8043618171440365453450) (lf 7047028745) (lf 131407546245347) (lf 3416479)) (node (lf 127004935774343) (lf 132506252353681) (lf 1666395641519685682) (lf 10604027934))) (node (node (node (lf 13624270987) (lf 704590) (lf 13624270987) (lf 13624270987)) (lf 132503030800529) (lf 1810525) (lf 3391773)) (node (lf 47830433718279) (lf 12684992669) (lf 1892455) (lf 3514795)) (node (lf 2080595983) (lf 99740291179273090748661770) (lf 68727060930667) (lf 123154966773776)) (node (lf 1400875) (lf 981901281160872082) (lf 68727329415221) (lf 1335382))) (node (node (node (lf 43431850270727) (lf 16107044950) (lf 43431850270727) (lf 43431850270727)) (lf 7852171315) (lf 139103053766869) (lf 3162419)) (node (lf 10330573028832560971784) (lf 1728707) (lf 1071983720075411622) (lf 3457387)) (node (lf 1843359) (lf 14832738507) (lf 139104127393965) (lf 123155503644696)) (node (lf 4094042157) (lf 14832803989) (lf 9298276040562678857908) (lf 16912769148)))) (node (node (node (node (lf 1543626759) (lf 119859250413626) (lf 1543626759) (lf 1543626759)) (lf 131403519221931) (lf 53332287234073) (lf 139104664527069)) (node (node (lf 26939175854089) (lf 138553498501216) (lf 26939175854089) (lf 26939175854089)) (lf 4094124083) (lf 193520556802128) (lf 3162443)) (node (lf 120409073885339) (lf 47834057990151) (lf 9150666052579048063144) (lf 3252619)) (node (lf 1417385) (lf 62128917192781) (lf 132507057856721) (lf 136349911810076))) (node (node (node (lf 40133852274697) (lf 15033983072) (lf 40133852274697) (lf 40133852274697)) (lf 11879702701) (lf 1558296054712647706) (lf 3482023)) (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 68723570745373) (lf 8634112179769926238370) (lf 3490135)) (node (lf 10478020865789331144716) (lf 14564335817) (lf 130307900334251) (lf 3539325)) (node (lf 8486285992611741450374) (lf 1080987069898621072) (lf 134706483585203) (lf 131951999451166))) (node (node (node (lf 7453250302387237781643) (lf 15435874382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878454323) (lf 51133398294557) (lf 3440927)) (node (lf 10268893331) (lf 483375) (lf 1612345848116297766) (lf 3342691)) (node (lf 10671579279) (lf 129206375243915) (lf 68726792478765) (lf 131951059927056)) (node (lf 102815948431499) (lf 7852433491) (lf 139104933028083) (lf 15033720928))) (node (node (node (lf 43432789794827) (lf 123159932829786) (lf 43432789794827) (lf 43432789794827)) (lf 93091568025198314593337364) (lf 123709890928797) (lf 3211577)) (node (lf 972861642219094152) (lf 11953940565911115726914) (lf 62129454243881) (lf 3342701)) (node (lf 1843357) (lf 15906611405) (lf 16175194347) (lf 131951596797976)) (node (lf 11879686315) (lf 1540279456911474710) (lf 1693419988130267224) (lf 11677581358)))) (node (node (node (node (lf 9597689991) (lf 126456320278586) (lf 9597689991) (lf 9597689991)) (lf 131403384971431) (lf 123709622493337) (lf 139104597409980)) (node (node (lf 10035389090457605750792) (lf 16108003440) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 103916399648939) (lf 15101321433) (lf 3359055)) (node (lf 120407194820747) (lf 127007083520135) (lf 1925227) (lf 3449251)) (node (lf 1876141) (lf 62127843385361) (lf 1085498367919587504) (lf 95668115193886))) (node (node (node (lf 900812294652502150) (lf 15436636262) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030849705) (lf 121510733373595) (lf 3326221)) (node (node (lf 15944596496403) (lf 138554572243056) (lf 15944596496403) (lf 15944596496403)) (lf 12685107357) (lf 827491) (lf 3473755)) (node (lf 10478164998020038557708) (lf 15638012041) (lf 131407411765419) (lf 86871082516496)) (node (lf 7046897705) (lf 47834460741651) (lf 134156727763122) (lf 11677319203))) (node (node (node (lf 42333143965709) (lf 16643981390) (lf 42333143965709) (lf 42333143965709)) (lf 16308936883) (lf 53332555767837) (lf 3195173)) (node (lf 10671546503) (lf 1548465) (lf 128108608643239) (lf 3457383)) (node (lf 14966579343) (lf 1679437) (lf 139104396091627) (lf 86871619387416)) (node (lf 129205167055019) (lf 14564368595) (lf 139104664576181) (lf 15436374118))) (node (node (node (lf 43433863667727) (lf 128657491050586) (lf 43433863667727) (lf 43433863667727)) (lf 1098981675319574676) (lf 139103053717661) (lf 3211583)) (node (lf 50029859676187) (lf 1679561) (lf 108807751456828358694338600) (lf 3441009)) (node (lf 1843345) (lf 1504246261309063182) (lf 16040943791) (lf 86871887822876)) (node (lf 15906250925) (lf 53332287348821) (lf 136905641238745) (lf 11677769774))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23163a7822f0ff9 0xdf2463c4c30ab9 0xba426a48c98722 0x61c26b48cb85c6) (w 0xcdc18541838306 0x233e39c86d8919b 0x234644684f31129 0x234e36e871f0cad)) (q (w 0x1c7246ac0f90551 0x1c7c37f48d78e3e 0x163c46dc71d11b3 0x237e25a84e691bb) (w 0x1c74470c71f0d91 0x17da472c49911c7 0x1ce438c48e789e6 0x23ae39c86c491d3))) (q (q (w 0x1354476c8cf0e31 0x1d4a477c4f311ce 0x1b7a478c8ad0742 0x71c28e48f38c6e) (w 0x23361b688cc91eb 0x196a47bc7390df5 0x1c5c37a465b8c76 0x23e617b855d0d0e)) (q (w 0x8aa322c6cf0c89 0x99414348fb83be 0x23fe0d8828a91fb 0x994153490181b6) (w 0x24160d2828c9207 0x241e17682f10a81 0x1e2a484c3a10931 0x218c3b5845502ca)))) (q (q (q (w 0x126424b84050832 0x634134801482cb 0x19be393866e9217 0x151a486c8f70db1) (w 0x20a2487c227009e 0x1b1a488c2d3057e 0x125c489c72d0e5e 0x20bc3e78014922b)) (q (w 0x20340428014905f 0x1caa48bc7ef109a 0xb4c3de49198c7a 0x247636786cc9237) (w 0x1a9a48fc7030d49 0x45400a49218d9e 0x1ce435c41118222 0x205a491c6c5022b))) (q (q (w 0x44640887c50222 0x1f4e41987d30029 0x44408b810f0226 0x44608a872a821f) (w 0x20ce3f7884d0029 0x1f5e3eb88370029 0x1f1640887c50029 0x199c17b86330d15)) (q (w 0x11e423a830a924b 0x24a60d98224924f 0x4ae096800b0255 0x52096c7db0029) (w 0x11123edc11b023e 0x1872495c2ed05de 0x1aca496c4cb099a 0x195e32b892f8e3e))))) (q (q (q (q (w 0x1ce4357493187f2 0x24d61fc87191267 0x19aa329c8f70ca5 0x24bc351466b8c76) (w 0x24e61c083f9126f 0xc2a49dc1d3044d 0x24cc362447188e2 0x24fe397872c927b)) (q (w 0x125a4a0c1c70345 0x68a31cc6390d9a 0x1fbc4068943846e 0x24c40a949459152) (w 0x251411e880c9263 0x21a43e781a2928b 0x21a634282f68f9f 0x251e26584cd0c3d))) (q (q (w 0x1fbe45487ef0345 0x18ce0c886330ccd 0xfe2333c04b0455 0x175c30249498d5e) (w 0x250e11e89429297 0xaf417081f7054d 0x13342ed8940929b 0x25060c486050c0e)) (q (w 0x253e1548051054d 0x25463fe81dd0fad 0x1f4a4a9c0850fed 0x2556090811d0232) (w 0x58a4abc1df0449 0x256e08e8959810a 0xfe24aec1df0a8d 0x90c170495f925e)))) (q (q (q (w 0x126e489849a92c3 0x1a7a4b1c5d70b79 0x12d42a149659232 0x25a608d801492cf) (w 0x1b144b5c7390d3d 0x1aea4b7c38112db 0x25ce35889718e5e 0x1b7426c4975886e)) (q (w 0x25e648f865892ef 0x1ad24bbc63512ed 0xfe44bdc4d911e6 0x6240c6828492fb) (w 0x260613c828492ff 0x260e4bf89430436 0x26163cf82d90fe1 0x261416d82d70f41))) (q (q (w 0x261e38f86a2930b 0x25fc0d989811285 0x6cc2c084ec9287 0x26260d9822a92ff) (w 0x262e45783c310f9 0x263617582f109dd 0x1edc4c7c4f309b1 0x24342c749918f66)) (q (w 0x1ecc3db84f31322 0xfe41c0884e9323 0x77433382aa9327 0x1fd400a46678c4a) (w 0x51406349958f82 0x52058c0b107de 0x1ed2063c82b0f96 0x1eea0a2c7b9095a)))))) (q (q (q (q (q (w 0x3fc43b43ef9322 0x13342dd47cb8f1e 0x7741134991898e 0x26660c481b6932f) (w 0x146a4cdc1c70b45 0x26762d0859f0672 0x267e0d4823d0451 0x268615d825b054d)) (q (w 0x268e26484cd0c05 0x35c4d2c263050d 0xcdc19d85a2934f 0x18de31b87009353) (w 0x3c02985470975 0x1fe4202880a9357 0x225c22d8876935b 0x80c2a349af8f1e))) (q (q (w 0xdd42ba49b183f2 0x1ce437449b38996 0xd0c1dc844c8dd3 0x1c3638f870c936b) (w 0x1c224dbc1170301 0x26ee37d89b98e72 0x17f248cc9190e11 0x18d439849bd8e32)) (q (w 0x15ca31ac71d0c26 0x24fc38d45738996 0x27063938628937f 0x270e0c880010cba) (w 0x1c2a4e2c5c70f75 0x1c242d6470b8e5e 0x27143de49c78c7a 0x27261a18526938b)))) (q (q (q (w 0x18a631586290001 0x18ae06f80dd0029 0xaf44e5c1f705c1 0x1bf20f5c1eb03ce) (w 0x171430849cd927e 0x27460d8822a939f 0x7a24e9c11b0fad 0xb5417049d583ee)) (q (w 0x18ee31d867893af 0x12e233cc0c902c5 0x183a25cc18f098e 0x13c2a549d988c6) (w 0x13cc2fe49db809a 0x23de47b869e93bb 0x11c24efc5c50c39 0x90c3db446f88de))) (q (q (w 0x278613d862088e3 0x89a377c7030ddd 0x1baa4f1c1f903fa 0xb0431046eb8e5e) (w 0x279e1f183d093cb 0x188a4f4c2c10555 0xbbc22649eb87da 0x1c9c34b49ed85da)) (q (w 0xbdc1a686850d2f 0x22144258968869b 0x27be2a7861492d3 0x1bea4f8c1cf0559) (w 0x153c2c649f39266 0x27de38f86dc93eb 0x1a7a4fcc4a30889 0x72428d48e991d2))))) (q (q (q (q (w 0xc2a4fdc59d0b42 0x1c242d549fd8846 0x23b426b463d8c7a 0x27fe0fc82228e13) (w 0x8aa500c1c90c0d 0x2e41434a0383c2 0x1d9c3b08014940b 0x1d9e37f858e8ec3)) (q (w 0xbdc00089c10d09 0x2fc01b80331383 0x281e07580ed0186 0x28262c0857f096d) (w 0xc2a0c9c1930029 0x99414643a98752 0x28360d282849417 0xa12507c2650559))) (q (q (w 0xaaa508c199036e 0x24940c84a13857a 0x28561f4861c924b 0x285e43181070f15) (w 0xc8225bc4c7096d 0x1b3c3824a198666 0x28761f685ba9437 0x188250fc1e3141d)) (q (w 0x15f44b34a2188da 0x11341b7844692cf 0x289613285c29447 0x1952513c25d050d) (w 0xa440764a298e5e 0xd2c4e04a2b806a 0x80c30e4a2d868a 0x1114029835c945f)))) (q (q (q (w 0x16dc2f54a31888e 0x5d41d94a3384f6 0x5d618283010952 0x124251ac24d0b3d) (w 0x153c2934a3792da 0x28ee49e84989473 0x28a435d4a3d87f2 0x28a61dd89c08d77)) (q (w 0x28fe1fc83f501a2 0x69a514c3c51451 0x69e26d84d509ee 0x1c0c35f814d086d) (w 0x1b0c33481a70dbe 0x4516862f07b6 0xc540698a29147e 0x27f2069c3450696))) (q (q (w 0xe8c1d441a7883a 0xd2407f84388753 0x9ec13e82a687b7 0x106447285fc8cd3) (w 0x114c21c48e589e6 0x10dc491849493fb 0x286e50d86cc947f 0x1622520c2650b79)) (q (w 0x17ba521c4f50736 0x68c3038a458ace 0x16ec2e1827b035a 0xc0419a83cf09d2) (w 0x18942a183211432 0x158c28e4a47896a 0x17842ec81a31493 0x68c3028a489497))))))) (q (q (q (q (q (q (w 0x16ec2de83df04be 0x29260e3830b1496 0x68a526c7f5079d 0x16ec2e1827b148a) (w 0x29241808507149a 0x1f0427384ef038e 0x12d431287f51002 0x150c1ac8357148e)) (q (w 0x1fd440087c10a96 0xd5e00584b50c4a 0x291624c896d06f9 0xe141ca85a3100d) (w 0x157c4064a478c4a 0x2936229880c9493 0x1252524ca49100d 0x13a2470c6b311c2))) (q (q (w 0x29460d68a4f8a0a 0x17842ee81a30aea 0x12d41ab85bb03b6 0x189418288010f82) (w 0x295620c849494a7 0x11441c580cf1451 0x125424c83f907ea 0x1ce438186c50d6a)) (q (w 0x13c426a86d90dbe 0x1ffc3df87f30c06 0x112c3fd8451862a 0x10841f387fd0ec6) (w 0x12ac30283fd034e 0xc1440085d90b76 0x1fdc3fc88030082 0x135252bca530fea)))) (q (q (q (w 0x1b542598a2d09f2 0x32c000862f0d86 0x1d8a52cc315019e 0x1b8452c8a5b82d2) (w 0x126452286cd0d9e 0x1fcc0b587430726 0xc5402087ff0f7e 0x157c526849494b3)) (q (w 0xe4439c88070d8a 0x29641fc8a3d0d5e 0xc5428f8433091a 0x293624787f90fee) (w 0x1fec52cc48b1309 0xf4c4d68a4d14bb 0x12244c24a5f9016 0x169c52f8a618ffa))) (q (q (w 0x298e0e1899894bf 0x299636a84b309a9 0x200c50f8a5714bd 0x1f6c4c24a5794a6) (w 0x1ff43b184510ff6 0x9941fe81a70842 0x1f042ec85bf0c0a 0x10418287f51002)) (q (w 0x26123edca531006 0x28b252fc48d024a 0xfe421c801b09f2 0x1abc35c84db09aa) (w 0xf1436787390dc2 0x125451f86cd0d8a 0x42c3fd878308aa 0x123c4d68a5f0916))))) (q (q (q (q (w 0x3e43ff87bf0fe6 0x202c3fc87f7062a 0x297e0be80e08d73 0x12241328a67850e) (w 0x1ae43fe8489130a 0x152c255800b07a6 0x294c401862500a2 0x152c25587f70fb6)) (q (w 0x18943fc8a5700a2 0xf4c4d68a4c8d73 0x287c530880b1006 0x1fec1ab85bb0bb2) (w 0xd6402a80530a6a 0xab21abc5a70d72 0x1ae648585c30a6e 0x152c48581fb03c9))) (q (q (w 0x168a3edc6250b86 0x13c41c2828514c6 0x239c2fb8491100e 0x1cb4397871b0d8e) (w 0x200c31284530c1e 0x112c09189849217 0x26b448587fb0916 0x1ae44c2490b9016)) (q (w 0x2cc14346b98fea 0x1ff424486b9149b 0x17741f6880d1216 0x99c2df85c50bb2) (w 0x542a687db096a 0x1ae63e087f506ae 0x1f043edc2670029 0x1ae43fa85350b86)))) (q (q (q (w 0x1ce44a4435786ae 0x242e0b587428d73 0x11441a58a450726 0x1fe4219848d062a) (w 0x99452e87f70ffa 0x1d8c2dd84ab0b7e 0x18141fe81a70842 0xc143fa88010bb2)) (q (w 0x6ac14544519006 0x17844d881a29293 0x14dc2df81ab054e 0x282e51282651416) (w 0x1252345c68b05ed 0x294e396872f0d8e 0x20342298a578c1e 0xa2a52ec5c50bba))) (q (q (w 0x2922530c4db034a 0x125424c84530722 0x1b64524c7390d8a 0x29742dd84ab14c2) (w 0x1f043fd848d0c56 0xc54001854d0fea 0x29a624787f70ff2 0x282c535c02b0509)) (q (w 0x1f045348a5904ca 0x29664d686251002 0x1abc39c872b0c21 0x17741fc82af101a) (w 0x16fc06482a70b8a 0x28941328a0b0a6e 0x26142a688010f82 0x36c505898494d3)))))) (q (q (q (q (q (w 0x1f04534840d0ec6 0x29643fe84891002 0x202c3fb87f9062a 0x200c1ab862508a2) (w 0xc143fa835a88a3 0x296651289849417 0x114429a8a0b0916 0x293a228c3570006)) (q (w 0x6be0d18575035e 0x139c29ac02f09d1 0x17740d781971496 0xc1425a85bb0bc2) (w 0x1f04312835708a2 0x23b42fe43579002 0x189a228c4f309aa 0x292e2dd8a0b8a5e))) (q (q (w 0x24362c4890d09a9 0x1ada534c4f30722 0x5b41d94a6d8d9e 0x1e0a0b6c5770952) (w 0x5ec1d94a6f88b6 0x189c538c5770952 0x189a539c30507da 0x236c2c44a758a62)) (q (w 0x200c40384f311ce 0x29e62a68a5c94ef 0x16d4313816d14b1 0x1ff41f683e9060a) (w 0x170a52cc35714f2 0xd5c52c8a0b9416 0x29663fd83571496 0x181253cc3150fed)))) (q (q (q (w 0x29ee1fe89ad0bb2 0x202c2068a730ec5 0x1ff452583fd0bb2 0xd5c3fc8a5914f6) (w 0x11141f68a4a94b3 0x29da525ca5906ae 0x292a52cc8070722 0x1ad21abc35714ea)) (q (w 0x1242525c3f90e06 0x29d62c48a739436 0x1fc253bc2a303c9 0x29ee15782b3054e) (w 0x13a253ec24d05c1 0xff43034a7f835a 0x162424884f11503 0x125a541c7f70722))) (q (q (w 0xb41454a858722 0x13cc303880a950f 0x12442c483fd09e2 0x2a0a544c7f70722) (w 0x1cb439786c70dfa 0x16ec2e285ef0c1e 0x29d2541c801101a 0x181430183fd09e2)) (q (w 0x13cc4d68a749517 0x1fdc1c88a8b1016 0x153412f8a830b6a 0x114c2b08803100e) (w 0xd5c1858565101a 0x2a22541c8010fea 0x1cb439786c70dfa 0x2a0c2df85c50c1e))))) (q (q (q (q (w 0x200c403854d08a6 0xc2c2b2880d0ac2 0x2a0e40087f506ae 0x994544c16f1309) (w 0x2a0c547c7fd151b 0xa1c01589989523 0x17bc0cc8a93850a 0x282e5488a0a952b)) (q (w 0x1b7a548c2651309 0x32426d83fd1496 0xa1414381a51282 0x170c2558a951497) (w 0x1fe418a8a910b7e 0x1ff450584890fee 0x200c2b285691506 0x20043fa83570616))) (q (q (w 0x152c0288a769417 0x13c44864a778b86 0x202c5488a4a9507 0xc5453b84ab14d2) (w 0x122c3fc87fd0fee 0x11142258625090e 0x15343e08a0b0ff6 0x201c2b4837706e2)) (q (w 0xd5c18585611006 0x29fa505c8010fea 0x68c2f78a778a12 0x15f42dd85c304f6) (w 0x15942b48a0b096a 0x20043e083570616 0x16dc54543578fea 0x1b1c1fe84909417)))) (q (q (q (w 0x1cb439782851282 0x282c2de85c50c1e 0x153429787f70722 0x125a396c80706ae) (w 0x1cb431349239246 0x15942b4880d08a6 0x282e1f186048e5b 0x1cb453fc30b07be)) (q (w 0x1cb61ab87f51002 0xc542c489f307e9 0x1b2c24c49f38722 0x1624380c7010e06) (w 0x27ce4f987f69517 0x202c27987f9135a 0xee42a688070e5a 0x1cb63fe880306ae))) (q (q (w 0xc541fa8a490d5d 0x15dc3134a498fee 0xfd2396c72d152b 0x2a0a51dc3911476) (w 0x1b0c36a86070966 0x100c1ff82f70d12 0xc5451d83fd07ff 0x1efc3f987f70722)) (q (w 0x153428f85a70ffe 0x201c40183570772 0x2a0e06d80f68807 0xc2c2b0835f0805) (w 0x1fe440087f50796 0x1ff41ab872d0ff6 0x26b427989f28807 0x201c20189f39016)))))))) (q (q (q (q (q (q (q (w 0xf2c3fc830b0ac2 0x20043fe872d0ff6 0xd5c1dc854d0fea 0x283c54444039006) (w 0x1fd421983cf0176 0x16f453d89ce8e5b 0x2a2408b82650f06 0x1cac39687fb0892)) (q (w 0xff41fa86af0e72 0xddc1ba880d0952 0xee42a683050aca 0x14cc298852f0ff2) (w 0xc2c0d38a0a8e5b 0x1fe453c872c939f 0xd5c20189cf0c4e 0x1cb640188010fea))) (q (q (w 0xc14254817d085d 0x29e61ba83771417 0xbdc36987270d09 0x13541c685d10966) (w 0x1c64370858911ce 0x1adc39c86cf0df6 0xc5427983f50d5e 0x1cb453c84028d0b)) (q (w 0x29e60bf83b28e5b 0xf7c1f08a7b8952 0x2004396830b152f 0x2a5420183570fea) (w 0x1cb62db82868807 0x26b254cc8fd1309 0xc5451d83fd07fe 0x1fcc1af87f70722)))) (q (q (q (w 0x147c2d387ff0f7e 0x200c1ab83b90a9a 0x26121ffc7f9100e 0x18144f94a3b8582) (w 0xffc18583df07c6 0x15343fa88010ff2 0x201c40183570772 0x27ce27984d487ff)) (q (w 0xf3c54cc0b71531 0x12241ab87f5060a 0x100c1ff87fd090e 0x1acc46c85889537) (w 0xc5434283f50712 0x5ec3a1468589e6 0xdf20bdc7f7148e 0x1ce42a5869f0686))) (q (q (w 0x162448686fb0956 0x1a14206876302f6 0x18242ba81ff03f6 0x20043ff87bf0fe6) (w 0xc54312854d0a3e 0x201c27987f90fee 0x1a1651d862082f7 0x202c28a817b101a)) (q (w 0xc2c4e783e307c2 0x169c3fa88011536 0x1ff424483570772 0x5ee401840307fe) (w 0x1fd40bd856114fd 0xfda1ffc3571002 0x292228ac6c9125e 0x1fec1dc83ff135a))))) (q (q (q (q (w 0x158418587f90796 0xd5c40087f502f6 0x283426d43ff9006 0x261413285bd0956) (w 0xfd435b86cf0dc2 0x23660be87628d67 0x202c3598a0d881a 0x12243fb83150c0a)) (q (w 0x100c1dc83ff0ffa 0xc2c3fc83e307be 0x20043fa817b0ac2 0xa1a0bdc80306ae) (w 0x15f431343ff816e 0x1ace28486068807 0x176c18585690345 0x291e359860507c6))) (q (q (w 0x15a400581e50a95 0x292618583cf06e2 0xf3c52480b711f9 0x291a524c57d096a) (w 0x16f2523ca4907be 0x68c2ed8a4984be 0xf2c185856914ee 0xd5c3fa88010f82)) (q (w 0x29fe0bd857d096a 0xd5c53f8a4702f5 0x291e3e088010fea 0x183a343c68705ed) (w 0x68a53fc589139a 0xbc1904a9b84be 0x13ba54ec4e709d2 0x2a1a47ac4e711ea)))) (q (q (q (w 0x2a74190851d038e 0x15f452388f50fea 0x291e400817b096a 0x12d454e85051535) (w 0xc2c1f185bd0afa 0x1f0452385630ac2 0x12d41ab87f51002 0xf8c300417b82f6)) (q (w 0x291e0178a8686af 0x125a54fc5d70c39 0x11ac2224aa18d8a 0x25345254aa386a6) (w 0x261451282650956 0x13d43618a649497 0x5c0008a290c5e 0xfd41fc834b078a))) (q (q (w 0x1a7c35788c90702 0x1b1436787390dc2 0xe4418a84910d9a 0x2a960e3851894cb) (w 0x101c52d4aa78c0e 0x292c554ca6514b7 0x1efc3f987f7062a 0xd7c28f85a70ffe)) (q (w 0x114c3fc8803100e 0x181c0b4842a9557 0x47c315828b154a 0x1fe440187c11496) (w 0x20043fa830b1446 0x1fec3fb8315091e 0x20043fa830b1556 0x1d0a555c8030ff2)))))) (q (q (q (q (q (w 0x2abe1ca8aad82fe 0x2ac630285c50c25 0xab408e862b050d 0x2a2451282650a7a) (w 0x200c52586270fea 0x1ff43fb83150f82 0x18ae40187f91556 0x1ff4555ca650fed)) (q (w 0x11bc23c83fd0ff6 0x175c54f8605089e 0x1fcc3158ab3901a 0x147c2d387ff0f7e) (w 0x1fd4185835f1006 0x5ec40387f91002 0x2ad62e2860e8c57 0x2aa255bc5c50c05))) (q (q (w 0x1fcc3fe848d08a6 0x201c40187ff0f7e 0x2aa63fb84330ff2 0xc5455484891495) (w 0xd7c28f85a70fee 0x1fe440087f50616 0x124255cc62b1006 0x292a55dc3f9127a)) (q (w 0x122c525c7f7062a 0x200c3fc8ab90ff6 0x1fcc3fc8ab30c56 0x147c2d387ff0f7e) (w 0xc2c1af880302f6 0x18ae40388010fea 0xbda559c3a10e85 0x1b0c18882f78d12)))) (q (q (q (w 0x644255866509aa 0x17442e981bb0b76 0x239c2fe858f0b8a 0x1b3c39186e10e0a) (w 0x29d4248855b0d9a 0x17ba344c39109e6 0x2ae62dd85c304f6 0x2af622986890fed)) (q (w 0x1ffc3df87f3135a 0x2afe401880b06be 0x14f42df89a10bdd 0x2ae44c2862704ca) (w 0x2afc3fe816f1002 0x182440387f50616 0x1a2255fc8010c56 0x11ac3fe87f7135a))) (q (q (w 0x1fec1a98445089e 0x1ffc3df87f3157e 0x1fd4185835f1006 0x18ac40588071002) (w 0x1c7c0f88766957f 0x2964379871d0aba 0x1b4c2e287270bee 0x1fcc25584b30b76)) (q (w 0x147c2d387ff0f7e 0x201c1c8880309e6 0x1244227861c8abb 0x1b642e287390d8a) (w 0x200c27984d511de 0x277a379c8070722 0x1c6424888e7089e 0x157437947678d8a))))) (q (q (q (q (w 0x26b42aec7f7062a 0x202c1af880302f6 0x2a224efc80d0ff2 0x23bc2558a59944a) (w 0x1fe44058a0d1016 0x1fdc30e83150b8a 0x1fe44ef87fd124e 0x200c0bd8abf101a)) (q (w 0x18ac40087f50616 0x7c447c49df900e 0x16242c78415081e 0x1ffc3f986fb0ece) (w 0x17da3b3c80d09e6 0xac0db4abf91c6 0x17bc14282870332 0x6de4c282650b7e))) (q (q (w 0x1ffc3df87f31579 0x2af6405835f1006 0x26b455e855d1019 0x202c403835f1006) (w 0x18240db455d8ff2 0x188a0dbc8010f82 0x6dc40689271476 0x277c2ae87fd0912)) (q (w 0x20043fa830b0c56 0x182c24841b782f6 0x1b6439c86c50ece 0xe4426a8a6911de) (w 0x1fdc4d684ab062a 0x121c1a987fd0a82 0x18943fc81b70ff6 0x18ac40584f313be)))) (q (q (q (w 0x200c0bd851f100e 0x20043fa830b06be 0x68a2aeca95036f 0x9e44d8859d0a1e) (w 0x16fc30f836f06e6 0x18ae2bb85d7153e 0x1d9e1bf896d092d 0x176c30249b180e6)) (q (w 0x694064828a93bf 0x1b8435784d907f2 0x1b3436286cf0e72 0x9443a14abd89e2) (w 0x168455e84910726 0x2982560c3150b3a 0x1b3425586cf0dc2 0x2aec24885410192))) (q (q (w 0x15dc560838506da 0x18ac40687fd08a6 0x20040bd87f50616 0x296c3fc83150f82) (w 0x1ff43fb87f9091a 0x6dc2ae84331006 0x296e24f86048c57 0x143c12381a30bb6)) (q (w 0x18ac1d1859d0b42 0x1fd4185817b0f82 0x15740db85771002 0xf141dd8a2c8c57) (w 0xdf41fa84f90036 0x1a7c35784d509b6 0x1b1436787390dc2 0xc542488abb0d9a))))))) (q (q (q (q (q (q (w 0x1e0c16986228037 0x6c2298455101a 0x1ff425587f9135a 0xea41b987f70a82) (w 0x202c4fd838506da 0x1ffc3df87f30c56 0x1fd4185880302f6 0x6e0db85771002)) (q (w 0xb4e2458a4b0ff1 0x12621b9c5770c4e 0x1d0c039862b92de 0xe141d38405062a) (w 0x1fe43fe87f70f3e 0x1574243848b13f6 0x6c3fd83731016 0x200418581b70aee))) (q (q (w 0x6e401817b0fea 0xd1439c869f1191 0x114c2488a650d8a 0xff41f38a9f101a) (w 0x201c30283150722 0x1efc3f985770fee 0x5ec28f85a70ffe 0x1b020dbc5d91006)) (q (w 0x6dc31343738d9e 0x18120dbc7fd0ff2 0x20040db83a7834e 0x6c2ec83050fea) (w 0x18141f38444836f 0x494226455d8a76 0x1fec2ae86268d5f 0x6c2ec85bb036e)))) (q (q (q (w 0xd1451b88c8836f 0x1fdc55483150722 0x169c403860507fa 0x123c3fc85d91006) (w 0x2af4301455d88a6 0x189456083850922 0x1812360c7f7062a 0x200c36086cd87fa)) (q (w 0x5ec28f855d08a6 0x1fe40db801b0bb2 0x1ff42448a4a8abb 0x200c3fc81b70aba) (w 0x1b061f386048abb 0x5ec2ae880d153e 0x1fea2aec01b0bb2 0x200c0db855d05a6))) (q (q (w 0x114c2ac8a64836f 0xb4c54a880685a7 0x1fe44d687f714ba 0x169c3ff87bf0fe6) (w 0x203440181b70a3e 0x239a2aec01b0bba 0x29124b7c8c911d2 0x201c2bb89fb070a)) (q (w 0x1fe44d6831512de 0x1fec22283430fee 0x202c0bd88010aba 0xfb42e28803036e) (w 0x24d42fb455d8036 0xc54279840d019a 0x1fdc40387630f3e 0x189c2bb8a7102da))))) (q (q (q (q (w 0xc142ae87fd0ff2 0x171440181b71016 0x5b600d83ed07d2 0x29a22aec55914e9) (w 0x1efc3f989ad05a6 0x1fe418a880b0ffe 0x200c40385a7151e 0x1ff44d686f285a7)) (q (w 0xb4c406861d08ea 0x12ac2df880b0a3e 0x1fe418a85770b76 0x1242169c8030fee) (w 0x11a43fe89ad0722 0xb4c3fd8445089e 0x135436c87390d8a 0x201c3fc84f3062a))) (q (q (w 0x5ec2bb853b0fee 0x6dc405801b1006 0x189c0b685bb0956 0x150402a835a82db) (w 0x27cc40342d38a86 0xe442ae44759006 0x23ba29dc4f30d12 0xc5429d8a690c16)) (q (w 0x15764c386dc8a77 0x2032344c4891521 0x1fcc403853b0de6 0x16ec25587ff0f7e) (w 0x1b6236ec803062a 0x13c426a849911d6 0x2a6a36cc8030b3e 0xec436c824f0492)))) (q (q (q (w 0x26b436e89fb070a 0x1fdc18a86890ffa 0x200c18288010f82 0x16fc3fc86251016) (w 0x6dc0b685bb0956 0x23ba344c17b0036 0x1fdc18a8807141a 0x91c0d146dd9006)) (q (w 0x13542788a350b3e 0xe0435386cf0dc2 0xebc1c2874300e6 0xc5425586dd13f6) (w 0x12243fb82d30f3e 0x1fd440087c1090e 0x1b7631288031016 0x25bc25583430a81))) (q (q (w 0x291229dc3150a76 0x1bce31285410686 0x1b6412782490345 0xe141d886f30956) (w 0xc5429d880713f6 0x1f043df87f30fee 0x189440188010ffe 0x203436e87fd135a)) (q (w 0x1a242e285e10bba 0xc14405816d0ff2 0x6e0db817b0036 0x18720b6c2af05c1) (w 0xc541be41b7924e 0x93e18a88c88493 0x14ee14f81f903c9 0xd6c344c4870c4d)))))) (q (q (q (q (q (w 0x1b6618280550fea 0x1b7628489cb0345 0xdbc3118ab9153a 0x1fd440086d90616) (w 0x15429d85bb04f6 0x12d42e1857d0a82 0x1f040bd801b12ce 0x26b427885f68db3)) (q (w 0x1bce40587f5153a 0x232434f87390e32 0xc3440383430fee 0x126234fc80111ea) (w 0x7dc36485a1070a 0x141438e81a30e3e 0x200454e89ad0de6 0x1a7c3e0827b0fea))) (q (q (w 0x16ec2e287fd0bb2 0x12d42a089670b86 0x1b6400d857d02f6 0x20043e086dc8d3f) (w 0xbc3ed46d984f6 0x2ae436c84e709d2 0x15429d85bb0c46 0xdbc3e089670b86)) (q (w 0x20043fa869f0616 0x15f40bd84b50a82 0xc1454b401b8036 0x1a7e2bb801b0c4a) (w 0x1c0c35a8a0d07e9 0x1fe418a84750dbe 0x12ac3fb88030772 0x180a36cc5770036)))) (q (q (q (w 0x1b3c37084d509e2 0x1fe418a83f50d6e 0x1b64405860507fa 0x6c1dc84ab0b66) (w 0xa1a2d9c7f71006 0xf3c35bc0b7017a 0x1a7e00d87f50d3e 0xa3236cc2c10c45)) (q (w 0xa8c54446dd8356 0x1c7653582868de7 0x112402880150de6 0xc2c1a9846b0a92) (w 0x1f0434f83cb079a 0x6c0bd87f51002 0xb4a2d9c5b30c4a 0x6c0bd87f50b72))) (q (q (w 0x1a7e06489048b73 0x53406880d30875 0x1afc1fa83fb0812 0x11d436f87030d6a) (w 0x1fcc40389cf1016 0x1fd440087ff0f7e 0x34e40183150772 0x1b841fd869f09b5)) (q (w 0x1a9c38186cf0d6a 0x1cc3a1414d8d4a 0xe141d7838108eb 0x1a7c30289fa8d3f) (w 0x1e7c18a80d3029a 0x12ac31384890fee 0xee40bd85b90b7a 0xf7c3fd85b31006))))) (q (q (q (q (w 0x20043fa830b07c6 0x12e2069c7f90036 0x63c25b414d85e2 0x9ae0c6826a896f) (w 0x17aa1e7c2ef079d 0x13342f644b9899a 0x12ee0c784ba8b73 0xc82191c2eb0645)) (q (w 0x62c0f2432185d6 0x7a60c581e883cb 0xd6a0f3c18b03cd 0xbbc1e8435b85da) (w 0x17a626685e887a3 0x15c22f5c4cd0bdd 0xbb41ae45718996 0x17b617688cc86bb))) (q (q (w 0x146228bc4c90a2d 0x132428e45198992 0x15d626585748a3b 0x279a28dc4c90a35) (w 0x62c4ea45ef85de 0x1a9e0c78a088d4b 0x28ca175c2eb1431 0x63429d46df899a)) (q (w 0x175626285d48a77 0xd4218ec2e30639 0xb941a7435185ca 0xd3e26084fe85cb) (w 0xf220c2c18504b1 0x61c258425985ce 0x12be0c384ae8793 0x280a258c1870965)))) (q (q (q (w 0x36c4a444b3810a 0x7ae0c581ea89ff 0x2842379c7eb12d1 0x11dc0ba4739832a) (w 0x1f060c789aa82eb 0x6ba3edc2e71451 0x18bc00041af800e 0x18c631880008c5f)) (q (w 0x642000c62d0001 0x197c0c8462d8cba 0x197e33081908cbb 0x642330c6630321) (w 0x19cc13b41918cca 0x9de33a82768cc7 0xb72332c67f05b9 0x1a4c19842dd8cfa))) (q (q (w 0x19d634a83308ce7 0xcc233ec6910661 0x1ab41ee43318d1e 0x193e397864e87bb) (w 0x19f21eec72f07b9 0x1c0c321467d8e3e 0x19ce38186728c87 0x191a33ac6cf0ce9)) (q (w 0x1a0c32646478d06 0x194634186508c9b 0x1b4a13bc68304ed 0x1c9c16e467f8e4e) (w 0x6394800085bb 0x197a32ec7290cb9 0x1c5c343465f8e2e 0x198637c86608d07))))))))) (q (q (q (q (q (q (q (q (w 0x18ba343c6c30d35 0x1b0c17b462f8d86 0x18fe340863e85ef 0x52318c6810c61) (w 0x65400a41898312 0x63e0c78014832b 0x520c5c18b0029 0x1e7400a418d831a)) (q (w 0x1a3e3ef80148d03 0x52348c7e70029 0x1e0400a46938fca 0x1a6e3f580148d2b) (w 0x52356c7e10029 0x1c0d140158e82 0x3600681a2800f 0x68a008c0110345))) (q (q (w 0xba41e441a38f8e 0x12be17484ae8793 0xf22258c2e90961 0x12fc25743c9897e) (w 0x12c625f84b0895f 0x12da096c83b0259 0x131c25d46c385e2 0x1a9e26386a68977)) (q (w 0x63a367c3e30dbd 0x20ec0d1418f85e2 0x12ce2bf84b28347 0x1a3a340c7a50d01) (w 0x211c348468f907e 0x1a4e42286928d23 0x1a6a34ac7870d29 0x2104356469b9096)))) (q (q (q (w 0x563a380148d5b 0x6ba369c0510f81 0xf2c06941af8996 0x20043fa801b0616) (w 0x122454c83ce81a7 0x16cc18286890c4e 0x42069c01b01a6 0x100c06945b38bb6)) (q (w 0xc1435b83ce8dbf 0x15436f848706b6 0x12d44b3857d0a82 0x34e0bd801b01a6) (w 0x1fdc124c3490491 0x1fd425b8a588dbf 0x16f2381c0d30df3 0x12dc38183e3151a))) (q (q (w 0x1fd4400830b01a6 0x1c7e4b886a08e2f 0x16ea36fc3850dbd 0x1c9e06987f5096e) (w 0x1ca61e780bd0b79 0x632397c7f5096e 0x1cba3a0c00d000e 0x1c9c38b830501a6)) (q (w 0x1cbe19689248e4f 0x6743a3c05103cd 0x4a23c0c2a9054e 0x79a3c3c2a900a2) (w 0xab43cec2a903f2 0xf3c3e0c00b0176 0x16dc1ff83ce8f8f 0x1c9c38b83050e06))))) (q (q (q (q (w 0x19c631786708e07 0x484393c3550891 0xa1c01580e1132a 0x2a34544817d050a) (w 0x1c0c1e6871708d6 0x1c5e1608a208e07 0x1be606987030df1 0x2872381c9370705)) (q (w 0xf8c2e147df87c2 0x1f9654887e18b7a 0x2a444c287c70b85 0x1fd425b87e50fcf) (w 0x34c37c84870912 0x1be62bc8626896f 0x2a342df47e5900e 0x29ea3f5c3e107da))) (q (q (w 0x15e454685bf07d2 0x200418587eb0c4e 0x15ca41fc7f5096e 0x16762ce85a303fe) (w 0x12dc313857914f1 0x1fac41f83df0952 0x1fae3fa88010616 0x185441fc1110871)) (q (w 0x2106159845b020e 0x10e421d84590fb5 0xc5c1878077029e 0xdcc557837d06fe) (w 0x12ac51c86f11242 0x1efc3ff8a910fc2 0xc2c403879f0692 0x12243fc87f51002)))) (q (q (q (w 0x1fac24387fb0fee 0x10e222cc0d3100a 0xa9c07c82bf14de 0x1bac29681cf055a) (w 0x11d41bf46f192e2 0x54a23ac385075e 0x324423c0ff00e6 0x5fc14687830e86)) (q (w 0x11d42ce84df02ee 0x12ac37886550d42 0x1e7c4c28a910fc2 0x11d630488050692) (w 0x1162425c45b07b5 0x200418584b708ea 0x1fdc24486250fea 0x34c3f584870ff6))) (q (q (w 0x249c2ee868488b3 0x20041858459101a 0x11663f584890fea 0x247c1ca807306fd) (w 0xf6c0bf86bf0e86 0x11ec3c1816f0f3e 0xf6a23ac349089e 0x1e0c350845b12e2)) (q (w 0x1e7c039817706fe 0xe141d2874302de 0x201c1a484750952 0x201431385790fee) (w 0xf6e22c84b701a6 0x1e0c3a180cd108d 0x5f40bb817f0ec6 0x261425586f10caa)))))) (q (q (q (q (q (w 0x1fe42198a910fce 0x34c40283490f3e 0xc141ed84890fee 0xafc15343db88b2) (w 0x14ac3c181cf08eb 0x1a844b886eb1096 0x1d0c1ca807306fe 0x1e7c548898502fe)) (q (w 0x170a23dc3490a9e 0x5bc23d452b8956 0x34c40288070fee 0x37c0da828a88f7) (w 0x1afe02681e68d0b 0x1634375c9cd0c21 0xf6e24f83da8de3 0x12da3f3c49f0c4d))) (q (q (w 0x265223dc47b0df2 0x1fae0068011000e 0x1f6a1edc3db08f5 0xdd436c447b861e) (w 0x116423c84a91512 0x11640be8305085e 0x2a343e385be885f 0x34c21785d71512)) (q (w 0xf6c4068459060a 0x15bc3a3442f8866 0x11e431182a9054e 0x14ae1dc852a88f3) (w 0x2a444c28a3b08f1 0x122406983db101a 0xa1a069c459085e 0x10be13383db81ba)))) (q (q (q (w 0x49414281b51329 0x11241e68a8904ca 0x11ac243836d088a 0x12dc243846b1416) (w 0x16f42d980e086db 0xa1427281b5035a 0x5bc1b6894d050e 0x189c544817d151a)) (q (w 0xdb624384b71002 0xa1223cc3b907ed 0x17142dd44b78386 0x9943ce8a0e8b67) (w 0x34c1b687fa8e8f 0x1c3435140d388b2 0x1bc18c838086db 0x116638f84348633))) (q (q (w 0x1fe42bb86df1009 0x1b6a36fc8030c4e 0x44421b46db927e 0x10dc4b983f68f3b) (w 0xf0c20680cd0f8f 0x1d8c07f88478ff2 0x20240b7817d0f3e 0x1fec23b878301a6)) (q (w 0xc2c405844f08d2 0x1fe2234c7f51002 0x153416944778786 0x1cac2d5860f0956) (w 0x10dc35e81150e1a 0xc2c1f686c0919b 0x11a623487f51002 0xacc083879d0c25))))) (q (q (q (q (w 0x162447b837c8f3b 0x23be2348a7a91d7 0x195e1fb865702a5 0x23d606f80dd1329) (w 0x24162a581fb0ae9 0x62249ac22d05c1 0x18d42fd4949804e 0x1b9617b86e48c6b)) (q (w 0x195a4b4c70b0b55 0x1d0c066807301fe 0x5bc0bf87830f3e 0x5f43b1840d02ee) (w 0x20243fc83c30fee 0x1bbc35a465781a6 0xc5425683f50a4e 0x202a4b7c3c30692))) (q (q (w 0x121c47746578cae 0x239c474837c91df 0x100c40148e9862a 0x1fd43fb8a3111d2) (w 0x1fdc1ca84450686 0x201c40588090b8e 0x23a438b880c91d3 0x1fe4544817f0e86)) (q (w 0x23bc1fe83df07d2 0x1fd4400830b01a6 0x195c3fd848708d2 0x1a8c066895e8e2f) (w 0xd0c090837d0f3e 0x1122474c445088e 0x1a7c1a1879f0242 0xfd435a891f06fa)))) (q (q (q (w 0x103418a88e90772 0x5f41c287630ff2 0x200c25487f71512 0x24c234fc4870df2) (w 0x23a63fb831500e6 0x5bc3a1879f019a 0x111c3b180f902fe 0xff41ef841f0ff2)) (q (w 0x1c5c37c88030d3e 0x11a43fa88010616 0x195c3fd84871016 0x195e0598994883f) (w 0x1e7234fc6f91005 0x171c406471788b6 0x156c2ac89248f3b 0x47c08d899491df))) (q (q (w 0x257e2a785889263 0x116c07f85c51199 0x1e7c0bb87830c0a 0x1fec3fa86250912) (w 0x189c2bb83b2919b 0x11dc46649878952 0x11a40698809130e 0x1fd4400830b083a)) (q (w 0x23363fd841f02fe 0x233440685e30c09 0x1fd4400830b083a 0xf0c4b448cd883e) (w 0x171436f87f90d42 0x164c4018601095a 0x12a431383b30af2 0xc2c20e80d31012))))))) (q (q (q (q (q (q (w 0x54a36fc7f51002 0x1e0c07f884b0d76 0x1e7c066807302ee 0x1fdc36f84890ff2) (w 0x5fc3a1817d0ec6 0x20143fd841f08d2 0x122436f46bb919a 0x20342f186211476)) (q (w 0x1fec46688050d76 0x1fd4400830b08d2 0xd5a35dc41f02fe 0x261c1d98a310b26) (w 0x121c313841d0952 0x107c234817f0d76 0xd5e3fa88010616 0x10da20fc31509a9))) (q (q (w 0x1aee07f846988b6 0x1faa35ec70d0d79 0x1fae16686df9002 0xc2a00cc0190639) (w 0x10d218ec47f0902 0xd0c21a447f8772 0x12d42be83b90a82 0xf9c50a44818036)) (q (w 0x163c0dd85f89097 0x153c30748cd89fa 0x26ae17f82d2930f 0x272e2d083390b3d) (w 0x661bf801906f9 0x120246fc57d11bd 0x1fd42be84b51356 0x12d455c44818866)))) (q (q (q (w 0x273625a85409357 0x9d42ea49cf8afa 0x16f22eac5f70bfa 0xdf24eac25f0bbe) (w 0x18c21b0c36706c2 0xe041be8043002e 0x27ee166862093cf 0x2ac12c89e70d55)) (q (w 0x1b7a12cc3f507f2 0xf2c00d46ab8386 0x282640087f50616 0x282e2b083530a81) (w 0xe041be804306a1 0x1b9e31986e6941b 0x184a2d9c3b90b65 0xc0400d4a1194a6))) (q (q (w 0x261a4d5c8011356 0xd6422549878b8e 0xbfc2ba4a15824a 0x27342a5817b03f6) (w 0x13a250cc57d096a 0x125219ac4ef066a 0xb3430f45158a2a 0x288608982aa943b)) (q (w 0x2ec1e84a2983c6 0xd4c5518a2d8892 0x28ce243830508d6 0x28644d5834308fd) (w 0xd6c00583ce88ff 0x286618a83f49357 0x184a3e0c0bd0f81 0xc541fc4a4b855e))))) (q (q (q (q (w 0x297646f880294b3 0x152c2a081d90ae9 0xaf40ec82aa94c3 0xe242ac858894d3) (w 0x15e4281859c94d7 0xd742244a6f85fe 0x29d6132828494e3 0x125a4bcc97906fd)) (q (w 0x122c3134a7b88c6 0x283434b8868951b 0x1b96372834e951f 0x125c489c9130c29) (w 0x1fe254bc4630566 0x101c3b14a99862a 0x1a144984a9b8ff2 0x2a8e54c84da8d0b))) (q (q (w 0x3461e380d107f5 0x2a72554c5010c0d 0xc2a273c4e70666 0x181a557c4270842) (w 0x16e43024abd8a0e 0x28b651684449583 0x188a561c5e50c05 0x532562c567058e)) (q (w 0x18c434e4ac78afa 0x283403b807b0c63 0x1de18a80d10702 0x181a03dc27d0b71) (w 0xc141ab40d18a1e 0x6642dc469d8602 0x17943024ac98a32 0x2b361a185489597)))) (q (q (q (w 0x18e639a83850c71 0x2862567c02d05d5 0x2b463fc8a198786 0x1fd425a857d09cd) (w 0x29be19b8a6e89cf 0x125a569c5830c4d 0xdc42224ad59436 0x9941544ad786ee)) (q (w 0x201c1c88a0c95b3 0x150436a85770d0e 0x23cc26a84ab0962 0xc541fa86b5123e) (w 0xd7c1a989cf1006 0x6c0bd8a090772 0x1a1e3fd85a70a3e 0x29724afc39112bd))) (q (q (w 0xd42504c30d062a 0x5c17a83bf0c62 0xe0412c83f50086 0x1b144b589331192) (w 0x9661c884911576 0x16ea17ac56d0c3d 0xaf417043518e52 0x18c61328a92877f)) (q (w 0xc2a394c1c90a31 0x7ec0f248c98ac2 0x21a434b82e494bb 0x143c28089988d2f) (w 0x2b762b3861e95b7 0xa1256fc3a1092d 0x2b8e2d68ae184aa 0x184a572ca1b0b19)))))) (q (q (q (q (q (w 0x238c24a4ae78b8e 0x1fae16887ea91c7 0x11e2574c9bf0bed 0x171452544798192) (w 0x10a41ef801a9497 0x2ad649f8ab48853 0xab2282c5051469 0x292c2df426984d2)) (q (w 0xbdc38a4a4b8552 0x2bae20284988e2b 0x13ec55fcabf0931 0x29b43884aed8736) (w 0x2bc6182857095df 0x2424579ca1b0b1d 0xf0c1fb4af58742 0x2be61e183f495ef))) (q (q (w 0x25ce21a897307f5 0x69c57dc46b1459 0x2bfe3f582e095fb 0x11661a484590491) (w 0xa1a4b4c9690d61 0x25c11a4b0184d6 0xc4433683810ce6 0x17342e788ef0cba)) (q (w 0x7c43df87f30ffe 0x25e31b85890b1e 0x25c2e6ca650ff1 0x1fcc3ff84530c26) (w 0x24fc362896b0f7e 0x18dc4af8a6b0d8e 0x13c41fe84990d96 0xafc4c24b038722)))) (q (q (q (w 0x1a1c3fc4b0582ce 0x118c30980971012 0x6e45818b050f06 0xb844018519055e) (w 0x163c402822d0afa 0x25ac31b893f12be 0x126436286cb0d8e 0x13c41fe88070722)) (q (w 0x1252581c6270676 0x10aa489c4631226 0x2c0c3fb4b07860a 0x1b7a581c7fd101a) (w 0x28fa584c3bf0576 0x2c2e3f8810708ee 0x6e428480971005 0x1b144b58b0b1612))) (q (q (w 0x2c143c184630c26 0xb8415786c7127e 0x1b2c31b858f045a 0x25e27883910932) (w 0x202424085cd1005 0x1efc3f987ff012e 0x201453586c5022a 0x118c2c4854d12be)) (q (w 0x8b41708b050f06 0x126436586370b1e 0xff427887f70722 0x142403b8802812f) (w 0x26143438b091012 0x1fec24587f90f3e 0x201411682e1012e 0x18dc4af8a6b0b1e))))) (q (q (q (q (w 0x1b14365896b1266 0x1fcc3fb83910932 0xff419d84f10f7e 0x12065488808812f) (w 0x203440380971605 0x10a440440978ffa 0x184c2a785c7100a 0x1254363893f0c2a)) (q (w 0xabc582878308c6 0x202c28e81c905c2 0xff43fe880d100e 0x2b4204bc0970676) (w 0x2a3a214c80907fa 0x1fe418a83f5077a 0x100c40184f50852 0x15641fe87f30ffe))) (q (q (w 0x2024406854f100a 0xfa42dc44298722 0x10a2343c60309eb 0x163c362893312d6) (w 0x126436586370b1a 0xe44170822d07fa 0x2a444a64429900e 0x19743324a6b930a)) (q (w 0x184c15a82b30ccb 0x52c0b3878308c6 0x17143df87ff14d6 0x2b465488284951f) (w 0x1fe45328a0904b1 0x2b440b3878308c6 0x13dc54786df0386 0x139c30188030bb6)))) (q (q (q (w 0x156440284290b4e 0x163c2c6854f0ab6 0x1b2c3638637127e 0x1ffc3fb83910932) (w 0x203440387bf0fe6 0x966170822d07fa 0x5cc129819d0d0d 0x2b94484442985c2)) (q (w 0x9643fe4a098742 0x2adc3094259812e 0x16e43014a65927e 0x125453286c6956f) (w 0x2034582878308c6 0x2842532c3fd055e 0x2c143c18a1188c6 0x299412c4b03855e))) (q (q (w 0x10a212cc0970ffa 0x10a61f485b90332 0x176c5688a6b0d55 0xb8430181670852) (w 0x1aae05980e08853 0x5ac14282870056 0x9ec12982a902f2 0x1fea532c199033a)) (q (w 0x70c568848b0b9a 0x163c27b8a8f0dbe 0x1fdc27383911006 0xff43df87f30ffe) (w 0x156c170822d0a3e 0x169c2e2860f0ab2 0xacc3f88a650b72 0x1b1c31b893f0c26)))))))) (q (q (q (q (q (q (q (w 0x1e0c23184950d96 0x203440382e10852 0x180c1f485c507fa 0x17141fe880d1606) (w 0x118c52b44f78c06 0xff440684290f06 0x153c58186030b8a 0x180c2e284f7100a)) (q (w 0x9641fe880d100e 0x200a12cc0970ffa 0x189c46b857d11ce 0x1d0c48484298d92) (w 0x10a424a44f782e6 0x10a627b878308c6 0xe442798af30931 0x202427387f71006))) (q (q (w 0x10a61fe84290b8e 0x174427bc2b71249 0x18541cb839b09fa 0x24fc2c6858b0c1e) (w 0x125436586c70c6e 0x1e0c36f846304da 0x1d0c1258173048a 0x1efc3f987ff1412)) (q (w 0x10a4402426d845a 0xb84116826d0a9e 0xe5e40583fd0ffa 0xc4436b84b109a9) (w 0x17f40dd88ef0c66 0x139c2c387f71006 0x1efc3f987ff0852 0x20142ad880907fa)))) (q (q (q (w 0x24fc46b86150a9e 0x1b1436386c9119e 0x174c2e88463092a 0x2c1458187830b8e) (w 0xff43fe8397055e 0xae430943979016 0x1984477867b08ba 0x235c2fd88cd051e)) (q (w 0x1b1c3648637127e 0xe8448482d90d96 0x59c3a187630f3e 0x1ffc098817302e2) (w 0x2bb42ad87bf0fe6 0xf040c242b98b8e 0x19bc25785ab0b5a 0x23bc319862d0dae))) (q (q (w 0xad415984fd0783 0x235c30985f711ce 0x1b1c36489b9127e 0x1e0c23184950d8a) (w 0x1ffc2e38aed0572 0x156c2a787bf0fe6 0x10a60e182528573 0x5cc0b38a6b15a2)) (q (w 0xa440bc876288bb 0xe6c1d088ef0e86 0x17f42c785d30ba2 0x139c40184f311ce) (w 0x1b2c364863711ae 0x11743c18463092a 0x153c40282b91012 0x1ffc170822d04da))))) (q (q (q (q (w 0xff440387bf0fe6 0x69425584d688bb 0x2a4456885cd8b7a 0x1fec55587f88cc3) (w 0x200c27986610916 0x153c2ac880509ce 0x1b1c467893f0c2a 0x118c40484950d8a)) (q (w 0x2c0c3c185c50b8e 0xe5c22e82af160a 0x201c3df87f30ffe 0x96440583fd0ffa) (w 0x23ba04bc80d012e 0xf0212cc5d30ba2 0xad415984fd09f6 0x183c2fb88e7056e))) (q (q (w 0x26e42e38613130e 0x235c363893f0d8a 0xae430743978d92 0xa442fe43c18b8e) (w 0x13ec2c7445d89fa 0xe443fb439b8736 0x18dc30384f10b1e 0x139e11684950d96)) (q (w 0xa1c01581e30cad 0x2b4440282a70552 0x9b4404854f1522 0x2614273880b0782) (w 0xb8424a86c7127e 0x139e27382e08caf 0x11fc337c48b0ff5 0x13cc40488030806)))) (q (q (q (w 0x2014273880b0782 0xe84504858f0a9e 0x8b432b816b0e86 0x1b1408a880705c2) (w 0x1b1c49f86cb0c6e 0x20343fe8097092a 0x6b4330880288ff 0x6e412c8ad109f6)) (q (w 0x1fcc3ff89851612 0x200a273c5c50f7e 0x195e20187f70622 0x1fec330c107086d) (w 0xee416e86570916 0x13ec01b801b0ce6 0xe8412c862d064a 0x5ac3b1874308ba))) (q (q (w 0x2024273814b02d2 0x181440583c10ba6 0x17142a7855b100a 0x2c1458186150f06) (w 0x235c23f82af05be 0x1b2408a88cf127e 0x125436286cb0d8e 0x201c3df87f30ffe)) (q (w 0xf0640687fd012e 0x2a6a23fc4070ff1 0x139e1d0874302f2 0x174e36586370b1e) (w 0x174c273c4e7092d 0x174e116860709e2 0x23bc32bc2b50c25 0x163c2c684fd0be6)))))) (q (q (q (q (q (w 0x1b2c3638637127e 0x1e0c3a183a1092e 0x10643b1817102f2 0x174c405840f082a) (w 0x1fcc3ff82e1045a 0x2474273440f8f7e 0x103c1578ab10e6a 0x184c12c861489cf)) (q (w 0x125c0dc86c7127e 0x1d0c4c283a11612 0x10643b1817902d2 0xb7c273880b082a) (w 0x1ffc1e0840f055e 0x25c40387bf0fe6 0x9b21e0c80d0ffa 0x181c40584190572))) (q (q (w 0x7dc40482530392 0x45c15482ab1522 0x2c143b1898505c2 0x1e0c0b9817102ce) (w 0xf0422984630ff6 0x25c3fe880d100e 0xac05b8188812f 0xae60ee82aa84db)) (q (w 0x11321e0c96b0701 0x45c155440f8242 0x139e22a8a3e882b 0x174e1f483df0b75) (w 0x171c2fb45f3896a 0xf7e1ef83ce8ce7 0x19ee57c83c312e9 0x8aa466cafb0615)))) (q (q (q (w 0x892352c2290d4a 0x24cc4de497583d2 0xc543818a18937b 0x150c1b8835a8e07) (w 0x25b41bf4a578a96 0x10b4180843094cb 0x10c638a85d4885b 0xdc24c867d0d91)) (q (w 0x17f447684d88bab 0x273425a89048cfb 0xaac05c82a68e2b 0xdf41b1858891db) (w 0x1bec37089210712 0xddc2a34905919e 0x29ae30387ba939b 0x27ba547c46f088d))) (q (q (w 0x181224dc3a10936 0x1a6254dc6071592 0x8ec4ce4aab8cbe 0x2d40c64ac9832e) (w 0x2bb6118819095a3 0xa2a57dc57b044d 0x6241154b038366 0x47c4e94b098316)) (q (w 0x152c52e854093a7 0x29ce53989f494bb 0x13c42e286eb0b15 0x2292375c6070c0a) (w 0x9ec30f4b0b9346 0xba425f89c2961b 0x12fe12383be85d3 0x1522587c61b00f5))))) (q (q (q (q (w 0x2c461a9844906ee 0x13ba589c2030ae9 0x180a014c0270052 0x37c5684b158bae) (w 0x37c06e882e962f 0xf441f084489633 0x2c640b14b1b8d5e 0x187c0ff8570963b)) (q (w 0x2c5c1424b1f85c2 0x26fc3084b178516 0xc2c1e58a8e937f 0x65c0e189d69643) (w 0xa1406f89990332 0x26a44644b23850e 0x2c962a786109193 0x270e02d805d1385))) (q (q (w 0x152a593c4ad0b59 0x1cfa594c54306e2 0x1d2203fc07500fe 0x1c603f87a700e2) (w 0x1d2203fc3150701 0xe542c74b2b8722 0x2a2e1c88a8a965b 0xe44597ca650931)) (q (w 0xd4c23584489663 0x158c2a1446b890e 0xe441bf4b338aee 0x150c58982aa966b) (w 0x25dc3514b139652 0x280a127c315049e 0x248c21c49778afe 0x52c2404a0388aa)))) (q (q (q (w 0x5f440c448185b6 0x1c3484b378eca 0x1b6259cc8a1001a 0x8dc0034b3b889e) (w 0x8dc3a04b3d847a 0x7e40f44b3f847a 0x3400387c49683 0x1c7c1bf4b43903a)) (q (w 0x624112471f8872 0x68c00680070316 0x2d1e2028a3e968b 0x89c112804b1291) (w 0x2d261e18a3e9293 0xaaa5a1c0111685 0x23b44a44b4b823a 0x2d160088b44969b))) (q (q (w 0x7445a6cb4d0555 0x2d3e3d287b1168a 0x1ec4003800d0d01 0x2d4e47b837e96a3) (w 0xe541a48b5593ea 0x1ec40088b5096af 0x187c1f684b896a3 0x27ba5adc62316b3)) (q (w 0x24325aec349107e 0x8ec4a44b5f862a 0x36c1464b618af6 0x171441f861296c7) (w 0x15ec112483f88b6 0x168c1ba857296cb 0xe4c5014b678b3e 0x1af421c4b698692))))))) (q (q (q (q (q (w 0x41c5b446bd8b5a 0x238e47185fa96d7 0x1d9e1c983490ecd 0x1c5a5b6c3350641) (w 0x2d645624b6f8786 0x2d1a562c2c70ace 0x27ac25c4b478786 0x8ac0ea86a493d7)) (q (w 0x2dc622a876696b3 0x17a2564c57b1591 0xe8442d49eb93d6 0x11543cc4b738726) (w 0x2da440b4b7588a6 0x208440987450f0a 0x3e408e811f16ef 0x46408d8b7696f3))) (q (q (w 0x2da44aa4b7781f2 0x1ab406386950f8a 0x3e45bc8b77002a 0x2dde56a858e92ab) (w 0x2cae4848b2b0931 0x1db25bcc22f1411 0x20125bdc8850832 0xea42d14b7d96d2)) (q (w 0x2e061c9862a96ff 0x23925c1c5810c4d 0x11543c24b858742 0xbdc5764b879032) (w 0x20c042801495db 0x288c1ae4083810e 0x153c4754b89889a 0x295e2bf8a5691d7)))) (q (q (q (w 0x2e2e3ca84e71121 0x13b25c6c1210555 0x2df43fe4b8f8afa 0x1d0c3fd87f70f06) (w 0x2b44046816296fb 0x2e4e0eb82aa9723 0x221a5cac53d0d85 0x2dd65ba878d08c6)) (q (w 0x1e5c45b8b690eb5 0x171c3ac4b9790be 0x15e43614b998eba 0xf0c3e34b9b8aee) (w 0x1d449c4b9d88b6 0x2bda5cfc315072a 0x25ac19848e191c2 0xe3c01b84f90702))) (q (q (w 0x15242bb85748663 0x13c0268b1113b6 0xe04194858e871f 0x1904322896b0e0a) (w 0xca61ca8037013e 0x13e61a583450fb5 0x68a320c3770ae1 0x25941bf49db847a)) (q (w 0x2c4618a8b8092cb 0x23ea52bc1df14ad 0x2da444848fb8afe 0x26ba5b4c79510b6) (w 0x190431049af96ea 0xeac18546418c3e 0xac11443a5874a 0x2dd631283ab804a))))) (q (q (q (w 0x2b425d0c1fb16a1 0x2dd6145828516ea 0x8ee11f823b16a1 0x15fc0cb819d169d) (w 0x1eaa5a7c20303fe 0x1ef409185bf107e 0x3e44a480bb0efe 0xabc0fe82c5058e)) (q (w 0x1e9413282a7055a 0x181419d8aa4907f 0xc045534ba38c06 0x2a9e5d185b907d2) (w 0x6ec13883670e5d 0x1844307858903de 0x106c47741ef8b16 0x1eca1b3c291051e))) (q (q (w 0x2dbc3dc472f89ae 0x2e9624385bf0f56 0xed61da82ff076d 0x9f433480510551) (w 0x6cc33343b784f6 0x2ea6279858a974f 0x24de1fa893706f9 0xb8220ac2c90829)) (q (w 0xf0c3d44bab8582 0x2ebe1268baa975b 0x3460688acb16a1 0x25824fdc5ff13f5) (w 0x28725d8c985059a 0x27ec1f3830b0ad6 0x143c28685ff16a2 0x34606887b10f4a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,827042477460455760500823244872),(13,8966176081197418266670),(20,1071983720074961031),(56,86871082655759),(59,31243321878943707634555287773012210295862385197087),(61,1135041812513849533),(63,12322888959833724805134),(65,788217355763310608),(75,1135039062526509102),(88,121508115734677),(99,80273610948686),(104,76473745654669617501814814),(105,1094498417932353582),(135,707150362641645626),(136,3121499),(138,3383643),(149,981886983952629915),(150,125903880405126),(162,8929278060856559296542),(166,16242229475),(178,12987489700029586481232),(182,1441853),(186,8855450587357031080093),(189,8966185102140568354862),(193,196819561537571),(194,1378133375302656018),(196,873790146729820294),(197,873792345753075846),(198,873796743799586950),(199,124804368777350),(200,14905419600110310195234),(201,873791246241448070),(202,873797843311214726),(209,107214464712872),(211,9187505493132019597506),(215,5111756551216299013700069774164103),(219,76473561164708137047490754),(242,837765199746654346),(243,1053937981860438154),(244,1053944578930204810),(245,128654538793098),(247,34714767393885933500583382057903757640672481845282),(285,8892141388779454971934),(292,100949254004974105169363023),(295,279805884750272098667825020966),(300,20771641895413477735266988153133924386),(308,1094477525197996179),(309,1089973376486105234),(310,950366185211486346),(315,130870499888155476302905364),(348,846779546028163211),(361,71939794188743398680789186),(366,213858904293406),(370,12175328513094859710474),(372,245127845437653925773738852358),(373,14564253830),(378,1139544862318100653),(379,14942313105852063088706),(396,12322888955985366491143),(398,9335079443521531822237),(400,13423403142),(401,15436669062),(404,34155069318466083049578510),(408,2454426604289227855520991960768526),(410,1071983720075436198),(422,2028463814962558657141726528421898),(423,13282196222757367775272),(424,1099011914909565140),(427,1013422079767593006),(429,119860459298954),(430,128656552321162),(432,1504253408134668358),(435,170161290326087664951897333753144326504473),(438,3039567),(441,3514715),(455,5111749120251185224542072054341771),(459,480499473734255572127530993747382554083357),(461,13577348635934058946608),(466,8412728724089973784721),(467,9187577552375861838018),(468,8892357587952331268290),(469,1071953480082710663),(474,131956429430928),(475,134702725243019),(479,12550799533),(480,1860030631871299598),(484,194621209362531),(487,119860996235410),(488,133055135768722),(493,11946680467),(494,126034796753829742013726740),(495,119861331779730),(503,5030631862443535406965795980623902),(511,14161428627),(513,15772475614),(519,8191340772507713495199),(522,1139531114798727325),(527,13208337187768711700559),(532,8855234388183685062800),(534,136354476007576),(535,16308756627),(536,511805285337479959051515661745160391819330),(552,36574175471427834488602680),(556,264950301641537240492568870991),(558,13872496541112807530521),(564,12765709898993713258522),(565,1058469622188712090),(567,9335079443522806939842),(568,797233351916126238),(570,102816283967645),(571,783689563188650030),(572,1540347081171599447),(573,16617195862012035674647215093927985158),(575,783679667449479193),(576,98417968562207),(589,309519165923789313520106438673),(599,194620672491619),(600,194621209395299),(601,1058442130840871051),(603,11946827945),(604,1117027414004367540),(605,133056612294850),(607,16174768301),(627,3579078226249758515226),(634,1135041812513890484),(635,170157800514327138535910292746713447022621),(636,2028466291749516073564784185065478),(639,11342651527),(642,1085498367919579305),(650,3579082729849721864214),(651,1117024664621465768),(652,1080992019110232232),(653,1117020816129196200),(654,1117024664621220008),(661,133602608963667),(666,8781695141208057766023),(669,851278747542053002),(686,2941263),(696,1080994218401956012),(697,1135037413930401964),(698,1135039063399170220),(718,76171219038350535755956428),(729,133605830336595),(732,1135041812513849524),(742,108207863961089858591326311),(745,133605831155925),(746,257520847869472037016447426577),(756,1135043461982863540),(757,1135043461982617780),(758,1026940026280878283),(759,134706416476306),(761,1094503917571219669),(788,14351864145614343323654),(789,3579064711052628901902),(790,14315123789751604543522),(791,14942159955973048975366),(792,1094501165839007912),(793,15089887040847405711394),(794,37783396497491139636985912),(795,3481969),(796,209470991638620),(797,3547451),(798,1860050425496748114),(799,3350797),(800,9335151511563211866284),(801,3481873),(802,3514641),(803,3547409),(806,3547417),(807,3416349),(808,3547421),(809,3023135),(811,14020088509750529400861),(813,3547423),(814,14499591230488700059682),(815,14647165183078376472610),(816,12765561280206010277917),(817,129359342613637189834522644),(818,247605539200129040543450939422),(819,8228094636420488282251),(820,134702725243050),(821,3547439),(823,1004398385086283822),(824,11326598117525976858630),(825,13872514559911175979096),(826,129661131472797063147208712),(828,999886538786586647),(829,34760011924706101771681818),(830,36573843430029008950460454),(831,3187043),(832,711649014735487006),(833,14647165200672710262850),(834,8523382146040390180910),(835,9298280542513307263156),(836,15973753051),(837,15052993570294320398402),(839,1035908187906162790),(840,1089951383434608754),(841,1080944184179867760),(842,702641815480746012),(843,2150183031385254387290908018622474),(845,1116972981198831736),(846,123709353738286),(847,1085489567664750638),(850,71939720181062681064751242),(851,131406874820783),(853,711653963477475462),(854,1053922586415644778),(855,8191340772507713495179),(857,136904701575337),(859,1728659),(860,1860035030454681622),(861,12765709898993713274909),(862,287236849347498364010905354266),(863,1053937981860438159),(864,136905574031573),(865,15705358563),(870,16712106073),(871,136355885244595),(873,73148793799839022436278411),(876,139104060407995),(877,3121511),(878,97867877499015),(879,810743601982406702),(882,2434149150677748508063339809095720),(883,13318999609771288756258),(884,3383659),(885,75263601827462591728287792),(887,3481963),(888,37783212016548399215509552),(889,74959267578856266007511130),(892,16175128798),(896,202866405605456),(897,284757342233196325944452268046),(900,1697914241036337190),(901,3416435),(902,3449203),(906,623995230898882388571541045450),(907,4612208486017445355549),(910,1458311),(911,27808651518889292021841934),(915,8191345281055344246923),(916,1080992019110232241),(918,134706483585174),(919,108207347069409139836108830),(924,1035927432044331142),(928,68915929865480813025755282),(931,8966171564951662182538),(944,684627416971264024),(947,32342344757422828875292686),(960,8633923006042501169326),(963,539798683541831705747122258066),(974,9297942706013082640430),(992,1053958323832209555),(994,837749804301860922),(995,27808651554922487624187926),(997,8265123215508995563547),(999,98967590600790),(1001,981864992377716826),(1003,1008886590141939808),(1005,2028466291749516060052333485178886),(1007,133605831188693),(1008,133605831123122),(1010,1040453571391127598),(1011,15973753049),(1013,1139514621251878958),(1015,1135006073687965820),(1047,80273610948694),(1049,1134987379708313724),(1055,4929214849669794960655950933475358),(1056,4612172457219889520669),(1059,3529438887284909640476355580870681),(1061,139104060383445),(1076,14315123807345938333762),(1122,8264925050529462878257),(1123,13429788191944845393964),(1124,4888650045576278222003587914416304),(1125,196819561537603),(1126,4908907692751887070097087114313922),(1127,3383655),(1128,9150621011627119288416),(1129,2941215),(1130,103366643826715),(1131,3449209),(1132,123706735443992),(1133,3088753),(1134,1697919188905623600),(1135,1094503917638443206),(1136,34760196396652087829258262),(1137,4464634536726975152184),(1138,36574175471427284195803161),(1139,13872496542763753201752),(1140,3529394313283061414276745283158033),(1141,309519165923820832119824400454),(1142,103366643761299),(1143,20771479616325677961960456857401491490),(1144,8855473062466563088465),(1145,3481959),(1146,783713756471443502),(1147,3023183),(1148,2515288693821595292415957181939756),(1149,1058448728514674830),(1150,16308986006),(1151,11745280135),(1152,11745304711),(1153,133603280773290),(1154,13245271208861257801798),(1155,130857723322563),(1156,1585329197751664657),(1157,95668182302736),(1158,34156139369264188121284678),(1159,71939794188715908004135051),(1160,103914385932346),(1161,4612172460519363936285),(1162,209463475404880),(1163,76168193357941247314985006),(1164,3121523),(1165,851267201528725534),(1166,3514721),(1167,3481935),(1168,3514703),(1169,190771777732688),(1170,2028448957264014187371642338213922),(1171,9335079445721964413122),(1172,1071983716719780010),(1173,122060556427459),(1174,16980418780),(1175,3449175),(1176,8080457618041523453998),(1177,3383639),(1178,1540145),(1179,26599578134329822517215302),(1180,26599578125322072902254606),(1181,8781442908839042203787),(1182,2892119),(1183,3416445),(1184,1121529912374952103),(1185,1040456870933176495),(1186,1135006074023149614),(1187,16980418748),(1188,71938244396500788295458962),(1189,139104933011672),(1190,12550815917),(1191,103366643826827),(1192,67706745750898610778406958),(1193,716150965162065966),(1194,579403998942969938275937820730),(1195,8781708627814328426662),(1196,8191142586083341156491),(1197,8191196638075298168971),(1198,8781713157803979792559),(1199,111225787599529900205940815),(1200,16174776495),(1201,1139547611231699122),(1202,1715915443795476494),(1203,1094504467595583658),(1204,1544798451580813394),(1205,3383631),(1206,2892111),(1207,284758853980834210783664201807),(1208,3416411),(1209,27808651550416138681237526),(1210,589330187723269991831885365386),(1211,1058442130840731787),(1212,1292577078822649870),(1213,1544791853705510950),(1214,31435871735624143372337174),(1215,127558852591791),(1216,12685058214),(1217,1076485667952140463),(1218,12483674270),(1219,114852565094406983399596124),(1220,1071983716652630158),(1221,8929260079443331440723),(1222,130857387450534),(1223,13208413754460270542886),(1224,16309330130),(1225,103375480398452784789372942),(1226,783706608773414958),(1227,8781492448984833310859),(1228,1035923583082487942),(1229,8892402614600339890343),(1230,614091106047893552814687125672),(1231,130853629141134),(1232,12550840490),(1233,2040037),(1234,12550586515),(1235,12550611091),(1236,1085498366644265136),(1237,981901281160954059),(1238,1116988371609788462),(1239,1135030266030686301),(1240,29319845686895725909368849),(1241,1135039063399211180),(1242,999919524134936651),(1243,67707926414583520707149968),(1244,3383667),(1245,3039601),(1246,1544801199621603384),(1247,1697925786780926012),(1248,2028448957264014187361744988487686),(1249,16616688715103144019930474951534026758),(1250,9298275992726473170974),(1251,1860050425496748082),(1252,1630414672786972770),(1253,1085498367919333552),(1254,8781708646507972477098),(1255,1094504467595583690),(1256,1071952929991278727),(1257,8265127720761850642528),(1258,139104530219189),(1259,9297996781648163995804),(1260,14020088509751603503133),(1261,878300895263449260),(1262,13872496541113814548536),(1263,136905506881717),(1264,1139531664621740211),(1265,1071960626908471438),(1266,139104597278907),(1267,8296332496021207130562548075782162),(1268,139100771664026),(1269,9150688575525389566132),(1270,122060489121946),(1271,14020088508102268911676),(1272,102816283836459),(1273,13208413754460270772294),(1274,13577366650333239574576),(1275,3449191),(1276,8302034752697662062794),(1278,12765709902292852490266),(1279,6973661989615506342030),(1280,136903694622889),(1281,3579078221851175133210),(1282,10403102867),(1283,3122240455364105195389349438561857214248787978),(1284,4169450602750334599185),(1285,8892402629447102718157),(1286,827043686533867342118183862342),(1287,133603213525146),(1288,4612208489316382900253),(1289,102815948423322),(1290,8670960626972128403595),(1291,981870486445580315),(1292,103367400792108542938767439),(1293,3023201),(1295,1094503914617913483),(1296,846779545692643467),(1297,999919527894032538),(1298,133605831098555),(1299,12147933331),(1300,1058449279075721355),(1301,84629271881429188815798289),(1302,8929224051753676865738),(1303,1139544860908822701),(1304,70730351792736862400512194),(1305,1090000317541212365),(1306,1085498367919587497),(1307,1508759207657799760),(1308,13356005721448725102666),(1309,139100905914526),(1310,3579064714900986707990),(1311,3579082731499056414746),(1312,134156727894203),(1313,13577312604388663763017),(1314,3579064711052628934726),(1315,1630343),(1316,134156727894197),(1317,940907879848905379600898433116),(1318,11946647699),(1319,8892402627248079052966),(1320,1085498367583994025),(1321,209463475404888),(1322,1585333595798208537),(1323,8670987648018593210506),(1324,12618036865563303206934),(1325,136905574064351),(1326,71939757254709658328088714),(1327,1013396787711590534),(1328,623994324130717185556325417147),(1329,1035925232752582790),(1330,1589814654229102606),(1331,1013407783297630342),(1332,129205167038618),(1333,1044953871409938462),(1334,3514711),(1335,9298244509318174679241),(1336,70730351792736861997449354),(1337,309519165923789313520106602544),(1338,16308986022),(1339,1121527164602957993),(1340,1080987619654467784),(1341,1585335794821365789),(1342,16174776489),(1343,37783212016548400826384464),(1344,16712007769),(1345,972861642084778119),(1346,1585329197751697487),(1347,13356023943),(1348,15101018286),(1349,4169450606599229603919),(1350,15973703839),(1351,626466576841461225469494444186),(1352,133602676687006),(1353,126455783997608),(1354,16175161566),(1355,4612172460518827057181),(1356,783682965313478702),(1357,623997044361407791259610415304),(1358,8781695141208057774274),(1359,1139547611231781084),(1360,226505905635408),(1361,108205280786371605051064358),(1362,8855486620552901755047),(1363,623997044361407791260415459495),(1364,136905372786904),(1365,12212194965348715659298),(1366,123706735443984),(1367,9187505488733100589209),(1368,14020647011082119643196),(1369,6420115518126182506542),(1370,1878135743177392220),(1371,9298280542513307222196),(1372,76171477315282266889027794),(1373,29319845722928921377816598),(1374,136904701575369),(1375,4464634540575601393744),(1376,9298280542512233480372),(1377,139104932921525),(1378,76473708765686170228523181),(1379,133056947904739),(1380,74962293209726508034547885),(1381,139104932790453),(1382,1062978719843696715),(1383,14564253847),(1384,873796744135131270),(1385,1080992568866226350),(1386,202866405638224),(1387,1067475172176052429),(1388,133603280773274),(1389,9187564044322335940742),(1390,1139544861915447469),(1391,1585329197751697425),(1392,1359923),(1393,1666423129377759330),(1394,1589832798117167152),(1395,14020088512500852293692),(1396,1715937986267119704),(1397,1585333595798167632),(1398,153824246902122092289668271055942659096593),(1399,3039575),(1400,1080994218402029740),(1401,1589832797848731696),(1402,4169432588351825117201),(1403,12618090910408166268950),(1404,12618090910408166268998),(1405,1085464278964977806),(1406,41377130276498258431201094587790213314),(1407,1139507474426298414),(1408,1089973376485867666),(1409,15503581334),(1410,12685000861),(1411,1008925627301560472),(1412,71938244391981243870298246),(1413,1876088),(1414,1139540460714762419),(1415,1103514964445528253),(1416,31133418919791602167848974),(1417,623994324130717185555184304282),(1418,139104933011688),(1419,106663769268362),(1420,87421308977238),(1421,599230082477696399194557923467),(1422,8191070525739718754390),(1423,9335151511563211997372),(1424,5132051337499928370875327552438426),(1425,76170812975762943304261788),(1426,14020088509751939129404),(1427,13651113095330943262770),(1428,1071985919098724522),(1429,1585346241255710808),(1430,13577312602188029493265),(1431,3579064711052628934670),(1432,4169401058206027431950),(1433,1085496717980573866),(1434,12322934001327489499150),(1435,102261024309272),(1436,8929034874177625145458),(1437,139104060137565),(1438,1026919682966675591),(1439,68915929865480813361356946),(1440,1053946229137170570),(1441,8412553066109837049914),(1442,71939498793112749145948328),(1443,36574249231379233229168666),(1444,34760196396652087829258266),(1445,846779545692659851),(1446,71938244450550581296488618),(1447,71637525624150771287441438),(1448,810742502202261534),(1449,1661872248267030542),(1450,309519165923712745178675937294),(1451,309519165923762284772831928334),(1452,71937949244090909535092874),(1453,9335169527061367193780),(1454,309519165923766794971609792538),(1455,279807093713012229090033926223),(1456,72844938756707061037490322),(1457,97867676196999),(1458,1085464278964977830),(1459,76171219038350535755694252),(1460,594278924458769564170987978769),(1461,32342344752912630836076561),(1462,8781690634857839116422),(1463,37783212025546253091168285),(1464,32342344752912628822712334),(1465,131947905556497),(1466,8228121651970938552458),(1467,4169432588352093814832),(1468,4169450602750334590993),(1469,9150566928848098377817),(1470,579423646275020516130671673370),(1471,596759038582136557562832109744),(1472,3579064710502268674062),(1473,15503966383),(1474,36574175471427282584936465),(1475,8264979100320718872634),(1476,8634076146023963771018),(1477,594278924458769555374694088730),(1478,986391685037899935),(1479,1058473471284658342),(1480,4503175306851764172512269949812870),(1481,846779545893945483),(1482,131407076417707),(1483,614088987402028807477615353882),(1484,9298248963432396005392),(1485,16175194339),(1486,309519769796362775326603034646),(1487,279805581965369832402776670225),(1488,8744567432890773913630),(1489,9187577558973267345575),(1490,2720997205407454997160182642071078956572065821),(1491,8523400168137360269451),(1492,13577348635934797389872),(1493,16980074672),(1494,711631969150722078),(1495,139104395681961),(1496,1139543209359614110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314592,get4 s1314592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181a286c3490871 0x235433d49fb883a 0x16e403d83fd04f6 0xc5430489fb0c0e) (w 0x23563d387b30f72 0x29e24fdc3a91535 0x27ec18282d30aee 0x1e9446a83390bfe)) (q (w 0x53421986090f62 0x1ee41e184590f6a 0xe1422d87a70f66 0x116438b87a088b3) (w 0x1ee42e287a90786 0xce428c81971366 0x153c48644598c12 0x189416987b5028a))) (q (q (w 0x65c3bf89b302ea 0xe143db851908b2 0x1ef420e83050866 0x13c42ec814d0bc6) (w 0xc043d287a9062a 0x13520bac7b30f4e 0x1ed40a282490aba 0x7543cf4459862a)) (q (w 0x164c0388b510a8a 0x5d41d7850f0b2e 0x15fc2a041758bce 0xc2c03883750f3e) (w 0xe041a18175074a 0xe143d887a506fa 0x5d60a687a70672 0xfec12a80c90511)))) (q (q (q (w 0x13640d283c30b5e 0x1a8c385892f13ee 0x5d422c42898d42 0x1ee43d483150512) (w 0x1ecc27885c5070a 0x6b45a841758f4e 0x80c0a4877e8513 0x15342ba8841040a)) (q (w 0x99c34042058f7a 0x99c5238680874b 0x141e7445980aa 0xc2c1a9855d8642) (w 0xb4c1e6868086a7 0x1f841a982ff063e 0x14e402a84590b86 0x12d42be87b10f4a))) (q (q (w 0xf341ac868085a7 0x159c14444599356 0x16ec2e18ab904f6 0xc0418f833508b2) (w 0xb4c59485430f62 0xc822c9c4b50afa 0x2ccc28e4597800a 0x1a040d78a9d032e)) (q (w 0x16ec2f085dd0b2e 0xc2c2a183590796 0x15f41698b290b26 0x165e25a87a50f62) (w 0x165c1ad80030641 0x15f41698b290b26 0x159455c42d3896a 0x157625a830b0aba))))) (q (q (q (q (w 0x273c0fd825f035d 0x1f84182857d0a96 0xe242184593896a 0x18dc38c8589071a) (w 0x10341fa86b51266 0xee41f280f70ebe 0x157c2ee87b70b76 0xf4c2f985930c12)) (q (w 0x13c4011802d0aba 0x1e943d48a9d0642 0x169c3d787a30f62 0x1e9c18684b50afa) (w 0xb4c4e7854d0f76 0x17842ee81ae81ef 0x6be18283cb0b76 0x1a6420084090d05))) (q (q (w 0x25ac4998a0d07ea 0x1cfc1ca85890df6 0x2ae40e483b9014a 0xdd42b287b70a3a) (w 0xc2c1af8a0b06f2 0x13c40148023035e 0x1e943d48a9d0642 0x147c3d787a30f62)) (q (w 0x15343dd87a7061a 0xb4c2a589cf03f6 0x3dc21984b50afa 0x7840f189848047) (w 0x15f4169854b01ef 0x185c22541af896a 0x16ec2e18ab90172 0x177c1444375879a)))) (q (q (q (w 0x15f42a589cf03f6 0x9b41434389896a 0xd441c48ab9017a 0xcd40d7868106ea) (w 0x273c0118301063e 0x15f43d887a505a6 0x1acc5a84023896a 0x11644e7854b03f6)) (q (w 0x15f417f8333063e 0x8c2ed85d9096a 0x273c2848ba0835f 0xc2c1a98a9d1652) (w 0x15f43d887a5035e 0x8c2ed85d9096a 0x13a401783a4835f 0x138c543832085a7))) (q (q (w 0x12d42e1857d05a6 0xb4c18f83a485a7 0x6be25a81af0b86 0xd6a169c4b51491) (w 0x29741a98441060a 0x16ec2be8b590806 0xb4c5a88265096a 0xa40178a9d0a12)) (q (w 0x16f405e8681063e 0x1ec43d281af0b76 0xa601184b50afa 0xf7c30085070641) (w 0xd6400580030b76 0xa40ed857d0a96 0x2af2017c4b50046 0xbc2ec830b0666)))))) (q (q (q (q (q (w 0x29dc5a881db1652 0xa43d887a504be 0x8e25a857d0046 0x15f42a58b2908b1) (w 0x1f842e180290006 0xa407b84b50046 0x1584281830a8047 0x147417f87148053)) (q (w 0x1f842ed85df0052 0x273c5a8825f0b7a 0x1ec43d2805503b6 0x12d42be84ef038e) (w 0x1cb2017c02311be 0x15f401184ef04da 0x3de3d2802f096a 0x2f40d7c1b50d01))) (q (q (w 0x76c07b85bc83b7 0x12d42be84ef005e 0x99c0d740f78046 0x113c31141af89de) (w 0x6bc07b85c283b7 0x8c25a857d005e 0x159c4ea8b50805f 0x8c46f84ef038e)) (q (w 0x15f425a802f0a86 0x16f40d98a9081ef 0x71c28e83010bd6 0x67401188df09de) (w 0x150c07b8b290aea 0xb4e2be84b5005e 0x1e840d780530409 0xf2c1f287ab04ca)))) (q (q (q (w 0x17643ef87e10b76 0x1e9416985070616 0x150c01188df0f62 0xbc2a583431652) (w 0x3de07b84b50afa 0xa45a8825f0fc1 0x1ec43d280f71666 0x8c46f84ef038e)) (q (w 0x15f425a802f0a86 0xa61ca87a68047 0x2840bf802f8e7e 0x3de01a81350c8e) (w 0x2820d7c1bf0b15 0x3bc32586430052 0xd407b8707035e 0x4d4099860d0f6e))) (q (q (w 0x1914382858c806b 0x1a2c1cf80370142 0x5f43af80350c66 0x119409a82b7056a) (w 0x1ebc3d1879b08ce 0xd630683fd0f6e 0xde1fe840514d5 0x3de23189150c25)) (q (w 0x25ca0d7c1890509 0x26b43fe42058786 0x209c206876485a7 0xd4e2bd8626863f) (w 0x1eec1bac40d0f51 0x222c2028b0a8713 0x1014206876e871b 0x1dec2038894874b))))) (q (q (q (q (w 0x10643b543cb874a 0xf2c43983cd90ca 0x16dc05e826a87a7 0x166c57d40bd84f6) (w 0xeca1efc3390a32 0x6221d9c301060a 0x4ba1f2c11b023e 0x5541138051140a)) (q (w 0xb82097c16702ae 0x4be097812b0282 0x11541d089230cc1 0x189a200c797112a) (w 0x114c56a440982b2 0x179427887bd0b1e 0xe843dd86050c0e 0x1edc0bb87ad0832))) (q (q (w 0x10243af812b16a2 0x90c11e822d07fa 0xa5416c812f046e 0x904204873e8863) (w 0xb6414a812f0862 0x10c65cb8894825f 0x10c2220c39506f9 0x225a218c3cb079a)) (q (w 0x223c448885316ba 0x184c1a488b888b3 0x1b1c08a893f0872 0x213a271ca850d8a) (w 0x22d2281c769080e 0x140c271875716d2 0xabc16889af08b2 0x9ec17c82e10e82)))) (q (q (q (w 0x2a940d4821b0172 0x181c14582870b8a 0x55421889a30c0a 0xff40b3816b02de) (w 0x16042bd857f01f2 0x138e13d82848863 0x8f411b821b16a2 0x10643dd860505c2)) (q (w 0x4ac0bb81410f5a 0xff409784310ebe 0x218a095c2d9052a 0x1db40b78877080e) (w 0x4ae16c812b0f56 0x46c08f88ff105d 0x4be20387a902aa 0x46c08f88ff0ec1))) (q (q (w 0x274a0a0c75f02aa 0x4bc3d6815511fe 0x153c53f412f8282 0x1e9c3da844f072a) (w 0x15fc22287b70f7a 0x1440298b610bae 0x1a043a0826b0c4e 0x6c405c827b017a)) (q (w 0x1e9414582870352 0x49a0a0c5c50f62 0x50405980e10006 0x1eec302860709e2) (w 0x1d7c1fe87a9081a 0x10c62c089888283 0x15760d4823d0445 0x1cfa2c9c21b0c4d))))))) (q (q (q (q (q (q (w 0x5fc0bb84870282 0xa54095812f02de 0x2464308412b85b2 0xb641c4875e825f) (w 0x189c10d82e08283 0x166e0d880e08b2f 0xa1c14285b7816e 0xc543d345dd817a)) (q (w 0x11022f3c4d90bc3 0x1e9c3db8343062a 0x2484313857b089a 0x6cc3d985e70dc2) (w 0xd72220c2d9034a 0x113451180030afe 0xa1405a80e10c4e 0x1ea42ee84410516))) (q (q (w 0xa540bf84870e7e 0x181c278860505b2 0x110620387a886bb 0x5041ae85e78f5a) (w 0x4ac16c83fd0ebe 0xd7636d84d68283 0x17ce44784070ee9 0x18363bc84071125)) (q (w 0x224418a839511d5 0x1d3c446889710a6 0x1dcc12787768c87 0x17cc32184070a06) (w 0x17ce2a78a96849f 0x21b443a886f16e6 0x93c432878b0e96 0xb4410080570686)))) (q (q (q (w 0x37413e8189001a 0x87c4f6816305c2 0x15fc2bd82210436 0x6a40d981b10c4e) (w 0x122c0b58167034a 0x268c30384f10c0a 0x5bc1fe812b07a6 0x1764242424f8282)) (q (w 0x9ac2238a230bae 0xa1406e827b017a 0x122c0b3824f0516 0xa5409583d30c0a) (w 0x5061fe814102de 0x58c14582210c4d 0xb7c4ff82d4849f 0x8dc0d18b3e8c87))) (q (q (w 0x175c32182e1047a 0x1916140827b04d6 0x278c2bf86c30b85 0x176411b83cf05c2) (w 0x278c5a2464b9282 0x2a9c121857b12c2 0xc5410246999346 0x101c281876d0ee6)) (q (w 0x1e3c5b78896840b 0x26bc306820510ee 0x285c5b98a02840b 0x218c432878b0e96) (w 0x19c02b8343040a 0x84c17c82ff0312 0x9f44b082e1154a 0x3242e28699033a))))) (q (q (q (q (w 0x192c06f86070352 0x268c32282850366 0x3740ad829502ce 0xf4c302816b049e) (w 0xff40a0816f0256 0xb440068188840b 0x86c55282e105f2 0x8142f286270af6)) (q (w 0x191414281a90366 0x93c06e80df02b6 0x18144d18167052a 0x5bc09583d30c0e) (w 0xb44170412b87fa 0x9ac0088205846e 0xb82127c27b0bae 0x250411b850393c6))) (q (q (w 0x6cc13d824f0d32 0x5744cf828b050e 0x1814095862502be 0xff40b783d31346) (w 0xe845bb412b852a 0x8b4120860d8e7e 0x192e4b082e10f6e 0x1d7a36dc04d0449)) (q (w 0x2d743db45e78bce 0x15fc2bd87a70f6a 0x23bc19383808e17 0x2cb453f8233012a) (w 0x2aac1724327872a 0x29fc2c7854f0466 0x1a5c2a786ea85cb 0xc9c172832d0136)))) (q (q (q (w 0x18dc395896b07fa 0x5d204dc6130e66 0x80c2d083a90bb2 0x2584280827d05aa) (w 0x1c2c04d87b70486 0x16c02e80c107b2 0x4ec330843900be 0x1cac3288115027a)) (q (w 0x116c15986130e6e 0x1ec43d282950c12 0x41c3d787a30f36 0x13c42e282d90efe) (w 0x344168896080bf 0xa1405a826a8137 0x8145a840d18516 0x175c2f280d10352))) (q (q (w 0x1814303805f0f7a 0x5dc3d5875f07fa 0x5042f3817f0e7e 0x17e09582d9052a) (w 0x50606881a916a1 0x189a172c5930509 0x17c1c443278afe 0x17e16c812b0ebe)) (q (w 0x1ff2095c40d0ff1 0x26143b1816f08fe 0x17e16b829500be 0x10143d4432d82d2) (w 0x16821ecc7bb0713 0x118c10186130c72 0xabc13e87bd05aa 0x90c2bd89610136)))))) (q (q (q (q (q (w 0x1ef223fc5c50efe 0x9f45a8820501ee 0x1ef207bc5c5055e 0x8dc2318b510bca) (w 0x179e07b82e10c96 0x50417085d705a9 0x179c0cc8197047a 0x181423f87b70742)) (q (w 0x101401b87bb09e2 0x5c439f877f0f52 0xff40be87ad02f2 0xcb44c282d900be) (w 0xe8453d405f852a 0x5e40b8873f0efe 0xb3c1658b50865b 0x179e0f0890e88ff))) (q (q (w 0x192325c6db0451 0x91c5a8406586f2 0xebc0384697849a 0x180c1f488c8875f) (w 0x16c236dc60716ce 0x1bae1e18af715de 0x1c560e481c70451 0x265a38bc0dd1349)) (q (w 0x984154472d810a 0x47415c42618232 0xb8410982aa8edb 0x1dde52b89548eeb) (w 0x1dd4090810d02d6 0x9843b687d7031e 0x4360b782950576 0x98614a81210eed)))) (q (q (q (w 0x68a3bbc3151479 0x216a3bcc1890352 0x216443087490936 0x21d424d886e8f4b) (w 0xf4a24dc86d0e96 0x1de2464c3fd0c0e 0x5ac1308775057a 0x5bc3eb810d02ce)) (q (w 0x1cb2086c717031e 0x1db40b182df0c4a 0x1802086c10d023a 0x133418484c90856) (w 0x111c4d742618606 0xc3c3724601889e 0x12ea372c4c105c6 0xbc435344bb85e2))) (q (q (w 0x9b6177826c8d4f 0x2a9238bc3ed161d 0x15fc4ae472d8992 0xe961d283cc8edb) (w 0x1d021e6c5790a09 0x131c36945058022 0x61e0c382e88da7 0x179a174c19d1589)) (q (w 0x24ac51845e78afe 0x1dd64c88ab88e83 0x1b923bcc9a31745 0x130c47746e5862a) (w 0x966261825891ab 0xe3a1cec39d0ba9 0xc44198438f8096 0x175624388cc8663))))) (q (q (q (q (w 0x242466c41d15f9 0xd6a047c08f0006 0x2462a0854300aa 0x2b22282c1a30a09) (w 0x105c1ce48eb833e 0xcc620d8330873b 0xcb2466c4871199 0x7ec2b8432d82d2)) (q (w 0xe4c03a838091df 0x11433848ff862a 0x2a4067826f030a 0x16c42d58437086a) (w 0x2a625683c315ee 0x61616082bb0bd5 0x16f2137c81d1685 0x49a2f5c7e10bd6))) (q (q (w 0x88a093c003000a 0xc5c1c046719682 0x1a433c490d80de 0x10e233ccb81147a) (w 0x14d419044f989f2 0x2d1229ac8df096a 0x7cc49248df84fa 0x4e409b845f08c2)) (q (w 0x2d2209bc101017e 0x1b7a09cc05f020e 0x16842648203168a 0xe4c3fb44618b46) (w 0x24563a187fd121f 0x5bc48a49238af6 0x25d248ac2d702d6 0x25764cf81a9010a)))) (q (q (q (w 0x2d144b9c2cd05c1 0x25762b6855f12ba 0x25d643083930eb9 0x262639e83930f11) (w 0x26244c8c2b31225 0x7a24cbc05f12ea 0x10ac30249a583f6 0x15cc17f83050a36)) (q (w 0x26fc2fb49ab83f6 0x7841ed87d6935b 0xb8413e82791356 0x6cc0d881fb168a) (w 0x132411482270e2a 0x1c560af862687b7 0x24544ae899707b6 0x168c2d084c90a9a))) (q (q (w 0x5ac0b781671246 0xe1416b829502d2 0x245602f899087b7 0x248e112864b1349) (w 0x189a4aec47f05c1 0x2646340801316ea 0x5cc39f83930f4d 0x16842a689150efe)) (q (w 0xe1414a89850af6 0x265e16c83db0f7a 0x2696170898105a9 0x1ea43dc89c51749) (w 0x14dc54a85bd07fe 0x4c1d3808b044e 0x15843de877f0d02 0xb8416a827904fa)))))))) (q (q (q (q (q (q (q (w 0x158c3d889a50362 0xa544c2857b0b42 0x38414349ab85b2 0x26940d889ab0016) (w 0x158c17082d504f2 0xa544c2857b0b42 0x26ae17f85728ac7 0x26ce14a83531309)) (q (w 0x1eac3d383491081 0x1ed44d982d9090e 0x5fc0bb877f0ac6 0x1ef44cb87ad02fa) (w 0x15ec2d0854d05b2 0xe1414a83db130a 0x248c0d48b449083 0x21042b6855f1762))) (q (q (w 0x26143d8857b0b42 0xe1416c829507b6 0x210606e8a2687b7 0x286426d86d70961) (w 0x25ac49988cf13ce 0x265e2488abb0d8a 0x26ce24583e502c5 0x272c3028b070761)) (q (w 0x189a4e5c99d0b42 0x27ee2bd89d582ba 0x1d4c3c98b6b10f9 0xa1a4ffc8ab111a) (w 0x282e5a282e104f2 0xc1c26483b10b45 0x5bc0b58a0b0606 0x267c11381d313f6)))) (q (q (q (w 0x132c04849fb8af6 0x282c2638a0d860e 0x15ec2814a1d83d2 0x122c0ae8a1c8a07) (w 0x1a3c3bb87d6943b 0x2c7406480dd02de 0x27ec2818a1d02c6 0x89c4cf81b30362)) (q (w 0x17c14a857b0452 0xc9400d49fb87b6 0xd2c1dc87db1012 0x28fc09c890d068a) (w 0x25ac08a8b7d0872 0x1e0c362810708aa 0x59c24c87fb0e86 0x58c3fe848b02d6))) (q (q (w 0x1ffc3df805f02de 0x13e200dc2d70ff2 0x270227cc10708aa 0xc5434f43c7878e) (w 0x5bc3a187fd0cf2 0x1fe400d815d02d6 0xf6c02f82d713f6 0x24542a689ca8d3f)) (q (w 0x59c43088530f12 0x9f40b4816b02de 0x6cc5a282e1059a 0x15ec114899f0a06) (w 0xb5c34f87f710aa 0x15ec50e8a948d3f 0x140c14a805103d2 0x1a7c2bd8227133e))))) (q (q (q (q (w 0x2a5c57f880c9397 0x291426d81ab0a42 0x20145be83151262 0x3e42bc85771006) (w 0x233c0b587830fee 0xf6c02f84990d8a 0x24c60d282d70ffa 0xa2a05cc0b904d5)) (q (w 0x1fe40aa84091262 0x272c0b3816f05ae 0x144cc44098d3e 0x132c2cf469f84d6) (w 0xc5445949318992 0x56c14549cb90c2 0x287638a840893f7 0x1d0c3fe8a991701))) (q (q (w 0x1a402f816b02de 0x1fdc2bc88030812 0x102616b8a1d0af6 0x80c0fc892911d5) (w 0x6a44ce49298af6 0x8a250ec57b0366 0xa2a518c64b0116 0x28c5188a47804a)) (q (w 0x1ec42d08a1d0452 0x291c4c84a318af6 0x15ec4c8c2290c96 0xa5416c8409130a) (w 0x295e25086269493 0x158c28dc9ab0a35 0x5fc0be81b30b46 0x2ec43de8a970f5a)))) (q (q (q (w 0x28c42a687b1168a 0x29240d4895d0efe 0x26142bd82e11252 0xb6420483db052a) (w 0x1ef454b87ad14ae 0x25745a2877f1762 0x28c42a68a490352 0x1ec41ed82e11252)) (q (w 0x10244c2857b05b2 0x15ec52b4563852a 0xa5420489851253 0x5142f685449357) (w 0x13c430284d70842 0x167c3d9814d01ee 0x6cc051877f0302 0xb3c10181f9034a))) (q (q (w 0x50406881970a06 0xa544c2857b0f62 0x126436288cf05c2 0xb6420489ab0f5a) (w 0x3de2b183db00be 0x1e9c0a0c3150f51 0x6943d9854589b2 0x180c14284f10a02)) (q (w 0x233c07b827d04f2 0x26ac3d684990d8a 0x102416c83db00be 0x1eb207bc56305c2) (w 0x245430285ed8fce 0x11843de877f04fa 0x143c04d854d12ba 0xb5c16c85a30b42)))))) (q (q (q (q (q (w 0xa5420489850af6 0x151204dc56305c2 0x1ecc0fc8225034a 0x13c4287850116a2) (w 0x126436288cf0af6 0xb8404d89290f5a 0xb642048295130a 0x15162b183db00be)) (q (w 0x17142eb86110f79 0x1f9e2cf86030a9a 0x9f413c85cd0509 0x13c428085450f66) (w 0x1b1c467893f0fce 0x24a43d684990d8a 0xb84157809b01ee 0x10244c2857b0ac6))) (q (q (w 0x17c16c829507b6 0x116c5ae87b48137 0x22c3d585e7020e 0x26140bf84870f4e) (w 0xb6404d87b7052a 0x28443d681b10c4e 0x17140d4847f0efe 0x26144c881b30ef2)) (q (w 0xb84157809b052a 0x278c10182d900be 0x175c3de827d05aa 0x6cc0d4877908fe) (w 0xa544c282e11322 0x1f5a07bc09b05b2 0x21c04289171422 0x10bc0b7809713c6)))) (q (q (q (w 0xb5c14a813105aa 0xabc07b809b00be 0xf6e13e85d70b8a 0x278c04380850d29) (w 0x5bc0b3809705aa 0x175c13e83db085e 0x3dc04d82d7052a 0x102649f89ee87b7)) (q (w 0x8a22a2c1b30ef1 0xa2a2b1c54513f6 0x1fac0e3862702ba 0x180c0b78563012e) (w 0x3dc04d82d707b6 0xc5433c40f785c2 0xa1c13d80b887b7 0x267c00840b982c6))) (q (q (w 0x2c13c853b03f2 0x1fdc1ca801a8a77 0x89c40387430ac7 0xa1c13c826b0a76) (w 0xa540b5815902ba 0x237a113c09b05ae 0x26442a2899f13c6 0x26c16c8295130a)) (q (w 0x14ee2f88b0b05c2 0x3dc29d82270c4d 0x89e2f88b0b05c2 0x261229dc1ad0ef1) (w 0x2d422e6c2950e2a 0x6a413e8aa705a2 0x1c544c885450366 0xb8458582270b9a))))) (q (q (q (q (w 0x17c404d82d901ee 0x18441a4896481ef 0x1ef4226854f0f56 0xa542e285d7017a) (w 0x3d4070422785b2 0xe5411386050b9b 0x204025804f0e7e 0x1ed43d3826b0d02)) (q (w 0x56c05a82790f6e 0x8841458285148e 0x189416c82950afe 0x2e42110c069055e) (w 0x175c13580130016 0xb3401381ad0ef2 0x25c14582870fd6 0x2a240b5815702b6))) (q (q (w 0xb5c14a8221130a 0x115409c41578c4a 0x20243fc87fb0273 0x88616b87830ffa) (w 0xb4400681a30311 0x8842c081a90d32 0x55406e85ef088e 0x34405c871701be)) (q (w 0x17c45858625052a 0x2e613e816702de 0x2cac113cb730ead 0x284443a45e78932) (w 0x1b1449983f70f16 0xe5449b46998bce 0x214c4468865062a 0xd0c34c88910e9e)))) (q (q (q (w 0x170c1dc826d00ae 0x17c064828102aa 0x26bc22c88768d33 0x221a22cc0f913a6) (w 0x22cc45c89750492 0x26bc309849b0f4a 0x1b1c49f86c512d6 0x1214495449b8bce)) (q (w 0x116424d83e505f6 0x6c4100869902c6 0x16042bf86a7043e 0x176404b864305aa) (w 0x171413e80b90bae 0x189402f82d7052a 0x5bc0b58157055e 0x174c21540b982ce))) (q (q (w 0x151428c819901a2 0x180c19d85810d4e 0x1534425842a8403 0xe8436586370b12) (w 0x1d0c04b87fd1212 0x13c419d8201100e 0x5bc05c86050c06 0xb5c14a816902d6)) (q (w 0xc07040b980be 0x2d40fc81e908b3 0x151407a82850446 0x177224dc2e10c0a) (w 0x51430385c301ea 0xa0426c84db09e2 0x23cc14a8985034a 0x1ea406483f90d6a))))))) (q (q (q (q (q (q (w 0x246a2eec05f05b2 0xa1405a8645164a 0xfe4358893f0bba 0x126c2e287a9062a) (w 0x17c4585805f0192 0x1a9c3db8157055e 0x15fc3da85810f66 0xb6414a89850f4e)) (q (w 0x26c07b82e10172 0x1eac1a189f882af 0x13c4124837d0c0e 0x233c39f84d9072a) (w 0x1eb4395817f12d6 0x153c50883150c22 0x93c3bf87bd0f52 0x6a405e85c508fe))) (q (q (w 0xa2c14381a50a8a 0x1ecc3da87a702ae 0x26143db85810afe 0xb8458582af0172) (w 0x26c02f82d9052a 0x2e607b86250be2 0x286205ec5450515 0x252207bc31512f6)) (q (w 0xcd428e415780a2 0x1a243d5424f89d2 0x2b4414243358f5a 0x192c145847f804a) (w 0x126e2c0898d0452 0x9405a815b0d01 0x192c114828b050a 0x16a426a451d85b2)))) (q (q (q (w 0x24bc4fb88e707ea 0xc541c086a311ae 0x22544498865072a 0x17c468874f10a6) (w 0x2c443ad45dd80d2 0x22ca321c85f10e6 0x21ba344c44908de 0xe4c02f815507b6)) (q (w 0x22443ab828b07b7 0x216c312816f02d6 0x26c28e849b115a 0x13cc4de83f88d33) (w 0x148422846b1862a 0xe5418a837d0b12 0x2cac3a7888f10ca 0x1c8c4b58637123a))) (q (q (w 0x13cc2fe87190e42 0xb840ad867088a3 0x14742bf82950516 0xc541d086788e2b) (w 0x226c3a888551116 0x18b2391c5050f9e 0xa3c3148a8b0aa6 0x21cc436810109e6)) (q (w 0x20b4433876b0f16 0x17c18c87770f9a 0x2afc2d983f68f4b 0x1e9442f884f09e6) (w 0x18ec4b58933053a 0x179c5b986d10d8a 0x16ce05c809b00be 0x16241be852113e5))))) (q (q (q (q (w 0x1ad431b891f11e6 0x21941ca831507f2 0x23444298895111e 0x16ce05c805f0b66) (w 0x1d3c3d2c3910eed 0x17c2d987490e96 0xee422785148b67 0x22344ff844d0892)) (q (w 0x1f9e02f885710d6 0x11441c8877710e5 0x212c4ee885e9097 0x212e2f386c911ae) (w 0x212c42984511129 0x1c8c0dc85b288a3 0x95413c826b055e 0x1f9c228828505c2))) (q (q (w 0x74c02a81630192 0x21411181cf00a2 0x5ac38a800b0082 0x1a640b7816702d2) (w 0x2e404d805f052a 0x1a9c2bf86250936 0x2cac3d644518a3a 0xc070817902fa)) (q (w 0x1b1405a81f903d2 0xfe4499828505c2 0x17c14a87a9062a 0xb643d3809b0f6e) (w 0x153c48d45b38192 0x1a663d681811516 0x14742bf85b30445 0xb6424d84510f66)))) (q (q (q (w 0x1eb40bf873e8b67 0x1c8e1c883950e2b 0x18dc33682350b1d 0xa3c2a986cb0cba) (w 0x239454584990522 0x5fc0bc87ad0ebe 0x1e6c02f82d70e7e 0xb6439184f30f5e)) (q (w 0x197433b82929097 0x1a64119827501c6 0x1ef430f8b2d0bfa 0x153c2e2863711ae) (w 0x1b2c364854d0aa6 0x1eb42f38a8b157e 0x1edc3d7879b00be 0x179e04982d90f4e))) (q (q (w 0x2d434cc02501c1 0x5f414582850b66 0x1e9c391884b0bce 0x126c3d987b709e6) (w 0xb643dd857f0f6a 0x26c28e84510172 0x1476420801088a3 0x16ce45984f31185)) (q (w 0x179e42d807f10dd 0x212e3a7839510a5 0x246e0b588df82de 0x246c1c883a10e91) (w 0x89c448491b82d6 0x5ac0b7809b1236 0x21bc18a8996844f 0x69402f8b6b08aa)))))) (q (q (q (q (q (w 0x6cc45688430fc6 0x58c03485e68fc7 0x1f8c440848b0236 0x22b405380dd10b6) (w 0x59c3ca84510366 0x1b144b5816b0eae 0x26c0b788910932 0x58a421c22700be)) (q (w 0x246e24583e507b6 0x1f8c1e2c3c510dd 0x246c440810709ce 0x22b40d8805f10b6) (w 0x2143ab88910366 0x1e544218693001e 0x5bc22881b10136 0x210e113816b02ce))) (q (q (w 0x279c1fa83bd0d15 0x248453686751126 0x1b8448280e5085e 0xc5433e84d912fa) (w 0x22343b7885310ca 0x23443ea88351112 0x246e053805f112a 0x122c08d867910ad)) (q (w 0xfd44c787531316 0x126436288cf1266 0x24ae2e38a109253 0x1a2449bc05f0566) (w 0x58c034837f0686 0x4e443e848b0236 0x4c44d8857115e 0x1264362896b01ba)))) (q (q (q (w 0x11bc30e468980be 0x4e449b885110c2 0x162442a885d0a9a 0x239c27983150b8a) (w 0x18dc00989290d12 0x126436488d70d96 0x122c33c468980be 0xc5450c88850de6)) (q (w 0x22c442f875b1182 0xc8c1a0800b0d12 0xec04d8517076a 0x24cc21681a902d6) (w 0x6c448d84990d8a 0x6cc0b781691086 0x17c05c8451034a 0x14ac26d4689844e))) (q (q (w 0x22c442f831507ea 0x10bc344452b80be 0xdfc1a388c68d13 0x21c403686f7095a) (w 0x96421781870c66 0x163c2c4828f03e2 0x2394188831909ae 0x117447384f3131e)) (q (w 0x21ac42788730e96 0x1f3441688670ed6 0x233c31b88d70d12 0x1b1436586c912d6) (w 0x17c053891b0932 0x11440d981a50172 0x89c0b5816902de 0xdac09b40a79086))))) (q (q (q (q (w 0x1042e4862f0d16 0xc64262882f10e2 0x8d4149884f0622 0x18cc32e866d0cee) (w 0x7c40dd82750322 0x60c2c785890bfa 0x18dc46b898f1196 0x1314328896b119e)) (q (w 0x1b4436286cb0d92 0x17c16b8499157e 0x8d627981b1034a 0xa4e22881b310d5) (w 0x2194149823510e5 0x89c0b784510172 0x221211ac0a71086 0x1ddc09c80c91366))) (q (q (w 0x2254460800f010a 0x17c458869b10be 0xfda1a3c1b30362 0x16a4020862f0196) (w 0x1da442e80c70322 0x13140f881bb04ea 0x232c0c183150636 0x135c2c785890bfa)) (q (w 0x24cc279898f11ce 0x1b2c31b86c5119e 0x2a3a336c6c911ae 0x122c1f2816308f2) (w 0x4e449b887d1166 0x1a3c457800f010a 0x1b14499866d1136 0x6c40d2805f0932)))) (q (q (q (w 0x274c0b144798366 0x25f443b80c90916 0x224c2ee831501ee 0x11e4468888d10a6) (w 0xc8c2168341068e 0x145c0d2805f046a 0x6c401d80b90366 0x89c22881a902d2)) (q (w 0x26c0b583b51086 0x21a207bc0a702de 0x19d41fa85f707ae 0x39453687190c52) (w 0x233c48280cb019e 0x263c4be867d0dc2 0x214c3eb83150082 0x20d4444888d0ede))) (q (q (w 0xd42072c8d10faa 0x3c30e846f0fbe 0x96442a80c710c2 0x171425581bb0a9a) (w 0x16242fe8313062a 0x232c0c184d70b1e 0x60e279898f11ce 0x4dc065809901d1)) (q (w 0x7c40c8862f017e 0x163c2c485fd04ea 0x1b44328864d157e 0x235c22e86cb0c6e) (w 0x26602f84990d92 0x8d622a84f90cc1 0x3c590846f0e4d 0x284412c891484eb))))))))) (q (q (q (q (q (q (q (q (w 0xf9413a88b30566 0x17c11a887d0916 0x1f7441e88991136 0xc3c1ce4347801e) (w 0x1174486834709f6 0x1a3c3b988570ea6 0x233c31b88d70306 0x1b2c364896b022a)) (q (w 0x17c07284990d8a 0x29c4218227034a 0xed4216834101ee 0x2e404d851702de) (w 0x6a40b4816b0076 0x11440d881b30646 0x2a5c10288c28307 0x12c412f8521001a))) (q (q (w 0x233c36a852b09b6 0x32c362862f1266 0x1ddc24c8017148a 0x22543218041062a) (w 0x22c434d877b10be 0x60c3f48849114a 0x6a40d280b900be 0x5bc22881b30362)) (q (w 0x29c113816b02d2 0xdfa0c1c0f70b4e 0x4dc25880950a42 0x7c431981870dae) (w 0x263c26b858f0622 0x25ac46786370632 0x1b2c148828f0ca2 0x2a2c47286d10d8a)))) (q (q (q (w 0x1dac427874b0932 0x21943e6882d10ce 0x5a40d2805f0082 0x21cc27985a7044e) (w 0x11440b7816b01ee 0x210c0c182930172 0x6c40538183105e 0xc543c5409588a2)) (q (w 0x126436288cf131e 0x1e5c3c987890f1e 0x59c1138843012a 0x69405c805f02de) (w 0x2d4204ac4510366 0x1ef410282e1059a 0x17f418881bb04b2 0x18dc46b898f0b1e))) (q (q (w 0x1b1436586c9119e 0x17c24c8abf1516 0x1e6c3d181a9034a 0x1ecc05c87bb09e6) (w 0x1edc39184510366 0x29e16c80950136 0xdf41c080430c5d 0x33c14789210322)) (q (w 0x8c411986e10196 0xfbc4c7897d0cfa 0x1d7c39f87a9062a 0x29c3d6817d02fe) (w 0x69402f87a70e46 0x13cc3d7879b0f46 0x6cc3d980b90f76 0x26c04a87b708a2))))) (q (q (q (q (w 0xe64576404385b2 0x174412c85890b16 0x13cc37d871911ce 0x29e14a8a88812b) (w 0x10c04d80970086 0x158a065c60905ae 0x201c0ac815d02be 0x26140b587430136)) (q (w 0x33e02182d7052a 0xa2c01880c901d9 0xb843f581ad039a 0x13c4368864d1006) (w 0x242436488d70bfa 0x5a43b1816b0e86 0x1ff404d8807130a 0x2e440582951512))) (q (q (w 0x10c065880d00be 0x1d0c1d088e505ae 0x5a40b587fd0ec6 0x201c14a89851512) (w 0x2e4021880b0136 0x270c05040cb85ae 0x3a429380bf0b0e 0x13ac1a180310956)) (q (w 0x264285844d039a 0xc3418782750772 0x19e43fd890d07ee 0x5545b587f90082) (w 0x1fdc40280c911ea 0x6b42be80d10516 0x1fcc3ff87bf1002 0xb340b38783019e)))) (q (q (q (w 0xa3c17087eb0372 0xe8405c880b0196 0x25ac368864d0c8e 0x242436286e91266) (w 0x1d8c02f816b0e86 0x26c403898502d2 0xb5c14a8a890ffa 0xc4c04c40318086)) (q (w 0x23d451e80410636 0x1ffc3df805f0192 0x1d8c0b387830fe6 0x5ac3a183a102d2) (w 0xa5454487fd130a 0x201c05c880b09e6 0x3de16b809b0086 0x148c04c81050539))) (q (q (w 0x263c26b831b0626 0xa2c14381a504aa 0x1fcc3ff87bf01ee 0xb8415781670f06) (w 0x1b1446786d10c76 0x2e440584f30b12 0x242436586370742 0x1d8c02f816b0e86)) (q (w 0x26c403898502d2 0xb5c14a8a890ffa 0xb5c02187f90086 0xc64036862e8133) (w 0xdac3fb8b31026e 0x26446382f306c6 0x7c432f81910dea 0x200c27985890b1e)))))) (q (q (q (q (q (w 0x1fcc3ff87bf0062 0x6e40b387830c12 0x32c14782e10fd6 0x19441d080b91016) (w 0x18dc362896b0da2 0x5ac3a189090d96 0x26140b4876300be 0x2a243fe809b100e)) (q (w 0x189c02182d7052a 0x1540f24031819e 0x25a036c5430a82 0x2614018809982de) (w 0xb5c14a809b0086 0x1540fb81e48063 0x16b44048967139e 0x9c4316867f095e))) (q (q (w 0x156c3098805052e 0x1ffc3df829513ea 0x16342a684cf05ae 0x19ba021c031045a) (w 0x15f41b186270872 0x2df204dc805118e 0xef41e440b98916 0x11341a1852d0032)) (q (w 0x2e45be87f70d0a 0x1a2c06183dd0772 0x1d8c04d851f0aa2 0x1a3437a867f0f06) (w 0x18cc0b3816902d6 0x9c432e865f0c5a 0x17c14d81f30532 0x1ffc3df8295130a)))) (q (q (q (w 0x6616b84cf0fe6 0x4ec14780c31249 0x59c0b487830ec6 0x26e3f987ff0f7e) (w 0xcc3fb806f013d 0x414147862d0c52 0x1e0c3b187430202 0x8b40b3816902d6)) (q (w 0x1efc14a89850062 0x26c16b87f30ffe 0xa544c285510aa6 0xb5c36886510c8e) (w 0x26e449f80430032 0x163427e84fb0bea 0xc411686cb0c6e 0x1b144b581150dd2))) (q (q (w 0x123c02f84910d8e 0xd0c4e788088087 0x41c33084390786 0x1fe43fd81670f06) (w 0x20142be86270916 0xb5c14a89850086 0x16342a686c5022a 0x17c24886cb0c6e)) (q (w 0x187a021c031045a 0x20342e2854d05be 0x1b2446b85fb04b2 0x124436586370b1a) (w 0x1efc018822d00be 0x13ec02182d70fe6 0x304331404389fa 0xd3a037c2570562))))) (q (q (q (q (w 0x5c4e0409b8dce 0x30c05f836b00b6 0x3bc07680a1013e 0x16e037809b0382) (w 0xcc04f801701d1 0x4ec05681050002 0x1b8c12b82730b5e 0x6fc00c834f0136)) (q (w 0x1efc116805f00b6 0x171426787f30ffe 0x59c3c188090c12 0x1b7c122874303da) (w 0x6b40b487630062 0x2b0c30185d701a2 0x202c2c2809709e2 0x5e16b8295130a))) (q (q (w 0x5a400b83250855 0x202c303860307d2 0x26e431b858d0086 0x19444b581150dd2) (w 0x1b1c48e86470c9a 0x124436886c50d96 0x2614018822d00be 0x123c27882d7052a)) (q (w 0x661d0890a802f 0x13ac2da861d012d 0x282451e854d061a 0xa2c14280c90ff2) (w 0x94c0cc81c301a2 0x123c2c2822d00be 0xc414a89850032 0x25a019c2d70e86)))) (q (q (q (w 0xcc0fe81ff03b6 0x6400b844f02d6 0xa544c28031091e 0x5e2c284f105ae) (w 0x1ff2019c1c301a1 0xa544c2801702de 0x1224313401785ae 0x201c2bc8295130a)) (q (w 0x1f92021c2d7002e 0x14d202dc2d7002e 0x8d411080b9064a 0x1ffc3df8783020e) (w 0x122c3fd857909e2 0x1fe44b5890d022a 0x261402d87f70726 0x201c1288743052a))) (q (q (w 0x10c3fe8031002e 0x1154550406f85ae 0xe4c0b3878300de 0x16c24587f70ff6) (w 0x9443a180430ffa 0x26140188017100e 0x163a00bc2d7052a 0x2614018822d0032)) (q (w 0x1c0400b82d7052a 0x261402f88070032 0x1be400bc2d7052a 0x1fda00cc2d70ffa) (w 0x5740af81590036 0xb5c14a89850032 0x6e28086028033 0x9443a1890f0031))))))) (q (q (q (q (q (q (w 0xb5c01887fd002e 0x5e14a898502de 0x202c30185950c4d 0x2c8c12f8809126e) (w 0x20341598a110b8a 0x29c3fe801700be 0x93436f81670f06 0xa544c28031048e)) (q (w 0x37c39c401985ae 0x164430f827b050e 0x93436f80170c4e 0x261401882df048e) (w 0x6600c82d7052a 0x122c143825f0441 0x59c053801902ba 0xc4123824d0dbe))) (q (q (w 0x6616b8295130a 0x266400280df1601 0x180c2eb80d10386 0x13c4279880b1586) (w 0x242436586370b1e 0x25c0b587430742 0xc4116805f0ffa 0x5c4018295130a)) (q (w 0x5bc16b8019100e 0x62200bc295130a 0x2c2200ccb170362 0x1d22021c0dd01be) (w 0xc41d083910482 0x5bc429405b802e 0x90402d88de80df 0xba02dc0170062)))) (q (q (q (w 0xc416c805b0482 0x974142405b802e 0x180c13d82868137 0x9ec3bc83ee8143) (w 0x8b41458287034a 0x2d44581805b0b0a 0xb64018823d046e 0x17c24c40a7802e)) (q (w 0xc544bf87b2815b 0x32405340b9861a 0x13c405c80a787f2 0x1b2c49986370b1e) (w 0x17c16c80ad0d8a 0x16c00b8031045a 0x13cc30187ba815b 0x2b43d440b989e2))) (q (q (w 0x97452f40ad85b2 0x2c0c4bf8285005a 0x8f411b8b510366 0x30e16c8031002e) (w 0x181c142849f0b25 0x13cc05c87bb04f6 0x8dc5a880c30f66 0x1eb40188017047a)) (q (w 0x13c416c87a7015a 0x32e12f82e48187 0x17c3d48315014d 0x1bec49982d90f4e) (w 0xc411680c30b1e 0x11ac35240a780b6 0xc01281270f56 0xe9c3d480e115ee))))) (q (q (q (q (w 0x1882067c0c90f62 0x17dc4e28627093a 0x5dc3dc80cf0f76 0x97c13d825d02fa) (w 0x250c4c68b03050a 0x29c3d985810366 0x1bec37f893311ae 0x2b43d680c30b1e)) (q (w 0x8b402f82950f4e 0x8dc5a887b100b6 0xb640188017047a 0x176c2a28284814f) (w 0x2ca42ba40ad84be 0x13cc46040c38a86 0x4458440cf915e 0x68c59e800d01d3))) (q (q (w 0x2e12077c237047a 0x4434740f7851e 0x8f411b8b3d001a 0x34008869a8203) (w 0x13ba082c8a5000e 0x374502412796da 0x60e2a78a08826f 0x1d4c44688b31156)) (q (w 0x61e018822d00be 0x18120ddca8d014d 0x86c14286450402 0x2c2c282950376) (w 0x59c0b7816301b2 0x5c042811f1616 0x70601880a70916 0x25fc458877710bd)))) (q (q (q (w 0x1b2c31b858f09e2 0x225451e8499061a 0x3240b781c110e6 0x17c042811f02c6) (w 0x16c00b8031045a 0x1a6a0e0c0a70916 0x229428e80190012 0x7960aa828a83b7)) (q (w 0x6ec10d857f1712 0x268c28e801905de 0x29c24581c103b6 0xc400b823d046e) (w 0x706004882e8377 0x7c658185190141 0x1f1c22a816f0fad 0x7041e181f10192))) (q (q (w 0x59c3488695020e 0xbe40d187d3015a 0x268c28e80190012 0x29c2c2805f03b6) (w 0xc400b823d046e 0x5bc21541db8376 0x364303860307d2 0x21dc57b886483e3)) (q (w 0x5bc24c81f39126 0x1bec3828933123a 0x17c0f884f10b1e 0x3240dd805b045a) (w 0x268c00680ad014e 0xc411e81db046e 0x21420f8c0170b0a 0xc6c2ac87c90fb6)))))) (q (q (q (q (q (w 0xfe44c589cb062a 0x280c431420187ee 0xd0c100878b142e 0x25fc142821300ae) (w 0x180c561833304f6 0x163426084f10c0e 0x1b2c49986370b1e 0x8b402f84990d8a)) (q (w 0x21402081bb00b6 0xc942c280ad0192 0x9040f882ff00ce 0x76c4d1800d02ce) (w 0xc400b8237047a 0x2b0a033c0a702aa 0x1f1c2c789af09e2 0x1ad408383c30c6e))) (q (q (w 0x7cc43b878f10ca 0x17c0b780671126 0x3240dd805b045a 0x340b38585015a) (w 0x8f40ed82371346 0x19e0538031002e 0x163c42f81bf0dc9 0xd8c3268637140e)) (q (w 0x41c50186d10d96 0xeec4848a3d1412 0x59c20088950f2e 0x22143bd887302de) (w 0x1fa442488a30eb6 0x17c06480d900ce 0x904053805b045a 0x1040dd80170062)))) (q (q (q (w 0xf0c439406783b6 0x9043ad81670802 0x29c0b781bb110a 0x2294006825f1182) (w 0x5c11e81db046e 0x2b603382870062 0x268c2a2827b0019 0x19c1458287015a)) (q (w 0xc411b823d03b6 0x21f2033c585002e 0x33c43587930272 0x1b2c31b858f09e6) (w 0x16c018822d02ca 0x29c24580670be2 0x2b40728864815b 0x19c2f8805b00be))) (q (q (w 0x86c12f81690c4e 0x2c0c1458287034a 0x2c001803102ce 0x33e053801702de) (w 0x113c229861d1289 0x21ec382891d0922 0x86c2798a8d0b1e 0xb5c581828b1136)) (q (w 0x19c02d822d00be 0x3444584cb099a 0xc411e8237019e 0x33e053801702de) (w 0x222c0b181670159 0x1414217813702de 0xa2c14380190432 0x8dc05381a31606))))) (q (q (q (q (w 0x2b60188017047a 0x1a543eb816908f1 0x97c17c81c102de 0xa2c14380190362) (w 0x33c056884102ce 0x5c03380a700b6 0x86c4ea80a6815b 0x33e05680170062)) (q (w 0x39643885c710e9 0x4de05389d50159 0x214c4468a5910c9 0x4dc2c0816f0932) (w 0x1bec3828933123a 0xc4116805f0b1e 0x2b4064805b002e 0xd5458f405b814e))) (q (q (w 0x5543f3818713fe 0x260c13d816702de 0x226c42b8285001a 0x18942c0857f0d1e) (w 0x37c06e80c90b0a 0x8dc12080a7015a 0x33c0188017047a 0x2754033805b09e6)) (q (w 0x49a02dc0a7015a 0x34142825f0976 0x2c5c0d980030966 0x90c11b823d113e) (w 0x5c01881b3131a 0x5bc448406780b6 0x1d5c0b180a787b6 0x216c03388ad0482)))) (q (q (q (w 0x16c01880170486 0x2ac3f184b2815b 0x2dac51f8abb116a 0x1e5408384550726) (w 0x12240b388811122 0x21bc18a80ad0916 0x9043ab805f010a 0x90c42d8067115a)) (q (w 0x2ae02d8031002e 0x210400c80090d25 0x5c121889f01de 0x2b6055805b0062) (w 0x374008825d0505 0x2b404382190d26 0x227c11e82370156 0x16c01880170486))) (q (q (w 0xc5422a867a8157 0x22043ca88bb1122 0x424217816f10de 0x22b402f86930236) (w 0x2ac07c885b00ce 0xc400b805b0486 0x14004801880cf 0x2e2a00cc01700ce)) (q (w 0x22441c987e3078a 0x9043ab805f02de 0x14411580f910b6 0x1e5408f8881010a) (w 0x90c05580190216 0x6602d8031002e 0x16044568625014d 0xc4120875710b6)))))))) (w 0x5c00c857b00b6 0xc400c821b0516 0x5c02d8471002e 0xbc2d90062)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,59),(13,136905574195431),(17,1094503917570736158),(20,711630868967571473),(23,711647913545703454),(25,1089973376486088873),(26,326708461183156486510954936972328768348177),(27,8560000872274643836958),(33,71938244391988391299891338),(50,1067447679351627914),(54,71939794188743396533059756),(55,10671095886),(56,86871082655759),(59,31243321878943707634555287773012210295862385197087),(61,1135041812513849533),(63,12322888959833724805134),(65,788217355763310608),(71,95668115996815),(72,8781713157805590659276),(74,37635061122561101332201712460818194206604780650513),(75,1135039062526509102),(76,1135039059170943022),(77,12148064403),(80,136904768397462),(84,276898478962457506218146157910980581873304172916654105),(88,121508115734677),(92,9002722738840839970846),(94,1121530463741403286),(97,76171182144862937689718954),(99,80273610948686),(101,1094496767389868207),(104,133053390684326),(105,1094498417932353582),(114,1135040155125456982),(116,39549157744366023161490262293113553030),(119,8781677098768713244814),(123,36574175471427282383609873),(128,8486529193589360418918),(130,1116991675178483832),(134,56523739179598271273353350),(135,707150362641645626),(136,3121499),(138,3383643),(147,1071983720075149446),(149,783692861589012505),(150,125903880405126),(151,1670904189016703036),(160,711625371275550750),(162,8929278060856559296542),(166,16242229475),(171,71938244396500787288752267),(182,1441853),(186,41377191158391808633017165760514711582),(189,8966185102140568354862),(193,37783101309056312416796689),(194,1117027411990913211),(196,873790146729820294),(197,873792345753075846),(198,873796743799586950),(199,124804368777350),(200,14905419600110310195234),(201,873791246241448070),(202,873797843311214726),(209,107214464712872),(211,9187505493132019597506),(215,873796194043773062),(219,76473561164708137047490754),(242,11141374107),(243,1053937981860438154),(244,1053944578930204810),(245,128654538793098),(247,34714767393885933500583382057903757640672481845282),(258,16979976365),(285,8892141388779454971934),(292,100949254004974105169363023),(295,74962256325246109491724454),(300,2535600817311215543840439949131810),(304,136904567423128),(308,1094477525197996179),(309,1089973376486105234),(310,116009685147786),(311,837768498281513018),(314,626471110534659224960098320523),(315,130870499888155476302905364),(324,8523206504555947999262),(348,846779546028163211),(361,1117015864567865390),(366,213858904293406),(372,9335169527061300076717),(373,14564253830),(378,1139544862318100653),(379,14942313105852063088706),(396,12322888955985366491143),(398,9335079443521531822237),(399,9150422813659485626426),(400,13423403142),(403,15772401839),(404,34155069318466083049578510),(406,12987196947361572855838),(408,36573806428446221117038606),(410,1071943579175960606),(422,2028463814962558657141726528421898),(424,1099011914909565140),(425,16175055023),(427,1013422079767593006),(429,119860459298954),(430,1715928639545819174),(432,1504253408134668358),(435,170161290326087664951897333753144326504473),(438,3039567),(441,3514715),(442,711635267550953497),(452,711635268088307742),(454,125909114495063),(455,623992812530662258855233314955),(459,480499473734255572127530993747382554083357),(461,13577348635934058946608),(466,123155503849561),(467,9187577552375861838018),(468,8892357587952331268290),(469,1071953480082710663),(471,8892344068353730928655),(473,131955691233424),(474,131956429430928),(475,134702725243019),(479,12550799533),(480,1860030631871299598),(483,156546505898356639173873874174679359504390),(485,1117015863091470423),(486,132506990731433),(487,119860996235410),(488,133055135768722),(489,136354475475033),(492,1116979575516766238),(495,70428415436174596618125454),(511,14161428627),(513,15772475614),(516,15385147569556775731260),(519,8191340772507713495199),(522,1139531114798727325),(527,13208337187768711700559),(532,8855234388183685062800),(534,136354476007576),(535,16308756627),(536,127005338452110),(544,711622073411420185),(556,711652314142883979),(560,596759037696517176897878425646),(564,12765709898993713258522),(565,1058469622188712090),(567,9335079443522806939842),(570,102816283967645),(571,783689563188650030),(573,16617195862012035674647215093927985158),(575,873789597309591690),(576,98417968562207),(589,127005405601958),(601,1058442130840871051),(603,11946827945),(604,1117027414004367540),(605,16242262243),(607,16174768301),(625,16443154598),(627,3579078226249758515226),(634,1135041812513890484),(635,170157800514327138535910292746713447022621),(639,11342651527),(641,1085464278965002382),(642,1026919683100868776),(646,12765628834750780792858),(650,3579082729849721864214),(652,1080992019110232232),(653,623996741945458426917663637672),(654,1026915284316053651),(669,1121530463741354151),(674,1121530463741403303),(686,96218677321870),(696,1080994218401956012),(697,1135037413930401964),(698,1135039063399170220),(715,122058408583335),(717,6457112613807734317202),(718,76171219038350535755956428),(729,9298276032309361516649),(731,7785314220860045983895),(732,1135041812513849524),(742,977367990692626566),(745,133605831155925),(746,599231896087863324963616915650),(752,711625371812421662),(755,12323505966728113422350),(756,1135043461982863540),(757,9298276039463032750258),(758,1071976018929778718),(759,134706416476306),(761,37783101309056311880015901),(768,76170591776981236353024093),(774,391232577913118881870506229790),(789,3579064711052628901902),(790,14315123789751604543522),(792,1094501165839007912),(793,15089887040847405711394),(794,37783396497491139636985912),(795,3481969),(796,209470991638620),(798,1860050425496748114),(799,3350797),(800,9335151511563211866284),(803,3547409),(805,1071953480082833547),(806,3547417),(807,3416349),(808,3547421),(809,3023135),(811,14020088509750529400861),(813,3547423),(818,247605539200129040543450939422),(819,8228094636420488282251),(820,134702725243050),(821,3547439),(824,579413066993516285054074077322),(825,13872514559911175979096),(832,711649014735487006),(833,14647165200672710262850),(835,9298280542513307263156),(837,15052993570294320398402),(839,1035908187906162790),(840,1089951383434608754),(841,1080944184179867760),(842,702641815480746012),(843,1085466478122352670),(844,711652314142883983),(845,1116972981198831736),(846,123709353738286),(847,599232499111751435999570624679),(850,71939720181062681064751242),(851,16040878255),(853,711653963477475462),(854,1053922586415644778),(855,8191340772507713495179),(856,299615645461891783585207615510),(857,136904701575337),(859,1728659),(860,1860035030454681622),(861,12765709898993713274909),(862,287236849347498364010905354266),(863,1053937981860438159),(864,136905574031573),(865,15705358563),(870,16712106073),(871,136355885244595),(873,8929296118144344219787),(876,139104060407995),(877,41875732783975198029027499610897514668),(878,97867877499015),(879,810743601982406702),(884,3383659),(885,34760233285634986286137366),(887,3481963),(888,37783212016548399215509552),(892,16175128798),(897,284757342233196325944452268046),(900,1697914241036337190),(901,4847929222043681089597085063561242),(902,3449203),(906,86867861291024),(907,134706416558269),(910,1458311),(911,27808651518889292021841934),(913,711630868967972894),(916,1080992019110232241),(918,1080992019110232231),(919,108207347069409139836108830),(928,8634076146574324023500),(931,8966171564951662182538),(944,684627416971264024),(947,32342344757422828875292686),(950,1062978718233223343),(954,9298276039463033012434),(955,31133418919791602235465750),(956,1121530463741853863),(960,8633923006042501169326),(963,539798683541831705747122258066),(974,9297942706013082640430),(978,34155954870290006558760982),(992,1053958323832209555),(994,837749804301860922),(995,27808651554922487624187926),(997,8265123215508995563547),(999,98967590600790),(1001,981864992377716826),(1003,1008886590141939808),(1005,2028466291749516060052333485178886),(1008,133605831123122),(1015,1135006073687965820),(1047,80273610948694),(1049,1134987379708313724),(1055,4929214849669794960655950933475358),(1056,12148007059),(1059,3529438887284909640476355580870681),(1061,1008885488952279121),(1122,8264925050529462878257),(1123,13429788191944845393964),(1124,127558382452825),(1126,616567287988934789903635005634),(1127,3383655),(1128,9150621011627119288416),(1129,2941215),(1130,2535581007851665260734022372622370),(1131,3449209),(1132,123706735443992),(1133,3088753),(1134,1697919188905623600),(1136,34760196396652087829258262),(1137,4464634536726975152184),(1139,13872496542763753201752),(1140,3529394313283061414276745283158033),(1141,9150670557827942441133),(1142,103366643761299),(1143,1080994218401956011),(1144,8855473062466563088465),(1145,3481959),(1146,783713756471443502),(1147,3023183),(1148,2515288693821595292415957181939756),(1149,1058448728514674830),(1150,16308986006),(1151,100949106403997718168330257),(1152,11745304711),(1153,133603280773290),(1155,130857723322563),(1156,1585329197751664657),(1158,12322816898391328563207),(1160,103914385932346),(1161,4612172460519363936285),(1163,76168193357941247314985006),(1164,3121523),(1166,3514721),(1167,3481935),(1169,71939831077705953421156518),(1170,2028448957264014187371642338213922),(1171,9335079445721964413122),(1173,37783396492990288788684829),(1174,16980418780),(1175,3449175),(1176,132507124932784),(1177,3383639),(1178,1540145),(1180,26599578125322072902254606),(1181,8781442908839042203787),(1182,2892119),(1183,3416445),(1184,1121529912374952103),(1185,1040456870933176495),(1186,1135006074023149614),(1187,16980418748),(1188,71938244396500788295458962),(1189,139104933011672),(1190,12550815917),(1191,103366643826827),(1192,67706745750898610778406958),(1193,716150965162065966),(1194,579403998942969938275937820730),(1195,8781708627814328426662),(1196,8191142586083341156491),(1197,8191196638075298168971),(1199,111225787599529900205940815),(1200,16174776495),(1201,1139547611231699122),(1204,1544798451580813394),(1205,3383631),(1206,2892111),(1207,284758853980834210783664201807),(1208,3416411),(1209,16980025520),(1210,1134986279256858705),(1211,1058442130840731787),(1212,1292577078822649870),(1214,31435871735624143372337174),(1215,127558852591791),(1216,12685058214),(1218,12483674270),(1219,114852565094406983399596124),(1220,702640713217220636),(1221,8929260079443331440723),(1222,130857387450534),(1223,13208413754460270542886),(1225,103375480398452784789372942),(1226,783706608773414958),(1228,1035923583082487942),(1229,8892402614600339890343),(1230,614091106047893552814687125672),(1231,130853629141134),(1232,12550840490),(1233,2040037),(1234,9297996779448872255644),(1235,12550611091),(1236,1085498366644265136),(1238,37783396497499936803979324),(1239,1135030266030686301),(1240,29319845686895725909368849),(1242,999919524134936651),(1243,67707926414583520707149968),(1244,3383667),(1245,3039601),(1247,1697925786780926012),(1249,16616688715103144019930474951534026758),(1250,9298275992726473170974),(1251,1860050425496748082),(1252,1630414672786972770),(1253,1135033558256771143),(1254,8781708646507972477098),(1256,1071952929991278727),(1259,9297996781648163995804),(1260,14020088509751603503133),(1261,878300895263449260),(1263,136905506881717),(1264,1139531664621740211),(1265,1071960626908471438),(1266,139104597278907),(1268,139100771664026),(1269,9150688575525389566132),(1270,122060489121946),(1271,14020088508102268911676),(1272,102816283836459),(1274,13577366650333239574576),(1278,12765709902292852490266),(1280,136903694622889),(1283,3122240455364105195389349438561857214248787978),(1284,4169450602750334599185),(1285,71939498775097800679293078),(1286,1071985919300223194),(1287,133603213525146),(1288,4612208489316382900253),(1289,102815948423322),(1290,8670960626972128403595),(1292,103367400792108542938767439),(1293,3023201),(1294,74962293209725405033259175),(1295,1094503914617913483),(1296,846779545692643467),(1297,999919527894032538),(1298,133605831098555),(1299,12147933331),(1300,1058449279075721355),(1301,84629271881429188815798289),(1302,8929224051753676865738),(1303,1139544860908822701),(1305,1090000317541212365),(1306,1085498367919587497),(1307,1508759207657799760),(1308,13356005721448725102666),(1309,139100905914526),(1312,134156727894203),(1313,13577312604388663763017),(1315,11141243015),(1317,940907879848905379600898433116),(1318,11946647699),(1319,8892402627248079052966),(1320,1085498367583994025),(1321,209463475404888),(1322,1585333595798208537),(1323,15973753041),(1325,136905574064351),(1327,1013396787711590534),(1328,623994324130717185556325417147),(1329,1035925232752582790),(1330,1589814654229102606),(1331,1013407783297630342),(1332,129205167038618),(1334,3514711),(1335,9298244509318174679241),(1336,70730351792736861997449354),(1337,309519165923789313520106602544),(1338,16308986022),(1342,16174776489),(1343,37783212016548400826384464),(1344,16712007769),(1345,972861642084778119),(1346,1585329197751697487),(1347,13356023943),(1348,15101018286),(1349,4169450606599229603919),(1353,126455783997608),(1354,16175161566),(1355,4612172460518827057181),(1357,623997044361407791259610415304),(1358,8781695141208057774274),(1359,1139547611231781084),(1361,108205280786371605051064358),(1363,623997044361407791260415459495),(1364,136905372786904),(1366,123706735443984),(1367,9187505488733100589209),(1368,14020647011082119643196),(1369,6420115518126182506542),(1370,1878135743177392220),(1371,9298280542513307222196),(1375,4464634540575601393744),(1376,9298280542512233480372),(1377,139104932921525),(1379,133056947904739),(1381,139104932790453),(1382,1062978719843696715),(1383,14564253847),(1384,873796744135131270),(1385,1080992568866226350),(1387,1067475172176052429),(1388,133603280773274),(1389,9187564044322335940742),(1390,1139544861915447469),(1391,1585329197751697425),(1392,1359923),(1393,1666423129377759330),(1394,1589832798117167152),(1395,14020088512500852293692),(1396,1715937986267119704),(1397,1585333595798167632),(1399,3039575),(1400,1080994218402029740),(1401,1589832797848731696),(1402,4169432588351825117201),(1403,12618090910408166268950),(1404,12618090910408166268998),(1409,15503581334),(1410,12685000861),(1413,1876088),(1414,1139540460714762419),(1417,623994324130717185555184304282),(1418,139104933011688),(1419,106663769268362),(1420,87421308977238),(1421,599230082477696399194557923467),(1422,8191070525739718754390),(1425,76170812975762943304261788),(1427,13651113095330943262770),(1430,13577312602188029493265),(1431,3579064711052628934670),(1432,4169401058206027431950),(1434,12322934001327489499150),(1435,102261024309272),(1436,8929034874177625145458),(1437,139104060137565),(1438,1026919682966675591),(1439,68915929865480813361356946),(1442,71939498793112749145948328),(1443,36574249231379233229168666),(1445,846779545692659851),(1446,71938244450550581296488618),(1447,71637525624150771287441438),(1448,810742502202261534),(1449,1661872248267030542),(1450,309519165923712745178675937294),(1451,309519165923762284772831928334),(1453,9335169527061367193780),(1455,279807093713012229090033926223),(1457,97867676196999),(1458,1085464278964977830),(1459,76171219038350535755694252),(1464,32342344752912628822712334),(1465,131947905556497),(1466,8228121651970938552458),(1468,4169450602750334590993),(1469,9150566928848098377817),(1471,596759038582136557562832109744),(1472,3579064710502268674062),(1473,15503966383),(1475,8264979100320718872634),(1476,8634076146023963771018),(1478,986391685037899935),(1479,1058473471284658342),(1481,846779545893945483),(1482,131407076417707),(1484,9298248963432396005392),(1485,16175194339),(1486,309519769796362775326603034646),(1487,279805581965369832402776670225),(1491,8523400168137360269451),(1492,13577348635934797389872),(1493,16980074672),(1494,711631969150722078),(1495,139104395681961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244a00cc29f0505 0xa7c14240318a9a 0xa1202dc1a916ca 0xaf415d80110352) (w 0x15ec121893105c2 0xa140d4826e80bf 0x258400b82cb059e 0x19e05a805f016a)) (q (w 0x15342af89131051 0x1ddc40f40a7802e 0x28c11488130366 0x2ae2bd8017070a) (w 0x118448982cd1051 0x5c0d48961055e 0x90c2d0854d040e 0xabc4b040ad8af6))) (q (q (w 0x16840568923014e 0x19c3c281810156 0x15ec1218819080e 0x2d402f8765102a) (w 0x19e00b80d70192 0x248c0ea855f1349 0x15ec12185a116ca 0x2ae18a8812814f)) (q (w 0x6940d9881f12fa 0x3242d184f1014e 0x5c40a82430af6 0x9bc13e8960815b) (w 0x22c1f88503133e 0x5c25284a70752 0x5fc2bd82431262 0x181413e8460819f)))) (q (q (q (w 0x6a41fe831f12c2 0x5dc06780a7015a 0x35c02f881500ce 0x15ec1d58207002e) (w 0x2d400580130486 0x25e202fc0af016e 0xf02033c1530692 0x125c40a86c5062a)) (q (w 0x5c3c2881908c6 0x6cc409881f14be 0x1a44148b65070a 0x8140fc82cf08c2) (w 0x6740cb82bd0a06 0x15ec1d58207002e 0x29e02f89610486 0x1f14325828114cd))) (q (q (w 0x17c121857b0756 0xcfc01f40ad802e 0x15ec1d580e0819f 0x101401841078486) (w 0x20543028827143a 0x2b440c810701ea 0xb2c16687851052 0x192c0d4826f04fa)) (q (w 0xeac49880170f8a 0x258415782430af6 0x2d12018c0a700be 0x29c01882bb00b6) (w 0x90c2bd893112c2 0xaf415d8b448063 0x2d940d4896100b7 0x17e2bd82431262))))) (q (q (q (q (w 0xa7c02d81a90505 0x90c498805f12c2 0x282a02fc0310af6 0xc42bd82431262) (w 0x2ac40a40a78352 0x125c36288cf09b2 0x6940718b3708c6 0xe1400b81b3103e)) (q (w 0x2b452b8180815b 0x167c3c280a309e2 0x80c16784611052 0x29c0ce8503040a) (w 0x90c103801712c2 0xa2c0d4805f0af6 0xfa403d40318062 0x143c17086070c06))) (q (q (w 0x994282824d1756 0x17e25f89a304b6 0x38203dc031130a 0x2e6c2bb8a250f82) (w 0x26a452b842a8147 0x3d42dc80a30b46 0x2eac303860307d2 0x1b7a051c2e10576)) (q (w 0x12fc053c69705b6 0xac56d80a3049a 0x261403d8287050a 0x2cc15440a38062) (w 0xaec07a80e1015b 0xac56d86070146 0x261403d8287050a 0xb6c340407b8062)))) (q (q (q (w 0x41e15d87808147 0x382051c0a31329 0xa1c05682850056 0xc44c2825b0576) (w 0x42e07f8b468213 0x42407883b704fd 0xa14056802b0146 0x261415d825b050e)) (q (w 0x106448941098062 0x1d7c3dd877f0f5a 0xeb40bd82db0f7a 0x189a08dc54d0302) (w 0x29a09bc577091a 0x4240188247049a 0x3400880a2814f 0xe245084139800e))) (q (q (w 0x1dfc3d687b9138a 0x28420b2c7bd0f76 0x1b4c094417b8832 0xe8c0a68090830f) (w 0x6ee2bb85a1079a 0x2ba20dfc57714ad 0x116c4e28ae7081a 0x1dfc3dc875f0f52)) (q (w 0xb6c3de87bb0f56 0x706278851106ae 0x15840e081bf0b45 0x5f40bb807b0376) (w 0x4e417082af1756 0x4240538931077e 0xc44c28577026e 0x29d4250899a8377)))))) (q (q (q (q (q (w 0xefc09c81bb0c4e 0x4240188985026e 0x4de2bb80a71262 0x169209cc2db16a1) (w 0x4e436f41bb894e 0xc44c283bf0273 0x1aea0dfc0a70212 0x184c395811508ee)) (q (w 0x70622d82db0b8e 0x7562f581ad0d85 0x202424081db94ea 0x1fec40687830382) (w 0x76a0e0c2db1016 0x3e44f841db84ca 0xd2412a84390a5a 0x1ecc0a287a70b5a))) (q (q (w 0x7c63dc87b5035a 0xa1412a8bad0b5d 0x2714309872b1372 0x1dfc3d5845b0f72) (w 0x1ba44dc81f10f7a 0x2714309872b022a 0x1dfc22d81db0f72 0x2c140e087ab0f7a)) (q (w 0x6fc1708bab055e 0x1ec0188985026e 0x2b8a09bc0a70212 0x1ee44e2872b1372) (w 0xa3c0608276837f 0x1c419882f70322 0x1c4c14282550f4e 0x5fc3af873f15c6)))) (q (q (q (w 0x118c23287ad02fa 0x184430985570aaa 0x1ecc4e28145037e 0x1eec3de877f0f72) (w 0x1e6c3d7879f0f6a 0x26145d5807b0f46 0x29c1708b05055e 0xf4422341bf8062)) (q (w 0x118c3fe84870d3a 0x26e43958613089e 0x95413182a10b5a 0x12b440482af050a) (w 0x1e0c40488030b8e 0xb6c4058805101a 0x2eac09b807b037e 0x29c1708b05130a))) (q (q (w 0x293a0dfc1b90062 0x6fe25d81bf0af2 0x18441dc863d0e55 0x7062a6857315ae) (w 0xea20f8c8cf1545 0x184c23187fd0d3a 0x7042d281f10e56 0x200c3fb85c7095a)) (q (w 0x201440687831012 0x2d9c31287f51016 0x64414785fa83e3 0xcc43d482f7081a) (w 0x5fc1d7875f0e7e 0x118c23287ad02fa 0x184430985570aaa 0x1e8c0dc87190e56))))) (q (q (q (q (w 0x1eec3da87af0f36 0x64616d87a700f6 0x644467814109b5 0x27140a281c10b4a) (w 0x1dfc3dc87b30f4e 0x18940f882db0f7a 0x6940e381ad16ce 0x2eac09b807b037e)) (q (w 0x2c141578985077e 0x66c01880a705c2 0x1eb41d28a108323 0xe0403883af02f2) (w 0x1eec1c287a7062a 0xabc16d87a900f6 0xc458282db0efe 0x1ecc16d8802837f))) (q (q (w 0x53c1b2813c8383 0xc541b0838106fa 0x20243fc87f700ee 0x1e7c3df87f30f06) (w 0x19444b58933037e 0x10cc30887370e56 0x4dc28f8b05055e 0x203203bc3850062)) (q (w 0x1d7a0a7c7bd05b6 0x17dc206816502fa 0x1a8c51a88d709e2 0xabc03b81bf0a9a) (w 0x1eec0a782e1160a 0x27140c885770f52 0x2eac03d82db0f72 0x1de0538031130a)))) (q (q (q (w 0x10143af817d0f59 0x15344d641bf881a 0x1dc2d185a109e2 0x1eb424386f90382) (w 0x1ea44e281bf1422 0xb6c3dd877f0f72 0xb8458282af00f6 0x15dc0538bab029e)) (q (w 0xc44c281370322 0xd5c2888b7e80ef 0x15dc0cd8a330d3a 0xb4c50841f18fea) (w 0x20242e381f10ffa 0x64403b880b0f06 0x2c14157813700f6 0x26145d5814f05c2))) (q (q (w 0x64a03bc031014e 0x46c15689a7024a 0x167c2d18a570a6e 0x6ac0e3857705e2) (w 0x99453a81db0bd6 0x4dc084807b00ee 0x2c1415789851756 0x4e401880a705c2)) (q (w 0x4240188985077e 0x27ac17a4031814e 0x118c47140778ada 0x3f40a9407b8832) (w 0x1fe40668a0700d6 0x1efc157863508ce 0x193432d87f30ffe 0x1842035c5fb0e4a))))))) (q (q (q (q (q (q (w 0x30446a860f0266 0x3b407583bd0656 0x29e06683f907ee 0x70c53a88090ff2) (w 0x1ac17082530372 0x1d0c3f987bf100e 0x1c6449987250c9a 0x1ae2fd871b127e)) (q (w 0x1fe40668a2b014d 0x24fc035894d0902 0x1c6438d864d1266 0x201c4c285fb0e4a) (w 0x1fcc3df879f0062 0x5fc3c1812b0e86 0x5f43b1814f02ee 0x29e329815280d7))) (q (q (w 0x3343fb8073165a 0x16e430184f10ff2 0x2534509826501f2 0x5f43b1869d100e) (w 0x9143a180eb833a 0x2ada076c22d03ee 0x6640e181c914ea 0x3f40bf825281fb)) (q (w 0x2e72076c69d01da 0x42651187fb01fe 0x98c15080c907a2 0x127c142828b0ff2) (w 0xe9c30281c707fa 0x20042dc88090c06 0x1e0c15d869d0fea 0x108c4a0411b960a)))) (q (q (q (w 0x1b7c08d8a7501a6 0x3b417083bf0576 0x135c469815281a7 0x287c279807301f2) (w 0x9b406481c10fee 0xa1c0d281ad0956 0x29d42f581db0b7e 0x202c3cf898504ca)) (q (w 0x12b41ae861081db 0xc544be412b8a9e 0x3243fc8133881a 0x15d42a44137850e) (w 0x211a09cc35908d6 0x1fec07f819188b6 0xa7c4ca813903e3 0x1fdc09b82630542))) (q (q (w 0x20140d6814d0356 0x20240d284f30256 0x6b40e08807055e 0x202c3cf814f130a) (w 0xc5435c8094826f 0xcc43fc840d019a 0x1efc40387f700e6 0x6e440587f30ffe)) (q (w 0x2563cf814f0382 0x162418684f109d5 0x1ccc4b586370702 0xe5403986110e56) (w 0x201425d87f70a9e 0x121c0f841f38afa 0x4dc04a81f30c4e 0x1d8c14780ed1012))))) (q (q (q (q (w 0x5f43c186df0e86 0x2c1415d818502fe 0x201c17083bf055e 0x34c405806b0d3a) (w 0xc44c2814f0f3e 0x13b401680e0812b 0x1d0c13181f3026f 0x72453a82850516)) (q (w 0xaec36f81c30496 0x201c4c282af03fa 0xe020c2c79f0062 0xc340f8c9f511ee) (w 0x1fdc275839500e6 0x4dc2be88050976 0x29d4142828b04c6 0x1e7c4c281c30392))) (q (q (w 0x29c4fa4137845a 0x1fdc053c39500e6 0x61a0f9c57d100a 0x7cc313824f090e) (w 0x1e7c403828b0192 0x6443fd418781f2 0x61c0da80a3024a 0x23b4132848101f2)) (q (w 0xc44c2894d1426 0x5dc3c1880b0f3e 0x7dc0ff817f0e86 0x5fc3a1813704a6) (w 0xc440380e3030a 0x235209bc8d9045a 0x6162c5858f073e 0xd9c20d84f70c21)))) (q (q (q (w 0x1bfc49f88d711ce 0x119423381850dfa 0xd9a0c2c28f09e6 0x235c30788e70826) (w 0x61e37e86ff127e 0x61c0c8cb2d0fed 0x1e0c3b18291030a 0x1ffc3df817702fa)) (q (w 0x704279822d0fe6 0x202c0358095026e 0x26140a7879f01a6 0x29d2035c031100e) (w 0x2ab204ac6310386 0x7dc075406b80d6 0x171c40580fd04a6 0x1a740bf822d0e86))) (q (q (w 0xaa4028826c81a7 0x29d42df8287054e 0xb7c06988090902 0x14ec07640d38b8a) (w 0x3ae403898514ea 0x202408d85c71015 0xefc15d86df01d6 0x5fc3a185c505c2)) (q (w 0x53c3cf806b01a6 0x22a2035c031130a 0x34e45288a10b8e 0x1a6c41985c71671) (w 0x34c003800d0022 0x34008818e81d7 0x1622076c4c7000e 0x3f626a8a3906f6)))))) (q (q (q (q (q (w 0x69410d816d0255 0x23cc37780fc8237 0x9542d6870f0c6e 0x2284256811b050a) (w 0x13cc2a78a4101d6 0x22a444d889d10aa 0x684266889f114a 0x3f6353857f0b02)) (q (w 0x62208dc25b0a09 0x4de0d1800d0022 0xa14015821f1342 0x3f607e811b050e) (w 0x4da0c2c237077d 0xac2a2821f0cd2 0x268c08d8287050a 0x16e207ec18501fa))) (q (q (w 0x24642d7413787c6 0x22fc2e388ba830f 0x98c34c855c8383 0xa14145817d053e) (w 0x3f411e81a905c2 0x1022035c06b0062 0xdfc17086a1055e 0xd245ab8395045a)) (q (w 0x8940d4805a81fb 0x84c17041f385c2 0x86615d89a10403 0x8f4170829f03e5) (w 0x26ec2c541f38336 0x88625684f30b5a 0x4a2113c23d05c1 0x8d647682ab00a6)))) (q (q (q (w 0x107a128c3ed1535 0x95e3d487b3028a 0xbc417682fb14c1 0x2fc06089c284e3) (w 0x199205fc13d0276 0x16242c681bd045e 0x41a09dc0170742 0x92c1228b510236)) (q (w 0x5e439f413d8482 0x27bc15a82b70276 0x1b2c3638637127e 0x4ee2a787af0f36) (w 0xcb209ec7b10279 0x7fc1df413b8276 0x6b40a641bd8236 0x9ce132811b0186))) (q (q (w 0x7fc02986d30a81 0x182413983bf14d2 0x1e840f182650f62 0x2a9c1ec4273802e) (w 0x1ec430482730afa 0x5c3d0826504b6 0x2bca13bc5850f6a 0x1eec196822d09e6)) (q (w 0x46c3d98aa7077e 0x9dc34084ff036a 0x269c2c287b10c12 0x1e8412d82650ebe) (w 0x29b41fd4277802e 0x16bc3d98711062a 0x1eac24683c30806 0x16e42f783ed142a))))) (q (q (q (q (w 0x5c3d086050b8a 0xa4e3d487b90f4e 0x1a043d484050f76 0x9dc14580c901b6) (w 0x182412a826504b6 0x5c3d089a707fa 0x4ec3da87a70722 0x2a9a13bc7ad0ebe)) (q (w 0x71c13e857f0c62 0xdc30286270806 0xa9c1568125091a 0x1a0420281e30f76) (w 0xa1c14280db0f52 0x18241fe89a704ee 0x4ec3da85850f62 0x5c3d087ad0ebe))) (q (q (w 0xf0c2df87b8806f 0x192406a42778772 0x114081801d0002 0x139c28a83f5086a) (w 0x125436281151266 0x4a40f182a68003 0x28444d38a4b055e 0xf0c13b87b90b8a)) (q (w 0x1e8c21980010772 0x5c3d081310f36 0x1b1c49f875f0f52 0x1b741294001892a) (w 0xb84051817901b6 0x77c0ec80510246 0x1e8415782a70552 0xf1c3dc401d802e)))) (q (q (q (w 0x1e8c1dc83d70b7e 0x14542e287af0f36 0x1a0418783170082 0x32406d87a707f2) (w 0x244c2ac89a7050e 0x43d5801d1422 0x161424a86c51266 0x5c3d0813b0f6a)) (q (w 0x1aba000c75f0f52 0x6d4553401d86b2 0x9ca022c0db0516 0x1ec43048aa70afa) (w 0x5c3d0825b04ca 0x18944e68aae81ab 0xd6450a801d0526 0x2bdc28a87ab0772))) (q (q (w 0x35414580c90f52 0x114340800f03c6 0x1b141cb89330f76 0x96c13187b9092a) (w 0xdc000825504ca 0x18242c2813b0f6a 0x1e8c3d880170f42 0x1d7c3d687af0f36)) (q (w 0x7601887b68003 0x5c43af40018002 0x2cfa000c0010efe 0x2b1c2a4403784b6) (w 0x27f41a180458a8e 0xaac07c81170f56 0x27d42c687b50a9a 0x1b1436581150c6e)))))))) (q (q (q (q (q (q (q (w 0x1e7c11783a1092e 0x1e8415f80310f6e 0x92c08d40d5802e 0x5cc39f4103848a) (w 0x1e8406ac26501aa 0xc4c1fc413b802e 0x173c36288d51266 0x284424a8913077a)) (q (w 0x1ea43d984070a2a 0x73406481650a12 0x6e40d580390516 0xb8415782bd0236) (w 0x1e8c3d886090206 0x1ee401887b70f36 0x1dfc00b87a104ca 0x4ec0c080010f5a))) (q (q (w 0xe600080e30f5a 0x4ee00b84750f41 0xaf400381ab0509 0x5c3d082a70576) (w 0x1a0401c86810f62 0x9ce15f8a208073 0x153415580530089 0x18dc4fa858d0f6a)) (q (w 0x1cfc56f83a10d96 0x5c3d082650206 0x8b401887b70f62 0xe400b87a1054e) (w 0x60213bc2df0f5a 0x1cba149c00101c6 0x16f401182090956 0x1ee427d839b04ca)))) (q (q (q (w 0x171412c88cf0c6e 0x284436286cb072e 0x1e6c3d18419092a 0x6e4157879f0f5e) (w 0x1ed415e82bb16a2 0x1e8401887b70a9e 0x3841454023802e 0x8260018603038e)) (q (w 0x30431f8061027d 0x1cdc46a868b0ca2 0x284430984170822 0x8c3dd82090b8a) (w 0x1e6c3d185590ab6 0x10401887b70f5e 0xaf415d8b510372 0x38c15780170f42))) (q (q (w 0x10422089128083 0xe415782930126 0xb8400087ad0efe 0x35409d403984ee) (w 0x1eb400b87a10072 0x10605982ac8073 0xe4030c263050e 0x2a9a01cc0170f42)) (q (w 0x8c2e287bb0b7e 0x1ea420389131422 0xa1c14280b7035a 0xaec15e877f16a2) (w 0x1ec430482af057e 0x5c3d082630062 0x98c52682a88047 0x1eb401180170f42))))) (q (q (q (q (w 0x294c4c340238002 0x18e405240c18832 0xabc15f829313de 0x714026804905c2) (w 0x25345a881e70386 0x5c3d08285020e 0x1eb401c80310f6e 0x2a045bc40498f6a)) (q (w 0x1eec08d873f0392 0xb8406081f7027a 0x1e84132829f0f72 0x1ed42a787b1002e) (w 0x1e7c02480310f6e 0x1263d680010072 0x13c40da8a87171d 0x13647385f70f66))) (q (q (w 0x99453a802b050d 0x35608d82868183 0x1e9a071c02b0356 0x2e3c1d087b30eee) (w 0x92c0e484070e7e 0x32401682e10f52 0xa14145829f0236 0x78c0ec868101c6)) (q (w 0x1ec400b87a10092 0x1edc00080390046 0x27d2000c7ad0062 0xe8424b80239436) (w 0x9402786808073 0x20fc0a68b030862 0x2d3c3b685430686 0x15fc00b87a103be)))) (q (q (q (w 0x147c46782568093 0x4f608d82848277 0x1db425d413f8f62 0xdfc186834309de) (w 0x8ac0ff80690702 0x7162c081d1044a 0x1c1448e84990bd9 0x1e841df822d0b1e)) (q (w 0x8261fe84f1002e 0x96601887230f6d 0x96459688f70389 0x240c11c873f045a) (w 0x6cc2c0822503fa 0x71600b87a103a2 0x2d4211ccb570f55 0x5c3d08107129a))) (q (q (w 0x3140b9825284ef 0xb8405683eb01e6 0x1e845a882bb04fe 0xa92062c031002e) (w 0xefc0fb80f50d56 0x1e8414380c5057a 0x180c0e38605002e 0x3160188779036a)) (q (w 0x46c3d382590411 0x1de427081c7018a 0x1edc00b87a10f62 0x31630186050062) (w 0x1eac2d489c90ba9 0x38457b83f70012 0x24cc374841d0f52 0x162c50486fb0f5a)))))) (q (q (q (q (q (w 0x3243dc87b10a9e 0x182c50440f387fa 0x100c24f87ad0002 0x3d41fe80f30f6a) (w 0x3cc30f87bc81e7 0x1714302833b0a32 0x1eaa079c4f10f6e 0x12ac3d484430dd6)) (q (w 0x100c2be85430a8e 0x1dfa104c3fd0192 0x18441168177006a 0x1bf43d6893f0c1e) (w 0x1ed42a7858b1412 0x13c42c285190412 0x724116833b07fa 0x1e840fe82ab03fe))) (q (q (w 0xd63dc81f7002e 0x1cfa0e2c1c50f4d 0xc43db8103006a 0x7f40ff861f0f7a) (w 0x29d43d881c9027e 0xa2c00b87a104aa 0x3cc39f40358c0a 0xd40ff810304c6)) (q (w 0x29d4142828b045a 0x1e843d882bd05c2 0x1a0201ac197002e 0xab401280b30096) (w 0xcec30240f3851a 0xd40e282098a32 0xd60cb87b709e2 0x3ce00b80f30f41)))) (q (q (q (w 0x17e42d583d503dd 0x1c3437d872b0bee 0x14a437686e911ae 0x1e6c3d1814509e6) (w 0x1ee43da854f0f5e 0x2d41d58680838b 0x1d7a0f7c28b050a 0x240c174429386ea)) (q (w 0xa9a0ecc2bd03b2 0x16b43088255055e 0x1bb4374870d0e56 0x88a14bc4ad0a52) (w 0x11a43d540f381e6 0x3cc0d88681024a 0x18443bf872b022a 0x7f407c83b90176))) (q (q (w 0x283c51282af058a 0x5c3d082651206 0x15fc3da854f0d4e 0x2bda05dc57b0f6e) (w 0xb1c5a840f3881a 0x2d6c57884b88533 0x10fc11a429b8c82 0x240078680853b)) (q (w 0xace2f186c08563 0x10dc24a83f30f51 0x23cc1b9891d09aa 0x5142d6870f0e22) (w 0x91430642c58f72 0x46c3db82e1045a 0x1e843d886b30a02 0xb5e30384f1002e))))) (q (q (q (q (w 0x13c416b82c50f65 0x1e8412a89030c0e 0x2eb427342c5802e 0x171402282c507fa) (w 0xa743d583770c3e 0xc74237830b0efe 0x3e415387b90f62 0x240c22788ed0562)) (q (w 0xacc00b87a10556 0x1b140a289c6858b 0x4c414e8495008a 0x95448187b90556) (w 0x113c00b87a1054e 0x4c40a1877e8263 0xcec30185c50c2e 0x5c3d082ab07fa))) (q (q (w 0x2a0c3af42d7858a 0x49434087a9080e 0x50c3bf84830262 0x181419f85c50c2e) (w 0x23b43d982d70c0e 0xaac153825b0162 0x123c15980170f42 0x602058c2c505fe)) (q (w 0xb840a181318206 0x2c42838607084e 0xa9c3d8848f058a 0x2c600b87a10556) (w 0x1ed40a283490d79 0x185c3d980450f4e 0x181c30285070b8a 0x11f43d582350846)))) (q (q (q (w 0x2c43d6846d124e 0x240c3dc87b1089e 0xaac07c82a704aa 0x5c3d088ed0562) (w 0x6f628981bc8163 0x15bc08d81c91755 0x8d600b87a10f62 0x181c11a81bd0615)) (q (w 0x23b415882a70f62 0x2c431186210bc6 0x15c211ac0170f42 0x4c417042c58a96) (w 0x123c15387b1084e 0xd32098c0170f42 0x11c1c8845508be 0x149c2948499092a))) (q (q (w 0x18dc377891d1486 0x5142d6870f0e22 0x15ac2b287b70f6a 0x1ec4098830b06be) (w 0x9543dc87af0f46 0x171447682b1054e 0x188c2a686210bc6 0x1e8448187b30162)) (q (w 0x8d41fe877f002e 0x1eac4b787a6808f 0x15943d488cd0f6a 0x11c3d681a706e2) (w 0x1ee43d8823507fa 0x153447682b11206 0x5c3d080b10c46 0xc541fd40478f66))))))) (q (q (q (q (q (q (w 0x1ea453683c30f4e 0xa2c2d680c90e22 0x15bc2b280e3028a 0x1ee400b87a10f62) (w 0x8d60138a468263 0xb5e19c83370c0d 0x4c418581bd0c0d 0x1eac15581130d02)) (q (w 0x17143d98047082a 0x240c15382550c46 0x178c47682b10f62 0x5c3d080b10c42) (w 0x286457785ae8263 0x4c41fe87a90786 0x11c20a87ab0f72 0x2c431085c50f66))) (q (q (w 0x1e8448182a704aa 0x1cfa023c7a7002e 0xb843db810316f2 0x1eb44bf879f0062) (w 0x181c1fe81a70666 0x1e843d8830b0a0e 0xb41904131802e 0x14240d6828b09d6)) (q (w 0x15bc2b2811b0976 0x1534023813105fe 0x2c431086230bc6 0x240c15388ed0562) (w 0xb0400b87a10f62 0x382023c0170f42 0x96c34340b1884a 0x5c3d08a75050a)))) (q (q (q (w 0x9cc3bf4131808e 0x1e843d6800108c6 0x99427a41a7802e 0x28607082870142) (w 0x1e8430181a7084a 0x1a0402387bd002e 0x10940508602837b 0x99412d85b88143)) (q (w 0xab402589e284e7 0x2d4448180bb05cb 0x9cc2e287bd09ea 0x5c3d0804707d2) (w 0x6a434086030cd2 0x5c3d08131037a 0x67407182848263 0x180c1f484f504e6))) (q (q (w 0x1e843d881310182 0x1de2098c047002e 0xbce0da81bd8062 0x1cfc17acb9f0f4d) (w 0x1ea41fe842b02fe 0xbde01887b70f3e 0x10743d684630001 0xb8415f877f05ee)) (q (w 0x2d4428481c90f66 0x32419d8031006a 0xa1412d828b01b6 0x5c3d085ff05e6) (w 0x88c018872885ef 0x8d417982f70862 0xcec2ff80470f7a 0x8ec5b242f38262))))) (q (q (q (q (w 0x162409d86fa8477 0x1ed439f854f072a 0x894111857f0102 0xcec27885190392) (w 0x1edc00b87a114ea 0x4ec2848b508277 0x1ef43d3823b006a 0x1a0409885ff008e)) (q (w 0x1e84142825b05e6 0x2c40d34035802e 0x11c3de828b006a 0x31201ac2f30d02) (w 0x31609880350bfe 0x3142ff80310a89 0x4fa01ac0350262 0x8d40d88223046e))) (q (q (w 0x16e2062c0170f42 0x19a41808b510176 0x181c30285190b8a 0x1ef400b87a10b02) (w 0xb9415340bb808e 0x4ee0fe864a8263 0xc0428c81b3174e 0x1e84313813104e6)) (q (w 0x3143408047002e 0x181c01a80310176 0x2ee01a8605006a 0x2ec5a886690c09) (w 0x2ee01a80170f42 0x6a401a8a010449 0x23cc12b40c58176 0x17140a285ad0e1e)))) (q (q (q (w 0x18143d987a709e2 0x3142c0857f0c0e 0x29d414287b904aa 0x5c3d080bb0352) (w 0x5d425440bb806a 0x111c3d5845b0002 0xa5a062c6070c0a 0x1ed42a7812b041a)) (q (w 0x1dfc06286250186 0xa8415f871707c6 0x1ee42dc814d055e 0x1ecc53a828505c2) (w 0x65c35981c70392 0x1ef400b87a10332 0xc43db879f008e 0x181c27886050b8a))) (q (q (w 0x69a062c0350176 0x1a04070817582fa 0x2ec02387bd005a 0x1ea41e1843a8477) (w 0xd0c22183730f56 0x12ec2d685470e22 0x3e411d84ef0956 0x1ee414585c51426)) (q (w 0xefc0ff825514ea 0x9cc1808519027e 0x1e840238605050a 0xc401a8607002e) (w 0x3f209fc627018a 0x1dfc3d3807108b6 0x49408987b50f56 0x6d426f86810a86)))))) (q (q (q (q (q (w 0x284c481873f154e 0xefc15e824503fe 0x1ec409f89a116a2 0x11c3de80170f42) (w 0x1edc01a86070f3e 0x3f606280bb0062 0x1c43a082390f69 0xf8c28c857d0f4e)) (q (w 0x1cfc180830507da 0x2534122822d04e6 0x18944d08b51077e 0x181c3db80c501fa) (w 0x2ec3cf80310c0a 0x1ef400b87a1006a 0xa245534035808e 0x1ec401882bd0576))) (q (q (w 0xa9405dc0170f42 0xa1414380b304d2 0x1e84023803504c6 0xb0c14c4035802e) (w 0x1843d040478f7a 0xafc3d040c5802e 0x299c0d340fd802e 0xac3408a3b0f7a)) (q (w 0x4fe0628285050e 0x1c2c09882bb16a1 0x1dfc07c82af08b6 0x1a0409287ab01fa) (w 0xab406282870056 0x4fc0d480170f42 0x4fc0d48047050a 0x11e00b87a1050a)))) (q (q (q (w 0xa8400b89e90f41 0x3f600b87a1008e 0x2cfc112806b02c9 0x31415880350f62) (w 0x1e8412d8265055e 0x3f415f8207002e 0x1ae00b87a1008e 0x1eda098c54f0441)) (q (w 0x23cc26b84f311d6 0x80c0a285ad0e1e 0x6cc08d87b30092 0x271403581a50352) (w 0xd43dd87b101fa 0x9943dc8255018a 0x12600b87a1008e 0x1bf4035c93f15cd))) (q (q (w 0x1eac1178b2d08b6 0x5fc09c873f0f4e 0x69c279812b0f6a 0x6b434087b3029a) (w 0x3143dd81a50356 0x1ee44e287bd0f3e 0x3f601887b7006a 0x263c10787230701)) (q (w 0x1cac4b588cf0282 0x16ba09cc0310f6e 0xd0c1dc837f06da 0x1c8c022844700e2) (w 0x116c2a687ab02fe 0x4e45738611089e 0x1e7c3dc80350f76 0x5943d380310f6e))))) (q (q (q (q (w 0x1ecc0a680c30c4a 0x1ee44e287bd0062 0xcd209cc77f006a 0x1cac573846308b6) (w 0x2c4c25585ad1372 0x5c3d081390afa 0x27143de80310f76 0x4e63bf80350f72)) (q (w 0x17dc34081750525 0x13a427784f1005a 0xa2c06280350f76 0x1cfc11786f0827f) (w 0x153c3cf817f0e46 0x20a0c0310f6e 0x18943d381410c02 0x5141dc87b3027e))) (q (q (w 0x26e446b85ad0b5e 0x153c308872b0e62 0x3f409c87b50976 0x27143db877f0236) (w 0xc415f82bd0f7a 0xa843dc80491476 0x1ec4023825504ca 0xabc01a80170f42)) (q (w 0x11e279812a8003 0x1edc5a881ad0f66 0x1e8401882bd0576 0x171c0d282af002e) (w 0x11e2e380468093 0xd43dd84f30039 0x1e8400082a681fb 0x7fc5ad412b802e)))) (q (q (q (w 0x4fe5d581398536 0xd43dd81bf0f51 0x1eec37f88d711ce 0x50601887b7006a) (w 0x163a0b2c00105c1 0x5941168103005e 0x5c3d087b10282 0x3f401887b70256)) (q (w 0x8b439188dc805f 0x103417087a70bee 0x1ea4275875f09e2 0x6d4145802d01b6) (w 0x1ecc00080350f76 0x2d6c3de40fd805e 0x10da095c54d0a9e 0x261c3958115175a))) (q (q (w 0x59409c87bd08b6 0x44c092877f0f56 0x96c07c80fd0d02 0xd43dd82a70556) (w 0x12ec3da87b9018a 0x5c3d080011206 0x14c34041138b0a 0x15f4062854b01fa)) (q (w 0xc43db81130556 0x1ecc00080170f42 0xa4c0264053805e 0xa42c6404d81b6) (w 0x1ec411681030e7e 0x15340b280170f42 0x18dc155857d0da6 0x14c25585ad0e1e))))))))) (q (q (q (q (q (q (q (q (w 0xa9c12a89030f72 0x1ecc01887b70226 0x5c3d08001005e 0x6d4026828a8053) (w 0x26e438c80290d02 0x95402984ab0b5a 0xc43db8113054e 0xd43dd802f0f66)) (q (w 0x448187b9018a 0x1ea2014c0170f42 0x12743d587ad168e 0x3e43dd8627087a) (w 0xaac2e28621089e 0x240c3dc8029138a 0x5c3d080350002 0xd941958924805f))) (q (q (w 0x27c1c0837f00ba 0x1bec323896b013a 0x2e4391858b0e0e 0x15f43d987a700e2) (w 0x46c3bf81b9005e 0x1cfc174854d0286 0x4e430f86210f3e 0x2eac1168b3f0206)) (q (w 0x1ebc3cd87a30f62 0x172c2e280c50562 0x96c15587bb0b92 0x1ee401489c5054e) (w 0x1e8400080351206 0x600e8585002e 0xa1c01580b30d01 0x1e8402882a3050a)))) (q (q (q (w 0x1eea00ec001002e 0x1ef43dc80bb0092 0xbe50887ac8053 0x25042e283fd0142) (w 0x1b0c01481db0b7a 0xac34081e30f6a 0x28ec3de82af050e 0x71c0d682bf0efe)) (q (w 0x7e410f82bb16a2 0x7400b87a10552 0x4ca014c2850002 0x2ec2f487bb0172) (w 0x1ea429e8a250f4e 0x269c05b81e70ebe 0x6b43d980290016 0xc415d87b716a2))) (q (q (w 0x87c06481f91476 0xa1414382a9034a 0x7400080170f42 0x7dc08184288053) (w 0xa7c10f803105c2 0x1ea42068b9e8057 0x1ecc3d384ff0ebe 0x3240f1857d0d02)) (q (w 0x94c3db802b0516 0x2cfc3cf803103ee 0x1cfc13182b104b6 0x414f82e10206) (w 0x5c3d087b10052 0xc3439181f0806b 0x1ecc27587a700e2 0x73c3de89c5038a))))) (q (q (q (q (w 0x8b43db802b0f72 0x2cfc12981c90f3e 0x7dc13182b104b6 0xb843d881030062) (w 0x12ec3da8001053e 0xa413287bb006a 0xd414d80170f42 0xc412d82650f76)) (q (w 0xa414f82e103ee 0xd600080170f42 0x1eca026c0f508b1 0x79c20187a905ea) (w 0xd430383fd009a 0x94c3cf873f0392 0x1edc0fb8b3f0206 0x96c312803105c2))) (q (q (w 0x32413182b1053e 0x4014802b0516 0xa63d880170f42 0xa12015c51b16cd) (w 0x1c2447340358366 0xc43db829309e6 0xff424f802e809b 0x5c3d08a751282)) (q (w 0x1343dd8627005f 0x1ef45a881ad0f66 0xaec25585c50efe 0xabc0fc82bf0582) (w 0xaa406b85c30b7e 0xa1c0d2826d0d02 0x1e8453a80c1003a 0x1360148001002e)))) (q (q (q (w 0x5c3d082c10175 0x5c3d0801d0552 0x741544053809a 0x263a00ec0170f42) (w 0x239c38c88cf0bc2 0x6b43d987a9037e 0xb0415d89c516a2 0x14c3dd801d03f2)) (q (w 0x400b87a1034a 0x1343dc80310f6e 0x29a40f5401d850a 0xa8c3d8811b03a2) (w 0x5c3d0801d0002 0x1ec459f81ee809b 0x6ac158825b0052 0x741318681009a))) (q (q (w 0xb82029c0170f42 0x1e8400e805d853e 0xbd2038c001002e 0x1e7c01887b70526) (w 0x1ec4081873f00a6 0x1ecc3d480c909fe 0xa4145802d09da 0x7413186810356)) (q (w 0x1c40e480170f42 0xff417a40a1809a 0x1ecc05087bb0c0e 0x32401687a909da) (w 0xc43db80290516 0x1e7c13186810356 0x1cfc02681c900a6 0x1ec400e80710206)))))) (q (q (q (q (q (w 0x46a00ec0170f42 0x136143828b035a 0xa12029c2590f4d 0x1ef40ed87b90092) (w 0xaa408382c116a2 0x1ed402881d703ba 0x5c3d0801d03c6 0x49a024c5f10002)) (q (w 0x5145af4071835a 0x1e9c03887b309e6 0x1ec408d80530052 0xa7c12d812b0976) (w 0x78c3da82650f6e 0x7400181d70092 0x5c3d080010062 0xa2a024c7a90be2))) (q (q (w 0x7240e186070b9a 0x14e15482e10236 0x6b401785c50ef1 0x9dc3bf87bd0176) (w 0xa7c15f82c1050a 0x1eec3138053055e 0x7740eb80510092 0x74001800b03c6)) (q (w 0x1e8400080290062 0x382000c7b1002e 0x1a1c303401d8016 0x1aca017c50f0053) (w 0x16b2024c5090d0e 0xb0c1544071825e 0x37406f87608143 0x3400887608173)))) (q (q (q (w 0x2ee3b880070ee2 0x1ab2062ca2f0c41 0x2274008800d000e 0x44e0d4828a81fb) (w 0x49e00880070315 0x440068007018d 0x2994249412b90aa 0x1fc2097c0750692)) (q (w 0x16643014133802e 0x6ba0a0c2e10c3e 0x3400382470346 0x13342f285050022) (w 0xb841238a7d0282 0x51600381ae8283 0x68c0b2c011001a 0x440a241758a0a))) (q (q (w 0x17c4585800d0a0a 0xb3416881458346 0x115409741a78282 0x206440b87451026) (w 0x21da097c8210f0a 0x181a0dfc8530692 0x178c2d282d70856 0xc40b486030c32)) (q (w 0x69c287824d0282 0x181c30c81ba838b 0x93428781c50c06 0xa9a0a0c141034e) (w 0xb0430f41a78582 0x71603a885c8377 0x3400880070fad 0x1e84066881483b7))))) (q (q (q (q (w 0x3400a41eb8eca 0x76e44581da802b 0x3400880070d1d 0x4459c41ef9136) (w 0x204c1c9812e83e3 0x15d2097c745091e 0xb6c3d6420f86f2 0x8ee16d80008473)) (q (w 0xdfc18a83491155 0x86414242578702 0x61411e812b0236 0xa1212cc85505c2) (w 0xaf409581a903e6 0x5c40986250576 0x964244823b0fee 0x204c244823b0fee))) (q (q (w 0xbf43ba4259802e 0x79a13bc2f105de 0x152a144c6a70a7a 0xda447c429386b2) (w 0x99c1ff85c2852f 0xa66229849684cf 0xafc4f784630f15 0x109430242b1855e)) (q (w 0x170c3f083ce8587 0xa661d0829885cb 0x1882174c27912c1 0x1d442742f38bae) (w 0x2e3c25d84ea85eb 0x7dc0ff854685ef 0x192c1d58ad08617 0xc460d98b03050a)))) (q (q (q (w 0xc4e3bc827b154d 0x1ca218bc64b16e9 0xc6e4a58b150676 0x82656185e50411) (w 0x28b218ec1a901a1 0x167a190c5e30a62 0x1940a443238db6 0x240d8831680cb)) (q (w 0x10141c9885e8293 0xaaa192c495092e 0x61c57341fb83f6 0x224c0c3c5c70786) (w 0xfea195c25504ca 0x112a171c2e305ce 0xe8445f42e787a2 0xcc62b48546865b))) (q (q (w 0x1d6a191c50f0645 0xc961928495080a 0xcce3cb898915d5 0x118c461897515d5) (w 0xc8a192c3250666 0xe443ab4323849a 0x284a199cb730e92 0x46c19ac3bf03ee)) (q (w 0x268c0f9811a867f 0x101445e4347830a 0xd3624b84950742 0x1fbc231839715bd) (w 0xe343a88791113e 0x2ce425e87d91072 0xd1c0f9811b020a 0xd1e0c2826504b6))))))) (q (q (q (q (q (q (w 0xa9c15682df1291 0x8640d1818903ba 0x6141a382850352 0x8ec01880971202) (w 0x5a40bc8171134e 0x7cc59f8b44868f 0x96c11d87fd030a 0x7ce4d388371116)) (q (w 0x76c0d4823b0ff9 0x36c3eb894f0576 0x7cc1438285129a 0x7ce0b48347134e) (w 0x1264229839310a1 0xcec2154347892a 0x181430183e7069f 0xd5e22988e086ab))) (q (q (w 0x49e0d1800d024d 0xd76008800d0251 0x7ea0f8c8a103e1 0x14e40f341fb858e) (w 0x1b3c0fd844b00aa 0x45c31082a90c46 0x7ee20a84730592 0xb2631283590a8d)) (q (w 0xc1c18484831259 0xaac0f1829a86bf 0xe445798a8486c3 0x1d74229874c86c7) (w 0x49c1ae82ac86cb 0xd9e4b588fe86bb 0x17da1b4c1ad01a1 0x63a1b6c4c50982)))) (q (q (q (w 0x99406082e5129e 0x3040c782e486e7 0xb1c5c9418f84ca 0xde608d8a9286eb) (w 0xdee00180050251 0x286006811b0141 0x521aec50506b9 0x141200ac0070022)) (q (w 0x6340d7438984f6 0x253c38e818a835f 0x9cc302438d854e 0xe7647f88b08737) (w 0x19ca1d1cb0d16b5 0xe9642e885f080a 0xea642c854f10b5 0x3400380110d29))) (q (q (w 0x1c0088692875b 0x114c43f43af801a 0x7e403643b79172 0x1f6a1ddc6250a86) (w 0x1e403e83870716 0x1e61c1837d086a 0x183a03ec5db0c05 0x120c31141118222)) (q (w 0xe1e0fb812686fb 0x251c14d824d0a09 0xb4403b438b8582 0xf1e03a8752878b) (w 0xf2645588ff0ea9 0xf3640f88ff0e89 0xf3e16882cd01d9 0xc1c26483b10b39))))) (q (q (q (q (w 0x67412943d78606 0x18941eb43d98332 0xf6e0e1828a87af 0x14a1eecb2d1045) (w 0x36c568812506ea 0xb041c68169128e 0x8bc3a44053934e 0x10f436c437590b6)) (q (w 0x26121f1c33503fe 0xc404b43e582d2 0x5a41f5c23b07cf 0xf8c36f43ef9756) (w 0x1fec029828b0386 0x1cc1328b710272 0x1d0c04b83d9071a 0x1fd43fb88050f06))) (q (q (w 0x411d80310ffa 0xfbc0bc816905be 0x14e1f289a702e2 0x3b43128a0d06b9) (w 0xf8e03a874a871b 0x157c1af83890c3d 0x150c14f8a9286bf 0xc0c26484cb153a)) (q (w 0xaf40ba80ed0346 0x28a181c6250576 0x7ca051c71d129e 0x189408d87cf128e) (w 0x110c18541f384b6 0x123405181f314d2 0x269c0b4830305c2 0x7ce029862507ca)))) (q (q (q (w 0xc0e17683590325 0x78c164820f00ad 0xc41388193024a 0xc0c0cb86250582) (w 0x64e27f89a7091a 0x1d0c40382d31411 0x4941b0420f8476 0xe8c2a6820f0fae)) (q (w 0x8ec04b420f891a 0x3d4303820f0593 0x70c0518a750516 0xb84116824d0392) (w 0x23c1f289a70326 0x65c27f817902d2 0x14e02981f30332 0xb82047c0f50515))) (q (q (w 0xd5431040a3848e 0x3400387d28327 0x2c5406841f38022 0xeba107c1ad0a12) (w 0x106442f4247913e 0x21ec0f943598ed2 0x50e0a1862283e7 0xe4c3ad84190e75)) (q (w 0xd6624a849706b2 0x120c097836f0661 0x20543b283ed080e 0x7dc19a86230c3e) (w 0x59c170815903fe 0x14c31282d102d6 0x5c245848f040e 0x46c09381a68663)))))) (q (q (q (q (q (w 0xcc413782c1128e 0xf4c0974331802e 0xf6412d835f0282 0x59c0ae816b050e) (w 0xcc40ce82cd05c2 0x123c1038053002e 0x5741ed43318916 0x12d4068435f85c2)) (q (w 0xc5440f81ad09de 0x101c0978b81061a 0x204c40a876500ea 0x59c0b582c10e8a) (w 0x5c198819906be 0x123c10380530c4a 0x1d4400a43318916 0x122c2178372802b))) (q (q (w 0xcc6198823a86c3 0xe263be84191185 0x21821d7c4630f2d 0x25d21edc78908c6) (w 0xf9624c849508a6 0xe261ac84530711 0xfb63be840710e9 0xf921d7c3af1185)) (q (w 0x29d401443898712 0xf960cc81c30392 0xbc41778a250051 0x66431283230a1e) (w 0x22da191c19b032e 0xec21f7c8bd14e6 0xb540fe85a102d6 0x2c8c2158279060a)))) (q (q (q (w 0x1814301801b0676 0x184c30a85c50a9a 0x131c006401b855e 0x63c4a682e50576) (w 0x122c217826506c2 0x214403a874c831f 0x56419a804c86c3 0x99455343b182ba)) (q (w 0x5741d8828b050e 0xc8e0cd81990646 0x15c185851d0f89 0x2741a181cf00b2) (w 0xe4c03a837f0422 0x1d141e681a5036a 0x5ac116828b025e 0x5740af815900af))) (q (q (w 0x268c245862505c2 0x1d94203881302ce 0x2054247820700a6 0x12d44c080d080b3) (w 0xcec1dd851909be 0x153c30286031042 0x244c41185c50a9a 0x164157801b1422)) (q (w 0x19ac323896b127e 0x125436886c50d8e 0x1d9440a8785080e 0x81c02986251052) (w 0x123c0b389af002e 0x266200dc23b0916 0xec4145833501c6 0x6c4d1815d02b2))))) (q (q (q (q (w 0x15a00dc23b040e 0x5740af815902ce 0x2074245862505c2 0xeea02bc8151026) (w 0x5ac09783cd096a 0x2b9c2a6882502ce 0xf4c02b82af0c2a 0x191c33588151026)) (q (w 0x24fc362896b0da2 0x20a42298a550d8e 0x1d9411d848b102e 0x209c247820700a6) (w 0xf5a02bc01b002e 0x3b418384cb0122 0xcd4129825b0a0a 0x5740ac816b050e))) (q (q (w 0x166245862505c2 0x1f4444083971105 0x20c4442878d110e 0x1d6c1ce88728123) (w 0x123c10380588617 0x7c202cc0570476 0x29540c786c700d6 0x1fbc05d8105135e)) (q (w 0xabc15d82bd057e 0x6c245805700b2 0x8ec247820700a6 0x8ec0b382d48037) (w 0x1e202bc1970332 0x221c43a88611396 0xd0c30a87ed114e 0x2d9c2cf854b0a9a)))) (q (q (q (w 0x21841d4861480b3 0x95c12483c680d7 0xac443640798792 0x24403c887510de) (w 0x30c035830b06da 0x9940a680590666 0xa2c14381c7053e 0x65c16f815d0762)) (q (w 0x4544b582af0336 0x235c363893f0d8a 0x122c4d784950d92 0x15c15f832307a6) (w 0x6c0b5835f0c4a 0x123c10380530476 0x21cc07286128037 0xcc400d405790ea))) (q (q (w 0x16658585048037 0xedc440822f0305 0x63e304845306ca 0xb341e7850512c5) (w 0x3162eb82f3018a 0x252c2e985130855 0x14f43a34257962a 0x1adc0598269144a)) (q (w 0x189c14380e10016 0x174a134c2650182 0xcec179842b079e 0x175c58a894b06aa) (w 0xbce0ce83c48563 0x5342bb855f00d9 0x22ea036c6f905e6 0xbce45f888106ae)))))))) (q (q (q (q (w 0xcc614284e50b85 0x181a1abc1ff05c1 0x2dec1a3436d89c2 0xd641c48365110e) (w 0xd940c7832c868f 0xa120c7c499092a 0x1b0a0eac19903aa 0x6c37c432d89ca)) (q (w 0xd9600d8a9486b3 0xda21c4c017104d 0x12fc1bc43698332 0x41a1cbc9a306f3) (w 0x1384014410784b6 0xe762018627020e 0x1464180833b1581 0xea6549825b0052))) (q (q (w 0x46c07588e71135 0xec612d8247020a 0x23c43ab8b9911cd 0x66401743bb8eb6) (w 0x28e16880a2878b 0xac21e3c2cd13c1 0x2b721e4cb150a12 0x175c3bc43cf85a2)) (q (w 0x2a4c0e182e087af 0x27ac1e743f1850a 0x9aa1e7c2d10ace 0x71c4cc8a93000a) (w 0x181c30285e501a2 0x9ae5c38816800b 0xbbc35b80c10315 0x1442c1853d144a)))) (q (q (w 0xb0448182650552 0xa2c0e1811a87e7 0xb044a38bab050e 0x10061e2839687ff) (w 0x289a204c1ff04a5 0x9f4170441181ae 0x7244eb441387b2 0x2a9c0684415832e)) (q (w 0x1a7c06844179346 0x70459344199526 0x23a20dc8bb116a 0x312047c94b07ae) (w 0x16ec1a882ef08de 0x142428384dd0842 0x2c544a585d7011e 0x11f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1294366),(2,76473745659171570814763182),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,810742502202146832),(11,59),(12,851283145387196566),(13,14966071343),(14,711652314142826630),(17,13023964328121953026096),(20,1135044011537268916),(21,41875712501565594377366083961204605096),(23,9298280542513910939817),(24,1974430),(25,1089973376486088873),(26,15503605935),(27,68915929897006010752950418),(28,37783101309056312685232145),(32,842270998262898835),(33,71938244391988391299891338),(34,1090000867967975594),(35,309521584070648513799190446118),(36,9298280542513239851177),(38,1040456870798917782),(41,123160269013145),(43,114857251139428675880665148),(44,810746350761476216),(45,71939498833651193173369000),(46,102816351125675),(47,136905372426419),(48,12550750355),(50,4807475826508591366795195292188810),(51,264946674421302464850402918414),(53,114857251103395480815124540),(54,626472622208528154500923867310),(55,10671095886),(56,37783212025555599678210098),(59,76473708765689468830515373),(60,55500015477363435164472427227260772399),(61,37783396497493886268317721),(62,136905507012789),(63,12322888959833724805134),(65,788217355763310608),(71,76473745663680669544120473),(72,480520577804869152488502464718436513300568),(74,1094501165839032494),(75,1135039062526509102),(76,1135039059170943022),(77,12148064403),(80,76472970648190606449524875),(81,16980517037),(83,2535581007247017775380336434397201),(84,276898478962457506218146157910980581873304172916654105),(85,837726161378795578),(86,846779546229465235),(88,75263934283211826116313222),(92,716155913770188824),(93,810742502202212376),(94,1121530463741403286),(95,3166841946425577600608726120151796729356886022),(96,16308985991),(97,76171182144862937689718954),(99,80273610948686),(101,1094496767389868207),(103,1049431082355728518),(104,133053390684326),(105,1135043461781430389),(106,1026923530921771158),(113,1026923530921762951),(114,1135040155125456982),(116,39549157744366023161490262293113553030),(117,76171477310752275358351477),(118,124806650757288),(119,8781677098768713244814),(121,103367622207080622914215958),(123,36574175471427282383609873),(126,1053941280395296874),(128,8486529193589360418918),(129,1026923531391606929),(130,1116991675178483832),(131,128655411290286),(132,20280677075272578413384448996602813945916785139734),(133,299616249703458678613349752861),(134,56523739179598271273353350),(135,707150362641645626),(136,1562817797959811164),(137,11745435798),(138,3383643),(141,1026923531391565992),(147,1026919682631098536),(149,98967590600782),(150,125903880405126),(151,4746623645332425949806445384384559),(152,2535600817009057893946719939739696),(153,12483674158),(155,1135041812513841332),(156,626472622208523650349258932401),(157,8781501455634198216843),(158,1026923530921771174),(159,626472622208523650349258989748),(160,16980582641),(161,1139540460714565787),(162,136901278662824),(164,1071979318673268871),(166,16242229475),(167,138550143336572),(171,71938244396500787288752267),(178,8412589094907258699944),(182,1441853),(186,125356406571176),(189,37783396497493886536753177),(193,37783101309056312416796689),(194,12550791341),(195,309521584070553929409848901682),(196,873790146729820294),(197,873792345753075846),(198,873796743799586950),(199,7140032174809371055856118278062127),(200,111227595380447470716043281),(201,9335174031759700885656),(202,873797843311214726),(209,107214464712872),(211,139100771729578),(215,106662426919046),(219,76473561164708137047490754),(221,139104597409979),(222,1121530463070249118),(223,1008926170479853643),(224,9298249016208954138736),(226,1089933785140699151),(234,9298276039463569604777),(236,1139547060938694829),(237,1008905284121591904),(242,11141374107),(243,1053937981860438154),(244,1053944578930204810),(245,837756402310529047),(247,1035926881885814886),(248,1089970077414260850),(249,981883686357368922),(253,9335169514413695025309),(256,103365838463143),(258,16979976365),(260,9335174029561080225960),(263,9335174024610325102761),(268,102816485335207),(272,2454458798891753094050231674617904),(275,12617900201),(282,1171591),(284,123155906297903),(285,1294383),(291,1080962878159519856),(292,100949254004974105169363023),(295,74962256325246109491724454),(296,5111783788315420822729688700616904),(299,76473745663672971955609752),(300,15101321294),(304,136904567423128),(307,16309305491),(308,8966117521756133769368),(309,8265123232005697019962),(310,116009685147786),(311,837768498281513018),(312,9298240007917838819515),(313,1135041810500378803),(314,626471110534659224960098320523),(315,138555110088899),(324,1076485117055426698),(329,8781708649257690808459),(331,2515288693821595332952751874785324),(332,12987070839973862924305),(333,626472622208523650349258932396),(334,547230857286301562250231775387),(344,9335174031209944907928),(345,139104932831445),(348,846779546028163211),(353,136905574064281),(354,594283158688024219005331275946),(356,1135039062526509214),(361,1117015864567865390),(363,16711819465),(366,213858904293406),(369,188022327369750),(370,1094498968896159890),(371,73148129640482377456369810),(372,132503299317935),(373,14564253830),(377,5111766455642827532638136832811030),(378,47282154250255),(379,1089998668676251814),(385,8670956114573656211590),(389,827018908129600988871389732911),(392,1071983717927747759),(393,623997044361407791260415451303),(395,8781654588467090677926),(396,12322888955985366491143),(397,9335174031211019157681),(398,1089973376486072489),(399,9150422813659485626426),(400,42041886293353041827052630464945422555),(401,9298280532064926507167),(402,106394770402078996147478615),(403,15772401839),(404,34155069318466083049578510),(405,37222177135793844764249433385017729084),(406,131407344853159),(408,1094506116594417842),(409,131951059804241),(410,12550774938),(415,1026923531391533210),(419,106394770402113081545195617),(422,106394622792065170369339409),(423,1049461873043996824),(425,16175055023),(426,1121530462668038296),(427,15906341037),(428,132506654089263),(429,119860459298954),(430,564566551271195428713596698780),(431,122608164348063),(432,981863889644150799),(433,4169432588352093806640),(434,132506922524719),(435,124825391341386644368777233),(436,133056410632361),(438,1121527714358689959),(441,1094494568836456594),(442,1080943080641011759),(444,8892366596799175442600),(445,981871590655615111),(446,626468994766882928522834706588),(451,1026919682966642856),(452,16644522104),(453,5132063721132004171058664059576492),(454,4766918444009020891253568657670300),(455,623992812530662258855233314955),(459,9187564042673940971688),(461,9298280528218313679027),(462,623997044361367254462971101351),(465,9335169527061367193779),(466,931005871872209212542932410446),(467,9187577552375861838018),(468,623997044361407791257663946920),(469,1071953480082710663),(470,8412526040113757782044),(471,9298275991627162722397),(472,511826555561595491127575790114952745123928),(473,131955691233424),(474,131956429430928),(475,9298212975316300472413),(477,511826555561595491127575596415083153596432),(479,12550799533),(480,1860030631871299598),(482,1135044011537342633),(483,139102986346675),(484,9335174031210415128728),(485,1117015863091470423),(486,6774894316258092907795318414196783),(487,9335169527061300019373),(488,133055135768722),(489,136354475475033),(492,1080963428250927248),(493,1134992874514653262),(494,911196411325873973292039536657),(495,70428415436174596618125454),(497,648565630643331087),(498,1135044007845830825),(499,1135030263077912622),(501,138553498910878),(502,1134990677303369817),(503,41210936227030990205996169461087469616),(504,126456455119022),(505,76473524289240435787260078),(511,139100771680406),(512,76171514204273961774571694),(513,15772475614),(516,8855504605810728960144),(519,8191340772507713495199),(520,12147957907),(521,1103513862249234576),(522,9298208454129453703324),(523,76171514204273412018749620),(524,8929260061856380600488),(525,7505115548279785466268318564147250),(534,136354476007576),(535,16308756627),(536,127005338452110),(573,16617195862012035674647215093927985158),(575,873789597309591690),(589,127005405601958),(601,1058442130840871051),(603,11946827945),(604,1117027414004367540),(605,16242262243),(607,16174768301),(625,16443154598),(642,1026919683100868776),(646,12765628834750780792858),(650,3579082729849721864214),(652,1080992019110232232),(654,1026915284316053651),(674,1121530463741403303),(696,1080994218401956012),(697,1135037413930401964),(698,1135039063399170220),(715,122058408583335),(717,6457112613807734317202),(729,9298276032309361516649),(731,7785314220860045983895),(742,977367990692626566),(745,133605831155925),(755,12323505966728113422350),(757,9298276039463032750258),(759,134706416476306),(761,37783101309056311880015901),(768,76170591776981236353024093),(789,3579064711052628901902),(790,14315123789751604543522),(792,1094501165839007912),(793,15089887040847405711394),(795,3481969),(803,3547409),(805,1071953480082833547),(807,3416349),(811,14020088509750529400861),(813,3547423),(819,8228094636420488282251),(821,3547439),(824,579413066993516285054074077322),(833,14647165200672710262850),(837,15052993570294320398402),(839,1035908187906162790),(840,1089951383434608754),(841,1080944184179867760),(842,702641815480746012),(844,711652314142883983),(845,1116972981198831736),(846,123709353738286),(850,71939720181062681064751242),(851,16040878255),(854,1053922586415644778),(856,299615645461891783585207615510),(857,136904701575337),(861,12765709898993713274909),(863,1053937981860438159),(865,15705358563),(870,16712106073),(876,139104060407995),(879,810743601982406702),(884,3383659),(888,37783212016548399215509552),(892,16175128798),(897,284757342233196325944452268046),(906,86867861291024),(910,1458311),(911,27808651518889292021841934),(918,1080992019110232231),(947,32342344757422828875292686),(955,31133418919791602235465750),(956,1121530463741853863),(963,539798683541831705747122258066),(974,9297942706013082640430),(978,34155954870290006558760982),(994,837749804301860922),(995,27808651554922487624187926),(997,8265123215508995563547),(999,98967590600790),(1001,981864992377716826),(1003,1008886590141939808),(1005,2028466291749516060052333485178886),(1008,133605831123122),(1015,1135006073687965820),(1047,80273610948694),(1049,1134987379708313724),(1056,12148007059),(1061,1008885488952279121),(1122,8264925050529462878257),(1123,13429788191944845393964),(1124,127558382452825),(1126,616567287988934789903635005634),(1127,3383655),(1128,9150621011627119288416),(1130,2535581007851665260734022372622370),(1131,3449209),(1133,3088753),(1136,34760196396652087829258262),(1139,13872496542763753201752),(1140,3529394313283061414276745283158033),(1142,103366643761299),(1143,1080994218401956011),(1146,783713756471443502),(1147,3023183),(1149,1058448728514674830),(1150,16308986006),(1152,11745304711),(1153,133603280773290),(1155,130857723322563),(1156,1585329197751664657),(1158,12322816898391328563207),(1160,103914385932346),(1161,4612172460519363936285),(1163,76168193357941247314985006),(1166,3514721),(1167,3481935),(1171,9335079445721964413122),(1173,37783396492990288788684829),(1175,3449175),(1176,132507124932784),(1177,3383639),(1178,1540145),(1180,26599578125322072902254606),(1181,8781442908839042203787),(1182,2892119),(1183,3416445),(1184,1121529912374952103),(1185,1040456870933176495),(1186,1135006074023149614),(1187,16980418748),(1189,139104933011672),(1190,12550815917),(1191,103366643826827),(1192,67706745750898610778406958),(1193,716150965162065966),(1194,579403998942969938275937820730),(1195,8781708627814328426662),(1196,8191142586083341156491),(1197,8191196638075298168971),(1199,111225787599529900205940815),(1200,16174776495),(1204,1544798451580813394),(1205,3383631),(1206,2892111),(1208,3416411),(1209,16980025520),(1210,1134986279256858705),(1211,1058442130840731787),(1215,127558852591791),(1216,12685058214),(1218,12483674270),(1219,114852565094406983399596124),(1220,702640713217220636),(1221,8929260079443331440723),(1222,130857387450534),(1225,103375480398452784789372942),(1226,783706608773414958),(1230,614091106047893552814687125672),(1231,130853629141134),(1232,12550840490),(1233,2040037),(1239,1135030266030686301),(1240,29319845686895725909368849),(1242,999919524134936651),(1243,67707926414583520707149968),(1244,3383667),(1247,1697925786780926012),(1249,16616688715103144019930474951534026758),(1253,1135033558256771143),(1256,1071952929991278727),(1260,14020088509751603503133),(1261,878300895263449260),(1263,136905506881717),(1265,1071960626908471438),(1266,139104597278907),(1268,139100771664026),(1270,122060489121946),(1271,14020088508102268911676),(1274,13577366650333239574576),(1280,136903694622889),(1284,4169450602750334599185),(1288,4612208489316382900253),(1289,102815948423322),(1295,1094503914617913483),(1297,999919527894032538),(1298,133605831098555),(1300,1058449279075721355),(1307,1508759207657799760),(1312,134156727894203),(1320,1085498367583994025),(1322,1585333595798208537),(1325,136905574064351),(1327,1013396787711590534),(1329,1035925232752582790),(1332,129205167038618),(1335,9298244509318174679241),(1336,70730351792736861997449354),(1337,309519165923789313520106602544),(1338,16308986022),(1342,16174776489),(1343,37783212016548400826384464),(1346,1585329197751697487),(1348,15101018286),(1349,4169450606599229603919),(1353,126455783997608),(1354,16175161566),(1355,4612172460518827057181),(1357,623997044361407791259610415304),(1359,1139547611231781084),(1363,623997044361407791260415459495),(1364,136905372786904),(1368,14020647011082119643196),(1369,6420115518126182506542),(1370,1878135743177392220),(1375,4464634540575601393744),(1381,139104932790453),(1382,1062978719843696715),(1383,14564253847),(1384,873796744135131270),(1385,1080992568866226350),(1388,133603280773274),(1389,9187564044322335940742),(1391,1585329197751697425),(1392,1359923),(1394,1589832798117167152),(1395,14020088512500852293692),(1399,3039575),(1402,4169432588351825117201),(1403,12618090910408166268950),(1404,12618090910408166268998),(1409,15503581334),(1413,1876088),(1418,139104933011688),(1419,106663769268362),(1420,87421308977238),(1421,599230082477696399194557923467),(1422,8191070525739718754390),(1427,13651113095330943262770),(1430,13577312602188029493265),(1431,3579064711052628934670),(1432,4169401058206027431950),(1434,12322934001327489499150),(1435,102261024309272),(1437,139104060137565),(1438,1026919682966675591),(1439,68915929865480813361356946),(1445,846779545692659851),(1446,71938244450550581296488618),(1449,1661872248267030542),(1450,309519165923712745178675937294),(1453,9335169527061367193780),(1457,97867676196999),(1464,32342344752912628822712334),(1472,3579064710502268674062),(1473,15503966383),(1476,8634076146023963771018),(1478,986391685037899935),(1482,131407076417707),(1484,9298248963432396005392),(1485,16175194339),(1492,13577348635934797389872),(1493,16980074672),(1495,139104395681961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6a062c22f15e9 0x23c313435182f2 0x34136408f8282 0x189c4a681070662) (w 0x99414384031616 0x17aa136ca75035a 0x29d4313810709ca 0x261a198c40304ca)) (q (w 0x1a4434a86ad08c6 0xeb21ebc8330d26 0x101450843ad8f22 0x21ac20fc5c7083b) (w 0x108645988af0f26 0xc9443083670d89 0xd9e45983258eba 0xde2211cb271135))) (q (q (w 0x2e021bcc2c1128e 0x205403a8315080e 0x1d1400b881f1026 0xd6400b8765002e) (w 0x25d42318988884b 0x10a60b3823a884f 0x10d639e83a10f29 0x208c11784630071)) (q (w 0x20a43a288210f0a 0x6c2018429002e 0xf344094039884a 0x101c40a4429902a) (w 0x25b4484443b8eca 0x205440983cd0876 0xe400b87451046 0x104c3014039884a)))) (q (q (q (w 0x3143ca43cd8052 0x31445f44258e7a 0x22fc2d9843d8eba 0x8ec0b580388883) (w 0x6bc0da8b168073 0x8ec0b480388887 0xb5c2b985a48073 0x143c4a0842b05fe)) (q (w 0xe5c25f8285012a 0x23f42f587e101b2 0x1be454a81071736 0x1002228c2650c4e) (w 0x23843e944018df2 0x37406486911632 0x7160e2875888ab 0x71447082f50e95))) (q (q (w 0xfdc1f141c586c2 0x1b144b5893306fe 0x11241dc84990686 0x113c30083db084e) (w 0xc5421042f5891e 0x73427883a50616 0xb7c08d8281007a 0xab41808309055e)) (q (w 0x288c02a8485171a 0x272c1dc844d088e 0x25ac06f851507f2 0x1b2446b86c51266) (w 0x55401c82f5092a 0xf4c00d81670192 0xf611d8169091e 0x1f3c02b824d02d9))))) (q (q (q (q (w 0x1254363893f007a 0x27b408381af05ea 0xf4c1ac8167152a 0x32425f81690802) (w 0x11440aa80dd01be 0x81c247823b0072 0x2a4428403d8036 0x216442e87690f92)) (q (w 0xfe4171898b062a 0x2dc442742e38a2a 0x1d2c3c5886d10c6 0x45449981c505c6) (w 0xb8e24a86c51372 0x2e2067c1cb019d 0x15e452840b981b2 0xb7600b82dc8397))) (q (q (w 0x522080c89b0201 0x6741e741498c4a 0x2b605a80ac8613 0xc42024c1990091) (w 0x189418b43118b02 0xd860a083c4862f 0x1da1e2c9311339 0x130c14b4077833a)) (q (w 0xa7614e82aa852f 0x2a9a1e7c01712a9 0x268c18943e39346 0x24643c80908627) (w 0x83a054c0170151 0x26bc171420f8332 0xd6414a8a95007a 0x10041e9816b02ce)))) (q (q (q (w 0x81c00d803908a2 0x32411d8169091e 0x1a6c4958832807b 0xf6a171c6910d2a) (w 0x11241a18427165e 0x134c44d43db889e 0x49c2d682110bee 0x73c0f8810501d6)) (q (w 0x8b4126825504b6 0x12fc17082a90556 0x1b144dc86d10cd6 0xd9a0e7c6c911ae) (w 0x217a1b3c0570c2a 0xe94430430b8616 0x11661c9837e874b 0x2e6422c83a501c9))) (q (q (w 0x152c1a1830b0bee 0xa0c0e6829f09e2 0x23400f8027000e 0x73c16f82bb1262) (w 0x5342bb84bf071e 0x235c362896b06b2 0x1a41ed84950d92 0x5ac090803d02c6)) (q (w 0x114420083d302ce 0x123c103801b0072 0x125200fc23b02d2 0x1fa013c499084e) (w 0x3945cc83a50726 0x13c58d41cd8bee 0xe3c11a818c871f 0x7c35f82ad04c6)))))) (q (q (q (q (q (w 0x1144090816313da 0x8ec103848f0036 0x7e01c84bf007a 0xe14441807910b9) (w 0x13c42d286130b8e 0x10840e6854d064a 0x1b144b5830b06ce 0x24fc02b86c911ae)) (q (w 0x123c4d784950d8e 0x73c15782df152a 0x5ac1ac816300d2 0x7c4d78495007a) (w 0x114420083d302ce 0x123c103801b0072 0x141203cc23b02d2 0x26842a182a70996))) (q (q (w 0x7c40758422839b 0x93412a850501fa 0x73e25f82e1054e 0x79c0e782a1050d) (w 0x1e408e8365020e 0x26bc24a86c51372 0x59c1ac84bf003e 0xe4228840107a6)) (q (w 0x5a424782070036 0x160a00fc03d0476 0xbe40d7803d943e 0x9b43bc85d90856) (w 0x29d406085f11282 0x189c13282a9057a 0xcc45ca85ea80f3 0xab415d862700f2)))) (q (q (q (w 0xa1c21781550552 0x4f203cc26502d2 0x6ba060c049073a 0x4f64f683031636) (w 0x2e458e840708a9 0x2bd43a440b981be 0xd0c1bf885b06ea 0x714489854d0a92)) (q (w 0x1b144b58425087a 0xccc24789af092e 0xff455883ec839f 0x125c363893f039e) (w 0x123c199813d135e 0x3143aa426d829a 0xbcc437430393de 0x63c363893f0606))) (q (q (w 0x9b42c1418f887a 0xa7c06480df01ba 0xb841458285055e 0x3041d483e5038e) (w 0x189c1e684f1066a 0x5a40b5816704c2 0x8ec01c801f00f2 0x986103848f0036)) (q (w 0x3ac1d6854f13b1 0x9b607e82470fde 0x1d743ab8a730ea9 0x1ac1bf80750416) (w 0xd0c02a82ab055e 0x27b417a81af1636 0xe400f80790666 0x1b144b582070036))))) (q (q (q (q (w 0xf4c01386c7127e 0x5ac247816904c2 0x37406f80c902ce 0x5b40c7420b8476) (w 0xc3427584f10392 0x82c4d781c51326 0x25ac19984bb0192 0x9b40d686c51266)) (q (w 0xf4c01386c7127e 0xcd4083816b02d2 0xe403c82610806 0x59c103848f0036) (w 0x66c026801f0476 0x9c363893f04da 0x59c2018335020e 0xe400f807902d6))) (q (q (w 0x9841e982070036 0x5b6247823b02d2 0x78c09e89af08a9 0x59c17082ab04a6) (w 0x29a4247807902d6 0x179a0c7c0dd01be 0x26bc0e781c509e6 0x108415683b1027a)) (q (w 0x63c15782e303c6 0x53406480df01ba 0xccc534820700f2 0xc2c36488d7003e) (w 0xf4c01386c512d6 0x6c0b3848f02d2 0x5b411d816b0072 0x15341b3418f84c2)))) (q (q (q (w 0xb844d78045055e 0x70c09e81e3009e 0x98c1d88235011a 0x63c14381630516) (w 0x1b1c364893f11ae 0x1e40b58167004e 0x5a413083d30036 0x7c0b6848f0476)) (q (w 0x9e01c8a69040e 0x23645e841b1159 0x4f63ad83a107dd 0x22aa0c7c3a10775) (w 0x63c4fa858f09e6 0x29c2046c08d027a 0x2e241e883e1060a 0x7c0138ad2827b))) (q (q (w 0x9e0b682070036 0x26e431b88d70119 0x110436286cb0d92 0xb841e9822d092a) (w 0xa2c12a82a10626 0x1e40b4816b050e 0x4844d781550036 0x123c11d81670072)) (q (w 0x2360138207003e 0x2342218009079d 0x46408e816b02ce 0x23611d8039004e) (w 0x4542048acd0871 0xf4c36280910386 0xa8c189834705c2 0x3e4143828b0542))))))) (q (q (q (q (q (q (w 0x100c0a6848f135e 0x9c0aa8121011a 0x1e40b4816b02ce 0x6c11d8039003e) (w 0x110a00fc207091e 0x14cc3134027801a 0x7dc12d838b16b6 0xb0400d89e90552)) (q (w 0xe2c1534039803e 0x41c5ad81ff03ce 0x7641ff408d8582 0xe40aa811d011a) (w 0x7c5d5823b040e 0x23bc226837c8073 0xbfc58b81e300aa 0x17bc2f1842b05f2))) (q (q (w 0x70c0e486030c0e 0xaa419a812704c6 0x59c160894713d2 0x2360a08bab02d2) (w 0xdbc22180450b05 0x188c159848305f6 0x4641ff81ff03ee 0x2340aa8121023a)) (q (w 0xe40a0862707b2 0x6c24782071756 0x5ac0b3801f0582 0xf6409c40398476) (w 0x187c13d8a928123 0x5b600b826e824f 0x189a093c207024d 0x9340b681270b22)))) (q (q (q (w 0x81c04880a30df2 0xb8411d816b0036 0x1d12051c039003e 0xca093c8231412) (w 0xc24036825307b2 0x6c10382e10146 0x8ec0b58039003e 0x28e2798af48067)) (q (w 0x207c4138745045e 0x5b20c7c0171046 0x2a20e2c18f06d2 0x1b1449981151372) (w 0x1d9440b826b14aa 0x207c41287c3104e 0x5c4108815101e 0x10a2054c48f07a6))) (q (q (w 0xe4c409411592d6 0x1d1408a86c50932 0x5c25d81cb022b 0xcc16682d1038a) (w 0x5ac247816907a6 0x71600f80390476 0x5b20e5c4ad0d1d 0xb441668039038a)) (q (w 0x63a019c01f0066 0x6c103806d0806 0x5ac01c8033003e 0x123c11d816907a6) (w 0x1be400b81148067 0x5041b48ad280db 0x68c28e8026822b 0xdfc2928210804f))))) (q (q (q (q (w 0x19ac4b5881300ea 0x24241d086d10d8a 0x20844118745024e 0x6940a0816b002e) (w 0xb44170822d01a2 0xe408a8419004e 0x8ec4d182070036 0x10ea013c01f0066)) (q (w 0x5a40138115802e 0xb82013c23b0072 0x10a20e2c2cd07b2 0x1264362896b002e) (w 0x100c002833307fa 0x81c0b581c5004e 0x50401c823b0036 0xcb2002c01f0066))) (q (q (w 0x46414682e50a7a 0x240c15481550242 0x160a013c2c104ca 0xce00d8627040e) (w 0xfdc03a89b506fd 0x20543a2812f1026 0x1b14499896b002e 0xccc06481550932)) (q (w 0x59c01981ad0516 0x6c313802702d6 0x123c0b483d3003e 0x63a019c0050476) (w 0x6c313802702d6 0x5a41e9801f000a 0xd0201cc48f0476 0x13c41c0803b061a)))) (q (q (q (w 0x1d4001811f04ea 0x4bc4098443018a 0x207440887451046 0x25ac24783b5085e) (w 0x5c19984990d8a 0x5ac0b380330072 0x1400d8627004e 0x5a41e9842d003e)) (q (w 0x1b2019c48f0476 0x6c313802702d6 0x5a41e9801f000a 0xce019848f0476) (w 0xcc2018a95031d 0x5a40b5848f07a6 0x1400d8627004e 0x1b0a019c23b003e))) (q (q (w 0xd5412b8a9f0a5e 0xe61e485d70562 0x8ec24781690066 0x6c00f80050c4e) (w 0xce0fb81e6800b 0x214a01dc54f111d 0x17dc3908637165a 0x261a036c89511a2)) (q (w 0x191c49f809d026a 0x163437887070dfa 0x1d3c429884b00ea 0x153c2e38207118a) (w 0x1e3c0368403111e 0x171c10388c50e9e 0x224c0b58895112e 0x59c0b488650796)))))) (q (q (q (q (q (w 0x14448816f000a 0x5c40c406d82de 0x81c0368079018b 0x6fa036c00502de) (w 0x247c1c183431636 0x1d418a83f90d6a 0x3743eb886510a6 0x1d3c064815501be)) (q (w 0x5bc54a888f02d6 0x21dc0df8702825f 0x25a41fa413590a6 0x2e24005838e831f) (w 0x4840b1818f0772 0x214c03a8315026a 0x224c44784ad10ca 0x5ac3a78a95025e))) (q (q (w 0x314002816f111a 0x5bc44b88930b8e 0x16aa097c6f9000a 0x235c57c85f709a2) (w 0x1cac39889331372 0x4bc44a41358786 0x5bc43281690796 0x312097c06d000a)) (q (w 0x81c036812f08a2 0xaaa036c00502de 0x7fc29983ff02aa 0xb045ad8bab0122) (w 0x189c048c16b038a 0x140b78207018a 0x41c5d781da825f 0x2a5406282c100ee)))) (q (q (q (w 0x5bc0368207025e 0x23dc03f4077800a 0x63e03a858f025f 0x1dc31380270189) (w 0x8ec002816f00da 0x1444a681e6804f 0x1b613289030552 0x4fa03bc12f1659)) (q (w 0x100c446412f820e 0x83426b413f911e 0xcd20e7c4ad0a52 0x13840608b17023a) (w 0x73c44686271346 0x162c37d88cf0dd2 0xf342a788c509e2 0x225c41b84011122))) (q (q (w 0x1444782071126 0x14013816b018a 0x13c40c740c18476 0x214c425888d118a) (w 0x2a542018891079a 0x63e002874f040e 0x3040c7816b0471 0x3060028865004e)) (q (w 0x46408e84430b05 0x5043138837011a 0x5040e2823b018a 0x1410380270182) (w 0x1a0c1de83f4811b 0x231c30386f507fa 0xcbc0fa836b09e2 0x27c04e8b2d0b1a))))) (q (q (q (q (w 0x25ac323892f0df6 0xc5403f86a90d46 0x4fc429884b00ea 0x1d3c462808d0a3e) (w 0x21944448835040e 0x50444886091126 0x23600280270182 0x236046816b0475)) (q (w 0x3d4134845100f1 0x29d4143894d1282 0x23410380c504ca 0x189a03cc005004e) (w 0x23403c808f0072 0x8ea013c0271346 0x16ea013c02702de 0xc7c40a403985de))) (q (q (w 0x23631b8ba880f3 0x23e40b845b0f09 0x30616582cf0209 0x46615e82bb0209) (w 0xf940d1805902c9 0x7f44d185f10576 0x6640e48028827f 0x63e1ca807e82cb)) (q (w 0x200a03bc39500ed 0x384110802d09d6 0x5f4131816f04aa 0x171c2a782850516) (w 0x4cc04b880b100a 0x70c0e48809100e 0x664116823d128a 0x108445841a38976)))) (q (q (q (w 0x24fc035805700fe 0x125c36286c712d6 0xcac43b40578666 0x15c44a889710ca) (w 0x5e4045838f135e 0x1a411a815b01c2 0xafc14f82a10446 0x344142828b04c6)) (q (w 0xabc0cc80970352 0x15e01381a305c2 0x12b40d28ae100e1 0x200c02385c70a9e) (w 0x201c4058805101a 0x1a64111406b9012 0xa2c14f80b500ff 0xb5403581a9050a))) (q (q (w 0x15c0be817702de 0xb8415781970332 0x1fea02bc0270346 0x1cac5c4893301e6) (w 0xf443b186110006 0x5f42e3854f01c2 0x20343fc80990d3a 0x201c04b880b100a)) (q (w 0x2d406485811012 0xa1414586270542 0xabc02b81ad06d2 0x15e01381a305c2) (w 0x1ae5d488db11cd 0x20bc34d840505c5 0x26fc47340f38fae 0x1c8431b81908347)))))))) (q (q (q (q (q (q (q (w 0x200c20684f311ce 0x171c0be84030ec6 0x25c40587f90e86 0x25141258809100e) (w 0x664013822d047a 0x59c045419180ae 0x77c16a823502e6 0x15fc11482250c96)) (q (w 0x65c0cc80970352 0x15fc4ab41cf85c2 0xe541e041d98352 0x1fdc38c831500e6) (w 0x171c279840d0bee 0x1d0c40187630f3e 0x201c405880d0ff2 0x5fc16a81d91012))) (q (q (w 0x73c0be817702de 0x15c0cb8199004e 0x15c201819105c2 0x64614082a480af) (w 0x55402180b9106d 0xa0c15181628087 0x77410b82150086 0x79415540438426)) (q (w 0x4340aa81908173 0x1d9a05cc0b90362 0x31c35687d700d2 0x21404180870fa6) (w 0x10e02188ed0172 0x5c02180a91031 0x59c4d7816902ce 0x10e013809705c2)))) (q (q (q (w 0x7cc13684050269 0x4043e780eb03e2 0x46c12d888b046e 0x84c1424083846e) (w 0x20c054c2a7010f 0xd341d080228107 0x230c45e88b70eb6 0x2092011c89510e6)) (q (w 0x1e1440b88150216 0x5c00080831032 0x8b412089af0046 0xa142cd82868107) (w 0xec4043c08711da 0xf4c24a86c911ae 0x227c098889a8173 0x46c06988a91142))) (q (q (w 0xedc043810184aa 0x1aa05cc22d0172 0x2234085c54f0b8e 0x225c4498891111e) (w 0x8b41e980b90263 0x20a42a788228173 0x5c093c1271042 0xf4c11681310172)) (q (w 0x22dc0c1875a8173 0x2e444a88c3117a 0x904041817107a6 0x10c170822d046e) (w 0x10e013809700ae 0x27b410981dd162d 0x5c0938121171a 0x20e11681310302))))) (q (q (q (q (w 0x2e608d81011139 0x5c09381170552 0x8b41e981310106 0xf5a041c241046e) (w 0xa0c0ee812301b6 0xec410c89a10552 0x1b2449f88d704da 0x5c417082370d8e)) (q (w 0x22fc484875c8203 0x125424c843508c6 0x90411681270202 0x29fa080c17105c2) (w 0x153c27984630742 0x21b4435878b0e96 0x1014072887510de 0x5c417082410202))) (q (q (w 0x48c5b1895081cb 0x46c15482a70432 0x39444581db1032 0x5c04b82e1046e) (w 0xb8402180570106 0xf2a021c027012e 0x153c1d78a0902e2 0x22f445b875b0046)) (q (w 0x10c44a88731186 0x25c170822d0482 0x16041274023804e 0x12ec01180438366) (w 0x8e013809700ae 0x20e2bf81df0399 0x207c3a280a31031 0x2062051c0171046)))) (q (q (q (w 0x28c072c815080a 0x9c45a64101802e 0x8a08bc57f03be 0x8e0138097064e) (w 0xb84390822d0119 0x171c2a7840d11ce 0x20343fc88030ec6 0x2024403880b100a)) (q (w 0x8b405c8086811b 0x9c04682e1030a 0x8c0be816f00ae 0x61408d80868173) (w 0x23405c88a505c2 0x5bc0be8057004e 0x103408540878046 0x20a44128823103e))) (q (q (w 0x5c4108765102a 0x5f40438389126a 0x3e447440878046 0x1d8c12980cd14d2) (w 0x2363fc87431006 0x23205cc1850105 0x2e43fc8763081a 0x45a046c00105c2)) (q (w 0x202a05cc083046e 0xfe2046c0b9011a 0x1c64055c9330156 0x7ac20685c711ce) (w 0x20a44128823103e 0x2e64138765102a 0x9c085c3270265 0x9c0a68087011a)))))) (q (q (q (q (q (w 0x5fc0b7817d00ae 0x3e405340878046 0x94c0fb8a130fee 0x8b4402880d0e86) (w 0x1e7c40382e1019a 0x10c3fc87630266 0x5fc04384030976 0x9c011817d02de)) (q (w 0x153c489402380ae 0x3ac20e87ee810f 0xaf40ed83ad0f9e 0x23615782bf0576) (w 0x20643c28405010d 0x208440a88291046 0xb3c0b64087802e 0xabc04680870596))) (q (q (w 0x2b7c1a883ca814f 0x185439a891d1226 0x230c44a83af0f2e 0x22f445b854f0182) (w 0xabc05388731186 0x206420f8784814f 0x23440a8829104a 0x30a046c2af002e)) (q (w 0x3062bf82bd03be 0x59c05cc0170171 0x3041c4808d02e2 0x25c5c1814d014e) (w 0x2360118057004e 0x1cc446b88e703dd 0x2ec2a7840d0c22 0x1f3c07587ef048e)))) (q (q (q (w 0xabc15d82bd01fa 0xc7c2e381a2814f 0x2094411881f0a9e 0x5c41088151052) (w 0xe22053c2af014e 0x1b7a053c0a70232 0x2e415d82bd0182 0x1b7a053c14d014e)) (q (w 0x2e609982bb057a 0x29c05c81b30935 0xb7c046817d02de 0x8e01380570046) (w 0x171c316829100f5 0x20243ff87bf0ffa 0x284416e82b5056e 0x1ff43b187830b8e))) (q (q (w 0x52c4b08809101a 0x1ee4b083e680af 0x15c405408d82d2 0x1ec046816712c2) (w 0x9c011808d07a6 0x1ff4495878280af 0x6203dc809101a 0x6a44cf822502b6)) (q (w 0xb7c2bd893100b6 0x1ee03d880a8033 0xf4c03d80190061 0xafc1578023004e) (w 0x35c079401980ae 0x192c14f82830756 0x24c402d81a9044a 0xabc0b483e70af6))))) (q (q (q (q (w 0x9c00c82bf05be 0xf1200cc0570046 0xd4c099402b8056 0x8c013801900af) (w 0x1ee0b780308033 0x9a200cc0230032 0x8e04b817d02de 0x1a9c2f5821914e9)) (q (w 0x8e31382650046 0x9ba046c2410145 0x8dc11e80170196 0x9c00c80230266) (w 0xc7c35888128147 0x2054411881f03d6 0xb82053c017104e 0x2a2c40940a38146))) (q (q (w 0x208c414854f1032 0x1a2a05dc0171042 0x239c1cf83990ba2 0x2ac37d87190b12) (w 0x203c40d81ed0c66 0xc9c410854f0f86 0x16dc2e040ab89e6 0x9f412f8981050e)) (q (w 0xa3c14880ab05aa 0x5fc0f580a70e8a 0x13cc05d817702de 0x208c40f876500f2) (w 0x5c41388151052 0x8c09983270d86 0x29e0518019004e 0x5f400b8087104d)))) (q (q (q (w 0x28c15780a702e2 0x9c0118133064e 0x8c0998b830032 0x2a4a011c019004e) (w 0x189c132857b03aa 0x8c0138057152a 0x6601186f90032 0x27c2fc80e70bed)) (q (w 0x1c1c37f864711ae 0x1c2011c395165a 0x270a038c5c7095a 0x54c04e831901f6) (w 0x172c32d864712d6 0x163c01187070df6 0x19a011c073072a 0x66418e406781fe))) (q (q (w 0xb3c11b82e0810f 0x27e160812e813b 0x1fe416987a50ff9 0x94c0dc80228147) (w 0x5fc3c187630e86 0x4051817702fa 0x1fdc1ff80910192 0x20243f987bf0ffe)) (q (w 0x8b4405880709e6 0x9c04f830905c2 0x200c31380190582 0xfcc3134023804e) (w 0xde2011c0190046 0x6401182c114fa 0x4e410b89a08047 0x8f40ec40918582))))))) (q (q (q (q (q (q (w 0x20e16083090106 0x20c31380911755 0x20e00c8023029a 0x994481821f0509) (w 0x8c4b080830c4e 0x4ca011c0190582 0x20e0118027804e 0x209a048c4b71525)) (q (w 0x18b2051c0170202 0x1d14118823301ee 0x1f0c40f87651032 0x28c41388231036) (w 0x5ac0b4801705ba 0x52c103802302de 0x10140ed40a38106 0x1d12053c7cf020a))) (q (q (w 0x7ac0a881791702 0x206440983150f4a 0x5c0008815103e 0x2ee00b88228157) (w 0x39441340ab8156 0x2ae05580170183 0xc541ca80731271 0x207c40981eb0e8a)) (q (w 0x2052065c0170002 0x5f405d80cb002e 0x8c05180ab02fe 0x32c00b80788197) (w 0x28c01180ab02fa 0x1e6116808c8047 0x20a046c2d90f65 0x27a011c02306a6)))) (q (q (q (w 0x1b401180190806 0x6401184030582 0x1be40118b83004e 0x46c05440198046) (w 0xde1318036804f 0x1b615582c70141 0x1b603681d70141 0xaac15482630315)) (q (w 0x27e0f082928107 0x2860ef82630559 0x8fc051c1a90449 0x2c58d40ab8af6) (w 0x27b45c6808300aa 0x20e15c808280ab 0x32e17f8565036d 0x35e077893b0019))) (q (q (w 0x2022072c2510c09 0x2cfc11240e78f3a 0x153c088850c81d7 0xee01d889081e7) (w 0xe5a07bc23b0215 0x26c207cc6070a1e 0x1e1c0d340fb8726 0x8f428241018582)) (q (w 0x2b640288902820b 0x42e08980d480a3 0x199a088c02513a1 0xe2089c6250276) (w 0x97c02c403985e2 0x4415d80ac822f 0xa1c14280e301c2 0x12fc1b089a30236))))) (q (q (q (q (w 0x46627186048023 0x13aa090c2c1027d 0x48e28486b305d6 0x72093c4bb09dd) (w 0x2c0ab401d8006 0xfe19e803e825f 0x112098c3910c55 0x98c0204135853a)) (q (w 0x44608880e08083 0x4e613182a30279 0x62209dc6cd0f8d 0xa2c14381b104c6) (w 0x4fe49e83f8827b 0x257a091c1ad0245 0x13c424a86cb0c6e 0x52e302860307fa))) (q (q (w 0xd6a0a8caef07f5 0x1c074415586de 0x4740364007801a 0x1b60d48316801b) (w 0x8a2074c0171025 0x1b2077c62501de 0x12743114157847a 0x11ea0b1c2c706ae)) (q (w 0x247c35d8381121a 0xd2c32a865912e2 0x3fc38f8153068a 0x206c3e18785011e) (w 0xe540398017102e 0x5f40bf874503d6 0x96400084871052 0x5dc40a80311046)))) (q (q (q (w 0xa5a047c0170912 0x2cb42c484570462 0x25fc3ed84f1086e 0xc3418783450696) (w 0xe04486837f103e 0x25c431b891f031e 0x19c0a986550cb2 0x5c40d87c3101e)) (q (w 0x60e039839501fe 0x62e244817d03d5 0x62c0c1817f0e89 0x5dc3c2808f0c12) (w 0x26144118815102e 0x9640008017090e 0x26a047c4890062 0x46c1ae81010432))) (q (q (w 0x121c0b182c1128e 0x23c16082270912 0x9c170410182ee 0x1b2013c185044e) (w 0xafc15d835d128a 0x22a44268185004e 0x122411d84870202 0x280425c406d811e)) (q (w 0x27940e2825306e6 0x127424f817f015a 0xc42438bab07fe 0x1b440682c10d3a) (w 0x58c04784890476 0x122411d806d101a 0x24343ed406d811e 0xd2c4b8891f0d76)))))) (q (q (q (q (q (w 0xca432a8659068a 0xe5403981530e3e 0x1e0c3a180ff08b6 0x8b40bb817f019a) (w 0x40be82e10ec6 0x121c3fd806d04b2 0x1ffc01888070ff2 0x406244823b0f7e)) (q (w 0x193c48f890d017d 0x3340a986550cb2 0xe54039817d0ec6 0x5fc07f845b0e86) (w 0xafc05c87830372 0x1fcc3df8101055e 0x1fec3fc88070ffe 0x964000823b090e))) (q (q (w 0x1224036808f0062 0x6a4325808a8173 0x8f40bf8149133e 0x2fe05c84890c4a) (w 0x4060d082bb004d 0x3fc0798a4101a5 0x116c07e84cd1346 0xe341ae80ed075a)) (q (w 0x5dc080824703e6 0x182405c8185017e 0x964018808f00da 0x1b624484870002) (w 0x2bda047c34901f5 0x2e62038499127a 0x129449384a30681 0x3ce51b8248817f)))) (q (q (q (w 0x6a444f818501a9 0x3ee10088ec81ab 0x91a06ac0d50515 0xa140d482bb129a) (w 0x18942c0802282c7 0x58c12d828101d6 0x354020889f108a 0x12c59f822281d7)) (q (w 0xaac153889f108a 0x9459e822282c7 0x96c140816315a2 0x211402080eb054e) (w 0x1a075c0d5113e 0x227c42282bb133e 0x8a003c0eb03a2 0x87410a83170622))) (q (q (w 0x1e0758845000e 0x21140ee821d08fd 0xdc142402381aa 0x8c422889f0452) (w 0x3ec349402381d6 0x77400380230362 0x174142400781d6 0x3ac003821f042e)) (q (w 0x8e19d8518800f 0x79a01bcb530b19 0xce1558033077e 0x125a06ac1e31695) (w 0x29d416a40eb95ca 0x3ee3f781a902e2 0x33e06783df0149 0x2cfc07d816700fd))))) (q (q (q (q (w 0xa2c05a82d501a2 0x21344d185050352 0x19c58d888680ff 0x1d741ca89110f32) (w 0x2b443de8081009e 0x81c0348025122e 0x22fc42680b50192 0x18941508265052a)) (q (w 0x88c430857f1172 0x99401481c9044a 0x6a414580ab00fe 0x382033c9a30a0a) (w 0xccc24b407f8586 0x196c48e81530f96 0x180430987370e6a 0x2041d984a90002))) (q (q (w 0xafc1578069062e 0x3ee027844b05fa 0x297a0a9c2db012d 0x19a0b1c2c9004a) (w 0xbf4568816301f6 0x2a6c09b829f0542 0x144c5d582e101ca 0x65c1b086b30392)) (q (w 0x32412d826304ca 0x171430380250502 0x12c15540678c0a 0xaf40fb81030112) (w 0x19c28283bf030a 0x17344d1802504b6 0xe6a012c02504c6 0xa428c83010676)))) (q (q (q (w 0x92033c25b04ca 0x56c0124085810a 0x297c02980e08113 0xa0412d80ef04c6) (w 0x3960448263025a 0xc9c2c081cb0d59 0x297c00287d681f7 0xb8209bc263132a)) (q (w 0x4120b1c29f042e 0x189c0b18223030a 0x4b4140825b026e 0x396072808904c6) (w 0x4163eb80051329 0x634002816f106d 0x4de07288f504c6 0x1f4c1e181510b61))) (q (q (w 0x3ec3478315081e 0x32412a86270b02 0x2c640c682ed05de 0x9941318691018e) (w 0xe1a07dc13701ca 0x8ac114842b1402 0x4dc07d86250912 0xbf404480e501b2)) (q (w 0x98c0c6812d05f2 0x3ba044c28104b6 0x22411a828104b6 0x40c5d540d99346) (w 0x10240a1818081cb 0xb1c0a083351756 0x26da072c0e501df 0xb045d580330206))))))))) (q (q (q (q (q (q (q (q (w 0x4b606f823a81f7 0x101c3d28011100d 0x200c3fe87630ff2 0x36c06c806d025a) (w 0x994064808901be 0x4b60968088826f 0x201c0818ab30171 0x2e604b8bab0ff6)) (q (w 0x36409b812d0fed 0x268c0728096826f 0x39400d823881cb 0xbdc28480ed0a02) (w 0x364036813709de 0xa0412d82650c4a 0x22401680db01be 0x17bc298861c8037))) (q (q (w 0x113206cc4470892 0x186c1e882ab0a7e 0x36606c82b306aa 0xd5430b843f0089) (w 0x188c190862081cb 0x36415082a301ca 0x189c131826501f6 0x2cfc09c822281b3)) (q (w 0x96c131826511f6 0x39406c809681cb 0xa0413280111346 0x36c11a80df0012) (w 0x366096801b0112 0x17659f805d0445 0x1d8c40480b90ff1 0x268c02e823b0ffa)))) (q (q (q (w 0x98c13280d90022 0x2414080c904b6 0x22406d823501be 0x188c0e480be8173) (w 0x27a40198533070e 0x116c09d40338c4e 0x3fc019814f04e6 0x3243fd81290786)) (q (w 0x400d802d0042 0x1fe413288090d3a 0x8ec09081770f06 0x2e44d1805d01be) (w 0xa040448009046a 0x2d52010c26304b6 0x20141a1839500e6 0x181420188cd0fee))) (q (q (w 0x53c0b2827300ce 0x201c34e800104ca 0x268c0818743045a 0x14c42b840338476) (w 0x188c222837103fe 0x84313803308da 0x36c008801b0242 0x37c11d869d07a2)) (q (w 0x8d405c89a300ba 0x99412d82810012 0x422008c2630112 0x18141d3878307fa) (w 0x53c13982a1057e 0xf440088bab05c2 0x434e88090ff2 0x37c06482650476))))) (q (q (q (q (w 0x2e44d1805d0036 0xa040448009046a 0xcfa004c26304b6 0x2b4a008c009023a) (w 0x96c131815b00ba 0x48c02f800f0502 0x12ec00480030022 0xb041af401b84ca)) (q (w 0x268c008801b0646 0x1d446280768023 0x214c44888650e9e 0x13c40b78005111a) (w 0xa40b580990092 0x12cc53489e900b2 0x9942f8801103c6 0x47402f828104b6))) (q (q (w 0x98c07040118012 0x6e00880090006 0x7241b184091675 0x40c07a860709e2) (w 0x201c3fb8bab045a 0x5f402e87fd012e 0xa0412d8263004a 0x4402f8009001e)) (q (w 0x19a007c01b1346 0x21421882230392 0xa0412d82650052 0x2600481dd00be) (w 0x3a00dc1e30269 0xa2c007c0110476 0xa2c02683128023 0x96c1328505005e)))) (q (q (q (w 0x56419a4021801e 0x61425f82c8804b 0x40c0778b5a8053 0x96c13283bf03fe) (w 0x14c15e819f032e 0x564014402f830a 0x940174029866a 0x1ac40140258052)) (q (w 0xbdc11d880b100e 0xbf4568802d1192 0xa602985c50972 0x1fec3fc82d311c1) (w 0x113c11d87fd1012 0x1534514802913ca 0x6041d1829b03f6 0x72408180c9001e))) (q (q (w 0xb841ff822d0386 0x89c1af8a7d00a6 0x99416089470a0a 0x8ea014c02504b6) (w 0x96c00f81db06be 0x2afa017c029004a 0xe8444d84f3014e 0x34c44580150086)) (q (w 0x8f400384c7114a 0xbc04b80270482 0xa4012825b04ca 0x1436f402785c2) (w 0x9c53e824303b6 0x9e012825b05c2 0x219443b89af030d 0x224c11c88970916)))))) (q (q (q (q (q (w 0x95400fc01f112a 0xafc157802904ca 0x202c073817a805f 0x20343fe87630f06) (w 0xa41328053005e 0x16a017c2bf055e 0xbc12180ab1262 0x1c2017c29f0c4a)) (q (w 0x30c44d80fd0a9e 0x7c407680590086 0x95431285050fde 0xcc11e80a28067) (w 0x96c1328625000e 0x1c00f8096800f 0xabc14f82bf005e 0x941328255004e))) (q (q (w 0x2c2c01040078052 0x9401480070be2 0x4040d48174800f 0x960ae83ea803f) (w 0x2c2c4a6801f050e 0x9e00382850be2 0xa64a780ad0209 0x1c7400f80270582)) (q (w 0xa14585894d050e 0xa1a013c0070be2 0xa6003871d0052 0x7c01482c10049) (w 0x1c1438285129a 0x3f4023889e804b 0x18405082130056 0x22a40d286250166)))) (q (q (q (w 0x13342638a4103e2 0x226c452819b0342 0x227c14c80148053 0x494121824110f6) (w 0x6240ee82ad025e 0x2b9c39a891d0052 0xabc15f879108c6 0x1c7414382850c4a)) (q (w 0x131c52081f11076 0x22a40cd894d0342 0xd426684cb0376 0x5645280051002) (w 0x200400a80a905c1 0x1c012888b000a 0x30403c4007804e 0x5c0038035002b))) (q (q (w 0x25cc4b0827b004b 0x1c00b820504de 0x7a2013c61f044e 0x192c1128317120e) (w 0xa6312823d0352 0xa416882cd02d9 0x9e003802705a2 0x6a40438039062d)) (q (w 0x18641668175047a 0x3aa015c4cb05a2 0x8b42a6802f8666 0xac4b089730482) (w 0xf1c2278007004e 0xac4b080bb050a 0xb12019c007004e 0x189417882ed05f6))))) (q (q (q (q (w 0x9fc30b8064808f 0xa1c0c080b3015e 0x6bc12e88410822 0xddc1e380248093) (w 0x89c0ba896112e6 0x9c003802b0996 0x53404f848c804b 0x57431286210bbe)) (q (w 0x3c40c0404d850e 0x13430b827f028e 0xba026c28702ba 0x15c402683c7089e) (w 0x1240d9822d004a 0x6c44b08213008e 0x5d44b982410066 0xac265854d044e))) (q (q (w 0x258405d8027000e 0x81400380270056 0x9e0038388804b 0x9dc18b4025804a) (w 0xbe11e81a9010e 0x57c4f1403382da 0x11e11b862505c2 0x30441183150261)) (q (w 0x5c40f88151026 0x80c4f183c500d2 0x94017862505c2 0x1252017c237000e) (w 0x204c0f58315027e 0xc5a024c81f102a 0x189401781b3131a 0x2a14409402f846e)))) (q (q (q (w 0x17143098735123a 0xc423185451046 0xc5c15788290f0a 0xb84102809d008e) (w 0x1c00b8811005e 0xbe00380c5046e 0x10a023c0070189 0x4644bb825f0976)) (q (w 0x52026c1b3006a 0xb840138015802e 0xba413d8279017a 0x14e00382871606) (w 0x1c01382430029 0x16607a834e802b 0x208c40987a51029 0x118c1b1405b802e))) (q (q (w 0x208c41488130f0a 0x181c0b884f1002e 0x1c02d83fd022a 0x54121822d008e) (w 0x64a02ec0530192 0x17e56585e501ea 0x17c02e8017103d 0x14c00382df002a)) (q (w 0x1c046881e802b 0x5e4018833280bb 0x118c40980490eee 0x20a440a80c10f0a) (w 0x1740238007002e 0x544b982e10596 0x6f402980c902ba 0x9f44c0805302ba))))))) (q (q (q (q (q (q (w 0xb9a00ac01505c2 0x151c2ba830506ee 0x85402784bb091a 0x13402580250086) (w 0x240407a81950232 0x5740cc8047005e 0xc44121809b00a6 0x97c0d98625131a)) (q (w 0x702018c015006a 0xccc55f8b9915ea 0x13c4023802707a6 0x204c1ee8744804f) (w 0x12643658637002e 0x9c30283fd0666 0x13bc27885370c3e 0x8d401686a512fe))) (q (q (w 0x1c070801d0222 0x26c0d08943008e 0x97c13d8243045a 0x14c0ae8031006a) (w 0x18944c683110482 0x51200ac0150366 0xca00ec015005e 0x11c0178007004a)) (q (w 0x5c40704025802a 0x52414581610026 0xa40ab802b05aa 0x89c11e81a9133e) (w 0xbc00a8025003a 0x342009c0070c4a 0x11a00ac1c30636 0x1c0098133000a)))) (q (q (q (w 0x9600280c4803b 0x1403740278266 0x4f4014c0010fee 0xae00b88131056) (w 0x256c08681130215 0x4015800312a6 0x204c42a8029040e 0xb7c041402b802e)) (q (w 0x77408e882b0446 0x31c4a980171026 0x81c01580df01ba 0xab2016c0010052) (w 0x4740ee802d0502 0xac06f80dd018e 0x5c00080291026 0x61410c812a8053))) (q (q (w 0xa416d87f70352 0x6412c801c8057 0xac142402d801e 0x46a015c0e9005a) (w 0xa2c14381850352 0x1fdc0158855005b 0x5c409802905b6 0xae13e85968053)) (q (w 0xbe168824505c1 0x1cb2018c16f0161 0x277c03e82850676 0x100c048403384be) (w 0x25cc12d8007020e 0x2540b28066806b 0xa12021c2e107e2 0x614016800f003e))))) (q (q (q (q (w 0x44142400f9346 0x1040fc80ac8023 0x7c1448a24803f 0x23f40058041016e) (w 0x7e18380ca8017 0x152016caa901f1 0x28a400d4041823a 0x7e17d801e8037)) (q (w 0x6a020c48b0081 0x11b41bd401b81aa 0x12600e8018808f 0x66024806d0031) (w 0x6200ac199002a 0x51400c4049841e 0x5602480148097 0x7c0f482230b05))) (q (q (w 0xe9c00182350c4e 0x175c01c807f14b6 0xa1414580d1016a 0x1240b785f11616) (w 0xb8416889730096 0x164145401f8032 0x1b0c4a58b150ba6 0x12c02480870352)) (q (w 0xe600c8205064e 0x97c5678581024d 0xa140cc8acb0412 0x1052026c0190516) (w 0xce454d85190066 0x13e00c86070766 0x113c119865711a9 0x13c42548b2d0b12)))) (q (q (q (w 0x1814303804f0b8a 0xfe41fe840b07aa 0x24fc49786fb07f6 0x63c35086a312d6) (w 0x20a403680cd062a 0x123c59b81770f0a 0x207c40787c30032 0x5c3a28073072a)) (q (w 0x5bc000802902fe 0x605d8017102a 0x13e4c2806d1705 0x12a000c16f0002) (w 0xfa42098273129a 0x6cc0d686030c0e 0x12a029c0190022 0x1561df82e10576))) (q (q (w 0x14c270806d0c4d 0x64000801102fe 0x64007804280a7 0x189a021c0530002) (w 0x127c018800b8016 0xf8c0e38607050e 0xaec02a80e30042 0x14c02182df057a)) (q (w 0x17c458580010022 0x6a454440018032 0x25cc17082d10096 0x7e0008bab003e) (w 0x82402582050831 0xc600c831b002a 0x27a453180470c45 0x12c1c3820503fe)))))) (q (q (q (q (q (w 0x1de40e1816f0bca 0x7c01880110582 0x40bb85f11616 0xdb4313401f8032) (w 0x1024311849d0946 0xb040e181b302fe 0x7c00080190022 0x7c0b7804e8087)) (q (w 0x12402540438086 0xb844b98bab05a2 0x6000801f0086 0x7401c8bab004e) (w 0x7e00089731756 0x4c193804d0095 0x5400082050366 0x4013801f0062))) (q (q (w 0x2c2c006823a802b 0x6400881c30be2 0x1fea013c015003e 0x1d0c402879f011e) (w 0x3409280270ffa 0x100c227802f0052 0x27a402581ff0db2 0x189c10d8035070e)) (q (w 0x17c45858001000e 0x6400f80110386 0x23b40da8105002a 0x189c10d8035070e) (w 0x17c45858001000e 0x7c00c80110386 0x552006c0150582 0x160c022801b087e)))) (q (q (q (w 0x240c0ff86d9001a 0xd41c3804b13d2 0x1c0e186270436 0x7c00a80110582) (w 0x400c85f11616 0xf8c31880c4801b 0x25c002819d032e 0x5600c8001001a)) (q (w 0x17c454981170625 0x31200dc00d0032 0xf8c00e87d70016 0x5400d81990356) (w 0x3404b80050032 0x2c5c11c400b8002 0x25c00288370016 0x312005c00d0002))) (q (q (w 0x25c00280190022 0x31200ac00d0002 0x404b800504c6 0x37411c401b801a) (w 0x6d43eb801b050e 0x25c002800b002a 0xc9a005c00d0002 0x6e00580010026)) (q (w 0x9ec08c80230c05 0x2e0c0068417010e 0xa1400580010026 0xb8200fc0190022) (w 0x6c59e80238ce2 0x442f88b0b046a 0x4c5c1801f0066 0x6e00c800b0002))))) (q (q (q (q (w 0x8e00c80110045 0x1a52013c23713b5 0x56c54b808b02e6 0xe442a780270046) (w 0x20cc3e286930d5a 0x6c19381af0fae 0xa2c05a801f0066 0x6401482850022)) (q (w 0x40098b83001a 0xe442f9401b8016 0x1a4c35687c50d2a 0x61413387d71066) (w 0xa4019804b013a 0x6c40d4800d0032 0x4c5c186c30036 0x1de200fc00b0002))) (q (q (w 0x2e0c00f83e30056 0x6c00580010026 0x4c1938019001a 0x207a005c0010016) (w 0x205421d882101e6 0x25c00b8327102e 0x5a406280050666 0x400e8167135e)) (q (w 0x16a00dc029001a 0x32400b881f0876 0x1404b895902d2 0x2c08f800d0002) (w 0x4062801b0916 0x7e00080c48037 0x114c04780f71041 0xa40068829102e)))) (q (q (q (w 0x13c44af40238f42 0xff44b586070df6 0x640148b31166a 0x11240878784804f) (w 0xae219844f08c6 0x125c0a58ab50d8d 0x153c01383430056 0x1cc01183271042)) (q (w 0x208c41487450f42 0x141998097002e 0x400c8029003e 0x6c0058003001a) (w 0xb2200bc001003a 0x12a00dc00d0002 0x6c0c281a90432 0x6e00c80170022))) (q (q (w 0x6a415282df00a9 0x344ad81dd0012 0x400380190022 0x189a004c00b023a) (w 0x2420983e3007a 0x1c3bc801b023a 0x400c80170022 0x1c52004c00b001a)) (q (w 0x3404b800505b6 0x240b580010126 0x6a41208054802f 0x2400c8011002e) (w 0x29419b842a802f 0x18c0678607007e 0x35c02585d9043e 0x1de40d4827d082e)))))))) (q (q (q (q (w 0x3400085f11616 0x2c04080170006 0x64120817905c2 0x74c16a401b8012) (w 0x5cc00d89810446 0x34120808105c2 0x6e00b80090016 0x24c0b582d90e29)) (q (w 0x6c04b80051032 0x340008009002e 0x5e01280968013 0x400a80131705) (w 0x6cc00b40138012 0x400680090026 0x340d98152802b 0x5e00480130002))) (q (q (w 0x212c0df8075006d 0xa40b580410e9e 0x225c01d88910006 0x140038403111e) (w 0x400681b3012e 0x1540908051045a 0x640048013035a 0x1eb2001c0150016)) (q (w 0x25c0028003002e 0x3400480130366 0x2442d240018002 0xbfc16b8a6f0ae6) (w 0xe00c80010282 0x10aa002c00f0031 0x3d4301800307d2 0xa1c002802d15b6)))) (q (w 0x12fc0718a950042 0x5042f88b0b0022 0xe000801d0032 0x740018057004a) (w 0x807b0002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h80 h91 h92 h96 h103 h107 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1314592 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4027,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1119 82),Z2226,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z329,Z4129,Z329,Z329⟩,(R u91 Z1381 91),Z2375,Z3613⟩,⟨Z624,(R u98 Z1736 98),Z2678,Z3829⟩,⟨(R u80 Z825 80),(R (R Z1983 u47 47) u55 55),(R u127 Z2850 127),Z3942⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1174,Z2265,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z379 u16 16),Z4148,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1479,(R u80 Z2470 80),Z3682⟩,⟨Z660,(R (R Z1794 u103 103) u107 107),Z2706,Z3862⟩,⟨(R u82 Z914 82),Z2031,(R Z2909 u128 128),Z3965⟩⟩,⟨⟨⟨Z194,Z4094,Z194,Z194⟩,(R u96 Z1216 96),Z2313,Z3392⟩,⟨⟨Z471,Z4165,Z471,Z471⟩,(R u96 Z1530 96),(R u34 (R u18 Z2557 18) 34),Z3739⟩,⟨(R u80 Z700 80),Z1850,(R Z2747 u125 125),Z3899⟩,⟨(R u18 Z986 18),Z2074,(R Z2962 u123 123),Z3982⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4113 u103 103),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1267,Z2344,Z3491⟩,⟨(R Z560 u107 107),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2627,Z3791⟩,⟨Z768,(R u34 Z1910 34),Z2782,Z3921⟩,⟨Z1065,(R u98 Z2148 98),Z3001,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u31 Z1134 31),Z2231,Z3177⟩,⟨⟨Z347,Z4133,Z347,Z347⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u127 Z2418 127),Z3639⟩,⟨Z645,(R u98 Z1742 98),Z2682,Z3833⟩,⟨(R u82 (R u65 Z859 65) 82),Z2014,(R (R Z2880 u55 55) u64 64),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1180 u95 95),(R Z2270 u107 107),Z3317⟩,⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1496 u95 95) u125 125),(R Z2482 u128 128),Z3688⟩,⟨Z666,(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3868⟩,⟨(R u91 Z948 91),Z2054,Z2920,(R Z3970 u107 107)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4099,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1224,(R Z2326 u125 125),Z3424⟩,⟨Z512,Z1536,(R u98 (R u82 Z2583 82) 98),Z3760⟩,⟨Z722,Z1866,(R Z2751 u125 125),(R Z3906 u103 103)⟩,⟨(R u82 Z1009 82),Z2089,Z2968,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z300,(R Z4117 u107 107),Z300,Z300⟩,Z1280,Z2356,Z3505⟩,⟨(R Z587 u16 16),(R u34 (R u1 Z1669 1) 34),(R Z2642 u123 123),Z3801⟩,⟨(R u96 (R u80 Z809 80) 96),(R u34 Z1922 34),Z2789,(R Z3928 u103 103)⟩,⟨Z1074,(R u98 Z2157 98),Z3013,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1152 u55 55),Z2236,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z351 u103 103),Z4137,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1414,(R (R Z2456 u47 47) u64 64),Z3654⟩,⟨Z651,Z1752,Z2692,Z3840⟩,⟨(R u18 (R Z900 u2 2) 18),Z2019,Z2889,Z3954⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,Z1198,(R Z2274 u107 107),Z3327⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1506,Z2512,Z3718⟩,⟨Z671,Z1824,Z2729,Z3876⟩,⟨(R u91 Z960 91),(R Z2059 u103 103),(R (R Z2938 u59 59) u61 61),Z3974⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4104 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1228 96),Z2331,Z3458⟩,⟨Z525,(R u96 Z1541 96),Z2597,Z3764⟩,⟨(R u31 Z741 31),Z1877,Z2756,Z3911⟩,⟨Z1051,(R Z2114 u107 107),Z2977,Z3997⟩⟩,⟨⟨⟨Z308,(R Z4121 u107 107),Z308,Z308⟩,(R u18 Z1299 18),Z2363,Z3560⟩,⟨(R u80 Z592 80),(R u98 (R u65 Z1695 65) 98),Z2647,Z3808⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1937 98),Z2802,Z3933⟩,⟨(R u18 Z1089 18),Z2166,Z3071,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4056,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,Z2242,Z3221⟩,⟨⟨Z365,Z4141,Z365,Z365⟩,(R u31 Z1449 31),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3665⟩,⟨Z656,Z1765,Z2696,Z3858⟩,⟨(R u82 Z907 82),Z2027,Z2898,Z3960⟩⟩,⟨⟨⟨Z173,Z4088,Z173,Z173⟩,Z1211,(R (R Z2300 u47 47) u61 61),Z3337⟩,⟨⟨(R u65 Z449 65),Z4161,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1521 u32 32),Z2538,Z3733⟩,⟨(R Z693 u16 16),(R u98 Z1837 98),Z2736,Z3881⟩,⟨Z970,Z2064,Z2958,Z3978⟩⟩,⟨⟨⟨Z247,(R Z4109 u103 103),Z247,Z247⟩,(R Z1256 u27 27),Z2337,Z3464⟩,⟨(R u91 Z544 91),(R u63 (R u31 Z1569 31) 63),(R (R Z2619 u55 55) u59 59),Z3784⟩,⟨(R u80 Z754 80),Z1898,Z2767,Z3915⟩,⟨Z1058,(R u34 Z2126 34),Z2994,Z4002⟩⟩,⟨⟨⟨Z316,Z4125,Z316,Z316⟩,(R u82 Z1319 82),Z2369,Z3596⟩,⟨Z618,(R u98 Z1730 98),Z2655,Z3823⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z1950 98),(R u127 Z2837 127),Z3937⟩,⟨(R u82 Z1107 82),(R (R Z2195 u47 47) u59 59),(R (R Z3093 u59 59) u64 64),(R Z4023 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1120 82),Z2228,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,(R (R (R u91 Z1388 91) u92 92) u95 95),Z2377,Z3620⟩,⟨Z625,(R u98 Z1737 98),Z2679,Z3830⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1984 u47 47) u55 55),(R Z2855 u103 103),Z3943⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4061,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1176 u95 95),Z2266,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u80 Z388 80),Z4149,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1490,(R u80 Z2474 80),Z3683⟩,⟨Z663,(R (R Z1798 u103 103) u107 107),Z2707,Z3863⟩,⟨(R u82 (R Z916 u66 66) 82),Z2051,(R Z2910 u128 128),Z3967⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4095,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1217 96),Z2317,Z3395⟩,⟨⟨Z472,Z4167,Z472,Z472⟩,Z1533,(R u34 (R u18 Z2560 18) 34),Z3756⟩,⟨(R u80 Z701 80),Z1852,(R Z2748 u125 125),Z3900⟩,⟨(R u82 Z997 82),Z2076,(R (R Z2964 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨Z276,(R Z4114 u107 107),Z276,Z276⟩,(R u91 Z1273 91),Z2345,Z3493⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),Z2630,Z3794⟩,⟨(R Z776 u95 95),(R u34 Z1911 34),Z2783,Z3922⟩,⟨Z1069,(R u98 Z2151 98),Z3003,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u31 Z1137 31),Z2232,Z3194⟩,⟨⟨(R Z348 u103 103),Z4134,(R Z348 u103 103),(R Z348 u103 103)⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u127 Z2424 127),Z3641⟩,⟨Z646,(R u98 (R Z1745 u66 66) 98),Z2683,Z3835⟩,⟨(R u82 (R u65 Z862 65) 82),Z2016,(R (R Z2881 u55 55) u64 64),(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4080 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1181 u95 95),(R Z2271 u107 107),Z3318⟩,⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1497 u95 95) u125 125),Z2488,Z3706⟩,⟨Z667,(R u34 Z1803 34),(R (R Z2724 u55 55) u61 61),Z3873⟩,⟨(R u91 Z951 91),Z2055,(R (R Z2933 u59 59) u61 61),Z3971⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4100,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1225 96),(R Z2327 u125 125),Z3436⟩,⟨Z516,(R u96 Z1538 96),(R u98 (R u82 Z2586 82) 98),Z3761⟩,⟨Z724,Z1867,(R Z2752 u125 125),(R Z3907 u107 107)⟩,⟨(R u82 Z1012 82),Z2096,Z2969,(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z302,(R Z4118 u107 107),Z302,Z302⟩,Z1286,Z2357,Z3543⟩,⟨(R Z588 u16 16),(R u98 (R u65 Z1689 65) 98),(R Z2644 u123 123),Z3803⟩,⟨(R u96 (R u80 Z811 80) 96),(R u34 Z1924 34),Z2793,(R Z3929 u107 107)⟩,⟨Z1075,(R u98 Z2158 98),Z3015,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4053 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1156,Z2239,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,(R (R Z1415 u27 27) u32 32),(R (R Z2457 u16 16) u47 47),Z3656⟩,⟨Z652,Z1754,Z2693,Z3841⟩,⟨(R u82 Z901 82),Z2020,Z2891,Z3955⟩⟩,⟨⟨⟨Z146,Z4084,Z146,Z146⟩,Z1201,Z2276,Z3328⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1510,Z2513,Z3719⟩,⟨Z690,(R u98 Z1827 98),Z2730,Z3877⟩,⟨(R u91 Z961 91),(R Z2060 u103 103),Z2946,Z3975⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4105 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1231,Z2332,Z3460⟩,⟨Z530,(R u96 Z1542 96),Z2598,Z3765⟩,⟨(R (R Z746 u16 16) u47 47),Z1886,Z2757,Z3912⟩,⟨Z1052,Z2117,Z2978,Z3998⟩⟩,⟨⟨⟨Z309,(R Z4122 u107 107),Z309,Z309⟩,(R u18 Z1302 18),Z2365,Z3569⟩,⟨Z595,(R u34 Z1719 34),Z2652,Z3810⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1942 98),Z2804,Z3934⟩,⟨(R u18 Z1094 18),Z2172,Z3085,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4057,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1162,Z2243,Z3222⟩,⟨⟨Z369,Z4142,Z369,Z369⟩,(R u31 Z1450 31),(R (R Z2461 u16 16) u64 64),Z3668⟩,⟨Z657,Z1766,Z2697,Z3859⟩,⟨(R u82 Z909 82),Z2028,Z2904,Z3961⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4090,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1212,(R (R Z2302 u47 47) u61 61),Z3339⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1527 96),Z2539,Z3735⟩,⟨(R Z694 u16 16),(R u98 Z1839 98),Z2738,Z3895⟩,⟨(R u18 Z981 18),Z2065,(R (R Z2959 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨Z249,(R Z4110 u103 103),Z249,Z249⟩,(R u91 Z1262 91),Z2339,Z3467⟩,⟨(R u91 Z546 91),(R u63 (R u31 Z1573 31) 63),(R (R Z2620 u55 55) u59 59),Z3786⟩,⟨(R u80 Z755 80),(R Z1900 u103 103),Z2768,Z3916⟩,⟨Z1059,(R u34 Z2128 34),Z2995,Z4004⟩⟩,⟨⟨⟨Z318,Z4126,Z318,Z318⟩,(R u82 Z1323 82),Z2370,Z3602⟩,⟨Z619,(R u98 Z1731 98),Z2664,Z3826⟩,⟨(R u80 Z821 80),Z1959,(R u127 Z2841 127),Z3938⟩,⟨(R u82 Z1109 82),(R (R Z2196 u47 47) u59 59),(R (R Z3094 u59 59) u64 64),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1121 82),Z2229,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z340,Z4131,Z340,Z340⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2381,Z3632⟩,⟨Z626,(R u98 Z1739 98),Z2680,Z3831⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,Z2859,Z3945⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1177 u95 95),Z2268,(R u127 Z3260 127)⟩,⟨⟨Z402,Z4150,Z402,Z402⟩,(R Z1494 u95 95),(R u80 Z2476 80),Z3684⟩,⟨Z664,Z1799,Z2710,Z3864⟩,⟨Z917,Z2052,(R Z2911 u128 128),Z3968⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4096,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1222 96),(R Z2323 u125 125),Z3397⟩,⟨(R Z507 u66 66),Z1534,(R u34 (R u18 Z2561 18) 34),Z3758⟩,⟨Z704,Z1854,Z2749,Z3902⟩,⟨(R u82 Z999 82),Z2077,Z2965,Z3986⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4115 u107 107),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u91 Z1274 91),Z2348,Z3495⟩,⟨Z573,(R u34 (R u1 Z1666 1) 34),Z2633,Z3799⟩,⟨(R u80 Z804 80),(R u34 Z1912 34),Z2787,Z3924⟩,⟨Z1070,(R u98 Z2152 98),Z3004,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4033,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u31 Z1140 31),Z2233,Z3197⟩,⟨⟨(R Z349 u103 103),Z4135,(R Z349 u103 103),(R Z349 u103 103)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2430 u103 103) u107 107),Z3644⟩,⟨Z647,Z1746,Z2690,Z3837⟩,⟨(R u82 (R u65 Z864 65) 82),Z2017,(R (R Z2883 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4081 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R Z2272 u107 107),Z3319⟩,⟨⟨(R u1 Z424 1),Z4154,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1499 u95 95) u125 125),Z2499,Z3708⟩,⟨Z668,(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),Z3874⟩,⟨(R u91 Z952 91),Z2056,(R (R Z2934 u59 59) u61 61),Z3972⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4102,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1226 96),(R Z2328 u125 125),Z3439⟩,⟨Z519,(R u96 Z1539 96),(R u98 (R u82 Z2587 82) 98),Z3762⟩,⟨(R u31 Z736 31),Z1874,Z2753,Z3908⟩,⟨(R Z1021 u92 92),Z2109,Z2971,(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z304,(R Z4119 u107 107),Z304,Z304⟩,Z1288,Z2358,Z3546⟩,⟨(R Z590 u16 16),(R u98 (R u65 Z1692 65) 98),(R Z2645 u123 123),Z3805⟩,⟨(R u80 Z812 80),(R u98 Z1932 98),Z2794,Z3930⟩,⟨Z1076,(R u98 Z2160 98),Z3016,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4054 u107 107),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1158,Z2240,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z356,Z4139,Z356,Z356⟩,Z1447,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3658⟩,⟨Z653,Z1763,Z2694,Z3848⟩,⟨(R u82 Z903 82),Z2021,Z2892,Z3957⟩⟩,⟨⟨⟨Z158,Z4085,Z158,Z158⟩,(R Z1203 u32 32),(R (R Z2297 u47 47) u61 61),Z3333⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1519,Z2525,Z3721⟩,⟨Z691,(R u98 Z1828 98),Z2732,Z3878⟩,⟨(R u91 Z963 91),(R Z2061 u103 103),Z2947,Z3976⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4107 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,Z2333,Z3462⟩,⟨(R Z533 u27 27),Z1551,(R (R Z2615 u55 55) u59 59),Z3773⟩,⟨(R u80 Z751 80),Z1887,Z2761,Z3913⟩,⟨Z1053,(R u34 Z2119 34),Z2990,Z3999⟩⟩,⟨⟨⟨Z310,(R Z4123 u107 107),Z310,Z310⟩,(R u18 Z1303 18),Z2367,Z3570⟩,⟨(R u80 Z598 80),(R u34 Z1723 34),Z2653,Z3813⟩,⟨(R u80 Z818 80),(R u98 Z1943 98),Z2805,Z3935⟩,⟨(R u18 Z1095 18),(R (R Z2191 u47 47) u59 59),Z3086,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4058,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1167,Z2261,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z377 u16 16),Z4144,(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1472 u61 61),(R u80 Z2465 80),Z3670⟩,⟨Z658,Z1770,Z2699,Z3860⟩,⟨(R u82 Z910 82),Z2029,(R Z2906 u128 128),Z3962⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4091,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u96 Z1213 96),Z2306,Z3341⟩,⟨⟨(R u65 Z452 65),Z4163,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1528 96),Z2541,Z3737⟩,⟨(R Z695 u16 16),(R u98 Z1840 98),Z2739,Z3896⟩,⟨(R u18 Z983 18),Z2067,(R (R Z2960 u123 123) u125 125),Z3980⟩⟩,⟨⟨⟨Z261,(R Z4111 u103 103),Z261,Z261⟩,(R u91 Z1264 91),Z2341,Z3488⟩,⟨(R u91 Z550 91),(R (R u31 (R Z1574 u27 27) 31) u32 32),Z2621,Z3787⟩,⟨(R u80 Z757 80),(R Z1901 u103 103),Z2778,Z3917⟩,⟨Z1063,Z2140,Z2997,Z4005⟩⟩,⟨⟨⟨Z319,Z4127,Z319,Z319⟩,(R u82 Z1332 82),Z2371,Z3606⟩,⟨Z620,(R u98 Z1732 98),Z2665,Z3827⟩,⟨(R u96 (R u80 Z822 80) 96),(R (R Z1979 u47 47) u55 55),(R u127 Z2843 127),Z3939⟩,⟨(R u82 Z1113 82),Z2223,(R (R Z3096 u59 59) u64 64),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,Z2230,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z343,Z4132,Z343,Z343⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u127 Z2411 127),Z3635⟩,⟨Z628,(R u98 Z1740 98),Z2681,Z3832⟩,⟨(R u18 (R u1 Z840 1) 18),Z2013,Z2872,Z3948⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1179 u95 95),Z2269,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z406,Z4151,Z406,Z406⟩,(R (R Z1495 u95 95) u125 125),(R u80 Z2479 80),Z3686⟩,⟨Z665,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3866⟩,⟨(R Z938 u27 27),Z2053,Z2912,(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4098,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1223 96),(R Z2325 u125 125),Z3399⟩,⟨(R Z510 u66 66),Z1535,(R u98 (R u82 Z2577 82) 98),Z3759⟩,⟨(R u80 Z710 80),Z1856,(R Z2750 u125 125),Z3905⟩,⟨(R u82 Z1000 82),Z2080,Z2966,Z3992⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4116 u107 107),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u91 Z1277 91),Z2349,Z3496⟩,⟨Z585,(R u34 (R u1 Z1668 1) 34),(R Z2641 u123 123),Z3800⟩,⟨(R u96 (R u80 Z806 80) 96),(R u34 Z1916 34),Z2788,Z3927⟩,⟨Z1072,(R u98 Z2154 98),Z3007,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4051,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u31 Z1146 31),Z2235,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z350 u103 103),Z4136,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1410,Z2435,Z3652⟩,⟨Z650,Z1751,Z2691,Z3839⟩,⟨(R u82 (R u65 Z866 65) 82),Z2018,(R (R Z2884 u55 55) u64 64),Z3952⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4082 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,(R Z2273 u107 107),Z3325⟩,⟨⟨(R u65 Z434 65),Z4155,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1500,Z2511,Z3716⟩,⟨Z669,(R u34 Z1815 34),Z2727,Z3875⟩,⟨Z953,Z2057,(R (R Z2935 u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4103 u103 103) u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1227,Z2329,Z3452⟩,⟨Z521,(R u96 Z1540 96),Z2594,Z3763⟩,⟨(R u31 Z738 31),Z1875,Z2755,Z3909⟩,⟨Z1023,(R Z2112 u107 107),Z2972,(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z307,(R Z4120 u107 107),Z307,Z307⟩,(R u18 Z1297 18),Z2361,Z3553⟩,⟨(R Z591 u16 16),(R u98 (R u65 Z1694 65) 98),(R Z2646 u123 123),Z3806⟩,⟨(R u96 (R u80 Z813 80) 96),(R u98 Z1936 98),Z2799,Z3931⟩,⟨(R u18 Z1087 18),(R u98 Z2161 98),Z3017,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4055,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1159,Z2241,Z3220⟩,⟨⟨Z359,Z4140,Z359,Z359⟩,(R u31 Z1448 31),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3661⟩,⟨Z654,Z1764,Z2695,Z3854⟩,⟨(R u82 Z906 82),Z2025,Z2897,Z3959⟩⟩,⟨⟨⟨Z159,Z4086,Z159,Z159⟩,(R u96 Z1210 96),(R (R Z2299 u47 47) u61 61),Z3335⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1520,Z2537,Z3722⟩,⟨(R Z692 u16 16),(R u98 Z1836 98),Z2733,Z3879⟩,⟨Z966,(R Z2062 u103 103),Z2948,Z3977⟩⟩,⟨⟨⟨Z244,(R Z4108 u103 103),Z244,Z244⟩,Z1242,Z2336,Z3463⟩,⟨(R u91 Z541 91),(R u63 (R u31 Z1568 31) 63),(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨(R u80 Z752 80),Z1888,Z2762,Z3914⟩,⟨Z1057,(R u34 Z2125 34),Z2992,Z4000⟩⟩,⟨⟨⟨Z315,Z4124,Z315,Z315⟩,Z1311,Z2368,Z3582⟩,⟨(R Z615 u92 92),(R u34 (R Z1729 u2 2) 34),Z2654,Z3817⟩,⟨(R u96 (R u80 Z819 80) 96),(R u98 Z1948 98),(R u127 Z2834 127),Z3936⟩,⟨(R u82 Z1103 82),(R (R Z2193 u47 47) u59 59),(R (R Z3092 u59 59) u64 64),(R Z4022 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4059,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1168,Z2262,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z378 u16 16),Z4146,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1478,(R u80 Z2468 80),Z3680⟩,⟨Z659,Z1782,Z2700,Z3861⟩,⟨(R u82 Z912 82),Z2030,(R Z2907 u128 128),Z3963⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4092,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1215,Z2311,Z3380⟩,⟨⟨Z460,Z4164,Z460,Z460⟩,(R u96 Z1529 96),(R u34 (R u18 Z2551 18) 34),Z3738⟩,⟨(R Z697 u16 16),(R u98 Z1841 98),Z2742,Z3897⟩,⟨(R u18 Z985 18),Z2068,(R (R Z2961 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨Z262,(R Z4112 u103 103),Z262,Z262⟩,(R u91 Z1265 91),Z2342,Z3489⟩,⟨(R u91 Z555 91),(R u96 (R u80 Z1646 80) 96),Z2624,Z3789⟩,⟨(R u80 Z759 80),Z1905,Z2781,Z3919⟩,⟨Z1064,(R u98 Z2145 98),Z2998,Z4006⟩⟩,⟨⟨⟨Z320,Z4128,Z320,Z320⟩,(R Z1337 u92 92),Z2374,Z3608⟩,⟨Z622,(R u98 Z1735 98),Z2671,Z3828⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R Z1982 u47 47) u55 55),(R u127 Z2847 127),Z3940⟩,⟨(R u82 Z1115 82),Z2224,Z3111,Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
