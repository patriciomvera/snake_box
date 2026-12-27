import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1313118 : Store4 := (node (node (node (node (node (lf 90119) (lf 1531963) (lf 6376087583) (lf 3440987)) (node (lf 113810124955787) (lf 8486430125394151096454) (lf 1630362445917470762) (lf 3473791)) (node (lf 85835946946058649289785356) (lf 14027448519) (lf 9298276040562678857908) (lf 136350046027806)) (node (lf 1400875) (lf 66526963769369) (lf 3490067) (lf 136354072559706))) (node (node (lf 1630343) (lf 12685107381) (lf 123709823844512) (lf 3424615)) (node (lf 1812127763) (lf 15638012041) (lf 130307900154029) (lf 136349106503696)) (node (lf 10671571086) (lf 114912858316945) (lf 16712007896) (lf 11677769774)) (node (lf 7315234829) (lf 123709622395033) (lf 3244331) (lf 16644874360))) (node (node (lf 5033517067) (lf 1441952) (lf 1941733) (lf 3457393)) (node (lf 48932092846103) (lf 120410416439435) (lf 1657395038865129520) (lf 133051108442136)) (node (lf 10805780625) (lf 14295916691) (lf 1056887) (lf 133053390143546)) (node (lf 3288719405) (lf 120960977551514) (lf 3473723) (lf 3288719405))) (node (node (lf 1171471) (lf 1876169) (lf 7047274537) (lf 3449251)) (node (lf 85232590957988797898440714) (lf 15906480331) (lf 66528306159669) (lf 16241279004)) (node (lf 1892521) (lf 14295916693) (lf 3227907) (lf 16644595832)) (node (lf 1990843) (lf 123709890978005) (lf 3162443) (lf 1990843)))) (node (node (node (lf 1597575) (lf 11584834534455803985946) (lf 53332555800657) (lf 3375457)) (node (lf 7600842263877932630150) (lf 5973352521) (lf 15906726059) (lf 9663905808)) (node (lf 85837127663781805736230924) (lf 936862535504150670) (lf 2039929) (lf 13825064995)) (node (lf 58827026554891) (lf 16711885013) (lf 3522845) (lf 126458870415456))) (node (node (lf 110510650499207) (lf 16980091061) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 1269907) (lf 58829174317131) (lf 1135037413527748780) (lf 10200834072)) (node (lf 53328528793629) (lf 123709085556881) (lf 68727329366077) (lf 133052584837166)) (node (lf 12684992653) (lf 1794139) (lf 3440943) (lf 133056342933606))) (node (node (lf 10403045515) (lf 811075) (lf 1612353544764842082) (lf 3359091)) (node (lf 84628054252200188107194376) (lf 8634058123378647646346) (lf 65428794531939) (lf 286748)) (node (lf 1008894837821472912) (lf 16309182611) (lf 974911) (lf 13826023502)) (node (lf 3288670225) (lf 68725987057755) (lf 3309887) (lf 3288670225))) (node (node (lf 43432789811215) (lf 1026937276964864194) (lf 108807751456828358694338600) (lf 3219847)) (node (lf 120407194820747) (lf 8707854109071898132620) (lf 68727597867061) (lf 95668115193886)) (node (lf 126455515512966) (lf 16443416725) (lf 3350935) (lf 13825253454)) (node (lf 4094107701) (lf 139103053766861) (lf 3408207) (lf 4094107701)))) (node (node (node (lf 106662426919046) (lf 12550758555) (lf 106390194929471084095537184) (lf 3490145)) (node (lf 82209907429036952849072140) (lf 14027399367) (lf 8389501035) (lf 113259361976336)) (node (lf 86441664234464075638292494) (lf 6510223439) (lf 113643749955258445950943320) (lf 16241279011)) (node (lf 129205167038635) (lf 15101272217) (lf 3490079) (lf 138553498501216))) (node (node (lf 900812294652502150) (lf 4228341791) (lf 1053968771944571074) (lf 3441003)) (node (lf 29139004497941) (lf 99739700883462732043010058) (lf 1892559) (lf 13087473688)) (node (lf 18143888220177) (lf 1008921229322158224) (lf 14020102025498287898684) (lf 13087752250)) (node (lf 11142112670088899674126) (lf 12765570287955624935450) (lf 3211569) (lf 136355146301546))) (node (node (lf 13624369291) (lf 1859779) (lf 1908967) (lf 3506547)) (node (lf 118757994471560) (lf 7315497035) (lf 1666396741031444562) (lf 1597468)) (node (lf 1417385) (lf 6241853525) (lf 1056893) (lf 1876035)) (node (lf 11879702673) (lf 68725718605853) (lf 3195205) (lf 11879702673))) (node (node (lf 43433863667727) (lf 12027736542807803314182) (lf 1117020816129425608) (lf 3441021)) (node (lf 837756402512576650) (lf 52232104534031) (lf 136905641320661) (lf 113260301500446)) (node (lf 7046897705) (lf 1769670) (lf 3514795) (lf 133054732320846)) (node (lf 11363716799950966136852) (lf 1135030266232520916) (lf 3539279) (lf 11363716799950966136852)))) (node (node (node (lf 1122439) (lf 68723570860085) (lf 123709890961569) (lf 3309923)) (node (lf 114910844690577) (lf 14564335817) (lf 8389500973) (lf 15369109520)) (node (lf 88521357615247) (lf 6510223433) (lf 136905641238745) (lf 13087653934)) (node (lf 3288703019) (lf 136904298930389) (lf 3227941) (lf 15705350250))) (node (node (lf 1812062219) (lf 12617908384) (lf 893029) (lf 3285391)) (node (lf 17044108140551) (lf 113813212455051) (lf 7315726417) (lf 10201374744)) (node (lf 10805829785) (lf 63228026183699) (lf 139104597409980) (lf 12483076154)) (node (lf 1450159) (lf 121510733373595) (lf 3522869) (lf 138555109113976))) (node (node (lf 9887797121270329483274) (lf 1679555) (lf 1892551) (lf 3252619)) (node (lf 32437539397651) (lf 7315628109) (lf 134156727894226) (lf 827420)) (node (lf 1876141) (lf 102762974726248130400632852) (lf 1056865) (lf 15705071722)) (node (lf 1532085) (lf 53332555702301) (lf 3211591) (lf 1532085))) (node (node (lf 87420906365063) (lf 13490512007) (lf 59930565173323) (lf 3359103)) (node (lf 981886983751221386) (lf 12322848423588720590862) (lf 139104933028021) (lf 15369224222)) (node (lf 1908905) (lf 53332287332377) (lf 3326221) (lf 15369715802)) (node (lf 12685058197) (lf 6510338139) (lf 3391829) (lf 12685058197))))) (node (node (node (node (lf 9518817198302440800262) (lf 34638710399003) (lf 6375989279) (lf 3473755)) (node (lf 96217938911367) (lf 1646665) (lf 1630362445917274154) (lf 3506559)) (node (lf 85837127537679366701088780) (lf 13893198023) (lf 8121147507) (lf 138549069316126)) (node (lf 32438747504683) (lf 66526426767385) (lf 3522841) (lf 138553095848026))) (node (node (lf 13745036271623) (lf 12685107373) (lf 123709823778976) (lf 3457383)) (node (lf 5570256915) (lf 8560262142083443769480) (lf 139104127393965) (lf 138548129792016)) (node (lf 1318945) (lf 123709085573321) (lf 136905574121688) (lf 15369355310)) (node (lf 11879686315) (lf 136904298930329) (lf 3309867) (lf 16912449637))) (node (node (lf 9597722763) (lf 581699) (lf 2007269) (lf 3482023)) (node (lf 48932092846089) (lf 129207314768011) (lf 1657395038864932912) (lf 136349643374616)) (node (lf 123705863905425) (lf 133605361361107) (lf 1056863) (lf 136351925076026)) (node (lf 3288719401) (lf 990912328639266970) (lf 3506491) (lf 3288719401))) (node (node (lf 43431850270731) (lf 1745101) (lf 66527500755017) (lf 3473785)) (node (lf 102815008776339) (lf 14832771277) (lf 68727329415253) (lf 16643981340)) (node (lf 1433735) (lf 14832836821) (lf 3260675) (lf 16913031292)) (node (lf 1990803) (lf 123709890977997) (lf 3244363) (lf 1990803)))) (node (node (node (lf 1204363) (lf 1414164371814563866) (lf 53332555735073) (lf 3408225)) (node (lf 7600842271574514024582) (lf 7047159881) (lf 15772442827) (lf 86871082516496)) (node (lf 1302559) (lf 1712209) (lf 66528440393833) (lf 15033172003)) (node (lf 90067113590792198824411146) (lf 14564368537) (lf 3359007) (lf 128657893703776))) (node (node (lf 92919001391241) (lf 16980091053) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 14161240211) (lf 58829979639883) (lf 1925351) (lf 95667712540696)) (node (lf 18144022437905) (lf 123709085524113) (lf 14020102025498824900700) (lf 136351119769646)) (node (lf 15906349229) (lf 51133398278219) (lf 3457327) (lf 136354877866086))) (node (node (lf 11476787339) (lf 1630403) (lf 1612353544764842054) (lf 3391859)) (node (lf 87971199090824) (lf 1679437) (lf 13651122103080490647634) (lf 11677319196)) (node (lf 352291) (lf 8929206032956583854226) (lf 778303) (lf 14631329882)) (node (lf 11215841098488869093392) (lf 53332555816989) (lf 3350935) (lf 11215841098488869093392))) (node (node (lf 43433863553039) (lf 1630279) (lf 136904835915977) (lf 3375485)) (node (lf 120409073901723) (lf 1695823) (lf 112434528969722038816768052) (lf 102265185058846)) (node (lf 1384489) (lf 14564352199) (lf 3416479) (lf 15369617486)) (node (lf 3825639445) (lf 139103322218709) (lf 3440975) (lf 3825639445)))) (node (node (node (lf 1105927) (lf 103366643761306) (lf 106390194929471084095471648) (lf 3514795)) (node (lf 82209907429036952849072136) (lf 14564270279) (lf 7315742797) (lf 119856431841296)) (node (lf 86441664369572614550798358) (lf 53331750412305) (lf 113643749955258445950943288) (lf 16643981347)) (node (lf 129205167022219) (lf 16711885001) (lf 3522847) (lf 15435874405))) (node (node (lf 1138699) (lf 4228243487) (lf 1089997568963535042) (lf 3457387)) (node (lf 46731190542357) (lf 99740291179273090748661770) (lf 1892527) (lf 113259898847256)) (node (lf 53328528777241) (lf 1008921229187940496) (lf 139104664527069) (lf 113262180548666)) (node (lf 1360121175547961358) (lf 12765570287405265141786) (lf 3244337) (lf 138554169589866))) (node (node (lf 7453250302387237781643) (lf 630857) (lf 15638257863) (lf 3539315)) (node (lf 1269787) (lf 5167996941) (lf 16443662563) (lf 13825064988)) (node (lf 1482921) (lf 7852466261) (lf 8658067553) (lf 15435874371)) (node (lf 11879686289) (lf 68725987057749) (lf 3227973) (lf 11879686289))) (node (node (lf 87420906365067) (lf 13893181639) (lf 1049465172316979368) (lf 3473789)) (node (lf 981871590588432522) (lf 52232104501263) (lf 136905641320629) (lf 119857371365406)) (node (lf 7046766601) (lf 1720518) (lf 3547567) (lf 136353267253326)) (node (lf 1548469) (lf 1135030266232520908) (lf 3162451) (lf 1548469)))) (node (node (node (lf 13355786375) (lf 68723570860061) (lf 123709890896033) (lf 3342691)) (node (lf 7674638247921714299016) (lf 15638077641) (lf 110016824868412175078228012) (lf 126453501706256)) (node (lf 87971601793166) (lf 5436416017) (lf 136905574121688) (lf 113261375242286)) (node (lf 4094042157) (lf 123709622493337) (lf 3260709) (lf 16241279077))) (node (node (lf 5033287691) (lf 1540272) (lf 958565) (lf 3375473)) (node (lf 1253401) (lf 129207314784459) (lf 7315726385) (lf 15369175064)) (node (lf 10805829777) (lf 12470512450370236071954) (lf 139104597278908) (lf 15369453626)) (node (lf 1433771) (lf 120410684874907) (lf 3359035) (lf 1433771))) (node (node (lf 95117487743115) (lf 1745091) (lf 1908841) (lf 3375481)) (node (lf 32437539397643) (lf 7315496973) (lf 2007157) (lf 1875996)) (node (lf 125356406571176) (lf 14564368595) (lf 3162371) (lf 16241279043)) (node (lf 1482899) (lf 68725987057693) (lf 3342663) (lf 1482899))) (node (node (lf 113809185431687) (lf 15503843527) (lf 59930565173291) (lf 3383707)) (node (lf 33537051025421) (lf 12322848423038629232654) (lf 9298276040563618513076) (lf 126454441230366)) (node (lf 11879653513) (lf 66526426865689) (lf 3375377) (lf 126458467762266)) (node (lf 16443220149) (lf 6510338127) (lf 3211609) (lf 16443220149))))) (node (node (node (node (lf 1138823) (lf 1414164371881812010) (lf 1843297) (lf 3490139)) (node (lf 113810124955783) (lf 7047028807) (lf 1630361895557480490) (lf 3539327)) (node (lf 85837127663781805736280084) (lf 113813078204559) (lf 8121147495) (lf 11677319203)) (node (lf 58827831877675) (lf 12691792317210304249880) (lf 3244315) (lf 15033213024))) (node (node (lf 40133852274697) (lf 16980091067) (lf 123709555343520) (lf 3506535)) (node (lf 10109185061857406386195) (lf 1663051) (lf 1135037413930598572) (lf 10200776728)) (node (lf 18144022470681) (lf 114912858284177) (lf 2072701) (lf 126455514972206)) (node (lf 12685025453) (lf 136903761928345) (lf 3359023) (lf 16913309820))) (node (node (lf 10403029131) (lf 614467) (lf 1892455) (lf 3506545)) (node (lf 84628054144109948558278664) (lf 8043708269824413548682) (lf 1657395038596497456) (lf 138548666662936)) (node (lf 15100813465) (lf 16309248211) (lf 1056831) (lf 138550948364346)) (node (lf 3288719377) (lf 120410617757850) (lf 3522875) (lf 3288719377))) (node (node (lf 43431850270727) (lf 1876173) (lf 8121032777) (lf 3539321)) (node (lf 120407194820755) (lf 15906513101) (lf 68727329415221) (lf 16912449564)) (node (lf 1892527) (lf 16443449557) (lf 3293443) (lf 119860592590926)) (node (lf 133053390684306) (lf 139103322218715) (lf 3342667) (lf 133053390684306)))) (node (node (node (lf 1597579) (lf 12685107371) (lf 53332287299617) (lf 3440993)) (node (lf 1187857) (lf 7047028745) (lf 1062978719843958954) (lf 95667175669776)) (node (lf 34636831121435) (lf 5436465225) (lf 66528306077785) (lf 15435874339)) (node (lf 90068884532266470469812234) (lf 15101272265) (lf 3408159) (lf 133055940280416))) (node (node (lf 110511187435657) (lf 1135011022429913260) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 1728659) (lf 50033081278475) (lf 1925327) (lf 102264782405656)) (node (lf 53328528793625) (lf 1008921229322191048) (lf 14020102025498824900668) (lf 138550143057966)) (node (lf 1433647) (lf 12765570287955625001034) (lf 3506479) (lf 138553901154406))) (node (node (lf 13624270987) (lf 1663171) (lf 1612353544697692230) (lf 3424627)) (node (lf 118757994471572) (lf 5436448843) (lf 1666396741098692706) (lf 12482723868)) (node (lf 811043) (lf 5973385299) (lf 1720445434319323198) (lf 15033172035)) (node (lf 11879702701) (lf 51133398294557) (lf 3547567) (lf 11879702701))) (node (node (lf 25840603750411) (lf 56630151028807) (lf 136904835915945) (lf 3391869)) (node (lf 120409073868947) (lf 44535523139599) (lf 112434676543674628493180980) (lf 10603749406)) (node (lf 3825606697) (lf 14497235142) (lf 3449251) (lf 126457662455886)) (node (lf 7852204085) (lf 139103322218701) (lf 3457359) (lf 7852204085)))) (node (node (node (lf 1543626759) (lf 1548349) (lf 106390194929471083827036192) (lf 3539297)) (node (lf 82209907429036952849055752) (lf 15638012103) (lf 7315742765) (lf 123154966773776)) (node (lf 86441664369572614550798350) (lf 5436465169) (lf 113643749955258445950812216) (lf 102266258800686)) (node (lf 837765199746654346) (lf 14564270233) (lf 3178789) (lf 15436914790))) (node (node (lf 1006739467) (lf 1432179320012783646) (lf 827491) (lf 3178861)) (node (lf 116560313360530) (lf 99740291233316286277107722) (lf 1695919) (lf 119856968712216)) (node (lf 53328528777233) (lf 1728595) (lf 139104664395965) (lf 119859250413626)) (node (lf 1360121175480811534) (lf 121510733439179) (lf 3326257) (lf 136355683172466))) (node (node (lf 15944059559947) (lf 696393) (lf 15504007367) (lf 3277173)) (node (lf 32437673631771) (lf 6241787981) (lf 16443662547) (lf 14630469660)) (node (lf 1876137) (lf 7852499029) (lf 1056889) (lf 15436636262)) (node (lf 11879653521) (lf 53332555767837) (lf 3293509) (lf 11879653521))) (node (node (lf 96216999387275) (lf 113812943986823) (lf 1117020815994978472) (lf 3506557)) (node (lf 981886983952621714) (lf 12322848423588720623686) (lf 139104664576213) (lf 123155906297886)) (node (lf 1450153) (lf 1777753) (lf 3383707) (lf 138552290541646)) (node (lf 1482901) (lf 1135028616763703500) (lf 3277139) (lf 1482901)))) (node (node (node (lf 1171591) (lf 68723570810909) (lf 123709622460577) (lf 3359079)) (node (lf 1204243) (lf 15638143177) (lf 139104127639757) (lf 128652524994576)) (node (lf 10738720922) (lf 6510223377) (lf 16712106216) (lf 119858445107246)) (node (lf 7315267629) (lf 136903762026649) (lf 3309861) (lf 16242221170))) (node (node (lf 2885902347) (lf 1540256) (lf 1876195) (lf 3408241)) (node (lf 31337759301641) (lf 120410282221707) (lf 7315529777) (lf 126454038577176)) (node (lf 123705863954577) (lf 14698586323) (lf 139104060407996) (lf 126456320278586)) (node (lf 1433743) (lf 120960977617098) (lf 3391803) (lf 1433743))) (node (node (lf 112709673787531) (lf 1679561) (lf 8121032807) (lf 3408249)) (node (lf 50031738724379) (lf 14027432139) (lf 68727597867123) (lf 15435874332)) (node (lf 1433769) (lf 14832804051) (lf 3187075) (lf 16241942642)) (node (lf 1990837) (lf 68725718556701) (lf 3375433) (lf 1990837))) (node (node (lf 113810124972175) (lf 13893165191) (lf 58830516477995) (lf 3408255)) (node (lf 51129237069837) (lf 114912858300615) (lf 9150688575524852891828) (lf 128653464518686)) (node (lf 15637815465) (lf 66526963769417) (lf 3490065) (lf 128657491050586)) (node (lf 66524279119897) (lf 6510338079) (lf 3359067) (lf 66524279119897))))) (node (node (node (node (lf 1204359) (lf 1414164371881811994) (lf 53332690018385) (lf 3318163)) (node (lf 113811198828687) (lf 4899528713) (lf 15906726115) (lf 83572547584016)) (node (lf 85837127663781805736280076) (lf 13893165199) (lf 7986896999) (lf 12482723875)) (node (lf 58827831894059) (lf 15101272277) (lf 3490077) (lf 15369764960))) (node (node (lf 84122371432583) (lf 139100906021037) (lf 63229100089443) (lf 3539303)) (node (lf 1220755) (lf 50033081294923) (lf 1067481769849749676) (lf 86871619387416)) (node (lf 18144022470673) (lf 123709085573265) (lf 68727329366109) (lf 128654538260526)) (node (lf 15906250925) (lf 9150593986187708924056) (lf 3408175) (lf 128658296356966))) (node (node (lf 13624254603) (lf 680003) (lf 13208400238713586335814) (lf 3539313)) (node (lf 84628054252200188107210760) (lf 8634004080183119200394) (lf 1990771) (lf 10603446300)) (node (lf 15100813457) (lf 14698569875) (lf 974943) (lf 13825065027)) (node (lf 3288702993) (lf 1810525) (lf 3211583) (lf 3288702993))) (node (node (lf 25840603766799) (lf 1876181) (lf 8121032745) (lf 3187075)) (node (lf 102815008776331) (lf 15906611405) (lf 68727597867093) (lf 10603487262)) (node (lf 1892487) (lf 16443482325) (lf 3326211) (lf 123159127523406)) (node (lf 1482805) (lf 139103053766869) (lf 3359055) (lf 1482805)))) (node (node (node (lf 1597587) (lf 12685107355) (lf 106390194929471084095537232) (lf 3473761)) (node (lf 26939175854089) (lf 99135754527527676485877768) (lf 1941613) (lf 102264245534736)) (node (lf 17044242358287) (lf 44535523123217) (lf 66528306077753) (lf 15704342563)) (node (lf 102815948431499) (lf 16711950553) (lf 3473695) (lf 136354475212896))) (node (node (lf 900812294115631238) (lf 4228341807) (lf 133606435250403) (lf 3391851)) (node (lf 15944596496403) (lf 58829174300683) (lf 1925295) (lf 10201096216)) (node (lf 53328528793617) (lf 941365585509941392) (lf 14020102025498824769596) (lf 12482797626)) (node (lf 1360121175547961386) (lf 12765570287955625000986) (lf 3522863) (lf 133056611369066))) (node (node (lf 11476885643) (lf 1728707) (lf 15638257863) (lf 3473779)) (node (lf 118757524668552) (lf 6241755211) (lf 1666396741098692690) (lf 548892)) (node (lf 10773348927599370633250) (lf 6241820755) (lf 8658067577) (lf 15033983072)) (node (lf 11879702697) (lf 51133398229021) (lf 3178821) (lf 11879702697))) (node (node (lf 25840603750407) (lf 56630151012359) (lf 136904835670185) (lf 3416479)) (node (lf 120409073868939) (lf 52232104534087) (lf 139104933028083) (lf 13087522846)) (node (lf 7046832169) (lf 1769682) (lf 3482023) (lf 128656685744206)) (node (lf 7852236853) (lf 1008927827197329612) (lf 3490127) (lf 7852236853)))) (node (node (node (lf 4764852231) (lf 33539064504349) (lf 106390194929469984315408416) (lf 3162467)) (node (lf 97316511015049) (lf 13490512009) (lf 8389501005) (lf 9664503824)) (node (lf 86441664369572614550765582) (lf 6510223437) (lf 113643749955258445145505848) (lf 11677491246)) (node (lf 1417261) (lf 16711884953) (lf 3195173) (lf 15704342629))) (node (node (lf 2885787659) (lf 12685025441) (lf 860261) (lf 3244397)) (node (lf 17044108140563) (lf 120410416455883) (lf 128658297176238) (lf 123155503644696)) (node (lf 53328528744465) (lf 63228026200147) (lf 139104597410012) (lf 123157785346106)) (node (lf 11879702671) (lf 121510733439131) (lf 3506485) (lf 138554706460786))) (node (node (lf 24740957921293) (lf 11953940565911115726914) (lf 1892579) (lf 3309941)) (node (lf 50029859676187) (lf 5436448781) (lf 16309313747) (lf 15033171996)) (node (lf 1482925) (lf 7852433429) (lf 8658034785) (lf 15704342595)) (node (lf 797232803100295312) (lf 68725987057741) (lf 3342661) (lf 797232803100295312))) (node (node (lf 113809185431691) (lf 15503794375) (lf 1925227) (lf 3539325)) (node (lf 981886983952621706) (lf 12322848423588720623630) (lf 139104933028053) (lf 10604027934)) (node (lf 1384585) (lf 66526963769429) (lf 3244301) (lf 123159932829786)) (node (lf 2007221) (lf 1135030266232471756) (lf 3342675) (lf 2007221)))) (node (node (node (lf 13355835527) (lf 68723570745373) (lf 123709823844560) (lf 3408231)) (node (lf 1543675923) (lf 14564270217) (lf 139104127639725) (lf 133050571571216)) (node (lf 10738720910) (lf 123709085573325) (lf 16712106200) (lf 123156980039726)) (node (lf 7315365933) (lf 136904298930377) (lf 3326245) (lf 16643981413))) (node (node (lf 5033385995) (lf 12617908384) (lf 1908965) (lf 3441009)) (node (lf 48929945346057) (lf 129207314800843) (lf 1657395038865129552) (lf 128653061865496)) (node (lf 15100813471) (lf 16309199059) (lf 1139544861982818492) (lf 128655343566906)) (node (lf 1450033) (lf 120960977617050) (lf 3440955) (lf 1450033))) (node (node (lf 94567664820362) (lf 1745097) (lf 7047274569) (lf 3424633)) (node (lf 50031738740763) (lf 14832738507) (lf 66528306159701) (lf 15704342556)) (node (lf 1384583) (lf 16443416787) (lf 3195139) (lf 16643981379)) (node (lf 1532051) (lf 68725718491165) (lf 3457353) (lf 1532051))) (node (node (lf 96217938911371) (lf 15503777927) (lf 1630362445917470794) (lf 3441023)) (node (lf 51131384569869) (lf 14027448523) (lf 9298262528114529304756) (lf 133051511095326)) (node (lf 15637749897) (lf 53332287234073) (lf 3522833) (lf 133055537627226)) (node (lf 66524279021593) (lf 6376087631) (lf 3391835) (lf 66524279021593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7a3ddc34506d9 0x126a3dec695038a 0x67424d47bf8872 0xbd23e0c4bf098a) (w 0x1f023e1c31107f6 0x92422347c18872 0x53422447c58486 0x1f2614c82688f8f)) (q (w 0x18723e5c505088d 0x19ec2c547cd8cf6 0x1e2422e878e8f9f 0x1e241c086bc8fa3) (w 0x198432f47d38f56 0x197c330863e8fab 0x1f6614c83a68faf 0x16921cac39504d1))) (q (q (w 0x198430645a58cf6 0x1f6e20a865f8cbe 0x1f7622e85050a21 0x45c3efc7cf0c11) (w 0x15d433c854c8fc3 0x1f9633d86088fc7 0x18243f3c67b0cf1 0x1fae20a87e98a9a)) (q (w 0x1f7422387cd0cb5 0x16ea3f6c50508ba 0xc7434d45bb8cf6 0x1fc62b786228fdf) (w 0x1f9e2a687e70cb5 0xef23f9c65b0a25 0xd141de47f5857e 0x1fe616e87c88fef)))) (q (q (q (w 0x19e43fdc67b0c75 0x1ffe2b985928ffb 0x126c2e986590c6d 0x184c2be449b84ae) (w 0x20062d2863a8afb 0x1a12401c6830a99 0x20162c9854d0ae6 0x201e2d586430b1d)) (q (w 0x202618e81370829 0x1bca405c0df0229 0x1bd2406c3f907fa 0x203640687770802) (w 0x1bac407c1870361 0x86429648118dd2 0x130210cc54f09d2 0xc20e1c1c308ce))) (q (q (w 0xa641b848138032 0x9dc0b448158522 0x1fec30e48178042 0x112c40cc4bf0c3b) (w 0x14142a7849108ba 0x207622c83709037 0x47a40fc8070229 0xe5c2904821827e)) (q (w 0x19b4337860a9047 0x209e08e86e8904b 0x1842414c5750cd5 0x190c2f6482b8c26) (w 0x1e841d18522905b 0x17ba291c43f0886 0x20be2d685ef8c26 0x17f2418c7df0825))))) (q (q (q (q (w 0x20ce30485fd8cf6 0x16f241ac5710b85 0x20e62c688378cde 0x4241ac8350c09) (w 0x17f4335474b8e96 0x1d8e3b180109077 0x4241ec74f0021 0x69411647318e62)) (q (w 0x210611e8241107f 0x167c12b85690bad 0xfac19182689087 0x2116210842507da) (w 0x108a33fc67f0a99 0xe6c13483ed063e 0x9a21cdc8450742 0x8fa1d0c3ed07d6))) (q (q (w 0x211e115853d034e 0x21261f482b70781 0x1d921c5c38b0729 0x16aa1cac74b0102) (w 0x2043b3484b8ade 0x2c07a484d907a 0xc7c13440f581ee 0x3400780f081ef)) (q (w 0x3940748010909f 0x93412783bc90a3 0x1e1c1fc877890a7 0x1e441fc878290ab) (w 0x1104221853690af 0x162e3fd858a90b3 0x9a427e82e50a6d 0x13142b9864690b7)))) (q (q (q (w 0x217e321868090bb 0x16ba2d5c54d0b56 0x73411f48618ae6 0xfa413448638456) (w 0x219e337866c90cb 0x147a434c5710b21 0x1844209486b872e 0x7340ad45718ae2)) (q (w 0x21be3d2872d10db 0x21be43781cf0e59 0x21c622084430a71 0x8fa439c7a502b5) (w 0x15a42cf48758456 0xb041e04569829e 0x21de277851e8b3f 0x1d2a436c1cf10d9))) (q (q (w 0x182243cc83d07f2 0x21f60d9887b8b4a 0x48243fc34706dd 0xdca440c0e700fe) (w 0x42441c24b049e 0x47c08e80490152 0x209420b4885827e 0x222633d85e6910f)) (q (w 0x19bc2ff488b8c12 0x223e416858e911b 0x153c3c7489185f2 0x15643c748938aa6) (w 0x21b443a48958aaa 0x1e1c3c8871f02b6 0x7ec0be815a90eb 0x225e0d2851f0a42)))))) (q (q (q (q (q (w 0x225a44cc2df0845 0x90428483a30a46 0x14a1d1c145047a 0x8c438a452381ea) (w 0x8bc37548978dd2 0x1ba244bc8970466 0xef244dc71b0806 0x10043c0489d8582)) (q (w 0x1174225489f8e02 0x1c0420187729143 0x229638c80109147 0x42453c8830021) (w 0xff437d48a98e92 0x109c37e48ab8f12 0x109c3c548ad8dfe 0x22b41fe878d115f))) (q (q (w 0x2d60fa80b49163 0x7d637c83fd0f0d 0x22ce21e844309b1 0x1cf437d80d50db9) (w 0x16443098682916b 0x1a0e40281168b23 0x22de21f84430a39 0x1dda2b7c56f0c81)) (q (w 0x22e636b879107a2 0x196c316c67b0c59 0x22f60c382089177 0x198432648bf8436) (w 0x1922461c5bf1183 0x231e31d88c58cf6 0x145a414c8290c91 0x219c32e48c98cb6)))) (q (q (q (w 0x1d9c1ff87769197 0x233e333855a919b 0x192a468c4dd0e01 0x231432d48d38cde) (w 0x133246bc4cd11ab 0x187a2bac5750c92 0x1c0a324c64b0cde 0x156c001464b91a2)) (q (w 0x20dc30f455b8aba 0x2346433863c8abb 0x20f246cc4dd099d 0x19bc2d348db81ca) (w 0x8b411d48dd8b7a 0x1d0c0c3872a91bf 0x1e341fd877091c3 0x1e3c1fd877291c7))) (q (q (w 0x1dd41fd879091cb 0xfe41fd876491cf 0x15cc2e248cd919a 0x23a610d86d48ae7) (w 0x19aa219c43d0865 0x21408f48eb8b76 0x23be1ed852a91db 0x23c618e81c50989)) (q (w 0x1fec2f348f38a86 0xfec1fe86f08bcf 0x1d9c20186f48ff7 0x203415f87fb8ff6) (w 0x23de26d853691eb 0x14ea47cc7d10981 0x1ada47dc4db042a 0x219247ec6a707fa))))) (q (q (q (q (w 0x21961de83e787ce 0x23fe3a783fb0e91 0x4441e83fd0ddd 0x240e1b284fc9203) (w 0x23da482c1f70a75 0x1ba2483c4cb091e 0x1a52484c71f07fa 0x3b41df490b80ce)) (q (w 0x1e2c1fe86fc921b 0x18ce3218632921f 0x7ec27e49118b82 0x120a489c53d0a6e) (w 0x24441044915830e 0x19bc31744838906 0x20f41fd88a8922f 0x82448884809233))) (q (q (w 0x8542de82089223 0x1984318491b8ad6 0x193626584850c9a 0x23ca48ec5730409) (w 0x20040d8491f8ade 0x248611282129003 0x248e39983fb0e6d 0x21442683f90729)) (q (w 0x1dea1cac8cd05d6 0x14f2492c78907f2 0x93c1e2492786ce 0xfec3b64929849a) (w 0x199c2f9492b8f12 0x199c2f045f38b9e 0x95c15885cf0bc3 0x24be26e8774925b)))) (q (q (q (w 0x21e04280871149 0x14c2498c1bf0985 0xe1c13449338922 0x24d61b9836f04e6) (w 0xe3449bc27306e1 0x1214177844c9273 0x15ac2b6862f0c42 0x61c0da85a70b52)) (q (w 0xbbe2a58547084e 0x130a2b6c3450789 0x198431045a98922 0x18be1f182688c43) (w 0x9a2330c02106e5 0x20541b7893b86c6 0x84184493d85c6 0xadc134493f803a))) (q (q (w 0xe1c1c682689283 0x251613e83729287 0xdc24a3c39f04d1 0x2526184831f1286) (w 0x6ba4a5c35d04d1 0x8242de856b0b4e 0x15ae0c3854b0436 0x11fa2dec54b1221)) (q (w 0x136c28d4907920e 0x116c290491188b6 0x253e0be8520929b 0x3da4a8c1c50ad5) (w 0x21742d740f78646 0x16be054811c8647 0x902358c6b10021 0xc041b6485d837e))))))) (q (q (q (q (q (q (w 0xc46785ce92a7 0xd7421045cf84ae 0x220c44248cf86de 0x25560c385bc910b) (w 0x2216442801d1041 0x255e21282e30841 0x9a41b284a70a6d 0xb2417f889892b3)) (q (w 0x39408e42ff895a 0x108c3fc84209133 0x25760d2823c92b7 0x53a4afc2230425) (w 0x257412048439086 0x258614d852092bb 0x258e21182990841 0x75a4b2c3650a6d))) (q (q (w 0x90428e895d02fa 0x25a61e8853092cf 0x10c24b5c5430922 0xfec3c54431887a) (w 0xfec38f443d8ede 0x98c1f9496d8e36 0xc7420a43f187e2 0x25be040811e87e7)) (q (w 0x4724b8c6130c89 0xaec1e04973827e 0xe2c1b8497587d2 0x25e61b384d892ef) (w 0x14ea1a1c343077e 0x1f7c208497b87ca 0xb7c1df497d8226 0xca4211497f878a)))) (q (q (q (w 0x1fa42084981828e 0x2616446867c9307 0x26262a68987875a 0xa9e15382ad0b9d) (w 0xefc1de8051058d 0x7dc26a84fc855b 0xbdc445840e9317 0x124423f498d8622)) (q (w 0x6c14b8030931f 0x37c11881128037 0xe661cc89469323 0x251e15580d70761) (w 0x264e08a87df0829 0x44a4cac0690626 0x145a4cbc23101aa 0x1f6e22e83810fb6))) (q (q (w 0x266634381270d49 0x10424cdc27b06e5 0x4524cec3af1066 0x17922c8c54d0b22) (w 0xc15985670b96 0x17960f087148567 0x12fa308c9710c21 0x1b2a4b8c45f0632)) (q (w 0x2014089499f8266 0x26861c08410900b 0x10524d1c1d50481 0xf1c4c149a58622) (w 0x26a60ba8168934f 0x15324d5c5590e3d 0xf6c4c149ad8cfa 0x26c61e586ca935f))))) (q (q (q (q (w 0x26ce336866f1359 0x19bc33e49b58a56 0x175c12b49b78cda 0x153442f86228baf) (w 0xe6a311c45d0f96 0x1f94207439b828a 0x121c26c47e58cf2 0x12fc30e844690bf)) (q (w 0x15344db85309373 0x26f62b986849377 0x14c24dfc54d0416 0x270610d820711d6) (w 0x440778715112e 0x1b2c06988510152 0x50412049c38e32 0x271e10d86ca938b))) (q (q (w 0x27261b7836510bd 0x1f2a4e5c0790d19 0xc2c20f461d8c3a 0x15344db852c939b) (w 0x273e10d8206936f 0x274625f8611081d 0xdba4e9c3750a41 0x1c6c188840f06ea)) (q (w 0x19b4337860b095a 0x154426c84db0a56 0xdd41b6466d8e5a 0x1f7e3ef811493ab) (w 0xfe424784870cd9 0x9a424e872d0792 0x121e39187191392 0x14741ba845b13a1)))) (q (q (q (w 0xe3c28f466d8a3e 0x27661c7841e93af 0x14024edc13f112d 0x217c39181f713b2) (w 0xb9c17284870e3e 0x1c8c38c8269093a 0x1f9c3ee44879392 0x217e0f088968fcf)) (q (w 0x1c724eec621088d 0xb9c1708487077a 0x1c8c38c89c904d2 0x156426a866c890f) (w 0x123c256871b0622 0x20cc209466d890e 0x1cb41e4866c9393 0x147a336c3f9093a))) (q (q (w 0x19b4134835b06be 0x19b624387190e46 0x34c091810d104d 0x183c2a683af0826) (w 0x190432186810c06 0x12b438d8311097e 0x1cb41e4855907f2 0x121c19a848f093a)) (q (w 0x19b4395845d0a0a 0x9a2086c7250e3e 0x1c64391810d067e 0xd1438e410d890e) (w 0x107a086c487021a 0x9a4320c2e705ca 0x121c086833f071e 0x1402336c7230e32)))))) (q (q (q (q (q (w 0x4fc374450183ee 0xc544c0868c93bf 0x19e433d863b097e 0xffc0f089db0a9a) (w 0x117428283450e3a 0x108c38d89e18e56 0x1554243848f095a 0x278e17282e70e56)) (q (w 0x4323fec7fd0a99 0x19b6392866d13c6 0x10844f1c147065d 0xd7425689e5883e) (w 0x1c8c336826906b6 0x43608684870e32 0x1f2a243c225112d 0x147c395466d88ba))) (q (q (w 0x27a6236852093cf 0x14aa2e9c5d304ad 0x4324f5c4bf11a2 0x84140410d8956) (w 0x27b6256871906e6 0x104a4f7c4ef0a6d 0xe3c1b749f18c12 0x27d606f820a93e7)) (q (w 0x27ba4fbc1290d95 0x1564396871f0742 0x27e638c87230aa2 0x10824fdc13f0849) (w 0x27f64fd82e3027e 0x27fe15d83e30779 0x1484500c17908e5 0x147c26d852e9407)))) (q (q (q (w 0x281e26d851c940b 0x175412b4a098a56 0x140628084d88bab 0x126a505c26b06e5) (w 0x197c288449b833a 0x2836340854c8cbf 0x147a3f2c7e50a99 0x35c36544f389e6)) (q (w 0x17ce2f98256941f 0x147a302c6130c09 0xd8c1de4a118732 0x26f64de854c9427) (w 0x188a50ac3630a3d 0x1f9a311c7250a0a 0x285e39287e78a0a 0x278a50cc36506dd))) (q (q (w 0x278e210841f04c6 0x104a4dec9bd040d 0x28761e38a1b8fd2 0xeba50fc2150475) (w 0x14da4c2c54d130a 0x9ec1b64a218742 0x27b625589ec9447 0x289608e8049023d)) (q (w 0x261a26bc4d713d9 0x276c50b854d0a4e 0xffc19a89e103c2 0x1c94395850506ea) (w 0x1cb426a8a20930f 0x256c4ec841f130e 0x123415282df05ba 0x1c6c38e84d7021a))))) (q (q (q (q (w 0x27b419f8269095a 0x217a26bc7230e32 0x27f4374495b93fa 0x17fc1d780d7130f) (w 0x256c2a6867d0cde 0x3e233ec6cb078e 0x2786512811d0422 0x1ba442f80d71309)) (q (w 0x141433e841913c2 0xcd426a89d70e56 0x1b2c1e383490e4a 0x1c8c38c833f04d2) (w 0x51c34649858e3a 0x19bc2c6811500d2 0xffc4c245ff8bfe 0x27b4256871b0e3a))) (q (q (w 0x1a408a498589ae 0x1b2c514c0d7144f 0x17342c989fd0dd2 0x48c2a6868d0d0a) (w 0x107c210895b0652 0x27822c9c50507fe 0x12fa4f0c85f027e 0x1c5418a82050a52)) (q (w 0x17144c081e10d1a 0x1a1433d85cd0c76 0x27842a68a170cf2 0x141422e859306ea) (w 0x28844eb872d0e56 0x1c741ff872509aa 0x1c6419f82690692 0xbe2294c1810e46)))) (q (q (q (w 0xdc42f685c584d6 0x17b62a686810c86 0x19ee4c3867980d2 0x14a2340c2250a79) (w 0x27b408684d7130a 0x45226bc4ad0e36 0x135a294c0691122 0x1caa26bc9ed068a)) (q (w 0x27864fc89858aaa 0x1a32086c10d09ae 0x94421944d780d2 0x204e0bb88128867) (w 0x13f2053c0a70169 0x110c27f40b58886 0xd2e127834a89fb 0xa02162c24d0589))) (q (q (w 0x110c27d42818496 0xb2612682c889f7 0xb1a253c441094d 0x9343fc42c7849a) (w 0x11c621f847089ff 0x11d2239c43f08e5 0x11042544475887e 0x129622084a48953)) (q (w 0x21a1cac3951019 0x110c48140878102 0x240e221898a8ff3 0x13b23eec5550fb9) (w 0x90c13844ed8876 0x9c612282b48487 0x632158c2450561 0x10dc234418d8296)))))))) (q (q (q (q (q (q (q (w 0x11a621d84ea856b 0x62a19dc2470675 0x534215418b8296 0x10a60a684288857) (w 0x2642216c14d0859 0x156440444eb8802 0x70e2aa81c29013 0xfca3f6c5550fd9)) (q (w 0x220c49e43f38ab2 0x19362a3864c927b 0xaca4c5c5591319 0x225c40842b3848a) (w 0x24d644189349023 0x2652122c245054d 0x15644e842a78806 0x26461fc899c931b))) (q (q (w 0x1f6a294c4030a51 0x216442d47db8aae 0x15962b2800290b7 0xa2b3c5670005) (w 0x1584001455f8abe 0xe2b180028ac3 0x53a052c5810149 0x165c0a745638b2a)) (q (w 0x16562cc814e8b03 0x53a2cbc59b029d 0x16dc0f8414f8b3a 0x7c62dc81f08b33) (w 0x8d22cdc5c70469 0x174412b42358b92 0x16762ef828e84af 0xd62147c5dd051d)))) (q (q (q (w 0x1a142a643598bf2 0xd6633783588a9b 0x161a2cec6430b39 0x184c05245878c26) (w 0x15fe2e6857e814b 0x16222c1c5cd0b05 0x17340f845898b9a 0x16de333861683e3)) (q (w 0x16022afc6690abd 0x19a412b45818cd2 0x158632c856084af 0x174a2cac6590b29) (w 0x18e400145b98cb2 0x165e31c85968007 0x17522b2c6070ac9 0x172c2bc45c78c0e))) (q (q (w 0x16d62e585b48af3 0x10aa2b3c5cb0acd 0x924214442b8492 0x10b6124842c8853) (w 0x10a2215c4350855 0x10d42164429886a 0x9461288430885b 0x129a2e4c35f1205)) (q (w 0x1bbc00845cb85ca 0x17463aa80108b9b 0x422e9c6d10021 0x1d6400845d58ec2) (w 0x177e11788be8bbb 0x262a17fc24d05fd 0x4bc15345f987f6 0x181e28287da854f))))) (q (q (q (q (w 0x276a086c4ab0219 0x286426c461383c2 0x43438c84310c2f 0x1244510872c8c73) (w 0x1c6422e84bf091e 0x190e08687270e46 0x1c8c134833f0c71 0x22342f446398e32)) (q (w 0x199e06e89ce8cb3 0x43438c843109b1 0x21c00f82808cd3 0x217c0f1811f06e6) (w 0x78407c466f8c26 0x184c42f8a25023a 0x190a337c66f015a 0x199c36546438616))) (q (q (w 0x1a1628289ad106e 0x2522368c40113bd 0x1ba44b7808705fe 0x1c641ff84010e36) (w 0x108a3aac71d0e46 0xfb4510875985ca 0x78438a86850e5a 0x1c644ab836b0eaa)) (q (w 0x1a16056871d0e46 0x15bc321867d083d 0x261a321c505141a 0x190e19a86430802) (w 0xa9415583090e35 0x37c08a83b300c2 0x18140f0871513be 0x1b44091880310d2)))) (q (q (q (w 0x1a14321836b083a 0x1c7431c810d0e4e 0xcd439285050cde 0x37436546438cd2) (w 0x275c321872a8cd3 0x190c2aa89e68c87 0x190c2aa872b071e 0xc7c2c9871a8c87)) (q (w 0x1c8c28083ed083e 0x210a2c9c72b04c6 0x10c42c9466f8512 0x43431c87250e32) (w 0x108c18f84b68b27 0xffc38d467d8c26 0x285a342c31f142e 0x108c1ba871d0da2))) (q (q (w 0x14041f6867d0d0a 0x98c38c84310e46 0x1cac26d810d0c72 0x1c74321859306ea) (w 0x19f646587dc8b27 0x164a342c1e10459 0x271c297459393e6 0x1ff426146d1878e)) (q (w 0x190c26a85928eab 0x1f6e2a8872c8b27 0x190c2c9898509de 0x83c09f80f08b27) (w 0x2a439185010a7a 0xb8416e842313b2 0x10c44bf83bd057a 0xd141f182630e32)))))) (q (q (q (q (q (w 0x164e31c8593021a 0x25e231cc2e513c1 0x223c08a464386ba 0x1a406b82fb117f) (w 0x48c0a3868d0d96 0x240e258871a9197 0xdb24a4c1150dd1 0xd74321896f88aa)) (q (w 0xe1c4b7497986c6 0x164c38c872304d2 0x263c3198a0c92df 0xd944f1498b8e4e) (w 0x164c4b784d912f2 0x288c38c872304d2 0x9a44b784d906ca 0x25be2c987190e46))) (q (q (w 0x25e44b7835b13c9 0x164c38c872304d2 0xec24b7c5930962 0x37429889799076) (w 0xbda4cac21b07a2 0x17fc4a344d789ae 0x48c4fe86e901ae 0x17fe36583c712ae)) (q (w 0x17924cec2150479 0x1c9c1558491132a 0x234429649c7821a 0x1b2a4f1c4c313a3) (w 0x271e2c98903138e 0x2224fcc2ab1205 0x121c08f8a2502ce 0xca4172841d0a7a)))) (q (q (q (w 0x164c4ad84b107da 0x184e309842292b7 0xbda4adc3ed12b6 0x283c03488bf917e) (w 0x255c09189871433 0x1c07c49878d1a 0x47451280891443 0x4c450c86e9023e)) (q (w 0x1a341d482250d96 0xe4420e86ab0e36 0x14f438d82ab130e 0xc2c19482e5063e) (w 0x256c1f6810d0e4e 0x261e4b789c70e5a 0x22fe0348315117d 0x1b2c06b84b10e36))) (q (q (w 0x4fc4c086e90d1a 0xfb4211812313f2 0x434393895b130e 0x25bc4e3872d0b26) (w 0xc2c19484d6821b 0x1c9c24889ba89af 0x14c4475820892b7 0x26ee09588be930f)) (q (w 0x271e16e83e30fed 0x1d52309c3e30c26 0x271c38e47558922 0x1c6a4e3c96f021a) (w 0x34c15282b71376 0x1aac1a2897f077a 0x4fc0a2868d0dd2 0xf8c21186131302))))) (q (q (q (q (w 0x271c4b7810d0e3a 0x184e26a8966821b 0x259e38e83ff1205 0x22944e3c27f06e5) (w 0xaf415b889b01ca 0xf8c1a2897f077a 0x164c4b7810d12ce 0x25bc17389e0821b)) (q (w 0xe3c3954593821a 0x18e42c9841f0aaa 0x8fa086c10d12de 0x14bc0df8593842a) (w 0x9bc17c4639898a 0xce4122426f80ca 0x259e1ff83af0762 0x187a4b7c26b05e9))) (q (q (w 0xd8c1b749e190ce 0x1c64391826906ba 0x14ac41d83ac93f3 0x1c9c38d84910556) (w 0x1c9a41dc4ab0962 0x171c11a4a198956 0x12fc2f382f4846b 0x27964fc89e49447)) (q (w 0x2794515c30106e1 0xeca4f2c9f9083e 0x123c25f43b3911a 0xf4441d49f98a6e) (w 0xe1c4f2483b89ba 0x279638c872304d2 0x1642516c4db0995 0x1ba406b8a2f80d2)))) (q (q (q (w 0x48c281813f0d96 0x28ce25587249463 0x109c3ee88bb131d 0xcf41b748bb89ba) (w 0x13742558a16946b 0x126424b8842946f 0x9040df84c49473 0x75a51ec50f1477)) (q (w 0x28fe120823d034a 0x18ec32d8a3d0a2d 0x14b251ec65b0a22 0x394452499d933a) (w 0x1ff425f4a4181d2 0x290e24884be8ffb 0x1cb4522c4f70a3d 0x29261af89f2948f))) (q (q (w 0xf02525c32f083d 0xef2526c2a501a6 0xcd41b74a4f854a 0x35c1e883ae94a3) (w 0xdbc056834a94a7 0x29564f28263021a 0x28a63748a290d19 0x44252bc1fb0169)) (q (w 0xec44b382ed0172 0x294c06b8125066e 0x1c8419b823485db 0xc3417684cf0e2e) (w 0x85411f81bf098a 0x219c2b786d10a5e 0x198c3ff85fd118a 0x1f74332865b0cba))))))) (q (q (q (q (q (q (w 0x1c84255872508ba 0x137428182cb0e0a 0x1ca439583c70d96 0x119411a42ed8d56) (w 0x17f43ea89470a22 0x14ac19b866b0ce2 0xaac248883b132a 0xe441768727096e)) (q (w 0x1c6c16587170e42 0x1ca426e83750a06 0x8d636583c70e56 0x18e2176c8c10c01) (w 0x197433188670ade 0xc2c26e845d0fba 0x95c26b859a861b 0x27ac33584651112))) (q (q (w 0xaac24889950a56 0x12ac41d8727066e 0x1c841e8830d0e4a 0xc2c26e82cb0e2e) (w 0x1c6c11a84230d96 0x1cac39483750e3a 0x8d652a810d13ca 0xfb421182e51225)) (q (w 0x43439182350e5a 0x267211ac9e504c6 0xc3651b87270922 0xdd428189ad10ce) (w 0x1cac086872909ba 0x14dc52b853c89af 0x27941f687588c03 0xfb408682630c02)))) (q (q (q (w 0x8d426b872d13ca 0x95419d423594aa 0x159c2ed85f70486 0xec400b80390146) (w 0x103a26bc7c3075a 0xc44401882b1362 0x9ac19a836c8bb7 0x22242fe87c3075a)) (q (w 0x26c420786090bef 0x1c9450c83110556 0x1c6c39585db0a0a 0x1c8c0ad45db8e3a) (w 0xcea32ec2290c73 0xaac1d645f38be6 0xaac4c446d1866a 0x20ee00b82428eb3))) (q (q (w 0x1c7a1d5c3ab0995 0xc443f249679362 0x176e2ed871e8fcb 0xbe406980610235) (w 0xdc419a826b075e 0x10344fb86e906de 0xc4422e8a3a8237 0x262652883ac881b)) (q (w 0x104a3acca510eb1 0x22342f7882b0236 0x262208dc9ad1006 0x265625587270556) (w 0x46c282881d0e49 0x1cac38d871d0622 0x1c7438f85db1362 0x267628188028bb7))))) (q (q (q (q (w 0xeb4135833506e5 0x1c9c15587c31477 0x1f9428287250956 0x103c30485fd1112) (w 0x1cac38f83750622 0x295e38d871f1362 0x176a4b2c36312c9 0x18022edc71d14ae)) (q (w 0x176441d496592ca 0x102412b82f705ea 0x5b42894a5786fa 0x14aa52cc467098a) (w 0xbac2ed4a5b8922 0x104a52ec3a9080a 0x297452fc1231362 0x1cac188899d1056))) (q (q (w 0x34c19a83ae94bb 0x298e22e8a3294c3 0x12ac206c40d0e49 0x15bc52f872714cb) (w 0x200c50687591056 0x1d66395831106ea 0x176c4ca81231391 0xdd41d4840505d6)) (q (w 0x265613b83708bb7 0x1d6428285db0e49 0x28622edc3110e56 0x20ec17a47598922) (w 0x135c2fc483b85ee 0x17f425587270556 0x141430487251112 0x1c5c18887e5081e)))) (q (q (q (w 0x176c52e872b0e0a 0x10be217850089af 0x176419d82551075 0x28c001855f0bea) (w 0xec41d68039002e 0x22242fe82f505ee 0x2862001c40f0c12 0x26c426b40178556)) (q (w 0x145c0f684ec8073 0x13d419f84d883db 0x7b60f685108677 0x135e16a82cf05e9) (w 0x13b611481d50c71 0x1a34423823d0482 0x13d63658123026a 0x9c22edc3db0d95))) (q (q (w 0xee17c82f50076 0x105439683c709e9 0x176c18888031056 0x271c05488a48beb) (w 0xd141de83bf00a2 0x141428187250e52 0x1c741e3872b0bea 0x412145f58072)) (q (w 0x17642f182710076 0xdf412b85b914ae 0x1b2a000c40906ee 0x1c8423b800107b2) (w 0x11f44df40018e2e 0x2294077871509a2 0xd1c069837104fe 0xa941de83c1066a)))))) (q (q (q (q (q (w 0xf1c38b872114ae 0x19fc460837706ea 0x90e39288030bde 0x12fc19a850d099d) (w 0x90c16582d9055a 0xbac38c80010e4e 0x17bc33f88c10812 0x17d4506856f1006)) (q (w 0xe438e83c70e56 0x131416c849a8003 0x1c8423b845d097e 0xdc2121c72b0e2e) (w 0xb3c23f427184d6 0x143422442cf85b2 0x90c3938427099a 0x1884460856f0002))) (q (q (w 0xdf42ed867f141a 0x1cac2fa840906ee 0x90e1a2836e8003 0x90c39485030001) (w 0x1c7439585f506ea 0x15a431540018072 0x102600087e485b3 0x14bc23ec8250821)) (q (w 0x10bc12f89ec8937 0x142c295442f8e46 0x10bc3938491097e 0x183c305856f10ce) (w 0x42928311081e 0x1ca41a285050e4a 0x1c7439584090a06 0x25bc1b9442f8072)))) (q (q (q (w 0xdca2fac3bd054a 0x22242fa83e704ee 0x1cb4188840f0c12 0x1c943948345085e) (w 0x1c6420485050a06 0xe438e872b0e46 0x299439544098002 0x104c0918a0d0ade)) (q (w 0xc4400088031056 0x17d626e8a5a885f 0x9dc3e183e7149d 0x13d22fcc36d04d6) (w 0x1c8c38c827707ce 0xe438e837506e2 0x200c41584130812 0x1c9c2fa872d0622))) (q (q (w 0x26b44338729085e 0x1cac206872b0002 0x104c0918a0d0ade 0xc4400088031056) (w 0xe438e83750486 0x90c39440018812 0x10241ba80010a06 0x639580390e3a)) (q (w 0xe607782c30781 0xdc2204c0a7019d 0x9e4134427f84fe 0x854498823e881b) (w 0x15bc393895b0922 0x644109442f941a 0xa441b8462b8446 0x10841ba830c9263))))) (q (q (q (q (w 0x140c4d6886709ba 0x289c52682f6861b 0x48c09f86e900d2 0x21a4000871f061a) (w 0x1cac28188030bde 0xc3618a872d0e52 0xc3438e8a310469 0x1cac17589810d1a)) (q (w 0x438f89e50e52 0x8d420c8a5492df 0xbac4f2896f07c6 0x1c7211ac0010e3e) (w 0x1a34513830d01ae 0x4fc0a386cb0dd2 0x438f89630246 0x1cac281880310d2))) (q (q (w 0x28e2186c2350e52 0x28dc1bd831514b2 0x5140a386ab0d1a 0x1c84365821d047a) (w 0x19fc3ea87050e2e 0x8d41418a0d0ade 0x1c9c29580010e3e 0xf1c29782150bea)) (q (w 0x140c4d68867061a 0x1cb4394872b09ba 0xe344988424846b 0x8d4498c10d061b) (w 0x294a4b7c0010e3e 0x289c19a858d111a 0x1c7414880d706da 0x4341c68243083e)))) (q (q (q (w 0x28dc12183f4946f 0x51c36586e90d1a 0xe344b78123027e 0x8d4086825d04be) (w 0x8d6000871f0e5a 0x279417282630c01 0xe824b7c9630846 0x1c8c38c896f061a)) (q (w 0xc36000871f046a 0x51c3748a270d19 0x200c0698869027e 0x8d430082e10782) (w 0x1ca428180010e3e 0x98c18681230e56 0x4fc0a38a2892df 0x1c744ce88690d96))) (q (q (w 0x438f89e512de 0xc34091872b0e52 0x4fc33c86e892df 0x1cac39485031453) (w 0xcac346830b061a 0x1c7c4b7838d083e 0x2e4122496f8002 0xec408983370672)) (q (w 0x1ba435580d7075e 0x1c14390813d0286 0x28c4346413d8246 0x26744348605027a) (w 0xf9414186cb0e3a 0xc344b783c70742 0x1c7c11a87230e32 0x4f639587290002))))))))) (q (q (q (q (q (q (q (q (w 0x50e000871f1262 0xc2c1958a290d19 0x1c7c09e810d083e 0xbda122c1430002) (w 0x2654392430d911e 0x1cac12283378a0a 0x438f813d021a 0x438f810d071a)) (q (w 0x4fc0a14245827a 0xeba447c0010e3e 0x223c37480d714a2 0x10641e389ad111a) (w 0x9141f2871d0d96 0x8d4000871f0286 0x4f4086872b066e 0x1c7c12281430832))) (q (q (w 0xf6c20940018002 0x20ac2ed8412827b 0x12ac39285071006 0x50e39687290622) (w 0x272a11ac1230239 0x2904365811f026a 0x1ba40a18123046a 0xedc4e38a408287)) (q (w 0x9162838a32846b 0x209a0a1c1430e3d 0x136c26743378246 0xdbc19a851f104f) (w 0x20ac188841506ea 0x141c33f88031182 0x439484ab0e4a 0xb4068488f89ea)))) (q (q (q (w 0x4cc1ba868d0d56 0x104c2078123026a 0x141c401882b0622 0x1b2c255802d8e4a) (w 0x50c44783c707ce 0x1c7c39487230e32 0x6fc50f41438e3a 0x15bc43384c30a62)) (q (w 0xf6c209860f0c16 0x1c9c18884910d96 0xc44209488f8e5a 0x209641285309263) (w 0x25be1ed821b0826 0xc4c346813b0239 0x50c447871e932b 0x47c00e8a40911f))) (q (q (w 0x223c09186e9023a 0xa94483488f8e3a 0x241e1df83c1066a 0x10524cec1671481) (w 0x20b413f860f06ea 0x18402682f7114a 0xf040908347054a 0x272e38e899d077e)) (q (w 0x1c5410388fb0999 0x245c48380d301d6 0x19fc4d688c1106e 0x272c3928507084e) (w 0x1c7439387290622 0x1ba438f888f09ea 0x48c21744f58286 0x10be401882b0826))))) (q (q (q (q (w 0xabc0c5896f0d95 0x16544c784810b42 0x5bc0cd84e50992 0x12fc261852b0a62) (w 0x18b438287210922 0x219c307856f0c12 0x62e1e384130c16 0x10bc0c58235066d)) (q (w 0xf1c39386e90622 0x273c36542358e5a 0xabe06980eb0e2a 0x20dc3968413132a) (w 0x141c401882b135a 0x10bc1578336885f 0x1c9428389ad106e 0xf1c374872d046a))) (q (q (w 0x9dc1c98370846b 0xf1c49842af8002 0xb2217c8031056 0x8d41f386cb055e) (w 0x1c640a184f5078e 0x1c7438f87290e46 0xdc403085c4805b 0xe2413441438242)) (q (w 0x4b420a42358726 0xabe1cb83750d56 0x902264c12310b9 0xe7413444f58246) (w 0x13d4209439d874a 0x116c26281bf0bb6 0x28342b7872d0a42 0x1ca428388031056)))) (q (q (q (w 0xc4415780010622 0x20ac016871f0002 0x12ac39285071006 0xb8c3e442af8e52) (w 0x11ac29044f586c6 0x171606a82088b43 0x9a23e4c4fd0a3d 0x27dc20a485d8b42)) (q (w 0xdd418888031056 0xa2c3e08970911f 0x178c2f085b90c6a 0xdc413584d70076) (w 0xc4420a841306a2 0x11dc38b872113ee 0x28342b7882d0a4a 0xee28388031056))) (q (q (w 0xea145c94d097d 0x12ac3928507111e 0xabc016871f0e52 0x1f8c31d828a8077) (w 0x24c05f81168517 0x14842298370817f 0x282226bc001055f 0x12fc22d86cb07b6)) (q (w 0x183c305856f10ce 0xdd4000872d082a 0xe5c35545e18622 0x178431ac001025a) (w 0x1cb439384d70922 0x15a427284cc89af 0x14aa2f0c7050e42 0x17842eb83d309c6)))))) (q (q (q (q (q (w 0x12fc261819908c2 0x124415489710902 0x1c5c390898b0622 0x1f8c335863b084e) (w 0x26b448b867f1182 0x135c39287270a0e 0xb438f87290e5a 0x253422342a98076)) (q (w 0x132c488844689af 0xdbc1b8833504d6 0x19fc46086210002 0x1c522f0c725084e) (w 0x11ec11386cb0b8a 0x13e410a84cb0c72 0x123c29b853d09b6 0x148422d846d097e))) (q (q (w 0x18ec39185f9066a 0x230440185ef0fc6 0xc444d688370cfe 0xec39387190552) (w 0x1c7c394871d005a 0x1c9c39485e10002 0xabc392447b8076 0x4394847b0a0e)) (q (w 0xdd431a841488f7 0x14644fc45c58622 0x13e428e45e188b6 0x128c115853c8bf3) (w 0x17840b085f90c72 0x1714307856f046a 0x439187190622 0x1aac09689a48b8b)))) (q (q (q (w 0x141c3f18609072e 0x11ec1ba85c50e4a 0x1c7c39480010552 0x124414542a9805a) (w 0x418889f70316 0xa2e39687270e52 0xe5c355812d0315 0xc4420786090fc6)) (q (w 0x1cb41e387270002 0x62e394828b06ea 0x141c39282350b41 0xfa43658129085e) (w 0xec154818b07ce 0x1ca400087230e32 0xb6016871f0e3a 0xee24f82270a79))) (q (q (w 0x12fa0c5c9e90c71 0x12ac219428b88b6 0x1a3419489e48553 0x1c94283867912c2) (w 0x1ca409f86e90956 0x420f830b0842 0x277a23dc02d085f 0x12fc32387ff144e)) (q (w 0x1a341e0845b01a6 0x279419482dd0a42 0xc2c210812312c2 0x1c9c2488001083e) (w 0xb438e872d08f6 0x171614a837088f7 0xf8c4f285e18a42 0x4016871d08f6))))) (q (q (q (q (w 0x18d64b089e488f7 0x1c7423d83e5085d 0x9fc25b442f805a 0x8ac0c547c19482) (w 0x1ba433c85070e4a 0x14f41e084f90f82 0xb9416e868d0a6e 0xc2c39482eb0652)) (q (w 0x11ec1f28001083e 0x18d4217802d0e3a 0x423d83e5083e 0x108a0c5c71d005a) (w 0xe3c0c5442f827e 0x50a016c02d0002 0x12fa0a1c36f14c2 0x183c2b7852b1222))) (q (q (w 0x13f20c5c60b10ce 0x17f40a1447b83f6 0x259c01641439112 0x48c08d87e48c6b) (w 0x1f8c30483110826 0x1ca42838635005a 0x46e38f84ab0e4a 0x18d612f826313c9)) (q (w 0x19e6239815309f9 0xdc414a84ab13ae 0x46c31a80010a42 0x1f9627c851e8f83) (w 0xca434682450cf5 0x27941d089d90616 0x1ca43918719052a 0x408d83710f82)))) (q (q (q (w 0x91629080008237 0x22344c4411b8236 0x9c43e1467b8bd2 0x1c9c15589b10cf6) (w 0x19ee38f802d0236 0x2764135830b1445 0x116c24885ff06e2 0xaac2d0852113ca)) (q (w 0x4016811b0e4e 0x135a2d0c72d0cf6 0x19fc31084d784e2 0x16843928507084e) (w 0x408d87270e52 0x4fc46586e88b43 0xe84210837104d6 0xaac391871908d6))) (q (q (w 0x19ec016811b0e4e 0x429080010b42 0x111c25c847e8b43 0x17bc310891705ea) (w 0x9c4401867f135a 0x16843928507084e 0xb408d87270556 0x28ec17a411b8e52)) (q (w 0x103c30488890bfa 0xb41ba89b10622 0xec225cc11b0e3e 0x12e22d0c4111066) (w 0x104200bc02d002e 0x182438f89b1133e 0x141c1cb86ab0fc6 0xb41ba80170e4a))))))) (q (q (q (q (q (q (w 0xe3c08d80010e52 0x280200bc0010236 0xb614e87230956 0xe4c4f684d50a39) (w 0x46e00b8001005a 0x182c26284c90825 0x12e6301888d0ade 0x13264f6829506d9)) (q (w 0x1ba419b814313e1 0x34c0f0871501be 0x132419a84b9075e 0x1cb41e4811b0622) (w 0x4290801708b6 0xd1426441438236 0x46c0a1871d0a42 0x46e00b871f0002))) (q (q (w 0x147c277802d0a39 0x400b811b09de 0x1c5c1888002805b 0x12444c640038e0a) (w 0x131c001411b8622 0x111425b4003802e 0x26c4001414385d6 0xdd439382ab0286)) (q (w 0x18ea001c71f005a 0xc4424884bf0bee 0x116c39383c90556 0x14e20a1c72d048a) (w 0x21dc0a14245891e 0x1c7c0018001002e 0x95415a4003805a 0x1954314844508d2)))) (q (q (q (w 0x13642cb85810862 0x5bc26d81ef0336 0x219c261852b0a62 0x103c307860b0ade) (w 0x131c18884910236 0xb9c17083bc8287 0x1c14390814284ab 0x41ba87270a12)) (q (w 0x50e00b83450e32 0x1cb419bc3e913dd 0xd1411a82550286 0x5c00087230e32) (w 0xc38e802d0e3e 0x50e2ed872c805b 0x8d225cc02d0e3e 0x27bc264c34504aa))) (q (q (w 0x1c6401683c70972 0xc38e80010e46 0x90c00b402d802e 0xe001871d005a) (w 0xcda016c3111485 0x276219bc2350992 0xea425cc25d07ea 0x431a810d0536)) (q (w 0x1c72264c0170006 0xa541cf84c90f76 0x400b8003021a 0x165e111823a8993) (w 0xc086839f0a41 0x21dc2648001002e 0x5c001810d073e 0x16dc2b140018002))))) (q (q (q (q (w 0x5e256871a8007 0x5f423944c98002 0x141c25887248b6f 0x1aac4cf89830bef) (w 0xdd4000871b072e 0x10449645ff8e52 0x1956295848109c6 0x1c6a2ffc5ff0e3d)) (q (w 0x25222fbc0010bee 0xdc233dc061010e 0x1dc45247c184f6 0x127c29c47c380f6) (w 0x223e0008902905b 0x232e1b3835f0fe9 0x195247dc29b0a35 0x1c5c390898b0922))) (q (q (w 0x245c3f1866b0002 0xa2a32ac727135a 0x4d4209428b859a 0x116c2244911863a) (w 0x17dc33f8621084e 0x12b439385210e52 0x223c000871b0e4a 0x184426145f78bfe)) (q (w 0x252609a868c8bff 0x14ba4c4c1490481 0xbf41de498d89ba 0x265622e844885fb) (w 0x140c33f86210e4a 0x1ca43958725084e 0x26c62138994934b 0x132444789a50e4d)))) (q (q (q (w 0x74c27645f78bee 0x1a3412084ed847a 0x19724d2c40f063a 0x6fc260465d8456) (w 0x272e28e823b08b6 0x4824e7c2150922 0x37c37489df810e 0x15bc4e7872a93df)) (q (w 0x14ac26d85310c1e 0x1c9c248860b10ce 0x195c23449cf8e5a 0xac0b444698b8e) (w 0x48c1b880d104fa 0xae4cf86ab072e 0x1a34000871b0962 0x273c208840f063a))) (q (q (w 0x273e395871f0992 0x34c0f089ef0e29 0xd141a4871d075e 0x12c421884d9066a) (w 0x1c6c38c86090bfa 0x273c26484ef0002 0x1aaa4f7c5f70e56 0x27bc208899f10d6)) (q (w 0x17dc39589cf09de 0x5b40e5499f8e3e 0x256c24884c10336 0x175c25685b50e4e) (w 0x145c18e83170632 0x182431d865b081e 0x1c8450b87e309ce 0x1414000871b0e2e)))))) (q (q (q (q (q (w 0x267c396872508ba 0xefa2dac88f0e3e 0x18244d2495b8152 0x14144c187e30246) (w 0x89411e49a58e4a 0x200c30283b0939f 0x16d444789a493df 0x11a22dac71f133e)) (q (w 0xc5c0f7c1ef06a6 0x62c4b885310a56 0x1c8425687270922 0x15bc39583750e2e) (w 0x1c6c30588670c1e 0x1c9439684c70002 0x1c7c2fb85b5111e 0x11a6256872686a7))) (q (q (w 0x267e19f84f109b1 0x48c015861306dd 0x14c40f7852a8057 0xebc33485e483df) (w 0x15b22f2c36f066a 0x1eec13e83031386 0x19ac2fe85e50e3a 0x104c144831703de)) (q (w 0x12b439384910056 0xdd426387170e42 0x1cb444783530e56 0x17dc38f80010e36) (w 0xdd42fb88770b6a 0x1c92015c72b0b6a 0x11220f7c5050f82 0xdbc19a83ad08f2)))) (q (q (q (w 0x18ec392845d097e 0x188440186050fc6 0x438d81ef0cfe 0x48450786e886a7) (w 0xd241d787c301a6 0xc74346836f066a 0x1814264872706a6 0x1c6c1ba81ef1006)) (q (w 0x90c38e888f0002 0x1c7c2da83750056 0xb7c4a5402b8bee 0xd4e2e3865683df) (w 0x11e625f86110829 0x50e38f81430055 0x266a264c35b0695 0x259c01545b58156))) (q (q (w 0x197c20a45e58e3a 0x45407286e88bef 0x184e03080d30cf6 0x123c29b84db0999) (w 0xcd41de82a508fe 0x13442138507078e 0x109c4d6891711a6 0x50c01584ad0e4e)) (q (w 0x141c000871b0bca 0x195e394888f0e4a 0x147232fc2e504d1 0x98c25346699402) (w 0x1f0613983728cf7 0x12c4218833b074e 0xef43fa82b70716 0x1c641218345066e))))) (q (q (q (q (w 0x195c01583c70e46 0x438d85e50286 0x50e30884c48057 0x285a19bc31d07e6) (w 0xd241b645e589ba 0xe3c26b465784e6 0x141c213867f0c42 0x12c4392802b0e52)) (q (w 0x438d84ad0e4e 0xfd61fa841e89af 0x3dc26b84b90219 0x1c64391802b0c6a) (w 0x262a25cc0010e36 0x109c26e85f50756 0x219c33f88c10e3a 0x12e43958505135a))) (q (q (w 0x12b439384b10e4a 0xeae39680010e36 0x1ca425cc38d0219 0x9741fa802b0756) (w 0x3dc1d58729021a 0x1c64391802b0c6a 0x1caa1d5c0010e36 0xac1ba838f0bca)) (q (w 0x1c6c39684b10e52 0xa2c32a43f58002 0x279439582830a42 0x107c1e383e30bea) (w 0x262c433856f07ea 0x141c21389ad141a 0xac31a80f70e52 0x12c439287190e46)))) (q (q (q (w 0x1c6c25687270922 0xeac1d4872d0002 0xa2e04388208507 0xfd601584b90505) (w 0xfd41a2827306d9 0xac1d58283021a 0xaa141c0010e36 0xe8421743ab871e)) (q (w 0x1c8c31a80f70506 0xac000871b0e32 0x454030830887eb 0x1ba409182e1141e) (w 0xe841fa84231226 0x1c6c31a80f713ca 0xa0c38c87230002 0x140c2a687ff0056))) (q (q (w 0x9ac1c687290e56 0x1c9c39284270c46 0xeac39584ad0962 0x1ca401580010e36) (w 0x24dc1d043ab8e3a 0x18d407b83ab083e 0x438d87190e46 0x12e41d5c2830056)) (q (w 0x21dc14143f58056 0x1ba2217c3f50756 0xa9406b8309010e 0xdb419a83ad075e) (w 0x200c30282730cae 0x1c94217872b0a0a 0x107c1e386cb0962 0x1c6c31a80f707ea)))))))) (q (q (q (q (q (q (q (w 0x1c7438c87230002 0xeae01583ab021a 0x55c0d580b512f5 0xf941cc8601094e) (w 0x15343ff861287eb 0x1cac1b585030612 0xadc424838f077a 0x108c091841f07ea)) (q (w 0xeac1f284ad0e52 0x1c8c31a80f70506 0x438d802b0e32 0xeac1f2841f0972) (w 0xac31a80f70506 0x1c8c38c80010e36 0x2015c5510003 0x26ac141c38f130a))) (q (q (w 0x9c429443ab8002 0x1ba418a827181ae 0x48c0a3813f0d1a 0x26ac1d586cb084a) (w 0xfd638e871b0002 0x23ea217c5730411 0x1a3225cc10d09de 0x51c37486cb04e2)) (q (w 0xc2c2108123027e 0xfd438e871b0506 0xe82138c0011356 0x1c8c38c827112c2) (w 0xfd4141802b0e5a 0x44c280011356 0x9c62ac80008057 0x24da141c7db0001)))) (q (q (q (w 0xa0c1d0802b0756 0x9c438f87190e46 0x9c438f83ab083e 0x1554522872a87eb) (w 0xeac00083f501ee 0xac38c82830e46 0x1f6a015c2710e3e 0x156438f841f07ca)) (q (w 0xeac015800107eb 0x9c6138871e89af 0x10cc25b804f0919 0x8941a3846d01e2) (w 0x14f41e083bd0cba 0xa6c197864105ba 0xf942108147027e 0xa0c26b85210972))) (q (q (w 0x261413883ab0056 0x1544523404f8002 0x156438f83f501ee 0x13c4c287230e32) (w 0x6000802b0756 0x18e2015c1a70a71 0x8f40be81a503e6 0x23c0e5404f8482)) (q (w 0x9b42d882f90b3a 0x138c2728a390b02 0x67438287170e42 0x15142b784bf098a) (w 0x10c02f408f8002 0x217c174813b0242 0x26441d680d3054a 0x1ca44f68335046a))))) (q (q (q (q (w 0x1c641e4852f011e 0x17f4444829d0e46 0x1c9c30588670c12 0x15bc25f848f005a) (w 0xdd409184150c1e 0x42a2831108b6 0x1ca41a289ec80bf 0xf6c2978271811e)) (q (w 0x5ac02f871d0d96 0x1c94239821502a2 0x1c9c0df84ab0476 0x15bc433802d098a) (w 0x1824307860b1112 0xdd42a28311082a 0x4091829d08b6 0xf6c412841080bf))) (q (q (w 0x8ec10a86cb0507 0x11cc393817d0922 0x42a284b1095a 0x23c39443ab8246) (w 0x12ac0f0816b0e4a 0x884393852f0c72 0xb410a83db0b2e 0x219c11d86cb112e)) (q (w 0x26409d88890ade 0xcc4304860f0c16 0x1c6c188805f082a 0x151402781230756) (w 0xdd438f872d0002 0x18e202fc29d08b6 0x14c2047c5970442 0x104430588670eb2)))) (q (q (q (w 0x48c10a86cb07b6 0x11d40be82410476 0x1cb4000854508e2 0x26614e83750e3e) (w 0x5ac297827107e1 0x8ec3928473042a 0x131439381bf0956 0x15bc43383110236)) (q (w 0x183c305871b1112 0x48c20883ab0c12 0x1cb40008545009e 0xa7422d83750e3e) (w 0x13e04c805f078e 0xe2428e81f709f9 0x2661b284fc80bf 0x16042cd411b8a3a))) (q (q (w 0x14bc10e821b04e3 0x217c08586cb07b6 0x136c2a287050e42 0xeae0ba86388663) (w 0x147439284610661 0x1264393805f0956 0x219c26284c30922 0x1054307860b0ade)) (q (w 0x1cb42a2871b0622 0x48c11d81bf06ea 0x282202fc001047a 0x219c25687270922) (w 0x1b2c1ed84110c16 0x48c1ba872d0a8a 0xfca198c001047a 0x17a1d6c31d0bfe)))))) (q (q (q (q (q (w 0x17e027871f0662 0x126a198c1fb0a39 0x48c36583f187b6 0xfd610a80010a8a) (w 0x11c61ed81350935 0xeaa23ac54513c5 0x136c1fa8241034a 0x1cb402f83310a3a)) (q (w 0x13e02783750e3e 0xc4422e81430829 0x12b4255871b0e4a 0x48c1ba80010a8a) (w 0x139c10f884280bf 0x14c418b831908ce 0x219c26184c10a56 0x1044307860b0ade))) (q (q (w 0x1b2c31c83db03ce 0xeb434681d503a6 0x151438287170e42 0x79e09181bf0002) (w 0x79c248805f0e4d 0x1c7c11d823d037e 0x47a0f3c72b06ea 0x176c207407d80fa)) (q (w 0x117426286451056 0x12ac38d87250622 0x6fc1ba8545095a 0x1c92198c0010482) (w 0x130c22e83111206 0x14c4339856f0982 0x1c9c24886cb07b6 0x151412081bf0662)))) (q (q (q (w 0x1f2a198c2150002 0x15a4136861b085a 0x1c9428b816d1472 0x12b425584bb0e36) (w 0x1c1438b872100be 0xdd400085490a8a 0x14c424887270932 0x18343e688670faa)) (q (w 0xf6c20886090c16 0x1b2c26e84e909ce 0x854198812307ea 0x1c7c000854503ce) (w 0x133202fc72b06ea 0x119c2b4861b0852 0x14443ee81e7843a 0x231443387d50a5e))) (q (q (w 0x1044304860b0c1a 0x1c8426e86cb07b6 0x42a485450e0a 0xcc624c84910246) (w 0x17a214c17503ad 0x28e2027c72d009e 0x79a02fc4e909ce 0x17d428887dd043e)) (q (w 0x15242a284dd0a5e 0x182c4338609118a 0x1a320f3c60d0faa 0xc4418e871b00fa) (w 0x145c0b68545098a 0x126e2a4854508ce 0x151426e83310a55 0x7fc28b43318002))))) (q (q (q (q (w 0x12e62a4854508ce 0x69444b82210755 0xeae000823d0482 0x151418c84650989) (w 0x12ec24d805e8977 0x136c1d5851f0e56 0x219c3ea852f0a62 0x183c305860d0ade)) (q (w 0x151438287170e42 0x8f410a8241037e 0x1f444b43ab8002 0x1a340ea86390442) (w 0x103c188831d0e36 0x9040d285450756 0x279a1d5c001047a 0x1314297850d09b6))) (q (q (w 0x183c305856f10ce 0x4a4346831d0826 0x88431c86cb03aa 0x6fc2a286e9112e) (w 0xeac10a8241034a 0x126e000823d0bb6 0x147c0fd894f0c71 0x12ee11e8241034a)) (q (w 0x47c0bd8097147d 0x1cac1c086ab01a2 0x176c1d5849b0976 0x5c39340978482) (w 0x130426284910622 0x15bc290845b002f 0x42a284110c1e 0x1ca21d5c1bf0246)))) (q (q (q (w 0xeac395833110be 0x1514208860b10ce 0x126e000823b0246 0x1caa1d5c3ab0475) (w 0x124439383ab14c6 0x1a3418e83ad098a 0x8ec0df849b0276 0x1514208860f0ade)) (q (w 0x13c04b81230002 0x1c921d5c72d0e3e 0x12b4255871b04da 0x12ee06e83ae8937) (w 0x1194012849b0b39 0x1a3425c831d00be 0x217c09c813b0d56 0x147c39583310e52))) (q (q (w 0x14c426d84910e4e 0x1f541d5821507ea 0x183c305860d10ce 0x1c1438b87210822) (w 0x25c09180010a8a 0xcc6396871f009e 0x1514307856f002d 0x74c0ec8638802f)) (q (w 0x5c209831d0d1a 0x225c290845b02fa 0x6fc09180010a8a 0x15bc22d84c4802f) (w 0xc74209860f0a42 0x151400b813b0d1a 0x5e0df81230002 0x143451c821d0a5d))))))) (q (q (q (q (w 0x219c26284c308ce 0x104c307860b0ade 0x504365868d063a 0xddc1be83810d56) (w 0x8ec0df80170e56 0x151438287170e42 0x281200bc1230002 0x5e429043ab8a8a)) (q (w 0x4ec44b808f07eb 0x20ac209831d0d1a 0x42a283ab0cea 0x5c11b82150246) (w 0x14bc02f85308757 0x104c0b5860b10ce 0x1a3444b831d011e 0xe0435581410272))) (q (q (w 0x8dc1d5872b06fa 0x1c841988017042a 0x42a287050e2e 0x1c7c02780970246) (w 0x1c7c39685db0e5a 0x13e269848c802f 0xf12047c39106e1 0x25e1a38373060a)) (q (w 0x1f8a182c21b0a61 0xf2c4c843318a0e 0xd941ad84d88757 0x14ea25cc2690937) (w 0xd8c31744d383e6 0xf0405583bc89af 0x143644582f689cf 0x108a0f6c35303d9)))) (q (q (q (w 0x4ec1204353864e 0x167605482128b37 0x177a2d8c1c50361 0x100408a45db81ba) (w 0x12c43fd45e581ae 0x1c0c2b785a88bff 0x83c268853d0c9e 0x61c37585470a86)) (q (w 0xcd42a58861035e 0x12b4458890f0dfe 0x22ac4068945068a 0xdc427a830b0962) (w 0x71437781f504fa 0x1fec25a89090d16 0x132c47b87028c27 0x186e32386530b52))) (q (w 0xf0434581c50c26 0xc2c27a832105ca 0x1bbc0fa85470a86 0x1bfc19a827d06e2) (w 0x22c448784b51212 0x20344a28345095a 0x184e3fd84b11156 0x186e2a385430c35)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(1,13097638680886774136866),(11,1135030263077388334),(13,109412682498185),(21,1139544858761240749),(22,111225898334037537991696463),(28,1058466873409495179),(29,1139539913106481325),(39,9039999100585275637930),(47,2535600817311067929355453626384418),(62,113810192195729),(67,932332543839166510),(71,15101116569),(75,986402128183582863),(76,1135041812513890484),(82,15827675724707367387155),(83,1736853),(90,1117027414004367540),(95,3189376806225323373304488776745499767196491790),(122,119859250970779),(123,8412728724089973891266),(134,1094498417932353582),(141,9298280542513307263156),(158,871548477895258300936232370205),(161,1589841044185940016),(167,14905419600110310195234),(197,874060931337319454066462130256),(198,10994736881380184383498),(225,1657391190573965353),(243,58654720914826119164822621346009989149),(246,34346715893769085497495991580828807711499473190978),(247,8412710709141305884866),(248,15975402818378354040852),(250,125909115060319),(268,14020088512500382261301),(282,1121521666105114818),(289,16309248216),(290,139104597016685),(296,15705358563),(298,130306826453197),(299,14499591248083033849922),(311,100949106390483070995275783),(312,2028396958341460053294926044348446),(319,15503917191),(320,1035941177416278150),(321,2596457946921811380666007826989085),(325,1013423726283341870),(327,124523196739434889154707464),(339,316941969755165780562046828561),(340,16242270435),(342,70730278001252019864174786),(343,16711999704),(344,12175256455500821782538),(345,262466865186225991416331452422),(346,13282196222757367775272),(354,981897982156300426),(355,1053955576194228362),(356,1053962173263995018),(359,1630361895557636173),(364,13318999609771288756258),(374,3039579),(375,284758551601769319140658896910),(382,8117553796213345214663),(383,8302016731701142880394),(386,114852675792881974466011165),(390,10588854480660022771726),(401,1364661062817415216),(408,15237587128865224638526),(411,316944085707459067779077111825),(413,139104530219221),(417,1094498968963555482),(421,1089990970819895442),(425,1013430876330262673),(428,126034796753829742013726740),(453,1026940025743884441),(458,1008926173097484383),(460,9187505493132019597506),(461,9335079445721024839833),(462,9187505488733100589209),(464,9335079445721964413122),(465,16711950489),(469,316941969865886788396133883930),(470,316945294633278682408251818001),(473,15385007945872021471258),(499,9335079443522806939842),(504,2596457949339663019895266176401437),(505,12986944728738331623441),(506,16711876777),(516,118761484132488),(518,8412670172896100368519),(532,97318457409680),(533,194621209362531),(534,194621209395299),(535,15975159623998677270554),(536,128658297348290),(537,16242229475),(542,1053965471932301407),(564,113811131285550),(568,2596457949339663019895266176376849),(569,128108541313192),(570,37783211994015006775017520),(572,316945294891546613540287283232),(573,1135041812513849533),(574,115154907121677145612156960),(577,267427389981714209783853432858),(579,1139514621251797055),(589,133605831155925),(594,138554371817644),(595,130307833036972),(596,138554371571884),(604,73450656274819160408129730),(605,104575551798932480008347677),(612,1089990971155439762),(617,139104597278901),(619,68917073748282960992862402),(627,120960977551507),(629,10551947470165694996502),(630,9334849734099327918126),(633,136905506881717),(634,1026942225639678146),(637,1135043461982863540),(638,1135041812513849524),(639,1026940026280878283),(640,76171477315282266889027794),(646,13023824698389683585038),(657,539802914745270832856896209035),(660,198094285153421644000561152017),(678,1945625415687847998),(685,14351864145614343323654),(686,2941243),(687,14499438098204019736582),(688,14647012050793696149510),(689,14315123789751604543522),(690,14942159955973048975366),(691,15089733908562725388294),(692,15089887040847405711394),(693,309517352092166872829467533338),(694,133605361270938),(695,3481969),(696,129662016957052695708565536),(697,3547451),(698,1860051525075624034),(700,3350797),(702,3514641),(703,3547409),(704,14499591230488700059682),(705,3547417),(707,3514653),(708,3547421),(709,3023135),(712,316948316837003108563388940302),(713,11812470845),(714,14647165183078376472610),(715,12550799533),(716,15790935377641258524692),(717,11812462737),(718,103366643761299),(719,990912328437547147),(720,2596388618048186549767876326457370),(722,3383599),(724,13577380167729191452720),(725,1364661063757054014),(727,10738720915),(728,11142112669538808111118),(730,127007485812883),(731,128108541313201),(732,14647165200672710262850),(733,3383611),(734,267427390867306544109615136794),(738,15638134985),(739,14942313105852063088706),(740,16645005523),(741,130307833077932),(742,711649014735487006),(743,2028448957264014187361744988487686),(744,1035908187906162790),(745,80273610948636),(746,1116972981198831736),(747,15052993570294320398402),(749,94905289007702009469853725),(750,1053922586415644778),(751,94905289007684416478355482),(752,16711876809),(754,86441553689108172293513230),(755,3023183),(758,534828786951366930636206489614),(759,3514703),(761,282280555201983913344918634514),(762,114852675792889122835488860),(763,21270102396309607776060447882545332256),(764,139104932921525),(766,3383643),(767,127008626688095),(768,9335169527061367455956),(770,3514715),(771,299612622926008835875686055961),(776,3023201),(777,554660311538000111745310122014),(779,133605831123154),(781,4817282225993962754042339458605019552136167454),(782,13614242119134078582854),(784,3449191),(789,129205167038618),(790,3383659),(793,3481963),(794,123709353738286),(796,810743601982406702),(800,130307229155533),(801,133605831188693),(804,3039591),(805,9298275992726473170974),(806,287236849679566781135001829418),(812,2842959),(814,1139514621251878958),(815,8744783628215627874498),(816,1720455),(819,11585118278274960023581),(820,1121530463070748872),(822,1612355193965133894),(823,16617155289764583561958767352223170594),(828,76171366630316974051852488),(829,130307833110700),(830,1715937986267111512),(831,1891582220159402046),(832,139104060407995),(833,316948316837003108563388907534),(834,1135040709445189804),(856,684627416971264024),(872,104579868404601372392775759),(920,837749804301860922),(933,981864992377716826),(938,316950433342833845773883916336),(945,1134987379708313724),(989,133605361385670),(990,1008901983707070513),(991,13429788191944845393964),(992,14094557385),(994,1612353544764842051),(995,1612353544764842019),(996,9298280542512233480372),(998,3383655),(999,3383583),(1000,1117019166458323040),(1001,9150621011629736509529),(1002,3449209),(1003,3088753),(1004,9150593986187708997784),(1006,1693419988130259032),(1007,106691171848117653227126798),(1008,106691171848117653227094030),(1009,1860057022767808574),(1010,139104932790453),(1011,38690090862208159234850878),(1012,1589841045125578814),(1013,316948316947827718983336312864),(1014,4464634540025912688710),(1015,1035907085978312785),(1016,3481959),(1017,124524082331790108523298872),(1019,133605428519114),(1020,1117027414004408500),(1021,123159128031327),(1022,38689980145715469714325566),(1023,3547423),(1024,13613976375965979590670),(1025,1927611017178366014),(1026,316948316837003108563388940310),(1027,2482463),(1028,12986944728738331566097),(1029,708130115585585138057680773134),(1030,123159933337695),(1031,91277847263391892245962766),(1032,747772005199160331514836926478),(1033,13423018121),(1034,1712329),(1035,110514274681000),(1036,1616862642218795088),(1037,4612231012813084688454),(1038,1892568),(1039,91579599102934788543299598),(1040,15100797070),(1041,16712007833),(1043,1666466560221274194),(1044,3121523),(1045,3514721),(1046,1139544861915447469),(1047,2744623),(1048,86745150360733360006496288),(1049,2892123),(1050,2842939),(1051,3416379),(1052,2580767),(1053,827042477460491789297842208840),(1054,1008886590141939808),(1055,1135011022429913265),(1056,138550948823200),(1057,2028448957264014187371642338213922),(1058,76472970819351584162988192),(1059,139102986281120),(1060,1139531116141191322),(1061,3481903),(1062,67705712620638843091812430),(1063,107214867251355),(1064,986394981693612166),(1065,14765744323),(1066,125909115551839),(1067,1135030266030424159),(1068,16980418780),(1069,5132063721131487774830535204421812),(1070,75264155693712196463329474),(1071,133602341011519),(1072,3547439),(1073,139099966382240),(1074,76472970792326687528386754),(1075,3416445),(1076,3514655),(1077,16712106137),(1078,125356406612143),(1079,1135006074023149614),(1080,16980418748),(1081,1135006073687965820),(1082,67706487482978475872878638),(1083,139104933011672),(1084,8265123210014256840799),(1085,2892079),(1086,1589804756543856654),(1087,14698610835),(1088,102816082550923),(1089,195),(1090,1843359),(1091,115154907121676045832028192),(1092,3383631),(1094,3416411),(1096,10588854480660022738958),(1097,136354475286653),(1098,16644833409),(1099,102266259619903),(1100,120407261962387),(1101,927837191353917486),(1102,990912328639307915),(1103,1117012564959494239),(1104,1612355194971807814),(1105,1117005967889727583),(1106,783706608773414958),(1107,9799024774),(1108,927821796849270862),(1109,1035951070201561183),(1110,8929278060856559296542),(1111,8634085096041432768608),(1112,73148646171804746002489439),(1113,16309330130),(1114,1035930179480633371),(1115,2040037),(1116,1135030266030194781),(1117,37783396492995787353686090),(1118,94904624722236330264092698),(1119,232756606400986244287413043217),(1120,3449203),(1121,3039547),(1122,3383667),(1123,3039601),(1124,124524082331790107717861432),(1125,1103511116020621519),(1126,123159933730911),(1127,123709555384480),(1128,3121521),(1129,3416435),(1130,3088755),(1131,1697921938490286178),(1132,13651153631026862776402),(1133,67707926288481080732336224),(1134,2580783),(1135,1135009372759785644),(1136,9150422825756194070571),(1137,1089994268951330911),(1138,1117015866715603039),(1139,1135030265225117791),(1140,981853444283801659),(1141,3121467),(1142,113810192195719),(1143,114852675792886373586575389),(1144,13577380156183648002065),(1145,13577272065944166195217),(1146,1058469071358771295),(1148,911198830801367139933504667696),(1150,1008893188150911000),(1151,123159128334431),(1152,8264852994036614611039),(1154,139102986404021),(1155,61484137663793039905343292652800270434),(1156,1008901984646586414),(1157,8264789916147932979215),(1158,990912328639144083),(1159,1053965468711075935),(1160,106390194929471084095053841),(1161,76473708765686722736128212),(1162,13355929156954310008879),(1163,3416427),(1164,8265069166818728394847),(1165,15385435771892159299610),(1166,1950092727538901034),(1167,15680200890347055079441),(1168,139100771664026),(1169,1008919578711679034),(1170,1035951074228093023),(1171,1139545411738575036),(1172,14698438810),(1173,1035951073422786655),(1174,2028463814962558657141726528421898),(1175,9298086821201158496334),(1176,106390194929471084095463456),(1177,14020102025498220789820),(1178,1026944424193155276),(1179,14497210569),(1180,15101190345),(1181,8412710712439907877058),(1182,125359158345937),(1183,114363102478471),(1184,68916852346815081822617794),(1185,1026944424662892738),(1186,14094557319),(1187,856686849419560108616812060701),(1188,6420115509326666539037),(1190,16711876713),(1191,136903694622889),(1192,309517352092166872278503735313),(1193,118761350373583),(1194,267427390867306544109615177754),(1195,123709555318944),(1196,5132029054579147438046885275254956),(1197,120960977617043),(1198,1417376),(1199,102815948423322),(1200,136903694885065),(1201,123709823721632),(1202,9335169527061367455961),(1204,114852675792881974398910493),(1205,114852565031345592023351325),(1206,1008919577906372654),(1207,2596457946921811380661609713369117),(1208,13577380158383074320457),(1209,15100797082),(1210,1139539913039519898),(1211,1026932878515650713),(1212,14056842373115293548570),(1213,1139544861244612796),(1214,21269615559050744104900861743958540310),(1215,120410617782426),(1216,123709823754385),(1217,316948316947827721182896439328),(1219,2596457946921626769094689425801242),(1220,1008903084158681232),(1222,114852675792889122835365948),(1223,1630371791766306890),(1224,316941969902793790644325449754),(1225,21269615559049534883933341935431008270),(1226,1612355194971807842),(1227,86441664356061815668711446),(1228,684626310412361752),(1229,15503868111),(1230,8523382146040390180910),(1231,136905506963669),(1232,871548477747684348347361263641),(1233,11342708881),(1235,547208187344234251881265217568),(1236,126455716888710),(1238,1873567821649920062),(1239,2596457949944125929702580897972253),(1240,13208413757209855221863),(1241,1715941834691952702),(1242,316950433342874385868051415102),(1243,316950433342874385868051169340),(1244,316948317353701132848765468742),(1245,232756606400986243737321676817),(1246,38689980082641982905081882),(1247,38689980082641982837833754),(1248,316950432973831392711686725658),(1250,11812413585),(1251,15503868039),(1252,104879037654952797627088928),(1253,13577925168710481346668),(1254,123709823844433),(1255,16980074656),(1256,13614273655877214765116),(1257,16712007769),(1258,14094483545),(1259,16712106209),(1260,136904298954960),(1261,1013412182418006079),(1262,15532689992000989839430),(1263,932332544376061998),(1264,3121511),(1268,136904701575337),(1269,38690238436163498361454672),(1271,316948316837138248990689050650),(1273,16711950546),(1274,11584965139944509358111),(1277,123709555343519),(1278,123709555318943),(1279,1058469622188753101),(1280,128108541542600),(1281,1121522766355038408),(1282,114857140314786375599358012),(1283,16712007797),(1285,1720391),(1286,1909596618668884030),(1288,9187577552375861838018),(1289,986407629701660874),(1290,136905574031573),(1292,127005270818862),(1293,316948316947827721182359568416),(1294,547208187344234251880728346656),(1295,1441853),(1296,981886983751155847),(1298,10738720907),(1299,708130115142863265445177409553),(1301,14497226959),(1302,13651694061332678328402),(1303,2596440611529356789758327236280337),(1306,14698610901),(1308,2535571101611267883558907536539682),(1310,1020110954126849414986589732944),(1311,95668787216528),(1314,139104932790485),(1316,136905641173205),(1317,68010194893606106181468304),(1320,1769555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1313118,get4 s1313118 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1313118 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fa311c1350d8d 0x24fa309c7fb0c26 0x184c11a838b0fb2 0x9f41b886ef03ea) (w 0x20343fd8945067a 0x15cc10a82088717 0x184e2a5861b0a7a 0x1fec1b9893d05f9)) (q (w 0x1bbc0fa8269067a 0x1fec1908325101a 0x1fb420389b885fb 0x151c2a184270c96) (w 0x243a203c70108ba 0xef4406461b895a 0x195610d89548c5f 0x86c2ef88eb1265))) (q (q (w 0x240407786eb0bbf 0x34c40685430152 0x1b1c1e2861b0caf 0x12d4484862f078e) (w 0x20340fa88650e06 0x1f043fd89450dde 0x2304516461b8ff6 0x18be10a86310a76)) (q (w 0x19542de84810e06 0x1bac363848f030e 0x34c1db80ef05d2 0x27723acc3350a8e) (w 0x1204290863108b6 0x6043818491080e 0x1743ac80531092 0x9a4484890f1162)))) (q (q (q (w 0x9cc1b584b5095a 0x151c03b830904d6 0x22ac37a86ef03ea 0xcf417e87fb0962) (w 0x203430d83450dfe 0x9f403d830880a7 0x20341a3861a80f7 0x186c02989008c37)) (q (w 0x14e17e87fb00f6 0x241a03dc7c10ff5 0x151c30dc91711a6 0xa8c11a87008eb3) (w 0xa8e377845b08ba 0x22c43ac861f0892 0x1bfc01484b11156 0xeec1a283b51202))) (q (q (w 0x151c139807b068e 0xb0415b82fd03ea 0x23d448787fb101a 0x2a4480402980a6) (w 0x1ee1df837304fa 0xa413483e7067a 0xb0415b86ef03ea 0xa63fd880d00a6)) (q (w 0x1bfc203838906dd 0x9a41a380a90686 0x9cc45584311202 0x7d4135827b04fa) (w 0xb0415b86f50dde 0x1c0c24887fb101a 0x14c47a890f0052 0xd141a1850084f7))))) (q (q (q (q (w 0x1c041c088bb0dfe 0x188422442fd8e06 0x8d41b843438c62 0x10c44bb88fd05fa) (w 0x1bd437781f5088a 0x1fec40682b7054a 0xa402988f5121e 0xeec1b9402984f6)) (q (w 0x9ec2ff88ab0052 0x24ca014c80d00a6 0x1b1a029c31d110e 0xf1448483c70cae) (w 0x1c0c40684b5077a 0x1fec1b9827d121e 0x9ee3fd83730606 0xbf629086790a3d))) (q (q (w 0x117426588c7097d 0x151c2a187010c96 0x9a411a89608713 0x86c1ed8052880f) (w 0x4dc07786eb0d8e 0xe5c1c588fd1202 0xb8c1e082fd06ea 0x150c203825d056e)) (q (w 0x1bd437787fb03ea 0xd1c38180290d16 0x101e4068345067a 0x191c318c8610365) (w 0x24240e285a90caf 0xadc18484b500c2 0x20343fd854b0a86 0x18ec3e684488cf3)))) (q (q (q (w 0x151c2a184bf0f83 0x1bd4014868b063a 0x19e411a894d0922 0x111437781f5080e) (w 0xa4345831d0712 0x243c38184910dea 0x20341a286ff1162 0xbf2203c27b066a)) (q (w 0xe24203827306d6 0x1bfc458831d0922 0x9ec19a8345067a 0x1bd440687fb121e) (w 0x1c0c22280290d16 0xe2625687fa84f7 0x9ee3fd84ad04f5 0x6ba203c8d309a1))) (q (q (w 0x152c323867990c2 0x1f2e11a85208f87 0x1bbc22d845d0e02 0x18ec46284d08fb7) (w 0x151c3ed88f30fdb 0x1f0c26147db8dfe 0xfa43ed47c3891e 0x184a3edc345066a)) (q (w 0x3bc37581870f86 0x150c3ed83c101a6 0xc741a286ff066a 0xe2c4804613838a) (w 0x7d425a89090c26 0xa434586f50ff6 0xd144588347121e 0xe2e13d8389101a)))))) (q (q (q (q (q (w 0x1fea309c4b51211 0x89437547c3896a 0x14f426d864d030e 0x714261848f0a6e) (w 0x1d6431e8543063a 0xeec1da87c31212 0x1bfc458838b054a 0x1a2c37a8335068a)) (q (w 0xe24487880d0052 0x227403d438b84f6 0x1ee1c5880d0ff6 0x105c151891f0c1d) (w 0x4d41ba84f5053e 0xfa413986c706da 0xc7403d83c707ce 0x20343fd81f50a86))) (q (q (w 0xa434586f50dde 0x1fec309838b04f6 0xa425886fa8053 0x192426640298ff6) (w 0x3bc076890080f7 0xf1c36b85df0e6e 0xf141de879101a6 0x2514139830310ca)) (q (w 0x20340fa854306e6 0x242401483fd0e9e 0x1fec256890f096a 0x12444b2879081db) (w 0x2354265427b891e 0x24fa151c5470fba 0x6ac253838b85ca 0x13743c886010a76)))) (q (q (q (w 0xcd43c782a309b6 0xa41fe878d067a 0x12b445883bb06ea 0x22ac40680ed068a) (w 0x14da151c7fb0962 0x203407683bb0716 0x1d3c0fa82350ff6 0xe2e151802907fa)) (q (w 0x158405980b70149 0xac42f186d70b72 0xbac23f84810312 0x1c2c3c2874d0752) (w 0x34c01483fd066a 0x22c448784b51212 0x20340768345095a 0x19443fd84b11156))) (q (q (w 0x1cda052c64f0c66 0x14f410a8225117a 0x152c22f80a5091e 0x22ac069802907fa) (w 0x243c25a89090962 0x194c2b987fb095a 0x132c32787f10892 0xcd42a3838b09b6)) (q (w 0xd1425688b10f1a 0x12c4455880d01da 0x8d416580130ff6 0xa41fe874f03ea) (w 0x626151839711fa 0xac62a387f10891 0x151c158864f09a1 0xff41c5c78d066a))))) (q (q (q (q (w 0xd1425688b10052 0x12c4455880d01da 0x29426845b98ff6 0x1e4424885b908be) (w 0xe5c16588fd0312 0x151c00982a3046a 0x1e3419a874f03ea 0x22c4487802907fa)) (q (w 0x20340768345095a 0x2963fd84b11156 0x169c0c4c91b0a79 0x19c2b581b10f22) (w 0xb9419086950f7a 0x1b5c14c818704d2 0x12407783090e6e 0x242448780a51202))) (q (q (w 0x7d42a584b5095a 0xa41fe874f0ff6 0x34c1b5833d068e 0x29640680ed0776) (w 0xa8e40688f50781 0x11fa191c3230365 0x8d43e8827b0686 0x22c41e082a5056e)) (q (w 0xa8c48785ff1156 0x1fec0fa8547014a 0xd1401483fd0e9e 0x2002052c0ed101a) (w 0x1fea13dc5a9030e 0x18bc3c842a3926e 0x61c32a84810b7a 0xba439b86d7091e)))) (q (q (q (w 0x9f4480804501de 0xd1c19a854706e2 0x9a406989090f1a 0x243c1a288b10546) (w 0xf0425888ab095a 0xcf405287fb096a 0x1d3c0fa880d01da 0x1fec515802907fa)) (q (w 0x24dc13442a3814a 0x7d405282a3056e 0x3b419e874f0ff6 0x29601483fd101a) (w 0x212422d87cb0fa1 0x7d440680ed076e 0xff43fd80a50e9e 0x101c30f42a38052))) (q (q (w 0x22c41c543438892 0xd1401483fd0712 0xe26455880d01da 0xa8e3fd84b10546) (w 0x5a40a984fd0cd1 0x1f442908393127e 0xcf40fa838908b6 0x1fec25882a3068a)) (q (w 0x3b440680a5076a 0x1fec25a802907fa 0x131429087d08547 0xa6c27a830b0a86) (w 0x9a425883250f7a 0xcf405282a305c6 0x1d3c0fa880d01da 0x1fb43fd802907fa))))))) (q (q (q (q (q (q (w 0x12c425688ab1162 0xd143c683350a8e 0xff43fd880d01da 0xa63fd84b50052) (w 0x2961348363077d 0xdc2076c0e50241 0x47c01441f58992 0xe2614982808547)) (q (w 0xd1c1c5c37306de 0xa403f80831232 0xed625a88cd0966 0x3b448c80e90241) (w 0xa425a88cd076a 0xd140fb84d8876b 0xed60b183b4880f 0xa407480e51231))) (q (q (w 0x25fc05244c9919a 0x4740548394814b 0x8222dcc029023e 0x12b43c545bd91ba) (w 0x25141ad83708bc7 0x3a446d45ff84fa 0x18be08e80288c27 0x18be317801d0991)) (q (w 0x18bc0428081114d 0xa42dc88990052 0x9dc13442a38546 0x3a407288a68b73) (w 0x5a40a981e48c5f 0x39c26384b10c93 0xa41da862f10f2 0x169c0c488568c9b)))) (q (q (q (w 0x1a4c0e281af0ad6 0x205413482e50642 0xdc4184833f09ea 0x220c069854b06e6) (w 0xed438e818710aa 0x61c2a5820a8313 0x19561da83f90e3a 0x714334c13b0d25)) (q (w 0x4ec47986928e17 0x1574225474d8ade 0x157606985470caa 0x13bc26c836b0a3d) (w 0x9ac2ae845d0f02 0xa8c385856b10ae 0x1c7449280d30052 0x10c40c483b507f2))) (q (q (w 0x1dfc25684b10efa 0xfe436a87350c9a 0x21e407380511106 0x14da0c4c0290c5e) (w 0x1ef42b5879109aa 0x205413482e50642 0xdc4184833f09ea 0x1c7c44180d306e6)) (q (w 0x1f44225455d876a 0x151c1b584d50a3e 0x1e3a326c26b088a 0xdd426d84ef0fba) (w 0x1936326836f09b2 0x157232ac21b12d5 0x220c23b84310c9a 0x1f542e087f1088a))))) (q (q (q (q (w 0x61c2a5820b0b7e 0x1e4406983b50e3e 0x82c2dd866b0caa 0x2154069854b0c92) (w 0x111436b877700a2 0x62439b871f030e 0xed4317887901ce 0x4ec3de44318052)) (q (w 0x15761da82a30052 0x24940c484310bc5 0x2a4014862f0962 0x16a430884168313) (w 0x105c18e8668882f 0xfe4091854307b6 0x10c61fc870b0daa 0x14ec29c82e707dd))) (q (q (w 0x198a32ac20f0c9b 0x1e0422e87dd0e9a 0x3e432a84db09de 0x1df4492843110ae) (w 0xd2c38e84ad0962 0x17fc0038005076a 0x9f41b88375128a 0xfe415180290312)) (q (w 0x82446184ca8863 0x132e21384ca8cab 0x1472334c3db0bbd 0x28040f2870b83ee) (w 0xa8c0148139074e 0x4ec1998265102a 0xeec18488150962 0x251421880eb068a)))) (q (q (q (w 0x1c2ff827d06e2 0x10c615180290312 0x19523a6c1c50d1d 0x14f429b821509b6) (w 0x1b5a32ac5470a96 0xed438f855d0ad6 0x205432f86548ad7 0xedc3c68309084e)) (q (w 0x1e4407c83450776 0x34c39b81870ad6 0xcd42ff8007000a 0xed438f827d128a) (w 0x12c43c484ad0f16 0x10c40c488830f0e 0x15ae22d8a068863 0x10c407581e10695))) (q (q (w 0x62400385ff128a 0x274426041898052 0x148428f845b09b6 0x195645b87a08863) (w 0x62601481890241 0x197e3b583fb0f0d 0x187a2e2c29d0b89 0xbc42268485122e)) (q (w 0x238c177842705e6 0x23342a38661068a 0x284a177c3b512da 0x15bc47c42f18916) (w 0x81c50085c10a3a 0x123c254821b04ba 0x65429d848d11ce 0x7940ab81f303ee)))))) (q (q (q (q (q (w 0x197c1da854b0a86 0xbce219855d0e6e 0xbca226c06b0365 0x23340b38661068a) (w 0x10f40c382ee85e7 0x24ac1dd83b705e6 0x1d9c36b81670cc2 0x34c1da896d0e6e)) (q (w 0x48407480eb0992 0xbbe0c488cd0052 0x792179c3b5096d 0x12161da819502ae) (w 0x150c1ed821b130d 0x1724269448b8a96 0x127c24e815b046a 0x123c245877509a7))) (q (q (w 0x57c32f8485091a 0xbcc47f802106e2 0x59c33083450866 0x121646683fb0e66) (w 0x122e32f88ff09a5 0x134e2b0857700b1 0x122c47383db1381 0x12140c0848d091e)) (q (w 0x57c2a5854305e6 0xd14219802106e2 0xfec39981670cc2 0x19841dd83b7119a) (w 0x3ac07484c901a6 0x48417783fb0da6 0x3b40148189119a 0x3b60c488cd0052)))) (q (q (q (w 0x1b5a0c4c53508f5 0xbbe10d86d307f6 0x8142e0884b0369 0x3b4030854b08f7) (w 0xbbc1da896d030e 0xdbc00f838885df 0xf1c499438986e6 0x150c48c804d0782)) (q (w 0x3b415180290232 0x7410a88cd11ce 0x248c08c821303be 0x231433588e705de) (w 0xa41c4833509a2 0x24ac21380ed0546 0x6d2177c54711c6 0x194c43082ef0302))) (q (q (w 0x1842a3854b09a2 0xe2419a83b512da 0x238c495842701da 0xbbe00e89188303) (w 0x3b41c483470096 0xdd43ee4485919a 0xe448c801f06e2 0x196c335898d078e)) (q (w 0x150c26e84cf118a 0xd1c19a892b0a8e 0x84c10a88e711c6 0xd140c0843d090a) (w 0x3b408c88cd0712 0x1232245c0290546 0x132615d83c105ce 0x17822aec1ab0951))))) (q (q (q (q (w 0x23942648269046a 0x220c08c84850916 0x10f4219833d0cbe 0xa41c483450302) (w 0x60646680ed0546 0x604242c01d0c91 0xe241a28347076a 0x12120c0c8cd01da)) (q (w 0xe241a28347076a 0x84a245c8cd01da 0x13402583c10312 0xdc428d801f1232) (w 0x46413482350b8a 0xd1c19e865f1106 0xa8c0148389068a 0x15de24588cd01da))) (q (q (w 0xed42bb8975096d 0x3b415180290232 0x14e22bbc8cd0302 0x89410984890b92) (w 0x122c0c0811905e6 0xa407683890aee 0xfec34841818546 0x9dc05242f38d2a)) (q (w 0x296441837306de 0x122618e83151099 0x792245c547104d 0x248424585390452) (w 0x234c31d84c3091e 0x150c0d985a70b4a 0x71402580610a96 0x122447183b512da)))) (q (q (q (w 0x14005807305e6 0x1342b683c5066a 0xa407688cd0232 0x84c491448b8546) (w 0x6c44998187042a 0x191c31e886110ce 0x10f424588e70b52 0x150c1e083c70956)) (q (w 0xa8c08c80610a96 0x12c0268181119a 0x12241da896d038a 0x14005807305e6) (w 0xbba179c02901da 0x197c0c080a5068e 0xbcc46682a30232 0xe52052c0ed0052))) (q (q (w 0x2941838373015a 0x25c453418181da 0x20415181190302 0xa407680a5010a) (w 0x25e1d3836e8053 0xf02052c4ef0a39 0x69c25340ed878e 0x237a0c0c23b0a72)) (q (w 0x54c151c15102ea 0x14f2179c16905df 0x4fc01443958946 0x10f62a384ca876b) (w 0xa2244c4910a59 0x109c266448b910a 0x1c434544cb8a8e 0x19c348457780d6)))))))) (q (q (q (q (q (q (q (w 0xa22f0c5770de2 0xc542624653871e 0x156418884788cbf 0x1d66038868288f3) (w 0x1564188850d0829 0xaec1f183c08a1b 0x1bc406a86d28f0b 0xf6c20847c38e66)) (q (w 0x15762ae82128f97 0xec23edc91d0a99 0x152c2a283cb1392 0x1cdc1d187428fdb) (w 0x1e740ad47f58d5a 0x200639d815a8ff7 0x152c1d8865905ed 0x12bc39f82ab062a))) (q (q (w 0x203607382128cb3 0xede1db835d0695 0xbda412c6f902b5 0xc5415585a90bce) (w 0x14e41b380b48bcf 0x24ca42ac53d104f 0x152c2a282ab12f2 0x219646b851290af)) (q (w 0x179e2a585450bcd 0x1fb615583130fd9 0xbb626682ed0761 0x210a43cc0dd0fd9) (w 0x209c01d4885843a 0x2d201dc227093e 0xb9c2534827924e 0x13ea443c53b0a72)))) (q (q (q (w 0xf2c37244fb904e 0x38c41e48278792 0xe22445c73701ce 0x38c400488f938e) (w 0x15140e283ac9133 0x15141d548ab8a96 0x22f622e84789163 0x230e37186dd0da6)) (q (w 0x1e043b288bd0ef5 0x22f62a588c31162 0x104c22e83110ee5 0x17f43f886090896) (w 0x15242a283af0c06 0xe0435246038a96 0xf2c30148c38dc6 0x1e041c086b48c07))) (q (q (w 0x180e4618603119b 0x1cda46bc7ed0e4d 0x37445848db827e 0x1b2c355871f0702) (w 0xd14117872b0e3a 0xf2c36648dd866a 0x12cc1c548e38e6e 0xc5415582f491cb)) (q (w 0x239e071811c85eb 0x23ae330802103e9 0xb1e1e2897f058d 0x9a2041c0830241) (w 0x1e445343418682 0x7d4447407380e6 0x3ac4538085003e 0x235c38f401f81ce))))) (q (q (q (q (w 0x1a3438e871b0d96 0x7d6044812080f3 0x974131834b012d 0x1b541ed8782812f) (w 0x1fb43504827904e 0x1fb63b986e30f62 0x1a7a447c92f0ee1 0x1dfa46bc6a309ba)) (q (w 0x13bc29c48f389ba 0xbe4444828e91eb 0x152c187802508c6 0xbe414284c4851f) (w 0x15ec2be88890c8a 0x152c2a280250126 0x88411e4025862a 0xc3e41388b8850b))) (q (q (w 0xeb2231c4910df9 0x9a22bdc381026e 0xfba195c3290656 0xd9c17183a107ce) (w 0x147c14e8a008afb 0x97c50148278a3a 0x22e641384fd06ca 0x5b40f482d50cdd)) (q (w 0x14b429584bf0336 0x1bea0cdc5510982 0x19ac3e684ab0892 0x10b437983c90a5e) (w 0x1bf42a884c7068a 0xf2401c86f2885b 0x2314335852f078e 0x10b437f81e5099e)))) (q (q (q (w 0x2b419a86fd0aa2 0x19be1b080a6885b 0x10b42e68019019e 0x1a9c1ba8385015a) (w 0x95c2fd85c70c32 0x130212bc6f70dda 0x89411d438588ba 0xfbe17183ee885b)) (q (w 0x15f629c857d0a79 0x1bea2fdc05101e1 0xaac1d84619915a 0x146452482fc91ef) (w 0xdb247cc5250536 0x23e438148fb84d6 0x1bbc07b84f109ee 0x1c14048f98df2))) (q (q (w 0x27cc1af834b06e2 0x23e428c829b0752 0x154424887fc8753 0x23e60c384808ffb) (w 0x1ee247ec3c70a79 0x224e44987910aae 0x27ba47fc4b108e5 0x902480c22f01ba)) (q (w 0x9020dbc11f036e 0x73c12049038372 0x242605681e4920f 0x11ca487c1f709aa) (w 0x15bc32f49198536 0x97c131832e9237 0xc744e484ba923f 0x1514371878f0796)))))) (q (q (q (q (q (w 0x1fb43c749238a96 0x1d9c2f782f48fdb 0x180c312878b0d2a 0xdbc13583350896) (w 0x1f4c3f6845d06e2 0xbd62a5854906ea 0x1e2c3b388570f21 0x147c487836e8c07)) (q (w 0x4ec09f82f50c4b 0x12d4069812306ea 0x80407a84b3095e 0x18943c040f59206) (w 0x1ad409f87770702 0x8041ba80f50de6 0x229a07ac9030462 0xbd607280e902c6))) (q (q (w 0xbd43f6c6250e01 0x1ac2492c3750702 0x1a9c07280e902c6 0x1bd40b1861281cb) (w 0x1122072c0e5124a 0x18ec3dd87cd115a 0x124440d84bf04d6 0x2062074c45d0dfa)) (q (w 0x22b44898449091e 0xf941de8345067a 0xc5422e80e90e06 0x1bec25a84af0de2) (w 0x1a2c37c80510966 0x1ac609f8701028e 0x1ac407880ab06dd 0x3d4072813f0c4a)))) (q (q (q (w 0x15242a2820106ea 0x1732072c9030462 0x3d61b7834702c6 0x3a420f83e50e05) (w 0x1bc414083150522 0x59437d84b5095e 0x186e1f2861a8d63 0x3a422487030c3e)) (q (w 0x1bf4456831508ba 0x1bec25a84af0de2 0x15141a286ff02ca 0x3a611887010a92) (w 0x1407486b106d9 0x1bd40a3868b01ea 0x15141ba87010702 0x1a9c07289030a92))) (q (q (w 0x6e411d40e98462 0xdd431280e881eb 0xd1c00840e98402 0x484041836f00fe) (w 0x278422446b19106 0x3a407286b09033 0x2b445340e986ea 0x484041836f00fe)) (q (w 0x734115823a8107 0x3941ba80828d63 0x1bd41c087ec8107 0x1bf2072c6a706ea) (w 0x12d425786f110ae 0x3743f6c3d10436 0x209240dc2310d8e 0x1c0c27c815d0d62))))) (q (q (q (q (w 0x1bcc1ba851f1036 0x206e041823101d2 0x7dc42bc15d1049 0x215a492c6b10462) (w 0x14fa42bc6b10462 0x172c29f4927894e 0x187432f492b883e 0x1bec378845d115a)) (q (w 0x24ac1d0827704e6 0x1be4377837104d6 0x8ec0ee84af037e 0x1ac449288570452) (w 0x187611887010a8a 0x206c30e87ed0e05 0x3740a3868b06ea 0x240c10080e50d8e))) (q (q (w 0x3a411880830de6 0x109440a82688107 0xdd409f863513fa 0x1caa072c7230e32) (w 0x39438f83810c4a 0xdd404188970d56 0x18e2041c22f0402 0x9040d281f902f6)) (q (w 0x4e406680d1047a 0x4e40db40e586ea 0x396041822f01ca 0x73441281f90199) (w 0xdd411e8241039e 0xdd414b837081d3 0x5740b1802e82f7 0x225c074814102f6)))) (q (q (q (w 0x8c407282010106 0x29c1b0836e805f 0x20c0178375019e 0x1b1c18e813c805f) (w 0x20e09181410d16 0x39628284ab0df5 0x48407380e3114d 0xdb414a852081cf)) (q (w 0xf1c1df830e81d3 0x175c0368566827b 0x6de0d385ca82f7 0xeda0c4c3670311) (w 0x10fc50041f98156 0xede0a089a2852f 0x16a20f7c24f03dd 0x153c4c645a98aa2))) (q (q (w 0x18762a889328b97 0x289a3f6c3ff128d 0x1004405481b8806 0x5e01480169017) (w 0x24c223cc3fb08f1 0x55c01d48578ab2 0x240e1c980e88077 0x1402492c8530559)) (q (w 0x91c2f945019166 0xb62ac802c848f 0x19a22efc5510bbd 0x22dc41345f38ab2) (w 0x209e09a88788cd3 0x27aa3f3c5550fcd 0x100c45f48798aa2 0x24ae21c8a38917f))))))) (q (q (q (q (q (q (w 0x11c21d6c5590759 0x10e402f44718aa6 0x14e2ac805280bf 0x17da20bc551082d) (w 0x9b414744398aae 0x15ee2ab857a851f 0x28f2041c5590105 0x15440c545f78aaa)) (q (w 0x10c62a884308317 0x25c2497c22f0cf1 0x8c440549318ab2 0x24ce1c989369017) (w 0x215a472c4b511c9 0x15542fa485787f6 0xfee1fd850c8beb 0x25ba286c4031375))) (q (q (w 0xe0c14749378aa6 0x20e09c8082851f 0xb2213dc55104f5 0x1b9249ec0510772) (w 0x3c24a3c7910252 0xefa4a5c005000e 0x67c421494d878e 0x40c08083d507b2)) (q (w 0x1122080c0d9015e 0x145104103884e 0x20ac20843d98242 0x152c2a2828292ab) (w 0x2586114823a8507 0x259e3ba83130d45 0x25ae34483130da5 0x1a6c36e88270ef5)))) (q (q (q (w 0xe2a413c7a70f12 0x25be453896d815a 0x9024b8c0a903c9 0x1c0b44975827e) (w 0x15141f8497783ca 0x59433443f18a96 0x4840fb897092f3 0x7d42138468930b)) (q (w 0x794394800b099a 0x19a446284db09de 0x740b086090e4a 0x1a3432e822907e6) (w 0x4ec08c80170e3e 0x15240de889713b6 0xbc11782010a96 0x8044c241bd8246))) (q (q (w 0xc3c301877688d3 0x2392301c0d30c26 0x5c309c163121e 0x8bc100846909de) (w 0x19720dec13f037a 0x14744bc801702f2 0x6f6117813f037a 0x225c234c61312f1)) (q (w 0x80411d8241037a 0x1bd40a3868a837b 0x239618883150c27 0x261e3d6845d0f71) (w 0x1a5418a84b50ecd 0x262e120813b027e 0x1a424c6c3cb0d25 0x262c188831d096a))))) (q (q (q (q (w 0x25ba4c5c2410276 0x5940b1800b096a 0x26ae4288120934b 0xd2a4dcc5491141) (w 0x25bc1ad807f1356 0x58c441838b06e2 0x26e413589ab82ca 0x151420a86090f9a)) (q (w 0xd2a4ddc02f0a96 0x484140885104be 0x3403f838b1356 0x27060b28163107a) (w 0x48442884af104d 0x17443b6800d00fe 0x4ec09f816502c6 0x1e022e8c4b50482))) (q (q (w 0x48417a83351246 0x1754350807f0716 0x6f44e085d11376 0x4fc091816502c6) (w 0x12d44c582410276 0x1ac40ad42f5934a 0x180e3c386030ba3 0x12440ad86b10f05)) (q (w 0x22c445e87790efa 0x12bc11d82150c06 0x48419a81dd01a6 0x6f4017838b068a) (w 0x48c0b2816302ba 0xbd425a8241027e 0x5940b1896f00fe 0x7742e8407f896a)))) (q (q (q (w 0x17c4b689ab0dca 0x1f344dc826b04da 0x10e423c81ff0c12 0x1b5c22e8607082a) (w 0x1b2435286dd0da6 0x1fc36d86e30d9e 0x4fc09c898b096a 0xbc2a585490a8a)) (q (w 0x5940b1815d037a 0x118a03fc2410246 0x20943588703095e 0x1fc0ae823b03e6) (w 0x25a4379426d8462 0x79435883450e06 0x8ec10a81f3104a 0x9b425f863d10ce))) (q (q (w 0x57410085450716 0x6f4380845d02c6 0x90447281650df6 0x8c403f86f10d8e) (w 0xd74525426d8016 0x173217ac25f04c6 0x5940b1826d12da 0x1fe25a823100fe)) (q (w 0x1fc1008975112d 0x1494117807f002e 0x8ec0b0865c8463 0x8c4396872504db) (w 0xc74303822f00fe 0x4ec38f86ab0d1a 0x90409189db0272 0x1cac10088970a96)))))) (q (q (q (q (q (w 0x8c611781bd00fe 0x9b603f822f04d9 0x109c1b988dd0e51 0x15244dc844904d6) (w 0x202430487cd0246 0x1aac017813b0d1a 0x1c7c2a588970272 0x1174100824113b6)) (q (w 0x8bc03f81bd0e56 0x9bc031856488c7 0xb6c38d83fb0202 0x1efc256825305a2) (w 0x53c31b84630e4e 0x12fc262819d0b2a 0x1514136872508ba 0x149438b87210e0a))) (q (q (w 0x19740b586cb0246 0x1cac11881fd0476 0x18542c4831d037a 0x183c2b786091112) (w 0xbc09d868d1012 0x152c44b81390d56 0x80412089db0e3e 0x5a031c07f045e)) (q (w 0x225c031810192ea 0x18e117820100fe 0x6fc11785a91431 0x12c403c407f80c6) (w 0xf14152883a80f3 0x1e4258871b133a 0x175c0598359066a 0x1aac50c84770926)))) (q (q (q (w 0x4e409d85d90d96 0x8f42c085690246 0x854101819f03d2 0x80444b802f0a96) (w 0x111438b87210e0a 0x2cc4214079845e 0x1b2c355810503fa 0x1c8438281230272)) (q (w 0x5d432e419d8e2e 0x6760ce823d033f 0x34c100811d112d 0x1c6c0328092837b) (w 0x158c2ad84b10046 0x1a3406c80db03fa 0x4e409d86cb0d56 0x18c0df81bd0246))) (q (q (w 0x1c843828201112e 0x12540ce822f0e2e 0x15fc10088970926 0x8bc39686150b12) (w 0x1194287807f00f2 0x183c2b784c308ce 0x18244448063037e 0x15142a5840f0c16)) (q (w 0x8bc50c8405005e 0x123c0cf853880cb 0x145402f872d09b6 0x130c30687d50a92) (w 0x152c207860f0ade 0x151403181bf005e 0x19411787170e0a 0x166202fc46708ca))))) (q (q (q (q (w 0xad2032c2170162 0x542e7407f85b2 0x2cc05782db00aa 0x32406380950126) (w 0x156032807f02e6 0x8c04980150189 0x41405180db0abe 0x1fc31481eb099e)) (q (w 0x1540b88079056a 0x1c140df802f0a92 0x136c22287170e42 0x48c0cb86cb0e52) (w 0x18c31c81d30d1a 0x197411e81390d56 0x17e428e84ef02c2 0x225c395801708b6))) (q (q (w 0x2612011c22f0402 0x8c146809300c2 0x8f40e981230d1a 0x13bc0b0865d0c72) (w 0x1cac28e80170bf2 0x23142b784c300be 0x15fc2c185891112 0x1824307860b1056)) (q (w 0x152c2a2840f0c2a 0x225c03181bf005e 0x101422d822f0402 0x15609d84ec8047) (w 0xc74346805f802e 0x101402f4065880a 0x1e6214806280bf 0x6940d388fd002d)))) (q (q (q (w 0x194011805f00f2 0x80444b8063080a 0x28944524023845e 0x225c09f85af02ce) (w 0x1c7c03cc22f0402 0x1312011c22f0046 0x18c0df854500ca 0x8c1178201112e)) (q (w 0x105402f89488047 0x19401186451056 0x18c017854b0a8a 0x1c7c1178201112e) (w 0x8e03c822f0d96 0x4ec02fc1f30479 0x1960a9815703ae 0x5a203cc17500c5))) (q (q (w 0x264419a807f8cc2 0x48c4ed871f0796 0x1e431c81a5047a 0xbc2a286cb01ba) (w 0x225c01180650e3a 0x1e6100822f00c6 0x13bc04ac17512ed 0x117439585f90a3a)) (q (w 0x183c2b784c508b6 0xc74365813507e6 0x1c7c00b80550d1a 0x6fc017854b0a8a) (w 0x1c94100889700c6 0x216a011c22f0046 0x258c210810d071e 0x1c641f282290846))))))))) (q (q (q (q (q (q (q (q (w 0x15633e85ca805f 0x8f40178065107d 0x1e40118635027e 0x8bc100889700c6) (w 0xbe1e585a08047 0x19634a83150ecd 0x1c0203cc4db1421 0x28e22d845d0a3a)) (q (w 0x56a057c1dd1049 0x6e403140b38f42 0x151401740238046 0xd7c1b7402f8a96) (w 0x444155830c80c7 0x31e1508030818b 0x124421388190a59 0x1232064c5490a8a))) (q (q (w 0x36616187850952 0x1e843ce84dd0f49 0x56a088c15b01b7 0x7342cb417183b2) (w 0x1a7c18a877082e7 0x1b8c1e88780833b 0x133446384c0833f 0x15242a2842708ba)) (q (w 0x7a60e7823a837b 0x1674109805101e5 0x80e1b382fc83d7 0x9c210bc34509b1) (w 0x12fc261816f038a 0x5be0118545063a 0x8be0ea81d302e1 0x1a2c118c1410479)))) (q (q (q (w 0x85410e821f02de 0x182c2b788670c3a 0x124437b86e70c1e 0x87637c822e82df) (w 0x94e2a585451221 0x7540e982851049 0x754412426d8482 0x152c041826c84df)) (q (w 0x94c34580230dd6 0x69c2cb416f82de 0x125c12b427182e2 0x8ec43c821506de) (w 0x5d41bb837d08ba 0x22e40b487010c96 0x1425784ab0df6 0xdd437c85250a92))) (q (q (w 0x1bac0f086ff03b2 0x50a12bc6fd0046 0x1c0404181bf08ba 0x1bec45c80d10b2e) (w 0x57c0b3801902e2 0x152c2a282570b9a 0x77c1ba86f90a4a 0x1bac0ec81e10d4e)) (q (w 0x12b437883110046 0x1bd4353816f0dfa 0xa16136868a84af 0x152c1f884710246) (w 0xa12146c0230dd6 0x22e2142c123026a 0x78437c85250956 0x1c0401186eb03b2))))) (q (q (q (q (w 0x1bfc142841103ce 0x5bc37e825703c2 0x8c375854b0a8a 0x1a9c37a86f70dce) (w 0x95e46885a882df 0x5bc36342b58c3a 0xaa6154848c82df 0x88c168c15f02e1)) (q (w 0x1bac37c822f0476 0x281c38042d98046 0x151410a85cb0a5e 0x219c262845b047a) (w 0xc74307860b0ade 0x1a2c0a48253038a 0x1bd42a286c705b2 0x1bfc374816f0176))) (q (q (w 0x173401186eb03c2 0x84c02882a885b3 0x16a426186fd091e 0x94c18e860f0ade) (w 0x15140f0822f0d16 0x6fc37c80230dd6 0xc3637a82d90d8e 0x88411181751049)) (q (w 0xc3601186eb061a 0xd660b780bb1311 0x10440f381e10dfd 0x1b9c2a585450702) (w 0x8c37581330dee 0xdf60bc851c86ef 0x2c42bc80590211 0x19dc49585d70b12)))) (q (q (q (w 0xa34297837f06f2 0xddc380837d09b6 0x1bb42a284970932 0x5ac01986f70dce) (w 0x1bac1118221104a 0x16609982150046 0xdd41c083f50e01 0xd6404680590506)) (q (w 0x8541108223104a 0xc3416c80230dd6 0x5bc37a86c70266 0x1bac0ef830d0476) (w 0x77c37540598046 0x11f42fa41098046 0xa362a585450702 0x22aa16cc1330d8d))) (q (q (w 0x5c4345817d13a6 0xa340d1821d0e02 0x78410686ff0476 0x124437c80230dd6) (w 0x16416c86e90dfa 0x17320b7c6f502de 0x5bc0c9819105a2 0x42437c80230dd6)) (q (w 0x18442d4405980b2 0x1bca0b7c31d0826 0xe3c37a41918bce 0x11cc14e851e843b) (w 0x15242a28864851b 0x17240fc853a861b 0x220c149893a86b3 0xea1bbc36f06e6)))))) (q (q (q (q (q (w 0x784375437d83c2 0x19ec05a43f18046 0x7aa207c88710aa 0x342e644638772) (w 0x13dc50a44658012 0x1fc447d844688fb 0x152445684cd0c9e 0x50c12944478dfe)) (q (w 0x6fc0e9868b063a 0x1be44f481710476 0x116c01186eb0a8a 0x111c37d41438a42) (w 0x784290845b0286 0x13320a1c0230dd6 0x1bc446284b10c32 0xbc20882ab0c12))) (q (q (w 0xaa437e814306ea 0xb9c142853909b6 0x9a436384630de6 0x15242a286f907ce) (w 0x119406986ff0a96 0x7840fc83c70b3a 0x11f401186eb0426 0x18244568574805f)) (q (w 0xa1423184110552 0x84c2a585490a8a 0x8c37581e10dfe 0x136c29986c7078e) (w 0xbc1ba829d0a3a 0x7840fc86fb01d2 0xbc01186eb0426 0x8ec117814881d3)))) (q (q (q (w 0x14840a1c3a5047a 0x101401780e908d6 0xbe01186eb0df2 0x1bf445682ab05d9) (w 0x1bec18482a90de2 0x11ac14a84db0a66 0x124290851f0536 0x1bcc0f580f3073e)) (q (w 0xbc37a83e50742 0x152c2a486f9078e 0x84c06981e10dfe 0x8c375859d08ca) (w 0x3a62378270805f 0x128c0b8817d0859 0x3ce01186eb0df2 0x148407980e904d1))) (q (q (w 0x13dc2ce84650df2 0x1bac017853d0a76 0x1be40a140e98046 0x3ce01186eb080a) (w 0xc441e583d51259 0x120420a84110082 0x18cc415893108fe 0x133432786510ade)) (q (w 0xb2c24e86fd115a 0x1be414280f304d2 0x15242a286f70dda 0x167423286ff0a96) (w 0x123c29d84f709b6 0x78437d802f0a7a 0xdd436380230dd6 0x106074821d01d2))))) (q (q (q (q (w 0x3a614d82990a41 0x48c11788ab0d15 0x12cc374823d0476 0x14841ba83990dea) (w 0x1bac37c826908d6 0x5840b840f38046 0x10407984a30287 0x14ec29e84f7091e)) (q (w 0x1be42ce8465005e 0x1bac11280230dd6 0xf6c363402f8046 0x16637a80590083) (w 0x3ce0178703071e 0x7ae0f081d909f9 0x7dc01783f10131 0x14644bc421d8a3a))) (q (q (w 0x1bca079c21d01e6 0x1ec224421d8752 0x97c1f884fc80f7 0x148428f847303ee) (w 0x574079802f0966 0xa6e07983f484e3 0x178449281910df9 0x11cc47f84ab0de2)) (q (w 0x97c131836706be 0x74c0df81eb0d16 0xa6c0ec88250b2e 0x9c4374851f0a42) (w 0x1c0c01186eb01e6 0x2484375402f805e 0x8c375820f0046 0x64624881bc81e7)))) (q (q (q (w 0x133432787f11329 0x59437d84af115a 0x1c042a480f30c96 0x1bac0f086ff005e) (w 0x219c2e540f38046 0x71432f83d10c7a 0x36434586f10de6 0x90437e8147095a)) (q (w 0x10cc02c845d0192 0x5d40b085cd0df6 0x424380854502be 0x1bfc32587030dd2) (w 0x88c3638171005e 0x78410780f3090e 0x85401186eb0df2 0x137422e80c880b3))) (q (q (w 0xbc22e87008193 0x8c0ec86ea81e7 0x17d41a8819a837b 0x69c42a419b8922) (w 0xa6e2168271881e 0x19ac3ee819b0e06 0x193c462856f0cb6 0x1bf445684cd061a)) (q (w 0x152437b86e70dda 0x78437f802f0e02 0x6f401186eb00b2 0x239417c419b81e6) (w 0xdb437885e104d6 0x1ba411e854b095a 0x1bac37c822f10da 0xbb61ba80590046))))))) (q (q (q (q (q (q (w 0x8ea186c0830de9 0x133c3ee833505da 0x18fc44488c50faa 0xbc38085490c76) (w 0x1bac02c81e10dfe 0x6f60cd81bd0046 0x8ea176c1c50d15 0xc54378435180b2)) (q (w 0x8bc262868b095a 0x66c0de8351037e 0x8c37585450df2 0x59c37d40f381e6) (w 0x12c4378419b81e6 0x17f41d882ab037b 0x1c0c1e885f50cd6 0x1b1c379835104e2))) (q (q (w 0x34c0cd85cd01de 0x1c042a5821303b2 0x1bec37f8109005e 0x1640f086fd01e6) (w 0x1bec25580230dd6 0xa1c42140f381e6 0xbe417b805705a6 0x15fc44480910126)) (q (w 0x239426086470c76 0x1bec37885e10146 0x1b1c0b584ab095a 0xec091848f02e2) (w 0x8f429c86e90d16 0x6fc436822f04e2 0x1b9c37686f9085a 0x136c2a585450dee)))) (q (q (q (w 0x76438084df09c2 0x78437f80f30c96 0x8c3758059005e 0x68c1178428805f) (w 0x15e10681bb0476 0xba02cc38f0291 0x1be401186eb00ae 0x15e19a894c805f)) (q (w 0x9b2051c15f0b99 0x26cc2e540f38282 0x275c32541098a9e 0x27620b5c6ff09b6) (w 0x147c4f481890752 0x424380838f0a42 0x1bfc10a802f07a2 0xa1e08d85208337))) (q (q (w 0x133a169c5510e05 0x19ac460852f00ae 0x66c3f1867f0de6 0x15e37f8215005e) (w 0x1c0437d838f13d1 0x15a0cdc5030a0e 0x1bfc0cd870302d6 0x107c1df821c80af)) (q (w 0x27a40f5818906be 0x2094112851f0a42 0x83c0f082230442 0xaf42e6416b871e) (w 0x250c26b83c102be 0x87623286f9071a 0x231437d84cb0df9 0x1bc433584b1095a))))) (q (q (q (q (w 0xd461e883ff0b96 0x132c462866b0911 0x1bf406c80a2871b 0x1bfc37d8433071a) (w 0xf842dc40a38e06 0xcd44bf83bf06da 0x14b433588c5099e 0x28c25586fd0922)) (q (w 0x1be41a886f3043a 0x1bfc0cd84650e06 0x15c0b587010c96 0x2094363821505a6) (w 0x77c11282230442 0x78437f820f041a 0x28e281810880af 0x260c33583751409))) (q (q (w 0x27a2084c5530fc6 0x141c37d846d0236 0xbc05187010212 0x85414286ff0e06) (w 0x7841118221104a 0x1b1c112870307b6 0x15e02b80290dea 0x1afa084c4ad0df9)) (q (w 0x1aec0ad411b895a 0x66e3cc815a82d7 0x1c5210ec76b02b5 0x1b52142c0010046) (w 0x45440582d381aa 0xe3632a815a86a3 0x35436f43998a12 0x20dc1028207030e)))) (q (q (q (w 0x120a1cfc3510b1a 0xb4a1d4c023030e 0x4cc34342d381be 0x155c3f54135826a) (w 0x37406f86c687ab 0xffc20086f087e3 0x4ac096869487eb 0x6c4403880a881f)) (q (w 0x1e1c0ad44478046 0x11b643d81b088cb 0x8f2237c79502b5 0x20bc17b447d8452) (w 0x19c223447f8362 0x120e33c854c888f 0xd144bf8377077d 0xa4414c87ba890f))) (q (q (w 0x215c03887e08523 0x8c2a88a0c8533 0x125609d823e8927 0xba24bc0231379) (w 0x35424b44998466 0x110c21f851a893b 0x132e24888f8887f 0xc2226bc1d3047d)) (q (w 0x3dc042827505fe 0x154418a875484eb 0x37c033811489db 0x111e0c384468a1f) (w 0x175a28ac3d30b8d 0x14521e9c3d707a6 0x34c3ef43d787ae 0x18cc24045158826)))))) (q (q (q (q (q (w 0xf4e2b383d28a33 0x124a099c1330505 0x1532141c4910a32 0x15bc249442f885e) (w 0x146e1ed8a1a8a33 0x27c00a82890b9d 0x14bc16b803506ae 0x45408984110826)) (q (w 0x20ac3358107020a 0x170c2dd858710d2 0x86c06a83db040e 0x562a983fd0046) (w 0x255201ac3cb0975 0x286a04fc5c30796 0x1f6a082c0230796 0x14ea16bc023030e))) (q (q (w 0x51c1a9435787ce 0xf9e31d865e86a7 0x8121fec1870409 0x109c14142058046) (w 0x19a40fb88b88507 0x29414e85b68977 0x13e4146453390ee 0x8c0d7428d8bf2)) (q (w 0x202a29cc861030e 0x19c407454f80e2 0x156e15589148aaf 0x157e0c385bd101d) (w 0xb6c01b81a109a5 0x82429880b70172 0x15cc4338997020e 0x185430587ff0b12)))) (q (q (q (w 0xde06a821b0046 0x41e37084dd0dc9 0x3862b0858501c1 0x68618e83110d21) (w 0xb6e2cb81a312bd 0x286a269c0d712f9 0x79c1294561863a 0x62428f41e787b6)) (q (w 0xf2418987648313 0x45a2b1c411082a 0x1bc0bd456980e2 0x179419c834d059a) (w 0xa243ff83af0762 0x286c2a68983111a 0x5ee06b83cb135a 0x1b7c3cb87570e1e))) (q (q (w 0xf2c26942898f5e 0xd36281854c8673 0xebe35183c90d25 0x15321b4c369014d) (w 0x10dc28844d38c62 0xfdc1e144378876 0x93c12d824d04b2 0x96e47087b084b3)) (q (w 0x147a1e1c5030ee1 0x141437d41eb83d6 0x5dc06843f78e02 0x15d60c389f481a3) (w 0x56a2bcc3cb0fd9 0xf2c48045818346 0x4a406a81148b07 0xaac06b88be8b0b))))) (q (q (q (q (w 0x1626115815a8b0f 0x1cfc37e850f0d39 0x1b7c03885848b33 0x161639f876f0dfa) (w 0x1b54038812906a1 0x167639a87650de6 0x16861e588310bc9 0x16de094812f0d11)) (q (w 0x16e611582290165 0x55c2ddc229110d 0x6cc08a82ec8b7b 0x1e022e5c8610ffe) (w 0x1ec43dc86e30bb6 0x17942ce45d98e86 0x179e4a387028bb7 0x1a54032806b04f5))) (q (q (w 0x61c48e46038ece 0x75a306c6150c0f 0x1a2a308c15302ae 0x1baa30cc5b70c46) (w 0x1c0a311c73300e2 0x11ea314c6eb04f6 0x141c3d3447b830e 0x18d60e286908c63)) (q (w 0x168231bc0d51035 0x4a44cb46458622 0x238c1a886c68c97 0x286c434859d0796) (w 0x176c366464f9006 0x19461ed88568bb7 0x71434780d50d11 0x1dd400a86d28cbb)))) (q (q (q (w 0x193a33cc7470ed2 0x193e37d87010a0a 0x19ee34485a10d25 0x16741a888e30825) (w 0x6cc2d688691056 0x684327867b038a 0x1df2327c8950bc2 0x109c47c45998b32)) (q (w 0x19f611184d68cf7 0x1ad4356854f0d4d 0x19c26946b58d66 0x1e0419c86e28d77) (w 0x4b409486a48d93 0x1c6416c86a68e33 0x1efe3e1880485b3 0x1c418880d51325))) (q (q (w 0x1f6e35286b30d5a 0x1f8635983810ee5 0x56a322c0710c89 0xe043a147ed8ef2) (w 0x1f8435a854f100f 0xe0434346b5919a 0x104c3f083130d42 0x15fc05f43138822)) (q (w 0x74c24a40bf8ffe 0x1a9409b8688892b 0x8ac24a4135826a 0x1b141c087b8826f) (w 0x1bac31185da892b 0x201e40386ac8bb7 0x1dd2404c3db0dc5 0x259a405c6d307b6)))))))) (q (q (q (q (q (q (w 0x206620a84110792 0x209e18983c90929 0x2062404c8090f71 0x19443524819904e) (w 0x96642782588ca3 0x104420983110fc1 0x1a8402987b0904f 0x1d94035869280a7)) (q (w 0x20bc0e281b2905f 0xa7447f482f8d26 0x1efa418c0a510ee 0x5223dfc4990eb2) (w 0x20ee11e823b03a6 0x522427c35503d9 0x214611e823b03aa 0xf161e2894b0715))) (q (q (w 0x93416186610021 0x12ac0f18345078a 0xdcc010838a878b 0x215622c83728cc3) (w 0x6b425b885b868a 0xc443f543c5878a 0x21ee42a84b690cb 0xc74452c1c504f5)) (q (w 0x74c04d48ab80ce 0x13d402280490062 0x964078894b0292 0x1161a2856d077a) (w 0x1484022824d1281 0x78c481899f11fe 0xd14459815b12ba 0xc0c1de4045880e)))) (q (q (q (w 0xd1424d86430f76 0x3c4022850081e3 0x12b41a284b104a2 0x8b44284045880a) (w 0x114078c15102a6 0x11605d8405078a 0x147c28e839308e5 0x9344878660849b)) (q (w 0x8ea181c4ab04b3 0x6a60e9809b0352 0x9840ad895d0292 0x641b883a70fb2) (w 0x5a400cc01d0042 0x12ac20281ad03ba 0x198405d833f0606 0x114428e43038956))) (q (q (w 0x12dc203c90f078b 0x1484227836c8adb 0x190e2b6887a889f 0xebc3c188cd0ac5) (w 0x17621d7c3131032 0x1f3c41b86091342 0x158e202830f0b1a 0x176c2ce80df1321)) (q (w 0x101418785630d6a 0xcd409680bb0932 0x11418181ad0c86 0x14022b1c855008b) (w 0x1142b182510c2e 0x1160d683030c86 0x6b4181c149147d 0x158e20280f08a03))))) (q (q (q (q (w 0x19840bc890f0a39 0x2ec2b180448b3b 0x105e0e28416808b 0x17fc487824d0031) (w 0x7742588169128a 0x11405d8405035a 0x11624c85988033 0x166639e85050e85)) (q (w 0xc9419084b906e1 0x158a190c8830602 0x78400c83258176 0xf6c06a85de8033) (w 0x936255824c8973 0x1ea22b1c5070eb1 0x14022ecc5030a0a 0xc444054501880a))) (q (q (w 0x141c3da4617882a 0xa0e28382828c87 0x1f3e34f85030d41 0x12ea385c70b050d) (w 0x206645b870b08a2 0x1e7c3dc80150dc5 0x21ee3a1875f0e26 0x98c0ad832d0351)) (q (w 0x6c40b83a704ce 0x2b4045837306de 0x104200dc1e50016 0x52c33c408b8c2e) (w 0x6cc0d780710c46 0x20ac04541a98932 0x8ec0df81a90b5a 0xdc371432d83e6)))) (q (q (q (w 0x1d7c38987b91012 0xfea30bc12d0e86 0xcb40f243fb80e2 0x841b88375095a) (w 0x6b42558169000e 0x140233cc12d0032 0xe0443d48178176 0x10140b3801b065a)) (q (w 0x4b400c8819035a 0xf6c01b432d8176 0x1d0438887b70dc2 0x185c3f185030eb6) (w 0x205a01bc12d0c12 0x1ec2196c4b1065a 0x1d0c3dc86a11156 0x41c3ee86dc8c2f))) (q (q (w 0x1d140c387b29157 0x1f5445583db1163 0x10442ec867f0906 0x8ec0df803710f6) (w 0x7941b881f306ea 0x4b40b480070042 0xcb440b808d035a 0x6424c88190cf2)) (q (w 0x1ec412d8282806f 0x1d0c3dc87b50f56 0x1d1c1e987748507 0xc4418c87690e12) (w 0x6d401e8114865b 0x200c2a6886910c2 0x84324403d80da 0xdbc1b8806d815a)))))) (q (q (q (q (w 0xda33cc37507a7 0x124433d4037864a 0x1a7434f86a30d1e 0x1ed42b18772864b) (w 0x190c3d545638f56 0x8bc2cb46438bb2 0x1144143467b82e2 0x140c3f5476983b2)) (q (w 0x19543b5879d0622 0x205e24c85010cf6 0x2ec0968019006e 0x22dc25d48ab8962) (w 0x97c14e87c88977 0x1f260ec828708e6 0x5c408887dd0f29 0x1f7245ec1d90166))) (q (q (w 0x234635087ef11ae 0x1f2445e81590cf5 0x1f2432187e30cb6 0x22f41f988d0917b) (w 0x200c3f1882b0cb6 0x22ac3e486430fd6 0xdc00c812d0932 0xf0e1e187729157)) (q (w 0x18541e187ff0ad1 0x202c4c145698116 0x15a624c85690eb2 0x22f60aa81510285) (w 0x22e23f4c7e90115 0x23860aa88dd82a6 0x2e419648e3917a 0x15a43f58983016e)))) (q (q (q (w 0x229c019812d0932 0x238c321815f03be 0x6401b88ab117a 0x83c2cf830e865b) (w 0x5d40ef88a70476 0xcb44c183c702be 0x101445e88e30c86 0x6401b88ab0932)) (q (w 0xfc2e7432d825a 0x9ac17d82f9059a 0x2dc05c811506e2 0x4b43f0856300e2) (w 0x2ec1bf837906ea 0xe043cf87130ebe 0x13f41af844e807f 0xb361ba851f03b2))) (q (q (w 0x229a14cc8090531 0x3844668033068e 0x45441383db0792 0x17c444487ff0c12) (w 0xdbc1b8826b05f2 0xc4414c80b70172 0x1c4c3f0827f00e2 0x126416684950ebe)) (w 0x80400c812d0176 0xcb41c08375006e 0xe18962 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(1,13097638680886774136866),(10,2535548817783202240651945243303965),(11,138553498910766),(12,5111768906736606319809874400370713),(13,2765621835171539256907160994110071435263352966),(15,8929066392227318743183),(17,516155),(18,195616591427803994079881207822),(20,1835103),(21,1139544858761240749),(22,13577366647034503503951),(23,10603716638),(26,104575662488404121520398365),(27,5111627781572127786458535900209177),(28,1058466873409495179),(29,9335169527061300076717),(30,316948316837003116809793298443),(31,249954599104072172294298736859246109276220401207468057),(32,711637467111596062),(34,47524647472956074956047890093449797664),(39,9039999100585275637930),(41,41210814309744161224605176295737229344),(42,309521584107551006946103066684),(43,103916399476766),(44,9187455918347786584208),(47,1482912),(49,16443441365),(50,1008919575893114961),(54,8929260075601551114414),(57,87420973490319),(60,9187505493131147100277),(61,4353954082181127921762),(62,113810192195729),(63,126457931481256),(65,106391412666798570824515614),(67,932332543839166510),(69,871585957584178507620251533344),(71,15101116569),(74,8929260061856380625070),(75,74962330049164861311746194),(76,1135041812513890484),(79,779940913955108980018349604893),(81,37783396492988639789695036),(82,139104933011688),(83,1736853),(87,1094469278726602782),(89,1116991675178483832),(90,1117027414004367540),(95,589384679741348435351477003970130569469966),(98,17780331215455261638169468966365478926),(99,1049431082355728518),(100,37783396492995787353481276),(104,118758598508697),(108,5111749120251295905006515385483403),(109,1135043461781430389),(112,5111739196175663470683276821389337),(114,1058432781971808286),(115,102815008669830),(116,16711819465),(118,120410080493661),(120,9298167921732069081240),(121,842260002005721118),(122,1540271),(123,8412728724089973891266),(128,1135003874798854190),(129,13208400244761168773223),(130,2596440612436604687422289755766813),(131,1135040155125456924),(132,113810057543710),(134,1094498417932353582),(136,76171477310752275358351477),(141,113809654890520),(153,309517654397539365418002784281),(154,83572548182049),(155,139099832049809),(158,1135030265493799005),(161,127008895361196),(167,14905419600110310195234),(181,810742502202212376),(183,2596457946619579925764548751261713),(184,125356876333224),(185,12550791341),(189,95791751161122347037493868116109686633010728376983581),(192,1139544861848469692),(196,1121529362955043005),(197,106696891032385978261798992),(198,10994736881380184383498),(200,309521584107551009145864314928),(205,1053941280395296874),(206,1089984369185931345),(207,1117012562744901725),(208,113259362132049),(212,50183468518188211488862307595476795423),(219,130307833077937),(222,127004196847646),(225,1657391190573965353),(243,20771641890457788126435813594212048913),(244,12617900201),(245,1135044009792274619),(246,34346715893769085497495991580828807711499473190978),(247,1026942225236975816),(248,15975402818378354040852),(250,62266099893248066233385094),(252,133055739748507),(257,623997044472097262901458043080),(258,172627352576042),(267,134156727894235),(268,14020088512500382261301),(270,927840490828922958),(279,125356876374161),(280,12617719953),(282,1121521666105114818),(289,16309248216),(290,139104597016685),(291,34458075586179676921987090),(294,136905574146216),(296,15705358563),(297,12986944727637142249489),(298,130306826453197),(299,1715940184686198832),(300,1121522764878397608),(301,9150639005139001606187),(310,842261101852893214),(311,6641625098238087536670),(312,76473708765685620539818161),(314,310374907591367572179571845169391344894087),(317,309517351538778067464444305422),(320,1035941177416278150),(321,5111781311528352694292798984093790),(322,102266259095598),(323,1135044011537268916),(324,2698708694587684917892116741217967165009035295),(325,1013423726283341870),(326,1139547610358915240),(327,299612622261831464282038083598),(328,133605361328329),(331,15638249672),(333,76473708765685620539875508),(337,138550948823209),(339,316941969755165780562046828561),(340,1090000867967975594),(342,70730278001252019864174786),(343,16711999704),(344,1914087023150121055),(345,262466865186225991416331452422),(346,4612167954170420625456),(354,981897982156300426),(355,8634062630277010899082),(356,1053962173263995018),(359,1630361895557636173),(360,125356876333191),(361,119850727104539),(363,38689980141206370246942767),(364,86871619936289),(365,12550774938),(374,711647909250457630),(375,16912957609),(376,8670992152169989972178),(377,1135033562418233478),(378,8302007727800960270480),(382,76171514204267913521299656),(383,8302016731701142880394),(385,8264925063726622769296),(386,114852675792881974466011165),(390,871577493443369377359396061214),(391,138553499271261),(393,58491062362195244701993486051009331232),(400,8966144564796723945617),(401,38689463510757523449045006),(402,7342856271450350525787717704736784),(405,8412728724089973784721),(406,5111558447861840446406755329761305),(408,15237587128865224638526),(411,316944085707459067779077111825),(412,21269615559050441873445958086664888342),(413,139104530219221),(416,8412665669296540106899),(417,4353949572534119448658),(421,1089990970819895442),(422,15938563406965527789630),(424,708167592396673656004353974286),(425,123709823770769),(427,76473561128674390548431036),(428,9335169527059689472155),(436,2007189),(443,125359158345932),(446,1139547060938694829),(450,13577380165530235494448),(452,126457931743375),(453,126457931743366),(454,98967590600824),(458,1139531665762648237),(460,136901278662824),(461,9335079445721024839833),(462,9187505488733100589209),(463,38884340674753853296319322511055773710),(464,9335079445721964413122),(465,16711950489),(468,32644945066126123295170586),(469,316941969865886788396133883930),(470,32644576221332034076016657),(471,479159448337125967234458777065634606596128),(473,15385007945872021471258),(474,10805829727),(475,11342651537),(481,1117025762320244814),(482,16712106215),(489,1089997568157892782),(490,299617156397832395134748573728),(491,122408351372412926619615298),(492,981886984019624071),(499,15200693634668880592913),(503,1008927827197329617),(504,86867525984283),(505,12986944728738331623441),(506,113260301639771),(507,1117019162029252638),(509,29319698108436786014584863),(510,11585037197538614534191),(515,136904701534394),(516,118761484132488),(518,8412670172896100368519),(519,1008885483583037465),(523,2535566148944711597297305695551505),(532,97318457409680),(533,194621209362531),(534,16980074672),(535,316948316837003123958430908442),(536,9187451394953593716784),(537,16242229475),(539,13872528070710259392600),(540,2454463750953809599534918059819040),(542,111829918476951087208980562),(543,16711983320),(547,264946673646399610962649014289),(550,11142189238979213516817),(551,136904701575378),(561,66800641758581733673123995),(562,1008905284121591904),(564,16711631023),(566,13023680565607273938958),(567,1035926881885814886),(568,309520072249205630018011766801),(569,128108541313192),(570,37783211994015006775017520),(572,3984965147614729855008),(573,3947882487940049657870),(574,16980025504),(575,1906744597028558015456429025345550),(577,38689980082641982099677226),(578,8929260061855977717903),(579,133605965389978),(580,14020102025498824892476),(581,1302623),(585,1909594969401442363),(586,9298275989428407902297),(587,4722897959306748452890),(588,10603716655),(589,133605831155925),(590,38689980082640883326115869),(594,138554371817644),(595,130307833036972),(596,138554371571884),(604,37782879903070538155941917),(605,138555177189606),(612,8670987648569556943002),(613,13356005718149585920047),(617,38689980082641982099677198),(619,103365704155281),(627,120960977551507),(629,10551947470165694996502),(630,309520677081050313859122200593),(633,136905506881717),(634,1026942225639678146),(637,9150688575525389566132),(639,1026940026280878283),(640,6198817661080082063407),(646,23879015334752056286322705),(647,5801001906877113450976767297970193),(650,25756388806950793224011475776887316494),(652,1661896989896065083),(653,2596457949944125929698182851461149),(657,539802914745270832856896209035),(660,198094285153421644000561152017),(665,1139547611231731889),(668,1950117466483327023),(678,1945625415687847998),(679,86441553765684210439553055),(683,747748124781706381278927118353),(685,109411771653779054783848495),(686,9298226478424037605530),(687,264937908971150433195214979086),(688,316948316947827721181151363089),(690,14942159955973048975366),(691,15089733908562725388294),(693,16711065705),(694,9187532507032464081070),(695,3481969),(696,129662016957052695708565536),(697,3547451),(698,94904624852841818969464863),(699,711647911263723535),(700,104576031436796394391986205),(701,36573990976963297920884753),(702,76473265980763713637466300),(703,3547409),(704,1026919682966642856),(705,2596440612436604687418991221006365),(706,47524647443245514013027621762228535343),(707,264946674384332416059409932305),(708,1139536062735351976),(709,3023135),(712,316948316837003108563388940302),(713,11812470845),(714,14647165183078376472610),(715,12550799533),(716,1117019163908300858),(717,11812462737),(718,1121522764878397609),(720,21269615559050441578298052907312062478),(722,3383599),(724,1657393389530382384),(725,1364661063757054014),(727,10738720915),(728,11142112669538808111118),(730,127007485812883),(731,79171347030047),(732,1139547057851531384),(733,1139544861848281260),(734,139104597393589),(738,1908937),(739,14942313105852063088706),(740,16645005523),(741,8782674590958385246997553183145998),(742,711649014735487006),(744,1139536062131331240),(745,80273610948636),(746,1116972981198831736),(747,15052993570294320398402),(748,133056342990967),(749,389319253399075680962644414940337492320288),(750,1053922586415644778),(751,37782879880552540019073050),(752,927828394320977935),(753,123159194714208),(754,86441553689108172293513230),(755,1135030262003892257),(758,534828786951366930636206489614),(759,3514703),(761,37782879903070538155925530),(762,14020088512500852416604),(763,124525262923410825129164880),(764,139104932921525),(765,914332989542064274),(766,3383643),(767,14295883911),(768,9335169527061367455956),(769,37222562414920510879502018581163802671),(770,3514715),(771,15975362287081487818799),(774,13023883235287959560239),(776,99517682008208),(777,725166407867940880),(779,41875712484218714360107888740674166815),(780,86871083065377),(781,8458391270392782690051500123447394),(782,1711436585058926652),(784,3449191),(785,7600896314764337471503),(786,16711876794),(788,41874454786632523338781936147975356430),(789,129205167038618),(790,3383659),(791,120407194820742),(792,1053968764628787306),(793,3481963),(794,927820693310414895),(795,708125581043836901280765419537),(796,810743601982406702),(800,130307229155533),(801,136355684073591),(802,21269615559050441541404573006297292829),(804,8929260061855977717894),(805,86441775194167088290963478),(806,9335151502766045298876),(807,22655840269256052656501333540165261134819152486432),(808,106391080499289060114956312),(809,16711884895),(810,1876088),(811,1661862350581784590),(812,30908100551488406293113230625872158734),(814,6862837340707483803675),(815,13577380156182440050705),(816,15436759246),(819,11585118278274960023581),(820,16712106214),(822,1612355193965133894),(823,1728661),(828,1089997566144528473),(829,125356876300433),(830,102815948341393),(831,1891582220159402046),(832,139104060407995),(833,316948316837003108563388907534),(834,1135040709445189804),(856,16979976365),(858,3189344159723506202274125953618700153680822303),(861,316948316837003117360555745297),(868,337596332044901658909966054737399758708758),(872,104579868404601372392775759),(901,138555177189608),(908,83569393541151),(920,837749804301860922),(933,981864992377716826),(934,837748699420827695),(938,316950433342833845773883916336),(940,2596440611529356789766573640638486),(945,1134987379708313724),(948,1135044011537260731),(962,1058469622188712090),(989,133605361385670),(990,1008901983707070513),(991,34231393810875605332234686593769922582),(992,1661893140665917538),(993,927843788423544859),(994,1612353544764842051),(995,1612353544764842019),(996,9298280542513172799656),(997,871548477895258300936769241117),(998,3383655),(999,1117025758159495184),(1000,1117019166458323040),(1001,9150621011629736509529),(1002,3449209),(1003,3088753),(1004,9150593986187708997784),(1005,2297229950787571670326445356808232970641203224),(1006,1693419988130259032),(1007,106691171848117653227126798),(1008,9150512885652569923662),(1009,1860057022767808574),(1010,139104932790453),(1011,4464634540025644253246),(1012,5111677290106386619678341615566880),(1013,316948316947827718983336312864),(1014,981883686357368922),(1015,1035907085978312785),(1016,3481959),(1017,124524082331790108523298872),(1018,837735507831504920),(1019,133605428519114),(1020,1117027414004408500),(1021,1089970077414260850),(1022,37783285776500898205925438),(1023,3547423),(1024,837768498281513018),(1025,1927611017178366014),(1026,316948316837003108563388940310),(1027,9150422813660022513722),(1028,1135043453593067613),(1029,1135020362305347662),(1030,846779545692659851),(1031,91277847263391892245962766),(1032,747772005199160331514836926478),(1033,13423018121),(1034,1712329),(1035,2698670592766660490940534059553595184713687072),(1036,16913473778),(1037,86441110967250403264249873),(1038,1892568),(1039,91579599102934788543299598),(1040,15100797070),(1041,16712007833),(1042,810742502202261534),(1043,7140022261010161634711677545709600),(1044,3121523),(1045,3514721),(1046,1139544861915447469),(1047,91281943089141334170648623),(1048,1139547611231543464),(1049,2892123),(1050,2842939),(1051,3416379),(1052,2580767),(1053,1008909682235130008),(1054,1008886590141939808),(1055,1135011022429913265),(1056,138550948823200),(1057,2028448957264014187371642338213922),(1058,76472970819351584162988192),(1059,139102986281120),(1060,1139531116141191322),(1061,3481903),(1062,67705712620638843091812430),(1063,281368296601756348395548035018970702073492416305365058),(1064,1008909681966694552),(1065,14765744323),(1066,1892562),(1067,1585320401323024416),(1068,16980418780),(1069,16309346523),(1070,75264155693712196463329474),(1071,133602341011519),(1072,3547439),(1073,139099966382240),(1074,316948316947827718983269204000),(1075,3416445),(1076,3514655),(1077,16712106137),(1078,125356406612143),(1079,1135006074023149614),(1080,16980418748),(1081,1135006073687965820),(1082,67706487482978475872878638),(1083,139104933011672),(1084,4612208495364770857040),(1085,76171477058517705842491423),(1086,1589804756543856654),(1087,14698610835),(1088,102816082550923),(1089,195),(1090,170157800514327138535910292742315400511517),(1091,1139544861848338604),(1093,8264857502583775559738),(1094,3416411),(1095,9298248997517256466510),(1096,10588854480660022738958),(1097,138555109933185),(1098,16644833409),(1099,102266259619903),(1100,54408008319311827923263546),(1101,927837191353917486),(1102,990912328639307915),(1103,1117012564959494239),(1104,1612355194971807814),(1105,1117005967889727583),(1106,309517351538778067464376950798),(1107,9799024774),(1108,927821796849270862),(1110,8929278060856559296542),(1111,8634085096041432768608),(1112,9298212957725321977899),(1113,16309330130),(1114,1035930179480633371),(1115,2040037),(1116,9298280542513173135540),(1117,37783396492995787353686090),(1118,15503679657),(1119,23879015334752606377689105),(1120,3449203),(1121,1116976276981882908),(1122,3383667),(1123,3039601),(1124,124524082331790107717861432),(1125,1103511116020621519),(1126,9150566928848098377817),(1127,123709555384480),(1128,62478827583202574231211913540490895376),(1129,3416435),(1130,3088755),(1131,9298248963432396005392),(1132,13651153631026862776402),(1133,837758052048044090),(1134,9298280542513173135529),(1135,1135009372759785644),(1136,1135044011537252521),(1137,1135044011536900265),(1138,725166406861709342),(1139,102815075917971),(1140,981853444283801659),(1141,133055537889415),(1142,113810192195719),(1143,114852675792886373586575389),(1144,13577380156183648002065),(1145,8929205985121787617370),(1146,1139547611231781052),(1147,104576031423286146071388186),(1148,13355929156955920621615),(1153,16711827657),(1154,139102986404021),(1155,11745435808),(1156,133055068455092),(1157,8264789916147932979215),(1158,990912328639144083),(1159,16443400378),(1161,76473708765686722736128212),(1163,3416427),(1164,128108541386920),(1165,15680308980585328934929),(1167,117112015798416),(1168,139100771664026),(1170,8634067138824709456076),(1171,76473561155696538336854188),(1172,14698438810),(1173,309517956149306867213540851746),(1175,1950091077466054698),(1177,16711803081),(1178,1026944424193155276),(1179,309517654397566396361548759069),(1180,15101190345),(1182,1053963822531436699),(1183,114363102478471),(1185,1026944424662892738),(1186,14094557319),(1189,102265185853575),(1191,136903694622889),(1192,309517352092166872278503735313),(1193,118761350373583),(1195,123709555318944),(1196,5132029054579147438046885275254956),(1197,120960977617043),(1198,1417376),(1199,102815948423322),(1200,16980025520),(1202,9335169527061367455961),(1203,9298086833846011830353),(1205,927820694585745436),(1208,133053390684315),(1209,15100797082),(1211,8929260061856380600488),(1212,16712106159),(1213,1139544861244612796),(1216,123709823754385),(1217,316948316947827721182896439328),(1218,1103514962096283790),(1219,1135043460975263849),(1222,8043428987816261165072),(1223,1630371791766306890),(1227,86441664356061815668711446),(1228,684626310412361752),(1229,15503868111),(1233,11342708881),(1235,547208187344234251881265217568),(1236,126455716888710),(1238,1873567821649920062),(1239,2596457949944125929702580897972253),(1240,13208413757209855221863),(1241,1715941834691952702),(1242,316950433342874385868051415102),(1243,316950433342874385868051169340),(1247,38689980082641982837833754),(1250,11812413585),(1253,13577925168710481346668),(1254,123709823844433),(1255,16980074656),(1258,14094483545),(1259,16712106209),(1260,136904298954960),(1263,932332544376061998),(1268,136904701575337),(1277,123709555343519),(1279,1058469622188753101),(1285,1720391),(1286,1909596618668884030),(1293,316948316947827721182359568416),(1294,547208187344234251880728346656),(1295,1441853),(1303,2596440611529356789758327236280337),(1306,14698610901),(1311,95668787216528),(1314,139104932790485),(1320,1769555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1313118 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134421384ad0f61 0x234c01f836f066a 0x200c4d688690bde 0xfe3e987b50c86) (w 0x126420280e10f92 0xdd401b80190176 0x1eba070c32d0702 0x238401f427f8c62)) (q (w 0xdd41c080e1117a 0x101400c8037065a 0x198200cc0bb0932 0x1f8c4644037868a) (w 0x7941148904807f 0xa6622880a481c3 0x602166c2ab07f5 0xe9c12e82610b12))) (q (q (w 0xdc442a833b121e 0x7740b0845908ae 0x60625584050532 0x1c431180df0ec9) (w 0x37e24c81170226 0xa4c22a833b074d 0x602089c36f06e6 0x20ea17cc0190176)) (q (w 0xac44342fb8456 0x1b7419c877a8057 0xce6115882c865b 0x1e54188850507a9) (w 0xde60ad821d071a 0xcb443485051005 0x37e24c80df0d92 0x1dcc3c086450dc5)))) (q (q (q (w 0xacc2828582865b 0x1ccc38487650da6 0xace18883170eda 0x1cf43b6854f0ef5) (w 0xf5430a85050ffe 0xcb424c82b3082a 0xcc06f80b70172 0xce41bc815f114e)) (q (w 0xdc330890f0cd2 0x12640d684b708ee 0x77417c8019025a 0xa4c1d3403383c6) (w 0x13bc06fc36f06e6 0x94410b83450676 0xace27786688527 0x1f6412e82c9127d))) (q (q (w 0x1413e8371074e 0x9a413983088593 0x1dc04d805d008e 0x524023c8830642) (w 0x5540bb81750482 0xacc16488a702d2 0x12b412882930676 0x10140d681e30066)) (q (w 0xce17c80190176 0x207202ec45d007d 0x224435a415586ea 0x1c4188834504d6) (w 0x21dc3f0866106e2 0x11c35042f986ea 0x5a443481750a1e 0x9f42e188130baa))))) (q (q (q (q (w 0xdc419d857504e6 0x201c3d881e3119a 0x6b443b86550526 0x9441ba8499080a) (w 0xe040aa82f9095a 0x6409680bb0066 0x11e20388548067 0x8a4253835d0a7d)) (q (w 0x79404b834b02ae 0x249a149c0ad121e 0xc0a190c1570452 0xd941b183210036) (w 0x12ac1b780df04c6 0x79200dc16702c2 0x6c056890f0b7a 0x2ec20281ad008e))) (q (q (w 0x6e00c84ab0066 0x8743f682cd0335 0x6e258801a808f 0x2492166c375055d) (w 0x14f405a84a306be 0x7dc0f243038a76 0x167433080ad049a 0x382126c1ad096e)) (q (w 0x126433080ad134e 0xce2126c24d0c86 0xc86115849f09f6 0x147c27c817912ed) (w 0xc442f6435d8a42 0xdd43f0864300e2 0x6b4126837506ba 0x6409680bb0932)))) (q (q (q (w 0xff21b1c01b0066 0x1dfc370809f813e 0x27c3bd43658e82 0xd94283873d0dba) (w 0xd943d7409f84fe 0x2e4037868284ff 0x10d41a785d70ace 0x1334267814d0492)) (q (w 0xf4469831904fe 0x27c4d687eb1306 0x21240ba823b042a 0x251404e80a902d2) (w 0x13e448782cb03ca 0x220c334823509b6 0x4b445b835d095a 0x2b44ad406f835a))) (q (q (w 0x5444ac409d81c2 0x5a4139826704c6 0x25141b7837301be 0xf1c04e88830526) (w 0x6b420284ad1306 0x4b405d806f0c86 0x234c52884d080df 0x1ec44d68427013f)) (q (w 0x12b43e986430f6a 0x1bc1ba838106ba 0x1be0d680bb080a 0x18e3fc80630169) (w 0xcc00d806f06c5 0x140200dc0190932 0x10b4019c22f02ea 0x5c2037c22510e2)))))) (q (q (q (q (q (w 0x21c421680b982ea 0xee01d80e1844a 0x6400d80bb00dd 0x6e02089828033) (w 0x10624889370d8d 0x1bf425580f104b1 0x1bac05d84050082 0x6437883110e06)) (q (w 0x10ac0e080028083 0x132c2d482190386 0x140c07286fd0922 0x219c02087010a0a) (w 0x183c305862d0ade 0xc4420a87eb0c12 0x1c0c37b86e70932 0xb6400c86f10dd6))) (q (q (w 0x10438040038176 0xb6400c80030702 0x183420840038176 0x126436383db0436) (w 0x42400c86eb0e06 0x240a020c0030032 0x12c40788473121e 0x1041ba85210a3e)) (q (w 0xc05d840505b2 0xf5c0e0814e8083 0xc6431d81ff070a 0x1f8c01f84e90a4e) (w 0x11743f383d51306 0x126425886fb0a0a 0x1c0c37b86e70dda 0x10416c87010702)))) (q (q (q (w 0xe00c80bb0006 0x6b417685e11021 0x8a427c83568083 0xbec15788250726) (w 0x1be0b086ef0df2 0xaac1e583f10761 0x17f4363806f0de6 0x1bc418884150c12)) (q (w 0x12ac37e82d90dd6 0x6420280bb0006 0x24ba037c2cd0962 0x22b40c388f9097a) (w 0x245c37884ad0dfa 0x1fac2a689ad0622 0x1bfc1ae850706ea 0xb6403786fb0566))) (q (q (w 0x1bac05d8499035a 0x2142037c0030032 0x7741fe8825042a 0x1bf4375849905f6) (w 0x105430a85730956 0x1c041c080bb080a 0x12c4378831100de 0x2ec16c80190006)) (q (w 0x4b618881bc81e3 0x200c4158381082a 0x1bc38086ff0a06 0xb6407880190932) (w 0xc6442740f18176 0x260c3f3865b062e 0x117428287e307aa 0x1bdc3768499029b))))) (q (q (q (q (w 0xc26383810a4a 0x1bc38080f10df6 0xe05d82d90032 0x53c0c181c1125d) (w 0x137c27081ff0b8e 0x11743f38319007e 0x1bb41ea898305aa 0x15341c086f70dce)) (q (w 0x126437580030dfe 0x1c0407886fb0a0a 0x2ec16c801900de 0x136c10a89ca8007) (w 0x15bc433852b0c3a 0xf6c208860f0c16 0xf5201fc4910d8e 0xfc3808503025a))) (q (q (w 0x78438186ff0932 0x6400184ab0dfa 0x1c0c47786c6807f 0xb40de406f89b6) (w 0x124403786730ade 0x1c04290851f08b6 0x1bf401f83750702 0xb6400c87030956)) (q (w 0x15c11d402d8176 0x1c0429087c902fa 0x6a01fc3750702 0x1bec283803f05b2) (w 0x12640f086ff005a 0x6438180030176 0x10b437c80328037 0x6405d80030036)))) (q (q (q (w 0x1afc25c86a48007 0x6e35686c50033 0x35403387df07e5 0xb639f86df0d3a) (w 0xeb434784b90d11 0x11b41f940338922 0x1d14351818700ce 0x6fc0a0802d0066)) (q (w 0xfe24c823b047a 0x1c3c3cb80150dbd 0x1be39f87b30eae 0x197434785f30d11) (w 0x157a019c033038a 0x1a8c06a8067038a 0x3c601987450dca 0x1ab436284ab0031))) (q (q (w 0x203c3a240198006 0xb430a803310c2 0x6fc258808b0bc2 0x126411e823b0282) (w 0xff42ed40338956 0x18543ff85730962 0x1264202830f0822 0x64019806f042a)) (q (w 0x8b200cc85b0956 0x8f412081a503ba 0x6600c81230067 0x19c1f981c510f9) (w 0x4b60d381d68117 0x1a220c1c22d0471 0x5437041bd802a 0x1d6c388879b0e82))))))) (q (q (q (q (q (q (w 0x155c36641c18a06 0x21841ed86890dbe 0x7060e0854d1306 0x3c20e1c5030b21) (w 0x7ec1e240f18932 0x50412081d3045a 0xfc10a806f01e2 0xfe00184ab0036)) (q (w 0x8540df83970861 0x8f412086df0922 0xfc09181290bce 0xc255801b080a) (w 0x70404586a2807f 0x70624c8617037e 0x8ec10a80f100dd 0x7cc116406f8382))) (q (q (w 0x8f412081d301e3 0x1bc0ffc1410383 0x12ac001801b007e 0x102c3aa401b8032) (w 0x8540df80a30a06 0x90437186df0dc2 0x48c09485e7047a 0x1014255803f0036)) (q (w 0x1a8200cc0190932 0x22c34f401b8116 0x26da01fc01b0a06 0x6d2037c4910a06) (w 0x7ec11d421980ce 0x158435042498c22 0x19bc06642599012 0x55400c40cd86de)))) (q (q (q (w 0x8e60df82388033 0x197a045c12f0115 0x1aca097c1c50cae 0x148422d812f095a) (w 0x1a1c033808b06ea 0x6a2045c0030932 0x21843ff81150cba 0x126430c84150c2a)) (q (w 0x33a0d4c1a10bc2 0x147c23983690542 0x12b40d483750a42 0x237a045c0190116) (w 0x13cc045815102fa 0x12b40d483750a42 0x99e45b88b88117 0x22e00c808b0975))) (q (q (w 0xb6413fc0150d49 0x1aa435786ad0d8a 0xc04581ff0d72 0x7fe22e88f08117) (w 0x5a2149c0ad0c91 0x12b40d442a184fa 0x1014121864e8353 0xdd430c80190932)) (q (w 0x22e0d4808b095a 0x1022165c02102d1 0xb361b7833f02ee 0x6b404586790351) (w 0x1c6413f408b8032 0x1b1435786a90d72 0x60a0d4c0030d5a 0x60e0a9815103aa))))) (q (q (q (q (w 0x22c0d481410065 0x60c02f897684ff 0x6a40a0827f05b3 0x22e0458019035a) (w 0xe1213fc50505ad 0xbee351869d0922 0xc5e34782d70d39 0x18ec10a82390709)) (q (w 0x124428287e305ae 0x66c40088730f2a 0x8e60ee838d02b6 0x1d4c3c980150db9) (w 0xc6639e87ad0e1a 0xe5c03f890f0a3d 0x640d681a9069f 0x1a8c0de868e86c7))) (q (q (w 0x7fc3e387c50d2e 0x19fc31d862108ba 0xd8c43d85050fc6 0x6430c83190932) (w 0x69411c41bd85de 0x60c0a0823d0482 0x6424c81bd0282 0xc92045c1a90116)) (q (w 0x1374244431983fe 0x1eb43d487a7064b 0x6f40a082d886c7 0x640d681a90116) (w 0x22e0b0815a8033 0x181c33b41a983ba 0x1b1c1ed821b0c3a 0x1c0c24c84ab0dfa)))) (q (q (q (w 0xaba0dec0190dd6 0xb341a742af872e 0x20c01942d9872e 0x1c0428287e30c12) (w 0x1a9c24c81ad05b2 0x6f437d87030006 0x60c23940838032 0xe9420881230c32)) (q (w 0x136c28f851d06ea 0x86c051852f0e02 0x182433586c707b6 0x1bec04186ff0662) (w 0x1a9c3758703037a 0x6600184990032 0x20e27782990cd1 0x60435e40a38032))) (q (q (w 0x28c36180190a0a 0xbe43ed40a38006 0x6424c84ab095a 0x60600186a70e32) (w 0x60435f8187137d 0x1a9406a84990146 0x28e00186ad0d4e 0x147c1ba84b10fb5)) (q (w 0x5240e9816b09f2 0x1264202823d0476 0x58435387190032 0xc36085070d7a) (w 0x8a40b541818146 0x1af40b081810456 0x28c36080190a0e 0x61c08d41818006)))))) (q (q (q (q (q (w 0x454038820b0d66 0x200c2a688690ae6 0x1c6424c81810237 0x1ab435386a501aa) (w 0x140c08d41818006 0x28c36081810d86 0x1a9406a87190932 0x28e00186ad0d4e)) (q (w 0x12b415980370659 0xe5c43b40378956 0x1a840df89c48237 0x17044258219035e) (w 0x6b401b825b0416 0x46c3a186e301aa 0x126408d86e30252 0x1dea01bc0190146))) (q (q (w 0xc4433085a1068a 0x12b436e876d00e2 0x11a0c0c5050956 0xd141ba864d0456) (w 0x58440e833f121e 0x12c420281dd10aa 0x6fc4e2869a808f 0x170442581af0432)) (q (w 0x22d43d381870416 0x12640c080470e7a 0xdc28280190146 0x1b7436d81a88303) (w 0x604091812912ba 0x26fa0c0c0370a0a 0x16140c381b5021e 0x200c2a6886910c2)))) (q (q (q (w 0x11a0c1c4990f7e 0x5a2023c0190956 0x90406581d5004e 0xd14053864f0282) (w 0x10140d68661067e 0x28c25680278932 0x32e02380370a12 0x22d406a86cf0299)) (q (w 0x854118802c837b 0x6f44df8207030e 0x153432d8573086e 0xcda0dec4990fc6) (w 0xa841b84231838a 0x14940de4299859a 0x53439e41bd898e 0xdd40de87390e5e))) (q (q (w 0x11c06584b70532 0x28c2928499035a 0x60401b8019098e 0x11e0ea815a806f) (w 0x9044ae86db0452 0x48c09485b7047a 0xde00c80370197 0x243c0c0c02b0475)) (q (w 0x58415788550b72 0x13ac36a41bd8956 0xa243be42a1932e 0x12ac25881828513) (w 0x640de80a28307 0xb661cb835c837b 0x5d41c642f98c86 0x8f4120895d0452))))) (q (q (q (q (w 0xf4c1ba824c865b 0xdc0d684ad049b 0x12dc1a7c019037a 0x82a1b2c1ad037a) (w 0xd441508187021e 0x1d040bd87348543 0x1c1c39c872f0d9a 0x200c43482890542)) (q (w 0xd720bdc54d0ae6 0x1b8c4248929073a 0x21a4402864b01a6 0xa2632a82f91006) (w 0x1ec4016837506b9 0x43c0da402d835a 0x50401681870416 0x15cc4308289065a))) (q (q (w 0x6b417c817b0a9a 0xb416c8742805b 0xdc0de849906ca 0xd3c0d680190146) (w 0x1c425883c2805b 0x82c2e0884b036a 0x1ebc370818701aa 0x43e28485030e82)) (q (w 0x1ccc188815507a9 0x12ac08781830962 0x43e01680370932 0x12b40d68037049a) (w 0xdd44d341838032 0x6b40bd83d3013a 0x176424c81830032 0x32c01b802d021e)))) (q (q (q (w 0xabc051402d8032 0x243c1158180806f 0x27625581a910aa 0xdd406640cb8df2) (w 0x104188814107aa 0x218425884990de2 0x32c37f85030a9a 0x12ac37e80370e02)) (q (w 0xb405180190932 0xdd414c8026806f 0x46c380814d035a 0x642928499098e) (w 0x1bec37b86ed0146 0x9ba013c02d006e 0x8f4120822b0452 0x7fc38040cb8282))) (q (q (w 0x1bfc19882d90c76 0x186401b80270df6 0x28c01680cb0d16 0x6624c81ad0032) (w 0x62c1ba88e3102d 0x124435986510622 0x6425586bf03c2 0xc36286a507b6)) (q (w 0x187435f40278962 0x1a9435983db095a 0x182433582150ca2 0x141c0ba87e30476) (w 0x1af40f086c10f92 0x126436286c3004e 0x26d2013c0190006 0x55400d402d8922)))))))) (q (q (q (q (q (q (q (w 0x12640a181510cf6 0x9c15780190caa 0xde0f080188037 0x6445b88dd0f91) (w 0x85430e87b08147 0x5043b9823d095a 0x20243dc82590622 0x202450d87e30cd6)) (q (w 0x126401b80a30c86 0x56a00dc01b004e 0x904110822302ea 0x1b8c013c8b7047a) (w 0x6400d81230252 0x1374281802c8037 0x1a941ed81e10d82 0x6424c84ab0d7e))) (q (q (w 0x28e00186c50036 0x209c256802d0d7d 0x1b0426e87e30c12 0x126435283db03c2) (w 0x141436285090032 0x6c00180a30d7a 0x28e0d087ea805b 0xfa016c7190059)) (q (w 0x54440e867b06ea 0x1264281879d0286 0x1fa201fc50903c2 0x1264258803f02aa) (w 0x1b6a01fc0190036 0xc4428d40cb87b6 0x21cc0ad821d0db6 0x46e42581b2821f)))) (q (q (q (w 0x178408a817b8b1e 0x18ac33d81bf01a6 0x12b408781590b2e 0x142401f864303b2) (w 0x126400c80370036 0x56c06585f4821f 0x32e3fd88730336 0x45403382fb0d35)) (q (w 0x6fc0d1895f01a6 0x32c0ac85970cf6 0x200c31d866b10d2 0x12640ec810f0fc6) (w 0xfc01b86430032 0x4f2065c01b0a12 0x29c1078a1b06c2 0x504067823b0342))) (q (q (w 0xdd4068817702ea 0xb424c84050fd2 0xfc01b86430032 0x12b4065801b0a12) (w 0x1a74081869e814f 0x8541b181ff08ba 0x18ec06581750476 0x19fc31087e30cd6)) (q (w 0xdc3218499014e 0xedc00d8509007e 0x6c200dc02d0196 0x1b6c0ad402d903e) (w 0x1fac18e88d0806f 0xfe32187e30cb6 0x11a053c6190035 0x8f412082210446))))) (q (q (q (q (w 0x48c05381290db6 0x1452023c0190036 0x68c3408921078e 0x75c09681a10bc2) (w 0x10b424c81ad0962 0x11c112823d0246 0x3a42be40a78032 0x24840fc807e8197)) (q (w 0x75c09681a30d02 0x10b40d681e1014e 0x38203fc019008e 0x6403f80a782a2) (w 0x21c4216822f008e 0x11e0238019044a 0x1bea03fc1c50059 0x140c2838701055e))) (q (q (w 0x1b1c1ed831d1436 0x1bfc38184990c32 0x6400186a703c2 0x9c2067c0470d16) (w 0x184411284ab055e 0x78407980cf085a 0x6b400c80030d4e 0x287434040d1808e)) (q (w 0x1a2c18e8619025a 0x34437d8507014e 0x1bfc07980cf085a 0x6402386a703c2) (w 0xe0d684990006 0x1400e80f90241 0x78c330834502d2 0x11e05481f48033)))) (q (q (q (w 0x1532053c1e50016 0xf6c4b540cf925e 0x3464c187eb12ce 0x11c2079c4910af5) (w 0x86c0e284c50ad6 0x1cfc3d9869d0dbe 0x1a2403588a481f3 0x43e0d083db1016)) (q (w 0x6fc11d82150c39 0x43e0d0810f0b52 0x1a3c36683db082d 0x16c2087c1a1021e) (w 0x1a8c458877500d6 0x219c07c810f027b 0x183c30588610ade 0x3e60d084150c2a))) (q (q (w 0x3e41ba856d089d 0x6b409a84ab0962 0x5de18e868881f3 0xf6c10d850b0a5d) (w 0x1a7436f87b10462 0x15bc068810f0e7e 0x105430588670c1e 0x1854430813d0342)) (q (w 0x12c40aa81a1082a 0x34609a84ab01f2 0x1b340e283db02dd 0x8c3a2868f0e7e) (w 0x12ac09a80d101f3 0x774151801881a3 0x34400184ad021f 0x6b425b413d835a)))))) (q (q (q (q (q (w 0x2514151816882ab 0x7740aa8669121e 0x55609e80d1035a 0x86c4c1850500a5) (w 0x5be3f7817707b6 0x1a2436f81c50b51 0xff428287a68303 0x6041ed821b00a6)) (q (w 0x185430785730ade 0x14e0b784150fd6 0x1eb40e285050905 0x5be35188b10f72) (w 0x1cfc3a181c501e5 0x199a079c6ad0d1e 0xd144668035106a 0xdd4461836f066a))) (q (q (w 0x5540b780f300a6 0x3e409e80d1026a 0x8ea029c135027a 0x3ce133861103e6) (w 0x15bc1c081ff0d0d 0xfc50682590fa6 0x6b425580f30c86 0x3e609a8053080a)) (q (w 0x4f614382490a39 0x1c1c3a1880703cd 0x116c09e80230e72 0x94c307856f098a) (w 0x1d041ed831d038a 0x8c3a2868f0d9a 0x18cc18c413d835a 0xa0c50687d30ade)))) (q (q (q (w 0x3440798643007e 0x14c09a813d01f2 0x4201fc405035a 0x13743f3405382ce) (w 0xfc09d81c081a3 0x1cc08f403f8006 0x3ce00e88a680e7 0x8f412081f3107d)) (q (w 0xc01f813901f3 0x1b7c2ad86d2807f 0xbc424d41358daa 0x4f61a2824301be) (w 0x12404485b5114d 0x24f2044c11d023e 0x5fc063415585be 0x5be0118206818f))) (q (q (w 0x203a0bfc0230411 0x1e5443641818046 0xd61fc80348307 0xcc20c5c1570641) (w 0x154c47741a38046 0x6f62aa83848353 0x7fa0e0c0230abd 0xd6c17a41e78aaa)) (q (w 0x826011827a83ff 0x143a105c02306a1 0x49c2c342318466 0x94e32e82ec849b) (w 0xcda12cc023137d 0x4a400a426f8ab2 0x4a62018758802b 0x84a13dc023085d))))) (q (q (q (q (w 0x8c32c428388c6 0x9d612f82748513 0x2fa14cc403145d 0x8c30140bf8256) (w 0xa8e01786288543 0x7b2157c4990b95 0x8c1cf41ed886e 0xbc609c811e85b3)) (q (w 0xff217ac3ff11ed 0x58c44b42f98046 0x8c620082308633 0x4a2190c0230ae9) (w 0x1413a41298466 0x47400f811e84eb 0x12440d4401f91ce 0x66c4398111006e))) (q (q (w 0x77c04080108353 0x6a40b0801d096e 0x764305886712be 0x77c00e80110096) (w 0xeba0d4c1211106 0x1340d4882701da 0x48400e80110102 0x4e409d81231106)) (q (w 0x23ac07341a983be 0x25a073c11901d6 0xaa425482e70782 0x4e420281a90c56) (w 0x74008804b009a 0x77c07381211106 0x1343b48266809b 0xfc00181ad03b2)))) (q (q (q (w 0x784001803f003e 0xf2c344401f807e 0xdf4070404d8d26 0x5dc18e898c812f) (w 0x9c20bbc9830fd6 0x3741d541a98c22 0x9be22e826e85cf 0x1cf43a1868f038a)) (q (w 0x1d0c0f3868e8663 0x183c011856f0e7a 0x260a0f3c4111306 0xafc05143378046) (w 0x5dc19b83c70782 0x28e25583310046 0x5de11486110475 0x8ea18bc3f3062d))) (q (q (w 0x4ec0f082250352 0x14ec10a83168353 0xf1c01187e30c12 0x48c32181e70662) (w 0x6a409d817700c6 0x18e0d68003003e 0x2a4056899b03e9 0x79e0b381e50016)) (q (w 0x6a409d817700c6 0x18e0d68003003e 0xf2c01a8833104d 0x79c0364317919a) (w 0x18c1ba837106de 0x7c0d4813b02ee 0x1042031c1ad0006 0x170c41583f3009a))))))) (q (q (q (q (q (q (w 0x20409080d302de 0x193410a82c9114e 0x37c1a2834909aa 0x94419884b70676) (w 0x6a409c813b0246 0x18c0d684050006 0x9842c4404d803e 0x58440e864d074e)) (q (w 0xd140d6817709aa 0x4ec0268113067e 0x18c20280030272 0x141434d404d803e) (w 0xc4c18e84b10d42 0x223430489ad0826 0x233401a83cb0bfa 0xdbc0118335068a))) (q (q (w 0x1341ba88c3100e 0x7c0d681a900c6 0xc09c813b0246 0x48c4b880a2809b) (w 0xc09d8177012e 0x1342558643035a 0x12ac04b8679003e 0x18e0d6801f009a)) (q (w 0x1b8c36c814d0db9 0xd1441780350d9e 0x8c2638661066a 0x18242fe861510c2) (w 0xe2a01ac1a1082a 0xcc2036c38907b2 0xc5c4034035806a 0x1b419a80351186)))) (q (q (q (w 0x12ac04b8063027a 0x1494202804d095a 0x4e409d8123003e 0x242433040358006) (w 0x125c06e86de809b 0x39c16d406385ae 0x25e07081df00db 0x4840fa830706e5)) (q (w 0x1c00580a9015a 0x4ec0bb809703ca 0x7c0d680350106 0x16bc242401f8006) (w 0x16bc0794035823e 0x20e08e811f0092 0x17d2001c003003e 0x15fc433809101fe))) (q (q (w 0x130c23a86470c7a 0x1d9c03284ed00d6 0x13740d687bd0d2a 0x35439b401f8922) (w 0x200c434811503c2 0x28e0ec829a812f 0x2d420f88cb123d 0x3ce1f2897b0ff2)) (q (w 0x3fe3c584ab0f11 0xefc1de81e30bf5 0x47e0e2891a8227 0x130437884910211) (w 0x1c0c34582ed0cbe 0x4f61e389cc8213 0xbb4067c187019d 0x68624c86fd0dd6))))) (q (q (q (q (w 0x1a720d4c21b0381 0x5fc0c381e7838a 0x5fe10a858d106e 0x7d603381c50381) (w 0x6f431d87cd0205 0x16bc02942618922 0x95e12b85f480a7 0xa6e39a83d10d99)) (q (w 0x1792164c12b0d11 0x1dfc3708067024e 0x49e24c86ff0d3e 0x2ca183c9990d4d) (w 0xb22189c2230442 0xa1a164c307024a 0x82a18bc15302fa 0x6f2198c80310d2))) (q (q (w 0xc5410443378922 0xd2606a802c8413 0x1df21a7c0dd0bbd 0x1c92031c2d700c6) (w 0x1cac393872d0192 0x1f721a8c7290002 0x1e521adc1bd0fae 0x36c3d2879d0322)) (q (w 0xd760b8879902e2 0x1cf4347826f0e6d 0x3443c4426f8046 0xa12068c7910f1a) (w 0x88c31c4361895e 0x1ab21b2c2850442 0x1d1439b86cd0266 0xf4408341338046)))) (q (q (q (w 0x14b447985310a5a 0x1ff409e861c820f 0xda625a8732827b 0xc321bcc14d0f21) (w 0x1dca186c1450272 0x1fac188837d896a 0x1f44130437f8f1e 0x1e243c787910f16)) (q (w 0x1a721c2c6430f1a 0x42424884d300ce 0x12643f1863b0982 0x1a8435d87008713) (w 0x1aec37d439d8932 0x1bf21cfc4990d36 0x1aec37f870304c2 0xe741cf845d05f6))) (q (q (w 0x51c24c87e30c76 0x190c0018385027e 0x1c9c26e819084c3 0x1cac39687250e52) (w 0x6460df82610002 0xe2424889a30335 0x1f8c31d845d037a 0x1aec17d43858932)) (q (w 0xe1443987031346 0x12643f1863b037e 0x88c110821506c6 0x12643f1866b047a) (w 0xc4c4d1839c85f7 0x190c041823d05f6 0x130217dc1bf0322 0x117424884270f82)))))) (q (q (q (q (q (w 0x1cb439287290e4e 0xbec1c2c6430e56 0x4fc3de42fb837e 0x1e2a1d3c13b074b) (w 0xc963c68791064a 0x1a8c46b84890d39 0xc1928147038a 0x12643f1866b04c2)) (q (w 0x71435043ab8c86 0xe9c1d5878f028e 0xc130823b042a 0xbec12082fb04c3) (w 0xd4650f83508757 0x56a17dc2fb0756 0x1e1c0ba81df00da 0x1b609d813f0c22))) (q (q (w 0x1bd41d5c07109a5 0xebe24c83ad8ece 0xec624c81bf09a5 0x45c04980bd0a2d) (w 0x1ffc2bf80bf0faa 0xc5432f86470c7e 0x2fe2f083b0817b 0x190c03683af028e)) (q (w 0x6fc00182fb095a 0xec600183ae822f 0x268c13683ab0439 0x2fc11e82210932) (w 0x6fc08b808312ba 0x2fe32182fb095a 0xcd432f88c7099d 0x1d9c33084dd0fa2)))) (q (q (q (w 0x1a543c6878f0f22 0x190c09d813f074e 0x178424c84d2822f 0x9b632183b1028e) (w 0x1f9c3f180c10fe5 0x1d9c26e87d10252 0x1e3c3c886b700ae 0x1264321878d0f12)) (q (w 0xb443a885648183 0x3642d180110026 0xd2c0a58199031a 0x77c0ff81b5007a) (w 0x198406980a1041a 0x212c43481151106 0x80450688030d06 0x178425684770866))) (q (q (w 0x9b4060814705da 0x8ec09181170932 0x190c05f85970482 0x4e00182fb095a) (w 0x1c0437d845d0211 0x4040368082807b 0x1442036c017080a 0x1f5404985130186)) (q (w 0x197c323863f0afe 0xdec02a4093862a 0x21e202ac4dd07ba 0x53c49585c707be) (w 0x144c0f886648143 0x15405081fd0162 0x71c0e4823b042a 0x1a41478093037e))))) (q (q (q (q (w 0x51c365868d062a 0x1c5c38287210246 0x15626e845d0002 0x49434680690125) (w 0x6fc1b286cb1346 0x1ba402a8241047a 0x137422e801700da 0x1c9438d872d0e52)) (q (w 0x12b4009872b0d56 0x1a6a009c64305f6 0x7840094055838a 0x7641ae80b28027) (w 0x4c0b981cf037e 0x1874076810680db 0x3243ca40a18922 0x5740cd87fb02e2))) (q (q (w 0x35c06240b1842a 0x2c40ae8872817f 0x3060ae83128163 0x1b411d82210162) (w 0x66a036c01302e6 0x73c0df8183066e 0x1f8c31d81d90163 0x44424440c382e6)) (q (w 0x854110815d0336 0x1f8c33580c30476 0x40a061c1730c86 0x1edc3d987ad130e) (w 0x316321867f0c42 0x3663d081cf02e1 0x30c06c80c10475 0x1b40098173018a)))) (q (q (q (w 0x2c60e680b080db 0x4c25781e100d9 0xd7433e8a3e8027 0x7840df819102ea) (w 0x904130835080db 0xc03680d08183 0xc4c0f081bf070a 0x8f406683750722)) (q (w 0x784060819102ea 0x109c03d406d8026 0x4440b8879508ba 0x574059819b0ff6) (w 0x190c0ec806d02e6 0xec400b406d83c2 0x7401082f1011e 0x1ee0df817502d2))) (q (q (w 0x5c00d87bd075d 0x50409c814500ae 0x1ec120823b0246 0x190c03684ad095e) (w 0x252009c01303c2 0x3040c8823d03e6 0x21bc28c80b08037 0x7340e781ad1002)) (q (w 0x4c0dc801a80af 0x1cfc064873c8037 0x112a036c0230e82 0x7cc0f280ad1416) (w 0x19fc310845d00f7 0x19ac1b1821500da 0x854321806d0fc6 0x19fc310807a80db))))))))) (q (q (q (q (q (q (q (q (w 0x1eb44c387450046 0x117c42140b18c86 0xb3c0c2844908c2 0x14c424084e509c6) (w 0x19ac3f886330a5a 0x68c2498491084e 0x1e7c3d587430f62 0x1b43da87130ebe)) (q (w 0x190c11d82150162 0x20a00dc01b0026 0xa1444b800311b6 0xe0439b406d8046) (w 0x2c601186ad0266 0x14c426d82170535 0xc541b440c18a5a 0x304339856f097e))) (q (q (w 0x85405881470d1e 0x94402b82410476 0x1cfc248845d0036 0x4c03680230e8a) (w 0x15c2058c01b03ba 0x1cdc33a83db063a 0x85436680c10d1e 0x8ec0918141028a)) (q (w 0x2c40ee80570482 0x1d1439f849100da 0x6c00982510046 0x85416b80c08163) (w 0x12440de81bf0476 0x9040a386a28183 0x1e4449781bf038a 0xe22061c7451162)))) (q (q (q (w 0xc3c5813f028e 0x31441f823c818b 0x79c06240c9837e 0x316001878b028e) (w 0x69406481530471 0x304062823d0482 0x117412880030186 0x1f8c335863b0a9a)) (q (w 0x171c18d81ca8183 0x5b42ca814f0b66 0x65c09e837500ba 0x1ff416a822d061e) (w 0x10ec30e835508ba 0x124410a852d09d2 0x14b426d821703ba 0x6f40df823b042a))) (q (q (w 0x77402b405d8922 0x4e424e870280af 0x1e4424a8378818b 0x3540b740c98f46) (w 0x32409f870301b3 0x1f142a68573018a 0x48c22e867f0c42 0x90411d82150dca)) (q (w 0x316263874500ae 0x1bf2064c381135d 0x3243c5813f01b2 0x326091854d0ae6) (w 0x51418680150f15 0x1f8c30480c90d7e 0x8ec10a86df0f2e 0x17439f80570482))))) (q (q (q (q (w 0x1f1c0608001018a 0x18ec33586210f8a 0x117405887e30cfe 0x5600d801304a2) (w 0x14e400081dd0305 0x1760118057837e 0x85c3bd83d10db9 0x85430e852d09b6)) (q (w 0x1f8c335805d0476 0x1e9c01184910a9a 0x94400a87ad0e7a 0x85a00ac01b0026) (w 0x14b43bd805d89b6 0x1b7410d830507a2 0x1244282873d0163 0x30402b86768183))) (q (q (w 0x1e9c39e854904a2 0x124405840578a0a 0x4fc45a816e8163 0x5043e940c18e7a) (w 0x1e2449b87cb0fde 0x48c39e86dd0182 0x19dc33a85731056 0x90411d82150162)) (q (w 0x1cf43d3849100ae 0x94400a85050f5a 0x67a00ac01b0026 0x86c182852d00ba) (w 0x12d441340578dc6 0x48c01f88090e56 0x2c606c870080bb 0x86c02e878f027e)))) (q (q (q (w 0x1763a187b90dc6 0x514186887b0f1d 0x1763dc812300ba 0x86c02e80830161) (w 0x20ac33b85730dc6 0x1ec424880570cea 0x1c0202bc7b90e86 0x17603080671042)) (q (w 0x94400d801500ad 0xfc1b040158026 0x225c3a686ba8037 0xfe34786eb050a) (w 0x1cdc09f8147095e 0x4c32180150036 0x34200dc01301f2 0x4c14280030cf2))) (q (q (w 0x54257801b0046 0x2c6308809480af 0x316058807b0475 0x124c3f8845d095e) (w 0x1b7410d80c08193 0x15cc02b81470192 0x4c32180150a9a 0x3e200dc01b0046)) (q (w 0xfa00dc01b0026 0xa140018737028e 0x45202bc73d0a0a 0x178401e84d304a6) (w 0x25a01ec54d0ffe 0x1d9c36b809780e2 0x15bc01e81470dea 0x30609180030926)))))) (q (q (q (q (q (w 0x4542c68837040d 0x22d43b6821b00e2 0x48c28280e50dba 0x43c01980570182) (w 0x12bc256828500da 0x6e00a80130036 0x31400181470f21 0x1eb433f8621050a)) (q (w 0x141425787450046 0x1ec11e40578f5a 0x141433f862100ae 0x15e3a280230f5a) (w 0x454351811f0b1d 0x1c43c880d5028e 0x1dd409180030e06 0x12b40198285021e))) (q (q (w 0x1b940118057095e 0x4c00d89870e8a 0x754032401b802a 0x84047405788ca) (w 0x23e0ba816908ca 0x48c08b81470079 0xf614280030c86 0x1c040df80710365)) (q (w 0x15bc01e80350482 0x12b43b984931096 0x12bc14280030f1e 0x1d0c01187b90c86) (w 0xd600d8013002a 0x51c38086370d41 0xf60118123027e 0x3062c781c50235)))) (q (q (q (w 0x51c01e85e10d42 0xf63b98023027e 0x12b43a186e30066 0x12bc14280030f1e) (w 0x6c0098015006a 0x1e34258801e8027 0x4fc09d878b0dae 0xc09185490932)) (q (w 0x4ec0df83ae802b 0x12c410a801f0476 0x140c3f1866b064a 0x48c3c586d70f1a) (w 0x134a00dc0030956 0x140c34c801f838a 0x3bc16d87fb0286 0x207442a83870696))) (q (q (w 0x59c453816103b2 0x4fc0a385e103be 0x12ac25880150036 0x87c44240158026) (w 0x95c23a83dd07be 0xc5426e8491004a 0x8ec0df809308ce 0x1a34034816106ca)) (q (w 0x51c26e86ab0dd2 0x1c6c2a48145027e 0x1ca439087050e2e 0x1c9c00080170d96) (w 0x12ac2588123002a 0x7c35140158026 0x4fc0a384990aee 0x1cb428180030f22))))) (q (q (q (q (w 0x12c400a87b70eea 0x5600984b30026 0x86c28189b30649 0x1e4436b878d0e6e) (w 0xabc12984d28037 0x11ea00fc5e10a9a 0x1ebc3a086e10436 0x7e2f0801f0a06)) (q (w 0x7c3db80c30699 0x12c400d813f028e 0x1b425580030246 0x5600a82850026) (w 0xa6200dc1c50411 0x5ba00fc0d50a06 0x12cc00a40259072 0x12c415040158026))) (q (q (w 0xe9c3c887370f16 0x1fda01ac13f0276 0xea41e3830f054a 0x86c06a84910bbe) (w 0x1b5c39b86f50f16 0x1bc418a82a28127 0x178437e82ed0d16 0x93442d87348187)) (q (w 0x1b3439f868f0e66 0x32610d82d8818b 0x32436f84910269 0x216c105858d122e) (w 0x12c42f080c3018a 0xf441a740c58956 0x1bac37e86c70de6 0x24c0a380c48193)))) (q (q (q (w 0xc01a806d0246 0x5425581e1050a 0x19c01640c58026 0x51c35181c501a3) (w 0x22c43c8870301aa 0xd406287450dca 0xc255812300da 0x4c00a81e1050a)) (q (w 0x28fa00ac0130966 0x444037403582c2 0xd44d187fb0336 0x69410a80830932) (w 0x5411e82210482 0xd2037c0130956 0x8f41b280c583aa 0x31443940d98482))) (q (q (w 0x4c11080d900de 0x5411e8241034a 0x8f412081a501e2 0x2ac42a406f802a) (w 0x59c08e808900e6 0xcac4a188ce8157 0x9ea062c3291106 0x24c3c840d98b26)) (q (w 0x8fc0bf820a8127 0x3960df874d04a6 0x1ccc39a8125017d 0x2fe366873f0d5a) (w 0x5403781e10065 0xad200ac0130966 0x206c04880fd01f6 0x16a432387ff0afe))))))) (q (q (q (q (q (q (w 0x178435081c5062a 0x51c37187010932 0xce3b98123027e 0x1cac25587b1006a) (w 0x8f44d18312806b 0x1ec42588033006a 0x96a019c72b0956 0x71402e802d0956)) (q (w 0x1b8c38086a101aa 0x8c091813f028e 0xc3c780330e86 0x5400987b90e56) (w 0xf1c0628422806b 0x1a8437180d50bbe 0x1c043b980710036 0x1e8405587b10962))) (q (q (w 0x1ee401987430e56 0xce0b380888037 0x6a037c3910199 0x1e3c00980350956) (w 0x12cc00a872b0006 0x19c2f240138026 0x5639a86cd0d1e 0x14e406981bf01b1)) (q (w 0x8c2a68187023a 0x163441b83208037 0x22611280a2806b 0xee0f080130076) (w 0x962048c3e50605 0x1e2c37a80d5030e 0x51c09d86d70e6e 0x28e14280030162)))) (q (q (q (w 0x1bd40c081d31215 0x6fc39b84650f16 0x28c23e80948157 0x25601d86430026) (w 0xfac1b68301083d 0x28e3fc80b506be 0x40a05ac0950475 0x1e343c4878b0fa2)) (q (w 0x94c13d40c58c86 0x1aea066c539030e 0x684066869d038a 0x31409f8147007e) (w 0x1b42a6867f0c42 0xa1400180b5042a 0x254120803b0c86 0x51c09d83ac812b))) (q (q (w 0xc0df806d0162 0x12b4321823b050a 0x2c611e803b012a 0xec04a84ad0099) (w 0x25600980b10452 0x1e3c3c58505019d 0x14f2058c7370f12 0x123c12582730742)) (q (w 0x15bc1ba81bd06da 0x28341ce839f0fce 0x136c0588443096e 0x1b411d81bf0056) (w 0xec14280130006 0x3161f28112816b 0x1a8406a805d0059 0x176142825b0dc6))))) (q (q (q (q (w 0x22d434d818701a1 0x166402e85050f4e 0x51c26a80b507ee 0x6fc01580b1027e) (w 0xa14001806d0476 0x48c00980950076 0x2d61a280c48163 0xa1435081c500b9)) (q (w 0x660ba801880bb 0x1d9c37a85050755 0x6fc00187890f1e 0x8ec19c8428818b) (w 0x141401e86e2819f 0x33c26a8660807b 0x8ec00c80c5028e 0x2c4256801300da))) (q (q (w 0x6604a803b050a 0x1e243c7827f0f15 0x2c6001813f0e6e 0x14140c380d504f5) (w 0x1e3c3c586f50dae 0x112062c7370f12 0x200c2a68869019a 0x70201fc285007e)) (q (w 0x1e9c34d805500ce 0x166402e82d30a0a 0x51c05a803f07ee 0x48c00180b1018a) (w 0x4ba01fc28500da 0x1d9c34a87d100d6 0x2c6001813f0276 0x1bd436b8505012d)))) (q (q (q (w 0x48c3c4878f0ece 0x1ccc22e80bc812f 0x1ab4375874d0d1e 0x2f62f087430e7a) (w 0x1a2c378845d025d 0x178419885e10e02 0x1aea05ec0bd016a 0x2f437d869b00aa)) (q (w 0x1540bd40bd895a 0xfdc2cc803d0416 0x51c2f080b5017a 0x12b40588097028a) (w 0x6410a806d007e 0xec14280030246 0x5200cc013012a 0x2004434812503aa))) (q (q (w 0x200c35686cd0dd6 0x1414237401580c6 0xf64ae8175065a 0x23c06280b5002a) (w 0x904036895d042a 0xa140018083047a 0x254009847d0076 0x162c40d40158032)) (q (w 0x35420784c50d2a 0x1adc02b87d103aa 0x1d9c37a84650dae 0x2ba01fc1bf0e6e) (w 0x2f40ea821d0756 0xc047803f037e 0x20c120806d12ba 0x11f404a8015095a)))))) (q (q (q (q (q (w 0xec14280130032 0x1b1c098868a802b 0xda01fc2c9060e 0x754057816b024a) (w 0xf400a4055807e 0x9044ae808f00aa 0x6423e80030106 0x25401d82850026)) (q (w 0x6611480f4802b 0xf6358815d1002 0x1f8c10e83110bed 0x7441374055896a) (w 0x1ac44004057837e 0x1d0c02b896100c7 0xec0ae80130046 0x1ac42324057802a))) (q (q (w 0x1fec4d8819a80db 0x1884358846f011f 0xdfa04ac6430cfe 0x6404a40978246) (w 0x57402b8643012e 0x12bc00980150246 0xf1c3684057802a 0x85c29b84d90e6a)) (q (w 0x123c30484db0bfa 0xc4423c84150872 0x1cfc39b873308ba 0x8c2a487430e7a) (w 0x5343b6409584a2 0x57403688650e8e 0x19fc04b87d5086e 0x2540ee84c70a4a)))) (q (q (q (w 0x12bc0918057096a 0x1b6009803b002a 0x7740ae86b108dd 0x25e009801500ae) (w 0xcd41a282e70f01 0x48c09c80df0dc6 0xd140a080de815f 0x15e415387810d42)) (q (w 0x2bc38086e301aa 0xc4420a86090bfa 0x25c28287b10ee6 0x12d404a82510676) (w 0x54257812300ae 0xec03685990026 0x1e24282878e80af 0x15202bc06d00ae))) (q (q (w 0x2cc011850508ba 0x241c400887508de 0x149402b847d10c6 0x4c00a81ad0076) (w 0xdbc19a834280ab 0x1cf439f842708ba 0x9ac45040578e82 0x18841ba806d86e2)) (q (w 0x11ba04ac0230cfe 0xdbc35885c90b76 0x1541ba8057012a 0x54257815d0c86) (w 0x26b202bc03b0026 0x1d0c2138023013e 0x1eac04ac7b50f62 0x12bc01d864300ae))))) (q (q (q (q (w 0x15e02a8375002a 0x18e35682cd00c5 0x1b633f862100d9 0xe0403180978046) (w 0x1cda031c01306ea 0x18e1ba8063012e 0x1e543e982cd0ba1 0x414371409f86ea)) (q (w 0x1e3c3b987810622 0x12d409180630e86 0x215c41982f480c7 0x1b8c057c0dd0796) (w 0x1ec43c787730f02 0x90c03185990a0a 0x15c0ee84b5013e 0x4c00a84af0076))) (q (q (w 0x15e091805506ea 0x2cc011850500d9 0x218c483880108de 0x1541ba805708fa) (w 0x15600980150076 0x1fea01ec03d0025 0xdc202bc19b0206 0x228429f826b0832)) (q (w 0x25840df81bd091e 0x136c35880570452 0x28343f386210ade 0x117401e80230cfe) (w 0xf600984af02ba 0x8c14c84b50ed9 0x1cf437d88b50d36 0x4fc091803d00af)))) (q (q (q (w 0x543218055028e 0xa641be403d8076 0x1b8c350802301aa 0x190c01e87430e02) (w 0x4fc09180150076 0x7b201ec055028e 0xf3c1e685eb0faa 0xaac147828905ee)) (q (w 0x35c18a8069049a 0x1b3434787350e66 0x1cbc39f86ad0dd6 0x18e282845d096a) (w 0x125c1f882d30de5 0x136c3588887042a 0x141403180230fce 0x932031c4c70a4a))) (q (q (w 0x1dec3b6806d8046 0x1cf437d86dd0d36 0x1b43b9409f8f4e 0x1c0437186a10f02) (w 0x18c036c7b10e86 0xf405a84b5013e 0x4c00a84af0076 0x1540a38145027e)) (q (w 0xa0440a841e807b 0xa2418c8371078e 0x1a4366873501ae 0xc0a031c6eb0e66) (w 0x19044b084a70456 0x107c48f8913036e 0x1cec257806307ca 0xdd425a813f0d1e)))))))) (q (q (q (q (q (w 0x51c0098015007a 0x186a031c03b00aa 0xa644d6873501a6 0x12d43998063049a) (w 0x1bac366868f084e 0x4fc09187410e7e 0x12bc3218055028e 0x25c01d8013002a)) (q (w 0x254321803d06ea 0x12bc01d864300ae 0x51c09f8123002a 0x15e01e837500aa) (w 0x17a405b82470765 0xa2417b80bf079e 0xaac034824d062a 0x1ccc1bd838301ae))) (q (q (w 0x1bac366868f0e6a 0x12d439c873f0d5a 0x12bc1ba8505012e 0x2d425a809f00da) (w 0x51c01e8057098e 0x12bc01d813f028a 0xf602a8013002a 0x8c33f8621011d)) (q (w 0x125a02bc5051002 0x85c412821505a6 0x1f9c26d8083047a 0x18e282802308fa) (w 0x1fb401b80dd05e9 0xdd42108243078e 0x15c25a821d00c6 0x8c28288030c0a)))) (q (q (q (w 0x11bc0cd88010166 0xf423e8863120e 0x5425782510076 0x60200ac0550026) (w 0x4ec1d3869500d6 0x1bd403881b4807b 0x1d9c2a68861007a 0x1e3c3c684b10a06)) (q (w 0xc39b8023030e 0xd42a7403d850a 0x1e1c04e803c80ab 0xec142800301fe) (w 0xf60098015088a 0x153411f88610155 0x1e3423285030456 0x1cdc011847d02c2))) (q (q (w 0x1e3c041809d0006 0x273c14280030f0e 0x4c00a84ab007a 0x8ac0488734807b) (w 0x1a3c4008733049a 0x15e39f86eb0d9a 0x1bfc02085030b55 0x18d401640418e02)) (q (w 0x6c2031c5e10f86 0x21a4430811504a6 0xd22036c8030a9a 0x140c3e786e1038a) (w 0x61c020805d00da 0x10614285e1112e 0x1bf436f801f0d39 0x7e3d887af0ede))))) (q (q (q (w 0x58425880570082 0x5dc09180150956 0x4fc44b8013028e 0x143202ec03b007a) (w 0xefc1de80d3054a 0x93439a834507ca 0x1b34356868f0e66 0xef2036c73f0dd6)) (q (w 0xaac379834507ca 0x2394176847f054a 0x4fc0a385e10de2 0xb4c03f8692811f) (w 0x61c047806300aa 0x4fc0a385e10246 0x114060869c80ab 0x178403680b500aa))) (w 0xa1444b805d0962 0x4fc0a281470076 0x4c00a84ab0246 0x3b807a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,95663820357678),(1,70375254507567),(9,138555109146718),(10,136354877931614),(11,138553498910766),(12,16980025519),(13,396188872095549335933270057007),(15,337600321879037375769382520202914118983712),(17,516155),(18,157783945601050),(19,16711639200),(20,1835103),(21,1139544861848338609),(22,1906700021816972425492386522808334),(23,10603716638),(25,1040427182172922000),(26,10588913033501150142495),(27,98967590600732),(28,1058466873409495179),(29,1116988375905075294),(30,1117015864568184926),(31,86871620321313),(32,185597739723486835438174518727628153928863193235939360),(34,47524647472956074956047890093449797664),(35,62266099893244217942687878),(38,1089997567486804148),(39,9039999100585275637930),(41,1040438177289199754),(43,23112760262131735853762706607724708695391525650490),(44,9187455918347786584208),(47,1482912),(50,1008919575893114961),(55,15100805273),(57,87971601727633),(60,9187505493131147100277),(61,108207789930923578633289831),(62,113810192195729),(65,1310879),(67,932332543839166510),(68,1139547061408841915),(69,127008895303852),(73,623995230677458382349308526639),(76,1135041812513890484),(78,1139544311891525818),(80,63143441566227659634065966077582336060),(81,76473708779200819951689908),(82,139104933011688),(83,599225245556833745474736488582),(87,32342344752912630836101149),(89,1116991675178483832),(90,9335146999716240638110),(92,125356876374188),(97,623992509561175429125987754014),(99,128103306305670),(100,70730204065628344583315486),(101,76473745632148873069215932),(109,1135043461781430389),(112,16980074668),(114,2609483945359834444668274624733766108024397838),(115,8929066393327098880146),(116,16711819465),(121,5132063721132041235705038399504528),(122,1540271),(123,8412728724089973891266),(134,1094498417932353582),(147,86447125308449251264446511),(150,1067450430144184464),(151,38689463506253923754319886),(155,139099832049809),(161,127008895361196),(170,128657693171867),(181,810742502202212376),(183,172627352576026),(184,125356876333224),(185,12550791341),(187,139100369043600),(189,1292567181137403918),(192,11142315338119512449038),(196,1121529362955043005),(197,1139547061408850093),(205,1053941280395296874),(206,1089984369185931345),(212,309517350763951759375514943502),(224,32340979549718945017839630),(225,2596448045517006457338991084781582),(244,12617900201),(245,1135044009792274619),(247,1026942225236975816),(250,32340979549718394188283921),(252,133055739748507),(257,623997044472097262901458043080),(258,172627352576042),(261,86446239306232926069579790),(268,11142112669538808225809),(270,927840490828922958),(279,125356876374161),(280,86441553675605619815735313),(282,1121521666105114818),(290,139104597016685),(292,134702322532496),(294,32342123337931203065126929),(296,15705358563),(298,130306826453197),(299,37783396492995786615423024),(301,9150639005139001606187),(307,1135044011537252532),(312,76473708765685620539818161),(314,4624946528544354304157672143052935),(320,1035941177416278150),(321,8154375214670621786270),(322,102266259095598),(323,1135044011537268916),(325,1013423726283341870),(326,1139547610358915240),(328,133605361328329),(329,8929260075600678600838),(331,15638249672),(340,1090000867967975594),(342,70730278001252019864174786),(344,1914087023150121055),(345,139104933011686),(354,981897982156300426),(355,8634062630277010899082),(357,126457193283752),(360,125356876333191),(361,119850727104539),(363,38689980141206370246942767),(365,12550774938),(374,711647909250457630),(375,16912957609),(377,1135033562418233478),(380,1414189110893436975),(382,76171514204267913521299656),(383,8302016731701142880394),(385,42041866003513379386973340070493716653),(395,1135044011536818345),(401,38689463510757523449045006),(405,8412728724089973784721),(412,139104597401773),(416,8412665669296540106899),(421,1089990970819895442),(425,123709823770769),(427,76473561128674390548431036),(428,9335169527059689472155),(429,4464634542775027302448),(436,102266326073402),(443,125359158345932),(453,126457931743366),(454,98967590600824),(458,1139531665762648237),(460,136901278662824),(461,9335079445721024839833),(464,9335079445721964413122),(465,16711950489),(466,6420192104611769483313),(474,10805829727),(489,1089997568157892782),(499,15200693634668880592913),(503,1008927827197329617),(504,86867525984283),(506,113260301639771),(518,8412670172896100368519),(534,16980074672),(537,16242229475),(542,111829918476951087208980562),(543,16711983320),(547,264946673646399610962649014289),(550,11142189238979213516817),(562,1008905284121591904),(564,16711631023),(569,128108541313192),(573,3947882487940049657870),(574,16980025504),(575,1906744597028558015456429025345550),(577,38689980082641982099677226),(578,8929260061855977717903),(579,133605965389978),(581,1302623),(588,10603716655),(594,138554371817644),(595,130307833036972),(605,138555177189606),(612,8670987648569556943002),(619,103365704155281),(627,120960977551507),(634,1026942225639678146),(639,1026940026280878283),(657,539802914745270832856896209035),(660,198094285153421644000561152017),(665,1139547611231731889),(668,1950117466483327023),(679,86441553765684210439553055),(686,9298226478424037605530),(695,3481969),(699,711647911263723535),(704,1026919682966642856),(708,1139536062735351976),(715,12550799533),(717,11812462737),(722,3383599),(732,1139547057851531384),(734,139104597393589),(738,1908937),(740,16645005523),(742,711649014735487006),(745,80273610948636),(746,1116972981198831736),(750,1053922586415644778),(752,927828394320977935),(753,123159194714208),(754,86441553689108172293513230),(762,14020088512500852416604),(764,139104932921525),(765,914332989542064274),(767,14295883911),(768,9335169527061367455956),(776,99517682008208),(777,725166407867940880),(786,16711876794),(790,3383659),(791,120407194820742),(794,927820693310414895),(804,8929260061855977717894),(809,16711884895),(810,1876088),(811,1661862350581784590),(820,16712106214),(822,1612355193965133894),(831,1891582220159402046),(832,139104060407995),(834,1135040709445189804),(856,16979976365),(901,138555177189608),(920,837749804301860922),(933,981864992377716826),(945,1134987379708313724),(962,1058469622188712090),(989,133605361385670),(990,1008901983707070513),(993,927843788423544859),(996,9298280542513172799656),(998,3383655),(1002,3449209),(1006,1693419988130259032),(1010,139104932790453),(1014,981883686357368922),(1018,837735507831504920),(1019,133605428519114),(1020,1117027414004408500),(1021,1089970077414260850),(1023,3547423),(1024,837768498281513018),(1025,1927611017178366014),(1030,846779545692659851),(1034,1712329),(1036,16913473778),(1038,1892568),(1040,15100797070),(1041,16712007833),(1042,810742502202261534),(1044,3121523),(1048,1139547611231543464),(1051,3416379),(1054,1008886590141939808),(1056,138550948823200),(1058,76472970819351584162988192),(1059,139102986281120),(1061,3481903),(1062,67705712620638843091812430),(1065,14765744323),(1066,1892562),(1068,16980418780),(1070,75264155693712196463329474),(1071,133602341011519),(1072,3547439),(1075,3416445),(1076,3514655),(1077,16712106137),(1080,16980418748),(1083,139104933011672),(1087,14698610835),(1088,102816082550923),(1089,195),(1091,1139544861848338604),(1093,8264857502583775559738),(1095,9298248997517256466510),(1097,138555109933185),(1098,16644833409),(1099,102266259619903),(1100,54408008319311827923263546),(1101,927837191353917486),(1102,990912328639307915),(1103,1117012564959494239),(1104,1612355194971807814),(1105,1117005967889727583),(1107,9799024774),(1108,927821796849270862),(1110,8929278060856559296542),(1111,8634085096041432768608),(1112,9298212957725321977899),(1113,16309330130),(1115,2040037),(1117,37783396492995787353686090),(1119,23879015334752606377689105),(1120,3449203),(1122,3383667),(1130,3088755),(1132,13651153631026862776402),(1140,981853444283801659),(1142,113810192195719),(1146,1139547611231781052),(1155,11745435808),(1158,990912328639144083),(1159,16443400378),(1161,76473708765686722736128212),(1164,128108541386920),(1168,139100771664026),(1170,8634067138824709456076),(1177,16711803081),(1178,1026944424193155276),(1179,309517654397566396361548759069),(1180,15101190345),(1183,114363102478471),(1185,1026944424662892738),(1186,14094557319),(1189,102265185853575),(1191,136903694622889),(1192,309517352092166872278503735313),(1193,118761350373583),(1195,123709555318944),(1197,120960977617043),(1198,1417376),(1199,102815948423322),(1200,16980025520),(1202,9335169527061367455961),(1209,15100797082),(1211,8929260061856380600488),(1212,16712106159),(1213,1139544861244612796),(1216,123709823754385),(1218,1103514962096283790),(1223,1630371791766306890),(1229,15503868111),(1233,11342708881),(1236,126455716888710),(1253,13577925168710481346668),(1255,16980074656),(1258,14094483545),(1259,16712106209),(1260,136904298954960),(1263,932332544376061998),(1268,136904701575337),(1277,123709555343519),(1279,1058469622188753101),(1286,1909596618668884030),(1306,14698610901),(1311,95668787216528),(1314,139104932790485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1313118 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2cc3fd85030035 0x1cc09b88990336 0xa1423e803312e6 0x540b080130956) (w 0x8fc0e980568037 0x102019c8010456 0x8ac26b4041807e 0x35409281c280ab)) (q (w 0x5ac41287fb00e2 0x15e059821d006e 0x15401f8041003d 0x225c019806f00ae) (w 0xf40b084b10036 0xec4e7828508fa 0x6e00980150956 0x11fa00fc73b0139))) (q (q (w 0xbb437983150556 0xce2f086f10d16 0xcc07282d30059 0x5ea019c5e1030e) (w 0xcc37e804501ca 0x7c03780b5007e 0xa1404185e1112e 0x12c4255803b139e)) (q (w 0x4c00d803d002a 0x49401a820a8067 0x5ac41287ed00e2 0x1540cd821d006e) (w 0x1bc05a80331346 0x6c2588083003e 0xec23e89cf050a 0x4c00a84ab007a)))) (q (q (q (w 0x12da00ac0150966 0x157200dc2c30582 0x6c0c982a90992 0x5c200dc43301de) (w 0x5c200fc213044e 0xa0200fc01f031e 0x841b84033902a 0x1d9201ac029071e)) (q (w 0xde1fa86f30806 0x252a01dc49106b5 0x25140f082c70916 0xc2201ec005068a) (w 0x9a401fc2b7090a 0x9f42ff84b501ee 0x216400480071272 0xcba020c02907ca))) (q (q (w 0x107c19e82790656 0xa44a1892506e2 0x252c1e040458012 0x114131860105c2) (w 0xa41f288590082 0x198a020c03d006a 0x11743ee84270562 0x1e543cc879d01b6)) (q (w 0xdd401489430f42 0x11418f803e808b 0xf401a8009000e 0x12d413e83710052) (w 0x1be4201876a807f 0xdc419e840c80af 0x24014894306de 0x1bec201876c80bb))))) (q (q (q (q (w 0x1dd431a803a80c7 0x30c201876f111e 0xf4c01483751302 0x226c03180351146) (w 0x15c02e83e302c6 0xf40148041007e 0xf0410783588077 0x98c300825505c2)) (q (w 0xa41f2885900ba 0xee01d803d006a 0xc7c15b801d0611 0xf401a8009008a) (w 0x9f41b880290076 0xee0b184b6806b 0xeec1844035806a 0x23b41b88121083a))) (q (q (w 0xa413e8945010a 0xd60b380350076 0xd144ff88b300b9 0xafc246403b8052) (w 0x5642208057032a 0x1744a58784807b 0x10cc0028029007a 0x15a01ec0350076)) (q (w 0xaa201fc05d095a 0x99416882110942 0xec15d80290f0a 0xd401e803f006a) (w 0xd4255848b02c6 0xdc419f840c806b 0x24014894306de 0x1dec20086fa8013)))) (q (q (q (w 0x7742c4853c8077 0x1e0c2008702807b 0x1a4c1698950807f 0x10043be87350daa) (w 0x51c01e803f0192 0x24fc17f82e103de 0x251401a800502be 0x974014810d063e)) (q (w 0xd2c0f084b50012 0xdc2ff8007128a 0x10043bc4009806a 0xd4004803d8df2) (w 0xd2c4a240098916 0xda020c0070bfe 0xd4256805d8916 0xf8c44e40098012))) (q (q (w 0xa444189350022 0xd140f188b30012 0x173420188a8806b 0x2401a838a80db) (w 0x100c3ba4035868a 0x10043a5406f8e06 0xb4c0fa40738b9a 0x1df438e87350d26)) (q (w 0x1004374407f8802 0x12b401b40858e3a 0x1cd2048c251011f 0x324200807f11d2) (w 0x2560428029028e 0x1bac17683f10381 0x21403f86f30dfa 0xa41d0853b042a)))))) (q (q (q (q (q (w 0x2544204097807a 0x135404b809d807e 0x18403b81e103ba 0xae41b58309096a) (w 0x24e4441833f04d2 0x78c039803d0052 0x107a03bc009006a 0x25204bc0290742)) (q (w 0x255c01f84b503c2 0x1dc04b833f04d2 0x220c0148939007a 0x1f344504077806a) (w 0x136c1ba87dd0cb6 0x227c2a3837304d6 0x1364014836f071e 0xd401d84ad00ee))) (q (q (w 0x3dc19f893480ef 0x24403b409f863e 0xd4441803d013e 0xd402e848b0052) (w 0x17625a8648806b 0xa41f288530021 0xadc49a40778012 0x1dc1a384e70716)) (q (w 0xa400483e510b2 0x1ec29c862680ef 0x1fc37e86eb05da 0x2140ef853b042a) (w 0xd4c25a81770146 0x24e41d080350a8e 0xa401e800f006e 0x1ee01d889f08ba)))) (q (q (q (w 0x24e400783411269 0xc7c4ec807a80ff 0x3c49c83a100fe 0x1dc01b803d00e6) (w 0x275203bc0090052 0x10f4288826b066a 0x1f3446287d50cda 0x151c2a1866b0ce2)) (q (w 0x229a03dc45d084e 0x22ec3d040918012 0x1e543ce87990f4a 0x1fe15282b700fe) (w 0x1fc27383e30089 0x21fc1c58375071e 0xa4048800f068e 0x11603b80350012))) (q (q (w 0x1fe3be84010df9 0x12d40ef81db0139 0x240398077006e 0x12b40364045808a) (w 0xd1c256838a80e7 0x23c022800900e6 0x3bc02e4045808a 0x2416080738782)) (q (w 0x1de01483e50016 0x129c0ab81ab0605 0xf94156833d0c02 0x25840ad408f8052) (w 0x24149815d0372 0xaf425183c101de 0x2164006808f0c02 0xe2c19e802907ca))))) (q (q (q (q (w 0xd402280770012 0x276401983708123 0xf9403b80910ca6 0x11401a80090052) (w 0xd400480728067 0x1ce02282c10016 0x14aa03bc07b0be9 0x150c06d87a100f6)) (q (w 0x1ee3d284910f3a 0x1e6403d838f087d 0xf8449c82690f2a 0xa403983c707c6) (w 0xcc022800d006a 0x1ee15e83bc80e7 0x109c048c4030ee1 0x18ec316898f115a))) (q (q (w 0x2762a18491097e 0x27e37e84030edd 0x10f2048c0910dfd 0xef446280a3866a) (w 0x27425f82a50c76 0x12442a1845d09ba 0xbf204ec091013e 0x27445180e9146a)) (q (w 0x18c014841f0616 0x23543ee409d80de 0xe3c45184dd087a 0xcd404e802906ea) (w 0xcc03780090716 0x18c04f80350122 0x137403b409d80e6 0x14ac414843c80ef)))) (q (q (q (w 0xdbc19a80790a86 0x341f189430922 0x228c02b8029008a 0x24404e83c700ee) (w 0xcc037809f006a 0xa4a019c07300c6 0xf9401c83bd095e 0xb0c01a80090052)) (q (w 0x192201cc0450066 0x114257800b0036 0x2401980350072 0x24044805c8037) (w 0xdc022800b006a 0x129417440338036 0x124025804312be 0x83c43380a08073))) (q (q (w 0x228411d861f042a 0xe4184826b1352 0xae425a8423012a 0x150c1c3894301ee) (w 0xd400480290a8e 0xdc01d8045001a 0xfc44f807f007a 0xdb201cc01b0066)) (q (w 0x49c18084dd0146 0xa419384b5010a 0x18ec3ff88c5006e 0x107c18584bf0c8e) (w 0x124422e80290a86 0xec44f80350072 0x6c03f8033007e 0x1dfc20086fe8073))))))) (q (q (q (q (q (q (w 0xfc1e380768087 0xec44f80330072 0x6c03f80350086 0x291407b80968067) (w 0x254c4ec40398052 0xe417e836706be 0x34019838f13ae 0xdc49c803d008a)) (q (w 0x12b401a801b0052 0xdb200dc01b006e 0x25ea019c24f0496 0x25940ab81ab0ff2) (w 0x122c00d403587ca 0xe631789728037 0xee15e80ef0781 0x1b201ec4b10035))) (q (q (w 0xefc1de805103c6 0xfe01e8009068a 0x12cc01a81770115 0xf402b841f0036) (w 0xa4211803f028e 0x18d40d48732806b 0x30c20187c30da6 0xfe03785e1013e)) (q (w 0xec03683471219 0x51c01a803e8087 0x6c259889b0956 0x107c4a180430846) (w 0xf402b802910a6 0x231446c40358012 0x24419a85f50cd6 0x9a413b87bb06da)))) (q (q (q (w 0x6c2a384190066 0xf8c1e3809f00ae 0xa41f2806f07c2 0x3c0364045807a) (w 0x100c375400f801a 0x1ec492404b8e66 0x12ac022842480bb 0x3c1f189430036)) (q (w 0xf402b80290012 0xe401e88a3006a 0x217201ac0090052 0x276401983e307c2) (w 0xa401a838f087e 0xed401b40338036 0xdc041803d0066 0x1a2a019c03d0066))) (q (q (w 0x130a01ac6910806 0xd42f081c50cae 0x174248833d0656 0x1b4255889b013e) (w 0x150c20e887f0966 0xc2c00d80290a96 0x3c01b80570066 0xfa01cc06f0012)) (q (w 0xe1c4a1832b0086 0x12cc21084ab1136 0x15c019801b0052 0xe4004800f006e) (w 0x123c29089128073 0x150c26284c308b6 0xcac01a81c50616 0x21fc036805d067a))))) (q (q (q (q (w 0xcc02b84ab083a 0x12cc44d8009001e 0x6c01b80390052 0x23c4f4801e807f) (w 0x604025803b01de 0x71401f864710c2 0xcf419580350bc2 0x107443f806d00ba)) (q (w 0x2400780570066 0x12cc44d84ab013e 0x6c01b80390052 0x250c1728964803f) (w 0xe400f8421071e 0x3c02b80330052 0x250c43f401f8012 0xef402882dd00da))) (q (q (w 0xa400f8345077e 0x3c01b80570066 0x12ac04f401f8012 0x228c44d81c504ae) (w 0xa4407484b30122 0x1bc1958269006a 0xf1c1f283e307c2 0x15c01b800f003e)) (q (w 0xc2c00d80090052 0x26245803d0066 0x1752007c2030a3d 0x1a4351401b8102) (w 0xa64498014803f 0xa200ac0090029 0x253c12040298012 0xd62aa87b88067)))) (q (q (q (w 0xde3bb854f0de9 0x1ec201cc5550ee5 0x1554380403b8aaa 0xfe2aa86a0807b) (w 0x52021c3f102dd 0x154401a4045912a 0x4e0048013006b 0x12e2ac85510f21)) (q (w 0x1e2c34a824d0de9 0x452028c7770dae 0x2433f40578012 0x18e004880280bb) (w 0x24da036c0091419 0x24000406f8012 0x1ce004847e8003 0xb5a03bc0090509))) (q (q (w 0x2424140798012 0xb6004802c80f7 0xe32001c0090005 0x62420f400983ba) (w 0x2061c7862480ff 0x1ce155818700e5 0x3dc4eb835f12a5 0x20e1c7875d0f3a)) (q (w 0x1d743ce83a1001d 0x20c1c789d91266 0x12cc000400f8962 0x1ca2042c1c50107) (w 0x2262a484b30366 0x14742d2845b07cd 0x23404282490112 0x17a044c5490a82)))))) (q (q (q (q (q (w 0x1c4044869f028e 0x3c3b884b30e52 0x6943fd405f8dfe 0x51c4d1823d0482) (w 0x22e03883228113 0x116c047c38f0a41 0x1a7c0ce80850116 0x12cc394805f0112)) (q (w 0x1dc437f85490a82 0x574239405f801e 0x3d4290807f01d2 0x674045407f871e) (w 0x8f411d8147037e 0x1dc437f85490a82 0x148403f872908b6 0x21602f838f001e))) (q (q (w 0x7ec044812f0d3d 0x1fc3948071010a 0x1504290851f08b6 0x3c3b886ff0a92) (w 0xa02007c05f071e 0x275c1af80f70042 0xdc43ae879d102a 0xe3c4fd838f06de)) (q (w 0x124029405f801e 0x1d7409f89731042 0x150400a805f001e 0x14e35887fa801f) (w 0x40b284bb03ee 0x3c3c685410006 0xc041405f8a92 0x1524007878d0a82)))) (q (q (q (w 0x7dc029809880ff 0x1fc1c984730a3a 0x1e342a080030002 0x17a029c549001e) (w 0x1504001800102ba 0x147c2a4800f0f1a 0x1fe0fd80f480bf 0x402f815d00a5)) (q (w 0x3c3c685410006 0x150400a400f8a92 0x1714239400f801e 0x17e06a805680a7) (w 0xc2041c3471335 0x126410c4031853e 0xa0c15440858216 0x58c0ef80108113))) (q (q (w 0xc2425681548023 0xb12048c41b0117 0x111c37a409585be 0x11a04bc6950f16) (w 0x172003c00b000e 0x1dd2005c4cd1182 0x89c1ca40478aa2 0x1bcc05786fc80bb)) (q (w 0x1b1c37886eb0dea 0x55c27c88868133 0xef42fd83be813b 0x127c0278338813f) (w 0x141c007404f8316 0x286033802c801f 0x26a051c1931019 0x7aa055c0c71232))))) (q (q (q (q (w 0xa1c239825f053a 0x1e22057c1d903c2 0xfb402e40b1915e 0x2260c9808880bb) (w 0x2d60f081430975 0xc39b80790f15 0x25e04b877680f3 0x3ac29e83ef0115)) (q (w 0x4840d389a90042 0x77c27b808701c2 0x12c411d84ad0056 0x1c542a28015044a) (w 0x8638d84050046 0x8c38a80e30515 0x1c540ef89de810f 0x8438f80870046))) (q (q (w 0x4fc00b40218e36 0x1c542a28015004e 0x8601780210046 0x12411e820f0e61) (w 0x2a40118119003a 0x3ac0f080408093 0x20843b387371116 0x2132020c0230092)) (q (w 0x25cc00e873703be 0xc01180410242 0x8601780210a8a 0x440104041896a) (w 0x8c02087330e92 0x1ccc010802f1102 0x5c2008c0230082 0x12d43b5817302ba)))) (q (q (q (w 0xbe2a280148043 0x22c17180e90665 0x26a41658681003a 0xb6c0ba822f034e) (w 0x5c21680e10962 0x7404840418e46 0x1f244d482cb0d02 0x54401384b112be)) (q (w 0x165c09685810b2e 0x38405a404982a2 0x76402081470092 0x1c8c017802710be) (w 0x42c11980210e36 0xda444b402f8022 0x8c008810b005e 0xbe23480148023))) (q (q (w 0x106120859b0749 0xe32024c7bd012d 0x20400a4087834a 0x9040ba8a3e8103) (w 0x81410d87908123 0x169c00788370566 0x1e240c381af00f6 0x1ef436b84b10bc6)) (q (w 0xc0408737002a 0x4ec03e407b8002 0x7cc043407b80f6 0x142411e82411346) (w 0x5d40e9838c80fb 0x25dc2568092810f 0x41c6822b0962 0x12b400780788127)))))))) (q (q (q (q (q (q (q (w 0x5e41168789014a 0x854049815102c2 0x1ec28480870476 0x40018081002a) (w 0x7dc258866880f3 0x79203cc01500f2 0x8ec3c486110106 0x1b410a8487001e)) (q (w 0x1ddc256878b08f6 0x21a402b823101a6 0x19c0d985ad1096 0x24434a87bd0246) (w 0x1cdc03d86f500f2 0xc00a88b70102 0x5ec02f40578002 0x4fc36986f10bc2))) (q (q (w 0xc3b387330246 0xbc00080570c6a 0xe3c01940798022 0x15c3b38079147e) (w 0x4401780010006 0x9402f4033802a 0x1b4c37887c30bc2 0x8ec091813f042a)) (q (w 0x9639980110482 0x87403cc1fb13ad 0x8f412089a3034a 0x15c3b38033028e) (w 0x5401780010006 0x1554059402f8022 0x268c23e80550067 0x15644a8035028e)))) (q (q (q (w 0xa7423984ab0139 0x12c0f985f90fca 0xbc02a807d028e 0x8ac0e9823a80af) (w 0x22dc02b815a80f7 0x1f40a3804b00f6 0x133202bc02f00aa 0xacc26d878d0162)) (q (w 0x16fc46084b10cd2 0x184c25680d502de 0x15643b387370dae 0x15c0ea823b042a) (w 0x1f40a3813b0096 0xbc2a0808d00aa 0x51402487f480af 0x428480590176))) (q (q (w 0x18423d40498246 0x4fc4c287370f16 0x12604880010092 0x12425680250ecd) (w 0x14d40f280a9077e 0xacc2908215121e 0x5e4000823b0cd2 0x440ae817502c2)) (q (w 0xbc2ac815300ae 0x5d4120402585de 0x412d80848093 0x96c0e280a080b3) (w 0x35425684b50002 0x48c09f86e30e02 0x15543a186a10092 0x440128039112a))))) (q (q (q (q (w 0x1b8a012c057005e 0x1b0c434812b00be 0x164033839b0b5a 0x1d0c3d086a10ec2) (w 0x12b444a80010aaa 0x6a024c4b5006a 0x1fe40f1882104ea 0x211c01583e50742)) (q (w 0x1d84059823f108a 0x11f42aa87a10b72 0x12b4024803d027e 0x4401c8035112a) (w 0x6e0128057005e 0x5dc258883112ed 0x1dbc25589768093 0xb4096818711ea))) (q (q (w 0x1bc43e185e10476 0x87431a813f0456 0x48c02487330ece 0x440008a3f02ee) (w 0x156400d802500ae 0x13e42de4049805e 0x12d402cc6b1043a 0x6c0128049095e)) (q (w 0xb425688b08037 0x1b9438180d500ce 0x28fc0e28123027e 0x1d1435184b50002) (w 0x154400d804b008e 0x440178057004a 0x540f480588037 0x12bc25a87670ab2)))) (q (q (q (w 0x2a012c01b044a 0x3c3c684db0162 0x12b40f087890056 0xc11d87670962) (w 0x94000801b044a 0x32c045400b8022 0x69c16d801d0d02 0x3840ba82cb02d2)) (q (w 0x21c43a787670962 0x156400d82250476 0x2e012800b112a 0x8ec0f08317015d) (w 0x7411180b4803b 0x1d9c01488b70962 0x12c00880010006 0x2d2008c01b0016))) (q (q (w 0xa445b801102e6 0x6a005c01b0016 0x12b413840118042 0x8940bb842d03c2) (w 0x5401c803500aa 0xa5a008c0110036 0x7e41bb401d88a6 0x1740d382db0a7a)) (q (w 0x206411280e1085a 0x6c008800b116e 0x17a005c01b03c2 0x8c03940118046) (w 0x860df80408037 0x222012c0e301cd 0x1c400040298146 0x541f280348057)))))) (q (q (q (q (q (w 0x3cc138402d808a 0x8940ec842d03c2 0x132017c0450026 0xbac017815302c2) (w 0xd1402281470016 0xbc085802d013e 0x2b401cc045028e 0xe6016803912b6)) (q (w 0x106056802d12b5 0x15542dc85c912f5 0xe40098045002a 0x51c017802d013e) (w 0xbe0858041008a 0x15401989070121 0x4c00a884708fa 0xbc01e402d805a))) (q (q (w 0x11400a802d027e 0x4fc01e8014805b 0x10c3a1402f808a 0x4c09f8215044a) (w 0x1b8c2f2858d106e 0x15140168781008a 0xe62aa8123005e 0x15140e781b30001)) (q (w 0x1604027403d837e 0x1140a3817703ae 0x8ec01e84af0026 0x17942c7884b0f42) (w 0x35c09188bf054a 0x2c2a2824d0076 0x51c350802d0f02 0x1142aa86e3005e)))) (q (q (q (w 0x52009c0150072 0xbc0098069007e 0x4e022800b028e 0x4c48380550121) (w 0x2574019402d802a 0x5401a847d005a 0x6fc0d940138026 0x8ac358823b0002)) (q (w 0x6e40eb40158a8a 0x1192016c42d02ea 0x574000402f851a 0xd61cc80128067) (w 0x7201cc47d02ea 0x14841b8801d852a 0x2340a4803b871e 0xec009403d8026))) (q (q (w 0x7540ec84648077 0x12c34a842d00f6 0xf62ac803d0076 0xe5c0ba881d00a5) (w 0xe8c025842d1046 0x23d4012403f8026 0x89401681a705b6 0x4fc09d804b085a)) (q (w 0x96009803f007a 0x23d40268167014d 0xbac0ab86b1034e 0xba016c0130016) (w 0x5d401681d702ca 0xb6009813b046e 0x57415980070c91 0x8ac1c6816102be))))) (q (q (q (q (w 0x4ec016823b12c2 0x4c284800b05d6 0x8ec10a816e800f 0xba016c5590e6e) (w 0x522017c01302ea 0x604435871f03a2 0x12ac01a878b09f2 0x1cdc009802f02c2)) (q (w 0xb400a81bf000e 0x16342c788371096 0x1c37a801101aa 0x48c2ac804b0e6e) (w 0x11444bb4015804a 0x21dc0be80350d62 0x4c1c785210fca 0x54017c025005b))) (q (q (w 0xd40bc808e807b 0x8ec4b0822b007f 0xf600a8013007a 0x14a4135890f06d9) (w 0xe3c06a83150a3e 0xf438186a30e8a 0x9400a813f028e 0x1514009800b0246)) (q (w 0x1e442040158aa2 0x4c11e80270f22 0x96120895d0072 0x562a88559002a) (w 0x962a885590049 0x1ac2bb813f0d29 0x2c358807b0002 0x51c2f080328003)))) (q (q (q (w 0xce00582eb027e 0x1bd4038815d0e3d 0x15140058033000e 0x2640e8802a8067) (w 0x12ac1ab800700a2 0x195400582eb0e9e 0x258427c81230a12 0x17e414e828d0452)) (q (w 0x401980350fca 0x258401680130a8a 0x15140008033006a 0x51c00f8702800f) (w 0x1c00fc791027e 0x15442ac800b004a 0x10b400080b8800f 0x540038027003e))) (q (q (w 0x195400585590aa2 0x1e2a280130a12 0x56358815d0069 0x4c27c897902ed) (w 0x7c01f8012803f 0x51c2a880070dca 0xbc11d401f804a 0x1c372801f0456)) (q (w 0x156436b8551004a 0x6400a4007800e 0x8ec11080348033 0x1ac44bb401f8b2e) (w 0x14cc0ba828d006a 0x1ef422640258026 0x1c400840278d2a 0x9c046813b0c26))))))) (q (q (q (q (q (w 0x1b4031884b10d2 0x1cdc3c48023001e 0x1dc00182b30dae 0xec1208123000e) (w 0x8ec115803502c2 0x2c009842d12c2 0x272a007c961002a 0xdc2c7856f048a)) (q (w 0x11ac091813b06ae 0x17e423e822902ee 0x4c284865509f2 0x1d3c005800f004a) (w 0x6403b80030e6e 0x8d2008c03b000e 0x116c290853d07d2 0x400d83230eee))) (q (q (w 0x69c3c5823d00ca 0xd4255822b00f6 0x1d3c39b80230022 0x9400c80770006) (w 0x195400582eb02ea 0xec00380130a12 0x2152000c00f037e 0xd40d3868103f2)) (q (w 0x7642c081e11242 0x3c0ba85090caa 0x252008c0010026 0x12dc15480290772) (w 0x7840d386810022 0x7642c080351242 0x411281750372 0x195400582eb001e)))) (q (q (q (w 0xdca000c0130a12 0x54413382cb09aa 0x4c334800102ae 0x142400484ba801f) (w 0x8ea004c0010026 0x54c0ba82670d0a 0x4009800f0012 0x1c2c00e83728013)) (q (w 0x4c056800103c6 0xc0048167107a 0x401d8007002e 0xc44248806e8013) (w 0x1d8c2ee87310ba6 0x210409181e3107a 0x2c0ee803502e6 0xec0b1815d0002))) (q (q (w 0x1fc334400f8012 0x24259800f04ce 0x2425780130002 0xe2c48786688013) (w 0x14009800b05d6 0x784133400f8012 0x3c33480010492 0x76401a40118026)) (q (w 0x3c008817302ba 0x5a40a880b4801f 0x1400085090caa 0x7a008c0130012) (w 0x3c008815d03a2 0x13fc3fb85228023 0x1484018809b09ea 0x13c40dd805b0156))))) (q (q (q (w 0x5740fd8267006a 0x428486550cd2 0x1d4008800d000a 0x5042cd823b0012) (w 0x3c00981d10482 0x14000801105e6 0x2625580058012 0x3610d883705f1)) (q (w 0x6d401080710de9 0x61c00685a7035e 0x8c36b80090f16 0xc3c8800b0e6e) (w 0x1c0028165002e 0x2062001c0010076 0xc00981e10002 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h56 h61 h75 h78 h91 h92 h96 h107 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u89 := (R (R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95) u123 123)
  have u81 := (R u83 (R u82 (R u65 Z859 65) 82) 83)
  have u19 := (R u83 Z917 83)
  have u25 := (R u89 Z1235 89)
  have good : Claims4 f s1313118 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1447,(R u63 Z2398 63),Z3737⟩,⟨Z341,Z1795,(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨Z692,(R u119 Z1990 119),Z3017,Z3979⟩,⟨Z1023,Z2242,Z3408,Z4131⟩⟩,⟨⟨(R u83 (R u65 Z130 65) 83),(R u96 Z1527 96),(R (R Z2484 u111 111) u128 128),Z3787⟩,⟨(R u1 Z417 1),(R u98 Z1841 98),Z2789,Z3916⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z2041,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4026⟩,⟨(R u18 Z1095 18),Z2267,Z3521,Z4150⟩⟩,⟨⟨(R u1 Z213 1),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨Z575,Z1893,(R u56 (R Z2881 u55 55) 56),Z3937⟩,⟨(R u96 Z820 96),(R u107 Z2094 107),(R u63 Z3233 63),Z4062⟩,⟨(R u56 Z1186 56),(R (R Z2326 u111 111) u125 125),Z3594,(R u56 Z1186 56)⟩⟩,⟨⟨Z300,(R u98 Z1737 98),(R u56 Z2654 56),Z3861⟩,⟨Z643,(R u98 Z1937 98),Z2969,(R Z3958 u78 78)⟩,⟨(R u91 (R u83 Z952 83) 91),(R u98 Z2152 98),Z3321,Z4100⟩,⟨(R u91 (R u89 Z1274 89) 91),Z2356,Z3661,(R u91 (R u89 Z1274 89) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1471 u61 61),Z2446,Z3758⟩,⟨Z349,(R u34 Z1810 34),(R u119 Z2730 119),(R Z3896 u78 78)⟩,⟨Z697,(R Z2006 u111 111),Z3071,Z3993⟩,⟨Z1039,(R u107 Z2252 107),Z3458,Z4135⟩⟩,⟨⟨Z174,(R u96 Z1539 96),Z2511,Z3794⟩,⟨(R u89 (R u65 Z449 65) 89),Z1855,(R Z2805 u120 120),Z3920⟩,⟨Z781,Z2052,Z3195,Z4031⟩,⟨(R u82 Z1119 82),Z2276,Z3539,Z4155⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u19 19) u55 55),Z3833⟩,⟨Z591,Z1903,Z2914,(R Z3941 u78 78)⟩,⟨(R Z825 u78 78),(R u107 Z2106 107),(R u63 Z3243 63),Z4080⟩,⟨(R u56 Z1201 56),Z2332,Z3611,(R u56 Z1201 56)⟩⟩,⟨⟨Z309,(R u98 (R Z1745 u66 66) 98),Z2671,Z3868⟩,⟨Z659,Z1955,Z2978,Z3963⟩,⟨(R u83 (R Z966 u81 81) 83),(R u98 Z2163 98),Z3328,Z4106⟩,⟨(R u18 Z1299 18),Z2363,Z3682,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u89 Z1490 89),Z2458,Z3762⟩,⟨Z377,(R u98 Z1826 98),(R u56 Z2755 56),Z3906⟩,⟨Z746,(R u56 Z2019 56),Z3092,Z4011⟩,⟨Z1058,(R u107 Z2256 107),Z3465,Z4140⟩⟩,⟨⟨(R Z191 u66 66),(R u63 Z1569 63),(R Z2537 u81 81),Z3805⟩,⟨Z471,Z1874,(R u127 (R u119 Z2849 119) 127),Z3927⟩,⟨Z788,(R Z2062 u120 120),(R Z3201 u61 61),Z4052⟩,⟨(R Z1153 u55 55),(R Z2300 u61 61),Z3546,Z4160⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R u65 Z1695 65) 98),(R u119 (R u83 Z2627 83) 119),Z3840⟩,⟨(R (R Z616 u75 75) u92 92),(R u34 Z1911 34),(R (R Z2938 u25 25) u61 61),(R Z3948 u78 78)⟩,⟨(R u82 Z906 82),(R u34 Z2128 34),(R u63 (R u56 Z3266 56) 63),Z4088⟩,⟨(R u96 Z1216 96),Z2339,Z3633,(R u96 Z1216 96)⟩⟩,⟨⟨Z320,(R Z1770 u43 43),(R Z2694 u120 120),Z3876⟩,⟨(R Z665 u78 78),Z1973,Z2994,Z3969⟩,⟨(R u18 Z985 18),(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3337,Z4111⟩,⟨(R Z1311 u25 25),(R Z2378 u78 78),Z3688,(R Z1311 u25 25)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z1507,Z2474,Z3773⟩,⟨Z399,(R u98 Z1836 98),(R u56 Z2768 56),Z3911⟩,⟨Z752,(R u56 Z2028 56),Z3111,Z4021⟩,⟨(R u18 Z1077 18),Z2261,Z3491,Z4144⟩⟩,⟨⟨(R u1 Z205 1),(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨Z517,Z1882,(R u56 Z2871 56),Z3932⟩,⟨(R u96 Z809 96),Z2083,(R (R Z3225 u125 125) u128 128),Z4057⟩,⟨(R u119 (R u83 Z1162 83) 119),Z2311,Z3570,Z4167⟩⟩,⟨⟨(R Z270 u2 2),(R u98 Z1731 98),(R u119 (R u83 Z2639 83) 119),Z3854⟩,⟨Z624,(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),(R Z3953 u78 78)⟩,⟨(R u82 Z912 82),Z2140,(R u63 (R u56 Z3272 56) 63),Z4094⟩,⟨(R u91 (R u89 Z1262 89) 91),Z2344,Z3644,(R u91 (R u89 Z1262 89) 91)⟩⟩,⟨⟨Z331,(R u107 Z1781 107),Z2706,Z3880⟩,⟨(R Z669 u78 78),(R Z1983 u55 55),Z3004,Z3974⟩,⟨(R u83 (R u82 Z1000 82) 83),Z2236,Z3380,Z4126⟩,⟨(R u82 Z1331 82),(R u63 Z2385 63),Z3708,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1450,(R u63 Z2402 63),Z3738⟩,⟨Z343,Z1799,(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨Z693,(R u119 Z1996 119),(R u63 Z3019 63),Z3980⟩,⟨Z1025,Z2243,Z3439,Z4132⟩⟩,⟨⟨Z146,(R u96 Z1528 96),(R (R Z2485 u111 111) u128 128),Z3789⟩,⟨(R u1 Z424 1),Z1850,Z2799,Z3917⟩,⟨Z777,Z2042,(R (R Z3123 u92 92) u128 128),Z4027⟩,⟨(R u82 Z1103 82),Z2268,Z3524,Z4151⟩⟩,⟨⟨(R u65 Z221 65),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z585,Z1898,(R u56 (R Z2883 u55 55) 56),Z3938⟩,⟨Z821,Z2096,(R u63 Z3235 63),Z4063⟩,⟨(R u56 Z1189 56),(R Z2327 u125 125),Z3595,(R u56 Z1189 56)⟩⟩,⟨⟨Z304,(R u98 Z1739 98),Z2655,Z3862⟩,⟨Z656,(R u98 Z1942 98),Z2971,(R Z3959 u78 78)⟩,⟨(R u91 (R u83 Z960 83) 91),(R u98 Z2154 98),Z3323,Z4102⟩,⟨(R u91 (R u89 Z1277 89) 91),Z2357,Z3665,(R u91 (R u89 Z1277 89) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1473 u25 25) u61 61),Z2450,Z3759⟩,⟨Z352,(R u34 Z1813 34),(R u119 Z2738 119),Z3897⟩,⟨Z724,Z2011,Z3073,Z3999⟩,⟨Z1044,(R u107 Z2253 107),Z3460,Z4136⟩⟩,⟨⟨Z184,(R u96 Z1541 96),Z2512,Z3800⟩,⟨(R u65 Z450 65),Z1866,(R u127 (R u119 Z2843 119) 127),Z3922⟩,⟨Z782,Z2055,(R Z3198 u61 61),Z4032⟩,⟨(R u82 Z1120 82),Z2281,Z3540,Z4156⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1689 65) 98),(R (R Z2619 u19 19) u55 55),Z3835⟩,⟨(R (R Z612 u75 75) u92 92),Z1905,(R Z2933 u61 61),(R Z3943 u78 78)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2115,(R u63 Z3246 63),Z4084⟩,⟨(R Z1203 u32 32),Z2333,Z3613,(R Z1203 u32 32)⟩⟩,⟨⟨Z310,Z1746,Z2681,Z3873⟩,⟨Z660,Z1958,Z2989,Z3965⟩,⟨Z970,(R u107 Z2198 107),Z3331,Z4107⟩,⟨(R u18 Z1302 18),Z2367,Z3683,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1497 u95 95) u125 125),Z2459,Z3763⟩,⟨Z378,(R u98 Z1827 98),(R u56 Z2756 56),Z3908⟩,⟨Z747,Z2020,Z3093,Z4013⟩,⟨Z1069,(R u107 Z2257 107),Z3467,Z4141⟩⟩,⟨⟨Z194,(R u63 Z1573 63),(R Z2538 u81 81),Z3806⟩,⟨Z472,Z1875,(R u127 (R u119 Z2850 119) 127),Z3928⟩,⟨Z790,(R Z2063 u120 120),Z3220,Z4053⟩,⟨(R (R Z1154 u19 19) u55 55),(R Z2302 u61 61),Z3547,Z4161⟩⟩,⟨⟨Z244,(R u34 Z1719 34),(R u83 Z2630 83),Z3841⟩,⟨Z618,(R u34 Z1912 34),(R u89 Z2947 89),(R Z3949 u78 78)⟩,⟨(R u82 Z907 82),(R u34 Z2131 34),(R u63 Z3267 63),Z4091⟩,⟨(R u96 Z1222 96),Z2341,Z3635,(R u96 Z1222 96)⟩⟩,⟨⟨Z328,(R u107 Z1777 107),(R Z2696 u120 120),Z3877⟩,⟨(R Z666 u78 78),Z1976,Z2995,Z3971⟩,⟨(R u18 Z986 18),(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3339,Z4112⟩,⟨(R u89 (R u82 Z1319 82) 89),(R Z2379 u78 78),Z3697,(R u89 (R u82 Z1319 82) 89)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1510,Z2476,Z3774⟩,⟨Z402,(R u98 Z1837 98),Z2778,Z3912⟩,⟨(R (R Z772 u75 75) u111 111),(R u56 Z2030 56),(R (R Z3118 u123 123) u128 128),Z4022⟩,⟨(R u18 Z1087 18),Z2262,Z3493,Z4147⟩⟩,⟨⟨(R u1 Z207 1),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨Z565,Z1886,(R u56 Z2872 56),Z3933⟩,⟨(R u96 Z811 96),(R Z2088 u43 43),(R (R Z3226 u125 125) u128 128),Z4058⟩,⟨(R u119 (R u83 Z1168 83) 119),Z2320,Z3589,(R u119 (R u83 Z1168 83) 119)⟩⟩,⟨⟨Z276,(R u98 Z1732 98),Z2647,Z3858⟩,⟨Z626,(R u34 Z1924 34),Z2965,(R Z3954 u78 78)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z2145 98),Z3317,Z4097⟩,⟨(R u91 (R u89 Z1264 89) 91),Z2345,Z3651,(R u91 (R u89 Z1264 89) 91)⟩⟩,⟨⟨Z333,(R u107 Z1789 107),Z2707,Z3881⟩,⟨Z679,(R Z1984 u55 55),Z3013,Z3975⟩,⟨(R u82 Z1008 82),Z2239,Z3392,Z4127⟩,⟨(R u82 Z1332 82),(R u63 Z2390 63),Z3726,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1469 u25 25) u61 61),Z2435,Z3739⟩,⟨Z344,(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨Z694,Z1997,(R u63 Z3023 63),Z3981⟩,⟨Z1032,(R Z2245 u43 43),Z3445,Z4133⟩⟩,⟨⟨Z159,(R u96 Z1530 96),(R (R Z2486 u111 111) u128 128),Z3791⟩,⟨(R Z429 u25 25),Z1852,(R Z2801 u120 120),(R Z3918 u78 78)⟩,⟨Z778,Z2044,Z3177,Z4028⟩,⟨(R u82 Z1113 82),Z2269,Z3536,Z4152⟩⟩,⟨⟨(R u65 Z225 65),(R u34 (R u1 Z1666 1) 34),Z2594,Z3831⟩,⟨Z587,Z1900,(R u56 (R Z2884 u55 55) 56),Z3939⟩,⟨(R u96 Z822 96),(R u107 Z2102 107),(R u63 Z3236 63),Z4064⟩,⟨(R u56 Z1192 56),(R (R Z2328 u111 111) u125 125),Z3596,(R u56 Z1192 56)⟩⟩,⟨⟨Z307,(R u98 Z1740 98),(R u56 Z2664 56),Z3864⟩,⟨Z657,(R u98 Z1943 98),Z2972,(R Z3960 u78 78)⟩,⟨(R u91 (R u83 Z961 83) 91),(R u98 Z2157 98),Z3325,Z4104⟩,⟨(R u89 (R Z1286 u81 81) 89),Z2358,Z3670,(R u89 (R Z1286 u81 81) 89)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u89 Z1478 89),Z2453,Z3760⟩,⟨Z353,(R u34 Z1815 34),(R Z2751 u125 125),Z3900⟩,⟨Z727,(R u56 Z2017 56),Z3085,Z4005⟩,⟨Z1048,(R u107 Z2254 107),Z3462,Z4138⟩⟩,⟨⟨Z185,(R Z1551 u78 78),Z2513,Z3801⟩,⟨(R u89 (R u65 Z452 65) 89),Z1867,(R u127 (R u119 Z2846 119) 127),Z3924⟩,⟨Z784,(R Z2058 u120 120),(R Z3199 u61 61),Z4033⟩,⟨Z1129,(R Z2297 u61 61),Z3542,Z4157⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R u65 Z1692 65) 98),(R (R Z2620 u19 19) u55 55),Z3837⟩,⟨(R (R Z614 u75 75) u92 92),(R u34 Z1906 34),(R (R Z2934 u25 25) u61 61),(R Z3945 u78 78)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2119 34),(R u63 (R (R Z3247 u55 55) u61 61) 63),Z4085⟩,⟨(R u96 Z1210 96),Z2336,Z3620,(R u96 Z1210 96)⟩⟩,⟨⟨Z314,Z1752,Z2682,Z3874⟩,⟨Z663,Z1962,Z2990,Z3967⟩,⟨(R u18 Z981 18),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3333,Z4108⟩,⟨(R u18 Z1303 18),Z2369,Z3684,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1500,Z2460,Z3764⟩,⟨Z379,(R u98 Z1828 98),(R u56 Z2757 56),Z3909⟩,⟨Z748,(R u56 Z2021 56),Z3094,Z4018⟩,⟨(R Z1070 u81 81),(R u107 Z2258 107),Z3488,Z4142⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1574 u27 27) u32 32),(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨(R (R Z510 u66 66) u78 78),Z1877,(R u127 (R u119 Z2852 119) 127),Z3930⟩,⟨Z792,Z2064,Z3222,Z4055⟩,⟨(R (R Z1155 u19 19) u55 55),Z2307,Z3551,Z4165⟩⟩,⟨⟨Z249,(R u34 Z1720 34),(R u119 Z2632 119),Z3847⟩,⟨Z621,(R u34 Z1916 34),(R u89 Z2948 89),(R Z3951 u78 78)⟩,⟨(R u82 Z909 82),(R u34 Z2134 34),(R u63 (R u56 Z3269 56) 63),Z4092⟩,⟨(R u96 Z1225 96),Z2342,Z3639,(R u96 Z1225 96)⟩⟩,⟨⟨Z329,Z1779,(R Z2699 u120 120),Z3878⟩,⟨(R Z667 u78 78),(R Z1979 u55 55),Z2997,Z3972⟩,⟨(R u83 (R u82 Z997 82) 83),Z2223,Z3341,Z4113⟩,⟨(R u89 (R u82 Z1322 82) 89),(R Z2380 u78 78),Z3703,(R u89 (R u82 Z1322 82) 89)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z1519,Z2479,Z3784⟩,⟨Z406,(R u98 Z1839 98),Z2787,Z3913⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u56 Z2031 56),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4024⟩,⟨(R u18 Z1089 18),Z2265,Z3495,Z4148⟩⟩,⟨⟨(R u1 Z211 1),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨Z573,Z1887,(R u56 Z2875 56),Z3934⟩,⟨Z812,(R u107 Z2091 107),(R (R Z3227 u125 125) u128 128),Z4059⟩,⟨(R u119 (R u83 Z1174 83) 119),(R (R Z2323 u111 111) u125 125),Z3591,(R u119 (R u83 Z1174 83) 119)⟩⟩,⟨⟨Z277,(R u98 Z1735 98),(R u56 Z2652 56),Z3859⟩,⟨Z628,(R u98 Z1932 98),Z2966,(R Z3955 u78 78)⟩,⟨(R u91 (R u83 Z948 83) 91),(R u98 Z2148 98),Z3318,Z4098⟩,⟨(R u91 (R u89 Z1265 89) 91),Z2348,Z3652,(R u91 (R u89 Z1265 89) 91)⟩⟩,⟨⟨Z335,(R u107 Z1790 107),Z2719,Z3882⟩,⟨Z680,Z1985,Z3015,Z3976⟩,⟨(R u82 Z1009 82),Z2240,Z3397,Z4128⟩,⟨Z1410,(R u63 Z2392 63),Z3733,Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1470 u25 25) u61 61),Z2440,Z3756⟩,⟨Z346,(R u34 Z1803 34),(R u119 Z2727 119),Z3895⟩,⟨Z695,(R u119 Z2003 119),(R u63 Z3029 63),Z3985⟩,⟨Z1038,(R u107 Z2250 107),Z3456,Z4134⟩⟩,⟨⟨Z172,Z1535,Z2499,Z3792⟩,⟨(R u89 (R u65 Z440 65) 89),Z1854,(R Z2802 u120 120),Z3919⟩,⟨Z779,Z2046,Z3194,Z4029⟩,⟨(R u82 Z1115 82),Z2275,Z3538,Z4153⟩⟩,⟨⟨(R u65 Z227 65),(R u34 (R u1 Z1668 1) 34),(R Z2615 u55 55),Z3832⟩,⟨Z590,Z1901,Z2912,(R Z3940 u78 78)⟩,⟨(R u96 Z823 96),(R u107 Z2103 107),(R u63 Z3242 63),Z4079⟩,⟨(R u56 Z1198 56),Z2329,Z3608,(R u56 Z1198 56)⟩⟩,⟨⟨Z308,(R u98 Z1742 98),(R u56 Z2665 56),Z3866⟩,⟨Z658,(R u98 Z1948 98),Z2977,Z3961⟩,⟨(R u91 (R u83 Z963 83) 91),(R u98 Z2160 98),Z3327,Z4105⟩,⟨Z1288,Z2361,Z3680,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u89 Z1479 89),Z2456,Z3761⟩,⟨Z359,Z1824,Z2753,Z3902⟩,⟨Z735,Z2018,Z3086,Z4007⟩,⟨Z1057,(R u107 Z2255 107),Z3464,Z4139⟩⟩,⟨⟨(R Z190 u66 66),(R u63 Z1568 63),Z2525,Z3803⟩,⟨Z460,Z1868,(R u127 (R u119 Z2847 119) 127),Z3926⟩,⟨Z786,(R Z2060 u120 120),(R Z3200 u61 61),Z4051⟩,⟨(R (R Z1151 u19 19) u55 55),(R Z2299 u61 61),Z3543,Z4159⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1694 65) 98),(R u119 Z2626 119),Z3839⟩,⟨(R (R Z615 u75 75) u92 92),(R u34 Z1910 34),(R (R Z2935 u25 25) u61 61),(R Z3947 u78 78)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2122 34),(R u63 Z3265 63),Z4086⟩,⟨(R u96 Z1213 96),Z2338,Z3632,(R u96 Z1213 96)⟩⟩,⟨⟨Z317,Z1765,Z2693,Z3875⟩,⟨Z664,Z1969,Z2992,Z3968⟩,⟨(R u18 Z983 18),(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),Z3335,Z4109⟩,⟨(R u18 Z1306 18),(R Z2377 u78 78),Z3686,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1506,Z2461,Z3765⟩,⟨Z385,(R u98 Z1829 98),(R u56 Z2767 56),Z3910⟩,⟨Z749,(R u56 Z2025 56),Z3096,Z4020⟩,⟨Z1076,(R u107 Z2259 107),Z3489,Z4143⟩⟩,⟨⟨(R u1 Z200 1),(R u96 Z1646 96),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z513,Z1880,(R (R u119 Z2855 119) u120 120),Z3931⟩,⟨Z795,Z2070,(R (R Z3224 u125 125) u128 128),Z4056⟩,⟨(R u83 Z1161 83),Z2309,Z3569,Z4166⟩⟩,⟨⟨Z261,(R u34 (R Z1729 u2 2) 34),(R u119 (R u83 Z2633 83) 119),Z3848⟩,⟨Z622,(R u34 Z1918 34),(R u89 Z2958 89),(R Z3952 u78 78)⟩,⟨(R u82 Z910 82),(R u34 Z2137 34),(R u63 Z3270 63),Z4093⟩,⟨(R Z1231 u120 120),Z2343,Z3641,(R Z1231 u120 120)⟩⟩,⟨⟨Z330,(R u107 Z1780 107),Z2700,Z3879⟩,⟨(R Z668 u78 78),(R Z1982 u55 55),Z3003,Z3973⟩,⟨(R u83 (R u82 Z999 82) 83),Z2235,Z3375,Z4124⟩,⟨(R u89 (R u82 Z1323 82) 89),(R Z2381 u78 78),Z3706,(R u89 (R u82 Z1323 82) 89)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1520,(R (R Z2482 u111 111) u128 128),Z3786⟩,⟨(R u1 Z408 1),(R u98 Z1840 98),Z2788,Z3915⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z2039,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4025⟩,⟨(R u18 Z1094 18),Z2266,Z3496,Z4149⟩⟩,⟨⟨(R u1 Z212 1),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u98 (R u82 Z2583 82) 98),Z3828⟩,⟨Z574,Z1892,(R u56 (R Z2880 u55 55) 56),Z3935⟩,⟨(R u96 Z813 96),(R u107 Z2093 107),(R Z3229 u128 128),Z4060⟩,⟨Z1182,(R (R Z2325 u111 111) u125 125),Z3593,Z1182⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),(R u98 Z1736 98),(R u56 Z2653 56),Z3860⟩,⟨Z634,(R u98 Z1936 98),Z2968,(R Z3956 u78 78)⟩,⟨(R u91 (R u83 Z951 83) 91),(R u98 Z2151 98),Z3319,Z4099⟩,⟨(R u91 (R u89 Z1273 89) 91),Z2349,Z3656,(R u91 (R u89 Z1273 89) 91)⟩⟩,⟨⟨Z340,(R u107 Z1792 107),(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨Z691,(R u119 Z1987 119),Z3016,Z3978⟩,⟨(R u82 Z1012 82),Z2241,Z3399,Z4130⟩,⟨Z1414,(R u63 Z2396 63),Z3735,Z1414⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
