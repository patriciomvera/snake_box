import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2575931 : Store4 := (node (node (node (node (node (lf 155659) (lf 6862972516324592599178) (lf 50033618231379) (lf 3252619)) (node (lf 113811198713999) (lf 6863008549520194945170) (lf 136904298930377) (lf 14362001438)) (node (lf 972865490711134356) (lf 35737953509409) (lf 57181517430822) (lf 123158187999296)) (node (lf 123708011454617) (lf 129206509478091) (lf 136905641320661) (lf 1015909))) (node (node (lf 11208302727) (lf 15906349229) (lf 14564368533) (lf 9664413712)) (node (lf 7674566190327676371080) (lf 100617327796375) (lf 53332555702301) (lf 737315)) (node (lf 103914654638235) (lf 1728707) (lf 136904835915977) (lf 1597552)) (node (lf 1417379) (lf 14832771277) (lf 1024091) (lf 1417379))) (node (node (lf 900812294115631238) (lf 1450033) (lf 118211661586583) (lf 117657945423896)) (node (lf 86321931657363) (lf 66524816023577) (lf 53332488683552) (lf 123156980039726)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 68727060930667) (lf 123159664394326)) (node (lf 127005875314855) (lf 122609439695047) (lf 3260675) (lf 127005875314855))) (node (node (lf 112710479093899) (lf 864788446912544936) (lf 53332287234073) (lf 113260167282716)) (node (lf 118209782145159) (lf 35738221912093) (lf 133606435250403) (lf 13087752250)) (node (lf 35736342732817) (lf 7047094345) (lf 62129655578704) (lf 1015898)) (node (lf 11879653513) (lf 53331750395921) (lf 3227973) (lf 11879653513)))) (node (node (node (lf 1204359) (lf 3288703019) (lf 118211795902611) (lf 85771570872336)) (node (lf 927837190414786698) (lf 3825639445) (lf 8265118743802991411352) (lf 15435874334)) (node (lf 1269787) (lf 106115557105825) (lf 131407277777063) (lf 128655746220096)) (node (lf 1008911880453062800) (lf 927853687049044106) (lf 2039929) (lf 136354877866086))) (node (node (lf 13355835527) (lf 26391433527334) (lf 1761367) (lf 128652524994576)) (node (lf 7674638256168252833928) (lf 35737953558581) (lf 123709890863261) (lf 917539)) (node (lf 121506572230805) (lf 1646787) (lf 1117020815994978472) (lf 1015875)) (node (lf 1876137) (lf 15906480269) (lf 942139) (lf 1876137))) (node (node (lf 10403029131) (lf 62126769446959) (lf 972895731106496662) (lf 126454038577176)) (node (lf 954862087519248530) (lf 103916399648923) (lf 123710025212113) (lf 105565330604086)) (node (lf 18144022470673) (lf 127008023060679) (lf 130307900154029) (lf 128657222615126)) (node (lf 127005875298439) (lf 8191291231262545068174) (lf 3178785) (lf 127005875298439))) (node (node (lf 918828892453707914) (lf 864788446778294416) (lf 123709622509781) (lf 15369207836)) (node (lf 963870386017198214) (lf 106115557187765) (lf 827491) (lf 123157785346106)) (node (lf 53328528744465) (lf 15638012103) (lf 1990771) (lf 15033303136)) (node (lf 1400875) (lf 114912858316945) (lf 3162443) (lf 1400875)))) (node (node (node (lf 1335435) (lf 11879686315) (lf 6241820755) (lf 95667175669776)) (node (lf 2951695242168969052168) (lf 12685058197) (lf 414381199000682522) (lf 12214255651)) (node (lf 85772310036618) (lf 106115489988768) (lf 131407143297191) (lf 13826023502)) (node (lf 417827) (lf 6241787981) (lf 136905641238745) (lf 136355146301546))) (node (node (lf 7305658333200028598407) (lf 97318524510375) (lf 47834259308566) (lf 85772107743256)) (node (lf 12013707411) (lf 35737953558553) (lf 121510263619740) (lf 16643981347)) (node (lf 103914386137229) (lf 1745097) (lf 131407411962027) (lf 123159127523406)) (node (lf 1368103) (lf 43985767317574) (lf 8389500989) (lf 1368103))) (node (node (lf 11476787339) (lf 62126769446929) (lf 53332287348821) (lf 136349643374616)) (node (lf 47832447000599) (lf 103366643826842) (lf 123709890961569) (lf 123157516910646)) (node (lf 35736342749209) (lf 127008023044231) (lf 16040943823) (lf 15033172058)) (node (lf 1384489) (lf 8781650092016033906830) (lf 3260709) (lf 1384489))) (node (node (lf 43433863553039) (lf 133602945179827) (lf 136904298930391) (lf 136349911810076)) (node (lf 119307280507029) (lf 103916399599773) (lf 1876195) (lf 12483166266)) (node (lf 88521223381137) (lf 14027399305) (lf 134706483585203) (lf 15704342629)) (node (lf 129204361732267) (lf 123709085556881) (lf 3318163) (lf 129204361732267)))) (node (node (node (lf 873787397950750854) (lf 12685025453) (lf 16443416787) (lf 9664225296)) (node (lf 114908697043081) (lf 30790016974886) (lf 68725718605853) (lf 1597603)) (node (lf 1286173) (lf 680003) (lf 1071983720075411622) (lf 1597530)) (node (lf 1466531) (lf 14027432139) (lf 16712007896) (lf 136355683172466))) (node (node (lf 110511187370119) (lf 1071953480082866342) (lf 122610110881991) (lf 102264782405656)) (node (lf 14161207443) (lf 66524279136281) (lf 123160269340878) (lf 100067235512366)) (node (lf 6936696433977169445004) (lf 1876181) (lf 1071986469458493610) (lf 13825343566)) (node (lf 100617059377319) (lf 114912858300615) (lf 1958111) (lf 100617059377319))) (node (node (lf 13624500363) (lf 97318524493969) (lf 66526426882073) (lf 100066027552796)) (node (lf 100615582834823) (lf 35738222026781) (lf 1013431976446263456) (lf 12214730806)) (node (lf 53330676293663) (lf 8486466157489704943750) (lf 16040714415) (lf 15704342618)) (node (lf 7046897705) (lf 62128917192783) (lf 3277107) (lf 7046897705))) (node (node (lf 96216999387275) (lf 102816619585683) (lf 136903762043033) (lf 12482723870)) (node (lf 119307817394325) (lf 851282596235411612) (lf 1892455) (lf 13087801408)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 134156727763122) (lf 16241279077)) (node (lf 102816082649227) (lf 1008921229322190992) (lf 3309933) (lf 102816082649227))))) (node (node (node (node (lf 286739) (lf 8633859947400709554314) (lf 50033618214931) (lf 3187075)) (node (lf 113811198697611) (lf 8929043885775664726162) (lf 123709622395033) (lf 737310)) (node (lf 972861642219094152) (lf 35738154893344) (lf 56631426072614) (lf 12885729344)) (node (lf 123708011454609) (lf 113813212455051) (lf 136905641320629) (lf 1876092))) (node (node (lf 13355786375) (lf 15906218125) (lf 16443482325) (lf 123154966773776)) (node (lf 7674638247921714299016) (lf 12282380454) (lf 68725987057693) (lf 1335386)) (node (lf 121506840682651) (lf 1859779) (lf 136904835915945) (lf 16241942642)) (node (lf 1482915) (lf 15906513101) (lf 1024059) (lf 1482915))) (node (node (lf 900812294652502150) (lf 35737416622125) (lf 122609976533143) (lf 10201284632)) (node (lf 99516339658901) (lf 94300641405253634983526424) (lf 53332488618016) (lf 11677859886)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 68727060930637) (lf 14362124374)) (node (lf 127004935774343) (lf 113813078204559) (lf 3285391) (lf 127004935774343))) (node (node (lf 95118293082253) (lf 797232803100295312) (lf 66526963769369) (lf 117658213859356)) (node (lf 819738705199775878) (lf 68723839311917) (lf 8634112179769926238370) (lf 113262180548666)) (node (lf 53328528777233) (lf 5973286921) (lf 62129655578672) (lf 15369764960)) (node (lf 15637815465) (lf 53331750363153) (lf 3293509) (lf 15637815465)))) (node (node (node (lf 1335431) (lf 4094009387) (lf 133604958691475) (lf 9663922192)) (node (lf 927837190414786694) (lf 12685058227) (lf 6241869907) (lf 917534)) (node (lf 50029859676187) (lf 106115489988768) (lf 128108608413863) (lf 12885819456)) (node (lf 1008911880453030032) (lf 1053954476615417994) (lf 66528238960696) (lf 15436054630))) (node (node (lf 11208417415) (lf 26391433527310) (lf 48384350765126) (lf 9664593936)) (node (lf 5570224147) (lf 31339772813337) (lf 123160135106764) (lf 1335408)) (node (lf 121506572230797) (lf 1679555) (lf 1925227) (lf 1597564)) (node (lf 1482925) (lf 8707854109071898132620) (lf 876635) (lf 1482925))) (node (node (lf 11476770955) (lf 62125695688721) (lf 999917878962077846) (lf 128653061865496)) (node (lf 1237015) (lf 103916399583387) (lf 123710025179345) (lf 113261912113206)) (node (lf 35736342749213) (lf 118210990497927) (lf 130307833233580) (lf 14362214486)) (node (lf 6715398561535624495238) (lf 8781587041621250719886) (lf 3178789) (lf 6715398561535624495238))) (node (node (lf 1171471) (lf 1466419) (lf 136903762043093) (lf 126454307012636)) (node (lf 963870385950048390) (lf 106115557187757) (lf 860261) (lf 15369453626)) (node (lf 53330676293657) (lf 13490512009) (lf 7852679251) (lf 136354475212896)) (node (lf 90068884532266470469812234) (lf 123709085573321) (lf 3162451) (lf 90068884532266470469812234)))) (node (node (node (lf 1597579) (lf 12684992683) (lf 6241853525) (lf 100065222246416)) (node (lf 79724190736521) (lf 16443220149) (lf 1810525) (lf 12483584058)) (node (lf 102265051635858) (lf 12953452704) (lf 1071984270166999238) (lf 14362001475)) (node (lf 811043) (lf 7315529805) (lf 136905574121688) (lf 15704490090))) (node (node (lf 9740205152083657170950) (lf 97318524510351) (lf 122610110882003) (lf 10200793112)) (node (lf 14161191059) (lf 66524816023607) (lf 15101321431) (lf 16644333688)) (node (lf 121506572181645) (lf 1876169) (lf 131407411765419) (lf 15369617486)) (node (lf 30239724216359) (lf 43985767317518) (lf 8389369917) (lf 30239724216359))) (node (node (lf 13624270987) (lf 106114751783085) (lf 53332287348809) (lf 10201563160)) (node (lf 47832447049751) (lf 103366643761306) (lf 1013431976714764496) (lf 12214640694)) (node (lf 53328528793625) (lf 7896134315035445444742) (lf 16040943791) (lf 827482)) (node (lf 3825541159) (lf 1712209) (lf 3309861) (lf 3825541159))) (node (node (lf 43432789794827) (lf 102816485367955) (lf 123709622509721) (lf 10469998620)) (node (lf 88520954929289) (lf 106115557138589) (lf 1908965) (lf 133053390143546)) (node (lf 106113677893785) (lf 15638143177) (lf 133605898215603) (lf 15705350250)) (node (lf 102815948431499) (lf 123709085524113) (lf 3162467) (lf 102815948431499)))) (node (node (node (lf 4764803079) (lf 11879686285) (lf 14295916693) (lf 13087408144)) (node (lf 97317584773257) (lf 30790016974870) (lf 68725987057749) (lf 13825761358)) (node (lf 3394471143134332141588) (lf 811075) (lf 1908841) (lf 15033983072)) (node (lf 1859747) (lf 14832738507) (lf 136905574121688) (lf 16241361010))) (node (node (lf 92919001391241) (lf 1071953480082866318) (lf 122610110881943) (lf 105563317338136)) (node (lf 12013756563) (lf 35737953542169) (lf 1843297) (lf 105564793733166)) (node (lf 8117288054694580748428) (lf 1026937276964864194) (lf 1062978719843958954) (lf 136353267253326)) (node (lf 96218610196615) (lf 122609573945547) (lf 1949918) (lf 96218610196615))) (node (node (lf 7453250302387237781643) (lf 106114751783057) (lf 66526963769429) (lf 102265050841116)) (node (lf 118207768879239) (lf 68723839311931) (lf 1013430876934635680) (lf 136351656640566)) (node (lf 18143888220177) (lf 5436416071) (lf 1076488969238724782) (lf 917594)) (node (lf 11879653543) (lf 53331750412305) (lf 3211577) (lf 11879653543))) (node (node (lf 113809185431691) (lf 133603213631667) (lf 136904298930389) (lf 12885426206)) (node (lf 119307817394313) (lf 864795044384964764) (lf 57731273252903) (lf 113262583201856)) (node (lf 123708011454621) (lf 1663051) (lf 133605831098546) (lf 16242221170)) (node (lf 129205167055019) (lf 1008921229322158224) (lf 3342701) (lf 129205167055019))))) (node (node (node (node (lf 9518817198302440800262) (lf 8633913990596238000266) (lf 102158438020455122562727954) (lf 3219847)) (node (lf 113811198697607) (lf 7852171315) (lf 136904298930329) (lf 15033171998)) (node (lf 972865490711134344) (lf 35738154827808) (lf 128108608643271) (lf 15369502784)) (node (lf 1008894837687255184) (lf 129206375243915) (lf 1103514964915290292) (lf 128658296356966))) (node (node (lf 10134610055) (lf 1433647) (lf 14832803989) (lf 9664503824)) (node (lf 7674638256168252850316) (lf 12282380438) (lf 105181121517887267174711324) (lf 15033720928)) (node (lf 86322065875085) (lf 827465) (lf 136904835670185) (lf 16643981379)) (node (lf 1417385) (lf 14027432077) (lf 942187) (lf 1417385))) (node (node (lf 1138699) (lf 35737416622121) (lf 999917878962176198) (lf 123155503644696)) (node (lf 117108525703317) (lf 1531963) (lf 53332220182560) (lf 11677958190)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 110016382146554406048989228) (lf 15369683030)) (node (lf 127005875364007) (lf 122609439694991) (lf 3350935) (lf 127005875364007))) (node (node (lf 112710479126669) (lf 864788446912544912) (lf 103972048106303450790821912) (lf 10469720092)) (node (lf 963853893275631750) (lf 68723839311901) (lf 8929260084949279064226) (lf 117660227125306)) (node (lf 53330676293661) (lf 14027399367) (lf 62129655382064) (lf 126458870415456)) (node (lf 15637749897) (lf 62128917192721) (lf 3342661) (lf 15637749897)))) (node (node (node (lf 1597575) (lf 7315267629) (lf 133605092909203) (lf 9663963152)) (node (lf 927837190347636870) (lf 12148170901) (lf 6241869899) (lf 16643981342)) (node (lf 102814874558611) (lf 12953551024) (lf 131407143526567) (lf 136352327729216)) (node (lf 319523) (lf 1053955576127045770) (lf 66528238829624) (lf 15704391786))) (node (node (lf 13355901063) (lf 26391433494542) (lf 48384350765078) (lf 136349106503696)) (node (lf 10134659219) (lf 66524279136309) (lf 123160135106716) (lf 16241279011)) (node (lf 121508719730843) (lf 1745091) (lf 131407546245291) (lf 117661569302606)) (node (lf 1876149) (lf 1695823) (lf 876603) (lf 1876149))) (node (node (lf 13624254603) (lf 35737416605713) (lf 999917328870719638) (lf 10201464856)) (node (lf 30238650343447) (lf 102816351084699) (lf 123710025179297) (lf 117659958689846)) (node (lf 53328528793629) (lf 127008023109831) (lf 130307430383788) (lf 136353804124246)) (node (lf 8486285992611741450374) (lf 8781650092566125297806) (lf 3195173) (lf 8486285992611741450374))) (node (node (lf 25840603766799) (lf 92487031319405306755432466) (lf 119311441764505) (lf 10469900316)) (node (lf 1253401) (lf 106115557187741) (lf 893029) (lf 126456320278586)) (node (lf 53330676293649) (lf 14564335817) (lf 134706483716307) (lf 15033401440)) (node (lf 102816082665643) (lf 114912858284177) (lf 3277145) (lf 102816082665643)))) (node (node (node (lf 1335443) (lf 11611234445) (lf 14564368595) (lf 102264245534736)) (node (lf 97316511015049) (lf 16443154581) (lf 68725987057755) (lf 12885426211)) (node (lf 102265051635850) (lf 581699) (lf 1071984270166999206) (lf 14362894422)) (node (lf 1368227) (lf 5436448781) (lf 16712106216) (lf 16643981424))) (node (node (lf 84122371432583) (lf 131403384971431) (lf 119311441748167) (lf 10939990040)) (node (lf 10403111059) (lf 31339772715033) (lf 15101321423) (lf 1015843)) (node (lf 121508719730837) (lf 1745101) (lf 1071986469458690250) (lf 126457662455886)) (node (lf 30239724199943) (lf 43985767284750) (lf 68727329235005) (lf 30239724199943))) (node (node (lf 11476885643) (lf 97318524526737) (lf 66526963769431) (lf 10469228572)) (node (lf 100615582834835) (lf 102816283967642) (lf 1013431976714764448) (lf 126456051843126)) (node (lf 35736342749201) (lf 8486430125394151096454) (lf 16040911055) (lf 1876058)) (node (lf 3825606697) (lf 53331750412365) (lf 3326245) (lf 3825606697))) (node (node (lf 43432789794823) (lf 133603213615283) (lf 136903762043081) (lf 1335326)) (node (lf 119307817394327) (lf 106115557073053) (lf 1941733) (lf 136351925076026)) (node (lf 123705863938201) (lf 14564270217) (lf 134156727894226) (lf 917605)) (node (lf 129205167038635) (lf 1008921229322191048) (lf 3309923) (lf 129205167038635)))) (node (node (node (lf 9597689991) (lf 15906250925) (lf 14832836821) (lf 113259361976336)) (node (lf 114910844559497) (lf 30790016876566) (lf 53332555767837) (lf 14362001443)) (node (lf 3394471143134332141580) (lf 1630403) (lf 66528037642343) (lf 1876163)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 1024115) (lf 16644014200))) (node (node (lf 110511187435657) (lf 1071953480082833550) (lf 122609976631495) (lf 13087473688)) (node (lf 14161240211) (lf 66524816023605) (lf 53332555800657) (lf 117659421818926)) (node (lf 8117414157133615939732) (lf 1630279) (lf 1071985919098699946) (lf 13825441870)) (node (lf 127005338443943) (lf 122609573945543) (lf 3162371) (lf 127005338443943))) (node (node (lf 86321394720907) (lf 106114751766673) (lf 53332287332377) (lf 105563585773596)) (node (lf 118209782161559) (lf 35738221977629) (lf 1859683) (lf 12214829110)) (node (lf 35736342732825) (lf 5973286983) (lf 62129722499121) (lf 16241279066)) (node (lf 11342766217) (lf 62127843434513) (lf 3277117) (lf 11342766217))) (node (node (lf 96216999387271) (lf 133602945163411) (lf 123709622493337) (lf 1597470)) (node (lf 720660063086346376) (lf 1581121) (lf 57181517660230) (lf 117660629778496)) (node (lf 106113677861009) (lf 58829979639883) (lf 2007157) (lf 16643981413)) (node (lf 129204361715851) (lf 1008921229187940496) (lf 3285391) (lf 129204361715851))))) (node (node (node (node (lf 1138823) (lf 1417261) (lf 133605092925651) (lf 83572547584016)) (node (lf 927820697673220230) (lf 4094107701) (lf 136903761928345) (lf 1875998)) (node (lf 972865490711117960) (lf 35737886392352) (lf 128108608643239) (lf 126456722931776)) (node (lf 1008911880453062808) (lf 129206509461643) (lf 1117027413064843444) (lf 15435956326))) (node (node (lf 11208351879) (lf 26941189316623) (lf 16443416725) (lf 126453501706256)) (node (lf 7674638256168252850312) (lf 12282282134) (lf 123709890928797) (lf 15704809578)) (node (lf 103914386186389) (lf 11953940565911115726914) (lf 1049465172316979368) (lf 16644595832)) (node (lf 1482921) (lf 15906611405) (lf 942171) (lf 1482921))) (node (node (lf 5033517067) (lf 35737416622097) (lf 999917878962176150) (lf 15369175064)) (node (lf 954862087250813074) (lf 103916399648939) (lf 123710025212121) (lf 102266795671606)) (node (lf 18144022470681) (lf 127007486189767) (lf 110016824868412175078228012) (lf 126458199326806)) (node (lf 127005338427527) (lf 8781650092566125297862) (lf 3260681) (lf 127005338427527))) (node (node (lf 112711552966797) (lf 864788446912512144) (lf 103972048137830297449857048) (lf 123155772080156)) (node (lf 963870386017198226) (lf 95509714816837451367415836) (lf 8929278099347788546210) (lf 12482986042)) (node (lf 35736342700049) (lf 14564270279) (lf 62129386946608) (lf 128657893703776)) (node (lf 1044931881915957384) (lf 123709085573325) (lf 3227975) (lf 1044931881915957384)))) (node (node (node (lf 1204363) (lf 4094009357) (lf 963886882651390098) (lf 10939924496)) (node (lf 2951695242168969052172) (lf 16443154611) (lf 6107586635) (lf 1015838)) (node (lf 102814874558603) (lf 12953551008) (lf 127008828350631) (lf 12885917760)) (node (lf 352291) (lf 1679437) (lf 66527433523256) (lf 133056611369066))) (node (node (lf 13356032135) (lf 25841342136334) (lf 48384350666774) (lf 9664692240)) (node (lf 10403094675) (lf 35737953558569) (lf 123160135041180) (lf 16241680498)) (node (lf 121508719763613) (lf 1679561) (lf 130307900137643) (lf 13825163342)) (node (lf 1026919682631073954) (lf 44535523139655) (lf 745531) (lf 1026919682631073954))) (node (node (lf 10403045515) (lf 35737416572945) (lf 1777753) (lf 133051108442136)) (node (lf 47830836387863) (lf 103366643826858) (lf 123710025113761) (lf 12214550582)) (node (lf 18144022437905) (lf 127007486173319) (lf 16040943847) (lf 14362312790)) (node (lf 8486322021408760414342) (lf 8781650092566125265038) (lf 3227941) (lf 8486322021408760414342))) (node (node (lf 43432789811215) (lf 102816619602099) (lf 123709622509769) (lf 133051376877596)) (node (lf 84122774184073) (lf 103916399665309) (lf 958565) (lf 128655343566906)) (node (lf 87046201075363972785569808) (lf 15638077641) (lf 134706483716275) (lf 15436914790)) (node (lf 96218878664843) (lf 123709085573265) (lf 3244381) (lf 96218878664843)))) (node (node (node (lf 1597587) (lf 15906218155) (lf 14832804051) (lf 105562780467216)) (node (lf 97316510998665) (lf 1499191) (lf 53332555816989) (lf 12886237248)) (node (lf 102264984453258) (lf 614467) (lf 1071984270166769830) (lf 737347)) (node (lf 1400995) (lf 6241755149) (lf 16712106200) (lf 1015920))) (node (node (lf 92918464454791) (lf 792729753094504590) (lf 119311441748119) (lf 100065759117336)) (node (lf 12013723795) (lf 66524279136297) (lf 14967038159) (lf 1335420)) (node (lf 121508719730829) (lf 1876173) (lf 1071986469458690218) (lf 128656685744206)) (node (lf 56628540203047) (lf 43435675926542) (lf 563013732344234044) (lf 56628540203047))) (node (node (lf 13624369291) (lf 106114751783081) (lf 53332287348761) (lf 10940022812)) (node (lf 118207768879251) (lf 1548349) (lf 1013431976714698912) (lf 128655075131446)) (node (lf 53328528793617) (lf 8486466154191170060422) (lf 16040911023) (lf 15435874394)) (node (lf 3825541129) (lf 53331750412361) (lf 3244331) (lf 3825541129))) (node (node (lf 43433863667727) (lf 133602810945683) (lf 119311441666201) (lf 12214255646)) (node (lf 119307280507017) (lf 864795044787683500) (lf 2007269) (lf 12483264570)) (node (lf 106113677893777) (lf 15638012041) (lf 134156727894194) (lf 1876080)) (node (lf 129204227498123) (lf 941365585509941392) (lf 3342697) (lf 129204227498123)))) (node (node (node (lf 10134560903) (lf 12684992653) (lf 16443449557) (lf 117657408552976)) (node (lf 6493974569610265067656) (lf 30239925518358) (lf 68725987057741) (lf 14362632278)) (node (lf 88521223397525) (lf 1663171) (lf 108807751456828358694338600) (lf 15705071722)) (node (lf 1384611) (lf 13758980237) (lf 1024107) (lf 1384611))) (node (node (lf 110512261177481) (lf 1071952929991475342) (lf 122609976631447) (lf 113259898847256)) (node (lf 14161436819) (lf 66524816023593) (lf 53332488683600) (lf 11677679662)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 1941613) (lf 14362034262)) (node (lf 100616656707719) (lf 131405666967751) (lf 3227907) (lf 100616656707719))) (node (node (lf 95117487743115) (lf 106114751733905) (lf 66526963769417) (lf 13087506460)) (node (lf 118209782145171) (lf 68723839311925) (lf 106994141370980030466244642) (lf 105565599039546)) (node (lf 53328528777241) (lf 5973352521) (lf 62129454063665) (lf 16643981402)) (node (lf 15637749927) (lf 62128917192781) (lf 3178821) (lf 15637749927))) (node (node (lf 113809185431687) (lf 133603213598867) (lf 136903762026649) (lf 13825064990)) (node (lf 7969714099905612644488) (lf 35738222010417) (lf 57181517660198) (lf 12885639232)) (node (lf 123705863905425) (lf 99740291233316286277107722) (lf 112434528969722038816768052) (lf 16644874360)) (node (lf 129205167022219) (lf 1728595) (lf 3342709) (lf 129205167022219))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aea2a3c4ed0a8d 0x185a35dc24b04a2 0x184635d86110492 0x8aa35dc36d0675) (w 0x91c183479f80da 0x1e8e0db85028f43 0x1e543b484630c99 0x1e9e1f483cc8f4b)) (q (w 0x138428947a98102 0x1eb623b833a8f57 0xa623d7c1590989 0xc8c29a47b18566) (w 0x77c29447b3863e 0xf3c1cc86ba8f6b 0xfa41f6833a8d77 0x1ede0fd823e87db))) (q (q (w 0xb3a3dcc1b70451 0x92418347bb84f6 0x1d6c24b866c8f7b 0x1f0606d844a8f7f) (w 0x1f0e2d585ad0dcd 0x188a35dc6bb07a1 0x623e2c15902aa 0x10a3e3c19904fe)) (q (w 0x14742c747c98042 0x16ec288844a8f97 0x1f3623c85988a23 0x1f3e38a869f0031) (w 0x13dc3bf84850b35 0x168437b459b89e6 0x168438c47d18dce 0x1a8c00c47d38e56)))) (q (q (q (w 0x43408786a38e32 0x1cac00c47d58dce 0x1a5c00c47d78d6e 0x1c6c00c46978df2) (w 0x1a4c00c46a58d4a 0x17142f246938dc2 0xc42370c5d5064e 0x11b43d647d9843a)) (q (w 0x45400781128f5b 0x4561f3833a8227 0x1d323edc2530621 0x1f7637e86cd0566) (w 0x1b4436684550db5 0x1f860ef81ae8fbf 0x1b4438082b30ed5 0x176c30285cc8fc7))) (q (q (w 0x170c2ec45cd833a 0x6ba136c5d104da 0xc9a2e1c7450d3e 0x1adc0d745d98bbe) (w 0x17142ea45db8f06 0x13c11f45c5833a 0xc3410882ce8bab 0x160c3f0460585d6)) (q (w 0x6542cb859909ee 0xb4402a82ce8d3f 0x1f860fd82388d6f 0x1f9618e83210899) (w 0x14da3f3c1fb0a71 0x12d42dd47e989c2 0xa4c0f181ae8fd7 0x1fb610c85970b32))))) (q (q (q (q (w 0x1fb40ca81990545 0xc4c2c484850b36 0x3222cdc181061e 0x10961488425026a) (w 0xa8a3f6c31d06ad 0x16bc3ac47ef8516 0x1092377c7c30dde 0xc8c28c4425815a)) (q (w 0x173416147c3863a 0x7e42ea82d28587 0x1a6c00c45cd8b72 0xa3406445d58e22) (w 0x13c427b8574851b 0x11b420484468d37 0x7360ca81cc8813 0x1c46174826f059d))) (q (q (w 0x1fc627984f70b29 0x1fce06a82790549 0x199c3b684990ea1 0x84c11085388933) (w 0x13d41d1854c8feb 0xcc419a83fc8fef 0x1fee068829c8ff3 0x16323fec2e50605)) (q (w 0x14404f47ff88b2 0x6dc3ab48018096 0x9ac16748038d9e 0x201e16b81e9100b) (w 0x80a404c1e9045d 0x202e16882d50426 0xa722dec6030b79 0x6c4281480d819a)))) (q (q (q (w 0x2046123822c901f 0xf3a409c26b053d 0x84410243cf805a 0x205e0d8829c902b) (w 0x206615882b30ca1 0x163240dc2f90619 0x6dc117481d8572 0x66c27884e4903f)) (q (w 0x15402b853c89cb 0x144029853c9043 0x209615983069047 0x19ea14cc1b70531) (w 0x92c11548278566 0x20ae0db822c9053 0x8ea416c0cd0535 0x8ea417c2130432))) (q (q (w 0xb5c182483183b6 0x17ae30185ea9067 0x202a2f4c6030bd1 0x20d616a880b832e) (w 0xdae1b5836903cd 0x1b0e36182470c55 0x1b0a41bc2250492 0xae438646c38c22)) (q (w 0x20ee2a085649073 0x20f62aa834d07a1 0x111a41fc41d0675 0x6ac134484186ce) (w 0x11a4237833a9087 0x2116240833a88df 0x992423c4170675 0x1662132c267034a)))))) (q (q (q (q (q (w 0x15042b0426783c6 0x4561f581149093 0xfae3fb82210fb1 0x18d631e86350031) (w 0xefe26c83bf0889 0x69c0d582630625 0x142de85de8fb3 0x154c27145bd864e)) (q (w 0x67c00c484b8aae 0x213626e8576833f 0x213e26c83a109a9 0x8b2428c51d0acd) (w 0x9ec16a48538496 0x1b86370819c90ab 0x215e1898219061d 0x138a42cc1b7053d))) (q (q (w 0xfc19d44e389e2 0xd9c1a9403f8352 0x12b419a84ae90b7 0x12be1f284c4895b) (w 0x1f0242ec27b0549 0x108c2ba47c18f5a 0x218622b84c090bf 0x184a420c8410899)) (q (w 0x67235cc6b900da 0x153c3f4426d84da 0x218e13d857a8fd3 0xfda432c4e10ae9) (w 0xcc426984d502f2 0xf641d94867866a 0x21ae0b9830e90d3 0x16f620184010b79)))) (q (q (q (w 0x21b6241847d0675 0xb3a422c47b1089 0x1312437c28f0526 0x118c2c7487187b6) (w 0x115c21748738a3a 0x18c243bc0cf10eb 0x10a43cc6070292 0x7605480a5003a)) (q (w 0x21ee25b834d0899 0x20c62ac8831047d 0x158243ec27b0aed 0xa3c2c3487f87b2) (w 0x1b12440c5750af6 0x10ba441c6bf0b42 0x34c217488581a2 0x222624b84c0910f))) (q (q (w 0x1312445c1ff10a9 0x118c260488d87ae 0x224624a84c0911f 0x10ba449c25f0625) (w 0x128c26048958686 0x226605a82a4912f 0x21aa44dc1bf054d 0x1794193489d85da)) (q (w 0x227e01a80fc8bcb 0x16ea450c02f0a29 0x147427e48a38aa2 0x229e1e984c2914b) (w 0x1f1a454c2b90b1d 0xd0c1d848ab83fe 0x22be15c829a915b 0x22c6222802d088d))))) (q (q (q (q (w 0xf361e68029078d 0x1112459c181061d 0xd5a45ac8b106aa 0x15921e3c3c7079a) (w 0xd5c1e543cd87b2 0x13021abc5b9096e 0x11c42cb48b7889e 0x22ee23884d29173)) (q (w 0xa9445ec02b0399 0x33c21748bf8546 0xa940d388bc9183 0x15441e348bd8546) (w 0x17cc30185de878f 0x2e415245df864e 0x23162a785ba9187 0x15da463c5230b31))) (q (q (w 0xc9a464c58304e2 0xbc1a945e18bc2 0x1462465c5130a2a 0x130a3dac5130f6a) (w 0x10ec34f48cd892a 0x23460ef8526919f 0x9c42bc48d38b32 0x178c19348d58b06)) (q (w 0x178e1a184fc864f 0x22d246bc0dd0549 0x1bc1d948d988e2 0x123624683b291b7) (w 0xa6a46ec06f0769 0x150c2b048df81a6 0x178e28e85e291c3 0xe22234c4691169)))) (q (q (q (w 0x238e29b853500b2 0x239616382130401 0xa8a473c2b1060d 0x1392474c2a50056) (w 0x7743e444e58646 0x2c6058828c8f93 0x72a146c19b09c5 0xc8420741cb832a)) (q (w 0x138e27b8584881f 0xd62273c19b09cd 0xc741a94359863a 0xa0e0cc828286a7) (w 0x812100c1970401 0x65c1014205832e 0xe2618f83888407 0xd520e7c195039d))) (q (q (w 0x6641404355863a 0x161627b85868503 0xe321c5c31f0715 0x13cc293438d863e) (w 0x14a627985288a4f 0x152a2a6c4f50a99 0xbf4361454b89ea 0x1b0e0cb88148b0f)) (q (w 0x216a40ac19b1095 0x12cc45d484b863a 0x22ee0cc88e490b7 0x7aa1bfc31706fd) (w 0x13ac28f418f831e 0x13be277857e83d7 0x1012276c4ed0a89 0xc541a244058632))))))) (q (q (q (q (q (q (w 0x64e0c984de868b 0x1ea2204c0d70811 0x36444d44df8ab2 0x151625388668a3f) (w 0x22122bfc3190b79 0x16fc00245bd88ae 0x162e080048b7f 0x6722e0c5cb0339)) (q (w 0x17440ce45cb8b9e 0x6762e9819c8b9f 0x179a2e8c6030be5 0x18042df45d38c02) (w 0x172e30085ca8b7f 0x171a2f0c6010bc1 0x17f400245c78bfa 0x173e2fe85ce800b))) (q (q (w 0x62193c5f1064d 0x68c00c4195832a 0x66e0cd80188347 0x620cbc1970031) (w 0x68400c41998332 0x179e33a80188343 0x622f8c6af0031 0x195c00c45f38d56)) (q (w 0x180635980188bfb 0x62301c6a70031 0x2c0d740198c1e 0x4600881ae8017) (w 0x6ba00ac015035d 0xc6c0c941af8d32 0xc8c146419389d2 0xc6e27884e6851b)))) (q (q (q (w 0x66a273c4f11029 0x1c740d7419b8646 0x13a633e85e6835f 0x17ca2f3c7230be1) (w 0x197c2fe45f18e42 0x17f639386008be7 0x62300c71f0c05 0x55c43840198c36)) (q (w 0x6641a8840e8c07 0xdf4456460f817e 0x195e05f85768c37 0x197e008800b0331) (w 0x195e2ba8657081d 0xc1233ac0550405 0x105c42f42db85b6 0x15dc20c857a8d33))) (q (q (w 0x1aae2aa85ba8d4f 0x103a357c2e30b89 0xf7446d46b38172 0x1c7e0e482a68e3b) (w 0x12a41f8817909ad 0x1c9e135884c8e47 0x21523d4c5070545 0x1582405c27b1016)) (q (w 0x33c21645618a7e 0xc3a426c459102b 0x14fc29a485f85da 0x21c610b854c90cf) (w 0x9c0ca489b8a7a 0x13b419385f8915b 0xc3c10c826289db 0x12d445145f98626))))) (q (q (q (q (w 0x230e05f88c291b7 0x50c09f80af018d 0x23ae1a4851291cb 0x22023d5c54f0f55) (w 0x138429a48ed89c2 0x1012478c54f11df 0x2ae215842f0156 0x10ae2f085ef0949)) (q (w 0x17da252c2f30021 0x13c05045e18b8a 0x17de0ac83028bdf 0x23ce28c83690a29) (w 0x161247ac3d90989 0xa4c2c248bd917a 0x23bc1cd88e291ef 0xd4422548e389c2))) (q (q (w 0x23ee15c887291f3 0x7fc47ec10f05a5 0x14d40fa854c91ff 0x109408349018a7a) (w 0xa8a212c30f020a 0x2b4064490384f6 0x21c2482c105020e 0x21c629a853d074e)) (q (w 0x112a483c3d90985 0xbc0e549098696 0x165a485c5150a26 0x11ac19d490d889e) (w 0x1484289446b88ea 0x23ae29088ea921f 0x244624d8451097d 0x244e243847f0675)))) (q (q (q (w 0x219a48ac4e30b2d 0x9bc168486786f6 0xa4c271491785de 0xe641cd885a9233) (w 0x149c0d384e29237 0x10e621c8512923b 0xb3a48fc5830b2d 0x2122490c27b03ea)) (q (w 0x36438f492387b2 0x249613d82d08e3f 0x249e2c182750af1 0x27a2efc5df0325) (w 0xbac186492980c6 0x24b613d88be9257 0x802497c3810675 0xa4c1684931842e))) (q (q (w 0x24d601181029267 0x145a41fc39b107d 0x37c22349378a36 0x16042ba4939881a) (w 0x1e9e1c087a69277 0xf1e1978381078d 0xb5249ec28b0501 0xe6c423493f84fe)) (q (w 0x25060a2830e908f 0x243e2aa8347121d 0x16ea4a1c20b0b89 0x1f1c1684945896e) (w 0x25260f18312928f 0x16544a5c41f09c5 0xdcc0f18528929b 0x25461f284c2929f)))))) (q (q (q (q (q (w 0x1ed24a9c51b0acd 0x2e40ca495589c2 0x168436749578056 0x256e2d586d692b3) (w 0x1b6a4aec1e90455 0x125c261495f8582 0x258e0fd82d492c3 0x14f24b2c4631121)) (q (w 0x57c262496789c2 0x25ae22b84c492d3 0x1b824b6c2510609 0x924182496f88b6) (w 0x90c12285c092e3 0x12a4253833a8b83 0x90c122819c92e7 0x25de0ab84ae92eb))) (q (q (w 0x15d24bcc2ef05a5 0x8f24bdc41f082a 0x13844bd497d80fa 0x260620a840e92ff) (w 0x20c641881cf047d 0x260e11e86c3047d 0x1aca4c2c1bd0a29 0x222432c46b3882a)) (q (w 0x262613a82ce930f 0x14f429b839d0711 0x2636179830e9317 0x50a4c7c27f05a1) (w 0x724c8c13f015e 0x264e05481e506ee 0x226a4cac1df039d 0x15da44dc8ef09c2)))) (q (q (q (w 0x8e2477c2750b06 0x2ec1674997837a 0x11e4322499985a6 0x19524cdc2b10fc6) (w 0x24742cb416382c6 0x255c225491d8b32 0x205c28c499d888a 0x267e15c880c902f)) (q (w 0x268610c828b05f5 0xa024d1c0b70331 0x26962bd8575051e 0x8fa4d3c25105b5) (w 0x72a4d4c197032a 0x26ae289851903be 0x190a4d6c2490eb5 0x14743af49af82d6))) (q (q (w 0x266e4cd86d09363 0x14d24d9c3510a31 0x412498c53d1262 0x149c2ca49b58046) (w 0x140e26e8502936f 0x158a4dcc24b0c29 0x1dfa4ddc5990a36 0x92447349bd8fe2)) (q (w 0x27060db8500937f 0x14624e1c2210a99 0x8aa4e2c0270052 0x1aac14649c78492) (w 0x272e12383049393 0x14f23f6c3670fd9 0x23721cec537073a 0x10cc32b49cd87ba))))) (q (q (q (q (w 0x14cc4e8c5bb139f 0x1e1a299c97b0aea 0x182a4e9c6d9103e 0x18724eac07100ee) (w 0x275e4ea867f00da 0x27462ba897b13a1 0x195c2388479030d 0x25ec05180a700ca)) (q (w 0x25a24ecc06b13ae 0x1c0431d865d07b2 0x276e22789c712d3 0x1cf43308159112d) (w 0x276c398867f0df6 0x224439749db889e 0x1d424eec7310e7a 0x27863b689df8b42))) (q (q (w 0xeac0a284930982 0x31c4ed80650272 0x278e227847108f2 0x195a4f2c3430769) (w 0x69c2bb80bf13c6 0x149c0f281e313b2 0xc844bd83730676 0x18724f1c4f30aea)) (q (w 0x279e2b383e507b2 0x8aa4f4c3dd0acd 0x220c4ec89e30c22 0xcec29381e503c6) (w 0x15d4190897b06e6 0x220c4ec89d309e6 0x15d4190897b0676 0x149c0f181e509e6)))) (q (q (q (w 0x27442a8852d06e6 0xb34163830d0a66 0xa040f181e903f6 0x2fc1b98527034e) (w 0x1da2299c5770aea 0x27463cb875b1122 0x27744e8887f13c1 0x4ec18982fa93a7)) (q (w 0x27640a289d293b3 0x274e29f83a70752 0x188a4f1c8910dfd 0x23d44f049eb87ba) (w 0x113c4ee89d113db 0xe6c1cf89d9028a 0x11e406389d30a76 0x113c169865708e2))) (q (q (w 0xa040f181a50a36 0x15dc05f8527034e 0xdcc19d839d0aa2 0x13cc2ba832112f6) (w 0x1c044cd87bc93a7 0x220c4ee89d111ea 0x25ec32b8471089e 0x2746069842c9337)) (q (w 0xe742a885531335 0xa044e982c9061a 0x78c2bb80bf034e 0xdcc19d85330a4e) (w 0x13cc2ba832112f6 0x279c4f585669337 0x2a24ecc9e70e62 0x13c044811100ca)))))))) (q (q (q (q (q (q (q (w 0x276434549dd828a 0x1bea4ecc5870f8a 0x23fc4ec870b12d2 0x27740538031033e) (w 0x11c423c8437086a 0x25ec22783210cae 0x2fc0d382810592 0x25a60a285770aea)) (q (w 0x1c0433d81570c2d 0x146c4b4899a93b3 0xc342a881e511a2 0x69c14089d30592) (w 0x149c0f18577017e 0xcec299839d0aa6 0x15d4190897b06e6 0xa64441453389e6))) (q (q (w 0x14ce29985948533 0x25ec2ba89cf1189 0x25ec4e7857492d3 0x1c2c15882989337) (w 0x276c36c87870c9a 0x78c018830d00d6 0x50401b859511a2 0xb340fa865f018e)) (q (w 0x9ac47788ab058e 0x154c2bb80bf0642 0x10d421b84790b76 0xe8419b83fb0aea) (w 0xe6429d81e9074a 0x195c23883f50746 0xdb44cd88a312f6 0x26da14cc9690a66)))) (q (q (q (w 0x220a1d0c281034e 0x16ec2a983a10532 0x25a4299836d1336 0x165c2bb8575017e) (w 0x14dc4e182d28533 0x1dc33d43a1873a 0x2c2f343f58df6 0x2a299c77b0022)) (q (w 0x197a2f3c25704a6 0x52477c25704a6 0x2c34949698d0e 0x1a8a349c6eb0022) (w 0x73a4cdc0110016 0x8de11d82370aae 0x2c0cb81950471 0x424dbc1af0022))) (q (q (w 0x2a4e1c4e90d0e 0x1a1e4b489c30d0e 0x8ec11c804f1159 0x1a4e00a8692915b) (w 0x22b24b4c1af032d 0x544db49c39332 0x270e4e182d2936f 0x17440c949cf83da)) (q (w 0x4400a86968ba3 0x130a382c7050016 0x84c16849d387b6 0x23cc1a949db85aa) (w 0x279e270851893bb 0x27ae38383430df9 0x103a4f7c4e10a29 0xe407f49f1882e))))) (q (q (q (q (w 0xf6c1f287388073 0x125424b867293e7 0x27de439870a93eb 0x190a4fcc4e70aed) (w 0x16ea4fdc75f08c6 0x21cc37849fd8aae 0x28062a9898a93ff 0x223a501c1f305a5)) (q (w 0x128c3b0488f8946 0x1304502c9f50cca 0x135442784b0940f 0x282e174830e9413) (w 0x2802466c3e51199 0x154c3db4a0183f6 0x28360fd853c8f6f 0x283e19783310961))) (q (q (w 0x103a24cca050931 0x22c40714a118966 0x6ec4be48b1888e 0xfc41f9833a92fb) (w 0x94015823c9427 0x268c50bc5b9142b 0x234250cc2a70546 0x286e2ca859706e6)) (q (w 0x138c20f833111a5 0xcbc1fd48d39436 0x15416843f987f2 0xfee147829310de) (w 0x1a3c50ec5a10d05 0x8f40288204943f 0x28862b784e4840b 0xed41b1801b0065)))) (q (q (q (w 0x6e1ed8091098a 0x2042019c43b054d 0x12cc46c443b836e 0x236624a86829023) (w 0xd9e1b983670f55 0x226a511c5230a29 0x1684347489b8a9e 0x289e294890a944b)) (q (w 0x28a628a81e30479 0x103a515c2a70501 0x28aa516c3530012 0x168c3474a2b805a) (w 0x16e41e54a2f8cf2 0x11544de43c98792 0x116432243cb8ec6 0x115c3b54a3188aa))) (q (q (w 0x1902518ca310ca2 0xc4a519c74108c6 0x154c2dd4a3584ae 0xcc419a83f6946f) (w 0x28c4519874c9473 0x28ce1be87929463 0x8e251dc3770145 0xbcc3434a3d80a2)) (q (w 0x28f411e4a3f85ea 0x78c0ef823c947b 0x9ce13982d09483 0x13c414681bd136d) (w 0xb4c0fc89a2936f 0x11c1154a4385a2 0x176424a85e906fe 0x150c18b8911097e)))))) (q (q (q (q (q (w 0xcfc2b3856509d6 0x11e1ec83b3076a 0x1f14305816d0d09 0xcfe0fd886e862f) (w 0xdfe1ec883b008d 0x1a225fc14d1111 0x11bc26c4543809a 0x7e00f80408bd3)) (q (w 0xb6616c81650609 0x139a18dc3230635 0xc844ab44e78646 0x1ace21b86b28f8b) (w 0x1f9a41dc4f311a1 0x12dc41e47e78aa6 0xc5e18b89d8907b 0x224a468c1731319))) (q (q (w 0xc7c41f491182fa 0x211e1908846907f 0x265a32fc0150cbd 0x12dc1df49578aae) (w 0x183e190860e877f 0x22023e0c00d0f81 0x156441848818d36 0x265e3f88a1a9063)) (q (w 0x22a4ecc165112d 0x3a2044c089000e 0xe22045c0e70012 0x39e29a853700b2) (w 0x238a074c1af0cbd 0x153c4aa465f8a9e 0x1db40a6867291c7 0x1a4e375869292ab)))) (q (q (q (w 0x1bae35385850aed 0x1eac27088a106a5 0xbc28589949143 0x1cf41ed862e8a17) (w 0x286e1cc8388932b 0xcdc522c4f501cd 0x1e2a524c4f1148f 0xa9a525c73d0686)) (q (w 0x2f42bd4a4d804a 0x14544798528949f 0x1e2c28e879c94a3 0x295634c865694a7) (w 0x14dc29a80590401 0x7ae2f081ea94af 0x15da2f0c427018d 0xf743984a598a1a))) (q (q (w 0x28fc1874a5b8c46 0x14dc1ce854c94bb 0x1e1428e879094bf 0x4400a89a894c3) (w 0x94c12b81af0bce 0x4400a85fc8bcf 0x14623bfc77f0016 0x2d408849a993ba)) (q (w 0x298e04080a293bb 0xb42532c0b505a1 0xba40d587110cea 0x1bac0e0828c8ceb) (w 0x29a613d890314cf 0x240a535c4a908dd 0x442536c92d03b6 0x540cd4a6f8012))))) (q (q (q (q (w 0x29c6278800b0022 0x652539c26f01d1 0x94c4954a75802a 0x173e2e785dc94ef) (w 0x4422eec2570619 0x29e64cc82d300ae 0xc8c18f832b1201 0x29ee25189069203)) (q (w 0xb4a53ec9070d15 0x29fe16a8a7305e2 0x2a0612e825f14e5 0xa92541c1770621) (w 0x2a1613d89030056 0x6fc543ca730549 0x28c42604a898056 0x29360138a4c9517))) (q (q (w 0xdb61b7836d0b31 0x2a36238848501c9 0x2a3e13d826f09c5 0x14f2548c0b505a9) (w 0x154c4114a938aa6 0x92c4f44a958f6e 0x297c10e8536952f 0x25364a685989533)) (q (w 0xa8a54dc0df0549 0x22443414a9d838a 0x2a8621b8862953f 0x1302551c3430cfd) (w 0x22dc2cc4aa588aa 0x2aa60c08312954f 0x21f23fdc2b90ff5 0x5431a49339266)))) (q (q (q (w 0x191c00586470022 0xd8c22886e08c8f 0x130c1cb820f03ae 0x24418283070f5e) (w 0x6e4153408f811e 0x75e0f689988123 0x83e00a800b032d 0x1cba1b1ca710dd5)) (q (w 0x2c2ea4397896e 0x2aae39980150022 0x1cd639a81b70d95 0x1d42556c06d0459) (w 0x21da557c73106fa 0x33432048778686 0x2c3524ab181a6 0x1b32559c011002a))) (q (q (w 0x2ac65588637019e 0x2ad60a781530c45 0x14ca3b1c7631565 0x6dc3c44533802a) (w 0x34c14e47898db6 0x13fc2be87269567 0x8a2393c58b0f62 0xd0c1db47b183d2)) (q (w 0x6dc3fd4ab780ee 0xac40a883028ff7 0x2aee1d4854c9573 0x2af606b80db032d) (w 0x2afe37485a30ed9 0xa4c1fd8a650329 0xa3c15182a50056 0x2b0e03b822c9583))))))) (q (q (q (q (q (q (w 0x164e27b84f30b25 0xecc1a1837d0f09 0x18443854ac5876a 0x1c544364611906e) (w 0x11cc3a286630952 0x2b1e0078280906f 0x29405081e104c1 0x19240a8868884c3)) (q (w 0xc8419688809593 0x7cc3dd4acb8646 0x9ec2bc4acd85d6 0x2b4605b8446959f) (w 0x80e27385310405 0x8f2188c25d0621 0x126c1934ad38376 0x1abe16f86ae95ab))) (q (q (w 0x23822efc3df0bbd 0x9642e148e187be 0x126c2f24ad784aa 0x117c4464ad9893e) (w 0x2b5624f8ad4911b 0xab615b82ad0b89 0x8ea15bc10d0f9d 0x27144d44adb83fa)) (q (w 0x21fc433886895bb 0x2b7e242859690cf 0x1384511c1bd1445 0x168c3724ae18aa6) (w 0x12d41f784d88dcb 0x13542538a1295c7 0x1c8c4368ae589b2 0x269e0aa89a695cf)))) (q (q (q (w 0x1d0430f8ae70cc5 0x5140ac81550296 0x54432087150e8a 0x15ec353840e95d3) (w 0x2bb60ed81ce95d7 0x8e2102c20512ad 0x5ec1874aef8362 0x2bce50984d895e3)) (q (w 0xc4a1f3c3e710d9 0x24342604af582ee 0x1b96372874e95ef 0x135426b847d1425) (w 0x125c4a8874a88fb 0x64c27f49518e7e 0x2be62af85008327 0x12a408a884509b1))) (q (q (w 0x12a44224afb894e 0x1a0257ec4d709b2 0x2fc1404aff82b2 0x2c0e55886809603) (w 0x14e2582c4e11351 0x22fa583c211043a 0x28f450c4b0984e2 0x2c2e3de874a9433)) (q (w 0x13522a2c5451425 0x5fc23e4b0d908a 0x2c3e0a5868088fb 0xc0a588c59f0eb1) (w 0x1c3c36e8b138566 0x167c2d08758962b 0x278e4f1870e962f 0x1d7a58cc59d0eb9))))) (q (q (q (q (w 0x1e5258dc79d092a 0x67258ec75f119a 0xc1415482af049a 0x93c0474b1f8606) (w 0x2c7c17182df0b8a 0xb8e2618ad915aa 0x2c8622a8b1d0f39 0x1b72591c2471049)) (q (w 0x12543ad4b25904a 0x2ca626084af164f 0x2ca4595c4af0f2d 0x23f60fc88fc9653) (w 0x2ca258ec4551639 0x1302590c1451642 0x16d62c683030b6a 0x16d2596c4990981))) (q (q (w 0x18bc0a286130566 0x18822dac4550c2e 0x1154597c1451122 0x2c86590862f0c5a) (w 0x5022dac5b50c59 0x29fe1788a7f042a 0xb4416a821305f5 0x2cce04084b89663)) (q (w 0x13ba1cac3950dc1 0x17fc1c985b70b3a 0xaa44ba85c5064e 0x2022277c243055e) (w 0x17fe15182d50362 0x12e2370c4551659 0xb4c17d87f5070e 0x16843af4b3583fe)))) (q (q (q (w 0x5143708b378f3a 0x8f2590cb2102e2 0x2c844f04b39810a 0x199c3f187fc9643) (w 0x1d9a3f1c76d0e02 0xc642184b3b8b3e 0x63414f4319862a 0x7ec44141918322)) (q (w 0x89c11e8882967b 0x89e120806b0362 0x220c35c82470455 0x7a430986d703f6) (w 0x1b5e03686208d73 0x18940fd82471105 0x2cf431447718ee2 0xc58f8975167b))) (q (q (w 0x2b542ec85eb080a 0x131424f849b06b6 0xc6426089d1085e 0x1dc418182a901a6) (w 0xe4c2764003860a 0x16dc261820d0aba 0x90c1268b3c86b7 0x9340c885c4849b)) (q (w 0x165c2be835b15b2 0xc227845308a2 0xc0c0ea82a90ee2 0x1ae40698319060a) (w 0xb5c2cf85a10b3a 0x161a0c8c2d505a2 0x16842cf80030472 0xe18282410b3a)))))) (q (q (q (q (q (w 0x18a43c683e505c5 0x161c11c81fb0ee2 0x89c120800308a6 0xc6418281b1031a) (w 0x9ac069859f053e 0x16840c886cf0007 0x146c2b1875a849b 0x130417f844f0b32)) (q (w 0x7ec3ac42e38536 0xb8a1c9c6d71106 0x10162d886cf01a6 0x9ac2d0824d0b66) (w 0x2c840a281710322 0x1d5c21d88828323 0xb3c270839303f6 0xe4e310875915d6))) (q (q (w 0xc2d985b105c5 0xe13585a101a6 0x90412388ad1105 0x11441f085e485c7) (w 0xc1c9443b88a6 0x167c2d0859d0eba 0x2b62001c10d0852 0xe4e26084c507c6)) (q (w 0x93e157824f060d 0x4840b881450005 0x2874590819112b2 0x6462e782e68007) (w 0xb9e2cb856f14bd 0x126e260848b0859 0x1e4c3cd82e7089e 0x64410385ab0b4e)))) (q (q (q (w 0x237c17182a9060a 0x1e04162826b059a 0x93c00680d30d6a 0x91c3cf424f8dba) (w 0xb9e0fd888305c7 0x7a4276c5ab0f26 0x1f5c3b0824f059e 0x514087810d0242)) (q (w 0x1a3c0b8862f0232 0x1b14577829e849f 0xb5c1828241048e 0x157613580d305a6) (w 0x1e4c2ae81e905cd 0x5c431781450b56 0x25b43cb42e78d1e 0x1d8417382d105ae))) (q (q (w 0x1b740b8862f028a 0xe5908003049e 0x93e2d0827b1631 0xa9406c85a10fa9) (w 0x29ca127c2c5049e 0x3e415381df14fe 0x1fc42cb859501ea 0x147c53f800a81f3)) (q (w 0x1576025814085cf 0x161c18245cf85a6 0x29cc0ef81e30472 0x173c16b82f1058e) (w 0x166417381990b0f 0x2a3c4a5832d018a 0x51413d826f01f2 0x173e3f987f102e2))))) (q (q (q (q (w 0x16640ef801112d1 0xbbc17880f501b2 0xb5416882a50546 0x1fcc3f8824f0b9e) (w 0x1662127c0031642 0x169c3cd45cf83be 0x1f5c3b08a850bb3 0x1f5a314c7f3021e)) (q (w 0x3142cc82e70b0e 0x9bc07c8a8f1296 0x1fcc3f8814504f6 0x173c2ed40f982e2) (w 0xa8c17782f101ea 0x18a407c82d1054a 0xe5908003049e 0x165c08185810161))) (q (q (w 0x93e05d811081f3 0x20c43ab88591105 0x1b3c3ac80d312ce 0x1c135859f0b42) (w 0x2a642a542e78506 0xf241d580a30a0a 0x3ec48983e906ae 0xa3c2cb8595090e)) (q (w 0x12425c82e70356 0x1c009804f00ae 0x10a416680bb049e 0x2c843f880030312) (w 0xcec01e80a281f7 0x14e41c083bb078a 0x16042cf85a10eb2 0x2c62127c7f10af2)))) (q (q (q (w 0x15b42cb42e78b42 0x4c12789810777 0xb9c214811115d6 0x5c05e824e8b0f) (w 0x10a425c82e70b0e 0xbec10f82210432 0x113c081421f859e 0x7d400a89d90076)) (q (w 0x167c2d086650eb2 0x1fc408880b5015e 0xd0c3d1424f80aa 0x87e127821e8b0f) (w 0xb9c49380bd1301 0x93e214886f0b2e 0x44405e892705cd 0x3ec10f824f00aa))) (q (q (w 0x3ee00181891642 0x10c419d838f0afd 0x220c19e8369036a 0x13c2c085cd0792) (w 0xa0c0d88013008a 0xa3c14f8a790222 0x9ac16680bb0592 0xa240ea8394843f)) (q (w 0xc14181811d040e 0x46e16b82fb0236 0x2d4057803b0205 0x1540fa81110bb6) (w 0x16ac3c9811b059e 0x1e0439481090b06 0x165c3b086730d6a 0x165c2cc821f0bb2))))))))) (q (q (q (q (q (q (q (q (w 0xf4c227845308a2 0x12e43b084c30982 0x1e043f884290932 0x42636e80d30d6a) (w 0x14642c8802d01f1 0x1e5a07cc56f0a2a 0x86445688830492 0xb3c16b82fb060a)) (q (w 0x51407d8108823b 0x3ee00181891642 0xbea0eac5a10cc9 0x81e16785390442) (w 0xc1207dc0fb143d 0x19943a982e506b6 0x165c2be859f0b42 0x1304227845308a2))) (q (q (w 0x87e24c80d30632 0x87a127c58315ed 0x87e5908003028a 0xa262b885730531) (w 0x87e50e821f12b1 0x1e2a164c9d30c25 0x3e41adc883036e 0xb4c0d8803503f6)) (q (w 0x165c08d829f0fae 0x114c228826b04fe 0x13045988b35089e 0x130c3c9879b049e) (w 0x10a408585ab0b4e 0x19cc35a87810e52 0x3e624c876101a6 0x87c36e81450312)))) (q (q (q (w 0x3ee590800301f6 0x1a3a08dc4990985 0x247a07dc21f01f6 0x9ec59882a501ea) (w 0x9ec1278206843f 0x1d643ae805500ae 0x1fcc0a284990222 0x81e2ce85a10b3e)) (q (w 0x1674103821f0eb9 0x1543eb42078b42 0x1fcc15282cf01b2 0x21bc009811c849f) (w 0x36416585970fae 0x514152824f01ea 0x1d8208ec2070fe6 0x9ec127c79b0b4e))) (q (q (w 0x93a08ec207023a 0x3ec103811d043e 0x1c2a001cb210006 0x1c3c30b86ff119a) (w 0x4762d086fe81f7 0x6240a2817101f5 0x81e08e870e81f7 0x21411f40038006)) (q (w 0xe00189e0843f 0xb2e0d381ab04c5 0x18bc26183e50f2d 0x15fe552875e872b) (w 0x1e722e7caa50f29 0xf943ad45d9954a 0x18a62d086210986 0x27cc30e83d90c55))))) (q (q (q (q (w 0x5f40a286288d73 0x5cc0be8499072a 0xb9c1274395828a 0xa314c27b049f) (w 0x29a45384003872a 0x2b2c57581951116 0x11543ca43958546 0x130c26083e50daf)) (q (w 0xe00189e08ee3 0x168413584050499 0x13b43b0424d8926 0x51407d824d0c5e) (w 0x4bc09182d303d2 0x1dc207dc0030312 0x3ec0a280030926 0x12b207dc0fb0b6a))) (q (q (w 0x287c00180fb02e2 0x4bc09182d081f7 0xc07d824d895a 0x10162118a8e81f7) (w 0x1014249814515ed 0x2ca207dc00301f6 0x2c74316440588aa 0x2ca459744ed88aa)) (q (w 0x5c42768171028a 0x10143ce44ed828a 0x5c40a284ed0c5e 0x93400184ad01f6) (w 0x5cc25640fb8006 0x3ee00180fb049b 0x2cea171c2e30d81 0x188c0f482e303f6)))) (q (q (q (w 0x4bc0b8812305a6 0x3ec34287010eda 0x12b400140fb8006 0xe001824d01f6) (w 0x122207dc3a90a69 0x165c2ca841d06e6 0x7b412a823a849b 0x10161b68a3a85c7)) (q (w 0x18da276c4290971 0x18ea2dac81912be 0x18ca360c8191072 0x1dc62148ab101a2) (w 0x83a3d1c3db0c41 0x28a107c1af0022 0x440884819914e 0x16ac3c74839802a))) (q (q (w 0xc7c497478f8b4e 0x16e400148598a6a 0x24be466874a915b 0x252e39f85a10e9d) (w 0x187a4afc8ad096e 0x82c115492f925e 0xabc4b4c2a90322 0x1a34591860a93e7)) (q (w 0xb840ce4a3b8cee 0xaf618282bf057a 0x222253fc7df130d 0xe1c29c4aa588aa) (w 0x19b424b85ce95ab 0x163c19e89368b9f 0x6c40db8757085e 0x34c22a82b31566)))))) (q (q (q (q (q (w 0x1a0c3af86cf0dfe 0xb842e249378b72 0xc1415782a90bca 0x2bbe12487bd07be) (w 0x130422984510b9e 0x1b6c33884970986 0x220c392877d0d62 0x1b6e15987bc8b9f)) (q (w 0x261c22a88890cda 0x173e44185cf08aa 0x261e2dc81ff15a9 0x1adc56ac2491065) (w 0x35444485f30cda 0x115444182a501b2 0x2c662d5876695ef 0x2c2a58ec95d059d))) (q (q (w 0x22b44a54b1f8fba 0x14ce3bd85329643 0x13121e6c2490799 0x1ae4261477b8d72) (w 0x1cec591861c9653 0x18b41598612965f 0x2cee0ca82a2966b 0x149a59ec00b0022)) (q (w 0x1064271856d0a32 0x10401080230892 0x6ac2dc810306ee 0x11e42cb87cd034a) (w 0x12544e940218972 0x1f5435280190baa 0x12e401080db0fae 0x624087810d023e)))) (q (q (q (w 0x26ea010c2c5028a 0x8e37d87390492 0x1e3403b837d076d 0x26ee483875b0d16) (w 0xf408180af0191 0x109c0644b3f8662 0x150401140c9815e 0x8e39e87370e72)) (q (w 0x112428c856d0635 0x149c01189bb067a 0x2cfc08180350396 0x69444181450b72) (w 0x11e42cb80c90f9a 0xc12064c1ab02e2 0x19b438581cb85ca 0x904483831b8f2e))) (q (q (w 0x26ac2938023080a 0x220c2dc82830ade 0x8e2cb81a50356 0x8c35b82191031) (w 0x110c088805f009e 0x32406d80d701e6 0x1f3423c8171028a 0x17e2d0873c8047)) (q (w 0x15bc29e40c9872e 0xb3c4cc8a790506 0x141422440f38b72 0x6940d58b3f0a4e) (w 0x44405e80d702e2 0x1fd411080570a6e 0x5c42dc81f501e6 0x2c643a840f38356))))) (q (q (q (q (w 0x165c07980230507 0x12e424c84790f9a 0x864af802102e2 0x1cf430e88cd0e71) (w 0x2c9c3cb4023872e 0x220c308822a81e7 0x18bc24a8620880b 0x7a44eb84048887)) (q (w 0x257c17882d31106 0x1e5a010c1890042 0x14163ad84058b42 0x109c0584541920e) (w 0x1cde483870a884f 0x5142a0c5410191 0x5c425c849913c2 0x1a3a010c95f0042))) (q (q (w 0x13c088481991b2 0x6c2e385ec91b3 0xd74074846503a2 0x180c46e82cf0826) (w 0x6e1ed81450242 0xb4c090c2d71395 0x514076886f0036 0x2064123895d048e)) (q (w 0x275c2c48b290886 0x8c23c85970b26 0x12e41038883028a 0x278401088ad12be) (w 0xd54224401b8312 0x12e424c85408043 0x51400d817113c2 0x2cbc37d401b92be)))) (q (q (q (w 0xc9c4ba40238d96 0x17dc412845b05be 0x18b431082b31122 0xf5430c860d0c4a) (w 0xb2426183db07ae 0x1b74591862e83a3 0x74651d81d10f3a 0x12543af8b230d9d)) (q (w 0xb24592879c8593 0x81c0e88443048e 0x8e0a289e10046 0x19840e8c2b30ff9) (w 0x1cf436586fb0e76 0x1d7c0e886648593 0x25ba0e8c9590b42 0x90c12282dd07aa))) (q (q (w 0x2c5444684c30982 0x1b7433982b3060e 0x1ca43c086b50f3a 0x1264164820703a2) (w 0x6c01181710fc6 0x6e441895f028a 0x1d32011c7530855 0x20e416a41d19646)) (q (w 0x12742f242c9841e 0x18a446b42df8942 0x1e5200dcb210036 0x1d7c3388497120e) (w 0x104e1a189c086bb 0x1a343478455153d 0x1d7c59186208857 0x6e00d87d088cb))))))) (q (q (q (q (q (q (w 0xb0a24ec4510bc9 0x8b416e82e103a6 0x1882161c305060e 0x168c3b044a18b5e) (w 0x6e00d85418b5e 0xafc2e282df0981 0xc1418382dd05c2 0xc9c18a80aa857f)) (q (w 0x2ae2e089750bd6 0xc5636f85af0dfd 0x2a1457586b70335 0x12741c945c184f6) (w 0x17140c883e107c6 0x1cfc3a98717011e 0x6421c9c159060a 0xe4c2d081918f02))) (q (q (w 0x6340e9820b050e 0x8b411587a1060a 0x1b4123811902b2 0x1cfc06986ce83a7) (w 0x74e16281d28727 0x127631085a10c5d 0xc120e9c88303a6 0x240a2e3c24702b2)) (q (w 0x119436745eb8382 0x5643d0446582b2 0x19940e587608bef 0x114426041cb82b2) (w 0xf841f182df064e 0xabc04785c5033a 0x272c3d082dd05c2 0x1a8438b86650d9e)))) (q (q (q (w 0x1b412381590ea6 0xc941a28430833b 0x174c2df85cb0806 0x444022818f0bae) (w 0x7a410582d31332 0x6d42d583190456 0x272c116818d036e 0x56406982af0552)) (q (w 0x1160368247058a 0x1b4c34882c30cb1 0x48402241b582b2 0x1b40ce85f7036a) (w 0x56444180ed048e 0x18aa022c58903a6 0x130c229845115de 0x184c30484971112))) (q (q (w 0x188430c860d0c4a 0x74c0ac8883008a 0xc14172874e808b 0x11430f8663048e) (w 0x1160e981591106 0x23c44485c50875 0x1df4358867105c2 0xabc15489cb0e4a)) (q (w 0x91c0ac85f70566 0x23e0ac81d100da 0x187c3168aa50c11 0x1142328a7f011e) (w 0x1160e981591106 0x1d4c35082c30cc9 0x91c14b815901da 0x23e2c4888300da))))) (q (q (q (q (w 0x1ab433787790585 0x171c16b85c10b4e 0x91c14b80ed011e 0x16240ac888300da) (w 0xf8c15f408f8fe6 0x19943af84550f5e 0x5643a986a10e2e 0x2bda090c883048e)) (q (w 0x564338866f04f6 0x1ac4161419d8b4e 0x125c26084550efa 0xa5c0768121033a) (w 0x564441806d048e 0xc9c15e87a08243 0x130c22f845b07c2 0x1d3433184970982))) (q (q (w 0x1c4c3a1869d0e7e 0x220c123808f0242 0x74c022849d02b2 0xc8c18e8512808b) (w 0x4862fa8192811f 0x114c09088e1064d 0x5643de412188a2 0x146c09084c08327)) (q (w 0x5642ce859f0b32 0x1c5c3a9875b036e 0x1942a482608243 0x160419d885907d2) (w 0x24042708299121e 0xb9c588819d8b72 0x1d5c0dac7610eaa 0x1b3c441806b0242)))) (q (q (q (w 0x564260844f0ec2 0xbfc27787608243 0x1a843a9822d1566 0x114422984c30e2e) (w 0x17920e8c1590982 0xc1411582a91286 0x56412487bd07be 0x11440e881b30eb6)) (q (w 0x48426084c308a6 0x1d4c2c481591106 0x48636787170d42 0x12f40e8c9530b31) (w 0x16cc18241d3889e 0xd041c88023048f 0x274421787af0822 0x1c5c0ac824903a6))) (q (q (w 0x8e36781190eb6 0x6d63ab806b0369 0xc1c0d985b312d1 0x9240da822d060a) (w 0x1d4c08c82c502b2 0x220c01186cf0d42 0x8e1c981210eb6 0x56426185df09fd)) (q (w 0x11442cc851b036e 0x1ca4260844f08a6 0x16842d585a70f02 0x168436e412182b2) (w 0x10b2090c1210367 0x484124848b03a6 0x48406981b28243 0x6743c94121880a)))))) (q (q (q (q (q (w 0x16ac3c1878b049e 0x1ac44181210b42 0x82c0c841218046 0x8ac15482af031a) (w 0x9243de822d060a 0x6460ac8119058a 0x676260848b13a1 0x168444181910f2d)) (q (w 0x8c09085a10dba 0x201c18240239296 0x72a090c29f0452 0x6463ad88830492) (w 0x5642dc810901f1 0x1b3a07cc1910b42 0x8c07c81098366 0x8e4a5801b008a))) (q (q (w 0x1d7c3ad82b30325 0x78c05340f99106 0x146428a803b077a 0x6c43c484e114a2) (w 0x1e443cc81210b72 0x9242d585a70db6 0x1b5c03580d302b2 0x56444180f90936)) (q (w 0xa1405540f981a6 0xd84208856b0722 0x1ebc14d83070b1a 0xacc2c789d10982) (w 0x1d4c350875f08aa 0xc12055c15901a6 0x56412487bd13e6 0xb143be86b10f2a)))) (q (q (q (w 0x11540ce41218232 0x3e405585a10242 0x2242055c1591106 0x1b3c3ef86dd02b2) (w 0x8c022801b0156 0x1f740ac8b0a8157 0x2ae01188830156 0x56444185cf126d)) (q (w 0x220c01180ab163e 0x240a011c4b902b2 0x93c3e98a85032a 0x66c57540ab821e) (w 0x48613d8a8501f3 0x17401d81db013d 0x48417782f114e2 0x9ec48185c115d6))) (q (q (w 0x646035824f0fe6 0x17fa055c7f30155 0x220c0c880ab0c52 0x56441985c08157) (w 0x90445380a48323 0x1ec024824f0322 0x28143f981590222 0x2b0428385948323)) (q (w 0x222c5988323051a 0x9ec4818aeb0242 0x2ac3f98191049e 0x2ae00d80450046) (w 0x1e3c3ac85a50eb9 0x67608782b68327 0x93c086810f0241 0x147c06a8394836b))))) (q (q (q (q (w 0xb441788a71054a 0x93c48b827b0dd6 0x1c53741b5836a 0x2ac0da81908397) (w 0x64600d80450046 0x1fcc2fe86e10f9d 0x3f421080b08453 0xd406c88e9020a)) (q (w 0x143c45383c8850b 0x222c16a828d00b2 0x281413d890315d6 0xa14114807b0fe6) (w 0x2ac0da824f02b2 0x64400d80450046 0x8e07482c88037 0x4e200dc01b0971))) (q (q (w 0x11617882d3042a 0x1e1a055c2f11405 0x6c40db81e70a46 0xb4447f87c68323) (w 0x8a614780e8836b 0x12e2142c1e31299 0x45a00dc01b075a 0x93a154c0070012)) (q (w 0x16843eb42af8af2 0xaf62118596856f 0xafe37185a30e79 0x1bc2161c0650275) (w 0xb763cb82c98b46 0x93a16fc041020d 0xf405442e18b02 0xbfe06180fc85cf)))) (q (q (q (w 0x2cea18cc0e91679 0x77415343258332 0xd062a087d0864f 0x16bc3af401b8036) (w 0x32625b80c8868b 0xf343ad401b8036 0xc142d088830b62 0x1234483439182b2)) (q (w 0x1dc0ac839587b2 0x220c1c887610f2e 0x220c00d89ad0723 0x6c1c88249080a) (w 0x1dc1ca401b9106 0xe5627089b28723 0xb3c35b88e9032d 0x43c08686a4877b))) (q (q (w 0x6e00d89e0879b 0x1a0a1efca8f0b2d 0x6c51243e18036 0x16e456e401b87c2) (w 0xf8e2dc898a87c3 0x2c5c3b085ab0f25 0x10162d0875a87d3 0x4400580150be5)) (q (w 0x2c00a85f08823 0x28844cb443b8022 0x14dc1098a5688a3 0x2c042bb44538b72) (w 0xc9c082445b8aea 0x117e2d586fe864f 0xb42232c5a10e1d 0x122e2bd8aeb017a)))))))) (q (q (q (q (q (q (q (w 0x165200dc01b040d 0x204c167448d8b06 0x117e22f8708897b 0x238a277c8ab0739) (w 0x15bc2ca450f865e 0x15260a6865c8a2b 0x78c2b5c211041d 0x16964eb822c8b1b)) (q (w 0x18222d3c37d0e39 0x2baa2d8c14d02ae 0xa4c2bb45bf81d2 0xd1437a45c18516) (w 0x10fc2198100868b 0x27404b83aa8b8f 0x173e4aa868e813b 0x174e0be86b90235))) (q (q (w 0x1d221b1c0e906c5 0x11222efc74f0b3e 0x5418c45f5889e 0x58c3054319835e) (w 0x26e437841638b62 0x198c53d872c8b63 0x17de06e874b0e9e 0x17f639c824b0c39)) (q (w 0x1ba22ffc6290545 0x241a2d6c7670b5a 0x176a306c4a3029a 0x1e6a30cc6930b46) (w 0x1bca2d4c5a90b46 0x16a62d486f70b3a 0x16e41f18a47041d 0xbac187462594e2)))) (q (q (q (w 0x1ddc30686688cb3 0x1d8c2ed8a5f041e 0xbac50f8aab14e2 0x2c1a306c5b905d2) (w 0x5f413181f514f2 0x2274306830f061a 0xd0400d83e90b72 0x18362d0875684c7)) (q (w 0x227435c81630985 0x227424c89e11222 0x98e1a0801b04c6 0x652337c1490ccd) (w 0xa9415188e901aa 0x1da438e86228d23 0x169234ec7310d0a 0x258431046a18362))) (q (q (w 0x25843ad46ad8c12 0x1ae435688530cda 0x55c2bf466d93ae 0x10ac2ec85a10c42) (w 0x1d52215c1630932 0x93c2ed83630b42 0x15fe44e834086c7 0x86401145d98036)) (q (w 0x1fc45058313061e 0x187c4a886628d5b 0x16e40a2817d0006 0x1b4e17583108d63) (w 0x1ab4505842b06c6 0xd042ec84b70d62 0x12dc4a5801b04c6 0x12721b1c9e104c6))))) (q (q (q (q (w 0x113c50f850512ee 0x5cc18981e30b32 0x78c55345d99222 0x16e41a080030626) (w 0x24442ec849902c6 0x1d3c497873e8007 0x24442ec81630006 0x10ac4a54003896e)) (q (w 0x98c25b80030afe 0x278400d83631222 0xb4435b81108007 0x98e31483408037) (w 0x54c31d43638546 0x5ac319442b82b2 0x16bc31c45d982b2 0x16bc36346ad8c86))) (q (q (w 0x10e446346b18d9e 0x115c24d44398b72 0x29c42df449b819e 0x544cd45bf802a) (w 0x1adc4ee82a48d8f 0xc3c0c28a8105a2 0x5343184185861a 0x57c32a46d782a6)) (q (w 0x10ea0afc6d70c66 0xd0c3c3443b8eee 0x18fc231873a8dc3 0x1c2648387a48de7) (w 0x181a363c7550d8d 0x1bcc1ed862d08c6 0x23c21edc4c10986 0x1e72316c967042e)))) (q (q (q (w 0x1bca389c65308c6 0xe5c39647098e12 0x1984251873c872f 0x130424a89948947) (w 0x74c3cb4661898a 0x198435c84c3092a 0x24bc3a747258482 0x125459584428e87)) (q (w 0x233430347538982 0x1d4c22b864d0ca6 0x1e8c1cb47438e86 0x130c0e9875a872f) (w 0x74e1208397098a 0x130425188f50f7d 0x128e430873e872f 0x130422184af01e5))) (q (q (w 0x27ec27681d281e7 0x12ec112800301e6 0xc3c0bb8a0683a7 0x27ec2c9818489db) (w 0x74c0bb84ed089e 0xd0425d82250006 0x1c4a0e9c30d061e 0x1c941edc3db092a)) (q (w 0x12ec11280030cc2 0x1ccc483877689db 0x13b40bb89f5030a 0x12ec112800303a6) (w 0x74e186830f0682 0x61422b817701e5 0x12ec3aa86430e7e 0x115c3a740f3861e)))))) (q (q (q (q (q (w 0x1c962d084ed8ca6 0x74c25b874301e5 0x12ec11280030682 0x13041e587448e67) (w 0x1ccc0bb89f5030a 0xc3c0e984b701e6 0xd0425d82250006 0x61612e843a81e7)) (q (w 0x3ca0e9c3db0cc1 0x29ec32640f39282 0x223c4de43cb8c62 0xc642ed86470cd2) (w 0xd0417482ed05d6 0x3cc25d82250006 0xbd40a9864687b7 0xf6c0af82f3147e))) (q (q (w 0x3cc25d82250006 0x10ee12f8af487b7 0x3cc330c2ed0681 0x78c481894c8e67) (w 0x1d6a3a1c1a703b6 0x1cbc24c875d920e 0x17fa3bcc4bb0e66 0x1304227859903be)) (q (w 0x3cc0d281a705f2 0xf6c3bc873313ea 0xc251864281e7 0x128e25d8499044a) (w 0x126425187250981 0x89400180f3096e 0x1302079c4bb0e66 0x1264251c4bb0e12)))) (q (q (q (w 0x1ccc11280030e13 0x2a2a392c0f30976 0x3cc39284b70932 0x12ec11280030e66) (w 0x55c0b4863281e7 0x182c0a9860682d3 0x57c21d816982d2 0x89400183db01e6)) (q (w 0x1c431040f38976 0x1d6c31088530e5e 0x19ec21589e287b7 0x12ec112800301e6) (w 0x1bec24a87368e4b 0x115c37e84b70dfe 0x10ac31d870f0e4a 0x89400180f30cf6))) (q (q (w 0x97435c40f38976 0x1cce4de80e88e4b 0x202a188c1770621 0x2d449f88630a62) (w 0xa94072800f1186 0x1cde13d8a850b76 0x1cda3bcc2eb1241 0x3b417e80f3044a)) (q (w 0x1df612783410852 0x1e26151850d0af5 0x1cb43a58a3111e9 0x165423a85268e5b) (w 0x74c4fd44758b2e 0x16620e9c6b9098a 0xa9415186b30a12 0xc4617a83108a13))))) (q (q (q (q (w 0xa8a3c7c44f0ef5 0x128a3c8c1a714ce 0xbb424c88b70b32 0x24b4536830d03be) (w 0x240c25d88a3118a 0x22fc28487888f27 0x1cb2284c5bb04f6 0xb4405a819b01c2)) (q (w 0x1bac53882eb159a 0x1e4c33a84bb0a12 0x2724375472d84f6 0x19d442e85090e5a) (w 0x66a284c27b0f26 0x218a06fc0df01c2 0xa9414685990d66 0xa8c0e081df14d2))) (q (q (w 0x9ec3c986750a12 0xbf407982250682 0x14263be815301da 0x1cb617e80f31189) (w 0x19d2252c2f50949 0xdcc48a467584de 0x9bc4a685270662 0x23140c9477d917e)) (q (w 0x1e6e1768a828f33 0x93a3d0c1ff0a79 0x2c53a45098a12 0x1cea3d1c011035e) (w 0x27fc376435d86ba 0x76c18647af8dea 0x1aea3dfc2a3117e 0xd342aa883d063e)))) (q (q (q (w 0x1aee53e867e869b 0x57a284c509143d 0x142435647df90be 0x1ff600a8b3a8fc7) (w 0x201e46882f50631 0x21aa405c98d0c8d 0x1bba40cc7f1100e 0x113c0e8472d8e5a)) (q (w 0x19341f2824b12ee 0x18720e8c5090c0e 0x18ac317861f008e 0x78c3e6877b02ae) (w 0x5cc40c83130482 0x58c262404793ae 0x2062023c6b9008e 0x46a40cc1731292))) (q (q (w 0x20640b186b90976 0x228c023844f0b32 0x74429582fd01e6 0xbe414588be808f) (w 0xc3c12f825d100e 0x11c356817d0626 0x1cb428482250fe2 0x187c1bf861c808f)) (q (w 0x1dec0ab862b0c5e 0x9040ed82a701ba 0x228c2fc831313ae 0x1f8c17e80f3044a) (w 0x16a08dc7e302e6 0xcec1c283ab0a5a 0x4c4093835906f2 0x41c06e89a3018a))))))) (q (q (q (q (q (q (w 0x78415382a3084a 0x6a428f81e303b6 0x17e418983f90112 0x5cc2dd88a310d6) (w 0x3cc25d811b089e 0x89439687e305fa 0x1dea02dc0471596 0xbf407988a302c6)) (q (w 0x6c4336408980b6 0xd1422a85f7054e 0xbf407988a302c6 0x22402d80470fc6) (w 0x21443b7405b8b52 0x2aac3bf80e907b2 0x90412f8185117e 0xc4445188d10626))) (q (q (w 0x89417e80f302fa 0x97c58482f88113 0x46e187831310ae 0x11c39682250112) (w 0x16a402d87e302fa 0xd72023ca1f0dde 0x97c208405b9146 0x4c62cf864a8113)) (q (w 0x194c17e80f3118a 0x2a8434f41858a12 0x18141528737051a 0x74613d89030f26) (w 0xf2c31f88a30261 0x1df43a1830d05da 0x194c328818503a2 0x142417e80f3044a)))) (q (q (q (w 0x443e24131808e 0x16ec30286750f12 0x9ec15288c5137a 0x11c3cc89030382) (w 0x61611282fd01e6 0x3d42cc805b0f21 0x29b415281df0626 0x89413d8903125a)) (q (w 0x22740c282fd01e6 0x16e12780470262 0x3d60a2885f0dad 0xba417587430821) (w 0x22743f8830f0626 0x4c444e86708263 0x16c0a2814d01ea 0x1e44323405b808e))) (q (q (w 0x3d613d86750c0a 0x3d2098c59d0c9d 0x3cc11281310f26 0x194c2c4804705fa) (w 0x11a07ac05b0a12 0x3d40a286d710be 0x19d428686ea81eb 0x231413d89030b76)) (q (w 0xa9c28885de8263 0xe5c22784550bee 0x16c07a889d0d56 0xbf40798047118a) (w 0x17dc22a877a830b 0x1e4418988a302fa 0x9ec4968a6d054a 0x162417e80f3044a))))) (q (q (q (q (w 0x3d444e818500b6 0x104202dc24f008e 0x7fc19241858cd2 0x16c44e816283a3) (w 0x22217ec04701ea 0xc3c18982e905d6 0xbf40a6889d0cd2 0x11c07a805b028a)) (q (w 0xc9c0204047943e 0x1ebc31c405b820a 0x3d61118aba8113 0x259a17ec2250c21) (w 0xa5c3b843278a9e 0x2ae08780aa86bb 0x1e9a1bfc54f0c59 0x156410f43858aa2))) (q (q (w 0xe5e2918438843f 0x22821d5c32b078d 0x2dc53243c78a9e 0x104613789328797) (w 0xd32212c5b91431 0x13ac0f5434d896e 0x10e627389b683d7 0x2bea273c17115cd)) (q (w 0x1fc446944eb896a 0x14360d38a688a13 0x742288c14d12c1 0x85c10741d19202) (w 0x194c52588c08a3f 0x2a8c344452d8d1e 0x128625086148b3f 0x15d22efc3431399)))) (q (q (q (w 0x1b442945f78642 0x18840a786428c23 0x53c304462d8d06 0x193e43c86328c8f) (w 0x19a634781470ce5 0x191e32781470c8d 0x1ccc00580110ff9 0x16241748743035e)) (q (w 0xa12336c2190fe2 0xd0c3ab4285834e 0xf761ee89e48ce3 0x297a355c13114d9) (w 0x6544d446ad8442 0x6bc0058011002a 0x155c52846d794e2 0x24044e1472d838a))) (q (q (w 0x1d3a399c55303f6 0x19bc342452d8a5a 0x14da0b1c1630c46 0x51c344466f8aa6) (w 0x28dc377466b8cd6 0x1db422a874e8e6f 0x1dbe17a87da8e87 0x1baa3b8c1470ccd)) (q (w 0x1df613d828d0cea 0x1dfe282824b0939 0x1e263c3824b0c4d 0x60c4eb877f0459) (w 0xc4c441804713c2 0x228c48186ab0362 0x1baa355c24f0efa 0x9ec48182350e22)))))) (q (q (q (q (q (w 0x28dc14681930b76 0xf9422141938d56 0xf960c986ee846b 0x27a2221c1930b51) (w 0x1bc40c186150b62 0x220c02386e90dc6 0x215c3ec82f88b63 0x46e51b830f0236)) (q (w 0x1bc4376851d0b61 0x28dc451811b0b46 0x110e1f281930886 0x1db40c18a970c5d) (w 0x46c441873d008e 0x294c2d48a371146 0xf940c984430f2e 0x11c0bd89de8237))) (q (q (w 0x97c4f486148887 0x1bb434986e30a3a 0xc3c17985a30482 0x110c42b82c90626) (w 0x28dc451811b1106 0x18ba164c19307ca 0x9042ed825f13d2 0xc3c189885705e6)) (q (w 0x1cf4023876d02f6 0x220c164879714a6 0xf9408d8a371146 0x1e6408dc193068a) (w 0x16ec2ab81308327 0x4c446286ee8263 0x182a08dc11b0326 0x191c327865502b6)))) (q (q (q (w 0x56e13c8a9a8263 0xb3a0c9c25f0615 0x8c653982a30462 0x2b6a164c27d1535) (w 0x65c52f434580f2 0x110e16087bc87cb 0x16a621585d90cf5 0x29c051805d030d)) (q (w 0xa3420886ea8b63 0x21ca208c27b1116 0x16844fd45d98582 0x2b2c19246158e26) (w 0x191e0dc8902864b 0x22631c82c10111 0x5c6060817101f9 0x19522a4c5490cf5))) (q (q (w 0x5962a4816502b2 0x1a222a4c15909d1 0x1a5a31cc70702b2 0xf405045498a92) (w 0x1a4e1b283548c9f 0x3fa1a2c5530689 0x104419246ab8312 0x10464f586fa864b)) (q (w 0x1c12376c0bb149d 0x1a64255470582b2 0x1df60a8863e8e23 0x16641518a0f1075) (w 0x160445c479182f6 0x9f4206857a8f27 0xc8418e84448f33 0xca418e87b48f4f))))) (q (q (q (q (w 0xd761ae8b028653 0x21c23d7c4710f4d 0x1f6634c8881108e 0x6860cd81a107c9) (w 0xcea1f2c1f91061 0x22ba390c7770e42 0x5c4d2477784d6 0x65a3edc3230642)) (q (w 0x15c414c47e383fe 0x1b0636086c88ffb 0x201e01480250895 0x18260aa814b0c11) (w 0x5a43228ab50d09 0x20660ac86fe82d3 0x20c638081510c89 0x199240cc8190d05))) (q (q (w 0x19ea419c6830296 0x20f632e863b028e 0x1bfa318c1510c61 0x5644834851935e) (w 0x217e0a886f890b3 0x13841d386990961 0x13c452248618cbe 0xcbc19884aa90e3)) (q (w 0x21e640c875090e7 0x197c27083a70e21 0x22264c687628e23 0x8600480b70041) (w 0x1362446c4dd1149 0x13c4375488f87e6 0x92c41548a1835a 0x229e0a989068497)))) (q (q (q (w 0x223a455c2670625 0x52c318488f82f2 0x1cbc1ec875a8c63 0x1dbc51a8a70915b) (w 0xa9245bc17311a2 0x1872228c2a708a2 0x22e637d867f02aa 0x242a1a5c34b0f81)) (q (w 0x1f0627881a909e6 0x1c04333814b0d09 0x2064483416582ca 0x10f428946678eb6) (w 0x16e427884f30d36 0x230607089088d37 0x26aa1d7c3af1119 0xd24479844b0056))) (q (q (w 0x1eba446c54f09c2 0xcb456584ab0966 0x9ec45e432d8656 0x57432a47af90fa) (w 0x57641e86310c66 0x11a6259841708d1 0x14ec24883af0acd 0x42c03b822b03d2)) (q (w 0x1e2c5298249143e 0x1cf4339879d0e1e 0x22d41ff85a10a0a 0x220c259849309a2) (w 0xe9c1cd83410fce 0xfa443084690962 0x2822085ca0f095a 0xbf411543af8966)))))))))) (q (q (q (q (w 0x42c1d7449193ae 0x283c256886108d2 0x1acc15243af87d2 0x11cc221865289a3) (w 0x14143ce870f1412 0x1f9c44184b30b42 0x12c41d3839b0682 0x12b41f4886108d2)) (q (w 0x1c3a085c10b141e 0xeba221c6730296 0x12b4085815d08e6 0xebe0a586828217) (w 0x18c60858b110ec1 0x1f9c44183af12e1 0x1d6c25883a70736 0xb94318886108d2))) (q (q (w 0x1d8437386650dfe 0x12b450785410216 0x12743bf89e88217 0x194a1d7c5050306) (w 0xebc5048473133e 0x1e2c52986dd036e 0x141450f873d0f3a 0xd043f388830b42)) (q (w 0x11a4258839b074e 0x12b42598a0f0236 0xebe1f488610216 0x113c23988a90c85) (w 0x6dc1ed81831412 0x1b3c3f3851d1106 0x1b9c3af87570eb6 0x46c1d3839b075e)))) (q (q (q (w 0xfa443084690962 0x12cc50785410216 0xac436c410b895a 0x25c434543af8c9a) (w 0x7fc0888b308c63 0x8ba359c5410fa2 0xf6a0c8c6d90322 0x16843ab86cf036e)) (q (w 0x1dfc414862e8eff 0xc242cc81e50322 0x7d4088820f05a2 0x1e444eb87d103fe) (w 0x7a444186b30306 0x15b429a853b0aa6 0xe9c2cb85830ae2 0x103442384b11412))) (w 0xfa4430881108d2 0x12cc08584710b26 0x42e2a08a0f095a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123160269013145),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,846779546229506194),(14,515043509127709532471063355532),(15,900812294585450633),(16,569517707998579937309007175827),(17,8412557569709464420508),(25,1004422028345139366),(28,65289410570967669760229511),(31,7822338328240803946633),(34,6899861494274374975636),(35,106115153797167),(45,534850550014494001255939178630),(47,13825171534),(68,614087779583049866617788309562),(69,117659959230615),(71,130857454854339),(72,100617059377302),(78,71334740848004539675189385),(85,102815948316811),(88,116560246309013),(100,14967038030),(111,1022435325195247754),(115,8781713157805590560972),(116,1026919683100868776),(121,1004403328727646255),(122,1941645),(124,8966081488009433268358),(125,8781708649256751546509),(132,1490998),(133,8966113033551816966300),(137,12483526811),(138,8412728724089973891266),(141,136354341593271),(142,12885925952),(144,8966081492959718686858),(152,85772108693537),(173,118210050842771),(174,105563586494497),(175,85772108308513),(177,123155772473377),(178,123158188490785),(180,123155504037921),(184,5792966772361025167496),(194,810742502202245148),(199,10994736881380184383498),(200,5050770654682537489074651494957070),(201,869298093518225553),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(206,7896048723000072126550),(207,873791246241448070),(208,8781708631660605554822),(209,873797843311214726),(215,107214464712872),(217,12214558774),(218,601709890642780653209114591366),(229,10470252679),(230,1035923583082487942),(231,1035927981128999046),(232,71939757079058826493313158),(233,9150512885655724105760),(234,10470006812),(235,846779546028318867),(245,297137347494716228791800496162),(256,837765199746654346),(257,1076485117055426698),(258,4827792911429812183138106617438374),(259,1572928),(263,1026919682631098536),(271,932341341542989959),(275,130845172359183),(276,1103507265045233832),(280,564557484327561832542917460136),(282,648580475258642513),(283,55012618834602977764950150),(291,563001085074472992),(293,4169428061659701846030),(294,9187577550176570228888),(295,242),(304,515041091202301341315915432076),(305,1499315),(306,105564995960976),(307,136903694622889),(310,2312442300355490579888528234397714),(313,846779546430816403),(320,837769598330101906),(321,15705309280),(322,136905439453353),(324,9187573052623585460403),(326,15705358563),(332,9187577560622870315190),(340,12483518599),(342,123617129618052973334986786),(343,16376283314),(347,80273610948699),(350,136904030486741),(351,13825949774),(353,66498483964537087903039633),(356,133605092679827),(357,99517682008208),(364,436884901942657053),(365,562985691509030944),(366,1523824),(367,534850549461091679044518412422),(368,16712114389),(369,8781492448434943303822),(371,62871559003799853940744332),(382,105562780344367),(383,6678442016945168629896),(392,106114483200145),(394,12886425664),(395,123158188392481),(396,1026921332435419304),(397,864776897878687776),(402,614091710215434752724690944134),(403,1094503917571096746),(404,9150657044280147460291),(406,133605495595203),(415,1103511113872875695),(416,186),(418,1058442681200550027),(421,68916963040788673559994503),(422,69823878775441777262977166),(425,963883583378350214),(426,1035941177416278150),(427,4665506392969185958954794556178566),(428,1035945575865442438),(429,1035923580128780327),(430,963870386016411671),(433,1499302),(435,1094503917571219657),(437,905332938320978086),(438,16711819465),(447,1094503917571096749),(450,8670969627573977489550),(452,113263389532298),(453,128656552321162),(454,128656686538890),(456,34155733482334573792854047),(457,963870381855465495),(458,73451025250240728564809863),(459,9187519004481060266153),(462,1071985919098724522),(464,8781708649255543324826),(469,71032878404550149388493005),(471,819738702581866553),(477,1121529913113510099),(478,7158183480145871257746),(479,72241619729702993593491616),(483,73450914556265487358607560),(484,936862535504150670),(485,103366643605651),(486,8264983604474263158880),(487,71939277558301695017074823),(493,927820694115704870),(494,4169428079254035374094),(495,9187451442787652133043),(496,69823805015486530030190735),(497,8670987650768647307402),(498,569514986882342018429739950214),(499,68917073730263064254103705),(500,234),(501,130306155225248),(502,8412670175645416308881),(506,927847080649941007),(508,123159329751184),(509,134702725243019),(514,1024112),(516,999917329071677587),(519,117661972979858),(520,8486466157489234174016),(521,3837386685927263756335),(530,8228121655819296432294),(531,134702188167317),(533,864774697848676383),(540,70730536080009972552138919),(541,106114214764689),(545,864776898683871263),(552,1121522766287659158),(553,71335294344913888814252206),(557,9003105606937009897652),(559,15705047104),(562,12885647424),(565,9187505488733838868674),(567,8412728726839155589314),(570,1121530463070642344),(574,68917073752787108832157841),(581,8966135550998989988018),(582,136905507012789),(584,927847086018650154),(588,15033663581),(589,3579078225696647274521),(590,1179664),(592,12483428368),(593,9150512885652569948192),(594,8412584596254762442891),(599,508960090112655377),(606,6936818038307289350166),(607,436899197539835933),(616,119311173083314),(623,8191286726563405881489),(625,134706416484532),(626,16242229475),(627,68917073752772812697968785),(628,80273610948638),(629,616563056637867653262143127709),(630,963853891463290969),(631,4929214864178786508055403566620806),(641,124801482539046),(642,112),(644,1121529363558727847),(645,128106460790951),(646,9150679563924799938729),(647,74962366992199753001443526),(648,436899197002965021),(650,1121529913449144499),(655,1067478468093370536),(659,128108541313192),(660,136355079848104),(662,8486466157486550253656),(665,1089970077414260850),(672,59),(673,918845935957803149),(674,4624946529753612201201024460103825),(675,13429788191944845393964),(676,7084207325725359611937),(677,15906717868),(678,15906472108),(686,66497856824778177679360139),(688,130299712045136),(693,1026919682966642856),(703,12953297049),(706,136355885252788),(707,3800470679781707800623),(710,1049464069583937707),(713,16711983320),(717,1121520015226888345),(719,1035941169831927838),(722,927820691297132582),(723,4169446095851568226321),(724,105563317608481),(726,128657894359136),(728,4543774792309250173201555955736712),(730,1116992773347090489),(734,436896997308817433),(735,8966144558197707735208),(736,133605830926517),(737,963869287847886934),(738,15089887040847405711394),(739,8228216246803560079508),(741,14647165183078376472610),(742,8228094636420488282251),(743,123155772309537),(744,213862662881379),(745,554659404400728894321374011424),(746,927821796849270862),(748,4464621029226963279897),(749,98967590600828),(750,106115489980585),(751,4169428079254035488785),(752,1103480874954039442),(753,4464621029227030569039),(754,15052993570294320398402),(755,71939498851661743459262606),(756,564568668182809485254904529056),(757,1094501715594895529),(759,62870046276201970373058696),(760,80273610948720),(761,702641815480746012),(762,968389381894357081),(763,134156727894211),(764,869290396869722256),(766,927820693310414895),(767,12550856870),(768,1053922586415644778),(769,436897547668414481),(770,106115422896301),(772,702640711069343775),(774,15436062822),(775,8523350641186648252554),(776,508932598966509585),(778,136349643186265),(780,102266662387880),(781,3948067152569081397327),(786,71032620078056829302931594),(788,12550856883),(790,83572548124705),(792,292766964282294302),(794,684627416971264024),(796,1035933474257379361),(803,1094477526070583465),(807,62871558931738411075223692),(811,1099011914909532372),(812,106115422855328),(815,73450951463264434129584322),(816,12953559197),(819,864744460943835215),(820,85770228736025),(821,1035913683047555097),(822,9187347847351838892209),(823,1062978719843737770),(824,1035877398157582407),(826,8633945524040772264110),(835,98967590600734),(840,873798944970449034),(841,1035942827086372998),(843,864771402066083904),(844,133605831188693),(845,1094501718413795543),(846,1008919575893114954),(847,1121529912374952103),(848,927833342123311151),(849,80273610948698),(850,1008886590141939808),(851,133605831123122),(853,4543794599349140874029354768793736),(854,8781717661405217792170),(855,123617277192009961460531234),(856,12483739702),(859,103366643826827),(860,113259362132049),(861,927794855726546974),(864,9150449851754151936057),(865,1053944579265749130),(867,98967590600794),(873,869297544030847121),(875,589329282578602936880413900968),(877,4464621008333423632416),(880,1035889492785487943),(882,14362820694),(885,1117026313418735794),(886,133605830647955),(887,1917114),(889,9150512885652569923662),(898,58035080944080237218766879),(900,74961665885279326057537568),(904,73450914551758039910301890),(905,1116976278793887833),(910,508950193568473105),(911,127005875183751),(912,116561924391024),(913,1013431975707648145),(914,7600927850414807457873),(915,601675432936124829964601581606),(918,9150625516330956480680),(921,1058449279075877039),(922,8486430115490425069607),(923,14899691695),(929,1008923972597653593),(937,648571678762926112),(942,436899747430260768),(945,1008905284121591904),(951,869290946961080477),(952,8264843959342521901081),(955,806210857443991574),(956,8966176071850697089197),(957,927820694585802784),(958,7600743148397011410975),(964,1035907085977919535),(967,977394378501529632),(969,1121529912979284181),(972,1094498968694874259),(973,869297544232149137),(975,216198623455862801),(976,8781708649256550097035),(977,1026919682631073959),(978,1117015863091658841),(979,122060287959235),(980,1049465722005545138),(981,1094503917638443206),(982,8412692696941886718105),(983,614091710215610409055291891886),(984,94011465785382),(985,130857723322563),(986,74962182506742967994745030),(987,1058448728514674830),(988,463901001410535466),(989,1094478076094898346),(990,508942495779250208),(991,8486371572000851640494),(992,1071983720276607150),(993,130857387450534),(994,116009685147786),(995,8965991420966902775942),(996,109962371203209),(997,544997684231733304),(998,136904768675993),(999,963850593868234838),(1001,195),(1002,707150362641645626),(1003,80273610948732),(1004,614091710510798855430001631432),(1005,133603750527158),(1006,9150548936445525671993),(1007,7121285473553336770593),(1008,8781708627814328426662),(1009,8670843515787013144710),(1010,122060220686486),(1011,1062978718233223343),(1012,1094504467595583658),(1013,15973753039),(1014,1035947225669755014),(1015,103916131229862),(1016,2040037),(1017,102816619372691),(1018,1071985917487980717),(1019,15906513068),(1020,123159598211216),(1021,4464575984431777832985),(1022,75264598447100660375011507),(1023,544999332425170969),(1024,6494024117452704669832),(1025,1035927975893524519),(1026,103366643761203),(1027,999917878961627271),(1028,94011398602766),(1029,58337017233059922631131160),(1030,252231818252902425),(1031,91816133935174),(1033,98409981984790),(1034,396364601467592729),(1035,71939609680754860903292950),(1036,105559626563617),(1037,7121280980950436905116),(1038,544999332492271641),(1039,463901001343385614),(1040,1071985919098314891),(1041,1071985919098216587),(1042,544971292731113504),(1043,864757652734271518),(1045,463901001410535438),(1046,252231819058208793),(1047,1071960626908471438),(1048,8265006119719660691487),(1049,85767947296801),(1050,8633918497494601515146),(1051,8302030247994227081244),(1052,8412526040113757782171),(1053,128108541313191),(1055,1026942225639629000),(1056,999917328870744214),(1057,864790646137094288),(1058,9187505493132019597506),(1060,563012083009781840),(1061,977398780709625990),(1062,544983389170819097),(1063,1013431976446238880),(1064,864774697849143329),(1065,508932598966394894),(1066,1094477526070542490),(1067,12953428128),(1068,4169401060405050613791),(1069,1121520017039089872),(1070,133603213631638),(1071,878307482668359705),(1073,1094498968359362743),(1074,1099011915513651410),(1075,589330491430180655571722166286),(1076,508960089509019662),(1077,106115489833113),(1078,8412728726838417309849),(1079,134702725243050),(1080,1071985919300059340),(1081,15034196169),(1082,436896997308571670),(1083,3800466176182080233497),(1084,123158187950113),(1085,1040449725517127830),(1086,1099011914909311159),(1087,508966138500882511),(1088,1117026313418997970),(1089,1425454),(1090,396364600662482969),(1091,396364600662482975),(1092,67706967116343191293632608),(1093,8966176068551893532811),(1094,4929207435329477451757677033472174),(1095,8302034751047320445073),(1096,563003285842886688),(1097,106114214789265),(1098,463919145969901590),(1099,563003285641101341),(1100,100617260589203),(1101,1094503917571113162),(1102,106115422724249),(1103,5903647236803349586055),(1104,136355751174322),(1105,15772401871),(1106,544997684231815238),(1107,4169401060405050335257),(1109,1121515067424448672),(1110,113256207958097),(1111,544965794837241878),(1112,67103352950441142543122578),(1113,123708011675801),(1114,569519521424225367597751271618),(1115,1022423230030520473),(1116,927847086018904097),(1117,851278747542053002),(1119,1035928531555958952),(1120,8191327264457543311495),(1121,14161469587),(1122,15772475614),(1123,136904701575337),(1124,1121529913046130869),(1125,589329584920792352575284904130),(1127,75264598393051414915244183),(1128,106115020071065),(1130,1121529911972389045),(1131,118209782366361),(1132,85772310036623),(1133,15772426447),(1135,391843957598208031),(1137,74962366992199753001402566),(1138,544757697290793403921059741836),(1139,292764215570333721),(1140,12282380423),(1141,9187550532427432255689),(1142,74962366992199753001500882),(1143,564559297937638673671957897362),(1144,1094504467595583690),(1145,1071983720075436198),(1146,508960090113040416),(1147,136355885252797),(1148,8523395679932774531207),(1149,4464621029226963197977),(1150,846779546028187787),(1152,130857655886011),(1153,133603213631654),(1154,65289816489413132611166344),(1155,508960090381475872),(1157,71939646596776408078729384),(1158,16712106073),(1159,1121523315976560841),(1160,106114214731921),(1161,9187505488733100589209),(1164,134706416484541),(1165,1121520016703463627),(1166,9187568546275514810568),(1167,136905506881717),(1169,4612194984016132972623),(1170,1094478076094898330),(1171,1121529911972421813),(1172,53199119357155448965939336),(1173,106115422879917),(1174,8966153550553756844200),(1176,71939757254709658328088714),(1178,7969889740291080093831),(1180,8966117537701804040339),(1181,1121529913046376658),(1182,851282596369686674),(1183,1094477525197996179),(1186,15973671119),(1187,73449401725068866288173190),(1189,1753174),(1190,136905439903924),(1191,136355079987377),(1195,1040428282691272873),(1197,128655075008566),(1201,1058448728716075162),(1202,4612231007314720849945),(1205,436896997979717657),(1206,508942496047562769),(1208,508942496047685664),(1209,8412728729037172129949),(1212,842272647530389658),(1213,133605831155925),(1214,8781442908838773792903),(1215,1094503917571219669),(1216,119311374639250),(1217,71939720181062681064751242),(1218,8781695141208057569449),(1219,8707921671312779993227),(1220,1094478076094881962),(1223,1094478076094660755),(1224,8117414157133615882380),(1225,70427603630808318149271692),(1227,136905574105255),(1230,67103352950434546278785162),(1232,864795044317896860),(1234,8966135548799832473746),(1235,4612194960923368349713),(1237,71939609680754869359984774),(1240,1116954837042126938),(1242,7969889744139572134023),(1246,1876088),(1247,4169256924873861890073),(1249,71938244450550581296488618),(1250,1071983720074961031),(1251,508942495175229454),(1255,71938244450550581296488621),(1257,436899746691678225),(1258,79170139185167),(1259,113259361722383),(1260,563003285641371677),(1261,102816283992218),(1262,85772310077578),(1264,1835104),(1265,864744460675186720),(1266,463918595744325646),(1267,8966189605742276296870),(1270,1008868444844187680),(1271,8966189605742343676070),(1272,121510397894802),(1275,58032903917492130325921817),(1276,9003105614084372316335),(1278,15503966383),(1280,8670987641421523443850),(1285,106115422920864),(1286,8781708649256550097071),(1288,1013432525933666450),(1289,8412728724089973784721),(1290,1071953480082710663),(1291,1004399485672153223),(1293,114912791191690),(1294,1024030),(1295,30),(1296,134705611301043),(1297,9187550532427431927977),(1299,614090199095229372318837227688),(1300,71939609680742224103784590),(1301,60150922525369571753476231),(1302,7896161342680993431751),(1303,1523742),(1305,1053910488633172043),(1306,106114617516192),(1307,15772401839),(1308,117112015798416),(1310,1071953480082833547),(1312,1071984816164249742),(1313,58639839069350577686372486),(1316,130857656164558),(1317,1035941172315086919),(1318,12282093703),(1320,9150657044280012767398),(1321,1117019159747502185),(1322,1099011914909589718),(1324,9003105614086855344295),(1325,8265069165717538734161),(1326,869287097797943326),(1327,1071985919098454186),(1328,9150639029324163661929),(1329,62871780364736984255660168),(1333,68917073748281861346967709),(1334,8966153550553756868782),(1336,124806650757288),(1339,106115422871725),(1340,914334090999971996),(1346,133603213631623),(1347,8412557571358731862166),(1348,8412557571358731853959),(1350,9187491977930661314694),(1352,842270998262898835),(1353,1058470170803429546),(1354,8670987630975357599883),(1355,508963937799495697),(1356,1071985919098495146),(1358,127005875388591),(1364,123708011577497),(1365,927840490828922958),(1366,216198623187427345),(1367,1008919573410086987),(1368,963870386016215063),(1369,391843957598109727),(1371,3800421135787424604191),(1372,292766964819157017),(1374,7932973744041330139274),(1375,15033909344),(1377,355810761995763743),(1378,70730646359605113329934350),(1379,837769598330101899),(1380,1035911484024561697),(1381,16644989123),(1383,1099011913835569335),(1384,8191327264458147258515),(1385,8781442908838773768327),(1386,851242456342454304),(1387,7896017208799139078230),(1388,123315045737123898500644930),(1391,136905574064281),(1392,9187573052624927580329),(1393,1013428677307007121),(1394,564568668182813981154997411985),(1396,8191318186330660544543),(1397,1094498968627724434),(1398,1035927981732978822),(1400,123708011675805),(1401,564568668182813991052883787921),(1404,4169428075954896773158),(1406,616563056637872157411526312093),(1407,963823652343128097),(1410,601710798849972047855851192454),(1411,1071985917487882413),(1414,616563056637872164009267445920),(1415,963817603619627037),(1417,544971293066715168),(1421,136347495702621),(1422,6936818042704866172942),(1430,1008892084948238368),(1433,8265145765398272155791),(1434,9150404794861318774800),(1435,2031736),(1436,8781582520977380917383),(1437,7158160957197448724614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575931,get4 s2575931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a613a81ed01d1 0x251a256cad11161 0x11a416844b191fa 0x4340cb446985a6) (w 0x15b63dd892500aa 0xfd4383882b0d91 0x1ace086819a8ae3 0x14623bfc03b020d)) (q (w 0x1e462ab8351038e 0x1f1c0868197059d 0x12c647e84b10fa3 0x1aca408c5571445) (w 0x43c3e846b3821e 0x20a605580108fa3 0x134613d84d110c5 0x124c36f88590cf1))) (q (q (w 0x19e637486f10dc6 0x1b7e1f484b3146d 0xc0c12082d71385 0xe9c1cd87e68dc7) (w 0x1db442c868e8de3 0x1684282883d8e1e 0xbb44e148478192 0x9d413f884711de)) (q (w 0x108c20e8579116a 0x1bc42558871082e 0x154c36f88730e22 0xfa4085849303f6) (w 0x29ac44648478682 0x153c27087c10fb2 0x55434447c18966 0x6dc15987268fb3)))) (q (q (q (w 0x1e2c36e879d14a6 0x220c2d085050e1e 0x42c1f488470f82 0x1c9c1768af08e4f) (w 0xc92393c10b0682 0x25cc49c88c10d66 0x231445087af14d6 0x12cc253872704f6)) (q (w 0x211c1a083e90216 0x105c20e88b4864b 0x1b4442c8676883b 0x1cf2393c6cb0db2) (w 0x124c2d08505107a 0x229c32947af864a 0x1684282876d0d1e 0x227432947c18192))) (q (q (w 0x1cf43b6868f114e 0x124c41ec5a10a0a 0x42c1a087af064a 0xcdc19c84aa864b) (w 0x105c2118ace8673 0x1ebe17683bc8847 0x22c2423c36d15f9 0x263c16885310ffa)) (q (w 0x4bc091817505a6 0x211c25985bb08e2 0x11c42c989730966 0x42c1f483250682) (w 0x215444581968247 0x23041a0856d025a 0x164c4b981231272 0xfa408584b308e2))))) (q (q (q (q (w 0x6dc36c4123864a 0xeec45a412f8f0e 0xeec3d8853a8777 0x5ac48347878492) (w 0x194c23c878682d7 0x1db436e81b702d6 0x141439e870f0f16 0xe9c19284930b42)) (q (w 0xd0437888830736 0x21cc388841d0956 0xd020b5c3e90246 0x42c249816b107a) (w 0x11ac15e416b8246 0x1f0215ec3390956 0xd0415e86f10006 0x48c1f483250926))) (q (q (w 0x150433c416b82d6 0x1f8c29d43398246 0x21741dd893901c2 0x1eec096885481c3) (w 0x16ec07084d10a62 0xe6c1d388730216 0x1c440b584230956 0x3861f483250246)) (q (w 0x14e4542815b03a1 0xe9c1cd80e10b72 0x48c19c84230956 0x37a070c16b07d2) (w 0x14d429c845103fa 0x154c15e83a70736 0x4b637480471106 0xb24096827b0f5d)))) (q (q (q (w 0x48c388816b01c2 0xfa40858541064a 0x6dc44783da81c3 0x1b7c44686bf0eae) (w 0x42c2598a6b12e6 0x384367875507d2 0x1cbc24986668247 0x4b609180e10ea2)) (q (w 0x48c3a888a70eb5 0x4b444e86830c86 0x1b9c397810b0926 0x1a8a091c54101c2) (w 0x24e446087d51116 0x1d542598a6b12e6 0x21443ae412d8dce 0x1d4413d849311ae))) (q (q (w 0x48c085812d0e5e 0x3841f485410dce 0x12ac37886bf008e 0x48c211812d0ea2) (w 0x42c1f480e10dce 0x55c4e940e18a82 0x48e51e87c68217 0x182432a81610c15)) (q (w 0x56e3718306825b 0x58632585ab0c85 0x1da431185a70d09 0x1eea0b5c7510ece) (w 0x3820e8c92500aa 0x12142cc40e1865a 0xc9619185f6857b 0xcb6558835d0ced)))))) (q (q (q (q (q (w 0x1d220e7c027039d 0x1b3a19cc37d158a 0xd763ab873f0826 0xdf6366882b0e8d) (w 0xeee0fd8a791525 0xf6e22e84610bc9 0x111a20ec0770769 0x392010c021096e)) (q (w 0x7aa211c007001e 0x113c26241d983b2 0x3dc2f7813a83d7 0x1dc1db40f781e2) (w 0x5fc43684da88a3 0x118603c82e288bb 0x662235c3ff159d 0x2a42249c21f0106))) (q (q (w 0x155c28c427984f2 0x11ae2be846a8957 0xeea079c0f30e01 0xeee25a8a0111fa) (w 0xe220dac7d10369 0x16d436044d18736 0x14ee3d387148a63 0x1c043688ab90c89)) (q (w 0x14d41cc80e68b4f 0x17be0a888e68bcb 0x10922fbc60d0f15 0x17c39744258372) (w 0x144a304c4b500bf 0x17921b2c8cb06ca 0x60c18945618ac2 0x17040de80108c1b)))) (q (q (q (w 0xeec0298a95105e 0x16e4270832707c6 0x28a2029c1fb096a 0xeee2dc8a5107c2) (w 0x18321f0c4810a4d 0x2264090466784be 0xce41d9412184f6 0xa4c14585788673)) (q (w 0x1774118830c8517 0x8c60d682e914ee 0x2c52f85ab0c01 0x29c410780150022) (w 0x16ac3b946798d8e 0x1b1c33c833710e2 0x12e40c08856866f 0x1a8e58786fc8cf3))) (q (q (w 0xec02889790b85 0x1afe02e80a9014a 0x282a360caff0e81 0x170a366c6e5028a) (w 0x1b9436986cd1126 0x1a8e35186cd828a 0x290c09c809301fd 0xbbc3bf85c28127)) (q (w 0x1b940a287150126 0x21b2049c6a30cc6 0x23236fc4c70586 0x1f3c06080450126) (w 0x198c0a281510c82 0x1b9437e86810d46 0x12a416140938d9a 0x132456b82e68587))))) (q (q (q (q (w 0x4e409d82ef12e6 0x3fa173c7450e2a 0x25cc09b803d1486 0x117404c81068dc7) (w 0x1b9417386e30133 0x2ba438a87450dbe 0x19043e780c10586 0x1b3437e868102a2)) (q (w 0xb9e0a286a30cc6 0xb0c3a287150131 0xf2c07f40998182 0x2644b98137007a) (w 0x1f3c06086df0dca 0x1a8c33181510c82 0x2ba438a8745028a 0x26636686fd0d02))) (q (q (w 0x26409d84c904c1 0x11436f809305ce 0x1d1438a87cf0182 0x1a8c33186e5028a) (w 0x5443208ae9096a 0x11636686fd0d02 0x4ec4b9803d020d 0x5143a287150dbe)) (q (w 0x198c02e81510c82 0x1bf43408ae90d46 0x1f2c3a3403d8d9a 0xa9c3a687dd0a2e) (w 0x113c07b84851096 0x144169813509b6 0x76c0f181e10142 0x30c50985c30d7e)))) (q (q (q (w 0x174055803d018a 0x5143a28715008a 0x1a8c33186e50e96 0x54432084b50b72) (w 0x1b3437e868115d2 0x293428b837c807b 0x136c2428045929e 0xa40358ae90b72)) (q (w 0x1af40548241004e 0x284c01a80a100fa 0x1a040a88641018a 0x1a8c33186cd0dfa) (w 0xf40a287450e2a 0x24c41b81048127 0xd40a280a1004a 0x19040628a13007a))) (q (q (w 0x1b3437e868102a2 0x1d1438a86a30cc6 0x194099845c8127 0x1c540628a130126) (w 0x190435186630e8a 0x1b3437e868102a2 0x24c36f81068127 0x544320803d006a)) (q (w 0x1d1438a868115d2 0x198c36686fd028a 0x132c083403d8d46 0x190401a8ae9028a) (w 0x67437e868102a2 0x1b943518663007a 0x9407e40938d9a 0x24c22e80650142))))))) (q (q (q (q (q (q (w 0xd40a287450e2a 0x1bf434081510c82 0x1a8c331803d033a 0x282049c6cd0dca) (w 0x132409580ff004a 0x2ba40a28093106e 0x1a040a88641006a 0x198c01e819d0dfa)) (q (w 0x24e36686e50d46 0x90424280450d79 0x1ac03e8029004e 0x284c05080a909b6) (w 0x24c06281250252 0x5442dc8641006a 0xf40ce868115d2 0x1b940a287450e2a))) (q (q (w 0x1a8c33186cd0dfa 0x9e36686fd0d82 0x55437e889d0dc9 0xf6013861f0d02) (w 0xf433181490d01 0x1a0201ec0270c3e 0x187c01e8641029e 0x157c2624027804e)) (q (w 0x270a01ec58f060e 0x1160f682eb04a6 0x122a049c0030911 0x1cca04cc2750b82) (w 0x8e207bc221043a 0x17ba07fc23b039e 0x154c0ad41258492 0x7ec146412b83f6)))) (q (q (q (w 0x96c1894135859e 0x73e30485ba833b 0x218a129c4e107c5 0x240c0e287c5051a) (w 0x1bfa12dc1f903f6 0x12d426b42619066 0x120c41f82a787de 0x23c412742e795c6)) (q (w 0xfbc17383ab06fb 0x2b8c43683a708e6 0xb9e1f484b508fa 0xeae01182e91165) (w 0x20aa215c42b0e01 0x19b4189445d80d6 0x1164442447d861e 0x1b6036824a8917))) (q (q (w 0x502125c0d30861 0xcbc1a545c18836 0x8ec0ed87b68697 0x23622e1c1fb0aa6) (w 0x2b5458e40bb8176 0x14743ad461f8492 0x198e22788f48c83 0x19b63b688690e79)) (q (w 0xf7a340c2d712d9 0x2534293833106e6 0x2832137c26f04f6 0x1fdc2f243738aa6) (w 0x54c32443df8b72 0x10aa351c6890eca 0x10ae322868502a2 0x126c32446bd8b52))))) (q (q (q (q (w 0x1d5c34487470eca 0x18bc38e873c8d7f 0x5e458646c18f2e 0x150a366c9730e46) (w 0x158c18d4543873e 0x1e5c124870e8637 0x1ce44b886fa8dbf 0x1b9652d87688dc7)) (q (w 0x27c18b46f18d72 0x12dc07246fd828a 0x20841d047118006 0x14ca1d0c5b903fe) (w 0x7ec33745338b3a 0x8c40dc83188b3b 0x220c02389e08463 0x18a415186050462))) (q (q (w 0x13c443e85328cdf 0x1e0c0d48605035a 0x6a6314866f09ee 0x13c62dc894501c1) (w 0x1992299c1a90681 0x1fc418c466f912e 0x1c562c98af28633 0x220c309855705c5)) (q (w 0xb8e035807700de 0x2baa0ecc36103b1 0xd8613d88631186 0x17e238ec8450b31) (w 0x1bba2fcc31303b6 0x220c0238abf11b6 0x1692023c737057e 0x182429945a58bfa)))) (q (q (q (w 0xa141374047808e 0x9be18687bf14da 0xa8a0d4c1a9008d 0x1fc453b86290462) (w 0x1824023811b050b 0x182408d46ef8352 0x73c0d447378352 0x155433a8508839f)) (q (w 0x18240e785a51146 0x11f40c186ef1106 0x1cdc2ff81b10352 0x228c41a41cf808e) (w 0x2a342d28423016a 0x1814152869f08e2 0x6c40e7827b150a 0x11f42cd81830bfe))) (q (q (w 0x182437788830e6e 0xf2a023c0470352 0x19fa05ac2790426 0x25c444141a98efa) (w 0x66c1908862839f 0x1eec1e58423832e 0x2d410188628797 0x217400782790172)) (q (w 0x15642aa88be816b 0x80e13d81a500be 0xc944fc8a590399 0x7360d382930fde) (w 0x3e605a827b01f1 0x3e42cdc10f05f5 0x16ec0e68203008e 0x11c2cd40f984f6)))))) (q (q (q (q (q (w 0x9ec2dd81cd0406 0x15640a881ce8b37 0x17c427485d50c6a 0x3e406e859b0d2e) (w 0x21742dd80b5008e 0x1e7c30b40f985ae 0xbf40b483050cf6 0x11041e483ed022a)) (q (w 0x37457541cf81ca 0x15dc35384f7039e 0xa34441855b10c6 0x164009888b03f2) (w 0x21540f4842300a2 0xb5c05a804701f2 0x14613d85bb10ba 0x1442aa85eb1555))) (q (q (w 0x16ec101827b039a 0x2a141e54051950a 0x14642e805103a2 0x187a07cc0d31129) (w 0x6fc2ff41cd80ee 0x73e0e883ca837f 0x74637f82610605 0x16ea101c4f50a3d)) (q (w 0x52430b43cb816a 0x4b6096865d0cf6 0x29520a4c54f13dd 0x5f40c9444189e2) (w 0xb0e0bc82c28327 0x267227ac5571309 0x5fc173451f8f4e 0x3de07b859c85cf)))) (q (q (q (w 0xd922aac4b50e21 0x2fc0104365811e 0x2fe25985e88043 0x1afa24dc1530935) (w 0x154c11d45578d46 0xccc1a5455b83f6 0x8605b80208667 0x2de2ac808515a5)) (q (w 0x19da1a5c189020d 0x5ec26a459b904e 0x9e440488828b3b 0xa8c07281b10462) (w 0x9ec03788e9054a 0xd0424e8a490ef2 0x11c1d6824f07d2 0x16e450f81830302))) (q (q (w 0x396299811b0966 0xce41da86710e7d 0x189452480108463 0x46c2dc83368673) (w 0x196208dc047075a 0x17e42ff433781ca 0xcdc08d8893146a 0xce2072c0e51416)) (q (w 0x3941a0411b8b72 0xf7218cc31901cb 0x11f41a0407180e2 0x1a84441433781ca) (w 0x60c1a085ff038a 0x11e02383ad066e 0x24ac18682e90631 0xc6412080468633))))) (q (q (q (q (w 0x11e1a085ff0382 0xd04072828504dd 0xf2c54641c1808e 0x77c2cc82a5099a) (w 0xc6454486290a12 0x70418482eb05d2 0xcdc1a085ff008e 0x14cc0728589137a)) (q (w 0x57c3b88644808f 0x7064b2868c81cb 0x12dc0af84970d75 0x1a0c25986850caa) (w 0x9bc07284c084df 0x208c2e142858966 0xc660e284aa8613 0x7f44118a99046d))) (q (q (w 0x12ac0cc81c5037a 0x103421e85770f22 0xc942dc886509c2 0x7f61848a008333) (w 0x3dc1298ac70dd5 0x138408d872d03e2 0xc263798890846f 0x39a19bc3a11401)) (q (w 0x2a6411d43398a9a 0xf8c1d083408797 0x12dc073854d042e 0x1a3a1eec5b9066a) (w 0x18cc34186850382 0xf8c41082d28383 0x24d4224447d8b72 0x2bb44e1449781b6)))) (q (q (q (w 0x12ae0fc85b90b9a 0x45c08980490285 0x5143ef85a88227 0xf761ee83e88a13) (w 0x26ac0de88290e11 0x22043e3843d0a32 0x12cc25b85b91596 0x9ec284869b07ba)) (q (w 0x78c3e181228a67 0x13ba091c1bd09ea 0x164422444ef8b72 0xc8418e808f064a) (w 0x13bc1f4408f8b72 0x14cc475808f0676 0x1a6c1ee85b901c6 0x1aaa047c27f04f6))) (q (q (w 0x1041a545338082 0x16e44148461084e 0x106074800314ee 0x17543eb89230be1) (w 0x1f3428d80410c02 0x23ac13f84b70aea 0x3a407b84790b72 0x23c001869b072e)) (q (w 0x2c429940418966 0x1f1c022882908c2 0x3a40208321087e 0x16e41cb88eb08f2) (w 0x23c001869b07ba 0x171c44040418966 0x118402280b10312 0xf742dc80131052)))))))) (q (q (q (q (q (q (q (w 0x2c607484b30006 0x16e405883290f8d 0x48c020808f0d36 0x12cc2dc808f0006) (w 0x13d40f189568083 0x3dc230816a811f 0xc0fc808f01d2 0x12dc398869b0b72)) (q (w 0x9fc25980410d4a 0x1c04158815a811f 0x1d9a058c71b008a 0xedc19d8aaf09de) (w 0x26ac03b833d0692 0x7cc07280b11106 0xf742dc80e91052 0x12dc398871b0d36))) (q (q (w 0x23c322827f0d4a 0x104342827b0da2 0x22bc3b540b18966 0x191406680b1072e) (w 0x10434286d1011e 0x10613d826b0966 0x14640d880cd1025 0x94c4ad408f8b72)) (q (w 0xb8c367822f03d2 0x9ec25b808f0d96 0x23e2dc85190362 0x7a412985ab0c95) (w 0x190c31f8077045e 0x70c0748007011e 0xd4428c81b10d36 0x1e4400188830b72)))) (q (q (q (w 0x287c25b84b30082 0x20840fa82528083 0x1e8c4ed83e90b72 0x10f4289851903be) (w 0x12dc2dc80410af6 0x4ec0af40418d36 0x1041a0408f828a 0x51418985a88083)) (q (w 0x3a60f882528163 0x50437e82fd0635 0x208441185b1018e 0x88c18683e3001e) (w 0x14fc110821d0406 0xcbc1b6837701ce 0x146c2dc81a50a4e 0x1a2091c8830006))) (q (q (w 0x264c400854301f6 0x7940f481870922 0x241c3b6406983c6 0x8bc40187350b42) (w 0x684018806b0322 0x15ec21f840d087a 0xbe41d08901058e 0x9bc0728069061a)) (q (w 0xf7c44180030932 0x297c0f485910d3e 0x46c0f181e50b72 0xf7402082990246) (w 0xc625b84b309e2 0x51405883130855 0x1b4403b881e80d3 0x2c634287310eca))))) (q (q (q (q (w 0x28c03280f501cd 0x32207dc06b13ae 0x2c407d819110ce 0x7a40f281e30062) (w 0x48c52f83df0236 0x13c425b85b91106 0x146c259804107ba 0xb744338abe8063)) (q (w 0x3ee25985b90192 0x46c091c1f101fd 0x12dc19b80fa8277 0x16e42c68a9881f7) (w 0x4ee2dc813a82b7 0x4ec520806b01f5 0x10428d803102b6 0xc625b85b91492))) (q (q (w 0x16e41d4839f0a69 0x16643c78abe81f7 0x8cc2f38259062e 0x16e45248a990ad6) (w 0x56e25b83370966 0x2afc26283d905b9 0x1f3422780690192 0x12dc19b84b30b32)) (q (w 0x1034010857a80d3 0x1a60ad80688043 0x13020adcac70401 0x31c0a08499011e) (w 0x56c13f82c7059a 0x166422784330af6 0xce40f480fb0162 0x12dc2dc81a514be)))) (q (q (q (w 0xc02083dd09e2 0x23e03488830966 0xafa0adc8690191 0x9bc0adc15b00ee) (w 0xaa4063814105ba 0xf7427884b70012 0x5ae44184b30006 0x28c01081690f1d)) (q (w 0x5ac04680430342 0x1794073837b065e 0x85c05887db1262 0x84410981f7042a) (w 0x1042dc81e903ea 0x46c44184b30006 0x56c55f4021896e 0x31c0a0826f05ba))) (q (q (w 0x20841bd804d0442 0x14f429b800f0742 0x23c08d802107c6 0xc403480031106) (w 0x12dc2dc83dd09e2 0x50438440218966 0x2c419c850901f6 0x7a40fa82cd018e)) (q (w 0xf8c45d80031106 0x116c20683a1066e 0x8437585851102 0xf7427884b70b72) (w 0x83a010c4b30082 0xf8c0cb81f5037e 0x16e452483a11202 0x843cc84b70682)))))) (q (q (q (q (q (w 0xc641081168043 0x45a020c3b30191 0x7bc11f4043809e 0x841f440699306) (w 0x1a62dc80688043 0x1d82047c1b71019 0x1c9437240a39466 0x19b2058c92b04ba)) (q (w 0x28e39e87970146 0x24208bc00302d1 0x246259800301ba 0x18ea06ec59b0d19) (w 0x18ea0adc6c9105a 0x1c04383870d13ee 0x1a14284883082d7 0x23ec34541918a12))) (q (q (w 0x1a2433b868d0c66 0xc1c0b541a18d0a 0x72c00984aa82d7 0x62c0a141bf8222) (w 0x12dc3bd418b818e 0x112408f89b48387 0x1a740e1844f092e 0xe2419a818b01b6)) (q (w 0x2ac0da831706f6 0x6fc12a821b160e 0x12dc2dc89cf008a 0x15cc53883230966) (w 0x8414684f104fe 0x14c40b5411f84f6 0x275c020416b8966 0x5140b580b10622)))) (q (q (q (w 0x29e419a80c70286 0x2c1c1bd80570712 0x12dc2dc82410436 0x1412020c4b305a6) (w 0x5ac0ad80b18492 0x64429884b30382 0xc44180411256 0x29c4259828d023e)) (q (w 0x8413d827f04d6 0xfa2020c2d309e2 0x106010804109c2 0x12429c839f0711) (w 0x138423a40498446 0xfa4010856f0082 0x1040fa83e88083 0xa12020c02114e2))) (q (q (w 0x11d4251411f921a 0x4ec001826f0b4e 0x12640b283e909c2 0xb5c17582f11342) (w 0x12dc2b7827b0082 0x1060108a710966 0x275c35c83b30dc5 0x169c09d801d1106)) (q (w 0x11e4152818704de 0x15e41aa85850892 0x2774206832f066a 0x15c0cd8a1b0712) (w 0x1fd40b281cb06f6 0xb5c17582f10432 0x7d427082cf0092 0x276c25984b70b72))))) (q (q (q (q (w 0x760108a710082 0xfa2020c41f0b09 0x45a00ec341003a 0x1260a283110ede) (w 0x25f208bc5ef0c89 0xd520adc2590b72 0x35c0b8416b86d6 0xbec399834082e3)) (q (w 0x7ec359893e830f 0x67c0d281870682 0xd14010832302b6 0x13120c3c01d04b2) (w 0x15cc06d80290bea 0x7ec19182cf036a 0x194c2e186810317 0x14442f786f70ce6))) (q (q (w 0x1e5c31782510b5e 0x278400e80210b42 0x6462598187062e 0xb5c172818b0cc9) (w 0x1b9c32185c312da 0x188412882db0bde 0x4240c887610eb6 0x8400e820713c2)) (q (w 0x61c50f84b3062e 0xa8c0f185148317 0x6460dc8323084a 0x1d5c32185d90ebd) (w 0x6d601084e10b5e 0xc5c0da87a50989 0x6d625b84b30de2 0xc540da80890de9)))) (q (q (q (w 0x2443238abf0322 0x7425b86f10316 0x12cc0c3802109c2 0x1cbc184873c8113) (w 0x1b7c12484048123 0x17bc3294187840e 0x45c368418b8dba 0x6462d08642822f)) (q (w 0x125439341b58bde 0x62c08b81b50d9e 0x12dc50f8207030e 0x22400188830966) (w 0x265c01940898966 0x233c15140338b2e 0x84019856f054a 0x14e2019c01d034a))) (q (q (w 0xd0444581ff00ae 0x15e42c283350a9a 0x6942dc843f01be 0x13840448033003a) (w 0xce04482a50042 0x224019827b0681 0x15e47a875a8067 0x18ca019c03307d1)) (q (w 0x1302044c67711ce 0x42c24e40df8c2a 0x244450f84990192 0xc00e8033116e) (w 0x12cc4f080210966 0xa3421c8204822f 0x229a0c3c1a50b72 0x78c18682ed0932))))))) (q (q (q (q (q (q (w 0xd040f5818b8b32 0x1d7a0dac64302a6 0x22b432181b511f6 0x1cbc36787570eb6) (w 0x198c0c541b5808e 0x16bc37b88fb0f3a 0x194c39e878b02a6 0x6d42d086dd0f2e)) (q (w 0xcc0238117096e 0xfa427084b3003a 0x12cc4f08a1f0042 0x8625989e0803b) (w 0x1e72019c43f0549 0x5dc33941178b06 0xc3c30184bf0c5e 0x1cf422784330516))) (q (q (w 0x12dc48f868f0ec2 0xa720c5c021003a 0xb3c27081fb06b6 0xfa413a82e90aee) (w 0xae406685af0dee 0x6720dac7610d1e 0x1264085862f02fa 0x6d4329800311a2)) (q (w 0x1e7434786dd0e7a 0x7425984b70316 0x42c317418b8042 0x42e468817d0932) (w 0x42c32987131039 0x1a3c36e873d061e 0x15f42c18293022e 0x7425984b70316)))) (q (q (q (w 0x5dc384410b8042 0x74c149830f028a 0xa4c18781450b06 0xd0419f83e8822f) (w 0x45c46885d28317 0x51401084b3096e 0x45e00e8293061e 0x194434688a70f29)) (q (w 0x15a0cec73b1636 0x6440a984631122 0x54c0484057833a 0x15e50e80570c7e) (w 0x247c21989270681 0x8400e84b700ae 0x168c37340578216 0xba400d409184ea))) (q (q (w 0x2442bc840d0682 0x42c2d0801d11a2 0x1eb202bc11700ae 0xb643734091813a) (w 0x842d086ff0cca 0x171a04ec24100ae 0x241c3cb410b8522 0x12dc04e873d0932)) (q (w 0x12cc02b81650042 0x152c1c68090813b 0x2af40fd810101fa 0xa541fd886f1596) (w 0x6ac27884b70b06 0x12cc001801d035a 0x1034085801a8123 0x9d4048810b8af2))))) (q (q (q (q (w 0x40a048c01d013a 0x10fc206801b0522 0x7413a85790866 0x24404d818b0682) (w 0x6e2598003003a 0x741a082750215 0x15c259801b0312 0x12cc001801d0316)) (q (w 0x3fc0fd83408037 0x740d385b90332 0xfa4259801b0006 0x6c0c580028037) (w 0x8200dc4b3003a 0x6c02b816501be 0x8202bc4b30932 0x742c1801b023e))) (q (q (w 0x6e25980570932 0x17dc0db81b31005 0x8bc0d883950043 0x68c4418a1f00ee) (w 0x4343e981e903f6 0xbbc35b82d1059e 0x742dc83410192 0xd0413a83e90036)) (q (w 0x44c09e401b803a 0x74138803280af 0xef41a040338036 0xa2c46a8acb0592) (w 0x7400d82710066 0x76249823e8037 0xce29a82030a79 0x1bea048c6e10e71)))) (q (q (q (w 0xc5a04dc70b07b2 0xa6204ec145146a 0x19ca064c5831192 0xca06fc65b0b46) (w 0xf5c56c410b8192 0x1a32089c4c1098a 0x1a1a08bc6330582 0x1b3208fc25504b2)) (q (w 0x24a209ecafd07e6 0x15120c4c07d006a 0x1c8c05f846f07de 0x62e2428ae2817f) (w 0x64631389e50c39 0x2ee16980bb059d 0x1d7a0ccc569049d 0x1bfa0cec7570bc6))) (q (q (w 0x18820d6c6430562 0x10c20d9c6ff02aa 0x92a0dac451091e 0x11f20dfc3b7091e) (w 0x18ca0e1c2cf0ade 0x1bea0e9c68d08b2 0x11b422341a98352 0x23ca0f5c01b080e)) (q (w 0x6c1a483670a3e 0x10b20f7c54f09c2 0x153c4f341f188aa 0x7de3e3896283e7) (w 0x26220fcc01b049d 0xd9c19d420185d2 0xa4409f420392fe 0x31e007805d018e)))))) (q (q (q (q (q (w 0x3ce02384b501e5 0x1a0a102c051049d 0x7cc12741b38366 0x83e542824e83e7) (w 0x941e742138682 0x86e25b88a2842b 0x486007801b0241 0x87632185a10ca5)) (q (w 0x1af407989710a09 0x258c06a82d71106 0x11c090885d124a 0x14413d83e9096a) (w 0xcd42a640f3875a 0x191c538828b081e 0x261c110885d0aaa 0xd84079819b0d6e))) (q (q (w 0x14413d801b07d2 0xd041278213075a 0x1c04183e480a3 0x1a5c0a585f281e7) (w 0x52e0d388428243 0x13520cdc6ad0a6d 0x52110c4d707ce 0x2baa00ac2f305ea)) (q (w 0x1ac2ad422384e2 0xf2c10084e48467 0x7ec2a9855b0bce 0x2fe0bc80be84a3) (w 0x154c0cd8a990e65 0x784189426f83f6 0x9c60db829c83c3 0x9ee01580250f6d)))) (q (q (q (w 0x9fe25a81810441 0x1922142c54f1609 0x93a148c6371056 0xc4440540e181c2) (w 0xc7c1b942a98876 0x7a425e42c78646 0x242164c1b7045e 0x33410e409191ea)) (q (w 0x8a627b8228859b 0x1374168c57b049d 0x97418942d987fe 0xb7632f824e85b7) (w 0x93a171c6eb049d 0x1a9c12742e98aee 0xc263dd824e85eb 0x287c22185a104c1))) (q (q (w 0x1374407890284c3 0x1cfc1a1831586c2 0xc6e25a872f0036 0x74636782b303a1) (w 0x74418dc31b0681 0x16843ab875f040e 0x7460ea820705ca 0xc6e2d0831b0ead)) (q (w 0x220c26e81fd0275 0x146c120835d09fa 0xd042cc891f060a 0x16e41308887089e) (w 0x1b3c1f484b5040e 0x252c3ab8343143e 0x81c17285a10036 0x119a0e8c1d503a2))))) (q (q (q (q (w 0x4ac2f682b30562 0xec4441800506be 0x100403b807300ea 0x10c40df848f0806) (w 0x292c06988870682 0x1cac39487610dba 0x81c13081d10d6a 0x287c1f484b50976)) (q (w 0x16304801b1296 0x12d452583150f15 0x6c002831b0e9e 0xcc43da40058682) (w 0x292411b828f0cae 0x142c0de84e10b72 0xce200dc01b050a 0x13842dc8a490a1e))) (q (q (w 0x7a4058822a80e7 0x18241d0807704a6 0x2924029888309c2 0x141a085b9096a) (w 0x1610383e9143e 0x10ec154815314b9 0x12ec0a2815f02d2 0x964382811e80eb)) (q (w 0x2ccc00140b184aa 0x4ae4f285f6823f 0x16620dec4b51471 0x141c03441bf8996) (w 0x8fa021c043134a 0x12c42b781c7138a 0x4fc5088043059e 0x86458380051322)))) (q (q (q (w 0x52c134856b09c6 0x133c26485b904ca 0xe6419581e30a4e 0x12d41b783f7074a) (w 0x246414985be8087 0x2b7c02188b30cf2 0x132c2c984b3096a 0x10e0df81e3037a)) (q (w 0x2a74271856f0631 0x1c7c132814b06a6 0x149c021804715be 0x12d40df81e306de) (w 0x1ea2021c1bd0966 0xa8428c40698ade 0x35450880690af6 0x16e438f835300b6))) (q (q (w 0x133c26584b3096a 0x1794118405b86de 0xa8c441856f13ae 0x16c293883b084a) (w 0xf4c25985b909c6 0x182456f8043037a 0xdbc1fb83a30656 0xb7a02dc4b5057a)) (q (w 0x69c147829511d2 0xaf456f836f00b6 0x4aa02dc4cb099e 0x3ac50a888313ae) (w 0x79408381050182 0x16e448e8527000a 0x10c18983d3096a 0x1664304836d099e))))))))) (q (q (q (q (q (q (q (q (w 0x12cc02d894b0996 0x23c41f44043837a 0xdb41fb83990746 0x41a02dc043096a) (w 0x138c14a8101003e 0xdb402188c700b6 0x6f426784cb15be 0x10e2d0872a803f)) (q (w 0x2b7c2c087d31425 0x132c127801f0b26 0xbc41758004803f 0x12d40fa81c300b7) (w 0x12d42dc86d680d3 0xbc4472412b8966 0xc3c10c85be8297 0x133c25983131156))) (q (q (w 0x165c12785830b26 0x18c1fb41bd8996 0x52c1a0406380ce 0x12cc25a85bf00c6) (w 0x7c2c984cf0992 0x165c2c0858306da 0x93c0de80050996 0x17dc2ef849c803f)) (q (w 0x148c3048a1f0a0a 0x132c2cc801f1296 0x212430040638966 0x4c00b872b0f66) (w 0xfc45098721001a 0xdb42c983d30b72 0x93c2c085990a36 0x6943fb84cb0b2e)))) (q (q (q (w 0x181a00fc063003e 0x18ca031c60b02a2 0x18e031816702aa 0x93c2fb837f00e5) (w 0xcf44f2837b096a 0x7c24e806f076a 0xecc259894b07a6 0xfa41e9849d00de)) (q (w 0x1ffa037c609143e 0xb04127884d08d6 0x186c2d0878a8297 0x1e320b3c60907a6) (w 0x2ac1a041bd94c2 0xfac10b800507c6 0x6f4055c5e507be 0x16e428d836502ce))) (q (q (w 0x7c26784b3096a 0x12d42dc80aa837b 0x89c28040ab899e 0x1e343c285670686) (w 0x16e40b380ab0462 0x6f430483d30966 0xeec20e88828157 0x14a43da81df067a)) (q (w 0x16e4055836509e6 0x7c1e984b3096a 0x287c037860907e6 0x6941ef87588157) (w 0x12d428d85291092 0x1d841f9801f07a6 0x1d62037c06f0eb6 0x1d5c28e88490ac2))))) (q (q (q (q (w 0x1d843ad806f06ca 0x12d42dc80ab0ebe 0x93c00f83d30966 0x1cfa037c4b31296) (w 0x292c45240ab833a 0x2ac2d0874f0f3a 0x141427080ab8bee 0x1bc26e824f07d2)) (q (w 0x12d4259801f0c12 0x1be3f4824e803f 0x93a0b3c4e10191 0x9dc127419d84ea) (w 0x6fe2c1824e837b 0x93a0e1c575049d 0x1f1c12741c789c2 0x85e2b7824e83a3))) (q (q (w 0x93a113c407049d 0x103412742318816 0x8fe13e824e846f 0x93a129c69f049d) (w 0x235412742659102 0x9d6476824e84d3 0x93a13bc7ab049d 0x195c127427d8d32)) (q (w 0xa4e48f824e850b 0x93a14ac92d049d 0x25ec12742a391c6 0xa6614c824e8553) (w 0x93a159c89b049d 0xf1c12742bd86ce 0xb7e43e824e8583 0x93a172c50d049d)))) (q (q (q (w 0x249c12743159596 0xc6e4d2824e8633 0x93a194caeb049d 0x2b841274327864e) (w 0xcde1bf824e8657 0x93a19cc85d049d 0x1bb412743458f26 0xd56258824e8697)) (q (w 0x93a1adc56d049d 0x1f6c127435d88d2 0xa26144824e86bf 0x93a1b2c855049d) (w 0xc9412743678b7e 0x26604c824e864b 0x93a029c053049d 0x524127425b84b6))) (q (q (w 0xdae246824e8293 0x93a145c28b049d 0x108c127436d8882 0x73e0e7824e86df) (w 0x93a05ac0b5049d 0x3a412743779276 0x326064824e81d3 0x93a1bfc647049d)) (q (w 0x7bc127410b8216 0x806100824e83df 0x93a111c223049d 0x7dc12742038406) (w 0x7ae0f5824e83ef 0x93a1b0c361049d 0x1cc127401b8036 0x16002824e80e7)))))) (q (q (q (q (q (w 0x93a02dc05b049d 0x59c127406980d2 0x93e59a861682cf 0x158a02ac0550ab9) (w 0x8a0ecc56503b2 0xe3648886d31416 0xc4a1cac4850525 0x5e45724397828a)) (q (w 0xea6137890a874b 0x162a1d8c1c704dd 0x18e43b243b38afa 0x4c2a4871a8777) (w 0x57c34243bd801a 0x2ce05982d082bf 0xf1e3aa85a10f05 0x1a921e5c1e90f71))) (q (q (w 0xf3e18b807b0a92 0xf5e03d83ed0791 0xf5a1eec4d90d79 0x5fc26d43d7878e) (w 0x1d0c3ce43df87de 0xf9e2a883e887cb 0xf241e884b50ff1 0xf460db8ab28793)) (q (w 0x9ec44180211559 0xac0f98341093a 0x2ce444143eb805a 0xac1f5824105fa) (w 0xe2c50f83c704fe 0x1c1f383c9066a 0x3ac01680250642 0x22c05c89f1081e)))) (q (q (q (w 0x9ec1a042fd80a2 0xbf41fe82150006 0x22c1f383c90716 0x3ac012802d000e) (w 0x103c19a833100a2 0x7c43a840258172 0xf94216402d8ebe 0x252c065802d0b42)) (q (w 0x103c20c83ff0b2e 0x944c089f107be 0x9602880b90116 0x18843ad88030c21) (w 0x86c012402d8d06 0x193c19d402587d2 0x1ec1eb8383009a 0x45203dc3c707da))) (q (q (w 0x60413f84d9082e 0x16ea045c3c70642 0x1c07584b707ce 0x23dc15740b9808e) (w 0x11c0708057127a 0x11b423c8173021e 0x5cc330813880af 0xf1c00987ad00c2)) (q (w 0x3ac21b80f100ae 0x2e4023800701c6 0x32e0f0810680af 0x1c071817303c1) (w 0xf1c25240f1808e 0x38c078886b03c3 0x5cc0838047000e 0x15c023800701c6))))) (q (q (q (q (w 0x7c6259800281e3 0xafa10ac17310ad 0xcec1bc833d076a 0x1841fc86f105a6) (w 0x38409f84d50096 0x95c44181f113ae 0x854008819303c6 0x5cc07580130616)) (q (w 0x30c07780570172 0x1c07180f1018a 0x4633083c7008e 0x5cc0f081270195) (w 0x1861e380be8097 0x15c008804b10d5 0x46023800701c6 0x1eb2025c3c70675))) (q (q (w 0xf1c08a4057878e 0x2fe1e388448173 0x2a062c3c704e9 0xf1c489400b878e) (w 0x3ae1e382a28197 0x2a22077c3c71425 0xf1c27540f1878e 0x49e1e38afc822b)) (q (w 0x2a1a0c9c3c709cd 0xf1c01141e1878e 0x7c61e388388047 0xd7210ac3c70699) (w 0xf1c414421b878e 0x9fe1e3897284eb 0x14a151c3c706cd 0xf1c1d54053878e)))) (q (q (q (w 0xb9e1e382e6857f 0x1c7217ec3c707d9 0xf1c09e430b878e 0x80e1e38202827b) (w 0x88200ac3c70029 0xf1c1284221878e 0x4ae1e3812a84a3 0xe9219dc3c70719)) (q (w 0x10d43f6434d878e 0xd9e28d83b286bb 0x1c5a1c1c2e10095 0x23121c5c7290b42) (w 0xaa4142438d83f2 0xeae35982fa874b 0xa3c11480690501 0xa1419880ea8453))) (q (q (w 0x16ec0fc83290452 0x9dc0ef81c70a9e 0xa0600481f30392 0xe6c26982290651) (w 0x164402583991236 0xa64290810b05c2 0x77c0e3854f0502 0x724006800904ee)) (q (w 0x27f44d5410b83e6 0x8a6085854f038e 0xa2400d428183f2 0x6e0e3831b0652) (w 0x3a408d816700e5 0x12d4029801b001e 0x153c4d582810452 0x7cc13b81df038e))))))) (q (q (q (q (q (q (w 0x2cc0a0401b8216 0x3ec229823f0696 0xe24268852f032e 0xd8449883e3063e) (w 0x27c42e0405383f2 0x5d42f040739422 0x1612059c13f0282 0x2cc13e827f0a42)) (q (w 0x1640cd80730386 0x20841118033009a 0x140298013001e 0x71c2a781f9096a) (w 0x11c085827703be 0x23140f9801b038a 0xe7418580c48037 0x3c20781c70a9e))) (q (q (w 0xd1c1b483490712 0x153c1ce83270096 0x13600d831d038e 0xc42dd81410009) (w 0x106c16f80f5008e 0xb840cd82310512 0xbd42a7806f06ee 0xc60e3804d04fa)) (q (w 0xbc0ca83870581 0x15340d28a510a52 0x14e18e81c70a9e 0xc9c0378231044e) (w 0xcc400d854f073a 0x1ce01881c7009a 0x14a415083a90635 0x6940fc844714a2)))) (q (q (q (w 0xc9c037854d00a6 0xc742a7839d0406 0x13417a83310036 0x14e0398031038e) (w 0x2a6411d81a5144d 0x8fc1c483c30a9a 0xc9c0378053001e 0xcc400d854f073a)) (q (w 0xc40e3804d05ea 0x13605c85e48063 0x12a029c4351459 0x1ce18e83470702) (w 0x31442d85910581 0x6c0e380530386 0x240178a2a80a7 0x28b41a9806905a2))) (q (q (w 0x216c26982a3050a 0x6c0e380c9118e 0x8dc0d1400980a6 0x183c51682e306a2) (w 0xb741978009018a 0x153c026807301ce 0x16400d831d038e 0x134a017c03106fa)) (q (w 0x9f407384b50772 0xdf401783350552 0xbe00d81c70a9e 0xbc29783350565) (w 0x7e4269404d8062 0x14c00480c5145a 0xc7402583a70746 0x26026802f0036))))) (q (q (q (q (w 0xbc297832f0565 0x1fac004401b8062 0xfa4004c54f0036 0xbe17782728037) (w 0x182018c0ef10b5 0xadc3ea404d8966 0x14e087810d058a 0x2cea02cc1f90971)) (q (w 0x43435982d10642 0x1ce1078629021e 0x7fc0fa80f1032d 0x316260876c8167) (w 0x8342a382ad0bf5 0x3261ec887f0ace 0x1a0a073c1a50245 0x1bfc3978883039a))) (q (q (w 0x11c028862906fe 0x225439f40e98682 0x157c18240f1889e 0x10ec26e86ff09fe) (w 0x199424e85b305a2 0x131425784c107fe 0x18243a8842d112e 0x1cfc341839301e2)) (q (w 0x113c3b081b103f2 0x3d607481df0b32 0x1ef40d684850005 0x22ec441830d0dfe) (w 0x28841d08a5f04de 0x6942dc875701ea 0x16640ed83e90682 0x3a436781df0b2a)))) (q (q (q (w 0x2415e809281eb 0x165417080f50762 0xd040fc81df0b32 0x148c0a440f587d2) (w 0x278c12f802c81f7 0xdd40f3824111ce 0x220c00180930c86 0xb63a886cf089e)) (q (w 0xb3c37f86810c41 0x8e410b825704b2 0x16e401681fb04de 0xb34078402d83f2) (w 0x1b3c30484850d06 0x24c170802c8127 0xd040fc80e90b2a 0xfa407a80fb0eae))) (q (q (w 0x24e4df86ce805b 0x1f82016c02d0b31 0x1e6c33740f18b72 0x24c25786ff0c42) (w 0x1d44001864308ae 0x24e44181f90e7e 0x1d8404984130c11 0x146c0f180f11106)) (q (w 0x1d5c074802d0d9e 0xd041f480f501f6 0xb63ad81f90e7e 0x1d440a28a351031) (w 0x5443414093803e 0x9fa074c6ff0c86 0x12142cc84db0a4a 0x24c43c80f5800a)))))) (q (q (q (q (q (w 0x51438c8a3501d2 0x22ac07a4093805a 0x3ee001801f090a 0x3a4189825f0c59) (w 0xb40a2809301f6 0x1984098402d8e32 0x514189825f061e 0x185c0a7867a8127)) (q (w 0x287a031c0630c76 0x2b22074c46502a2 0x221c415833d0a2e 0x239417b85ff0212) (w 0x18ec05f807700ca 0x11ec074863d0c66 0x99c0f1844f098e 0x69c2dc824103b6))) (q (q (w 0x6a40138145034a 0xa42074c063096a 0x19342ff85170492 0x1f2401b82f71096) (w 0x194054899311ca 0x131c23d8481017e 0x7c0d281a70b72 0x42e31d863d096a)) (q (w 0x2a4014805d0119 0xfc2928379014e 0x136c17084a904fe 0x1dc08580298b2e) (w 0x7c0fc863d0c66 0xa2085c005096a 0x1192014c4b5003e 0x31c161410f82a2)))) (q (q (q (w 0x29401b808d009e 0x11ec05f80650152 0x43c33e8029098e 0x6a403180e90216) (w 0x7c25a80051106 0x24c0a2802d03f2 0x18f201bc0930d7a 0xfa2046c67d10be)) (q (w 0x23943e482f701e2 0x23405f80650152 0x11ec240806304b2 0x1af400f8005098e) (w 0x24c0a281a5034e 0xd540c340a5806e 0xd6409b832b1022 0xfc29283790152))) (q (q (w 0x234254827f02b6 0x1426d826700c6 0x5140fc801f096a 0x1af42cb82e1034e) (w 0xde0498037014a 0x285c08f83cf010d 0x16e40018a3d047a 0x2a40aa8018807f)) (q (w 0x4cc00680130df2 0x7c26d80f5143e 0x241408280ad007e 0xb840f281e3020e) (w 0x165c45582530b32 0x5140d281a703f2 0x5c1de403f806e 0xec04080a705fa))))) (q (q (q (q (w 0x51402c809d04b2 0x12140018a350006 0x51401b803f08fe 0x32c1cf8a62806f) (w 0x11fc04082fd06ae 0x22dc40d403b890e 0x1ba201fc1a5034e 0x188c3b68769134e)) (q (w 0x2063a987010d0a 0xd5c1d18535007e 0x121c065803b0702 0x6e40dd835f089e) (w 0x8f42e1859903ba 0xdc01685b91482 0xc1f4832b00b2 0x1ccc1d581f68077))) (q (q (w 0x6940d382c706e6 0x16dc062403f8682 0x265c29f844f0afa 0x126407887e704a6) (w 0xc340b982d705f2 0x6940d3803f0626 0x2141f4832b006e 0x16401d83c50106)) (q (w 0xeac167403b8006 0x214041821703ee 0xb1c2e181fb04de 0x16642ca844f0102) (w 0xec12b825903c6 0x69c001805907d2 0xde01b802d034a 0x140ba804301e9)))) (q (q (q (w 0x12142cc81e31552 0xde0168037003e 0x166422785a10a59 0x12d401b802d03c6) (w 0xee1f4800903f2 0xedc0bc82330051 0x177c227848f093a 0x33c282842f0862)) (q (w 0x1cac3a7873d1496 0x168410e8a1f0bee 0x12d401b802d0682 0x141f4800903f2) (w 0x1c428240298076 0x3c201dc5f7093a 0x5ec26682f904a6 0x69c12b8a350bba))) (q (q (w 0xec304403f834a 0x199c4a5803f1106 0x7e41f480090052 0x87424d876c8053) (w 0xb450f803f8b42 0x7e401b80291296 0xde0fc83a4805b 0x2092021c49b0d1d)) (q (w 0x1c2c36c862b02da 0x71c17140818f2a 0x1e743bb82e28107 0x1d3c0218760810f) (w 0x176c034876d0127 0x264043802d0532 0x34414b83e90682 0x95436040878e9e)))))))) (q (q (q (q (q (q (w 0xc6401685db0276 0x122c1ff848f0f3a 0xfa41a087610862 0x27652580d1052e) (w 0x1cf404e85870d89 0x24c3b684b50d1e 0x1e2c3a7808709ba 0x24e0fc83e9038e)) (q (w 0xa8c2e183c503f9 0x2642dc837301ee 0x24c043409d83f2 0x184317408783f2) (w 0x19a40a9814f0eda 0xba2030c72b0d1e 0xfa40e3814906ce 0xa6c14e826b0362))) (q (q (w 0x3ac2c882988127 0x7bc13b81f30392 0x7e400388f906a2 0xbc415140a5838e) (w 0x29e0fc835b05de 0x294015835103e5 0x11cc0ba81008057 0x120c13f40a58182)) (q (w 0x129c05c40ad8442 0x16ea05cc4d909aa 0x2b405c40b5816a 0xe2c1ed40ad82ea) (w 0x31e1c58112818b 0x262039c07306c9 0x3c008409983f2 0x46072815e801f)))) (q (q (q (w 0x39a065c15312d5 0x156400e40e58aa6 0x2ae1d680aa803b 0x12845178157157d) (w 0x97417f85da81cf 0xd4032809f04be 0x55c0ac862f0e1e 0x1a3c0a2876d0b9e)) (q (w 0x27c239884e813f 0x1cac3eb83330096 0x18432981eb028a 0x224c00a409f83f2) (w 0x99200ac0c10286 0x38443d8385051a 0x18bc3878065002a 0x1db42e7815702b2))) (q (q (w 0x111c025847308f2 0x1cac04f82371082 0x194c0f5868f028a 0x99204fc1f900c2) (w 0x1e2c44181b70a06 0x3841cd887b09be 0x19402380150dba 0x55c0ac862f0e1e)) (q (w 0x11cc23c876d0b9e 0x1134223804b067a 0x51439582371082 0x18432981eb0d1e) (w 0x3243e5401583f2 0x14ac015878b14a6 0x1cf436e87970146 0x18bc387807f008e))))) (q (q (q (q (w 0x1db43ce815702b2 0x15c2398479071e 0x543eb8807089e 0x184329809f00d6) (w 0x1ad4395878103f2 0x230c4c040158d1e 0x4f2015c29304d2 0xbbc2ed82e501f6)) (q (w 0xd6c12d80b305e2 0x17fc10782a50fe6 0x18bc03986290e56 0x9840aa86530eda) (w 0x1c3c0a2815102b2 0x1b7c182406b808e 0xb5c44180470e1e 0x83c0e782a480ff))) (q (q (w 0x1fe03f809f8c52 0xc14120855b07d1 0xd9413c87d7009e 0xa9404f825b05ae) (w 0x11c3878629041e 0x1ac347404f80fe 0xce41a0404f809e 0x1a3c0ac870e80d7)) (q (w 0xce538803280ff 0x38a051c0d3053d 0x7e43f287a708e6 0x84410c82d28167) (w 0x56c0c4800a8183 0x59418b85490162 0x227a005c003028a 0xd408240b181b6)))) (q (q (q (w 0x6f40df82ae8193 0x3ae0db878881d3 0x13400680170165 0x97c4444017808e) (w 0x5141cb801704ba 0x754030401780ea 0x7e400b8a1f028e 0x16843164017843a)) (q (w 0x7e410e801700c2 0x22c1df8944802f 0x7e423984d501c2 0x6ba030c145002e) (w 0x22e46883111222 0x5a059c1451125 0xa341a540f5913a 0x4e40708215070a))) (q (q (w 0x25404b80571322 0x102406b81710202 0xc6a04bc0c303f2 0x1ec1c2828d06ba) (w 0x11b40fc80e1042a 0x3f40a1809500ae 0x68c007805d0202 0x11c06180b1012e)) (q (w 0x5c04580f50c32 0xe5c12e80b3028a 0xbb41798618801f 0x2cc1cb825d001e) (w 0x1a1c0a68762801f 0x51416d405d830a 0x1ec488805c80f7 0x1760078061002e)))))) (q (q (q (q (q (w 0x37c55f814d145d 0x1745058061001e 0x36c01c400f828a 0x2274073405d88ee) (w 0x5c030800f02c6 0x5e1c683e8801f 0x7e401a88070141 0x136418b4061828a)) (q (w 0x3c0a281f900c2 0x3c0a281f907ba 0x5140fc83dc80c3 0x4cc02e407b801e) (w 0x17600684db04fe 0x36c02e80c9062d 0x3c0a2806100f6 0x17426c816480bb))) (q (q (w 0x176007814503f2 0x1940a28a4d0141 0xeea030c31702ca 0x184084845d002e) (w 0x1f444180a90482 0x1940a280350142 0xc5c0b2800d00ae 0x5e02e8473001e)) (q (w 0x15e0ae804d00c5 0x3400780170d7a 0x11cc13f84d4802f 0x7e40318317025a) (w 0xdc4006800f028a 0x1340ae4017802e 0x3c00b80350d7a 0x3c02b4017801a)))) (q (q (q (w 0x11cc082400d801a 0x5c0a2800d01b6 0x542d08878801b 0x3435e80db000e) (w 0x1fc3b64007801e 0x2e407084d4801b 0x5e009804c802b 0x1a5a01ac0d70149)) (q (w 0x66274801902aa 0x32026c08d00ad 0x17600788790b42 0x51420480ef09b1) (w 0x11cc0fc84290a76 0x13a41a6812080c3 0x7e4214853b00c2 0x1742398007001e))) (q (q (w 0x4b401a801880c3 0x174003800f00c2 0x1e02e800f009a 0x4c02e80ed00ad) (w 0x1a00cc00f000e 0x3c130805d002e 0x7e42398014802f 0x6410e8017025a)) (q (w 0x514003801300ba 0x55406e4007801e 0x7e44a5400f849e 0x16840fc84ec8027) (w 0x87422b81f90e7e 0xcfc2cb401593c2 0x4c22c8b36802f 0xa8c35989da8033))))) (q (q (q (w 0xa4c3148361000a 0xa40fc80470426 0x168404386dc806b 0xca02bc035009b) (w 0xdec1ff828b00b6 0x1dc55b824b0592 0xce00983430b72 0x1d6c12a85df0c41)) (q (w 0x7ec00b80ff0546 0x6c2fb80331106 0x15c367872f07d2 0x12d40fc85b9019e) (w 0x5e01a80290026 0x161c14f826b05b1 0x5c50f4035836e 0x5422780190682))) (q (q (w 0x14402c4015843a 0x126c01e875a8033 0x1d7c24d868c807b 0x15e0fc894b00a3) (w 0x17615c80d10125 0x1742ab86410b1d 0x540fc8a1f0936 0x71c40b405d8572)) (w 0x15c02e86b080c3 0x15e0fc80191296 0x2ec5b900c1 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(2,123710024974492),(3,1761313),(4,15772475617),(5,4543811930510576313066541720281121),(6,123158188228641),(7,74960485185565614680776737),(8,123155772538913),(9,1826902),(10,14966521945),(11,75263934310265312132718617),(12,15034212535),(13,1892577),(14,62569069307998211073687698),(15,15101321425),(16,126456051392551),(17,842272097908883612),(18,14161666199),(19,14362001441),(20,136904298979497),(21,136903560454325),(22,16711934121),(23,842272646657949843),(24,75263934296753965173850257),(25,319902813966503988382197596230701604397078),(26,31133049962387730183086102),(27,134155587018969),(28,65289410570967669760229511),(29,1035907084971532335),(30,2454411749009051542826379393622041),(31,1008889885522321439),(32,136355885293748),(33,558499686215507993),(34,8781523983528879317165),(35,1581239),(36,8265145753853265944609),(37,116561924391106),(38,122607761055769),(39,12550856828),(40,1116958684795822105),(41,102814874558598),(42,8117414163180929843339),(43,74961665961857012397252633),(44,15034212558),(45,1013432524389965997),(46,71032915302533090140151830),(47,1687630),(49,105563317993505),(52,9039963065740137291949),(53,1499286),(54,4169428061659701960721),(55,129758144553130),(56,4169428079254035619857),(57,102816619511965),(58,106113073422369),(64,74960485185565617835221040),(65,1117021915707769010),(68,6715299425710986493982),(71,3800281511003024515097),(72,569514681330049794757014118432),(76,124259780747445),(77,927847082864812096),(78,1058470172212813999),(79,12617998519),(81,391843407506751519),(83,67404772622489922703696006),(85,9150621006129561092175),(86,8302034746099048358041),(90,122058341539987),(91,932341891634372743),(93,846779545692635279),(95,1121520016837673154),(96,102816216883354),(98,15052993577442018426905),(99,123315045737123898165157920),(101,436896997979709465),(112,14832820430),(114,8671005642625155195053),(116,136903292002451),(117,8486150822492593578023),(120,8670974120176542671014),(121,8486434621845811880075),(124,3800425643785434095647),(127,71939572589096243238879400),(132,1490998),(138,75263934301253165546471581),(139,1116976274834137118),(142,12885925952),(146,4169256924873861881881),(147,75263934305757314929655965),(149,8523409194577598709928),(150,105563586428961),(151,1035927977369919527),(152,85772108693537),(154,8486524694388450672815),(158,75263934305749616066535569),(165,56524034120298279643373593),(173,1004398935513636999),(174,105563586494497),(176,15704719384),(179,136904970133685),(180,123155504037921),(181,69520835582712640093601926),(197,9187491972433707212945),(199,10994736881380184383498),(200,69520835334965726346870798),(201,8302034738949739716753),(204,115),(206,12550840499),(207,873791246241448070),(208,9150621011631750184990),(214,864774697379110967),(217,105562780680225),(218,27506272485524495810158614),(223,16712114357),(224,1117015863091003422),(227,15772475619),(229,10470252679),(232,873801144060690566),(233,1116976276444995614),(235,846779546028318867),(236,2434168959531839468935591106019362),(240,842273747176325270),(248,810742502202245275),(251,71031550081329411241623686),(252,1827031),(256,106115422920874),(258,122058341539918),(259,1572928),(265,1499271),(267,16443531443),(269,846779546028277914),(270,1245208),(271,932341341542989959),(282,648580475258642513),(283,14430134419),(291,563001085074472992),(294,9187577550176570228888),(296,8671005648673207345294),(297,136903694581927),(304,12886179873),(305,1499315),(310,2312442300355490579888528234397714),(312,463901551636111382),(314,842272097640358027),(317,1058448728514551943),(321,15705309280),(324,1121525513992978611),(325,14094409909),(326,15705358563),(329,16711876789),(330,1035930730914758824),(332,1121530463406276790),(337,117659825176744),(339,1013430876330262673),(343,16376283314),(351,68009198638803042557984921),(356,56826413068072139926716430),(357,99517682008208),(358,83566574952471),(365,106114483224721),(368,16712114389),(369,136354609922226),(370,1117021362999189673),(371,1013423728632209553),(388,103366643867818),(394,2031811),(396,136903292051637),(402,1999043),(406,117659959230487),(411,129208120066221),(413,7121285473553605664913),(415,1103511113872875695),(416,186),(418,136904298914005),(432,124259176767671),(433,1499302),(437,16712007861),(438,134155587018973),(439,6899906536317224304774),(447,102816619552937),(449,1121531011081502914),(454,15772475607),(456,34155733482334573792854047),(458,136904298635417),(471,819738702581866553),(472,129208119943343),(485,770172164820566063),(486,8264983604474263158880),(488,3800421123141765816351),(496,9187528013879472496808),(500,234),(506,927847080649941007),(520,8486466157489234174016),(541,106114214764689),(559,15705047104),(581,544983388365709337),(589,436899197472727065),(590,1179664),(598,67103352950441142543343768),(642,112),(664,1116998272919207993),(672,59),(683,1035951073960067174),(696,69520835551190734189494319),(703,12953297049),(706,136355885252788),(707,3800470679781707800623),(718,8302034753247350628509),(719,1035941169831927838),(726,128657894359136),(730,1116992773347090489),(734,436896997308817433),(737,1058448728514699406),(738,15089887040847405711394),(741,14647165183078376472610),(744,213862662881379),(763,1884262),(766,927820693310414895),(772,15101321294),(774,123708011577489),(788,12550856883),(792,292766964282294302),(816,12953559197),(821,1035913683047555097),(828,8228211740457368395929),(840,873798944970449034),(841,1035942827086372998),(855,123617277192009961460531234),(857,1022419930287661190),(862,123158188458017),(865,1053944579265749130),(867,98967590600794),(877,4464621008333423632416),(906,616562149832799962598647005329),(922,8486430115490425069607),(945,1008905284121591904),(976,8781708649256550097035),(990,508942495779250208),(997,544997684231733304),(1001,195),(1004,1035883993750577169),(1018,1071985917487980717),(1021,4464575984431777832985),(1025,1035927975893524519),(1026,103366643761203),(1034,396364601467592729),(1038,544999332492271641),(1045,463901001410535438),(1047,1071960626908471438),(1053,128108541313191),(1065,508932598966394894),(1082,436896997308571670),(1083,3800466176182080233497),(1089,1425454),(1092,67706967116343191293632608),(1096,563003285842886688),(1097,106114214789265),(1102,106115422724249),(1105,15772401871),(1116,927847086018904097),(1122,15772475614),(1135,391843957598208031),(1138,544757697290793403921059741836),(1149,4464621029226963197977),(1155,508960090381475872),(1159,1121523315976560841),(1189,1753174),(1201,1058448728716075162),(1216,119311374639250),(1227,136905574105255),(1240,1116954837042126938),(1251,508942495175229454),(1258,79170139185167),(1259,113259361722383),(1260,563003285641371677),(1261,102816283992218),(1262,85772310077578),(1264,1835104),(1266,463918595744325646),(1270,1008868444844187680),(1285,106115422920864),(1295,30),(1306,106114617516192),(1307,15772401839),(1339,106115422871725),(1350,9187491977930661314694),(1355,508963937799495697),(1365,927840490828922958),(1366,216198623187427345),(1369,391843957598109727),(1377,355810761995763743),(1380,1035911484024561697),(1391,136905574064281),(1404,4169428075954896773158),(1417,544971293066715168),(1430,1008892084948238368),(1435,2031736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x186367849b0ced 0xcf402e803d0341 0xcb402880610b7a 0x16d40fc894b002a) (w 0x74201ec3e90032 0xd3c1e080830f42 0x16e40e3805d0132 0xabc2be881c80cb)) (q (w 0x21421681d107fe 0x7e44a580f304a2 0x1ec3fd888280f7 0x1c6437f80650aae) (w 0x18415c81c10936 0x5402c832d00a2 0x15c0fc80191296 0x163a01ec3e9007a))) (q (q (w 0x1743b2829d09f6 0xae4141848b067a 0x7e44a586d101a2 0x6400a803d0ed6) (w 0x146178821a807b 0x278401e8153143d 0x15e02686ce807b 0x81c1a0814b143d)) (q (w 0x4c59b8057008e 0x1cbc1a1848a80bb 0xa5c25a804d0bee 0x4c02e8009166e) (w 0xf610e83e9007a 0xb40fc802b0255 0xd8419180a68057 0x6400282130682)))) (q (q (q (w 0x6601e81f9005a 0xd0418c83ff1029 0x4c02ec03d002a 0x237c178880480cb) (w 0x1d840d689d90cca 0x7d437f87510d9e 0x541a083e9007e 0x1940fc82a30026)) (q (w 0x4e01e802d0032 0x239403387d3017d 0x16c26384cd08f6 0x4c0028341002e) (w 0x7e401680650546 0xe041c14013807a 0x4c50f4017921e 0x6602686828027))) (q (q (w 0xb2c00e80550d85 0xc3c2d68b2d02ee 0xa2c07482af061a 0x122420a84210632) (w 0xc942908507049a 0x6fc1b58167006e 0x7e425c803d0526 0x22440214055802a)) (q (w 0x16e0fc894b0087 0x71c19b80170531 0xa8c02d871907d2 0x11c25c802d00aa) (w 0x7e400a803d0026 0x1d4401f8684802f 0x7e44a58017007f 0x9ac401829e802f))))) (q (q (q (q (w 0x7d402282cf1106 0x1b1c1f4834105d6 0x10c341871900ba 0x252c00a85b900c2) (w 0xb402381f9065a 0xfc0098017007a 0x6c00bc1f91296 0x17dc07c872e807f)) (q (w 0xfc02b8019009a 0x252c00a8017096a 0x560fc8013008e 0x5a4024843b1111) (w 0x51400980750022 0x5e00d8011802a 0xa414983e106d5 0x5e0088017007a))) (q (q (w 0x5c15182db0939 0x440148019029e 0x4c0238015028a 0x4610e803d03f2) (w 0x4e3fa83c5105d 0x39200ac10d005d 0xec41f4401784aa 0x6600880030682)) (q (w 0xc6400a89810525 0x784079401583f2 0xabc05e80250222 0x674146833f12c6) (w 0x960d381ab0132 0xd8418480130519 0x4e0f681f90b72 0x30410c81d70221)))) (q (q (q (w 0x7b400980f301fe 0x940fc85b90546 0x170c17d80ba8053 0x694012828d03f6) (w 0x2741f4402f8052 0xc02c802f007b 0xbe00c83410022 0x44001802900b1)) (q (w 0xbbc09a40298682 0x20201fc099033a 0x115426284c1046a 0x75c005894b166e) (w 0x954120827505e2 0x16e402c801301fe 0xfc0fc82a303da 0xc1a08019005e))) (q (q (w 0x265c00e400b8022 0x85c191805903ae 0xa8c0f682f1059e 0x64017803f03f2) (w 0x2c1a080110006 0x440018341007a 0x7635981f68017 0xc8c14685c3010a)) (q (w 0xdfc079803d0087 0x6401780590016 0x2e00880030682 0xf60fc80510545) (w 0x28a022c09d0505 0xb3c36881b104d6 0x7b41788013043e 0x16401e8763079a)))))) (q (q (q (q (q (w 0xfc0fc87410d0a 0x4e00880030682 0xdfc07980430089 0x16400c802f0026) (w 0x2c1a080110006 0x4e44e80108017 0x77415780410205 0x3c44ee80bd015e)) (q (w 0x744171828d12c6 0x95c18a80b7033e 0x3cc0148025005a 0x4c02380590032) (w 0x4400183410016 0x29c01582e48007 0x18a419186b313b6 0x240fc821306c2))) (q (q (w 0x6c001400b8006 0xa340ff86908033 0xd8431480730646 0x141200dc01103f2) (w 0x27426e86090156 0xd0400181f907d2 0x9ec01c40258032 0x1f4c02981290096)) (q (w 0xf425384a907d2 0x94242802d09b6 0x440ba801f007e 0x641a08003000a) (w 0x1bfc589875e804b 0xd0c16481b505ae 0x17c069834100ee 0x4244a584b50bee)))) (q (q (q (w 0xd0400180050036 0x94441801903f2 0x17dc01986088053 0x220c014802d07d2) (w 0x252c08480d3004a 0x7e400280190036 0xafa012c3410006 0x60451a801314ee)) (q (w 0x2792009c0030022 0x1414116834315f2 0x182403b80210bee 0x252c00c80131106) (w 0xc0fc8025008e 0x2c00d40258682 0x6e0128a1e8017 0xc253858506d9))) (q (q (w 0x136c0208036804b 0xc045594025804a 0x16840aa870e8053 0xae00d81b3093a) (w 0x170c0ad80790039 0x27401580170546 0xfc18a800b03f2 0x641a08003000a)) (q (w 0x5c1468024802f 0x6c0a2801f007e 0x641a08003000a 0x762c385f6802f) (w 0xd0c28081b51361 0x34c01085f70a0a 0x4240fc801b004e 0xc00283410016))))) (q (q (q (q (w 0x2e00c80171106 0xc00f80990049 0x182200bc01b028a 0x2b7a005c0030016) (w 0xb40fc82a300d2 0x2c0028341002a 0x287c1f480030022 0x9c19d803a800b)) (q (w 0x1824009888303f2 0x1400d81450022 0x72005c0190006 0x64005801709ba) (w 0x7e401380470212 0xd0430480131106 0x2e00180050036 0xb41ca86790545))) (q (q (w 0xc25a80050016 0x28dc001c1f90022 0x2e00188a2800b 0x18ea008c0031189) (w 0x127c26140138916 0x314063401587aa 0x5415d85c5002f 0x1600288828033)) (q (w 0x51405682a700c5 0x8dc071401b8006 0x76001844b088a 0x49a00fc00309a5) (w 0xc0c940258006 0xb600184ac8057 0x1c52017c0030409 0xc2ce40338006)))) (q (q (q (w 0xe6001813c806f 0xa52001c0030169 0x1c013403b844a 0x17242e884fe804f) (w 0x4e2088012807b 0x6a01fc1790071 0x76200dc145022a 0x38401840418a7e)) (q (w 0x74c3e54031868a 0x5a021c68d022e 0x7fc1a04015802a 0x11616a8340802f) (w 0xd02024c541031d 0xec1a0404b85d6 0x8e01183408077 0xd02017c02f0681))) (q (q (w 0x1504136404d86de 0x14e100834080a3 0xd0202aca0b0681 0x1cc1a040578592) (w 0xe001834080b3 0xd02027c04f0681 0x141f4405b813e 0x1761708596800b)) (q (w 0xfe0ae803f00c5 0x2aaa009c0130e19 0x10c2030c89305b6 0x1540304035806a) (w 0xd8c292883a80c3 0x1abc18140658b32 0x5412182450032 0x5740c5812c802b))))))) (q (q (q (q (q (q (w 0xd200cc1450036 0x1c4385401b8686 0xd637d87070c2e 0x19ec364808f0e0d) (w 0x7c349801c80cf 0x19e033863a803f 0x32a034c7bd0009 0x1c6380863b0136)) (q (w 0x1aa43cb8015060d 0x1da439c864d0eea 0x10403740158f7a 0x6340f4820b050e) (w 0x1dc561822b060a 0x106002824909f2 0x1be31f82b10d95 0x540378041075d))) (q (q (w 0x252c50f800500e2 0x1062c486bd071a 0x1af44a5801500e1 0x287c00280410a62) (w 0x19a00ac009071a 0x1af400280150f7a 0x8456140418a0a 0x141248071800a)) (q (w 0x19da037c06f0a0a 0x81c03786330562 0x1b52020c0150082 0x1be368863710ee) (w 0x175c02880010091 0x8bc10485cb053e 0xb3415581b70ae2 0xfd43838067056a)))) (q (q (q (w 0x1a5438186c90c76 0x600281990cf6 0x1ef4084812f0539 0x12416681088093) (w 0x14ac00a8001000a 0xac410e4049943e 0x5400080490212 0x9c456440018a56)) (q (w 0xcb401c85310026 0x9c130810900c6 0x1040008145000e 0x13a000c005002a) (w 0x162003c001023a 0x6c417d822f03d2 0xd8c02d81a7034a 0xbc03b80050076))) (q (q (w 0x560088013800a 0x18c2020c0690d15 0x1c00a805b05ae 0x12600080050d7a) (w 0x84c03280031519 0x10408b803b00d6 0x4400280070026 0x1932001c0010092)) (q (w 0xbc03b8151138e 0x4e02c81e9000a 0x2b2400980430d15 0x9840318039000e) (w 0x1240018145004e 0x61f480010022 0x872001c45f0016 0x2240848005024a))))) (q (q (q (q (w 0xc00285050492 0x1e00083ad005e 0x54435e800902c1 0x2b22009c0070006) (w 0x9c002801307a2 0x1af401f85310212 0x41d6802f000e 0x72000ca1f0006)) (q (w 0x1140f881cb02d6 0x7a4330804b04a6 0x1c411780570482 0x17dc010805f00ee) (w 0xa4c0028011008e 0xb2001c0cd0002 0x11c00180078512 0x27b402f40038002))) (q (q (w 0x287c2828003089e 0x40238109043a 0x2cdc15c829c8007 0x4e00280cd0042) (w 0x11c0088003043a 0x23ec342401d8002 0x7431986890d1a 0x42400185050022)) (q (w 0x16f2001c001008e 0x1d9200ec4570122 0x17c002801d0036 0x1a1200ec94b043a) (w 0xb6319859f10ea 0xb400e806f0d95 0x11c001832d1296 0x8ba001c0110002)))) (q (q (q (w 0x184a00ec22b01d6 0x146c00e86cb152e 0x72c02281e90b32 0xc401b801f13ae) (w 0x11c238800701c2 0x141400180050022 0x4c50f40078002 0x8740038109008e)) (q (w 0x1e0088001008e 0x4e2fb801b0009 0x8b4120860d0bf9 0x275c0c180608037) (w 0x4c02387350036 0xcb44a58003000a 0x40088047000e 0xfa400080470212))) (q (q (w 0x1e00583e88007 0x19ac32440038006 0x14c12083ca8027 0xc08481450626) (w 0x6e0028001008e 0xb6c00d88930045 0xc0a281310026 0xc3a009c0010022)) (q (w 0xc0a280130cc2 0x1cf2000c3e90002 0x241a001c7610722 0xc02f8249048e) (w 0x27842828207000a 0x2cda001c00b143e 0x5450f400b8db6 0x12740bf80328027)))))) (q (q (q (q (w 0x1742828249155a 0x1400084850042 0xe00182070022 0x81c002800b0a09) (w 0x4c50f81090006 0xc08e800c8007 0x2c0ac89e08017 0x132005ca1f0006)) (q (w 0xa9400080d501b2 0x361318059002e 0xf4c0c889e50fb1 0x9445c89d5006a) (w 0x1400c80110072 0x9840058027028a 0xf40b740138006 0x1c3403681b70a3a))) (q (q (w 0x664002870b0e0e 0x17da00ac00101da 0x6600580178012 0x9c03b80291055) (w 0xac45c401b836e 0x1400a80190036 0x12ec00080130012 0x46400681090016)) (q (w 0x66295800304c2 0x6dc55982e7001d 0x2400a8019002e 0x42408c852b000a) (w 0x3400584bb004e 0x4c000800304c2 0x8a001c3e9143e 0x15fc449805505b6)))) (q (w 0x6000800302fa 0x1424e802110a5 0x275c2828003008e 0xfa400280110002) (w 0x7d3000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h61 h79 h92 h95 h109 h120 h123 h125 h126 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2575931 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1070,Z2065,Z3854⟩,⟨Z336,Z1282,Z2266,(R Z3970 u79 79)⟩,⟨(R Z614 u92 92),Z1623,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4070⟩,⟨Z822,Z1881,Z2994,(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1120 82),(R u98 Z2158 98),(R Z3908 u109 109)⟩,⟨Z401,Z1381,Z2344,(R Z3997 u109 109)⟩,⟨Z700,(R u98 (R u65 Z1694 65) 98),Z2681,(R Z4096 u120 120)⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),(R u63 (R u61 Z3127 61) 63),(R u82 Z902 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1182,Z2211,Z3929⟩,⟨Z486,Z1413,(R (R (R Z2458 u47 47) u64 64) u176 176),Z4025⟩,⟨Z722,Z1754,Z2755,Z4115⟩,⟨Z952,Z1995,Z3323,Z952⟩⟩,⟨⟨Z282,(R Z1230 u120 120),Z2241,Z3949⟩,⟨Z558,Z1514,Z2525,Z4052⟩,⟨Z791,(R u34 Z1811 34),(R (R (R Z2880 u55 55) u64 64) u184 184),(R (R Z4132 u109 109) u126 126)⟩,⟨(R u82 Z1008 82),Z2026,Z3635,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1077 18),Z2094,Z3896⟩,⟨(R Z350 u79 79),(R u18 Z1302 18),Z2271,(R Z3975 u79 79)⟩,⟨Z618,Z1646,Z2627,Z4074⟩,⟨(R Z827 u79 79),(R Z1900 u109 109),Z3071,Z4156⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2170,Z3913⟩,⟨Z405,Z1395,Z2370,(R Z4009 u120 120)⟩,⟨Z704,(R u98 Z1730 98),(R Z2699 u120 120),(R Z4101 u126 126)⟩,⟨(R u82 Z909 82),(R u98 Z1950 98),(R u63 (R u61 Z3137 61) 63),(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1191,(R Z2220 u123 123),Z3934⟩,⟨(R Z510 u66 66),Z1479,Z2463,Z4035⟩,⟨Z779,Z1780,Z2789,Z4119⟩,⟨Z963,Z2006,Z3469,Z963⟩⟩,⟨⟨(R Z298 u66 66),(R Z1234 u120 120),Z2250,Z3954⟩,⟨(R Z563 u79 79),Z1527,(R u34 (R u18 Z2551 18) 34),Z4056⟩,⟨Z795,(R u98 Z1828 98),Z2912,(R Z4137 u120 120)⟩,⟨Z1023,Z2041,Z3661,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1103 82),(R u34 Z2122 34),Z3900⟩,⟨(R Z378 u136 136),(R u82 Z1331 82),(R (R Z2298 u47 47) u173 173),Z3983⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1656 u95 95) u128 128),Z2639,Z4080⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),Z3111,Z4160⟩⟩,⟨⟨Z139,Z1156,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3918⟩,⟨(R u65 Z440 65),Z1400,(R (R Z2380 u109 109) u126 126),Z4013⟩,⟨Z714,(R u98 Z1736 98),Z2739,Z4105⟩,⟨Z917,(R (R (R Z1979 u47 47) u55 55) u167 167),(R u61 Z3186 61),Z917⟩⟩,⟨⟨(R u65 Z232 65),Z1202,Z2224,Z3938⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),Z2474,Z4041⟩,⟨Z783,Z1792,(R u127 Z2846 127),(R Z4124 u109 109)⟩,⟨Z970,Z2010,Z3493,Z970⟩⟩,⟨⟨Z310,Z1265,Z2255,Z3959⟩,⟨Z595,Z1534,(R u98 (R u82 Z2577 82) 98),(R Z4061 u120 120)⟩,⟨Z814,(R u98 Z1838 98),Z2948,Z4143⟩,⟨Z1053,Z2052,Z3756,Z1053⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1113 82),(R u98 Z2151 98),Z3904⟩,⟨Z392,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2339,Z3992⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),(R Z2646 u123 123),(R Z4084 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4165⟩⟩,⟨⟨Z176,(R Z1177 u95 95),Z2201,Z3924⟩,⟨(R u65 Z447 65),Z1404,(R (R Z2430 u79 79) u109 109),Z4017⟩,⟨Z718,(R u98 Z1742 98),(R Z2750 u125 125),(R Z4110 u120 120)⟩,⟨Z948,Z1985,(R u127 Z3260 127),Z948⟩⟩,⟨⟨(R u65 Z239 65),Z1214,Z2233,Z3944⟩,⟨Z546,Z1503,(R Z2486 u128 128),(R Z4046 u120 120)⟩,⟨Z787,Z1798,(R u127 Z2852 127),(R Z4128 u109 109)⟩,⟨(R u18 Z985 18),Z2019,Z3559,(R u18 Z985 18)⟩⟩,⟨⟨Z329,Z1273,Z2259,(R Z3965 u79 79)⟩,⟨Z604,(R Z1551 u126 126),Z2594,Z4066⟩,⟨Z818,Z1850,(R (R Z2961 u123 123) u125 125),Z4147⟩,⟨Z1063,(R Z2061 u120 120),Z3816,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1072,Z2077,Z3866⟩,⟨Z342,Z1285,Z2267,(R (R Z3971 u79 79) u109 109)⟩,⟨(R Z615 u92 92),(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4071⟩,⟨Z823,Z1882,Z2995,(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1121 82),(R u98 Z2160 98),Z3909⟩,⟨Z402,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2345,(R Z3998 u109 109)⟩,⟨Z701,(R u98 (R u65 Z1695 65) 98),Z2682,Z4098⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),(R u63 (R u61 Z3128 61) 63),(R u82 Z903 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1184,Z2214,(R Z3930 u109 109)⟩,⟨Z497,Z1418,(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z4030 u120 120)⟩,⟨Z723,Z1763,Z2767,Z4116⟩,⟨Z953,Z1997,Z3324,Z953⟩⟩,⟨⟨Z287,(R Z1231 u120 120),Z2242,Z3950⟩,⟨(R Z559 u79 79),Z1515,Z2537,Z4053⟩,⟨Z792,(R u34 Z1814 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4134⟩,⟨(R u82 Z1009 82),Z2029,Z3639,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1081 18),Z2100,(R Z3897 u79 79)⟩,⟨(R Z351 u79 79),(R u82 Z1319 82),(R u61 Z2282 61),(R (R Z3977 u79 79) u120 120)⟩,⟨Z622,(R (R Z1653 u92 92) u95 95),Z2630,(R Z4075 u120 120)⟩,⟨(R Z828 u79 79),(R Z1903 u109 109),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4157 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z3914 u120 120)⟩,⟨(R u1 Z421 1),Z1397,(R (R Z2376 u109 109) u126 126),(R Z4010 u120 120)⟩,⟨Z706,(R u98 Z1731 98),Z2700,(R Z4102 u126 126)⟩,⟨(R u82 Z910 82),Z1955,(R u63 (R u61 Z3138 61) 63),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1192,(R Z2221 u123 123),Z3935⟩,⟨Z512,Z1481,Z2466,Z4038⟩,⟨Z780,Z1781,(R (R Z2801 u120 120) u126 126),(R Z4120 u120 120)⟩,⟨Z964,Z2007,Z3488,Z964⟩⟩,⟨⟨Z300,Z1235,Z2252,Z3955⟩,⟨(R Z564 u79 79),Z1528,(R u34 (R u18 Z2557 18) 34),Z4058⟩,⟨Z796,(R u98 Z1829 98),(R u61 Z2918 61),Z4139⟩,⟨Z1048,Z2042,Z3697,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1107 82),(R u34 Z2128 34),Z3901⟩,⟨Z380,(R u82 Z1332 82),Z2329,Z3986⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2641 u123 123),Z4081⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1917 34),(R (R Z3118 u123 123) u128 128),(R Z4161 u126 126)⟩⟩,⟨⟨(R Z165 u2 2),Z1158,Z2197,(R Z3919 u79 79)⟩,⟨(R u65 Z441 65),Z1401,(R u127 Z2414 127),Z4014⟩,⟨Z715,(R u98 Z1737 98),Z2742,Z4107⟩,⟨Z922,(R (R (R Z1982 u47 47) u55 55) u167 167),(R u61 Z3187 61),Z922⟩⟩,⟨⟨(R u65 Z233 65),Z1210,Z2228,(R Z3939 u126 126)⟩,⟨Z531,(R (R Z1497 u95 95) u125 125),(R Z2482 u128 128),Z4042⟩,⟨Z784,Z1794,(R u127 Z2847 127),(R Z4125 u109 109)⟩,⟨(R u18 Z972 18),Z2011,Z3495,(R u18 Z972 18)⟩⟩,⟨⟨Z315,Z1267,Z2256,(R Z3960 u126 126)⟩,⟨Z596,Z1538,(R u98 (R u82 Z2583 82) 98),Z4062⟩,⟨Z815,(R u98 Z1839 98),Z2958,Z4144⟩,⟨Z1057,Z2055,Z3765,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1114 82),(R u98 Z2152 98),Z3905⟩,⟨Z396,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2341,Z3994⟩,⟨(R Z694 u142 142),(R u34 (R u1 Z1669 1) 34),Z2647,Z4086⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),(R (R Z3123 u92 92) u128 128),(R Z4166 u126 126)⟩⟩,⟨⟨Z184,(R Z1179 u95 95),Z2203,Z3925⟩,⟨(R u65 Z449 65),Z1406,Z2435,Z4019⟩,⟨Z719,(R u98 (R Z1745 u66 66) 98),(R Z2751 u125 125),Z4112⟩,⟨Z949,Z1986,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z949⟩⟩,⟨⟨Z244,Z1216,Z2235,Z3945⟩,⟨Z547,Z1504,(R Z2487 u128 128),Z4048⟩,⟨Z788,(R u34 Z1800 34),(R Z2855 u120 120),(R (R Z4129 u109 109) u120 120)⟩,⟨(R u82 Z997 82),Z2020,Z3582,(R u82 Z997 82)⟩⟩,⟨⟨Z330,Z1274,Z2261,(R Z3966 u79 79)⟩,⟨Z609,(R Z1552 u126 126),Z2604,Z4067⟩,⟨Z819,Z1852,(R (R Z2964 u123 123) u125 125),Z4148⟩,⟨Z1064,(R Z2062 u120 120),Z3817,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1074,Z2089,Z3868⟩,⟨Z345,(R u18 Z1297 18),Z2268,(R Z3972 u79 79)⟩,⟨(R Z616 u92 92),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2623,Z4072⟩,⟨(R Z825 u79 79),Z1888,(R Z3016 u126 126),Z4153⟩⟩,⟨⟨(R u65 Z125 65),Z1129,(R u98 Z2161 98),Z3910⟩,⟨Z403,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2354,Z4000⟩,⟨Z702,(R u34 Z1721 34),Z2693,Z4099⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R u63 (R u61 Z3135 61) 63),(R u82 Z906 82)⟩⟩,⟨⟨Z194,Z1187,(R Z2217 u123 123),Z3931⟩,⟨Z498,Z1447,(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z4033 u126 126)⟩,⟨Z777,Z1769,Z2776,Z4117⟩,⟨Z961,Z1999,Z3328,Z961⟩⟩,⟨⟨Z288,(R Z1232 u120 120),Z2247,(R Z3951 u109 109)⟩,⟨(R Z560 u79 79),Z1516,Z2538,Z4054⟩,⟨Z793,(R u98 Z1826 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4135⟩,⟨(R u82 Z1012 82),Z2031,Z3641,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1089 18),Z2106,Z3898⟩,⟨(R Z352 u79 79),(R u82 Z1322 82),(R u61 Z2284 61),(R Z3979 u79 79)⟩,⟨Z650,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2633,Z4077⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1904 u109 109),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4158 u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3916⟩,⟨(R u65 Z434 65),Z1398,(R (R Z2378 u109 109) u126 126),Z4011⟩,⟨Z707,(R u98 Z1732 98),Z2730,Z4103⟩,⟨(R u82 Z914 82),Z1958,(R u63 (R u61 Z3139 61) 63),(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1196,(R Z2222 u123 123),(R Z3936 u120 120)⟩,⟨Z518,Z1490,Z2468,Z4039⟩,⟨Z781,Z1789,(R (R Z2805 u120 120) u126 126),Z4122⟩,⟨Z966,Z2008,Z3489,Z966⟩⟩,⟨⟨Z308,Z1260,Z2253,(R Z3957 u120 120)⟩,⟨Z565,Z1529,(R u34 (R u18 Z2560 18) 34),Z4059⟩,⟨Z797,(R u98 Z1836 98),Z2946,(R Z4140 u126 126)⟩,⟨Z1051,Z2044,Z3729,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1108 82),(R u98 Z2145 98),Z3902⟩,⟨Z385,(R u82 Z1334 82),Z2332,Z3987⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 (R u1 Z1663 1) 34),(R Z2642 u123 123),Z4082⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1918 34),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4163 u120 120)⟩⟩,⟨⟨Z172,Z1168,Z2198,Z3921⟩,⟨(R u65 Z443 65),Z1402,(R u127 Z2416 127),(R Z4015 u126 126)⟩,⟨Z716,(R u98 Z1739 98),(R Z2747 u125 125),Z4108⟩,⟨Z934,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3196,Z934⟩⟩,⟨⟨(R u65 Z237 65),Z1211,Z2229,(R Z3940 u79 79)⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),(R Z2484 u128 128),Z4044⟩,⟨Z785,Z1795,(R u127 Z2849 127),(R Z4126 u109 109)⟩,⟨(R u18 Z981 18),Z2013,Z3496,(R u18 Z981 18)⟩⟩,⟨⟨Z318,Z1268,Z2257,(R Z3962 u79 79)⟩,⟨Z598,Z1540,(R u98 (R u82 Z2586 82) 98),Z4063⟩,⟨Z816,(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),(R Z4145 u120 120)⟩,⟨Z1058,(R Z2058 u120 120),Z3773,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1115 82),(R u98 Z2154 98),Z3906⟩,⟨Z398,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2342,Z3995⟩,⟨(R Z695 u142 142),(R u98 (R u65 Z1689 65) 98),Z2652,Z4090⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R u63 (R u61 Z3125 61) 63),(R Z4167 u126 126)⟩⟩,⟨⟨Z185,(R Z1180 u95 95),Z2207,Z3927⟩,⟨(R u65 Z450 65),Z1407,Z2446,Z4023⟩,⟨Z720,Z1746,(R Z2752 u125 125),(R Z4113 u126 126)⟩,⟨Z950,Z1989,Z3317,Z950⟩⟩,⟨⟨Z275,Z1222,Z2236,Z3946⟩,⟨Z548,Z1512,Z2488,(R Z4049 u126 126)⟩,⟨Z789,(R u34 Z1801 34),Z2875,(R Z4130 u109 109)⟩,⟨(R u82 Z999 82),Z2021,Z3602,(R u82 Z999 82)⟩⟩,⟨⟨Z332,Z1277,Z2262,(R Z3968 u79 79)⟩,⟨(R Z612 u92 92),Z1606,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4068⟩,⟨Z820,Z1866,Z2965,Z4149⟩,⟨Z1065,(R Z2063 u120 120),Z3823,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1076,Z2093,Z3895⟩,⟨(R Z348 u79 79),(R u18 Z1299 18),Z2269,(R Z3974 u79 79)⟩,⟨(R Z617 u92 92),(R (R (R Z1631 u31 31) u64 64) u160 160),Z2624,Z4073⟩,⟨(R Z826 u79 79),Z1894,(R Z3017 u126 126),(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),Z1135,(R u98 Z2163 98),Z3912⟩,⟨Z404,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2368,Z4008⟩,⟨Z703,(R u34 (R Z1729 u2 2) 34),(R Z2696 u120 120),Z4100⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R u63 (R u61 Z3136 61) 63),(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1190,(R Z2219 u123 123),Z3933⟩,⟨(R Z509 u66 66),Z1478,Z2462,Z4034⟩,⟨Z778,Z1778,Z2778,Z4118⟩,⟨Z962,Z2005,Z3355,Z962⟩⟩,⟨⟨Z293,(R Z1233 u120 120),Z2249,Z3952⟩,⟨(R Z561 u79 79),Z1525,Z2539,(R Z4055 u109 109)⟩,⟨Z794,(R u98 Z1827 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4136⟩,⟨(R Z1021 u92 92),Z2039,Z3645,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1093 18),(R Z2112 u109 109),Z3899⟩,⟨(R Z377 u136 136),(R u82 Z1323 82),(R u61 Z2293 61),(R (R Z3980 u79 79) u126 126)⟩,⟨Z652,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2636,(R Z4078 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R (R (R Z3096 u59 59) u64 64) u188 188),Z4159⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z3917 u126 126)⟩,⟨(R u65 Z437 65),Z1399,(R (R Z2379 u109 109) u126 126),Z4012⟩,⟨Z713,(R u98 Z1735 98),Z2736,(R Z4104 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1959,(R u63 (R u61 Z3140 61) 63),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1199,Z2223,Z3937⟩,⟨Z519,(R (R Z1495 u95 95) u125 125),Z2470,(R Z4040 u109 109)⟩,⟨Z782,Z1791,(R u127 Z2843 127),(R Z4123 u126 126)⟩,⟨Z967,Z2009,Z3491,Z967⟩⟩,⟨⟨Z309,Z1262,Z2254,Z3958⟩,⟨Z593,Z1532,(R u34 (R u18 Z2561 18) 34),Z4060⟩,⟨Z803,(R u98 Z1837 98),Z2947,Z4142⟩,⟨Z1052,Z2046,Z3745,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1109 82),(R u98 Z2148 98),Z3903⟩,⟨Z391,Z1341,Z2333,Z3988⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 (R u1 Z1666 1) 34),(R Z2645 u123 123),(R Z4083 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1923 34),(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨Z173,(R Z1176 u95 95),Z2200,Z3923⟩,⟨(R u65 Z446 65),Z1403,(R u127 Z2425 127),(R Z4016 u126 126)⟩,⟨Z717,(R u98 Z1740 98),(R Z2748 u125 125),Z4109⟩,⟨Z935,(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R Z3203 u64 64) u190 190),Z935⟩⟩,⟨⟨(R u65 Z238 65),Z1213,Z2230,Z3942⟩,⟨Z542,Z1500,(R Z2485 u128 128),Z4045⟩,⟨Z786,Z1796,(R u127 Z2850 127),(R Z4127 u109 109)⟩,⟨(R u18 Z984 18),Z2016,Z3521,(R u18 Z984 18)⟩⟩,⟨⟨Z320,Z1271,Z2258,(R Z3964 u79 79)⟩,⟨Z600,(R Z1548 u126 126),(R u98 (R u82 Z2587 82) 98),(R Z4064 u126 126)⟩,⟨Z817,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),(R Z4146 u120 120)⟩,⟨Z1059,(R Z2060 u120 120),Z3800,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1119 82),(R u98 Z2157 98),Z3907⟩,⟨Z400,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2343,Z3996⟩,⟨Z698,(R u98 (R u65 Z1692 65) 98),Z2671,Z4094⟩,⟨(R u82 Z901 82),(R u98 Z1938 98),(R u63 (R u61 Z3126 61) 63),(R u82 Z901 82)⟩⟩,⟨⟨Z186,(R Z1181 u95 95),Z2209,Z3928⟩,⟨(R u65 Z452 65),Z1412,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z4024 u109 109)⟩,⟨Z721,Z1751,Z2753,(R Z4114 u109 109)⟩,⟨Z951,Z1990,Z3321,Z951⟩⟩,⟨⟨Z276,Z1225,Z2240,Z3948⟩,⟨Z554,Z1513,Z2513,Z4050⟩,⟨Z790,(R u34 Z1810 34),Z2878,(R Z4131 u109 109)⟩,⟨(R u82 Z1000 82),Z2025,Z3632,(R u82 Z1000 82)⟩⟩,⟨⟨Z333,Z1280,Z2265,(R Z3969 u79 79)⟩,⟨Z613,Z1617,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4069 u109 109)⟩,⟨Z821,Z1877,Z2989,Z4150⟩,⟨Z1069,Z2064,Z3849,Z1069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
