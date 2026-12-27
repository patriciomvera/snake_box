import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2573409 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115490054320) (lf 16980549875) (lf 141838208024582)) (node (lf 1237015) (lf 1008921229187940496) (lf 3522881) (lf 1237015)) (node (lf 127005338427527) (lf 14967087307) (lf 136349643374616) (lf 127005338427527)) (node (lf 2007225) (lf 136905372803303) (lf 2007225) (lf 2007225))) (node (node (lf 110510650499207) (lf 117661167575174) (lf 1024115) (lf 110510650499207)) (node (lf 6789122479188201341064) (lf 7852433429) (lf 3490135) (lf 6789122479188201341064)) (node (lf 1433647) (lf 68725987057741) (lf 1966192) (lf 1433647)) (node (lf 66524816023607) (lf 130857723248842) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 112710479126669) (lf 6241755211) (lf 1958111) (lf 112710479126669)) (node (lf 8117414157133615939732) (lf 999917878962176150) (lf 3539303) (lf 8117414157133615939732)) (node (lf 62125695688745) (lf 139103322218653) (lf 138550948364346) (lf 62125695688745)) (node (lf 103916399583387) (lf 16040911023) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 3422724115) (lf 1712209) (lf 3440943) (lf 3422724115)) (node (lf 123705863938201) (lf 136903762043093) (lf 3187075) (lf 123705863938201)) (node (lf 12550856883) (lf 1859683) (lf 133056342933606) (lf 12550856883)) (node (lf 16980091067) (lf 134706483716307) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 1543626759) (lf 696397) (lf 16712114389) (lf 1543626759)) (node (lf 100615582834835) (lf 1522279351851835410) (lf 3293509) (lf 100615582834835)) (node (lf 2751782921) (lf 14967005387) (lf 123155772080156) (lf 2751782921)) (node (lf 1499191) (lf 136355549880550) (lf 1499191) (lf 1499191))) (node (node (lf 5033287691) (lf 14564270279) (lf 2072701) (lf 5033287691)) (node (lf 7969822190145161560200) (lf 14295916693) (lf 3440993) (lf 7969822190145161560200)) (node (lf 1360113478899384334) (lf 15101305037) (lf 105565330604086) (lf 1360113478899384334)) (node (lf 12953526455) (lf 130857051963562) (lf 12953526455) (lf 12953526455))) (node (node (lf 3154255887) (lf 14027432139) (lf 3350935) (lf 3154255887)) (node (lf 18143888220177) (lf 53332287348821) (lf 3441009) (lf 18143888220177)) (node (lf 62126769446953) (lf 15101321431) (lf 136352327729216) (lf 62126769446953)) (node (lf 103366643761306) (lf 1657386792259289136) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 10403094675) (lf 7584096337) (lf 3309875) (lf 10403094675)) (node (lf 123705863905425) (lf 136903762043081) (lf 1179664) (lf 123705863905425)) (node (lf 16308986035) (lf 1612345848116297798) (lf 138554572243056) (lf 16308986035)) (node (lf 139101174472861) (lf 134156727894194) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 13355786375) (lf 1745101) (lf 1693419987324829752) (lf 13355786375)) (node (lf 118209782161559) (lf 16309215443) (lf 3359055) (lf 118209782161559)) (node (lf 12550791339) (lf 122060556353738) (lf 138548935098396) (lf 12550791339)) (node (lf 1396146124410372118) (lf 16040960203) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 11476787339) (lf 14027399305) (lf 8389369917) (lf 11476787339)) (node (lf 10537361547) (lf 14832803989) (lf 3539297) (lf 10537361547)) (node (lf 1071953480082866342) (lf 14832803997) (lf 138550679928886) (lf 1071953480082866342)) (node (lf 136901614297241) (lf 16175177933) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 82209907429036952849072140) (lf 14832771277) (lf 3293453) (lf 82209907429036952849072140)) (node (lf 53328528777233) (lf 66526426882073) (lf 3309941) (lf 53328528777233)) (node (lf 132503030849681) (lf 1585320401323098144) (lf 136353804124246) (lf 132503030849681)) (node (lf 35738222026781) (lf 1085498367919390896) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 12013756563) (lf 132506252353741) (lf 3473719) (lf 12013756563)) (node (lf 1008894837687255184) (lf 136903762026649) (lf 138548129792016) (lf 1008894837687255184)) (node (lf 133602945163411) (lf 131407143526567) (lf 133602945163411) (lf 133602945163411)) (node (lf 1441187618913452080) (lf 2007157) (lf 1441187618913452080) (lf 1441187618913452080)))) (node (node (node (lf 11208417415) (lf 6912925767) (lf 136905574121656) (lf 11208417415)) (node (lf 963853893275631750) (lf 1089988771796639890) (lf 3293523) (lf 963853893275631750)) (node (lf 4094009387) (lf 122059885199514) (lf 1572928) (lf 4094009387)) (node (lf 100617260679318) (lf 16040878283) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13624500363) (lf 1663051) (lf 139104597410012) (lf 13624500363)) (node (lf 1286173) (lf 1540278906820018198) (lf 3359079) (lf 1286173)) (node (lf 1450033) (lf 139103322218709) (lf 126456320278586) (lf 1450033)) (node (lf 136902151184537) (lf 1974511) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 6493974569610265067656) (lf 15906480269) (lf 3309861) (lf 6493974569610265067656)) (node (lf 53330676293657) (lf 66526963769417) (lf 3424633) (lf 53330676293657)) (node (lf 131953275027600) (lf 1013431976714764496) (lf 133055940280416) (lf 131953275027600)) (node (lf 12953559227) (lf 7852679251) (lf 12953559227) (lf 12953559227))) (node (node (lf 86321931657363) (lf 123709085524113) (lf 3375425) (lf 86321931657363)) (node (lf 1368103) (lf 8265118743802991411352) (lf 117657945423896) (lf 1368103)) (node (lf 1466517) (lf 1071983720075411622) (lf 1466517) (lf 1466517)) (node (lf 106115557171377) (lf 139104933028083) (lf 106115557171377) (lf 106115557171377))))) (node (node (node (node (lf 1138823) (lf 106115490054304) (lf 16443662549) (lf 1138823)) (node (lf 47832447000599) (lf 1080978823225868432) (lf 3547567) (lf 47832447000599)) (node (lf 100067236438150) (lf 14967087259) (lf 138548666662936) (lf 100067236438150)) (node (lf 1548437) (lf 132506789404873) (lf 1548437) (lf 1548437))) (node (node (lf 110511187370119) (lf 126457260597382) (lf 1024059) (lf 110511187370119)) (node (lf 7969714099905612644488) (lf 14564368595) (lf 3539287) (lf 7969714099905612644488)) (node (lf 11142049619144025096206) (lf 53332555702301) (lf 1982578) (lf 11142049619144025096206)) (node (lf 66524279136297) (lf 130857723248810) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 112159850864778) (lf 7315497035) (lf 1949918) (lf 112159850864778)) (node (lf 8117414155484147122316) (lf 999917878962077846) (lf 3244397) (lf 8117414155484147122316)) (node (lf 35737416622097) (lf 139103053717661) (lf 123158187999296) (lf 35737416622097)) (node (lf 102816351084699) (lf 1657386792527921232) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 3422740499) (lf 6510223437) (lf 3457327) (lf 3422740499)) (node (lf 106113677893777) (lf 119311441764505) (lf 3244411) (lf 106113677893777)) (node (lf 12282388627) (lf 23757471843) (lf 136354877866086) (lf 12282388627)) (node (lf 139100906021021) (lf 134706483716275) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 9597689991) (lf 178126521466952) (lf 1693419988130267224) (lf 9597689991)) (node (lf 118207768879251) (lf 14430150867) (lf 3342661) (lf 118207768879251)) (node (lf 1400875) (lf 14967005339) (lf 126454307012636) (lf 1400875)) (node (lf 1396146674501828646) (lf 131957033582792) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 5033517067) (lf 15638012103) (lf 8389566573) (lf 5033517067)) (node (lf 102814874558611) (lf 14832836821) (lf 3473761) (lf 102814874558611)) (node (lf 1360112928808026126) (lf 16980386013) (lf 123157516910646) (lf 1360112928808026126)) (node (lf 12416639129) (lf 1941613) (lf 12416639129) (lf 12416639129))) (node (node (lf 3154239499) (lf 14832738507) (lf 3482023) (lf 3154239499)) (node (lf 35736342732825) (lf 53332287348809) (lf 3457393) (lf 35736342732825)) (node (lf 62126769446929) (lf 1827031) (lf 123159664394326) (lf 62126769446929)) (node (lf 846779546229620890) (lf 132507057856689) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 10403111059) (lf 6510223377) (lf 3326259) (lf 10403111059)) (node (lf 123708011454617) (lf 119311441666201) (lf 102264245534736) (lf 123708011454617)) (node (lf 16308920467) (lf 1612345848116297766) (lf 138554706460786) (lf 16308920467)) (node (lf 16980091037) (lf 134156727763122) (lf 16980091037) (lf 16980091037)))) (node (node (node (lf 10134610055) (lf 14228750536) (lf 136905641238745) (lf 10134610055)) (node (lf 118209782145171) (lf 14430134419) (lf 3440975) (lf 118209782145171)) (node (lf 11745452171) (lf 122060556353690) (lf 1425454) (lf 11745452171)) (node (lf 101167352135846) (lf 16040960171) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13624270987) (lf 15638143177) (lf 68727329366077) (lf 13624270987)) (node (lf 12550643867) (lf 1540279456911474758) (lf 3228003) (lf 12550643867)) (node (lf 1071953480082866318) (lf 16980353229) (lf 105565599039546) (lf 1071953480082866318)) (node (lf 12953526425) (lf 16980484301) (lf 12953526425) (lf 12953526425))) (node (node (lf 82209907429036952849072136) (lf 15906513101) (lf 3522833) (lf 82209907429036952849072136)) (node (lf 53330676293661) (lf 66526963769429) (lf 3342709) (lf 53330676293661)) (node (lf 132504104607889) (lf 1585320401323032608) (lf 138552827412566) (lf 132504104607889)) (node (lf 68723839311931) (lf 1085498367650955440) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 14161240211) (lf 123709085556881) (lf 3506487) (lf 14161240211)) (node (lf 1008911880453062808) (lf 136904298930377) (lf 1245208) (lf 1008911880453062808)) (node (lf 133603213598867) (lf 1071984270166999238) (lf 133603213598867) (lf 133603213598867)) (node (lf 1441187618913452064) (lf 68727597867123) (lf 1441187618913452064) (lf 1441187618913452064)))) (node (node (node (lf 13355901063) (lf 118210990497927) (lf 136905573990584) (lf 13355901063)) (node (lf 84628054252200188107210772) (lf 1744981) (lf 3342675) (lf 84628054252200188107210772)) (node (lf 3020251149) (lf 1810525) (lf 1753174) (lf 3020251149)) (node (lf 1515577) (lf 16040878251) (lf 1515577) (lf 1515577))) (node (node (lf 7453250302387237781643) (lf 181424519471114) (lf 139104597409980) (lf 7453250302387237781643)) (node (lf 121506840682651) (lf 122610110882003) (lf 3424615) (lf 121506840682651)) (node (lf 35737416622125) (lf 123709890928797) (lf 131953878499386) (lf 35737416622125)) (node (lf 1531963) (lf 16175194343) (lf 1531963) (lf 1531963))) (node (node (lf 7674566190327676371080) (lf 183623811153990) (lf 3326245) (lf 7674566190327676371080)) (node (lf 53330676293649) (lf 53332287234073) (lf 3449251) (lf 53330676293649)) (node (lf 131954281685136) (lf 1013431976714764448) (lf 136354475212896) (lf 131954281685136)) (node (lf 106115557187741) (lf 7852679219) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 117108257235091) (lf 132505178546321) (lf 3440961) (lf 117108257235091)) (node (lf 56628540203047) (lf 9150562459341049888920) (lf 123155503644696) (lf 56628540203047)) (node (lf 2007219) (lf 1908841) (lf 2007219) (lf 2007219)) (node (lf 106115557105825) (lf 136905641320661) (lf 106115557105825) (lf 106115557105825))))) (node (node (node (node (lf 1204359) (lf 106115489988768) (lf 139104933028053) (lf 1204359)) (node (lf 47832446984211) (lf 1728595) (lf 3178821) (lf 47832446984211)) (node (lf 126455515504774) (lf 14832787611) (lf 1277980) (lf 126455515504774)) (node (lf 2007229) (lf 136904835915977) (lf 2007229) (lf 2007229))) (node (node (lf 110511187435657) (lf 126458200121478) (lf 942139) (lf 110511187435657)) (node (lf 7969822186296669536392) (lf 14832804051) (lf 3318163) (lf 7969822186296669536392)) (node (lf 1360113478899417126) (lf 68725987057693) (lf 2031736) (lf 1360113478899417126)) (node (lf 66524279136281) (lf 130857723052202) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 112160656171146) (lf 5167996941) (lf 3293443) (lf 112160656171146)) (node (lf 8117414157133615890572) (lf 999917328870719638) (lf 3342701) (lf 8117414157133615890572)) (node (lf 62126769446959) (lf 139103053652125) (lf 126456722931776) (lf 62126769446959)) (node (lf 103366643826858) (lf 1657386792527921200) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 5570224147) (lf 7583965261) (lf 3506479) (lf 5570224147)) (node (lf 123705863938193) (lf 123709622509769) (lf 3383707) (lf 123705863938193)) (node (lf 16308953267) (lf 16309346531) (lf 138553901154406) (lf 16308953267)) (node (lf 12953559197) (lf 134706483585203) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 10134560903) (lf 1679561) (lf 1693419988130267192) (lf 10134560903)) (node (lf 100615582834823) (lf 118211795902611) (lf 3162443) (lf 100615582834823)) (node (lf 1342104577746755594) (lf 14966939803) (lf 131951865233436) (lf 1342104577746755594)) (node (lf 1396146674501828630) (lf 136355080093896) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 10403029131) (lf 14564335817) (lf 8389566557) (lf 10403029131)) (node (lf 10537361555) (lf 16443449557) (lf 3490145) (lf 10537361555)) (node (lf 97318524510375) (lf 15101304989) (lf 126456051843126) (lf 97318524510375)) (node (lf 16711622839) (lf 1639378441399271468) (lf 16711622839) (lf 16711622839))) (node (node (lf 96216999387275) (lf 15906480331) (lf 3514795) (lf 96216999387275)) (node (lf 53328528777241) (lf 66526963769431) (lf 3506545) (lf 53328528777241)) (node (lf 106114751783057) (lf 1843297) (lf 131955757547606) (lf 106114751783057)) (node (lf 102816283967642) (lf 1085498367919587536) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 12013723795) (lf 7583965201) (lf 3359031) (lf 12013723795)) (node (lf 123708011454609) (lf 136904298930389) (lf 117657408552976) (lf 123708011454609)) (node (lf 102816619585683) (lf 1612345848116068390) (lf 138555109113976) (lf 102816619585683)) (node (lf 1581121) (lf 1099011914909499570) (lf 1581121) (lf 1581121)))) (node (node (node (lf 11208351879) (lf 1630279) (lf 136904835801273) (lf 11208351879)) (node (lf 118209782145159) (lf 133605092909203) (lf 3490127) (lf 118209782145159)) (node (lf 12550758539) (lf 122060556288154) (lf 1490998) (lf 12550758539)) (node (lf 101167352135830) (lf 15906660523) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 11476885643) (lf 15638012041) (lf 139104664527069) (lf 11476885643)) (node (lf 12550627475) (lf 1540279456911474710) (lf 3309923) (lf 12550627475)) (node (lf 1071953480082833550) (lf 14832738461) (lf 117660227125306) (lf 1071953480082833550)) (node (lf 16711688377) (lf 139104396091597) (lf 16711688377) (lf 16711688377))) (node (node (lf 97316510998665) (lf 15906611405) (lf 3522841) (lf 97316510998665)) (node (lf 35736342700049) (lf 53332287332377) (lf 3252619) (lf 35736342700049)) (node (lf 105564995960976) (lf 1585320401054597152) (lf 126458870415456) (lf 105564995960976)) (node (lf 35738221912093) (lf 1990771) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 14161436819) (lf 132505178579089) (lf 3522871) (lf 14161436819)) (node (lf 1008911880453062800) (lf 123709622395033) (lf 100065759117336) (lf 1008911880453062800)) (node (lf 1515699) (lf 1071984270166999206) (lf 1515699) (lf 1515699)) (node (lf 1441187618913386528) (lf 68727597867093) (lf 1441187618913386528) (lf 1441187618913386528)))) (node (node (node (lf 13356032135) (lf 127007083520135) (lf 136904768684216) (lf 13356032135)) (node (lf 88520954929301) (lf 6241820755) (lf 3359063) (lf 88520954929301)) (node (lf 7315234859) (lf 68725987057749) (lf 1835104) (lf 7315234859)) (node (lf 35737953558569) (lf 16040681643) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 9887797121271134789642) (lf 1679563) (lf 139104597278908) (lf 9887797121271134789642)) (node (lf 121506840682645) (lf 122610110881943) (lf 3457383) (lf 121506840682645)) (node (lf 62125695688749) (lf 139103322218701) (lf 133053390143546) (lf 62125695688749)) (node (lf 4094124075) (lf 1958119) (lf 4094124075) (lf 4094124075))) (node (node (lf 7674638247921714299016) (lf 183623811153934) (lf 3162411) (lf 7674638247921714299016)) (node (lf 88521223381137) (lf 66526963769369) (lf 3506553) (lf 88521223381137)) (node (lf 1466419) (lf 1013431976714698912) (lf 138553498501216) (lf 1466419)) (node (lf 139101174472891) (lf 64329148424243) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10537345173) (lf 132506252353681) (lf 3473729) (lf 10537345173)) (node (lf 100617059360903) (lf 9150593986187708924056) (lf 126454038577176) (lf 100617059360903)) (node (lf 1548473) (lf 66528037642343) (lf 1548473) (lf 1548473)) (node (lf 106115288670369) (lf 16712114419) (lf 106115288670369) (lf 106115288670369))))) (node (node (node (node (lf 9799024774) (lf 106115221553312) (lf 16980582645) (lf 9799024774)) (node (lf 47832446984199) (lf 47834460741651) (lf 3227973) (lf 47832446984199)) (node (lf 126456052375686) (lf 14832722075) (lf 117658213859356) (lf 126456052375686)) (node (lf 1098981675520901268) (lf 136905372803273) (lf 1098981675520901268) (lf 1098981675520901268))) (node (node (lf 2885804043) (lf 14027399367) (lf 207816020082746) (lf 2885804043)) (node (lf 7969822190145161576584) (lf 16443416787) (lf 3375457) (lf 7969822190145161576584)) (node (lf 1360113478899417102) (lf 15101305045) (lf 2064508) (lf 1360113478899417102)) (node (lf 66524816023577) (lf 129757540335786) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 1171471) (lf 7315628109) (lf 3326211) (lf 1171471)) (node (lf 1318945) (lf 1777753) (lf 3375473) (lf 1318945)) (node (lf 62125695688721) (lf 1843423) (lf 131954281152576) (lf 62125695688721)) (node (lf 103366643826842) (lf 1657386792527724592) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 10134659219) (lf 6510223433) (lf 3522863) (lf 10134659219)) (node (lf 106113677861009) (lf 123709622509721) (lf 85771570872336) (lf 106113677861009)) (node (lf 12550824083) (lf 16242229475) (lf 133057014022256) (lf 12550824083)) (node (lf 16980123837) (lf 134156727894226) (lf 16980123837) (lf 16980123837)))) (node (node (node (lf 11208302727) (lf 1745097) (lf 1693419988130136120) (lf 11208302727)) (node (lf 118207768879239) (lf 16309199059) (lf 3342667) (lf 118207768879239)) (node (lf 102816082649227) (lf 14161633435) (lf 136349911810076) (lf 102816082649227)) (node (lf 1396146674501730326) (lf 136355549880520) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 10403045515) (lf 15638077641) (lf 8389566525) (lf 10403045515)) (node (lf 102814874558603) (lf 16443482325) (lf 3514795) (lf 102814874558603)) (node (lf 97318524510351) (lf 16980353237) (lf 136351656640566) (lf 97318524510351)) (node (lf 106115288719513) (lf 16980517101) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 96216999387271) (lf 13758980237) (lf 3547567) (lf 96216999387271)) (node (lf 35736342732817) (lf 53332287348761) (lf 3539313) (lf 35736342732817)) (node (lf 132504104607919) (lf 1585320401323098192) (lf 133055269191766) (lf 132504104607919)) (node (lf 1548349) (lf 1085498367919587504) (lf 1548349) (lf 1548349))) (node (node (lf 14161207443) (lf 62128917192721) (lf 3424567) (lf 14161207443)) (node (lf 864779649611399312) (lf 123709622493337) (lf 136349106503696) (lf 864779649611399312)) (node (lf 133603213631667) (lf 1612345298024710182) (lf 133603213631667) (lf 133603213631667)) (node (lf 35737953509409) (lf 133605831098546) (lf 35737953509409) (lf 35737953509409)))) (node (node (node (lf 13355835527) (lf 5839069255) (lf 136905574121688) (lf 13355835527)) (node (lf 819738705199775878) (lf 16309182611) (lf 3539279) (lf 819738705199775878)) (node (lf 102266259726474) (lf 120960373571738) (lf 1523770) (lf 102266259726474)) (node (lf 101167352037526) (lf 15906463915) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 13624369291) (lf 8560262142083443769480) (lf 139104127525053) (lf 13624369291)) (node (lf 12550627467) (lf 1540279456911376406) (lf 3342691) (lf 12550627467)) (node (lf 1071952929991475342) (lf 16980353181) (lf 123157785346106) (lf 1071952929991475342)) (node (lf 16711622809) (lf 138554573168844) (lf 16711622809) (lf 16711622809))) (node (node (lf 114910844559501) (lf 14832738445) (lf 3178789) (lf 114910844559501)) (node (lf 53328528744465) (lf 66526426865689) (lf 3375481) (lf 53328528744465)) (node (lf 131954281685166) (lf 123709890961617) (lf 131956428636256) (lf 131954281685166)) (node (lf 68723839311901) (lf 7852679267) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 7748434236364146507923) (lf 132506252353737) (lf 3350935) (lf 7748434236364146507923)) (node (lf 19596148776) (lf 136903761928345) (lf 105563317338136) (lf 19596148776)) (node (lf 1548467) (lf 1071984270166769830) (lf 1548467) (lf 1548467)) (node (lf 1441187618644951072) (lf 1675407238955417684) (lf 1441187618644951072) (lf 1441187618644951072)))) (node (node (node (lf 84122371432583) (lf 127008023044231) (lf 1121530463204868280) (lf 84122371432583)) (node (lf 119307817394327) (lf 7852433491) (lf 3424599) (lf 119307817394327)) (node (lf 7315267629) (lf 53332555767837) (lf 1884262) (lf 7315267629)) (node (lf 35737953558553) (lf 15235375275) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 86321394720907) (lf 1663115) (lf 139104060407996) (lf 86321394720907)) (node (lf 6936696433977169445004) (lf 999917878962176198) (lf 3506535) (lf 6936696433977169445004)) (node (lf 35737416622121) (lf 123709890863261) (lf 136351925076026) (lf 35737416622121)) (node (lf 103916399648923) (lf 1958063) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 7674638256168252850316) (lf 183623811121166) (lf 3359023) (lf 7674638256168252850316)) (node (lf 106113677893785) (lf 123709622509781) (lf 3539321) (lf 106113677893785)) (node (lf 1378164162030886930) (lf 1013431976446263456) (lf 131956831289446) (lf 1378164162030886930)) (node (lf 12685107357) (lf 7718330419) (lf 12685107357) (lf 12685107357))) (node (node (lf 954848893111279762) (lf 1080987069898653896) (lf 3506497) (lf 954848893111279762)) (node (lf 127005875364007) (lf 14967087315) (lf 131951596797976) (lf 127005875364007)) (node (lf 1515669) (lf 66528037642281) (lf 1515669) (lf 1515669)) (node (lf 869298094524989600) (lf 139104664576213) (lf 869298094524989600) (lf 869298094524989600))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x96a2b7c291057d 0x8b4109457184d2 0x12e627284b88ae7 0x136c230457588f2) (w 0x15e627284788aef 0x1362240c44f0901 0x15f623d857b89b6 0x15fe26c84db0991)) (q (w 0x84a2c0c36506e5 0x139422f458385d6 0x161e26d84a88b0b 0x16261aa84d989b2) (w 0xdf4205458b881e 0x163e27284d68b1b 0x13a22c8c4b909ad 0x12f22c9c52104de))) (q (q (w 0x15e422f44bd8896 0x15e62c7846c88bf 0x131a2c7c2490ae5 0x1354261459589ca) (w 0x121e10583ad090e 0x492261c111026d 0x3f40cb459781f6 0x16142634599811a)) (q (w 0x16760a281f68b37 0x145a286c1d10a19 0xb0a2cfc5130222 0x6840c545a1811e) (w 0x5041bf83c48b47 0x89c11682c28283 0x16961d783cc86ff 0xd6c1ae82a30b1d)))) (q (q (q (w 0x169e1a383150626 0xe822d4c3f907d5 0xe1c20b45ab875e 0x14640f485268b5b) (w 0x16c625784ac8b5f 0x16d61a985b388fe 0x12522dbc27706bd 0x16e62328495895e)) (q (w 0xcf619e83390425 0x118a2c1c2e30b05 0x118e23e81290896 0x103a236c4e508d9) (w 0x11b423c45bb8afa 0x113423945bd831e 0x170626d849e8b7f 0x119a24ec4e50939))) (q (q (w 0xccc109444f889e 0x170e24e84a688cf 0x113622684ad06a5 0x116a242c4850415) (w 0x122c224c0f70892 0xfe420d445b8416 0x171e1a484428b8b 0x106a2e4c0b70391)) (q (w 0x7740e345cb87fa 0x71c01a81c48b9b 0x17462d981f48b9f 0xe922e9c2930581) (w 0x53c10045d58222 0x17661b283a28baf 0x12422edc46303e9 0x177625384e589ca))))) (q (q (q (q (w 0xf422efc3f9082d 0x15dc23745e1876a 0x3fc0bb819288df 0x148c0b785168aef) (w 0x178e29384210846 0x74e0e981d10a21 0x144629c81d10a15 0xe322f2c37d06d9)) (q (w 0x179e1e883cf045e 0x17a6044816d0329 0x17ae116823307a5 0xf122f6c44b0995) (w 0x5f40e3459b8b36 0xfcc29245ef82ea 0x117c0fa43f38a4e 0x15e420845f1824e))) (q (q (w 0x6842804579831e 0x69420745f3833e 0xdbe07d836e8beb 0xe8a2fbc1a103ed) (w 0x165424845f9875e 0x132c225847c8923 0xfc40e7843c8897 0x16561d784388997)) (q (w 0x119a2fdc1a10a31 0x17f61888467865e 0xc622cdc59b024d 0x10f22ffc0b50526) (w 0x10e2300c31b07e2 0x10fa301c43f030a 0xf32302c1cf0756 0x138424646078706)))) (q (q (q (w 0x18260ee843c891b 0xc62305c1a50a91 0x136c25d460d8522 0x136e19482128977) (w 0xf32307c2ab0425 0xb94109438d871a 0x11bc092461185be 0x185617982128c27)) (q (w 0x1072193c32709b5 0x44c09b461786f6 0x186e11f83188c33 0x81230ec1050331) (w 0x84a30fc20702fa 0x5bc0cc427784ee 0x188e0b781cc8c43 0x18961ae822d06b5))) (q (q (w 0x882313c2ad0871 0x17441a846298452 0x18ae13783548ba3 0xb02316c4af0999) (w 0x8f418a462f8522 0x160c2d046318666 0xabe15783e68b43 0x10f2319c2cf06a1)) (q (w 0x8a416046358656 0xef42ec4637858a 0xc6412583128bb3 0xc660b783ee8497) (w 0xd7231cc1630329 0xdda31dc0ed04e6 0x106a1bbc22f044e 0x75c0f9463d82fa)))))) (q (q (q (q (q (w 0x16ee2dd81f28c7f 0xd641ad80e50505 0xd52320c211041e 0x80a321c2b70b86) (w 0xbbc109464581be 0xbb430a464785ea 0x9de138827685db 0x18560bd81850389)) (q (w 0xdf416e85890821 0x19261d983a08b13 0xf1a256c62d0959 0x9a41a9462d84d2) (w 0x193611f83a88c97 0x96a327c40307cd 0x12822eec3550bba 0x5d420d45bf8b7e))) (q (q (w 0x127c2c383508ca3 0x161e13483c2893f 0xd52329c1150c45 0x76c322465584ce) (w 0x122e245820a8c8b 0x128232bc16507d5 0x3a41af44a1895e 0x196611182be895f)) (q (w 0x196e25884810c7d 0xb0223ac48308e9 0xd3a32ec2bf0036 0x80a32fc3c3095a) (w 0x197432c466181d6 0x65400c81048cb3 0x5ec1f746638326 0x199e1b2866587ce)))) (q (q (q (w 0x110a334c2190565 0x18f421e466b8772 0x19be1de84428cdb 0xdcc1ba801d0441) (w 0x19c61c783728443 0xe92339c3f90871 0xc4233ac10b0472 0x19ca194c23d0652)) (q (w 0xff432b467788ce 0xadc2e1834e8caf 0x82e244820a8b87 0x121a244c23d0621) (w 0x13642054487823e 0x19ee13a83d08cf3 0xe3233ec1770875 0xcbc21c438d8772))) (q (q (w 0x196e32d83508cff 0x1a06208857d03e5 0xce61ff83390871 0x1a0e1ae82ab06bd) (w 0xc42342c33d0871 0xd1c221468784a2 0x1a2e11e82128d13 0x16ea346c06d000d)) (q (w 0x67c0fb468f834e 0x65400c81928d23 0x18361a5860c8d27 0x19022bbc1f90aed) (w 0x111400046418676 0x62238000888b 0x3da223c45701ed 0x138c21340f788b2))))) (q (q (q (q (w 0x114e2418452884f 0x117222ac48308a9 0x1354259445789c2 0x1146252845088b3) (w 0x111222ec4a50931 0x12941054445894a 0x11ae23b846a8417 0xe82000c4770001)) (q (w 0x7440f94477847a 0x14037861c8907 0x129622583c68933 0xfba152c2a5055d) (w 0x12da153c3e9054e 0x3941ae42af8002 0x12de19f82730967 0x7dc26ac57d0821))) (q (q (w 0xf3409c837b09c3 0x77421f44e387a2 0xf0c248825a8afb 0x1a5e1d583a08d2b) (w 0x1a34cc3ab0785 0x132c207469b802a 0x127424084d703e6 0x1ac00344cb8946)) (q (w 0xc4c01b82c10cba 0xee434440378622 0x1a7604780068d13 0x10f234fc34706b5) (w 0x112c1e446a182fa 0x1d424c444b83ee 0x1a8e00b82c48933 0x189a352c0d30ba1)))) (q (q (q (w 0x3640f946278556 0x1aa61c183728d4f 0xf32355c17b038d 0xf3a1e6c22b044e) (w 0x12d2356c3d1045e 0xef42c0445d88ba 0x1abe1b283a08b03 0xfdc20546b1877a)) (q (w 0xa400480008817 0x126c359c25f04b6 0xacc15b80650512 0x126e1d7860280cb) (w 0x1ad614b821d000d 0x11da35bc1e70405 0xd2c22144778762 0x96c014823a8d73))) (q (q (w 0x93c02d46bb84be 0x16961dc85a4849f 0xf0c1e48247090d 0xa4401b424786fa) (w 0x16cc1a840378696 0x183235ec1f3090f 0x2dc30d46bf8162 0x1b0611f83148c37)) (q (w 0x78421e46c3816e 0x1aec359848e8d8b 0x1b1e0f0843a8d67 0xdd2364c3d90569) (w 0x722365c3790456 0xebc21f46cd83ba 0x1a92368c1dd0d9f 0x79c21d46a583a2))))))) (q (q (q (q (q (q (w 0x1b560c283e88da7 0x1b5e0e681770391 0xafa36cc21b0585 0x8cc2d246db879a) (w 0xd2c33546dd845a 0xebc36e86da8dbf 0x5a41f446db8772 0x2bc0e446e18802)) (q (w 0x1b9613b835c8dc7 0xada373c2850565 0x76410146e98432 0x1bb612986028dd7) (w 0x64a377c3b30c05 0xcc410946f182de 0x101c2ca4331866a 0x1aec24684848de7))) (q (q (w 0x54c1e842418482 0xdcc00e8102890b 0x5d40cb448d86ea 0xb1c20d46bb8332) (w 0xba417082128deb 0x1bde01a811685c3 0x1be61b982290441 0xbc617b82f10425)) (q (w 0x94615582510ae5 0xc4a2b9c34b0cdd 0x7a421f46fb815a 0x101c0d684188dfb) (w 0x192611e86488dff 0xe9a362c4070d89 0x18c41d9843f0382 0x101c20b4631847a)))) (q (q (q (w 0x192422086308e03 0x1c0e1de83668c63 0x123a382c6310886 0x5b40cc40018002) (w 0x1c1e0d6841a891f 0x1692384c161038d 0xff4383470b86f6 0x1c362d983548e0f)) (q (w 0x1c3e12a824d0621 0xb82388c3330ce5 0x1c3e148834b0e1e 0xfaa389c16f038d) (w 0x1c4238ac3fd02d2 0x106a387c2e10e1e 0x411d4711836e 0xa40048209050e))) (q (q (w 0x15c412f80650566 0x170c25384e5093a 0x10ea000c269069e 0x5bc331400982fa) (w 0x8ee1d882128053 0xaca1c0c3810209 0x12b41e3449f893e 0x170e37782128ae3)) (q (w 0x1da38bc49d0565 0x13641a8407780f6 0xf761ee818c80f7 0x77426cc1b30405) (w 0x194e05b86528e33 0x1c6e14a80930581 0xebc36e86270425 0x5ce0b981cc8e3b))))) (q (q (q (q (w 0x10f41f681bf0625 0x13420dfc3ff051e 0x12b41aa471f8416 0xb341aa47218786) (w 0x1bee14b86fa8e47 0x19c61b982330ce1 0x180a33cc67906a9 0x12b41e44725876a)) (q (w 0x1ca6137862b0e4f 0x106a2e1c33d0b85 0x100421e472b880e 0x1cbe200843a8e5b) (w 0x9be13785710c55 0x18b2315c72706a9 0x1bc00347318bda 0x42c09347338032))) (q (q (w 0x196e192865a8e6b 0x1cde0eb83250ba1 0xd4a297c1a70a5d 0x69c35e473984d6) (w 0xcec10946bd85ba 0x9d42f0473b867e 0x1cf605981c88bc3 0x1cfe15682a307cd)) (q (w 0x1cfa3a0c1110391 0x5dc21e474386ca 0x136e15584da8e8b 0x7123a3c31b06a1) (w 0x1c7c205474982d2 0x1c7e0f284d88817 0x13820f2c1e50405 0xdb2270c14506fa)))) (q (q (q (w 0x16322c8c4110b22 0x12a4215858d8af6 0x10ae1be834f0cbe 0x84a254c3b70d5d) (w 0xff41f4465f8466 0x1c40e2474b82d2 0x108c1fb474d8392 0x134623484d102be)) (q (w 0x99412d82430785 0x12e426384bf092a 0x34606885048487 0x7da132c2490501) (w 0x8a411143c38b7a 0xfba111c2c50582 0xa4433245bd8522 0x1d4607f81968e9f))) (q (q (w 0xde21e1c19f0785 0x41435d47538206 0x111e22b84468eab 0x49222bc1450d21) (w 0x8ac161445f88be 0x11b40c546918466 0x9541d3475788f2 0xde23acc23d062a)) (q (w 0x155200bc015002e 0x17ac11d475b81f6 0x5d432f84188477 0x197e1d9867c8bd7) (w 0x17aa33ec1750831 0x1cfc1fc83e90cbe 0x197e1fc83e90ca2 0x9361d1824d0751)))))) (q (q (q (q (q (w 0x13a22cdc1450b35 0x86412f475d8092 0x1d8613683c88ebf 0x1c823b1c2330715) (w 0x1d6c295472184d2 0xfa43b1867c8eb7 0xc31487528cfb 0x108c2ae4629822e)) (q (w 0xc941a847658a6e 0x1d9439085208ecf 0x4405080c706f6 0x1c08083790036) (w 0x5a40bc86290226 0xeac106841505f2 0x1ac425483a90df2 0xef415d8309068e))) (q (q (w 0xf9c03a865f0cde 0x19f439f82c707d2 0xee423b85ea8023 0x19441f4873f0022) (w 0xefc30c401187d2 0x4c4017869a8577 0xc260e4874d0266 0x13a220ac2190a3d)) (q (w 0x1ec20745eb84da 0x18661b2837880f7 0xdaa314c17d0389 0x86438b46518972) (w 0x18a60ba86288cfb 0xf3a34dc26906a9 0xa5411146f9875e 0x1c8613583548e2f)))) (q (q (q (w 0x18a239fc3f90875 0xefc26147698222 0x1dae08883a88987 0x1db60ec87690405) (w 0x1dbe160865d012d 0x5e00b81010269 0x9ce13982790425 0x1dc600980190269)) (q (w 0x106a3b9c467087d 0x1dd620c87638ec6 0x61430a8035038d 0xdf41e2477782f6) (w 0x1dee01280a28ef3 0x80239ec1e30e79 0x18141e3477d83ba 0x12ac24085ed03ea))) (q (q (w 0x84a3bfc3550962 0x145c23b8169054e 0x1e0621084230a46 0x1e063c0849b0a4d) (w 0x1ab2303c3bb0c0d 0x109429147838772 0x1b1e20386c68f0b 0xd622d2c2510b49)) (q (w 0x119c21e427784ee 0xe1c203817d0f0f 0x1e2e1d7843a8f13 0x101c38087890835) (w 0x119c20985948e03 0x1c02209c701070e 0x104e37984130b4a 0x16022d2c27b0425))))) (q (q (q (q (w 0x193a379c2330452 0x1c06109864f851e 0x5ac003821d047a 0x1a3c4c03906ca) (w 0x1a2a3c6c21f052a 0x1e241f782a70d6a 0x1a345c3650072 0x4a235ac297047e)) (q (w 0x1ad433245b98b72 0x9343808365043a 0x1a2e1b283bd0d16 0x1c061b2878d0cc9) (w 0x193c1098477071d 0x193e1b283bd0442 0x193c30680350e01 0xd941de868b0752))) (q (q (w 0x193e2118526806b 0x12340b283e90802 0xea408981150a2e 0xef401a822b0d16) (w 0xa5c332468b86ca 0xd410e868b000e 0x8761fe803586ca 0xd941f481650021)) (q (w 0x197a008c035043a 0xe0c109403586ca 0x834254421d8762 0x12a6200821d071e) (w 0x5941f482a707fa 0xe408986b10ea6 0x16041b283bd0006 0x40400342a78022)))) (q (q (q (w 0xf9c1f4811700ea 0x45a345c3fd0e96 0x1d40b480070202 0x12a203ac3e707d2) (w 0xe5c34580750806 0x16041b283bd06f2 0x71a201c2a70022 0x100c3578117061e)) (q (w 0x1d40bd8665030a 0xef40088379054e 0x108c2cf430f86ca 0x1004293830f0242) (w 0x441b2837900ea 0x10fa03ac3bd054e 0x134c1fb42a78636 0x103409e844905ae))) (q (q (w 0x135c1e281410822 0x62c238846d0bda 0x6405284f3034a 0xde407c81210ea6) (w 0x40435a413d8a2a 0x5d40bc813d0a26 0xf9c1f4815d02ca 0xe3c33882350802)) (q (w 0xd41d785250a42 0xde41bd83d50852 0xeac1d480110b02 0xef41b280750746) (w 0x4f412683b6827b 0xef41b280750746 0x8741528780827b 0x442c0813d0706)))))))) (q (q (q (q (q (q (q (w 0xef41b280750746 0x1d632785168023 0x149209ec1d903ce 0x50616382cd083a) (w 0x62e16682d109f5 0x62c28082cf0ab5 0x152c16e84f8843b 0x93616e84f2846b)) (q (w 0x1542152c21906d9 0x196210ec21d046a 0x4c216bc2bf0456 0xefc22140318062) (w 0xc60188134861f 0xb409ac2590085 0xb606080c5087e 0x31610686470b6d))) (q (q (w 0x9ac093867504b9 0xe0e28984e90eba 0x8ea1f4c0110a45 0x8ee20e8419055a) (w 0x36e27480db0a39 0x84a201c1110c29 0xcb42d344098812 0x13e6308835e8953)) (q (w 0xbc40db807d0151 0x136e17284da8153 0x1406106821105f1 0x11da2a8c34b0add) (w 0xefc2ea44778772 0x36e06d85188adf 0x8d22c0c0df0e3d 0xffc33f418b8316)))) (q (q (q (w 0xf6e1ed84d0846b 0x1cda268c3b90df1 0xcbc0df45a781a6 0xca61a38328837f) (w 0x1af2197c3330c61 0xccc38245d581b2 0x9ac024825e8c63 0x4c35146718432)) (q (w 0x19fe0f382008ceb 0x9ac278468b8352 0x139e13584e68d47 0xe3a357c1a90401) (w 0x97a1bac3750d96 0x13a21c7c21904d2 0x9b435ac51d01da 0xe408b46bd84d2))) (q (q (w 0x1b2e1d183a10073 0xe62ec80390d61 0x25a2ecc1850831 0x1ac0e346b180d6) (w 0x1c0619f86108df3 0x1972382c37d0819 0x2cc18a465d8522 0x17a42cc80068e3f)) (q (w 0xe9438183a68e6f 0x1d2e0b781c48e07 0x5bc37880190329 0x1d4e0b081948de3) (w 0x8a430747818032 0x1a6a307c2c1058a 0x3f409b47898b62 0x1e3e0a384e88f1b))))) (q (q (q (q (w 0x64a2f5c5eb0791 0x1084291479181fe 0x19610c80648f27 0x85410c85510a35) (w 0x1e5620e837b06da 0x15e23cbc42107d1 0x15e60d282d10106 0x7c23ccc1e1038d)) (q (w 0x110400b479b88c6 0x10ec1e58418802f 0x1e7e0b181928f3b 0x79c203879d0401) (w 0x1e861fc84188f3b 0x12323d1c2750425 0x7740e243bb8776 0x17e61dc85f8891b))) (q (q (w 0x1e723d2c1dd0875 0x183c189479d836a 0x1e9e1a582910496 0x8ae11582330aa1) (w 0x8b6113822d0aa1 0xdaa22fc45f03e1 0x7d21b5c40d07ae 0x1e040cb43d7828a)) (q (w 0x1ddc37c80068aa3 0x64c0ca8019030a 0x134a3bbc17b0302 0x55c02f446b88d6) (w 0x8160a6820480bf 0xe9c19783bf0ded 0xebc24243a18742 0xc7410543a78772)))) (q (q (q (w 0x12160d386a68417 0xd4a269c1110e79 0x9c0864247848e 0xc8418e848a8d4f) (w 0x4943538128863b 0x195616c86548d4f 0x882105c3210415 0x1122110c373044e)) (q (w 0x1cc423e41a38346 0x103421983c486e7 0x172608a85c88867 0x9ca37bc1130265) (w 0xcee1af835b0676 0x106a39ec14b0ec1 0x175a3c0c3fd036a 0xa9a3d4c17702ea))) (q (q (w 0x16c41e383530756 0xa9e23e847f0bda 0x126a3d5c32b0935 0xecc342449b8636) (w 0x1eb617f83ea8d0b 0x1cb2323c2530c8d 0xd1c18947af83d6 0x1ece19982f08f63)) (q (w 0xd6c1ae82ef04e5 0x1ede1fc843c8f6b 0x1622330c1b30cc1 0x98434c47b984d2) (w 0xb1c1f883590872 0x1eee35687728d33 0xd9401c83cb0775 0xeee0da82028073)))))) (q (q (q (q (q (w 0xd741af833f05d9 0xbc41d98676867f 0x184c2d143cb85ee 0x1ab411a87a28c27) (w 0x1e8e1d783b907a2 0xf423dec3ff0879 0x180a1e8c3af0772 0xcac1ae835b0c8e)) (q (w 0x1efe19e835a8c8f 0x198a13ac2750b49 0x1dc434645a582ca 0x3fc3a881930062) (w 0x260c080088ea3 0x10043d64771875e 0x22400347ad82ca 0x1bfc20387628f83))) (q (q (w 0x185e16386168ec7 0x192a3e1c31b0b29 0xcb425947c58636 0x1f1e176835a8967) (w 0xf3a3dac0e90f69 0x6840f9423b8476 0x1f2621685ba879f 0x2cc08881df0391)) (q (w 0x4d609a80c28f97 0x17da3e5c7cb01e9 0x16c439045f78286 0x17dc28c472188fe) (w 0x1c8629285150e42 0x1c843e6c2cd0a49 0x1c8606387cb0a26 0x13943af87970a3d)))) (q (q (q (w 0x1f2e1358355094e 0x144c099810f0e6d 0x149c3e580470eba 0x1cdc08786e28f97) (w 0x1f343e5815503be 0x13a406380f50e42 0x6ac39084e8821f 0x68428a410f821e)) (q (w 0x1c8632d85048dc7 0x149429382cd0dc6 0x43c06e80c70a32 0x23408a80068dc7) (w 0x17a40b08195039a 0x2dc37880068e6f 0x17a421087370a46 0x1b8e37187378a4e))) (q (q (w 0x14640cd82cd0e41 0x37437185250a4e 0x43e28e80c7021e 0xc5a371c1430be1) (w 0x1cf429047218532 0x84c2728387098e 0xc5c11c823d04b6 0x106c1bd83fb07ca)) (q (w 0x50613582c70282 0x8e424e86e7062d 0xc5e1aa85dd094e 0x167c0e7875d0dc5) (w 0x5040e681c70216 0x2cc1358219062e 0x10843cb85230a3e 0x43c06381bb09d2))))) (q (q (q (q (w 0x149c08781b701ba 0xc5e10c836e8283 0x14821f2c1450a25 0xb1c17880010762) (w 0xea41d283e30836 0x1b5a0e1c3d50386 0xb1c24f43a98222 0xff438a841b050a)) (q (w 0x1e5c291851f0432 0x6dc08780c70842 0xc94282410f821e 0x43e0a0810f07c7) (w 0x85c16582670c85 0x43e08785268283 0x5840ca808d000d 0x146210bc5e9016e))) (q (q (w 0x4ca087c51d021e 0xd421fdc1c903f6 0xb34277449f859a 0x1c8a277c73906a2) (w 0x1c8a273c50f09ce 0x139c192856d0d46 0x70c1fd44e789de 0x144c2cf8239038a)) (q (w 0x1d7c338825b008e 0x8641a984a709ca 0x108428f852304d6 0x7641f184e90f2e) (w 0x31c0dd81b90a4e 0x7120dcc0e701be 0x144c2cf85210f52 0x139413586710856)))) (q (q (q (w 0xb3428f8351094e 0x14941f184e90f2e 0x6ec0dc852703b2 0x43c07380df018e) (w 0x5a429140df8a3a 0x6e62938421021f 0x148c0e1c4210a4d 0x71c0c283eb07c7)) (q (w 0x37c0dc82ff0606 0x6e618185ee81bf 0xaac1fdc23305f1 0x13d2155c41b0832) (w 0x13da215c5f30a5e 0x13ca277c5f30c16 0x108428144f58106 0x14be20387108a1f))) (q (q (w 0xd422cfc651094d 0x15ec2d8840f0c02 0x10ea2eec47b08fe 0x6522f9c1e10eee) (w 0xc6c03d46018356 0x10ec21f860b87e2 0x19c639a81c48ca3 0x1a8e07a83370d89)) (q (w 0x7d2371c2690efd 0x71a1b9c14506e6 0x14ba373c43f0606 0x1b8a388c3b305e2) (w 0xc8c22d46e3828a 0x6740ea82cb0592 0x16740fa83550c96 0x133c26684810b62))))))) (q (q (q (q (q (q (w 0x14840a28269078e 0x141436383ab0826 0x37428e85190a2a 0x110406f80c70d46) (w 0x1ecc29741d58a26 0x1c342fb445b8d8a 0x10f2297c2cd04d6 0xcdc0f180b30d56)) (q (w 0xb3437185208bef 0x9a4153859c8d47 0x14540d08521028a 0xa9c21b86a2854f) (w 0xa9e28983af0a4a 0x1a8c0f9831b090d 0x1942243c2cd0342 0x145416681a103c2))) (q (q (w 0x146406382a70a4a 0x110406f81d50a3a 0xa9e0a2862c83ab 0xd52316c23f0749) (w 0x17b42d883c90c2e 0x9a40fa847d08fe 0x2342a84617828a 0x85c38445518362)) (q (w 0x85e22080df03c2 0x1c328c1610d25 0x85c0ea46a38b92 0x192a0eac1d50356) (w 0x161a10bc2a7095a 0x1462256c64b095a 0x1c9c325470d828a 0x16cc2ce472784d2)))) (q (q (q (w 0x77c35547358c96 0x1ce61a5851a8d57 0x11043dd41d583aa 0xdcc290473d875e) (w 0x19cc20981cf0756 0xcdc21285230f6e 0x1d428b80c701ea 0x1ea628e81d50a26)) (q (w 0x16e607d85b90ebd 0x5143d9c4130a41 0x147c1b083168f77 0x148c25c80350cbe) (w 0x1eec0fa842508f2 0x145c28a850503a2 0x37428980c700ea 0x1ea60ea851b0f52))) (q (q (w 0x1494274852f0a39 0x146c2898515018e 0x1f0c1a8452f8f52 0x11fc1f884870b62) (w 0x196c0f985bb0a4e 0x145c0e882cd0342 0x1414292851d0a2a 0x31c3d4852f01ba)) (q (w 0x14640ea851b0a26 0x14be0ea8516890f 0x1ca23d4c42309e1 0x17143d082c706f6) (w 0x1f0c2ca85208f87 0x1eec291833707f2 0x109406380f509d2 0x121c29781b10c9e))))) (q (q (q (q (w 0x185c3d947c38a26 0x1f0c06e850503a2 0x144c063852f0c9e 0x121e28e84870362) (w 0x113c27283af0705 0x1dfc25884a70a42 0xb34135833706aa 0x110429284e90c9e)) (q (w 0x121c28b80f5018e 0x1c2a07ac1d50a36 0xd54290840b04c2 0x15ec2d886e30caa) (w 0x11fc18d8323063e 0x1744293842508f6 0x744166842303ea 0x3d406e85050a4a))) (q (q (w 0x146c2438517018e 0x84a07ac1d50a26 0x1e8c291431f846a 0x14842118527084a) (w 0x4e40a2814309d2 0x754289851701ea 0xf2c2e240f58a3a 0x3d607a851883ab)) (q (w 0x7dc07c819b032d 0xd2c07a43238252 0x106c12b82f081eb 0x77c35580c1017e) (w 0x1f2212bc07d036e 0x94c02f43838862 0xbc433b8259076a 0x198a02fc5c505ee)))) (q (q (q (w 0x5e4050425982c2 0xf2e0b08798876b 0xed2205c3250b69 0x2343498197001e) (w 0x94204841a801f 0x10f2054c0a905e2 0x101c0f580a9068a 0x1f405040a9836e)) (q (w 0x1f40f5802c8143 0x14f2016c3370152 0x17740fb40a98842 0xd1622085e0832f) (w 0xed62e78693000d 0xc7a204c03f00b5 0xc7e1a283af0d5a 0x1e5212bc0b304ad))) (q (q (w 0x7d423c84b9036e 0x34c2d381d7058e 0x147c07d82570a0a 0x149c21087970a46) (w 0x184a12bc5170a2a 0x42c3cb851f01f6 0x2cc0e381c902ba 0x149416685a70a0a)) (q (w 0x146c28b85150a4e 0x95e07a851304ae 0x68428280d3032d 0x116c29285f7059a) (w 0x1cfa0cbc5150a36 0x65c28b43458e22 0x178c1da419784ae 0x1c2212bc1b10bd2)))))) (q (q (q (q (q (w 0xb342d385050166 0x95c28d85270a4a 0x3c2e4800684af 0x1f02007c1b10bd2) (w 0x5bc08a8601011a 0x34c1aa44318e96 0x17dc26685050b62 0xebc2908269054e)) (q (w 0x149416685f30756 0x144c12b851b001e 0xd2c0cb851701ea 0x65e0db85ca801f) (w 0x95e22083b10cf5 0x10841d8c1970a45 0x116e293825705e2 0x121e272849d00c9))) (q (q (w 0x135c1a7842d081d 0x84c14d8487094e 0xdec1e9826104f6 0x147c10c80fb0b22) (w 0x68416684210f2e 0x149c22d829b8a4a 0x95c28a851b0882 0x514290814309d2)) (q (w 0x1dca1e9c1390a26 0xf4c1e883af04f6 0x51409c852109d2 0x9ee289800f0286) (w 0x1042152c0fb0549 0x71a1e9c1a1059a 0x10c43c944cd82d2 0x10c613d85170a4e)))) (q (q (q (w 0x145c29083af0be5 0x144c13d8431028a 0x1412007c34b001e 0x9ac2dc427b83be) (w 0x9ea218c4e90eba 0x148c0cb82c70b4e 0x11120cbc5270842 0x18c1ed8087004e)) (q (w 0x168c0c7845f0f36 0x148c008851f01f6 0x15ec20783f307ea 0x7c423c847b08da) (w 0x65c29281a1059a 0x145429381cf0a26 0x116c27440278a36 0x144c0a285210286))) (q (q (w 0x95c14d80270272 0x5140a1852109d2 0x145429380270272 0x144c220851b0a2e) (w 0x66c39a4027801e 0x3c0f08516832f 0x3a013c34b004e 0x1ddc37a425783be)) (q (w 0x149c12b85050b4e 0x64a12bc0270362 0x148411d81610702 0x154412b8139028a) (w 0x9c0d885130882 0x196c0cd87368477 0xb34293850501a6 0x8ec28d81df0a4a))))) (q (q (q (q (w 0x3c0f08027001e 0x148a007c34b0a2e 0xa9a013c425068a 0xfc41d5840f0afe) (w 0x68419b843d087e 0xcdc21f423b859a 0x145411d8521075e 0x10f211dc5250a36)) (q (w 0x11fc1f885b10e8e 0x34c0e881f30b76 0x684166823b0a0a 0x145432780270a4a) (w 0x9e007851b0a26 0x148211dc64f001d 0x148c30b873f075e 0x141406981d1084a))) (q (q (w 0xaca016c1b1005a 0x131c24e8487053a 0x9a41be80010792 0x1412000c219059a) (w 0x10fc18d83370d4a 0xb340008521075e 0x95e29180110a3e 0x4e40a2873d0a41)) (q (w 0xb4292842504ae 0x3c28d80f50a26 0x17a013c23b004e 0x7c4094819b008e) (w 0xc5c2608481089e 0x147c1b080fb0862 0x109429180110cbe 0x146c01381cf0a2a)))) (q (q (q (w 0x144c11d87bb001e 0x754291402d81ea 0x8ec01681b1084a 0x126c352402d801e) (w 0x429081eb0a0a 0x148c008851f059a 0x148418f84e88003 0x409c81450286)) (q (w 0xb429284250a46 0x3c28d85130882 0x1b2a000c23b004e 0xd2c000400f8882) (w 0x1062000c5190a3a 0x194c003402787fa 0x17e2118532805b 0x4a407ac78f0a41))) (q (q (w 0x5dc36a41b1889e 0x7ae0ec84d883ab 0x8ee20087ad0879 0x1592068c0d109d1) (w 0x14c42b585b90072 0x1ea41358423084a 0x80a01cc1390a26 0x1e1212bc001027a)) (q (w 0x46218851f0022 0x1ab423387250501 0x9ee1d7844107a2 0x181c001810306ed) (w 0x10041d28367022e 0x10fc21d830108ce 0x3c220827b03f6 0xe428b4103875e))))))))) (q (q (q (q (q (q (q (q (w 0x39c289875d0a36 0x4f4100834b0002 0x412b80e70206 0x145c07a80108073) (w 0x39c0ac40118a2a 0xd2c008851a81eb 0x144c12b80e70072 0x15aa008c51d0002)) (q (w 0x150201cc4250846 0x4201cc0390152 0x7aa008c0010366 0x76410040a981ce) (w 0x5ec37341038366 0x440ee83af0876 0x113c33841178002 0xd4c2a784b102d2))) (q (q (w 0x152c192826b0842 0xd2c2a9850709da 0x80c06380df0eba 0x1104322811703b2) (w 0x4405481030272 0x40d980010a26 0x80c07a82008153 0x2a4008800103b2)) (q (w 0x149a008c0010366 0x4f400040a98f2e 0x2a6054866281bf 0x48c130844d08c9) (w 0x64c085860701f2 0x10040bd83a506ce 0xc6c18084670a3a 0xebc007843f0876)))) (q (q (q (w 0x80c06385130882 0x2a4007c2010272 0x144c10180e70eba 0x400881af01be) (w 0x39c3ae800f0bc6 0x440d780df0406 0x39c0ac85130002 0x6bc06f82030402)) (q (w 0x1a8a007c0010022 0x6bc00785e903b2 0x10f2000c0010022 0x46203800f8556) (w 0x2a627f80d90a8d 0x141206cc0d909e5 0x3c206fc4f3019a 0x3d6101820102a6))) (q (q (w 0xed207cc4250acd 0x40e0b081950df2 0x100408bc7850a2d 0xf1c1d5843b0be6) (w 0xb741aa84ab0bda 0x48e1a6800109e6 0x48c292834b0021 0x80429081390d7a)) (q (w 0xd3400080f50406 0x37c09081a903ce 0x461a681210002 0x31c07ac1a90405) (w 0x7ae1be87288247 0x91401e845101ed 0x974015811b0212 0x4a4093805300a2))))) (q (q (q (q (w 0x129c227845309ca 0x149416e83550962 0x13a413581590f3a 0x80407181390eba) (w 0x7a405c81a90406 0x48400084f30022 0x440f48123069a 0x6b439540118a32)) (q (w 0xf608180748057 0x14628182cf0aa5 0x1d201ec1a90079 0x13ca01ec03d03b2) (w 0x1462029c4e901ae 0xc62008c011007a 0x1ac0b9803d8736 0x19ba05cc0990932))) (q (q (w 0x1b2a06bc1ed0022 0x169207bc3b9075e 0x7b400881098cde 0x108c2b640118242) (w 0x1aec00e87548237 0xb1411482fc803b 0x9a429041238582 0x1e140d48010824f)) (q (w 0x35c09082590a2e 0x22431c40118352 0x13fc167854c81af 0x8a61a5865c82e7) (w 0x191a122c3c10ea1 0xecc1d04257868e 0x976135875e84b3 0x9ee0f381590d5d)))) (q (q (q (w 0x19d214dc1a90d6d 0x109429b42a78522 0x1e5c0d4866285fb 0xc6609085270bc6) (w 0x3b4335812104f5 0x145a13dc0110a3a 0x9ec18c431f884a 0xc660d486ea84f7)) (q (w 0xc961af868305f5 0xc6601c827b0631 0xd161ad82ef0dc9 0xc6217ec2fd0ab1) (w 0x3d218cc27b0536 0x7e408440f584f6 0x187c07a83190242 0xcac1ae40f584f6))) (q (q (w 0x14d416685368213 0x3d4187851283f3 0x9ee166858c81eb 0x187a18cc0d10a39) (w 0x154a1bbc513029e 0x19621c0c55d059a 0xe6e14883290c22 0x7921d0c2910621)) (q (w 0x32427441e58352 0x14fa064c4f30a0a 0x13437b41f983f2 0xfac1568122876b) (w 0xa5438d81710126 0x5c604985d28247 0x49206cc0d90a31 0x41431042958e1a)))))) (q (q (q (q (q (w 0x110c1df80b9055b 0xeda05cc07507c6 0x8fc08a87030eb2 0x18721e3c367016e) (w 0x1a1e8c16d0126 0x2e41e883c7878e 0x48c01643d1861e 0xf4605c834d07a2)) (q (w 0x17521edc78908fd 0x145c279851903a6 0x183418880b10636 0xa440918007047e) (w 0x2e401c80f5069a 0x41424740b987a2 0x2e41e380898112 0x2240164105861e))) (q (q (w 0x2e40828443077e 0x3d428c402d80ea 0x2dc05a80068113 0x2e41e5802c8173) (w 0x514134862a8173 0xc6c393410586fa 0x5141be823f062a 0x14442e841238a26)) (q (w 0x147a0e9c31b066e 0x48e07a85190246 0x34c28283370d81 0xb407a81230a32) (w 0xf1e08285128247 0xb3428d8171000d 0x146a0b8c3c7058e 0x74c16382cd0e36)))) (q (q (q (w 0x10942b082970626 0xb40b88539000e 0x2240a281230172 0xcdc37d41718a26) (w 0x34c0038505022e 0xb4091808902e2 0x41428c402d8172 0x22628f80f50a26)) (q (w 0xb0a05cc09109e5 0xb7428d80b9003a 0x7604482c7059a 0x1412044c0b10a09) (w 0x34c0448007015a 0x3d40168519003a 0xb633e84a6803b 0x193200ec01d0a41))) (q (q (w 0x2c61df80898226 0x141200ec30f0039 0x41628c80b981a6 0xed2091c3370625) (w 0x742924171877e 0x74e24c8222803b 0xfba1dac17b0e89 0x72038c07100e6)) (q (w 0x83434240738cd6 0x135c21981f0878f 0x130425c8481098e 0x16740a2846283e3) (w 0xf4637686108797 0x170a1f1c4f50a35 0x11402d42df85be 0xfe431e87b680b7))))) (q (q (q (q (w 0x89e11382be87df 0x28e051817f014d 0x3ba053c4ef0a51 0x14c28e40ef8122) (w 0x5fe13c835e80a7 0x16821fac279095d 0x41428e44318436 0x10ce1d78782820b)) (q (w 0x5fa226c0950db1 0x14342a3417f81da 0xd3c13480a888a3 0x32c28240a986a2) (w 0x112a229c51909e6 0x73c184444b84da 0x13a2184c1f30272 0x7da067c505019e))) (q (q (w 0xd842cf43098612 0x117e009878c88b7 0x41a1f1c3e30a29 0xb6c2454015802a) (w 0x140e942d585aa 0x1204227832283a7 0xc8e193835c85b7 0x57a1edc3db0b39)) (q (w 0xf5a1fbc3f708d6 0xd9c044446383ae 0x11ae24e82b48113 0x5b60b6806b0399) (w 0x19b222fc45f0131 0x104c292448b880e 0x106611984188827 0x123e27b80830a51)))) (q (q (q (w 0x1efa053c42b014d 0x120c28444998b6e 0x1dca241c5430a6e 0x18a420d44af875e) (w 0x5dc1f544ed880e 0x1cec1a244ef830a 0x5f42ec4345818a 0x9e0da802689eb)) (q (w 0x4c2075c0eb0001 0xfd200ac133002a 0x1ed419e813185ea 0x4441df83088267) (w 0xecc11e856e85eb 0xc2417884ec8613 0xd1c09943098222 0x78430a843a8267))) (q (q (w 0xfd6178841e867b 0xfaa1a2c0e10689 0x10043cc8609060a 0x8f438f416982d2) (w 0x13b6193835a883f 0x1aca27fc2cf06a9 0x121c1598209050e 0xd5425384e5093a)) (q (w 0xb9416f42098432 0x4dc026815a850f 0x51409240318062 0x56e124824e824b) (w 0x1c7a127c1810405 0x8c05242df866e 0x37606e877a8047 0x10c213fc64104fd))))))) (q (q (q (q (q (q (w 0x3841ae420d841a 0x15c41a940e18682 0x1b44305878a8863 0x101c1d983f48a07) (w 0xdaa1fac1b70d8e 0x1daa1b5c4c109be 0x17ac29044df877e 0x36606c851c8a0f)) (q (w 0x1cec25b80e50f8d 0x144638685208a1b 0x3c20b9c1730aad 0x76408145298bee) (w 0xd9c1d141038352 0x5ec0c98791025a 0x110420080090d16 0xbfc1f3412d8876))) (q (q (w 0x4b60f3812c8747 0xeac1f3c5930861 0x1a2c0a68139018e 0x4b40f385d70536) (w 0x6a40c983b50636 0x6a40f385d70a42 0x61c21a81348327 0x654078806b00ce)) (q (w 0x19e003816301ae 0x110421e84010111 0x2f404e80f080d7 0x6540358435030e) (w 0xed418d83e680d7 0x3fc09c80c700d6 0x64c07e85d700ce 0xa6c0d4868b029a)))) (q (q (q (w 0x22609681e70756 0x14ec035816501f1 0x3f407f80670112 0x1a2c2eb814d0326) (w 0x4b40f3829b0352 0x14fc08d80678206 0x534068406b8206 0x37c06381af040e)) (q (w 0x2760b286008113 0x108c2ae823b05f9 0x15740f381030a6e 0x2f608185370846) (w 0xe207cc0ff0575 0x40c0ca816500ce 0x159207ec1a9017a 0x13c208dc5390846))) (q (q (w 0x4b61c0856903d6 0x14ec27581f903d5 0xd2c08d812d0846 0x2f4081806700d6) (w 0x1ae0a6814f0272 0xd2c147809f07f5 0xe432b8707004e 0x27c007411b8206)) (q (w 0x46c0158407057a 0x3f40d481fb00d6 0x4f4100400f818e 0x1c82007c1a9001e) (w 0xe941db821104aa 0xbc033812f0066 0x1664048800701f2 0x53c3cf80fd017a))))) (q (q (q (q (w 0x59407f8441048a 0xae0d4800f0f22 0xde41ca843b0071 0x40c04c845f0036) (w 0x5940bd879f0aee 0x91407e802b0f22 0x6a400780ff0882 0x1dd4035400f8696)) (q (w 0x80c04481850aee 0x3c0f28377040e 0x3e05e81210352 0x3c28980110a39) (w 0x46136825e801f 0xb3c015c083056d 0x5b4037803c805f 0x6540be87128073))) (q (q (w 0xdc4156403d82de 0x66401e8071077e 0xe60b780050072 0x1e1a01ec7570b39) (w 0x1b22033c20f080a 0xa3c1f5406b893a 0x48c082406f87fe 0x24606785188113)) (q (w 0x35a04cc34b0741 0xd1c084409f8356 0x33e11e8258817b 0x9fa06bc34909f1) (w 0xd241cd40f9841e 0x3fe0d6876281fb 0x3e2049c09303a5 0xd5c1e840f98422)))) (q (q (q (w 0x42617382288207 0xfda08dc4a70e8d 0x26c0c682a100c2 0xb4404181a50bea) (w 0x135c251847508aa 0xb1c2354061893a 0x132c15a409b88f2 0x3ec1be8578825b)) (q (w 0x4d6166807a825f 0x127a0b1c5fb0a29 0x146428e81f30b66 0x63634d851c82db) (w 0x1c72007c00f01e9 0x3d20c9c0bd04e2 0x1cb2007c00f068e 0x10542f240f583ce))) (q (q (w 0x146c29285210a3e 0x58e0b18524832b 0x151a0ccc1a70b11 0x15142a484f70f72) (w 0x52c27441a98a86 0x6943dc414b8a42 0x74e1048642835f 0x79627a80350715)) (q (w 0xf920f5c1750b51 0x5cc24783c5061e 0x128426382b30572 0x8641b484bf0972) (w 0x142c06984ac83f3 0x7e42af85450aaa 0x6b40db865f06c2 0x7ac28d82850f02)))))) (q (q (q (q (q (w 0x17141bd822b070a 0x120a069c1170bbe 0x14242a184fb0196 0x127424084a70152) (w 0x20c27e40a98946 0x2a433482b50a5a 0x9c37f81eb050a 0xcac335831b022e)) (q (w 0x8cc28d82ab0336 0xb1c37982f705d2 0xfe4335831b01a6 0xcac1d58467022e) (w 0x9e19b81170e7e 0x9e01384370011 0x1e84054c2330b89 0x9e08b8467004e))) (q (q (w 0x1d2065c23f0d7d 0x7ac2e24027804e 0xbc40f582aa81a7 0xcac1fc834b01a6) (w 0x45c01382ff0666 0x90412d402780ea 0x6de25086e881a7 0x5f427a80a903c9)) (q (w 0x1d433987b7075e 0xf5a013c117004e 0x105415940a98902 0xb6016869a82fb) (w 0xc72018c1130061 0x7961a8835504ce 0x7ae27981a70a49 0xb1c16682290a35)))) (q (q (q (w 0x7740f1845283f3 0x81e05984a883f7 0x83e19f82790a19 0xd1c3da8131064d) (w 0xd1c09883228423 0x8ce19387b48457 0x1844139827d01f1 0x16e206bc4b701ae)) (q (w 0x97a024c049028e 0xb4427940f9892e 0x60435041478a4a 0x141a587168477) (w 0x11b41ee82b48483 0xd0c3de4245893a 0x9661de861884ab 0x1d2212fc34b054d))) (q (q (w 0x1bcc10941d983b2 0x99434342678e86 0x99611682910502 0x1672050c1ab0141) (w 0x9c60d382d109aa 0x13b20c5c18b0d1d 0xdd2098c3470262 0x89c32c42798202)) (q (w 0x9fe2488760844f 0x14ac27d85790ab5 0x35e07280d68503 0x110a14dc2cd0ecd) (w 0x18ec17640eb81d6 0x93c21e42a186b6 0x38e19b81e901c6 0x4e00c80130985))))) (q (q (q (q (w 0xaa0f4c1a5031d 0xd2c111402b85a2 0x93e183843e8447 0x1e42153c433095d) (w 0x58608881610c52 0xf22008c27f0021 0x13b20f7c40d03de 0x9fe076817f82fe)) (q (w 0xebc36e862705f5 0x96612c8522855b 0x148a15ac65f0a45 0x4440ec42b98b7a) (w 0x1d0418384de8577 0x1d0215ec60903ba 0x1472168c1dd016e 0xb1c274852104de))) (q (q (w 0x2c19580f1014a 0x1c00981010986 0x5e415e836705a2 0x44405d81c50e9a) (w 0x1e9430483ab0e82 0x53409c82bb03ba 0x53c3b681fd018e 0x1da4100400b8806)) (q (w 0xaaa005c1dd0016 0x1df4101815901da 0x774203800b02ea 0x1a403f40a58f3a) (w 0x6d40c340698562 0x71c1dd80bb00d2 0x1b140ee8407014a 0x15f41c9861480d3)))) (q (q (q (w 0x4bc28f407f8c12 0x13cc28a85210a4a 0x1a4005851b0a26 0x2ee34480a5801e) (w 0x18241c983030885 0x60400486290bde 0xa02004c1dd0406 0x1d6c2aa855706fa)) (q (w 0x3c1f140f18ab6 0x63c0db8472825f 0x155429584fb034a 0x874289855b0eb6) (w 0x3c28d80bb00d2 0x140a0a7c12f0016 0x61e0ee8563034a 0x11d40c781a50825))) (q (q (w 0x3ec10c82b70946 0x29428980c7030e 0x2ec034821d0012 0x53c097800b0a36) (w 0x26007851509e6 0x29610c826b0c85 0x80205dc00f0a29 0x129a097c1530ee2)) (q (w 0x49c2c58355048a 0x13cc292851d034a 0x8741f181690a46 0x1a405d80c701da) (w 0x774097800f0a36 0x91408d8608825f 0x19bc004411b87e2 0x4bc2944009868e)))))))) (q (q (q (q (q (q (q (w 0x46c03d412f8012 0x149428e8505019a 0x146c2fb83e309e6 0x5a4291819b0176) (w 0x8740c086090636 0x4bc1018069001e 0x80a004c00903ba 0x2c0ee81b301d6)) (q (w 0x2c0ac40698012 0x6cc10180e70efa 0x1a41dc800903ba 0xd1c0c984988013) (w 0x1a619587b08017 0x1caa03dc1750401 0x9b402440bb85c2 0x3ae12085228093))) (q (q (w 0x114c04880c70261 0x9cc115411b820a 0x46c1778091018e 0x8ca08dc453020a) (w 0x35427940c5818a 0xecc05d40d589d2 0x2ee0da86c70012 0x148c21285170386)) (q (w 0xfcc2b98008825f 0x6942c5851f022e 0x13cc09381af05ba 0x145429185210a4a) (w 0x149208bc51d001e 0x39c08b4131849a 0x54c09780c701da 0xa4429140ed8eba)))) (q (q (q (w 0x4be0b28522822f 0x148a0a7c16b0a45 0x1004291415987fa 0x5a61f5852282cb) (w 0x148a0b5c3ed0a45 0xf84291418786ca 0x6961fc85228327 0x148a0dac3ff0a45)) (q (w 0xf5414c41b7851e 0x7f614b8522838b 0x148a0b7c16f0a45 0xf541b342018c1a) (w 0x8ce33285228457 0x148a120c6730a45 0x8d429142458672 0x9363878522846b))) (q (q (w 0x148a136c3d50c61 0x6fc29140298052 0x9be3a78522837f 0x148a114c2290a45) (w 0x1cfc29142818de2 0xa4638a8522851f 0x148a14bc6770a45 0x1e9c291422d845a)) (q (w 0xac637085228533 0x148a15dc3d50e05 0xd429142bd8f6e 0x7560ea8522806b) (w 0x148a07ec0fd0a45 0x264291407180e2 0xb4626685228133 0x148a16ec6230a45))))) (q (q (q (q (w 0xe8c29142e189de 0xe601c852285d3 0x148a037c06f0a45 0x3d42914037806e) (w 0xbbe3d7852281eb 0x148a0fcc1f90a45 0x95429140cb8196 0x7660ec852284ab)) (q (w 0x148a133c2670a45 0xfbc29141098212 0xbf6329852285f7 0x148a183c62f0a45) (w 0x97c291426584ca 0xc76397852284bf 0x148a04ec09d0a45 0xf5407643238cce))) (q (q (w 0xce6228853a81db 0xcea0b5c36102d5 0x94c21f433b81ca 0x3861a381e301c2) (w 0xafa0edc1db05a1 0xf3435442538696 0x6cc0f381fe857f 0xc640a9851d01be)) (q (w 0x54e19b8105018e 0xcac0ffc0df0a39 0x79c10242d1866e 0x41438c831e83cf) (w 0x81616880c70656 0x19a2034c0690111 0x12741348487053e 0x1c403682988113)))) (q (q (q (w 0xafc10940718572 0x61c23b83af046a 0xa7614e86688573 0xa5c0d286dd0b59) (w 0x5e406042bf875e 0x47408641c7838e 0xcfe1a384b2821b 0x1732041c08303d1)) (q (w 0x126c2c941e982ba 0xa6c1aa83510a4e 0x6b4328429b859a 0x6160c28168835b) (w 0xf3c09c81cf054d 0x19e20d0c1a103ee 0x9a41be802d07b2 0xd741a28282805b))) (q (q (w 0xd1c312813301c2 0xd2406b40e18682 0xd0e00f80a281af 0xb0e1a582c70585) (w 0x68e1d681a30989 0xcf21a1c08f0685 0xd2c221839d0722 0x3ca19ec31f0386)) (q (w 0x1d7402d805d01da 0x8aa02dc045008e 0x130c00384df0202 0x84c14585fc80bb) (w 0x8dc308805a81db 0x1a44106821b0042 0x9b4076875d06fe 0x11c2ff805d0a26)))))) (q (q (q (q (q (w 0x70c18f833d05be 0xcf42ff80070696 0x732010c34b063e 0x2d42ff806d073a) (w 0xd2c18f86b9000e 0x7a414a405d8042 0x148428f80fb0322 0xd4c258844f08ea)) (q (w 0x81428e805b04c2 0xb7c18a831b0656 0x20436b810b073a 0x144c28a808f001a) (w 0x8402e80950026 0xd2c13683bd0772 0x9443b7406d8386 0x2cc195830500b6))) (q (q (w 0x3cc0ab805880b7 0x116022875d008e 0x94c1ac828b04e5 0x16c03f8045050e) (w 0xee4136806d0166 0x25400281c30696 0x144c3ae808f001a 0x8402e801b0026)) (q (w 0x1621285170d72 0x146428e82170a41 0x10dc3a082050a26 0xc6c19583ab075e) (w 0x1b0c16f82bb0d9a 0x8fc18f8115016e 0x160e1834b000a 0x1462006c28d00ed)))) (q (q (q (w 0xca4308401381aa 0xb1200dc117006e 0x861a5821f022e 0x11041d782b90bcd) (w 0x11e1a3851c808b 0x2c400381fd0465 0x166220818704f2 0xfa428f82090149)) (q (w 0xc64166831f09d2 0x146c2928047068e 0x9ac274405b8696 0x11e013804700b6) (w 0x8400c821f04b1 0x16e045860e8043 0x110a02ec0fb0105 0x22c16040398072))) (q (q (w 0x1de05982dc80db 0xc1a03fc3470c49 0xf0413c40838696 0x3b61a5826481ab) (w 0x112018c3bf0061 0x5b42924045857e 0x118c28240f382c6 0xc4a080c5190a4e)) (q (w 0x7c0ad4157822e 0x5b60a884d082b7 0x18b207ac32b01e9 0x22c34e41918226) (w 0xc7c05981c683d3 0x108429385af05a2 0x71e06f81ed018e 0x37c0f6c33705dd))))) (q (q (q (q (w 0x2cc0ed4209838e 0x82410dc07503b7 0x5a206fc1c701be 0x63a0bac18102ea) (w 0x14720c0c59708de 0x18ea06fc0df01ae 0xd2c1728611064e 0x7fc063834b02fe)) (q (w 0xcb406440df81be 0x3f2064c0df00a6 0x2620bfc1c30f2e 0x184412481030386) (w 0x14c064835b06ba 0x326063834b01be 0x6cc06386b700e9 0x31c0d986eb0192))) (q (q (w 0x35c00940c98192 0x46c11482e701bf 0x56c2c141038192 0x26408180d901b6) (w 0x97c11480c9018e 0xcc417580d88207 0x46c11481030e02 0x83419841038192)) (q (w 0x3241a580d9020a 0x56c26d835e82b7 0xd720adc0c70696 0x6ce0ad80c70696) (w 0x324082834b083d 0x56c0818583063e 0xd0c06481b301b2 0x31c0d980d901b6)))) (q (q (q (w 0x1cec1ad41038192 0x4c06d809105ce 0x8c406480c70696 0x35c229415b8206) (w 0x3240ad801f01b2 0x37e06f845282b7 0xb9c05141b38192 0x56c06381b3011e)) (q (w 0x36c1a180d88147 0x56e05180c70192 0xb8c1a5858f0e3d 0x56c082810304a2) (w 0x6ce06480a301b2 0x163c0d9831f0131 0x3640ad825105c6 0x26606481030146))) (q (q (w 0xa4c05680690a4d 0x1a606481050696 0x28e06480df01b1 0xda056c08b01d5) (w 0xb9c064811b065a 0x32c00340a38146 0x28c28b842300d2 0x264064831f0236)) (q (w 0x8b4019840880d3 0x16c1988007004a 0x45c0ab82010496 0x264063834b0166) (w 0x32406d810501b2 0x77c05f402580d2 0x724034403380fa 0x16c0f181c280b7))))))) (q (q (q (q (q (q (w 0x32408280af004a 0x96034811500d2 0x9400380ab0065 0x3640348099018e) (w 0x32012c0c9020a 0x1e406e821302ce 0x1c2c180ab0116 0x36c012803f0082)) (q (w 0x26406480d9020a 0x46c06b800d80d2 0x81c04840258192 0x31c034800d004a) (w 0x16c427f400d8192 0x10b42fa402584c2 0x144203821c8067 0x12b201fc4fb0696))) (q (q (w 0xe140b9822b0d2e 0xb441808467070e 0xc6c20b837b0882 0x13ec028803f0916) (w 0x106163834b043a 0x16e1a580270439 0x16c2f783050521 0xb1c20d848b0082)) (q (w 0x87427d8051007e 0x10a4287403f8696 0x17bc20d403f807e 0x10614881590616) (w 0x874163805180b6 0x1ce201fc03f0696 0x1caa01fc03f059e 0xb1c2ae848b0372)))) (q (q (q (w 0xfc10e80270842 0xd2c10e80510696 0x8ea01fc347058e 0x129a028c7530372) (w 0x16e319813500d6 0x162c0e786cf024d 0xc6c09683d90316 0x149c01f834b00b6)) (q (w 0x16e28e81a70842 0x1a600785190a4a 0x1a404080510a2d 0x1ce421084250a4e) (w 0x2402d851880a3 0x10842938525063e 0xd2c028851b07c6 0x149c004851680a3))) (q (q (w 0x36402dc421084a 0x138a028c34b00a2 0x9423f406984c2 0x11041d781a109c6) (w 0x12c42408484804b 0x112035c4ff039e 0xcdc2ca404582a2 0x162c02383f10117)) (q (w 0x8d4271826104ea 0x147a048c441075e 0x24429081270332 0x14941f4803f034e) (w 0x246007851900a2 0x175404cc42f0269 0x17c051c1a70706 0x3c01f80910a4e))))) (q (q (q (q (w 0x1aa02fc7390a4a 0xebc27186e704c2 0xfa428f87b90a42 0x11040d380a30a4e) (w 0xfc02f851902de 0x1ce4292800f00a2 0x17e00780d90a3a 0x49c321406b8a2a)) (q (w 0x149c01283e9082a 0xfc21585250146 0xd2c1f1851b00a2 0x13a2012c06b00be) (w 0x2941308127074e 0x105428c851f0c86 0xfc012807507d2 0x1441a583e30a36))) (q (q (w 0xcc1a8402580be 0x127403084a709ae 0x14941f48415005e 0xd2c28d8051007e) (w 0x147403580250376 0x14c071821a804b 0x334028850501b2 0x76c3b24033804a)) (q (w 0x14406c81ff03da 0x13cc1a380250066 0xaaa019c027004b 0x1b1420383030bde) (w 0xcc1a380250696 0x17bc20c40338386 0xa44151830b05f2 0x941a581590082)))) (q (q (q (w 0x940138033068e 0x10840048526804b 0x1494166851c8067 0x58418f403f8e72) (w 0xdec0b685208083 0x16c41e9869b0536 0xbd423d847f0af6 0x141402081630a2a)) (q (w 0x146428e831f09a6 0x108429387390a4a 0xfe0128001007e 0x9c21083090a4d) (w 0xfe0128001007e 0x109429384d30a2d 0x401f81050842 0x11e40d0403f804a))) (q (q (w 0x137c18683a88083 0x8ac0128001063e 0x187a01fc347007e 0x146023814d01ce) (w 0x92029c03f004a 0x1604029405f8b02 0xcc0128001007e 0xce1a3834b007e)) (q (w 0x7540b282e90879 0x594045403f8066 0x3540a8801680a7 0xc8c05881fd000e) (w 0x940008033030e 0x1ae0138047002f 0x16406184770085 0x754058830b05fe)))))) (q (q (q (q (q (w 0xcc0c38323002e 0x1ac012807d0002 0x5442f34017804e 0x1662208043875e) (w 0x73c11b809b03e9 0x10f4109805700aa 0xbfc1d981390076 0x5c408982850616)) (q (w 0x89411f8191009a 0x1c040806f02d2 0x27409781650b32 0xd2c22081ab013e) (w 0xe2401280010066 0x11c08d851900b2 0xd2c28d80250002 0x1d401981ed002e))) (q (q (w 0xcc0f680468077 0x40198044808f 0x53c0b44045804a 0x594018800703fa) (w 0x41c01280010066 0x12ac39883388063 0x8c16383510ba2 0x5409b81390032)) (q (w 0xc740bc83ab072a 0x119c170817502d2 0x594220831b05fe 0x4018804f007e) (w 0x11428c811b004a 0x5c019803b008e 0x11e424e817c8033 0x4e401181f5058e)))) (q (q (q (w 0x4dc10982850e66 0x5a40e78183002a 0xed421e839500de 0x110430186ef0476) (w 0xcc0b280250002 0x1472001c003007e 0x46c28c80030032 0xc4027834b0a36)) (q (w 0x400b803b008a 0xcc0f68047004a 0xecc14b400380ea 0xa00ac2f705e2) (w 0xc2c0b44003804e 0xcc08784030dae 0x5e01280010222 0x14400040038006))) (q (q (w 0xa000c003004a 0x600b800100be 0x2001c2af06c5 0x5e1878001868e) (w 0x19ba00cc0010cd5 0xc841a940238002 0xb540f2402584c6 0x144a012c0250892)) (q (w 0x8bc1104017802e 0x1924133821306b2 0x40c383bd0656 0x1c1434c84108063) (w 0x11ec23e857b0bda 0xce000837d03e6 0x394139807f0649 0x41a0813301ae))))) (q (q (q (q (w 0x17b42d882468077 0x11f423f82d305b2 0x9a41be83cf0d02 0x10e1df8042807f) (w 0x41d786db0719 0x6e195801a808b 0xda022c0ed0089 0x1a6c32582c70636)) (q (w 0x136046809c808f 0x112027c24504ed 0x18dc07e4045822e 0x7ba028c001022e) (w 0x15ec263843907e2 0x1a5424984e50756 0x64c067405584b6 0x8e402a4057878e))) (q (q (w 0x6dc1be82190622 0xec29082610a4a 0x3428d80c7017a 0x156000811b065a) (w 0x131c264808904f5 0x15c1944059859a 0x6740a481f680af 0x17c4302859a80bf)) (q (w 0xb5c20b406b828a 0x408b81a5049a 0x1f6000827e80df 0x812044c0010911) (w 0xbcc193408b866e 0x1f6000807d0542 0x13a048c3370df9 0x419583af055a)))) (q (q (q (w 0x192c10c80d2809f 0x26e16582c904d2 0x1b6000829300d9 0x276023845b04dd) (w 0x146c20a82cd03a5 0xaa04ec09d013f 0x272015c05d0b7e 0x14841f4851f06fa)) (q (w 0x1ae404f405d824e 0x17407d8513077e 0xc7c09385250a3e 0x19ac28e8023004e) (w 0x4162405d8002 0x27e0008358813b 0xc52051c00106fd 0x412540a58002))) (q (q (w 0x2be00086c28157 0x17f2058c001037d 0x43b740bf8002 0x326000861a8187) (w 0x48a00ec0010039 0x422640cb8002 0x33e000820c819b 0x24a039c00100e5)) (q (w 0x41a240938002 0x356000820e81a7 0x31206bc001044d 0x419d40c58002) (w 0x37e000841e81bb 0x3d2000c0010071 0x4840aa4039863e 0xa6090802881c7)))))))))) (q (q (q (w 0x24a072c12101ed 0x79c28940938242 0x10e021851281d7 0x68a076c00d0a35) (w 0x3ec15285910486 0x47c04880d101d6 0x1642c383c90756 0x31c2148415024e)) (q (w 0x14841be80ed059a 0x147418f851f0a4a 0x180a02cc07500ba 0x1d402e83af02a6) (w 0x1454011802700b2 0xe603a8039001e 0xd3c076829d00c9 0x139424e85b10d36))) (q (q (w 0xdf420884d709ba 0x74419b850480b3 0x3b428d803f006e 0x49c02c82c7059a) (w 0x147428b8521063e 0x58c28c851f0a4a 0xde21481890072 0x146428e80530171)) (q (w 0x11414d851a807f 0x11fc2d8851d0086 0xfc02985050342 0x149428c8037063e) (w 0x438072 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,102816619323506),(1,513464784553852934),(2,14429347855),(4,139102583791803),(5,139104395993248),(6,1761313),(7,1581239),(8,4169432573505733533710),(9,105563317993505),(10,1139547609486270578),(11,46),(12,241),(13,139103322169458),(14,9150666050926625734753),(16,127008022519922),(17,231),(18,106390084248979150557413401),(19,2039994),(20,8486344548204063637551),(21,36573806464473370882072601),(22,299616250293804031866558930976),(23,12618009843414642122777),(24,9335092956520376860786),(25,42041399453588977567467017059187490848),(26,139104932913266),(27,76473708756676224677789751),(28,1581242),(29,9335169517713907490961),(30,279794095989347741577211330592),(31,9335137991965417553953),(32,124528694558242137040150560),(33,76473708711636927317991470),(35,12987476164491155873824),(36,4169428079252425007121),(38,100615582703730),(39,76473708761177074854723698),(40,1035951623782973554),(42,42041865998558898113386700971853750305),(43,1139534414541447282),(44,299615948062349128209265197112),(45,14362878067),(47,11806425149669825126432),(48,6957173539756478022558477596229657),(51,139104932765884),(52,4888650045269840278872400354279456),(53,5131994357497149804220033083375630),(54,118761685459091),(55,1139547610359193714),(56,124259243548786),(57,1117019163707097185),(58,2064570),(59,842273747042017394),(61,106115490013360),(62,1121520015226699921),(63,123709823721632),(65,118761685434482),(68,14765670605),(69,139103052914721),(73,1035946124077326383),(76,309521583406471140555536924704),(77,871610737132273619817336594464),(78,118211594469526),(79,123709823844560),(80,6752228993240006836360),(81,118211527385238),(82,14765605018),(83,1116998272919207993),(84,15975389310328519385120),(85,14094540954),(86,1035946122064060530),(87,14765482123),(88,1139534964834394226),(93,139104932602043),(94,139103322112160),(95,139102315430088),(97,7969961829223346929810),(98,1085491215993086097),(100,14094393483),(101,139102315061402),(102,972895730502393991),(103,118210990121095),(105,132506251927705),(106,1121520013012082833),(107,1035946675981140177),(108,123158188458017),(109,123158188392481),(110,123709554925713),(111,120960037904541),(112,9335065914028267380889),(113,105564995715119),(114,1139543212044009519),(118,704545),(119,64986847178257875573334160),(120,5030631862445970836595770831593519),(121,614085966415816465603772252192),(124,237499880882190),(126,1035951623783383154),(127,1139547611030405303),(128,96723363592960381536296992),(130,123158188490785),(132,1013428123927109746),(134,1342132616232787978),(135,12550824050),(139,14430134386),(141,12886179873),(146,11142342363015744405542),(147,16106922065),(152,136349643186265),(153,139103321661585),(158,1581245),(160,436896997509955606),(163,136349643120727),(165,131951059542065),(177,136352328237113),(181,1098993769745629283),(190,1540357522304196690),(191,1135030815585534077),(192,255032575083620988169172074518),(194,115461405950066),(195,15504007282),(198,1585390221720748064),(202,13208985781440458965030),(203,55916988558237003441102880),(208,96723400707105666021908512),(210,139104933027954),(212,5030631862445970881631764957560864),(214,136901748514951),(215,36574175471427282517884953),(216,15975961310911032246286),(218,139104664330354),(225,2064499),(226,963886882650996851),(236,106115422830706),(237,106115422724210),(244,118207768879242),(245,136349642924089),(248,888878731603387024313852297264),(252,608052477799702617),(253,1139514622124163105),(254,14161174642),(256,118211057238130),(259,123707608793245),(261,1824026575072108616),(264,15100747921),(267,34156139337732941200875552),(270,1117015867252736089),(273,1035946125889290374),(276,118761685311602),(277,15436898419),(288,1139547610761887858),(295,1139540461721452699),(298,1139527816330846322),(299,139103321718937),(302,12322888965331752198158),(311,15168364658),(312,299615645498780756036223762457),(313,123709286916241),(320,842274297670066290),(323,139103322185943),(327,1139547610761625714),(328,136903292051570),(332,118207835979890),(338,13208337187767973240879),(339,139104395690160),(344,139103389048946),(346,139104932872306),(348,1139543212849684594),(349,129755929460851),(350,1139547609687883890),(353,118210788769881),(365,1072111387911702669827462397966),(374,136904298930380),(376,136903761952921),(381,1139547609688113266),(382,102816619257970),(395,13208332681419566800943),(396,123155772473377),(399,1523827),(407,139103389196475),(415,123709018054801),(437,130568453148416927244681254),(439,13208332681418425950255),(441,34156139337718097458356256),(449,37783396393906147640672288),(455,12322934004627232448526),(472,136903694426226),(474,16980345011),(481,19647073926779507122053142),(483,139104597319885),(485,34154552733070276633559054),(491,11806425149670160719904),(493,34155733468816078933450784),(497,117659959230487),(500,1892466),(506,1139547610493182105),(517,11843372698606636367901),(521,16980516984),(522,15435751495),(531,217711624732730),(546,222652312666118),(547,20065910824),(549,34155991619645371098333201),(551,3547439),(553,105563586494497),(555,96718234826095207838384153),(556,3252579),(558,2908499),(566,3383607),(582,1139516821147631786),(586,3514703),(592,3514711),(594,1445717610041311280),(596,123705796829338),(604,3383655),(605,3449191),(606,3481959),(620,106115489857689),(624,299615645461891771489036132384),(626,3383631),(627,871585959133831136440144814112),(640,1008925627905581208),(643,1657456613932204080),(648,131954280636463),(697,1892567),(698,2941249),(701,3449209),(705,119311441690777),(706,3383599),(715,11142297321521979711530),(718,11806425149669892284448),(721,11437526296992653131814),(725,1139543212849643722),(728,3514721),(729,2892097),(732,31133049948863736691679246),(736,3449175),(737,139103322144968),(739,15973753047),(742,1139516821147631770),(749,19647258394225192422604814),(755,9150670558927857172656),(759,12550873242),(763,16980074653),(764,139104396001450),(769,16980476124),(776,123709622509772),(783,12953452704),(789,34155991763778153507848224),(794,139104597319868),(799,11806479192865420607517),(801,29319698144468883111936022),(807,2064443),(816,123708011675801),(831,139101174431920),(838,98416425255046),(845,1585329197751664672),(847,123709823844512),(851,91284893901607603404111910),(856,819740354534367366),(858,106113677393936),(860,1949911),(862,106113677533265),(866,139104932823227),(867,139104932954299),(873,139104597409985),(879,1974487),(910,139104395927756),(913,12987052816778589241376),(942,9664061455),(956,13577348635934797389872),(965,139104597450940),(981,16980517089),(994,1585388572453380128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573409,get4 s2573409 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573409 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1ae41b083170a35 0x11e425c804301ca 0xee428c803f0342 0x149428f8037063e) (w 0x1c8a01bc0750072 0x27201fc2cd00d2 0x63c1b782150102 0x10e07d846d0972)) (q (w 0x21414f845d0511 0xadc159840f06c6 0x12f425084d7062e 0x116238847308da) (w 0xec274814b0895 0x74431a8505036a 0x14841be8033039e 0xc7c3d580338656))) (q (q (w 0x147c28b803700ea 0x62401c81630a32 0x15402b828280a7 0x2c05e84a900fe) (w 0xc7c03a811b0656 0x147c01b8053018e 0x9c29280390a32 0x16cc01f400b8046)) (q (w 0x5141e240378342 0xaa403c81c4807f 0x14e19b80cb0182 0xeac2d887c50481) (w 0x15e1eb837308fe 0xa3c18d83ab042d 0x148402b81cf057a 0x145202bc5190a3a)))) (q (q (q (w 0xe428c405d8016 0xdf40fc862a80cb 0x14841348525003a 0x16c402340698a3e) (w 0x1a402b864e80f3 0x148428e83e9028a 0xc7c02e80650a2e 0x3e202ec039002e)) (q (w 0x6f4054406585b6 0x1d74283806b099e 0xcac01981eb0266 0x1484327837d028a) (w 0x149428f85170a32 0xc7c00b805d0072 0x13a2019c023004e 0x7c05040118022))) (q (q (w 0x31c0058515011a 0x36408280db003a 0xcc00585150a3a 0x154019400b8072) (w 0x2c01c851f0a32 0x42005c075063e 0x51400580118eba 0x105428f837d002e)) (q (w 0x1464292803301da 0xc7c1f4400b8072 0x2e01385210016 0x31200ec37b007d) (w 0x64005401f81d2 0x2a013c1bb0017 0x43c00540338bee 0xfe0f0800a8073))))) (q (q (q (q (w 0x2a02ac1150015 0x2d4005405d816e 0x1ae059800a80d3 0x2a03ac1c90015) (w 0x78c005407f8396 0x2460e6800a811b 0x2a050c02702bd 0x70400540a983ba)) (q (w 0x2be057800a8167 0x2a05ac027084d 0xcbc00540298052 0x2e6362800a816f) (w 0x2a058c0b10015 0x17bc00540bd8d8e 0x316064800a8183 0x2a064c0270d4d))) (q (q (w 0xac400540cb8522 0x36e246800a81a3 0x182072c3f50015 0x81c0054061804e) (w 0x3ae0fd800a81d3 0x2a07ac1d90015 0xbf400540f78b9a 0x26004800a81f3)) (q (w 0x2a05dc0bb0015 0x9c08641038502 0x37e06f800a804f 0x2a070c0e10015) (w 0x1dc0054107835a 0x6000800a80ef 0x162005c1db0015 0x14940938163059a)))) (q (q (q (w 0x1a6a02cc5210a3e 0x4f4330409b8136 0x1ee0bb807a821b 0x7c2087c13309d1) (w 0x7f40c2411186fa 0x46422380c88227 0xf7c25c836e8193 0x3ec2ce803d08f2)) (q (w 0x4742238026807b 0x2460858090804f 0x19fa029c08d00a5 0x10428c408d8182) (w 0x5ec2cb80f70b0a 0xfc2fc878b0216 0x108400b85270826 0x1de41d586d28083))) (q (q (w 0x2ec07b852502f6 0xeac00e40c18a42 0x58c27980bd01ca 0x30428c83cb08ae) (w 0x4a42c28479098e 0x76290801701f6 0xc6c19582170a39 0x58c05e80b90756)) (q (w 0x2420a8519007a 0x149c00e80050a36 0x147c00b80410a42 0x144200ec22b0842) (w 0x149c01f808d054e 0x108400b801d0272 0xe5c03f401d8a2a 0x29401f83b50c06)))))) (q (q (q (q (q (w 0x7600e81c30116 0x4e4085807b01b5 0x93a020c1290256 0x17e41d785ab0166) (w 0x1af41e4407b8772 0x66c33f82030272 0x22e054837d06d6 0x131c04580bb0a49)) (q (w 0x1042908585089e 0x8ac004800500f6 0x147c07d81c3003a 0x3241eb4041802e) (w 0x17e0a2805f024a 0xe3c024810f0a39 0x33c28d408b802e 0x13cc05b82130116))) (q (q (w 0x67c0e7849500ce 0xf2c2ed846502c6 0x14640a280fb0252 0x9c2524067802e) (w 0x9e0a2812500be 0x17e24a85b10135 0x1474093802708ca 0x6740cf84f30266)) (q (w 0x12c28d8415007a 0x148403380050eba 0x1a402e807b000e 0x147c07d80410a32) (w 0x70c00e822b002e 0x63200ec0230a2a 0xaea013c2c70c22 0x1d201ec23f00aa)))) (q (q (q (w 0x2bc02e803d086e 0x3bc051403d80aa 0x35c14585c304e6 0xa1c195809f0d3e) (w 0xb2019c00f0066 0xb0c34d402d859a 0xb6c03284b1042a 0x24c0028007012a)) (q (w 0x160078519028a 0x146c07f802d0a49 0x5c00e803d000a 0x49c29080230a3e) (w 0x84400840058386 0x146c138841509e6 0x3fc292803306fa 0x14840a280230a3e))) (q (q (w 0x5c00e800f0a32 0x640e180050a3a 0x4ec09f8024800b 0xb1c06e4011894e) (w 0x3c0398542803b 0xb60358052804b 0x95c019c0e908a5 0x1400680c70012)) (q (w 0x41401680d8807b 0x1400680c7007a 0xf61cf807e805b 0x16c210802d0a4d) (w 0x190a002c005001a 0x36402b402d859e 0x1fa020c005002e 0xe40658395060a))))) (q (q (q (q (w 0x69417d803f0876 0x140438e4039856a 0xd403780390082 0xf1c1764035800a) (w 0x140d28039006a 0x1c4089803c806b 0xa6406280970d1a 0xe600281170402)) (q (w 0x45c05580270451 0x167423f85b1000a 0x5c01c80210352 0x148406c8035014e) (w 0x45c1114027800a 0x9c00285730d62 0xd8c021851e804f 0x45c28a80b508b2))) (q (q (w 0x167423c8005002e 0x148401380210352 0xd40538429000a 0x1482010c01701b2) (w 0x29c0d480f107b6 0x61c068402781b2 0x8428d821d004e 0x8601a8005002e)) (q (w 0x9e1dc80050571 0x10542928061005d 0x10a4279851d0a2a 0x8436f851b004e) (w 0x8601a800501b2 0x61c058801b0061 0x1400d4027800a 0x1384292402f8042)))) (q (q (q (w 0x14640a385210a3e 0x95401d4031814e 0x1408d801301d6 0xe402780308073) (w 0x84013802f0a36 0x8601a8005002e 0x940d4819b0205 0x147409883da804b)) (q (w 0x9429081eb002e 0x6c012c00501b2 0x8400280190046 0x7ac270402f806a) (w 0x147c28d81470a4a 0xe401785190a42 0x8400c8023004a 0x1472010c017006a))) (q (q (w 0x167423f85b1008e 0x148406c80170a32 0x67c28a4025800a 0x9428c802f89e6) (w 0x63c2368010804b 0x6401240118786 0x149c07d8010804b 0x13cc28e85150a3e)) (q (w 0x941f1802f002e 0x8c01080d90a32 0x18fc19f85048023 0x1484274847904fa) (w 0x63c0a2814308da 0x9629380170786 0x94040805107c5 0x13cc28a851f01f6))))))) (q (q (q (q (q (q (w 0x146400b8021000a 0x146401780230022 0x128400e82b6804b 0x3ec10c818f08e6) (w 0xf8c06a80a70a3e 0x3b408d85150026 0x4401280c7001a 0xa2008c0170046)) (q (w 0x11fa009c017000a 0x1400b859d00f2 0x9600c8520803b 0x9200ec51d003a) (w 0x9600b82cf07b6 0x13cc012801d0a35 0x66c014401d8a3a 0x36428c801d004b))) (q (q (w 0x440118017000a 0x1c17280cc803b 0x149c00b809302fe 0xe02580028053) (w 0x3e40008107000d 0x51c270402f800a 0xa428d802f0a4a 0x8c28f801701f2)) (q (w 0x9400280190a42 0x8401180170a32 0x460028011003a 0x4400e80c70065) (w 0x147401b85248023 0x1c200ec3af0a2a 0x30c35882010732 0x4400780830452)))) (q (q (q (w 0x32a010c005022e 0x1472012c005022e 0x13cc28f8525035e 0x9400c85210046) (w 0xa6008800f0a2a 0x105428e81270059 0xf8c28d801909e6 0x8c008800f0052)) (q (w 0x3f417280208053 0xa401180050b8e 0x13a435a807c8043 0x5c28f85210092) (w 0x146c014834d0046 0x145400880190042 0x1492014c011001e 0x13cc20a851f0056))) (q (q (w 0x8428d8023002e 0x4400785150052 0xa6002800a8043 0x4e4085819b0301) (w 0x4f430f80f50406 0x341f180c7000a 0x3c010851501f6 0x8c28f80170022)) (q (w 0x4400283b08023 0x560088005002a 0x86080857506dd 0x141408081270815) (w 0x5c28e85210a4e 0x17c25f402b802a 0x10741058196805b 0xa941b1837b096a))))) (q (q (q (q (w 0x147c0a0802d062e 0x1428e85190a4e 0x54012851b002e 0xc18b40318046) (w 0x49c0a2802d0b72 0x21404385190a3a 0x5c00280310a3e 0xe012851b0046)) (q (w 0x1482018c33501bd 0xac01882f10006 0x1a001c5150022 0x64001402b818a) (w 0x7a40414003805e 0x1408b80c50022 0x27410a8020805f 0x9bc0038361011e))) (q (q (w 0xbac11e8031017e 0x31428f802f0b06 0x1408b8521015a 0x8601180170022) (w 0x8428d80590a39 0x14540018023000a 0xe0c04c80f28043 0x149400e82cd0a4e)) (q (w 0xee428c81630a3a 0xc01086df0a36 0x402680068007 0x1400180f90003) (w 0xccc04440038022 0x1408b802f0b06 0x38c2f3401d8022 0x4cc00b83b9075e)))) (q (q (q (w 0xaa010c0270022 0x424173811700da 0x1412013c011000a 0x176c29081d701a6) (w 0x3ec008875d0092 0xae00b84e90286 0x146c02480210a41 0x4cc00d84e9002a)) (q (w 0x147c28a8011002e 0x146a00ac00507d2 0x4401282110056 0x141f4851f0a2a) (w 0x6540a281108037 0xac00f85210043 0x58c29280270a36 0x4400a85270036))) (q (q (w 0x147c07d85190006 0x5c28a800507d2 0x440d580128007 0xec2001c0030046) (w 0x46c008803105e2 0x4aa009c003000a 0x57400b80fb0122 0xfc4142816a802b)) (q (w 0x12ec207817d062e 0x1400b857b0b82 0x111423480a08037 0x12c00a401f800a) (w 0x21c00d8461003e 0x168c0c7815d00c6 0x46c0358415008a 0xfa428f80fb0a32)))))) (q (q (q (q (w 0x58c00b8515000a 0x3b40098525059a 0x200ac51d0006 0x44002807700aa) (w 0x149407d80208003 0x147c29381630a42 0x384009851907d2 0x428a801501a6)) (q (w 0xc063800d0236 0x60088005002e 0xe000801d0011 0x3ec1be802d06d9) (w 0x147c2928521082a 0x8c00b85150a3a 0x1362004c001001e 0x4400080e7027a))) (q (q (w 0x147c0248520801b 0x9428d851509d2 0x8c000800f0032 0xdba009c017001a) (w 0x27410a81b10982 0x1c07d8361011e 0x2b4062851f04de 0x440028515022e)) (q (w 0x8c00b800d0eba 0x22003c001001e 0x1e003851b0026 0x14003800b0631) (w 0x147a002c001001a 0x129c27284e904ba 0x260148000800f 0xc28e800709cd)))) (q (w 0x146c00b800d0eba 0x2400980230dbe 0x340048319000a 0xc08680108007) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h39 h55 h59 h61 h79 h90 h95 h109 h117 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2573409 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1654 u95 95) u128 128),(R u90 Z2998 90),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z512,(R Z2059 u103 103),Z3619,Z512⟩,⟨Z962,(R u109 Z2304 109),Z3938,Z962⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2678,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z174,(R (R Z1794 u97 97) u103 103),(R u63 (R u61 Z3125 61) 63),Z174⟩,⟨Z612,(R u34 Z2137 34),Z3722,Z612⟩,⟨Z1129,Z2343,(R (R Z3977 u15 15) u79 79),Z1129⟩,⟨Z1401,(R (R u117 Z2747 117) u125 125),Z1401,Z1401⟩⟩,⟨⟨Z288,(R u34 Z1910 34),(R u127 Z3260 127),Z288⟩,⟨Z720,(R Z2219 u123 123),Z3792,Z720⟩,⟨Z1189,Z2371,Z4064,Z1189⟩,⟨Z1481,(R u127 Z2850 127),Z1481,Z1481⟩⟩,⟨⟨(R u1 Z414 1),Z2011,Z3539,(R u1 Z414 1)⟩,⟨Z816,Z2252,Z3866,Z816⟩,⟨(R u90 Z1262 90),Z2488,Z4155,(R u90 Z1262 90)⟩,⟨(R u90 Z1533 90),Z2946,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 Z1723 34),(R u90 Z3007 90),(R u1 Z99 1)⟩,⟨Z541,(R (R Z2089 u33 33) u45 45),Z3639,Z541⟩,⟨(R u18 Z973 18),(R u109 Z2313 109),Z3952,(R u18 Z973 18)⟩,⟨Z1341,(R (R Z2695 u84 84) u114 114),Z1341,Z1341⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1827 98),Z3177,(R u1 Z207 1)⟩,⟨Z617,(R u98 Z2152 98),Z3760,Z617⟩,⟨(R (R Z1154 u31 31) u55 55),(R u109 Z2357 109),Z4035,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u90 Z1421 90),(R (R u117 Z2752 117) u125 125),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1932 98),Z3328,(R u39 Z310 39)⟩,⟨Z788,Z2224,Z3828,Z788⟩,⟨Z1200,(R u127 Z2414 127),Z4077,Z1200⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z437 65),(R u39 Z2019 39),Z3560,(R u65 Z437 65)⟩,⟨Z821,Z2257,(R (R Z3897 u15 15) u79 79),Z821⟩,⟨(R u90 Z1268 90),(R (R Z2615 u55 55) u59 59),Z4164,(R u90 Z1268 90)⟩,⟨Z1542,(R (R Z2960 u123 123) u125 125),Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1739 98),(R (R Z3096 u59 59) u64 64),(R u65 Z118 65)⟩,⟨Z548,(R u109 Z2102 109),Z3680,Z548⟩,⟨(R u117 Z1064 117),(R (R u109 Z2323 109) u125 125),Z3960,(R u117 Z1064 117)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u117 Z2729 117),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1838 98),(R u61 Z3187 61),(R u65 Z232 65)⟩,⟨(R u109 Z653 109),(R u98 Z2161 98),Z3764,(R u109 Z653 109)⟩,⟨(R Z1177 u95 95),(R u109 Z2362 109),Z4049,(R Z1177 u95 95)⟩,⟨Z1430,(R u117 Z2782 117),Z1430,Z1430⟩⟩,⟨⟨Z377,(R u98 Z1942 98),Z3378,Z377⟩,⟨Z792,Z2233,Z3848,Z792⟩,⟨Z1218,(R (R Z2458 u47 47) u64 64),Z4122,Z1218⟩,⟨Z1503,(R Z2909 u128 128),Z1503,Z1503⟩⟩,⟨⟨(R u65 Z449 65),Z2051,Z3577,(R u65 Z449 65)⟩,⟨(R Z825 u79 79),Z2265,Z3917,(R Z825 u79 79)⟩,⟨Z1277,Z2633,Z1277,Z1277⟩,⟨(R (R Z1628 u31 31) u64 64),Z2965,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u39 Z1763 39),(R (R Z3119 u123 123) u128 128),(R u65 Z128 65)⟩,⟨(R Z560 u79 79),(R Z2114 u97 97),Z3704,(R Z560 u79 79)⟩,⟨(R u18 Z1081 18),(R (R u109 Z2328 109) u125 125),(R (R Z3966 u15 15) u79 79),(R u18 Z1081 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u117 Z2738 117),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),Z1852,(R (R Z3224 u125 125) u128 128),(R u65 Z239 65)⟩,⟨Z671,(R (R Z2196 u47 47) u59 59),Z3784,Z671⟩,⟨Z1182,Z2367,Z4059,Z1182⟩,⟨Z1439,(R u127 (R u117 Z2834 117) 127),Z1439,Z1439⟩⟩,⟨⟨Z400,(R u98 Z1950 98),Z3495,Z400⟩,⟨Z796,Z2240,Z3860,Z796⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z2482 u128 128),Z4138,(R (R Z1231 u84 84) u86 86)⟩,⟨(R u90 Z1527 90),(R u61 Z2918 61),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨Z486,Z2055,Z3614,Z486⟩,⟨Z917,Z2271,Z3929,Z917⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z2646 u123 123),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z1643,Z2992,Z1643,Z1643⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1655 u95 95) u128 128),(R u90 Z3001 90),(R u65 Z24 65)⟩,⟨Z522,(R Z2060 u103 103),Z3620,Z522⟩,⟨(R (R Z964 u81 81) u84 84),(R u109 Z2306 109),Z3939,(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2679,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z176,(R (R Z1795 u97 97) u103 103),(R u63 (R u61 Z3128 61) 63),Z176⟩,⟨Z613,(R u98 Z2145 98),Z3724,Z613⟩,⟨(R Z1150 u31 31),Z2344,(R (R Z3978 u15 15) u79 79),(R Z1150 u31 31)⟩,⟨Z1403,(R (R u117 Z2748 117) u125 125),Z1403,Z1403⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u34 Z1911 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z296 u66 66) u86 86)⟩,⟨Z722,(R Z2221 u123 123),Z3813,Z722⟩,⟨Z1190,Z2374,Z4070,Z1190⟩,⟨Z1490,(R (R Z2880 u55 55) u64 64),Z1490,Z1490⟩⟩,⟨⟨(R u1 Z420 1),(R u39 Z2013 39),Z3540,(R u1 Z420 1)⟩,⟨Z817,Z2253,Z3869,Z817⟩,⟨(R u90 Z1264 90),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4156,(R u90 Z1264 90)⟩,⟨Z1536,Z2947,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3092 u59 59) u64 64),(R u65 Z115 65)⟩,⟨Z542,(R u109 Z2091 109),Z3641,Z542⟩,⟨Z1023,(R u109 Z2315 109),Z3955,Z1023⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2696 u84 84) u114 114),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1828 98),(R u61 Z3182 61),(R u1 Z213 1)⟩,⟨Z650,(R u98 Z2154 98),Z3761,Z650⟩,⟨(R (R Z1155 u31 31) u55 55),(R u109 Z2358 109),Z4041,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u90 Z1423 90),Z2753,(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z1936 98),Z3335,(R u39 Z316 39)⟩,⟨Z789,Z2228,Z3829,Z789⟩,⟨Z1202,(R u127 (R u109 Z2420 109) 127),Z4115,Z1202⟩,⟨(R Z1498 u125 125),Z2898,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R u39 Z2020 39),Z3561,(R u65 Z443 65)⟩,⟨Z822,Z2258,Z3902,Z822⟩,⟨(R u90 Z1271 90),(R (R Z2616 u55 55) u59 59),Z4166,(R u90 Z1271 90)⟩,⟨(R u90 Z1545 90),(R (R Z2961 u123 123) u125 125),(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3111,(R u65 Z125 65)⟩,⟨Z554,(R u109 Z2103 109),Z3683,Z554⟩,⟨(R u117 Z1065 117),(R (R u109 Z2325 109) u125 125),(R (R Z3963 u15 15) u79 79),(R u117 Z1065 117)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u117 Z2730 117),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1839 98),Z3195,(R u65 Z233 65)⟩,⟨(R u109 Z654 109),(R (R Z2191 u47 47) u59 59),Z3769,(R u109 Z654 109)⟩,⟨(R Z1179 u95 95),(R u109 Z2363 109),Z4050,(R Z1179 u95 95)⟩,⟨(R u90 Z1432 90),(R u117 Z2787 117),(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨Z378,(R u98 Z1943 98),Z3399,Z378⟩,⟨Z793,Z2235,Z3849,Z793⟩,⟨Z1228,(R (R Z2459 u47 47) u64 64),Z4123,Z1228⟩,⟨Z1504,(R Z2910 u128 128),Z1504,Z1504⟩⟩,⟨⟨(R u65 Z450 65),Z2052,Z3578,(R u65 Z450 65)⟩,⟨(R Z826 u79 79),Z2266,(R (R Z3919 u15 15) u79 79),(R Z826 u79 79)⟩,⟨Z1280,(R Z2641 u123 123),Z1280,Z1280⟩,⟨(R (R Z1629 u31 31) u64 64),Z2966,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1781,(R (R Z3120 u123 123) u128 128),(R u65 Z129 65)⟩,⟨Z588,Z2117,Z3706,Z588⟩,⟨(R u18 Z1082 18),Z2329,(R (R Z3970 u15 15) u79 79),(R u18 Z1082 18)⟩,⟨Z1394,(R u117 Z2739 117),Z1394,Z1394⟩⟩,⟨⟨Z244,(R (R (R Z1877 u33 33) u45 45) u53 53),(R (R Z3225 u125 125) u128 128),Z244⟩,⟨Z701,Z2197,Z3787,Z701⟩,⟨Z1184,Z2368,Z4061,Z1184⟩,⟨Z1447,(R u127 Z2837 127),Z1447,Z1447⟩⟩,⟨⟨Z401,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3496,Z401⟩,⟨Z797,Z2241,Z3861,Z797⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z2484 u128 128),Z4139,(R (R Z1234 u84 84) u86 86)⟩,⟨Z1529,(R u61 Z2919 61),Z1529,Z1529⟩⟩,⟨⟨Z489,Z2056,Z3616,Z489⟩,⟨Z935,Z2273,Z3931,Z935⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2647,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z1646,Z2994,Z1646,Z1646⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1656 u95 95) u128 128),Z3003,(R u65 Z25 65)⟩,⟨Z528,Z2064,Z3632,Z528⟩,⟨(R (R Z966 u81 81) u84 84),(R u109 Z2309 109),(R (R Z3940 u15 15) u79 79),(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2681,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z185,(R (R Z1798 u97 97) u103 103),(R u63 (R u61 Z3137 61) 63),Z185⟩,⟨Z615,(R u98 Z2148 98),Z3756,Z615⟩,⟨(R (R Z1151 u31 31) u55 55),Z2345,(R (R Z3979 u15 15) u79 79),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1404,(R (R u117 Z2750 117) u125 125),Z1404,Z1404⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u34 Z1912 34),Z3325,(R (R Z298 u66 66) u86 86)⟩,⟨Z723,(R Z2222 u123 123),Z3817,Z723⟩,⟨Z1191,Z2375,Z4073,Z1191⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z421 1),(R u39 Z2014 39),Z3542,(R u1 Z421 1)⟩,⟨Z818,Z2254,Z3881,Z818⟩,⟨(R u90 Z1265 90),(R u117 Z2525 117),Z4157,(R u90 Z1265 90)⟩,⟨(R u90 Z1538 90),Z2948,(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z1735 98),(R (R Z3093 u59 59) u64 64),(R u65 Z116 65)⟩,⟨Z546,Z2094,Z3661,Z546⟩,⟨(R (R Z1048 u17 17) u53 53),(R u109 Z2317 109),Z3957,(R (R Z1048 u17 17) u53 53)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2697 u84 84) u114 114),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1836 98),(R u61 Z3183 61),(R u65 Z225 65)⟩,⟨(R u109 Z651 109),(R u98 Z2157 98),Z3762,(R u109 Z651 109)⟩,⟨Z1156,(R u109 Z2359 109),Z4044,Z1156⟩,⟨(R u90 Z1424 90),(R (R Z2778 u50 50) u53 53),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨Z329,(R u98 Z1937 98),Z3337,Z329⟩,⟨Z790,Z2229,Z3831,Z790⟩,⟨Z1216,Z2435,Z4120,Z1216⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2906 u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u39 Z2021 39),Z3572,(R u65 Z446 65)⟩,⟨Z823,Z2261,Z3907,Z823⟩,⟨Z1273,(R (R Z2619 u55 55) u59 59),Z4167,Z1273⟩,⟨Z1606,(R Z2963 u125 125),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1746,Z3117,(R u65 Z126 65)⟩,⟨Z558,Z2106,Z3686,Z558⟩,⟨(R u117 Z1069 117),(R (R u109 Z2326 109) u125 125),(R (R Z3964 u15 15) u79 79),(R u117 Z1069 117)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u117 Z2733 117),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1841 98),Z3220,(R u65 Z237 65)⟩,⟨(R u109 Z663 109),(R (R Z2193 u47 47) u59 59),Z3773,(R u109 Z663 109)⟩,⟨(R Z1180 u95 95),(R u109 Z2364 109),Z4054,(R Z1180 u95 95)⟩,⟨(R u90 Z1433 90),Z2793,(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨Z391,(R u98 Z1948 98),Z3439,Z391⟩,⟨Z794,Z2236,Z3854,Z794⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z2460 u47 47) u64 64),Z4135,(R (R Z1229 u84 84) u86 86)⟩,⟨Z1514,Z2912,Z1514,Z1514⟩⟩,⟨⟨(R u65 Z452 65),Z2053,Z3579,(R u65 Z452 65)⟩,⟨(R Z827 u79 79),Z2267,Z3923,(R Z827 u79 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z2642 u123 123),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R Z1630 u31 31) u64 64),Z2977,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1782,(R (R Z3122 u123 123) u128 128),(R u65 Z130 65)⟩,⟨Z592,(R u34 Z2122 34),Z3716,Z592⟩,⟨(R u18 Z1083 18),Z2341,(R (R Z3972 u15 15) u79 79),(R u18 Z1083 18)⟩,⟨Z1399,(R u117 Z2742 117),Z1399,Z1399⟩⟩,⟨⟨(R Z272 u2 2),(R u117 (R u109 Z1886 109) 117),(R (R Z3226 u125 125) u128 128),(R Z272 u2 2)⟩,⟨Z710,Z2203,Z3789,Z710⟩,⟨Z1186,Z2369,Z4062,Z1186⟩,⟨(R u61 Z1456 61),(R u127 (R u117 Z2843 117) 127),(R u61 Z1456 61),(R u61 Z1456 61)⟩⟩,⟨⟨Z402,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3517,Z402⟩,⟨Z814,Z2242,Z3863,Z814⟩,⟨Z1235,(R Z2485 u128 128),Z4140,Z1235⟩,⟨Z1530,Z2922,Z1530,Z1530⟩⟩,⟨⟨(R u90 Z497 90),Z2057,Z3617,(R u90 Z497 90)⟩,⟨Z960,Z2275,Z3934,Z960⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2652,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z1649,(R u90 Z2995 90),Z1649,Z1649⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1657 u95 95) u128 128),(R u90 Z3004 90),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z532,Z2068,Z3635,Z532⟩,⟨(R (R Z967 u81 81) u84 84),(R u109 Z2311 109),Z3950,(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 Z1337 90),Z2690,(R u90 Z1337 90),(R u90 Z1337 90)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1826 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R u1 Z206 1)⟩,⟨Z616,(R u98 Z2151 98),Z3758,Z616⟩,⟨(R (R Z1153 u31 31) u55 55),(R u109 Z2356 109),(R (R Z3980 u15 15) u79 79),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1413,(R (R u117 Z2751 117) u125 125),Z1413,Z1413⟩⟩,⟨⟨Z300,(R u34 Z1922 34),Z3327,Z300⟩,⟨Z777,Z2223,Z3826,Z777⟩,⟨Z1192,(R u127 (R u109 Z2411 109) 127),Z4075,Z1192⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z434 65),(R u39 Z2016 39),Z3543,(R u65 Z434 65)⟩,⟨Z820,Z2256,Z3896,Z820⟩,⟨(R u90 Z1267 90),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4162,(R u90 Z1267 90)⟩,⟨(R u90 Z1539 90),(R (R Z2959 u123 123) u125 125),(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1736 98),(R (R Z3094 u59 59) u64 64),(R u65 Z117 65)⟩,⟨Z547,(R u109 Z2096 109),Z3670,Z547⟩,⟨Z1063,(R u109 Z2320 109),Z3959,Z1063⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2699 u84 84) u114 114),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1837 98),(R u61 Z3184 61),(R u65 Z231 65)⟩,⟨Z652,(R u98 Z2160 98),Z3763,Z652⟩,⟨Z1158,(R u109 Z2361 109),Z4048,Z1158⟩,⟨Z1426,(R u117 Z2781 117),Z1426,Z1426⟩⟩,⟨⟨Z332,(R u98 Z1938 98),Z3339,Z332⟩,⟨Z791,Z2230,Z3832,Z791⟩,⟨Z1217,(R (R Z2456 u47 47) u64 64),Z4121,Z1217⟩,⟨Z1500,(R Z2907 u128 128),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z447 65),Z2031,Z3575,(R u65 Z447 65)⟩,⟨(R Z824 u79 79),Z2262,Z3916,(R Z824 u79 79)⟩,⟨Z1274,(R (R Z2620 u55 55) u59 59),Z1274,Z1274⟩,⟨Z1623,(R (R Z2964 u123 123) u125 125),Z1623,Z1623⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u39 Z1751 39),(R (R Z3118 u123 123) u128 128),(R u65 Z127 65)⟩,⟨(R Z559 u79 79),(R u109 Z2109 109),Z3688,(R Z559 u79 79)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R u109 Z2327 109) u125 125),(R (R Z3965 u15 15) u79 79),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u117 Z2736 117),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),Z1850,Z3223,(R u65 Z238 65)⟩,⟨(R u109 Z664 109),(R (R Z2195 u47 47) u59 59),Z3774,(R u109 Z664 109)⟩,⟨(R Z1181 u95 95),(R u109 Z2365 109),Z4056,(R Z1181 u95 95)⟩,⟨(R u90 Z1436 90),(R (R Z2805 u86 86) u114 114),(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩,⟨⟨Z395,(R u98 Z1949 98),Z3488,Z395⟩,⟨Z795,Z2239,Z3858,Z795⟩,⟨(R (R Z1230 u84 84) u86 86),Z2472,Z4137,(R (R Z1230 u84 84) u86 86)⟩,⟨Z1516,(R u61 Z2917 61),Z1516,Z1516⟩⟩,⟨⟨Z455,Z2054,Z3613,Z455⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2269,Z3925,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z2645 u123 123),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R Z1631 u31 31) u64 64),(R (R Z2990 u26 26) u50 50),(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Z172,Z1792,(R Z3123 u128 128),Z172⟩,⟨Z598,(R u34 Z2125 34),Z3719,Z598⟩,⟨(R u18 Z1089 18),Z2342,(R (R Z3975 u15 15) u79 79),(R u18 Z1089 18)⟩,⟨Z1400,(R u117 Z2745 117),Z1400,Z1400⟩⟩,⟨⟨Z275,(R u117 (R u109 Z1898 109) 117),(R (R Z3227 u125 125) u128 128),Z275⟩,⟨Z718,(R Z2217 u123 123),Z3791,Z718⟩,⟨Z1187,Z2370,Z4063,Z1187⟩,⟨Z1479,(R u127 (R u117 Z2847 117) 127),Z1479,Z1479⟩⟩,⟨⟨Z403,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3536,Z403⟩,⟨Z815,Z2250,Z3864,Z815⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z2486 u128 128),Z4154,(R (R Z1260 u17 17) u26 26)⟩,⟨(R u90 Z1532 90),(R u61 Z2930 61),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R Z507 u66 66),(R Z2058 u103 103),Z3618,(R Z507 u66 66)⟩,⟨Z961,(R u109 Z2303 109),Z3936,Z961⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2665,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z1653 u95 95),Z2997,(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
