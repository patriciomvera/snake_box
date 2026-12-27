import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2569789 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094042157) (lf 16174948553) (lf 3162411)) (node (lf 936836692953890952) (lf 102816485367955) (lf 136903762043033) (lf 128653330300956)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 66528037642343) (lf 7969822190145161576584)) (node (lf 105563922071704) (lf 14228750536) (lf 134706483716307) (lf 105563922071704))) (node (node (lf 13355786375) (lf 1433647) (lf 133605361344659) (lf 3260741)) (node (lf 12013723795) (lf 7852236853) (lf 1810525) (lf 105565599039546)) (node (lf 120407060603027) (lf 32438948806682) (lf 1925227) (lf 120407060603027)) (node (lf 96218610196615) (lf 5436416009) (lf 136905641320629) (lf 96218610196615))) (node (node (lf 2885804043) (lf 35737416622121) (lf 14295916693) (lf 3309923)) (node (lf 5838659603) (lf 30239925518358) (lf 6241853473) (lf 136352327729216)) (node (lf 121506572230805) (lf 4094124085) (lf 7315742765) (lf 121506572230805)) (node (lf 15637749927) (lf 1486246156249423882) (lf 136905574121656) (lf 15637749927))) (node (node (lf 95118293049483) (lf 16174686377) (lf 118211594469526) (lf 105563317338136)) (node (lf 3246879176145877778452) (lf 35737953542169) (lf 57731273482311) (lf 131956025983066)) (node (lf 2147696654) (lf 35738222010417) (lf 62129722499121) (lf 2147696654)) (node (lf 10994520702001000833034) (lf 7315628109) (lf 3293443) (lf 10994520702001000833034)))) (node (node (node (lf 9799024774) (lf 7315234829) (lf 63228026216531) (lf 3178801)) (node (lf 936845490254872712) (lf 133602945163411) (lf 1117012018828214424) (lf 1425454)) (node (lf 1946378251) (lf 136902151184553) (lf 66527500754985) (lf 1946378251)) (node (lf 1482925) (lf 1468220762355195910) (lf 134156727894226) (lf 1482925))) (node (node (lf 11208417415) (lf 25841409253391) (lf 1089990970954113170) (lf 3211591)) (node (lf 14161436819) (lf 16443154611) (lf 6241869853) (lf 126456320278586)) (node (lf 120409073868947) (lf 102816351084699) (lf 59380809351242) (lf 120409073868947)) (node (lf 127005875364007) (lf 14564270279) (lf 2039929) (lf 127005875364007))) (node (node (lf 5033517067) (lf 62126769446953) (lf 14832803989) (lf 3342697)) (node (lf 5838921751) (lf 101167352135846) (lf 6174736416) (lf 1917034)) (node (lf 103914386137229) (lf 4362575917) (lf 130307900154029) (lf 103914386137229)) (node (lf 12416524425) (lf 129207314768011) (lf 7852630109) (lf 12416524425))) (node (node (lf 13758603405) (lf 32439284441139) (lf 8120901719) (lf 126454038577176)) (node (lf 119307280507029) (lf 66524816023577) (lf 57181517660198) (lf 131956831289446)) (node (lf 2214830105) (lf 35738154827808) (lf 62129655382064) (lf 2214830105)) (node (lf 102815948431499) (lf 13758980237) (lf 3244303) (lf 102815948431499)))) (node (node (node (lf 2617368583) (lf 15906218155) (lf 12470404365078758055954) (lf 3326259)) (node (lf 3422740499) (lf 1089973376486105234) (lf 50583642456090) (lf 105565330604086)) (node (lf 3959644179) (lf 9150418326558640242840) (lf 13282196226605859799080) (lf 3959644179)) (node (lf 56628003282983) (lf 127008023044231) (lf 2007157) (lf 56628003282983))) (node (node (lf 10268778631) (lf 25841342136334) (lf 7852466261) (lf 3342667)) (node (lf 954862087250813074) (lf 16443220149) (lf 761885) (lf 136351925076026)) (node (lf 981886983818403978) (lf 103366643761306) (lf 15906726115) (lf 981886983818403978)) (node (lf 3825541159) (lf 15638077641) (lf 66528238960728) (lf 3825541159))) (node (node (lf 10403045515) (lf 106114751783081) (lf 48384350765078) (lf 3309941)) (node (lf 118207768879239) (lf 1515577) (lf 63229100089443) (lf 119861129461846)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 1974503) (lf 8117288054694580748428)) (node (lf 1400875) (lf 128657491845258) (lf 7785513020) (lf 1400875))) (node (node (lf 3154239499) (lf 63225878470707) (lf 5973385241) (lf 136349643374616)) (node (lf 101715094446217) (lf 101717107974297) (lf 128108608643271) (lf 133056611369066)) (node (lf 270361) (lf 106115490054304) (lf 132507057856721) (lf 270361)) (node (lf 129205167055019) (lf 15906611405) (lf 3195173) (lf 129205167055019)))) (node (node (node (lf 4765048839) (lf 12684992653) (lf 133605361361107) (lf 3309881)) (node (lf 5570453523) (lf 4094074931) (lf 120960977617098) (lf 126456051843126)) (node (lf 6107389979) (lf 32439015923739) (lf 136905372803241) (lf 6107389979)) (node (lf 56628003266567) (lf 5973286983) (lf 8121131093) (lf 56628003266567))) (node (node (lf 13490135177) (lf 792729753094504590) (lf 7852433429) (lf 3293523)) (node (lf 1677910023) (lf 31339772796951) (lf 121510666338460) (lf 126456722931776)) (node (lf 3394471143134332141588) (lf 35738222026805) (lf 1062978719843958954) (lf 3394471143134332141588)) (node (lf 7046897705) (lf 1663051) (lf 136905641238745) (lf 7046897705))) (node (node (lf 13624369291) (lf 132504104607917) (lf 119311441649815) (lf 3219847)) (node (lf 819738705199775878) (lf 35737953558553) (lf 15705358563) (lf 133055269191766)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 1892527) (lf 8117414157133615890572)) (node (lf 32438747488267) (lf 7315497035) (lf 3187075) (lf 32438747488267))) (node (node (lf 11745222791) (lf 11289920815357093109778) (lf 136903762043093) (lf 1277980)) (node (lf 6789122479188201341064) (lf 136902151184567) (lf 15504007335) (lf 136355683172466)) (node (lf 10805813401) (lf 178126521466952) (lf 63779392733266) (lf 10805813401)) (node (lf 1417261) (lf 7583965261) (lf 3326245) (lf 1417261))))) (node (node (node (node (lf 1138823) (lf 3288702989) (lf 131955422757064) (lf 3244331)) (node (lf 936845489046913160) (lf 133603213615283) (lf 136903762026649) (lf 131951865233436)) (node (lf 7969822190145161560200) (lf 136902151184565) (lf 62129454243913) (lf 7969822190145161560200)) (node (lf 160532187676712) (lf 1630279) (lf 134706483716275) (lf 160532187676712))) (node (node (lf 10134610055) (lf 26941189349415) (lf 981902380739747986) (lf 3293509)) (node (lf 14161207443) (lf 12416622771) (lf 6241869909) (lf 1523770)) (node (lf 102814874558603) (lf 103916399648939) (lf 59930565173323) (lf 102814874558603)) (node (lf 100616656707719) (lf 7047159881) (lf 136355885498580) (lf 100616656707719))) (node (node (lf 5033287691) (lf 62125695688745) (lf 14832836821) (lf 3342691)) (node (lf 47832446984211) (lf 101717107957927) (lf 6241787937) (lf 1753174)) (node (lf 121508719730843) (lf 4094124077) (lf 7584194637) (lf 121508719730843)) (node (lf 12416589993) (lf 129207314784459) (lf 136905573990584) (lf 12416589993))) (node (node (lf 112710479093899) (lf 16174817457) (lf 1777753) (lf 1245208)) (node (lf 3246879176145877778440) (lf 66524816023605) (lf 57731273482279) (lf 133055537627226)) (node (lf 2147663886) (lf 35738222010401) (lf 62129454063665) (lf 2147663886)) (node (lf 10994736874783114616842) (lf 7315496973) (lf 3326211) (lf 10994736874783114616842)))) (node (node (node (lf 1105927) (lf 11879686315) (lf 50033618214931) (lf 3162419)) (node (lf 1204243) (lf 133603213598867) (lf 1794139) (lf 119858445107246)) (node (lf 3959660571) (lf 136902151184537) (lf 66528037642313) (lf 3959660571)) (node (lf 12081004712) (lf 1468229558448218118) (lf 134156727894194) (lf 12081004712))) (node (node (lf 13355901063) (lf 26391433527334) (lf 5973385299) (lf 3342663)) (node (lf 86321931657363) (lf 12685090997) (lf 6241869853) (lf 128655343566906)) (node (lf 120409073868939) (lf 846779546229620890) (lf 59380809351210) (lf 120409073868939)) (node (lf 127005875298439) (lf 15638012103) (lf 66528306077785) (lf 127005875298439))) (node (node (lf 10403029131) (lf 11216124835161333661736) (lf 1761367) (lf 3244397)) (node (lf 100615582834835) (lf 101167352135830) (lf 6174670880) (lf 1966192)) (node (lf 121508719730837) (lf 4362575901) (lf 132507057627309) (lf 121508719730837)) (node (lf 15637881001) (lf 128657491853515) (lf 7852499005) (lf 15637881001))) (node (node (lf 112711552966797) (lf 63225610018867) (lf 5973401625) (lf 128653061865496)) (node (lf 119307817394327) (lf 94298575369917379513745432) (lf 57181517430822) (lf 133056342933606)) (node (lf 4362346525) (lf 35737886392352) (lf 62129386946608) (lf 4362346525)) (node (lf 129205167038635) (lf 14832771277) (lf 3244315) (lf 129205167038635)))) (node (node (node (lf 4764852231) (lf 12685025453) (lf 12470512451469814947858) (lf 3178809)) (node (lf 5570224147) (lf 1089973376620322962) (lf 50583642390554) (lf 1490998)) (node (lf 6107127827) (lf 1531963) (lf 136905372803303) (lf 6107127827)) (node (lf 56628540153895) (lf 126457260597382) (lf 8121131123) (lf 56628540153895))) (node (node (lf 11342520455) (lf 97318524510375) (lf 5973385237) (lf 3260753)) (node (lf 954862087519248530) (lf 9002857885867424759956) (lf 121510733455517) (lf 1572928)) (node (lf 981886983751221386) (lf 846779546229620890) (lf 15772442827) (lf 981886983751221386)) (node (lf 7046766631) (lf 14027399305) (lf 66528238960696) (lf 7046766631))) (node (node (lf 11476787339) (lf 11879702697) (lf 48384350666774) (lf 3342709)) (node (lf 118209782161559) (lf 35737953558581) (lf 194620672491619) (lf 126458199326806)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 1974447) (lf 8117414157133615939732)) (node (lf 32438747504683) (lf 1679437) (lf 7785381948) (lf 32438747504683))) (node (node (lf 3154239495) (lf 63225610002451) (lf 8120901705) (lf 100066027552796)) (node (lf 119307280490633) (lf 136901614297269) (lf 15638257863) (lf 136355146301546)) (node (lf 532513) (lf 106115489988768) (lf 1085497268139327664) (lf 532513)) (node (lf 129205167022219) (lf 14832738445) (lf 3227941) (lf 129205167022219)))) (node (node (node (lf 9597689991) (lf 15906349229) (lf 133605361377491) (lf 3350935)) (node (lf 10403094675) (lf 4094107701) (lf 120960977617050) (lf 128655075131446)) (node (lf 50031738707987) (lf 32989308665898) (lf 136904835670185) (lf 50031738707987)) (node (lf 56628540137479) (lf 7047028807) (lf 8121131061) (lf 56628540137479))) (node (node (lf 900812294652502150) (lf 1450033) (lf 14564368595) (lf 3342675)) (node (lf 3691192343) (lf 30790016974886) (lf 121510666272924) (lf 128655746220096)) (node (lf 3394471143134332141580) (lf 35738222026797) (lf 7584194667) (lf 3394471143134332141580)) (node (lf 11879653543) (lf 58829979623499) (lf 136905641238713) (lf 11879653543))) (node (node (lf 13624500363) (lf 16174686381) (lf 118761685926086) (lf 85772107743256)) (node (lf 963853893275631750) (lf 66524816023607) (lf 16242229475) (lf 136353804124246)) (node (lf 2214813711) (lf 851282596235411612) (lf 131957100691630) (lf 2214813711)) (node (lf 58827831894059) (lf 6241787981) (lf 3195139) (lf 58827831894059))) (node (node (lf 95667109314694) (lf 102816619602099) (lf 119311441764505) (lf 117658213859356)) (node (lf 7969714099905612644488) (lf 101717107875993) (lf 15503777959) (lf 7969714099905612644488)) (node (lf 106113677893785) (lf 1679561) (lf 63779392733234) (lf 106113677893785)) (node (lf 3288703019) (lf 7583965257) (lf 3162407) (lf 3288703019))))) (node (node (node (node (lf 1204359) (lf 7315267629) (lf 1728595) (lf 3309867)) (node (lf 936845490254889100) (lf 102816619585683) (lf 136903761928345) (lf 133051376877596)) (node (lf 1269787) (lf 136901614280857) (lf 62129454243881) (lf 1269787)) (node (lf 1417385) (lf 56630687899719) (lf 134706483585203) (lf 1417385))) (node (node (lf 11208351879) (lf 26941189349391) (lf 1089988771796639890) (lf 3342661)) (node (lf 12013756563) (lf 12685058227) (lf 6241869901) (lf 117660227125306)) (node (lf 120407060603019) (lf 103916399648923) (lf 59930564976683) (lf 120407060603019)) (node (lf 127005875314855) (lf 3837319128084159971336) (lf 134706416484532) (lf 127005875314855))) (node (node (lf 2885902347) (lf 62126769446959) (lf 16443449557) (lf 3178857)) (node (lf 3691175943) (lf 101717107957911) (lf 5973352481) (lf 1785946)) (node (lf 121506840682645) (lf 4094124061) (lf 7584194605) (lf 121506840682645)) (node (lf 11879653513) (lf 120410282221707) (lf 1121530463204868280) (lf 11879653513))) (node (node (lf 112711552835723) (lf 8855301943827497320616) (lf 5973401685) (lf 117657945423896)) (node (lf 84122774184073) (lf 35737953443865) (lf 56631493189671) (lf 136354072559706)) (node (lf 1745010702) (lf 35738154893360) (lf 62129655578704) (lf 1745010702)) (node (lf 10994736881380184383498) (lf 14027432139) (lf 3350935) (lf 10994736881380184383498)))) (node (node (node (lf 1006706695) (lf 12684992683) (lf 63227757748243) (lf 3277107)) (node (lf 1812111379) (lf 837769598330101906) (lf 51133398278171) (lf 136351119769646)) (node (lf 6107144219) (lf 136901614182553) (lf 66528037642281) (lf 6107144219)) (node (lf 1368103) (lf 127008023060679) (lf 134156727763122) (lf 1368103))) (node (node (lf 13356032135) (lf 26391433527310) (lf 6241820755) (lf 3195211)) (node (lf 99516339658901) (lf 16443187381) (lf 761941) (lf 131953878499386)) (node (lf 837755303000948874) (lf 103366643826858) (lf 59380809154602) (lf 837755303000948874)) (node (lf 1035923583082487942) (lf 13490512009) (lf 66528305946681) (lf 1035923583082487942))) (node (node (lf 11476770955) (lf 106114751783085) (lf 48934106587159) (lf 3309933)) (node (lf 118207768879251) (lf 101167352037526) (lf 5906235424) (lf 1982578)) (node (lf 121508719730829) (lf 106115557187765) (lf 131957301805228) (lf 121508719730829)) (node (lf 15637749897) (lf 119860459298954) (lf 7315628093) (lf 15637749897))) (node (node (lf 918828892453707914) (lf 63225878454323) (lf 66526426882073) (lf 131951596797976)) (node (lf 119307280507017) (lf 94300641436780481642561560) (lf 56631426072614) (lf 136354877866086)) (node (lf 270365) (lf 869298094524989600) (lf 16175145169) (lf 270365)) (node (lf 129204227498123) (lf 15906513101) (lf 3326235) (lf 129204227498123)))) (node (node (node (lf 2617434119) (lf 11879686285) (lf 12470512453668838203410) (lf 3211577)) (node (lf 3422773267) (lf 1482805) (lf 50033282596890) (lf 117659958689846)) (node (lf 3959644171) (lf 33539064487963) (lf 136904835915945) (lf 3959644171)) (node (lf 30239724199943) (lf 1646665) (lf 7852679253) (lf 30239724199943))) (node (node (lf 92919001325703) (lf 96218744414351) (lf 7852499029) (lf 3162451)) (node (lf 1237015) (lf 1499191) (lf 121510733389981) (lf 117660629778496)) (node (lf 1286173) (lf 102816283967642) (lf 15772442795) (lf 1286173)) (node (lf 3825606697) (lf 15638143177) (lf 66528238829624) (lf 3825606697))) (node (node (lf 13624270987) (lf 12953460911) (lf 47834259308566) (lf 3252619)) (node (lf 118209782145171) (lf 66524279136309) (lf 194621209362531) (lf 128657222615126)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 1925351) (lf 8117414157133615939724)) (node (lf 58827026571307) (lf 5436448843) (lf 7248511036) (lf 58827026571307))) (node (node (lf 1215997189164187654) (lf 11289668611578937106450) (lf 5973286937) (lf 102265050841116)) (node (lf 119309428007061) (lf 106115288719529) (lf 15638257831) (lf 133057014022256)) (node (lf 2214830105) (lf 106115221553312) (lf 1990771) (lf 2214830105)) (node (lf 1053944579064430763) (lf 8707854109071898132620) (lf 3260709) (lf 1053944579064430763)))) (node (node (node (lf 10134560903) (lf 15906218125) (lf 120410953375891) (lf 3178821)) (node (lf 12013707411) (lf 3825639445) (lf 120960977551514) (lf 131953610063926)) (node (lf 85232590957988797898440714) (lf 32989308665882) (lf 1080992019110232232) (lf 85232590957988797898440714)) (node (lf 10847144907794660253702) (lf 5973352521) (lf 13724918087124272185396) (lf 10847144907794660253702))) (node (node (lf 1138699) (lf 35737416622125) (lf 14832804051) (lf 3318163)) (node (lf 5838675991) (lf 30790016974870) (lf 121510263619740) (lf 131954281152576)) (node (lf 121506840682651) (lf 35738222026781) (lf 62129722712109) (lf 121506840682651)) (node (lf 12416524455) (lf 58829979607051) (lf 136905641107641) (lf 12416524455))) (node (node (lf 7453250302387237781643) (lf 12953460905) (lf 118761685926038) (lf 100065759117336)) (node (lf 963870385950048390) (lf 66524279136297) (lf 16242262243) (lf 126458467762266)) (node (lf 1812127759) (lf 864795044384964764) (lf 1974385) (lf 1812127759)) (node (lf 58827026554891) (lf 7315529805) (lf 3227907) (lf 58827026554891))) (node (node (lf 11879424137) (lf 100617462112403) (lf 136903762043081) (lf 119857237147676)) (node (lf 7969822190145161576596) (lf 136901614297257) (lf 1044962122311188646) (lf 7969822190145161576596)) (node (lf 12953329821) (lf 1745097) (lf 63779392602162) (lf 12953329821)) (node (lf 4094009387) (lf 1513271052884082760) (lf 3211559) (lf 4094009387))))) (node (node (node (node (lf 1204363) (lf 7315365933) (lf 50033618231379) (lf 3326251)) (node (lf 936845490254889096) (lf 133603213631667) (lf 977398781112287384) (lf 136349911810076)) (node (lf 1946378259) (lf 106115288604825) (lf 66527500755017) (lf 1946378259)) (node (lf 1482921) (lf 56629748359175) (lf 133605898215603) (lf 1482921))) (node (node (lf 13355835527) (lf 26941189316623) (lf 1089990970819895442) (lf 3162439)) (node (lf 14161240211) (lf 12148170901) (lf 761947) (lf 119859250413626)) (node (lf 120409073885339) (lf 103916399583387) (lf 58830516477995) (lf 120409073885339)) (node (lf 100617059360903) (lf 14027399367) (lf 136355885252788) (lf 100617059360903))) (node (node (lf 5033385995) (lf 62126769446957) (lf 16443482325) (lf 3211625)) (node (lf 5838659591) (lf 100617327796375) (lf 6174736464) (lf 1884262)) (node (lf 121508719763613) (lf 4362575925) (lf 13429734148749316948012) (lf 121508719763613)) (node (lf 15637815465) (lf 129206375243915) (lf 136904768684216) (lf 15637815465))) (node (node (lf 11611119757) (lf 1466419) (lf 5973401673) (lf 119856968712216)) (node (lf 101715094462613) (lf 66524816023593) (lf 57181517660230) (lf 128658296356966)) (node (lf 1318945) (lf 35738154893344) (lf 62129655578672) (lf 1318945)) (node (lf 102816082665643) (lf 14832738507) (lf 3178761) (lf 102816082665643)))) (node (node (node (lf 1543626759) (lf 11611234445) (lf 63228026183699) (lf 3309875)) (node (lf 1812127763) (lf 1089971177462849682) (lf 50583642456138) (lf 102266795671606)) (node (lf 50031738724379) (lf 7084382990303170461848) (lf 13282196222757367775272) (lf 50031738724379)) (node (lf 30239724216359) (lf 118210990497927) (lf 133605831098546) (lf 30239724216359))) (node (node (lf 1188972293469052934) (lf 26391433494542) (lf 7852433491) (lf 3244363)) (node (lf 117108525703317) (lf 12685058197) (lf 761933) (lf 133053390143546)) (node (lf 981886983818403986) (lf 103366643826842) (lf 58830449360938) (lf 981886983818403986)) (node (lf 3288670247) (lf 14564335817) (lf 66527500640313) (lf 3288670247))) (node (node (lf 13624254603) (lf 11879702701) (lf 48384350765126) (lf 3285391)) (node (lf 100615582834823) (lf 100617260679318) (lf 1859683) (lf 2031736)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 1974507) (lf 6936696433977169445004)) (node (lf 8560118009301034123400) (lf 128656552321162) (lf 7785513052) (lf 8560118009301034123400))) (node (node (lf 1171471) (lf 32439284424723) (lf 8120901717) (lf 133051108442136)) (node (lf 119309428007063) (lf 106115288719541) (lf 15638257891) (lf 131957099724906)) (node (lf 4362346521) (lf 106115490054320) (lf 16175145137) (lf 4362346521)) (node (lf 102816082649227) (lf 14027432077) (lf 3178789) (lf 102816082649227)))) (node (node (node (lf 4764917767) (lf 15906250925) (lf 133605092925651) (lf 3277113)) (node (lf 5570256915) (lf 3825639475) (lf 120410684874907) (lf 119858981978166)) (node (lf 6107127819) (lf 33539064422427) (lf 136905372803273) (lf 6107127819)) (node (lf 56628540203047) (lf 5436416071) (lf 7852679221) (lf 56628540203047))) (node (node (lf 11342651529) (lf 11745452199) (lf 6241820693) (lf 3277139)) (node (lf 1677910035) (lf 31339772796967) (lf 121510666338508) (lf 119859653066816)) (node (lf 51131384569883) (lf 1548349) (lf 15772246187) (lf 51131384569883)) (node (lf 7046832169) (lf 15638012041) (lf 66527433523256) (lf 7046832169))) (node (node (lf 11476885643) (lf 12953460909) (lf 119311441748119) (lf 3187075)) (node (lf 118209782145159) (lf 35737953558569) (lf 194621209395299) (lf 131955757547606)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 1925295) (lf 8117414155484147122316)) (node (lf 58827831877675) (lf 6241755211) (lf 3162371) (lf 58827831877675))) (node (node (lf 11745222795) (lf 11289920813158069854226) (lf 8120901657) (lf 105563585773596)) (node (lf 119309428007049) (lf 106115288719513) (lf 15504007367) (lf 136355548954736)) (node (lf 4362346521) (lf 696397) (lf 64329148424243) (lf 4362346521)) (node (lf 1053937981860438154) (lf 1712209) (lf 3309861) (lf 1053937981860438154)))) (node (node (node (lf 11208302727) (lf 8707709976289488486540) (lf 133605092909203) (lf 3195205)) (node (lf 10403111059) (lf 7852204085) (lf 120410617757850) (lf 136351656640566)) (node (lf 102814874558611) (lf 32989308600346) (lf 1117020816129196200) (lf 102814874558611)) (node (lf 100617059377319) (lf 7047094345) (lf 136905641320661) (lf 100617059377319))) (node (node (lf 1812062219) (lf 62125695688749) (lf 16443416787) (lf 3162467)) (node (lf 3691175955) (lf 30790016876566) (lf 6241853521) (lf 133053792796736)) (node (lf 103914386186389) (lf 4362575931) (lf 7315742797) (lf 103914386186389)) (node (lf 11342766217) (lf 1486237360156401674) (lf 136905574121688) (lf 11342766217))) (node (node (lf 10537246859) (lf 132504104607913) (lf 118761685827734) (lf 102264782405656)) (node (lf 1253401) (lf 66524279136281) (lf 1892455) (lf 128657491050586)) (node (lf 2147696662) (lf 1581121) (lf 62129722695729) (lf 2147696662)) (node (lf 58827831861259) (lf 5436448781) (lf 3260675) (lf 58827831861259))) (node (node (lf 792721504878035080) (lf 133602945179827) (lf 119311441666201) (lf 126454307012636)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 1908841) (lf 7969822186296669536392)) (node (lf 12953329817) (lf 1745101) (lf 63228495937586) (lf 12953329817)) (node (lf 7315234859) (lf 16174948557) (lf 3309863) (lf 7315234859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a237dc3af0701 0x1bfe28086fd88ee 0x1c0637b84770cd9 0x1bb2381c11902bd) (w 0x41419746fd8dfa 0x1c1e1d784888e0b 0x16c2384c47f0701 0x464354470b8a02)) (q (w 0xb44165470d8dba 0x32c14482ca8e1f 0x1c4e0cb822a8e23 0xb2a38ac24506d5) (w 0x34422f4717816a 0x1c6e08c81608e33 0x2238ec1db0459 0x195c305471f8516))) (q (q (w 0x60c13b85ef0c17 0x1c8619f836484ef 0x1742391c2ad0b4d 0x159a392c59b0682) (w 0x117a393c2430a1a 0x6b21d3c3a7075e 0x16da1d7c02d071a 0xcdc38247298a02)) (q (w 0x5c405d81628e0b 0x1cb6151828c8e57 0x62a397c33f06cd 0xc6416047318602) (w 0x1cd612f83748e67 0x1cde09081250011 0x48c00447398d4e 0x1ce639c873b823e)))) (q (q (q (w 0x17e41bc85e50c49 0x1cc618387308e7b 0x116a23dc47b0e11 0x1c09747098836) (w 0x99c18e412f8262 0x1cfe12683728263 0x1d0634a84690d3d 0x17c23a1c4810b85)) (q (w 0x18560c186150cb2 0xde23a2c24d0315 0x17942fc47478c3a 0xa7431285e58306) (w 0x9443a2429d86f2 0xdbc105832c8bf3 0x15c1964745869e 0x107422e4749865e))) (q (q (w 0x11240a580b28e97 0xd2c1b442af855e 0x1d3628084ea8893 0x19fa059c2a70165) (w 0xcb23a7c6a90216 0xb2a3a8c34d04f6 0xc7a3a9c0cb050a 0x1d5e1a2875583b6)) (q (w 0x1d660c281890621 0x1d6e026805300fd 0x1d7634b81970db9 0x1d7e15182ab065d) (w 0x17bc3b0c6570bad 0x7743b1c1830002 0x76c118476583aa 0x1bcc16d86ba8ecf))))) (q (q (q (q (w 0x17642eb80008ed3 0x17662c9857c8baf 0x19c23b5c43d0979 0x1a323b6c2d905b6) (w 0x13b2346c6b103b6 0xb6c1b5476f832e 0x1dce094849a8ee3 0xaea3bac2710639)) (q (w 0x195c31a4777832e 0x1de629d85d48c6b 0x127a3bdc2df0d81 0x14ec2b4477d8836) (w 0xa401684608eff 0x1e0e22183808f03 0x16d23c2c267059d 0x134435d446d88da))) (q (q (w 0xa8c18747878d72 0x170c0e5851c861f 0x71c2e347898b7e 0x1e360de81ac8f17) (w 0x1e46167878f8596 0x1e4e1ba82ab06e5 0xde400087610c39 0x15642ab84d88c3b)) (q (w 0x9a413787628ec3 0x1e5e15885a68f2b 0x1e660308359029d 0xdcc1b881c30621) (w 0x1e7614382ce8f37 0x13a416884ff0b81 0xa1c19a479f857e 0x1e8e1a783308f43)))) (q (q (q (w 0xdc239ec73d0305 0x12ea3d2c3750426 0x117225cc4b906fe 0x11ec38c44bb8836) (w 0x1e9e22385888e33 0x170a3d4c4190936 0x11723d5c5bf0396 0x223d6c4610752)) (q (w 0x1cf23d7c0d501ae 0xb9c21c83e30412 0x4ec2e985d505c6 0x57a104c3670272) (w 0xf9c24d43e3820a 0x2f40af4439893e 0x1ece143858e8f63 0x16d23dac27d0595))) (q (q (w 0x129c24747b78b26 0x1eee20484908f73 0x5ac1a5810d0411 0x126402c83ce8413) (w 0x14ec29447bd8936 0x841d6803a8f7f 0x1f0e0bd83708f83 0x18723e2c1190925)) (q (w 0xcb2203c40b080e 0x57a205c2a90562 0x11dc2db47c78216 0x6c01d47c98a02) (w 0x124a00dc089010a 0xa1c2c547cb894e 0x1f3e14f83668f9b 0x1f4628183fb0ac9)))))) (q (q (q (q (q (w 0x16242c782a90b4d 0x1f56064815e8fa7 0xdd23ebc1f30f41 0x129c26447d984ba) (w 0x1f7625084c88fb7 0xb323efc4b10991 0x1f0a3f0c1a305f6 0x18941bc47e386a2)) (q (w 0x1f9601880f88c4b 0x58a3f3c0c908a5 0x7cc38f47e980de 0x1fb61c9845a8fd7) (w 0x11723f7c17f06e9 0x13223f8c45b0056 0x1fc43f647f382ee 0xb401582cc8fdb))) (q (q (w 0x1fde01481ac8feb 0x1fda3fcc2c90596 0x1fde16482cb030e 0xb223fdc50109cd) (w 0x28c16547fd85ea 0x168413f858a8fff 0x200e1e385389003 0x202402c5bd0595)) (q (w 0x70428e48078062 0x168413f858c9013 0x188e31183789017 0xb32406c3c30931) (w 0x6cc288480f8f02 0x12620d9c4e709da 0x4ac24f48118886 0x205606482bc9027)))) (q (q (q (w 0x132a40bc4450fd9 0xd441974819894e 0x72e0e5836e9037 0x170a40ec2d906d5) (w 0x274059481f85f2 0x208622387968167 0x23f0c0cf0fc1 0x178c00045e18bc2)) (q (w 0x176e2ed80008bc7 0x22eec5dd0001 0x17bc0c140018bbe 0x17be2f881828bbf) (w 0x60a2f8c5f30305 0x17dc0c145f38bea 0x17d630f83788307 0x18fa1bcc62106f1))) (q (q (w 0x195c31345f78cae 0x17ee32b85fa8c3f 0x18b2300c6570c01 0x19642ed46218cb2) (w 0x17be32c85ee8bb7 0x17722fac6590be9 0x19542f845dd8caa 0x189e32786328be3)) (q (w 0x17ca000c64f0001 0x193c1bc45f38c9e 0x18b631e863886f3 0x188a2f0c63d0bc1) (w 0x186c2f646238c7a 0x181e30d86068bdb 0x178a308c61b0c21 0x17242b245e38c36))))) (q (q (q (q (w 0x241c884228b93 0xb14396461b8152 0x17441b085b28c67 0xcf41b343618ace) (w 0x18f61ce873c8c73 0x18fe28385090e79 0x1e42327c05703ed 0x7da32ac0050146)) (q (w 0xcd432bc32f041a 0x1cb600380a70cb3 0x1c162e987050921 0x1e9a411c5e10c1d) (w 0x10fc2c747a7887a 0x3042f148258b16 0x1792413c163018e 0xd641b948298692))) (q (q (w 0x20b605184229057 0x1632417c05303ed 0x99c3874831880a 0x414202849a8e1f) (w 0x195c3d0483388a2 0x107c2304657850e 0x20de1c88460906b 0x173a41cc2d106e1)) (q (w 0x123e24785790a46 0x193238bc2670e2d 0x81e10385470c46 0x1cf2326c53b0ba1) (w 0x15ea41dc5450a86 0xd3c1b9483d84ce 0x101422e483f84b2 0x43425584909083)))) (q (q (q (w 0x195605486549087 0x21160828267065d 0x1182423c38308c1 0x5dc1b34849804e) (w 0x21362c985ce9097 0x14342b581b50b65 0x214629d85ce909f 0xdca2a3c64b0a8d)) (q (w 0x134c2bd464b84c6 0x114c049841490a7 0xd5c0c54855889e 0x2166131837490af) (w 0x35c41b485b82fa 0xf841eb8528906f 0x21762f2864887af 0x1df242fc59310a1))) (q (q (w 0xf2424e4861824a 0x1c8c3fb48638256 0xe4422f47f78b4e 0x219e152828e90cb) (w 0xcc2434c3350662 0x21b60f9886b8246 0xda2437c1050261 0x16b42e94871867e)) (q (w 0x826255820890e7 0xcc2396c0a90e59 0x159243ac34f03d6 0x10142be48778a86) (w 0x127243dc26710f3 0xa1c164487d879e 0x12d4259838090ff 0x17c430181e29103))))))) (q (q (q (q (q (q (w 0x221617c836e9107 0xb3c16682a30521 0x2226168836a910f 0x222e23e84790701) (w 0x120e24284830701 0x1bea242c30b06e9 0x170a37dc44307d6 0xc2c2e3488d8b4a)) (q (w 0x22460be8370911f 0xa3a449c1210935 0x22561968331014a 0x78226dc55509b5) (w 0x15e244bc5df0c02 0xa14167489989a2 0x227615885a49137 0x145444fc2fd0b8d))) (q (q (w 0x228e01b81009143 0xcb2402c8050b15 0x163a452c28703d6 0x96c2b948a78842) (w 0x2ec0af48a98a96 0x22b61f583809157 0xcba457c2ff0b85 0xa0c2c648b1850e)) (q (w 0x19c03f48b38b42 0x22de1a7836e916b 0x36245cc2870ff1 0x144c0d648bb8006) (w 0xb442e248bd8a32 0xac419748bf8b22 0x230e440849c9183 0x18a2462c5930ba5)))) (q (q (q (w 0x9242f245f58bea 0x64c27448c7848e 0x3240b141938a12 0x232614b82768a13) (w 0x1672465c2f906e1 0x1e0a466c6230ca2 0x10c446648cf87ce 0x173c1fc88d18542)) (q (w 0x4ac3eb48d38baa 0x107c06a845c91ab 0x23662cf858891af 0x23442e748db882e) (w 0x4a424f48d18baa 0xa2c19a48dd8842 0x2386306827491bf 0x109a449c4211125))) (q (q (w 0xc342e348e38876 0x158c1b548e58a2a 0x11422b1c4cd0b6e 0x102422748e78812) (w 0x23ae38f832e91d3 0x1892476c2670591 0x171a308c2750c22 0x111c44e48ef8612)) (q (w 0x23ce22285a491e3 0x95c1b948f58b82 0x166c2cc883a91ef 0xa4051800891f3) (w 0xf7c219829c91f7 0x4ec09c81b50406 0x4ee174869e8273 0x1a7a101c3450ba9))))) (q (q (q (q (w 0x11dc264429d88ee 0x10ce174836687bf 0x23f608881150bc5 0x23fe171834706cd) (w 0xd1c1b3829f0ba5 0x8f412085de9203 0x44c08b85e09207 0xce41708366920b)) (q (w 0x8f4120818285c3 0xcc41528334920f 0x111421d85889213 0x243621d84229217) (w 0xdc2416c43b1059 0xa2c197490f8602 0x244e1ab83709223 0x56248ac35910ad))) (q (q (w 0x6a04dc1550136 0xede04481cd076e 0x245e14185a10b15 0x24661a7834d0315) (w 0x117a48dc10d02c1 0x117a47dc45b11f6 0x284004491d91c6 0x127421e88ac923f)) (q (w 0x15042e848ad893e 0x248e1d483929243 0x1074492c46108ba 0x24a620d858e924f) (w 0x106c2c482a90b1d 0x24b60fe87629257 0x106c495828d0b1d 0x24be0f78868851b)))) (q (q (q (w 0xcc419a834d051d 0x15361f8854c9263 0xb2a499c38d0701 0x6b40c381bd0522) (w 0x6443b14935910e 0x18042ef49378332 0x17d62fa83889273 0x207249dc2710575)) (q (w 0x96445b493d848a 0xed41d5845e927f 0x117401389229283 0x164c2d9492388c2) (w 0x109421e849c9287 0x63447649459026 0x1632476c22b0636 0x63411549478146))) (q (q (w 0x9a41a0831a9293 0x1e160c687849297 0x1b124a6c4d10af5 0x65c118494f8fb6) (w 0x254e064845092a3 0x1a224aac0690111 0x5c433349578eee 0x256e184818a92b3)) (q (w 0x2576351810b0cf1 0x59c4afc7df0cf1 0x258e12286b292c3 0x18124b2c33f0635) (w 0x62a4b3c1e10bc2 0x2094391496983ce 0xaac196496b8b16 0x25be21e842292db)))))) (q (q (q (q (q (w 0x162a4b6c2a312d9 0x11dc32d49718ec2 0x11dc33349738d0e 0x250428f49758dca) (w 0x25e629c855a92ef 0x25ee2f2864309a9 0xf3a4bec41f1249 0xb3a1e7c49f0872)) (q (w 0xc0c4ad497f834e 0x129c258867c92b7 0x260e2c986cc9303 0x13624c2c5930de1) (w 0x1a624c3c54f0aa2 0xfbc036498989a2 0xdc21f7c07f010e 0xdc07c498b869a))) (q (q (w 0x20c62c88830931b 0x3624c7c30906e9 0x8e24c8c45d0fe2 0x94c0d0899380f2) (w 0xec42b88402932b 0xed440443b187da 0x171a2b8c5c10b86 0x1694222837d1012)) (q (w 0xf6c31e49978ae2 0x159410081b50536 0x18f62b385d10b9e 0x9144ccc5010acd) (w 0x5fc01c80fa9337 0x267e02c812c933b 0x147e2b985510a3d 0x126a200c4010701)))) (q (q (q (w 0x14ec2b249a1824e 0x2436445890c9347 0x20a4d2c1db0a55 0x4ca4d3c1c7039a) (w 0xbe445b49a980b2 0x20760bb881c9357 0x171a4d6c4d109d9 0x11ac33849af85f2)) (q (w 0x11dc33249b188d2 0x26d617a83749367 0xaa42c280a90521 0x26c44d986da936f) (w 0x198c23586c29367 0x116c1d587ec9373 0xb2405082909377 0x9541ba49bd859a))) (q (q (w 0xd40688100937f 0x5a60b488aa9383 0x22ae22d83ab0b8d 0x270e23185c71365) (w 0x2716250849b1301 0x271e185835106e1 0x62a027c04f00d9 0x1c42f1406d84ba)) (q (w 0x115c41649c98c4a 0x271e0bd89c6905b 0x25fa454c3ff1151 0x11f4455497f81ae) (w 0x24be003892e9157 0x1d2219c1770865 0x162a03ac5dd0bd2 0x21222f4c8250b4e))))) (q (q (q (q (w 0x69c44348498046 0xc002812c9397 0x2736250849a825b 0xdba4e7c4d109d1) (w 0xbbc0c549d185de 0x6b24eac2f513a7 0x117a4ebc291000a 0x8c16643938726)) (q (w 0x276e0d4857093b3 0x143a4eec53b0a55 0x13e42c5450f90ba 0x101e1c2840690bb) (w 0x277e2e082a90595 0x278637585010df1 0x278e37385010de5 0x1b624f2c2ef0bf1))) (q (q (w 0x9644d549e78b26 0x1704222889c93d3 0x97c28c8885135e 0x27ae04f832e913b) (w 0x1d44327c64f065d 0xb2a4f6c34d0312 0xa1c4b549ef81a6 0x17a40d284d893e3)) (q (w 0x21fa4f9c28710fe 0xcb24fac8b90376 0x62a4fbc2390586 0x93445b49f984f6) (w 0x27f621f85a493f7 0x1b924ffc5930de9 0xdba500c6870956 0x280e1a687510466)))) (q (q (q (w 0x1622502c5010b65 0x106c3f84a078836 0x42408385e29413 0x282e0bf83708213) (w 0x27e2506c3c91025 0x283e19a833106aa 0x27e226dc4db0a71 0xdca508c25704ba)) (q (w 0xa1c1964a1382fa 0x21fc01482ca942b 0x27e41654a17850e 0xdba014c0290346) (w 0x231c3124a1984ba 0x11841d487829437 0xea4244478388ba 0x276601289d88753))) (q (q (w 0x2876143827b0b49 0xb2a50fc0770471 0x10144e64a2181aa 0xb340d289f8939b) (w 0x20c42e94a238596 0x23d44d748318922 0x289606b82cc91eb 0x1704513c8f30b8d)) (q (w 0x28ae18485151453 0x62a516c2710579 0x1fc2517c2f305fa 0x23ce47985a5087e) (w 0x1df2460c8c10f99 0x62a518c05700b6 0x65c3494a3385ea 0x9f41644a358d8e)))))))) (q (q (q (q (q (q (q (w 0x1c6c085867c84fb 0x2ec332471b82c2 0x76c34d46658192 0xf7c3374a378d1e) (w 0x28e6086867487bf 0x199432e80bd0d29 0x65c05d86688ccb 0x1a7c0cb86ec8d2b)) (q (w 0x10e43c1849a9477 0xed438447838836 0x13c44dd4a3d8756 0xe0446787a70e12) (w 0x126c21c877d147a 0x32415f48cf8836 0x8ac020892c947b 0xb441b64a3f845e))) (q (q (w 0x290e12283689483 0x78a522c26f0581 0x78e18d831d008a 0x60a4a3c91f128d) (w 0xb22523c1b1053e 0x3440044a4985f2 0x23ba526c0cd1497 0x11142d148ef8a2a)) (q (w 0x53c03484b68b47 0x70c1324a4f82a6 0x294629d89a48387 0x21404081c504c9) (w 0xc14186818a838b 0x294e143858c84cb 0x7da52ac0a108b9 0x188a52bc7610a6a)))) (q (q (q (w 0xd1c4144a59895a 0x21de1fc88769053 0xdaa52dc8c70ca5 0x5cc1b34a5d82e6) (w 0x12bc256862494bf 0xa7c52d859c94c3 0x12bc52c4a5b895a 0x6ac06782cc94b3)) (q (w 0x299632084d494c7 0x13323d4c7a90701 0xe8e1fd89a30746 0x159c1fd81b90a1d) (w 0x47c140832e8a1f 0x29a600a819c94cf 0x53a535c11f0011 0x102c2f44a6d80be))) (q (q (w 0x29c6173883a94df 0x29ce23784731075 0x132253ac7490011 0x175a439c36710e6) (w 0x144c2e04a77822a 0x151e2f8854694f3 0x57a2f8c63f09d1 0x193253dc31d0572)) (q (w 0x20942114a7d8b22 0x149424944238b1e 0xd640c54a7f8baa 0xd5c18087c29503) (w 0x2a1612a8a129507 0x8e2543c2b106b5 0xb4415e4a89831a 0x168418185c29517))))) (q (q (q (q (w 0x2a3e06285d6951b 0x2a461a2810b0639 0x177a549c3f91435 0x164443c45fb8bf6) (w 0x2a564d985b490f3 0x144254bc24510e1 0x2a6627484ed0736 0x2a6e16e818f0575)) (q (w 0x2a76088826f0641 0x2a7e118815d0581 0x2a7c0ca818f0ec5 0xc8418d81150686) (w 0xdb254ec94b153a 0x44453b4aa182fa 0x214a551c5df14ef 0x214e2f08643148e))) (q (q (w 0x2a62547c0bf151d 0x2a96321864909ae 0xc6a553c4a70ba5 0x17dc2694aa983b6) (w 0x1c42f04aab8bbe 0x29644834aad80e6 0xffe1ff8400955f 0x62a200c27f0ff1)) (q (w 0x2322558c26104b6 0x232618f831b012a 0x78a559c2d106cd 0x78e30388c704da) (w 0x265a303c4d113b9 0x15fa2b8c5710552 0x32c004499789a2 0x2ade268852e956b)))) (q (q (q (w 0x179455cc6491531 0xa9415582c89577 0x2af655689068557 0x19ca55fc5930d09) (w 0x208c13c4ac185b6 0x208e25386e484f3 0x21aa561c3550315 0x8341ae486b83de)) (q (w 0x472562c32f066a 0x18ea2f5c5dd0bd6 0x25c20a811d0bda 0x9e604a8278823b) (w 0x19e22f6c0b502bd 0x7bc0044ac78696 0x118c2644ac98d12 0x2b3625886789597))) (q (q (w 0x1e8a567c901120d 0x210a568c8b70416 0x111c50e4ad38812 0x110c1da848695ab) (w 0x1aca243c5c30b82 0x2b6611d8ad786d2 0x197256dc46b0999 0x198209dc76d0276)) (q (w 0x18923b6c76d0ef6 0x1134248477b8212 0x2b7e0cb822e95bb 0x10ac1ea80731391) (w 0x1244249891b081e 0x12a426584c9073a 0x1bc43408493821a 0x132456e815e9393)))))) (q (q (q (q (q (w 0x57c246845095bb 0x193c196448d8992 0x2b8617388288c9f 0x2b72571c34b1189) (w 0x6944de4add8232 0x21561cb885495cb 0x1a5a573c5130b8d 0x81a574c6d10192)) (q (w 0x81e2e785d307ba 0x2bae4818a8f057d 0x552576c9f90ff1 0x124c36c4aef80ce) (w 0x22578c6d10cf6 0x2982579c12b0252 0x140994af59052 0x4643474af78006))) (q (q (w 0x2bee54b86ca95f3 0x129c56e4afd8d12 0x1a3634686f295bb 0x27ba451c2fb1145) (w 0x1dc257fc2f104fe 0x28742e14b01848a 0xc142d085c29607 0x2c16141832e860b)) (q (w 0x2c1e364853b0d95 0x1b3a560cac10d0d 0x1892584c69305b6 0x1b7a251c4a50946) (w 0x149c11844a5894e 0x185630a82ec8a4f 0x114a585c5830b81 0x19da203c451080e)))) (q (q (q (w 0xef424a4b0d82da 0x82c0c543bd822e 0x2c3e0cb89ce892b 0x282a588c16d0cf1) (w 0x95c0c54b13866e 0x76c1388a9c962b 0x1bbc50286f2962f 0xac42c54a058dce)) (q (w 0x2c6e08587569633 0x1b1258ec6b10d0e 0x324349491b9236 0x1ab40ed86ee963f) (w 0x2c8e1838b149643 0x216247bc34f11ed 0x76c4764b2582fe 0x2ca606986c2964f))) (q (q (w 0x19d2595c16d0f8d 0x104a38dc71b1236 0x25740af44138c6a 0x246e54886788c6b) (w 0x1982596c3c90011 0x1232597c17302e2 0x274a246c46b017a 0xdc44e9c25704ba)) (q (w 0x5b432d4b3186e6 0x11dc3674b3382e2 0x1ac259bc663166b 0x1ac259cc6e50232) (w 0x26042644b3b88ee 0x2cee59d865e967b 0x20a59fc4b10d0d 0x5f44c74b41843a))))) (q (q (q (q (w 0x5f41ba4b4384ba 0x23d25a3c25d168b 0x61c0dd81c710fe 0x15c41664b4985ea) (w 0x2d3659b84c89697 0xaac4de4b4f9302 0x2d4e58385d496a3 0x2d5636d89e70ba5)) (q (w 0x2d5e4c388010315 0x95c509c3591425 0x2f4419815e96b3 0x1a8c38186c49067) (w 0x2d760be864a96b7 0x216e1b7885b06b5 0x237c3d985350cad 0x36c0038655013e))) (q (q (w 0x285c16581a50caf 0x20ca5afc28710fe 0x11ac0b884c90942 0x2d861a788a49067) (w 0x253a5b1c0230f39 0x2d96419846b02e2 0x19ea5b3ca110ff1 0x964548836f06b2)) (q (w 0x22a25b4c18b0d4a 0x236c3f683810b72 0xdfc3de48a99156 0xdbc45485a71042) (w 0x281c20d818b04b2 0x1fe4133827f16d2 0x236e2a7855109b2 0x1e94548817d0cf5)))) (q (q (q (w 0x2dae133818b0d4a 0x4f409685ed1249 0x2db624f8499020a 0xf2400480d7101d) (w 0x106c0c587a516da 0x1fe413f828916d6 0xb4492480f8aaa 0x163a5b5c2cd08c2)) (q (w 0x2dbe5248b6d89f2 0x1c22277c4ef1615 0x1182585c9af09e6 0x13f227dc2cd09f6) (w 0x16e41638b7188b2 0x2dbc2778a071616 0x2db41644b0b8836 0x2dbe1f1849e96db))) (q (q (w 0x2dce0be84430979 0x1c241c684f70f51 0xf1402c87bd16e6 0x62c48f87a516de) (w 0x13ec05a8b6d04fe 0x156c361841b106e 0x12845a647a98442 0x2dd648587d296e7)) (q (w 0x126240bc37d102d 0x16342998723088e 0x14cc24c4b7792d6 0xe3c24488811216) (w 0x118422e8925025a 0x15545bb82c50f06 0x242c24445338836 0x118422e838d09ee))))))) (q (q (q (q (q (q (w 0x205c3914b77858a 0xdfc22387bc902f 0x203c3d44b798e46 0x8840b88b6511b6) (w 0x14ce17c85328f53 0xe3402c88110911 0x1e0c230845d0012 0x136414482c5106e)) (q (w 0x14cc5bc85890b1a 0x1ea417c86c30836 0x216a1c6cb6501be 0xbd40c2818704be) (w 0x203e5b286c28f53 0x35c06a8b2d16dd 0x106c2aa8b6b016a 0x2dcc24d481185ea))) (q (q (w 0x2c2c5b7891f00b2 0x20dc27d8b6d016a 0x106c17a82210ab6 0xe343d4880f1022) (w 0x28621c6c17101be 0x1ea60c2818706b6 0x207c2e0847d0a39 0x5f459e480f85f2)) (q (w 0x22ac28e89af08c6 0x62c3d2880f136e 0x88417c87f904fe 0xdba407c5550a9e) (w 0x7b429c821b042e 0x55a10bc0090316 0x8561ac836f042a 0x95c041821906dd)))) (q (q (q (w 0x117c383818b106f 0x2764166802d003e 0x8545a7485b81ae 0xf1c4d484b70316) (w 0x2c442d8009042e 0x8843fc827f0b0e 0x105c20f880f0aaa 0x18412b821e842b)) (q (w 0x85e0048b4f06b2 0x85c57b817d149d 0x28cc29a853106b2 0x85e17780b112d6) (w 0x200a1e3c17d02b1 0x7b41e384b707e2 0x14e20f6c35900c2 0x83c035821d079a))) (q (q (w 0x83c0be814e841f 0x62c1ac81ed0266 0x2c45a782170b0e 0x107c20b821505de) (w 0x2d94361880f01be 0x2d3a0f6c171071a 0x9fc0c587a502fa 0x85611087f9041f)) (q (w 0x95c0418067169d 0x1f04244837f0806 0x248c230845d071e 0x16340c582c5124a) (w 0x7b410a82ef102e 0x37c2a78555101e 0x5c45b2838d0d86 0x6b400183d083db))))) (q (q (q (q (w 0x15b425c82cd07ea 0x86410d8457121a 0xdbc40f85c106b2 0x2d5c3fc8259136e) (w 0x85620f82f90aa2 0x292441684f5135d 0xb3210bc2f90596 0x207c2e0845709ea)) (q (w 0x8542ad8217136e 0x22a42c4421585f2 0xbe42a8898716ae 0x26bc279845a842f) (w 0x8742dc8b70843b 0x2db416384ef0b12 0x85410b855b09f6 0xee43e2421585f2))) (q (q (w 0x1bc351805d0d8a 0x8344c0812f0e36 0x9641b783590432 0x9fc42d80090316) (w 0x105c20f82210ff2 0x87612c8a12842f 0x1b141e6c1190921 0x22421e8c9810d46)) (q (w 0x13e42f4858b0562 0x5f43d243f58592 0x9fc279c18b09df 0x85420283d107ea) (w 0x7b41108b650d86 0x2dcc1e343f5871a 0xb3c06b800900c2 0x25ac51984f906b2)))) (q (q (q (w 0x13f2298c2ef0162 0x1841c0861b1282 0x5f400d406180d6 0x12dc1f5837b04ae) (w 0x62c1ac8061078e 0x14c42c382c3058a 0x37c1fa82ef0162 0x10141e88417083e)) (q (w 0x5c45b286c3042a 0x6e1c681ed0442 0x85c177821d0315 0x10141e8801b0ab6) (w 0x1b0c0f6821501be 0x8841c6817116ca 0x37c1078b6c8037 0x2d9436181ed042a))) (q (q (w 0x6c110838d02e2 0x169c222845a80c3 0x2ddc4b5858d09ee 0x85406f806105de) (w 0xe345b286c303da 0x1fb2030c01b0442 0x13643e9837d1216 0x7b410a801b00c2)) (q (w 0x2d941c686c30442 0x18605a8b5a8037 0xb32035cb430f51 0x2c617a81a500c2) (w 0x1aa0f6cb470f51 0x1c1c1c9406b85ea 0x5f402f8089074e 0x6ec20b8009169e)))))) (q (q (q (q (q (w 0x2dac14481bf0346 0xbd403082cb059a 0x1b0c00d806b0162 0xe345b2817101be) (w 0x2cec59589728037 0x1ae42b837080c3 0x2d32058c4ef02fa 0xd444c08acb135e)) (q (w 0x2d7c408836f0382 0x21fc2aa88b913ea 0xcba107cb6113aa 0x2d40c5834f07c6) (w 0x856143820f13da 0xbe44f884f909b1 0x85414382cb0f3a 0x106c4164215841e))) (q (q (w 0x13644d787b316be 0x6940e089f30596 0x27b410a82f50ffa 0x88400d8287041e) (w 0x10e200dc17101be 0x2d6431a420f87c6 0x1bca10ac1710316 0x2c431a4217963a)) (q (w 0x85210ec0b502e2 0x85610e82ef016a 0x23d210ec2631109 0x872161c2f913be) (w 0x22f40028291054a 0x13d42b8421d8442 0xb2c16682c3043a 0x13ec0d6421d85f2)))) (q (q (q (w 0xa445b480050152 0x99c131836f054a 0x85411082cb059a 0x1b62161cb650036) (w 0xe3636d89b30f6e 0x1405485511249 0x15ca1e3c887059e 0x117c21d87071682)) (q (w 0xb4012878104b2 0x6b44bb818b003e 0xbbc1c683c70aa2 0x87411082c305a2) (w 0x37c5b2801b042a 0x1ac45488686803f 0x1554492838c84b3 0xb3c00280a905a2))) (q (q (w 0x85410e8887059a 0xb0e06f8b650036 0xdfc0c58403106d 0x11743e083af0912) (w 0x1c054807b08c2 0x1c2a1c6c2cb0522 0x26cc36b86d313ce 0x1edc37a43af8db6)) (q (w 0xf4648d86a2878f 0x99c152837102fa 0x1b321fac2ef0596 0x2d644af44fb8f6e) (w 0x118c1fa85318316 0x6b401683af08be 0x87411082c30aaa 0x5c45b2801b042a))))) (q (q (q (q (w 0xe32161c01f01be 0x1b0c16681ab07ea 0x85410e801f0442 0xe3606f8b650036) (w 0x2d344af8477167d 0xe34177818b16b2 0x37c0b88215043a 0x12c455f438d8036)) (q (w 0x1c2c33f43af8b6a 0x8ac59084b1157e 0x5f411d82590992 0xa94231837106de) (w 0x14016829108be 0xb34133818d035a 0x96611081710596 0xebe26483af167d))) (q (q (w 0x25cc08587570de5 0x2d641d78b3b08ee 0x96416882ef0316 0x7c16186c3071a) (w 0x5c406f8215043a 0x189200fc01b16ca 0x8561fc83fb08e2 0x1c4118804502c1)) (q (w 0x9660c38ae4843b 0x7e00f82f503d9 0xb0e17c89e915d9 0xe363fc893f13f1) (w 0x14c21d7c2d109f5 0x5c41c683f585de 0xe36110801f0aa2 0x26aa27dc27b13d9)))) (q (q (q (w 0x23d2298c9f91422 0x155417c84fb09ea 0x13d611085311492 0x16e64fc8a11116d) (w 0x13ec2dc87450315 0x15540b883f50442 0xf1c37b43f5803e 0x14c62988a48878f)) (q (w 0xebc11085b90ff1 0x6b429883af8d9e 0x7c5b286c301ae 0x14c611083f50036) (w 0xebc17c8b4b0ff1 0xe341fa801f0036 0x22321c6c5310442 0x23d428e837d076a))) (q (q (w 0xebe17c87f904f6 0x2a821fac2f51139 0x9744af853186a2 0x5c400f838d05ea) (w 0x15441618b34871b 0x16e61c6801f0442 0x6c06f84f5166d 0x2cd230dc38d003e)) (q (w 0x8842dc861b075e 0x7e1c6801f0036 0x16e623188ef0d9d 0x10fc23189bb1371) (w 0x118c4d785c30b4a 0x16e459a82f5030e 0x6c1c68477003e 0x464362401b81be))))))))) (q (q (q (q (q (q (q (q (w 0xea4230401f8d46 0x9745b3438d88ba 0x10fe11f81828753 0x2a02161c3f50585) (w 0x1f7c34043f59506 0x62c1ab8b328b4b 0x186e00d86628b73 0x186c50583f512bd)) (q (w 0x7b42dc46db83da 0x59c1b883750426 0x59c1fa83708b73 0xaac0ed894887eb) (w 0x1c1e1ad86810cea 0x16e4383825d07e9 0xdc41ba823b0426 0x155436d816702da))) (q (q (w 0x16e61338a9087eb 0x1b6e0bd891506d9 0xb2233ac7df0ce9 0x1b6c13f823b1292) (w 0x13bc110868d0316 0x1a361ad836c84ff 0x1b6e5418a810f85 0x19ac58d80b10cb5)) (q (w 0x32c3da40b18cbe 0x232c1098a868e0f 0x2ca38dc17f090a 0x27bc22e80fd0882) (w 0x1b6c38d40b381a6 0x6c47785c30162 0x1c6e2aa83f508c6 0x1554058c1ed0161)))) (q (q (q (w 0x1b41ba47818036 0x1ea6277817f1506 0x11a43618aff0315 0x1b3a13fc4ef04fe) (w 0x34c36187b588d2 0x5fc231827f1146 0x19ec58d86a484ff 0x2cc10b84690daa)) (q (w 0x1e040bf827f042f 0x1c6c2aa83f508c6 0x85c12c86da84ff 0x1c6c13f80b102fe) (w 0x6c1fa84630aaa 0xde42a287d08163 0x166c17586170be6 0x21dc38585b70b32))) (q (q (w 0x1c5c59542178a02 0x1aa12cc65b1522 0x9640be84ef03da 0xd6a035c01b0cbe) (w 0xdd43d2825d0802 0x97434641ed86e2 0x7b212cc187030a 0x5fc05882210f52)) (q (w 0x275c4de41ed80d6 0x2a0c3ec827f8ff2 0xa941b842eb82fe 0xbac12c87f904fe) (w 0x884035817f03da 0x27fc4a6406b8162 0x2612058c6f50dde 0x164c32641ed8a76))))) (q (q (q (q (w 0x1ba437586e704b3 0xbbc5ac818a84ff 0xde603582eb85ea 0x20c44d985330ccd) (w 0x19ac462866f0992 0x2a4408582670eae 0x2ccc32d84b1068a 0xbe432f867106f2)) (q (w 0x1ae00d806b05ee 0xde63e387030cf9 0x15543a284fb0315 0xfd643f81a5050e) (w 0x1aa200c2f71649 0x257c23188ef09ea 0x1de227ac06b138e 0x1bcc3f18b3f1626))) (q (q (w 0x155420084f50dee 0x1ac30d82f707ea 0x26bc36743f58442 0xb2c0e0837501d6) (w 0xa1c43f88b913ea 0x186c17b83f50442 0x2d243f740eb80d6 0xbdc11082c3075e)) (q (w 0x186c07586cf00d6 0xd4446540eb87ea 0x7060b38b330ce2 0xd341a78b490315) (w 0x29d21d7c8cb090a 0xd442988a631422 0xbdc3a983af0d0e 0x1a1c1d4853087eb)))) (q (q (q (w 0x70417b83f5075e 0x884075816702da 0xcba00dc06b0036 0x10342f540eb94d6) (w 0x62c0bf87a48383 0x11a459482cd034a 0xbdc3f184fb12be 0x1554110801b0c36)) (q (w 0x48c3d143a980d6 0x12c442f43af83d2 0x10060bf87d887eb 0x13d61a8817b06d9) (w 0xdb227dc1f30011 0x9ec0c58a11069e 0x14c60bf82f70ff2 0x118c23480b30d85))) (q (q (w 0x14c412e84f512be 0x1ac30d82f702fe 0x6e00d83a90442 0xdd41a6834f00d9) (w 0xbdc00d816706e2 0x1b5a00dc06b0c36 0x1b82035c66d08d6 0x11ac33d406d8ef2)) (q (w 0x164c38540b38cb6 0x14c659984c88753 0x1fc04283b30075 0x14ce1a98a668767) (w 0x28aa2f9c0a113d5 0x9ec4604617830e 0x1a3600289468c37 0x124a352c2ef1405)))))) (q (q (q (q (q (w 0x260c385449382da 0x1ba236dc6cb0d8e 0x21f2058c6f70162 0xf3c212843d06fe) (w 0x2124013891c8e2f 0x1d1612e89b48e37 0x126c24c8289133d 0x6ec3fc47818b1e)) (q (w 0x10144d041bb8592 0xd4409383308f4b 0x1c9c392897a8f53 0x1a22392c53b14a2) (w 0x5f41ad472784a2 0x1f06142800886b7 0x27823e1c00111c1 0x16ca3e2c5b70f6e))) (q (q (w 0x11a438547d98c7a 0xf1e3e283c68fdf 0x1aa23e2c2550d11 0x1ff635886ad0e52) (w 0x200e3ef817d0cfd 0x203e4d9817d12c1 0x19b43ed88330dc1 0x59c40148118dae)) (q (w 0x203e0bf880e9007 0x29640c581f90305 0x166c286850b0992 0xbbc17a8a950b6e) (w 0x1b3c4d989bf05a2 0x2044407801b0d12 0x20ac0c548119366 0x2cc43a28914902f)))) (q (q (q (w 0x1d16408880f1666 0xdc4128824d10ad 0xd6439f481186ea 0x1d1417b89be8e7f) (w 0x1d1600d8689101e 0x6c407c5530d11 0x1a223a2c745103f 0x642fa482b8036)) (q (w 0x67c0c5483389d2 0xb2c166827b106f 0x59c0af485b93f6 0xd341958371020a) (w 0xb2c16480b50466 0x287a195c5f904f6 0x3540cf800903de 0x27ec42d818b01ae))) (q (q (w 0x1d14195836f069a 0x11dc331432b9056 0xcac168885b878e 0x23c05c85dc90fb) (w 0x1bc301816102c6 0x27dc0b3804903c2 0x79c1b987bf0a56 0x2464268853b03f2)) (q (w 0x19c437989e50316 0x21f437c86f70dda 0xc4c19582ef05ea 0x17a2024c82b0442) (w 0xa1c43f82370ea2 0x155c26c804913e2 0x27ec41b40499056 0x34c166827b1056))))) (q (q (q (q (w 0x1d1402482f713de 0x2e62ab882a8093 0x20aa0f0c6fd1005 0x211c27541f984aa) (w 0xa440c682c70152 0x1a02148c2a5137a 0x1aac0c587c706b2 0xe5c2cc85f4854b)) (q (w 0x1de44d185d107b6 0x1a02195c0130a76 0x1aac15287c706ae 0x67c27581630656) (w 0xb2c16480b5031a 0xcdc22585010522 0x10b40c685f08523 0x99c13685790592))) (q (q (w 0x174429f854109a2 0x1bbc05886ad118a 0x9fc14886f513fe 0x140c39e427f866e) (w 0x2d440c684e90a0a 0x165c2ca83d703ae 0x13442e885d50a56 0x1bb435886f30a76)) (q (w 0xcdc13f86f90dee 0x20ac1ba836f02ce 0x9fe0fc87450092 0xf1c2c984770cdd) (w 0xb4417b85010b66 0xf1c37e870104fe 0x1b3c13f82f705a2 0xcdc4c0877884ff)))) (q (q (q (w 0x17442c88a0702fa 0x8ec1ba836f066e 0xa463a2853b1332 0xa960b384770fbd) (w 0xa96152817f0cd5 0xdd4152817d0d01 0x6c344829104aa 0x23b2148c27f09b2)) (q (w 0x1f140ed87250686 0x1b72152c5750476 0x17442c88a07094e 0xa941b783370ef2) (w 0xa4435486e70a76 0x9fc02484d90e8a 0xa962c88a068523 0x80c25585d10dba))) (q (q (w 0x2c9c344432b868a 0x1f7c0bf8700878f 0xdd40be868302ce 0x274c0fcc29103f2) (w 0xb4459d87fc8523 0x17c602481f905ee 0x5f44c0820312e5 0x12fc3bc45f58a76)) (q (w 0x281c2fa8373066e 0x1ca44d185b30b22 0x9fc26c87450be2 0xa440fc82f705a2) (w 0x1f2433544bf8a02 0x7e417b82d1097e 0x19fc0f08816897f 0x1aa4373853b0656))))))) (q (q (q (q (q (q (w 0x12426c8745097e 0xbd417b82ef04fe 0x2de20f0c29103f2 0xc7a148ca070836) (w 0x1b84255810f14fe 0x43e37783450522 0x62c0878b590d05 0xbbc17a81e10d5a)) (q (w 0x12426c874503f2 0xa94500410f84fe 0x1a1c1a282030ba2 0xcdc11d83c683c3) (w 0x5f41b883751022 0x1d140f082eb0d62 0x1bdc379853b0d62 0x12426c827f021e))) (q (q (w 0x9341b740498172 0x20ec31e40b986b2 0x1242ac882a821f 0x78623188408093) (w 0x106c3c087a70fa5 0x12640f804883f3 0x80e37b84690dad 0x13b213fc25106e9)) (q (w 0x10141c1857f0f0a 0x2882148c45d08be 0x134414842a5850a 0xbbe231895e85d7) (w 0xe3217ac9c50991 0xa2406a858d088a 0x1d2a17bc41f11ae 0xea435f432b81aa)))) (q (q (q (w 0x19ba1c6c6b90d7a 0xba433686690752 0x216a1e3c38d0753 0x26cc1c689b30752) (w 0x8dc205438d8092 0x25c44f885e910fe 0x17a211bc2870ec2 0x1f5c1d4c4d90c36)) (q (w 0x1e3c3ce440b850e 0x8dc32b8445850e 0xcfc219438d871a 0x12fe35986a30cc6) (w 0x216a1c6c049071a 0x3543c843c7878e 0xa6c53845f1850a 0x164c521885b06c2))) (q (q (w 0x1c0437f866f0cc2 0xf1c23b846f08e6 0x18f22fac0490d12 0x11bc380866b0a76) (w 0xf1c2d785ad08ee 0x2cbc2fa43c790b6 0xf1e02483c70aae 0x102c09581231679)) (q (w 0xf8c20545f58012 0xbdc3c880b50012 0xf1c1438b2f046e 0x12fa17bc38d0092) (w 0x226a17bc2f70092 0x32e06587530f1a 0x2964414890706d1 0x1e421c6c4c914c2))))) (q (q (q (q (w 0xf1e069845d10f6 0x12fe35f86b50b26 0x16bc173883b0acd 0x186e52187150536) (w 0x11a423184bf048a 0x18f6344847308de 0x150c46288290c49 0x15ac2b489e10a1a)) (q (w 0x118c25f4543848a 0x13142a144bf88d2 0x11cc237863d0982 0x150e02484bf0d12) (w 0x27fc37a83c70405 0x1b6c23182f70a86 0x164c29d87d8878f 0x1ae435f86bb0a02))) (q (q (w 0x1bac50d89988a87 0x16ac2c981ed10ee 0xd820f6c47308de 0x1b5428083618a76) (w 0xd84378463d8da6 0x298442f436193c2 0xb441b58a05118e 0xd842be826713de)) (q (w 0x18f4069845d080a 0x11a423188ff03da 0x34c175436188e6 0x155c1b0854285d7) (w 0x7b21b0c46f0092 0xa6c41d41ed8b36 0x173c42785d3140a 0x11cc23781ed10a2)))) (q (q (q (w 0x1314260846f0a86 0x7b602483610aae 0x117437784051131 0x1bd4101855701a6) (w 0xf1c0f686e913fe 0x7b617b86db08c6 0x5b420581230ced 0x17d2101c1730012)) (q (w 0x32c1018b2908d2 0x1240f68237088a 0x11bc30d420385ee 0x1aba11bc24508e6) (w 0x16b42c98367067e 0x17344cd86a886c3 0x1acc52184c9152e 0x12435981730092))) (q (q (w 0x26621e3c2030d12 0x85c394853b036a 0x298210bc6b90d76 0x92412388ff0bca) (w 0x1324266887107f6 0x155c10b81730d46 0x80c06f82b5078e 0x230a10bc04905ee)) (q (w 0xe5459083c9024a 0x224c1c688c90012 0x1a0c3708241047a 0x21c447f83670942) (w 0x15d426487df0fb6 0x1a240b986ad067e 0x17c0424395856a 0x24042c17900ee)))))) (q (q (q (q (q (w 0x1a0c370823b1126 0x1f6c43884a107ee 0x5cc26484cd0fbe 0x85c35e86ad072a) (w 0x7b410182f70092 0x66408d85d6842f 0x21dc3a684910e8e 0x1adc280803d094e)) (q (w 0x46e35c86a10012 0x1a2408d8173046d 0x101446b847308de 0x117420d845f0706) (w 0x118c23486c301a6 0xbdc10181ed042e 0x231c444411b8092 0x21dc0c68625059a))) (q (q (w 0x8de47f85010e9a 0x1b9c19f84a70ef1 0x8da1cac6a90dba 0x11cc237839502e6) (w 0x34c231845f0706 0x155c35984690d86 0x34c22e841b0236 0x85c23184690d86)) (q (w 0x12417b820303da 0xf640c8873c8237 0x17542758721040a 0x2a9c2d585ad0b36) (w 0x11cc23786890f72 0x129c356833f0dd2 0x175429184e68323 0x1bbc3dc8aa70b56)))) (q (q (q (w 0xcfc25381910aae 0x1af437486ad0dc2 0x101420d83830236 0x1b0c069845d08be) (w 0x7b410b846308d2 0x46e02482f70406 0x196c33384930cdd 0x1b7424986ea8323)) (q (w 0x1f0419741ed8cfe 0x2ac0bc80f88407 0x11a422e86c2842f 0x34c030423788c6) (w 0x1c0c4ba4061816a 0xbde05a80d31676 0xcd21cac179029d 0x2c321e3c1f1050a))) (q (q (w 0x5cc35943d982e6 0x13160b986b88927 0x229a08dc11b0d9d 0x78424845438512) (w 0x57c05a81e18992 0xc7405a870e8b37 0xe4a2d5c15f14be 0xe4e213837d0876)) (q (w 0x19dc23484a90991 0x82433d44a98d6a 0x2604264846908e6 0x128a104c0490952) (w 0x23a426485e3070a 0x11a447380c70182 0x128e35c86bf0d6a 0x15ec20783dd0c21))))) (q (q (q (q (w 0x279c1a3848f0b9e 0x2064207c6d916aa 0x1b6436a84d1094e 0x11bc239848f8da6) (w 0x128c254c7db08d2 0x12401e8313056a 0x129c5aa44a38816 0x21b419b87db08d2)) (q (w 0x82620582090946 0x15e428380990c21 0x12b42c985b10af6 0x134426483d711fe) (w 0x1b7418982b50dbe 0x1b8c2a786d108d2 0x12420582090d6e 0xbac34242098236))) (q (q (w 0x118c23b810d0322 0x27244c084c90b36 0x1a020c8c68903da 0x196c33f868505d6) (w 0x166c2318477021a 0x46c2a789810992 0x12fc33041ed8412 0xa440698b3685d7)) (q (w 0x81a251c46309a2 0x128c25284cb0b26 0x128e239846f0aba 0x11041aa843d02ad) (w 0x117445189f9084e 0x17c06981790f22 0x1106003866f02af 0x110425181570df9)))) (q (q (q (w 0x46c3ed846308ee 0x55e0f68209000e 0x55c0f6c5530235 0x82623b82ea82af) (w 0x55a175c0370105 0x1b14205811b0a9e 0x19f44c08ae282af 0x1b54268840e8883)) (q (w 0x11a423784730da6 0x103e4c084c90996 0x1f6a251c5f10011 0x12415a84a90412) (w 0x12a62048996894b 0x55c25183130949 0x129c10384ca894b 0x11a4237847313ce))) (q (q (w 0x157425285210fb6 0x81e0ab84a30236 0x1ad21e3c3c70011 0x11a42378473091e) (w 0xc4c02482b50fb6 0x123e0ab8207078e 0x1ae435f89ad0d75 0xd9c19b8202894b)) (q (w 0x118c22f8383094a 0x35444d818d0fb6 0x123c00482a505a2 0x55c0248207078e) (w 0xcd40f883a8840f 0x164455342a5850e 0xa9422280090d1a 0x81c143832f066e)))))))) (q (q (q (q (q (q (q (w 0x141c1c6420782ae 0x1edc47f85b105ce 0x1b4423483a98b26 0x55c36e868b0946) (w 0x81c37180490d6e 0x15ec2838610891f 0x164c47f84ad0b62 0xc4c15a84c907ae)) (q (w 0x22e36e84d10116 0x25d43688ab50521 0x1344045846308d2 0x1b8c24783c70dbe) (w 0x1adc0ab80090dba 0x199a045c2070092 0x244406583370866 0x1adc004808b054a))) (q (q (w 0x22e0248157040e 0x2492065c4690fb5 0x81e17b81578726 0x241c1b48ae106d5) (w 0x1ee41dd86250c46 0x4640f0429191fe 0x1b0c3ed84a705ee 0xa9604586a30196)) (q (w 0xa2614486550b1d 0x18fa065c0cb0d85 0x23fc2d885d1040a 0x12b42c9833f10e2) (w 0xe4e26684c907b6 0x23fc4628473155d 0xeee19f83a910e2 0x11cc25782e70e79)))) (q (q (q (w 0xd9c2e8820508de 0x21c41c988ff118a 0x12435b8593067e 0xa9435386e30dba) (w 0x18b442a43938116 0x23fc1208907071a 0x13342648871095a 0x15d435383c788d2)) (q (w 0x1cf41cb84ea87af 0xfdc042448f8c7e 0x1c4400440858476 0x10cc1688667010a) (w 0x1334438898106ce 0xf5c344833f0992 0x1a9c35b86c308d2 0x2324111848e810b))) (q (q (w 0x12b41b3823d0482 0xf6c19f887111fe 0x1adc15a84c9099a 0xf5e36e85750092) (w 0x241c2d68a590ba5 0xcfc43888ff06ce 0x1a241eb848f88e6 0xf5e02486a70d6e)) (q (w 0x22c15283930aa6 0x1c4a2408b8236 0x12843d242a580b6 0x1f7c26485790cee) (w 0x1afc35c86bb09a2 0x22c08d854f0092 0xe4e02486bf0b26 0x153c35c88990d75))))) (q (q (q (q (w 0x1984069845d080a 0x118c23484770d6a 0x12435f85930726 0xea436c43938236) (w 0xe32252c4510da6 0x13344c185b1073e 0xd9c17183690482 0x2402d8331066e)) (q (w 0x128424d849d0e5a 0x22c0f686890992 0xa94198438d8726 0x153c1c642038406) (w 0x2abc1b442a58236 0x279c47f83370ba6 0x80e23984690406 0x62c1ef826105d5))) (q (q (w 0x128426583f70bb2 0x9ec24f849d080a 0x16c026805304ce 0x46c198832f03d2) (w 0x15f436642618116 0x101402d833504ce 0x174c250849b093a 0x98419b83670b5a)) (q (w 0x22c34482030946 0x46c2a982a50726 0x98620e80088407 0x1aec22783c90d86) (w 0x10142bc84d109c2 0x16c4250849b093a 0x1afc10485930992 0x2d449a42098d72)))) (q (q (q (w 0xa962028689094a 0xba421985cb0b69 0xeec33742eb8992 0x34c175865f0cd2) (w 0x82400382a5126a 0x12410186890116 0x21c447f8aae854b 0xf1c35742eb8d52)) (q (w 0x113c1cb82eb0752 0x98426684c90d86 0x128424d8405054a 0x824344848b0992) (w 0x98604580490406 0x1aa435788990d55 0xa961b085d3067e 0x15e426883bb0d55))) (q (q (w 0xe4e24786ae871b 0xa941c9838d05d5 0x2cea152c47306c2 0x128406988c5067e) (w 0xa94202849b046e 0xbae23486c30726 0x1b0c1958b2d093d 0xbaa1b0c46308d2)) (q (w 0x82434482610a9e 0x12408d808b0406 0x82605487fe8407 0x80e08d85530405) (w 0x1a8a130c40b0011 0x1b0c24586b3078e 0x106c13081ed0d12 0x15d4024849b0842)))))) (q (q (q (q (q (w 0x294a0f6c08b0406 0x98419784211042 0x12cc3e94261850e 0x11741b0806109b2) (w 0x118c23486c30836 0x22c10182610992 0x1172030c1ed0942 0x118c2348af10bda)) (q (w 0x48c4c086890992 0x47c59e408b820a 0x103c36c41ed8012 0x11a439d86b50da2) (w 0x12415a84a303da 0x1b8a0f6c31300c2 0x10a40c886b70882 0x7b400381230116))) (q (q (w 0x1b0a045c0610092 0x646234823705ee 0x1adc36e83a90dc5 0x29c10341ed8fb6) (w 0x7b423481910d86 0x184024808b0d12 0x22045c11b0aa6 0x12c433b41918256)) (q (w 0xc7c0ed85a483db 0x19d426481ed067e 0x41409281ed901e 0x2409081ec8407) (w 0x7b657981050406 0x1a8435d87570ced 0x8dc202880f054a 0x49402481050bda)))) (q (q (q (w 0x11a4361832b0012 0x22c57981ed08c6 0x22e030811b0092 0x9da0f6c4690991) (w 0x153c045420783f6 0x15c537408b8236 0x1ecc3e680a70012 0x13640458061050e)) (q (w 0x1240658084846f 0xf5a042c2370116 0x32e11b808b0fb6 0x41417b84a703c1) (w 0x22c1eb808500c2 0x46c2a980cb046e 0x2140c88060810b 0x11a410180088197))) (q (q (w 0x18404280cb0d86 0x163a065c11b0092 0x7e20c8c0a5014e 0x106c3d98009024a) (w 0x136404281910196 0x16aa030c0610116 0x153c08d4085867e 0x110c3f6406180c2)) (q (w 0x12424980608117 0x32e06a878280c3 0x117a0f0c9f1142d 0x152426d41f9805a) (w 0x1438d420383d6 0x9860f78334846f 0x9de003812b1289 0x249a152c3c50931))))) (q (q (q (q (w 0x4ac24e42eb81aa 0x1ebc41a42f7878a 0x1ef2195c4dd0012 0xd2c3bc42a5854a) (w 0xe36499870886c3 0x170c3d5830f0b15 0x7640e98794861f 0xe7e4ad83708727)) (q (w 0x1b7a1d4c76d0d21 0x8c22f406d80da 0x5cc35d4027804e 0xf1623187dc8777) (w 0x62c01b825d0111 0x5c43318b591506 0xfac25c83c502ce 0xf1622184b707e6))) (q (q (w 0x12da098c1311061 0x263a1ebc37b06fa 0x46409843df84be 0xf32205c33f0942) (w 0x1b12207c7ed080a 0x192a205c6b30816 0xcdc5ae4421866e 0x12e425081190262)) (q (w 0x12141db41318816 0xfac131817d0ae6 0x1e9c25b83f307e2 0x4c4362442989b2) (w 0x110628c889e8263 0x2694247c5590d11 0x10142c484cf09b2 0x1b242e78591079a)))) (q (q (q (w 0x1b1409884a1160e 0xf5c250840e8263 0x2d32098c1310aaa 0x1b121e6c66302e2) (w 0x28431941318262 0x16fc2788588881f 0xc243c5898e8933 0x129659784c88947)) (q (w 0x132225fc251131d 0xf1409844cf82e2 0x133c33141318816 0x62c183827e878b) (w 0x9fe0bd8a830e7e 0x15ca205c38f0e31 0x13220e5c51f0396 0x9744c744cf87b2))) (q (q (w 0x1f3414387f689bb 0x1e740fc844489c3 0x147e086816883f3 0x152633886870d3e) (w 0x25a22c4c8430cf1 0x29544c845a58506 0x172e43588ea8b5b 0x1a8a252cb370949)) (q (w 0x169419745cd8262 0x1c7c32c45a58662 0x240c08984128beb 0x11cc1a3859b0522) (w 0x132452f877108de 0x1b3c3648b090d26 0xa4634485750896 0x104e0d580d70f39))))))) (q (q (q (q (q (q (w 0x2854458805714d5 0x186e0b986a08c23 0x1aca319c1c90eb5 0x136427082918522) (w 0x12842a986a30926 0x154426c87a70262 0x2a7c00982788c7b 0x148c29284ed12a2)) (q (w 0x24043f684050f72 0x132c231839d11a2 0x28d410e859b0992 0x1acc36486c70d26) (w 0x87634485a90aea 0x148e349881d0cc5 0xf5c09884a10439 0x1e9c31e84b707a6))) (q (q (w 0x124c2a9855109b2 0x14964168804843b 0x7e406b8ac30c21 0xa1c3d985250882) (w 0x154c2e68917043a 0x154426c84b90c7a 0x98c0e5421d8d8a 0xf5c25b83eb07e2)) (q (w 0xd442a884d90f4e 0x72e25c821d0b9a 0x12e40e585510851 0x208430841cb843a) (w 0x172a10ec4130f9a 0xa42214c86b14d6 0x156425082918926 0x62c0e186328b97)))) (q (q (q (w 0x51c195887f0f42 0x13e40a1835306aa 0x172c209861109ee 0x12e40e586a30ab2) (w 0x87414841c38262 0x128435185590386 0x2d4a0e1c4b90262 0xa46214821d866e)) (q (w 0xc34195c0370205 0x1b24583852a8853 0x172e082849089ef 0xcb419881230e3d) (w 0x171418689908c67 0x17cc0fb87490b06 0x160e22e88b30316 0x160c0f4871f01d5))) (q (q (w 0x13c43f886110c66 0x12e42ac86a308b6 0x24f2075c1c30262 0x1b2c349866302ee) (w 0x160e34484f18d66 0x202319c4810c22 0x104c2c1463d827a 0x3ac2c1c4810c66)) (q (w 0x12e40e185590d46 0xcba075c1310396 0x2194013801d0c7a 0x13c624084f08c67) (w 0x29d420986890c66 0x161c25b83eb07e6 0x1a8c075841f087a 0x72c25c81c30ab2))))) (q (q (q (q (w 0x1c32c40eb8262 0x7122d6c9910b5a 0xcd41f5805380a6 0x10f42c38009096e) (w 0x4c435185ad083e 0x69416446338852 0x18cc325c287145e 0x50c27881310d46)) (q (w 0x1a240a3814b029a 0xd541a9818b0c96 0x72c25c86a301d6 0x18ce2ac81c30262) (w 0x1fc442486fb0389 0x18cc00186590b0e 0x50c0a68355028e 0x72c09886a301d6))) (q (q (w 0x1842075c5590972 0x1614187414d8826 0x2394187c991038b 0xcc438f81e90316) (w 0x245c39d8911065e 0x71419746338d46 0x9c068801d0c7a 0xfac31987f110ca)) (q (w 0x1a8c0a686a307e6 0xcd4214830e803b 0x17d40c58053000e 0x62a029c355122e) (w 0xd5448b80531142 0x23ec28a84fc80a7 0x14c00183910316 0x50c0a58355028e)))) (q (q (q (w 0x245c1f983eb003a 0x1cec2fa401d8d46 0xa1c29287b280a7 0x7410e8582829b) (w 0x3ac3d384b70d46 0x4c425081c30ab2 0x7636281cb0972 0x3ae183825d09e9)) (q (w 0x3ac24441c38b5a 0xcbc2c381c30886 0x65448240eb86a2 0x13543208491153e) (w 0x1f4c202869309ee 0x15d425080eb0f4e 0x99c19881d109be 0x1844344873b065e))) (q (q (w 0xcc40f4818b06a2 0x1cec197828300a6 0xf5c2ac86a306a2 0x12e400e81310396) (w 0x110c068848880a7 0x172a075c7f108c2 0xe4407584050942 0x5ec18841c387ae)) (q (w 0x614105837315a2 0xcc419781f70506 0x104c00183510386 0x12e42ac81310d46) (w 0x14e3628053003a 0xd440be88f7073d 0x7402986a30387 0x1b1a00ec4b90262)))))) (q (q (q (q (q (w 0x1b3c58386cb1336 0x1e440340538d66 0x128414884a502f2 0x4c425c81cb0d46) (w 0x1e9c25b83f307d6 0x1a220e2c01d09b2 0x72c00e81c500a6 0x71618384f480a7)) (q (w 0x169414185f9079a 0xd442488105065e 0x28d454f86928417 0xcc419781d104ce) (w 0x13843448491020a 0x1a8c02983510416 0x101425c81310942 0x7426c87a70fa6))) (q (q (w 0x124c26440538d8a 0x1b2c36387d111a2 0x16143c4420b960e 0x1284105421d8fda) (w 0xf4c02985a90aea 0x7426c87a7096e 0x4c435181c30396 0x155c00ec0530972)) (q (w 0x22e21e808a80a7 0xaea098c54f0039 0x1fca0e1c2bd0d2a 0x4ec0e1865d053a) (w 0x1a441d487768387 0x17a20e1c1c30d72 0xcbc19a83530a6a 0x101429a87d28397)))) (q (q (q (w 0x4140a18491065a 0xaea105c4a10396 0x51407f4291946a 0xd414882d11382) (w 0x7ac3f5818b149a 0x1fb42c3853903e6 0x158a01ac28304ce 0x255c51d86e9098a)) (q (w 0x2c2423186890576 0x1a2413381c3006a 0x22c349820b0942 0x12dc1f883e70d66) (w 0xf5c2e684b90116 0x14c098801d0aaa 0x8422c80f8806b 0x163407584890e46))) (q (q (w 0x1cec24884050fda 0xcbc082813d0282 0x3ae04583510942 0xdca07fc17d0f35) (w 0x3fc0bd87e31646 0xf5c1a880eb0506 0x173401a801d0aaa 0x50c50a40358972)) (q (w 0x22c27081cb0a6a 0x742aa83d70972 0x111c529408b850e 0x22c01a40eb887a) (w 0x8aa01ac5cd00a6 0x22e51a8053848a 0x164438240ff8d96 0x1fb43c4821d080a))))) (q (q (q (w 0x1ba40cb869c8263 0x128427881308283 0x16043c441318d12 0x153c09841458fda) (w 0x15542e68557006a 0x1aca098c01d07ae 0x128c0c540ff81fe 0xcb419781eb027a)) (q (w 0x153c3c4821d0b42 0x118c1e2413d86a2 0x4c42e689c7027a 0xf5c01a84b90942) (w 0x3fa098c01d0aaa 0x13ec29c40ff83a2 0x7e40a288d701ae 0x28540a187a0827b))) (q (w 0x12e409e814d0a6a 0x155c1f383f107ae 0x4c407584b70a9e 0x173400e80350aaa) (w 0x1d8d8a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,12953509935),(14,133605495619799),(15,14631256091),(19,118761685377159),(20,6899911046515666509959),(36,16644579511),(39,918845935957803149),(41,508942495175229478),(48,1117019163707097209),(53,1080981568514555993),(54,8855491117546331652156),(58,207175479470407686),(66,824194469896388634),(69,8486321991165344604202),(77,8117414157133615882380),(88,74962330121231253120090162),(89,963856092365529116),(92,869295894897729693),(101,8966104026351018393747),(127,8855473088860211470383),(132,224852074258438),(135,2353039319907827473887442137153576),(141,1117024664419754118),(142,282277532887434866873424109578),(150,102265051635847),(151,119859250954395),(156,15287927286549306779912201321480167450),(157,1116992773347090489),(160,8855473083357954695207),(171,73148498570861897797746822),(180,30238516133913),(193,222104838832168),(200,133605830647955),(201,544992186337779753),(217,108807751488354105707528262),(221,8486331036855090684078),(224,2332699959924212464562009437978630),(226,7121285482350571135129),(240,9150679559526753427591),(241,67959114041414731755368597689827967020),(246,66526628208672),(257,8929282590301354418349),(259,282266651374322594358569009170),(260,116010826260627),(263,986403780872634390),(266,1837530776347484185),(267,6789108968389319221384),(283,8929206034601757237383),(300,544998784414605372),(304,842270998598467723),(306,136901614207129),(315,8929210537655118815371),(316,34456525915544701768908806),(318,828762948898177171),(319,106114617417881),(324,8966153571994233585811),(326,73450582456316567458594962),(338,1053963273782313099),(341,103916131229862),(343,121508719665298),(353,616567288468572639522555617454),(368,292766414929133593),(373,8486488680434569994374),(375,14563901472),(378,945841693990256672),(379,990912328303599755),(386,1121529912375025817),(405,7969822195093433688212),(429,7121294495048122335393),(432,508965587939500061),(444,981870484633419798),(454,73450766923757856256327884),(457,17833685210873310782750726),(458,6936682921528952782988),(465,62129588215840),(467,118211527385238),(468,9150449851754151936057),(471,869297544030822539),(472,15906709713),(473,53198934889711962890010758),(475,8597119583838906024076),(477,128655746220065),(478,58829979664395),(483,299615947213726825630455423008),(487,1053962723422060682),(488,12483526706),(492,12886179873),(495,1121528811319795872),(497,10402136086),(503,53199082463666751589662856),(506,544998784414605341),(511,16174973137),(512,106115221495961),(515,255043154402203381366324805638),(517,968386083560824967),(519,102266997989527),(528,132504104468541),(529,8966135553199758000274),(537,66524816048153),(540,120410617782426),(543,14905478146905801613352),(544,1121528812863414441),(546,73450729886136376067539078),(548,35737349390365),(566,544999332425170969),(573,119311441690777),(577,136903761952921),(578,1121502421899804825),(579,9187577548526832779416),(582,50033617797145),(583,1892398),(585,1572897),(586,98967926169768),(588,75264635376620353927921863),(596,4243233078744281964594),(604,14832844956),(605,1094495120471548054),(607,1121502421832769696),(610,126456722931745),(615,105563586003032),(621,1090000867967975594),(622,136902151053472),(631,106115221528733),(633,869295895233233053),(634,7121285486749087408281),(644,47832447057934),(647,2434168959531839577024731210448940),(655,50031470288921),(657,100065759207472),(659,3948049129371794194446),(664,85772108267608),(665,102816485187731),(673,1094498968963309715),(675,33853944816841031007174696),(676,9150404801464227528795),(678,131957301944492),(689,4464621020978478514208),(696,75264561576132708304052391),(708,10469728338),(717,968324503526703130),(721,136355885498585),(725,6751801097942783492122),(732,12012970013),(740,526983285789401168),(747,213856219643910),(748,66528171671602),(749,216055242899462),(750,218254266155014),(751,213308745809960),(752,222652312666118),(753,224851335921670),(754,224853617901608),(756,1117026313418735794),(757,27202970889757340920266758),(758,10133700634),(759,216057524879400),(760,69521167570066619963170950),(761,103366643605651),(763,3187043),(764,106114953126063),(765,162181455118376),(768,3186987),(771,517976086736068650),(773,3186995),(778,36270136028414079079350296),(779,1121529363625943209),(781,105565598990369),(782,3099395317538511470598),(783,3187015),(784,3219787),(785,222656742391880),(786,224306009833544),(787,3285329),(790,3318099),(794,102265050628118),(796,292766415130460189),(799,36573880323514957748928556),(806,63779258589244),(807,8633923006042299809964),(818,117659959230487),(850,7121285486199667286183),(893,14832836817),(897,50031738748950),(899,828762948898070675),(900,1094495120471548102),(901,544999334170386520),(902,1035947773545725979),(905,463901001410535466),(906,508942495779250208),(907,73148646149317537614151818),(910,481917598943272974),(911,1094477525801844870),(915,106114751733806),(916,544997684231733304),(917,3691192334),(918,1053958323832209555),(919,35738087784480),(920,106115288629401),(921,2176963522319282823190),(922,1085473625417785504),(923,120407060603014),(924,707150362641645626),(925,102814874558598),(926,3099395317540793450536),(927,869290946961080477),(928,1117010367546597430),(929,1121530462063755417),(932,103366643826827),(934,544997684231585830),(935,1035930179346415643),(938,481918149437284378),(940,1116994424628682904),(942,8486484158686758821927),(943,102816753819802),(944,1859759),(945,1918659564040838266886),(946,32340684347767820887670790),(947,481917598876090382),(948,9150639008432972570679),(949,121510196510876),(951,463924642386993199),(952,544971292731113504),(953,990912328639144083),(954,517946946456313882),(956,62129588371516),(957,3099395317539249807366),(958,1094495120404332698),(959,62129588273200),(961,1094495120403939478),(963,8634112159971199967296),(964,9187577558973267247304),(969,106115020226720),(970,17833685210871661313736710),(971,136355885252797),(972,58337054090517623562469515),(974,1094477526070509718),(975,75264634746043277766869014),(976,1094477526070542490),(977,869297544030929050),(979,133605831188693),(980,986394433816969373),(981,136905573990569),(982,118211594494102),(984,47830903504921),(985,1094498968359362743),(986,16643727447),(987,66528171720760),(988,6107578442),(989,517964540790104090),(990,1053963273782313164),(991,62129588420682),(992,842273747645841542),(993,17531416866987303042629638),(997,6107512858),(999,526956894557216800),(1000,62129655570505),(1001,1117026313418997970),(1002,47832447057946),(1003,8966176068551893532811),(1005,6107627552),(1007,5905842205),(1008,100616656593031),(1010,6789122479188201341063),(1011,48384350666807),(1012,9596829718),(1014,1035946675981140168),(1015,544999334170386519),(1016,118761685926023),(1018,109413756493959),(1020,8486331036855090659496),(1021,544997684231815238),(1024,1121529913046130869),(1028,1080992019110232231),(1029,1121529911972389045),(1030,1058466873409683661),(1031,1974318),(1033,986403780672577675),(1034,47832514355250),(1036,6107562016),(1037,869297544366366874),(1039,16174817463),(1041,136354072559709),(1042,133605831123122),(1043,1842020078497939466),(1044,224854490456104),(1045,12953510062),(1046,119861331779735),(1047,1053937981860438159),(1049,257522661627163368079881732167),(1052,106115489857593),(1053,4169455099202062680104),(1054,98414076256354),(1055,1085473625619144864),(1058,103366642786331),(1061,35738154893337),(1062,66528171884636),(1064,63779258589276),(1065,555359932617598955522029436165287292518406),(1067,869298643475431581),(1068,132504104665248),(1070,1099011915244781735),(1072,8966104026352293486731),(1073,1058466873409495179),(1075,1089975025887764626),(1076,8929066404872709161106),(1079,98416693051451),(1080,35738087718944),(1081,544986136809275424),(1082,1058452027854921882),(1083,7584153677),(1084,134704335314994),(1087,1094477526137757862),(1088,121510733349021),(1089,32038452888361113923944458),(1093,136903762043084),(1095,1121523865061171353),(1098,8929070911221921120426),(1099,17531343052985563827470346),(1104,1121523315305275561),(1106,8966176069101918019757),(1110,986403230916870298),(1111,1121530462130856089),(1112,1094478076094898330),(1114,6494033124652764741768),(1117,819738705199775883),(1119,1121523865060548665),(1121,986399382491603098),(1122,66528171753532),(1123,1842034374364004401),(1124,282268465021333457680875208744),(1126,36272091640008665385730100),(1127,1094502817254269082),(1128,36271980932527024283156552),(1129,297140067983800882908891848776),(1130,8966176086144348250251),(1132,1121529913046376658),(1134,1094495119531794579),(1135,1094477525197996179),(1137,1089990971155439762),(1138,1121523315305160857),(1139,517963990832963606),(1143,1121523315305357481),(1144,134706416558269),(1145,1103514964042612871),(1147,106115422855328),(1148,4464639049123836264488),(1150,224854087524358),(1151,66524815990816),(1153,1747432393037717551),(1154,222657211752454),(1155,1819489987075645487),(1156,102816485294234),(1159,869298094323531929),(1161,869295895300276381),(1162,106115557032093),(1163,1121529913046163637),(1168,63778855551021),(1170,1035946125889290374),(1172,1094498968963571890),(1173,1094498968963571893),(1174,18438037404183536125165574),(1175,8929066404873044705419),(1176,73147133372170714242826386),(1179,31131758528153741401669642),(1180,164380478373928),(1181,517946396499173414),(1184,128107534688406),(1185,66528171851832),(1189,32439284441130),(1190,522480785875066930),(1191,14630453280),(1192,463901001343385614),(1193,48384350765111),(1194,7674768869354546372744),(1196,119856968712225),(1198,12483526683),(1199,10469703712),(1201,105560699969583),(1202,35738087735338),(1203,17531121683048928624328710),(1205,1117026313418776754),(1206,102816753819818),(1207,995415378779332754),(1208,134156727500975),(1212,72544257076032714057302186),(1214,8966153565944704819334),(1215,968374537145409671),(1216,14631010397),(1217,16241336437),(1219,1974499),(1220,8486321992267675230262),(1221,869297544769216672),(1222,6789163015433339715732),(1225,792729753094504583),(1226,96218677321863),(1230,7969898769480768733332),(1233,62129588469840),(1235,1049453073729175692),(1238,517972787932479526),(1240,136349643120727),(1241,136353804386393),(1244,14362542169),(1245,1049465171511795922),(1247,106115221545120),(1249,1044952773643403353),(1250,115459191160925),(1251,1121502422637977753),(1253,73146875099735434166681735),(1254,120406858768467),(1255,517972787999858726),(1256,869298094457921712),(1260,101167351849095),(1261,75264635363083714307678375),(1262,62129588420650),(1265,9150639029324163661929),(1271,968375087236792473),(1276,842273747646120104),(1277,869297544769167533),(1278,134706416476340),(1283,1099011914909573335),(1284,1094495120471548039),(1286,1058466323049701515),(1287,6899906535768945041562),(1288,869297544702091441),(1290,1094478076094898346),(1291,1094477526137757831),(1294,1103498469489172659),(1297,8523238036351483216022),(1298,968375087236694151),(1299,9187582063672540201140),(1300,1121529363692978356),(1302,517946396499173398),(1304,1094495120404078731),(1306,126456051392551),(1307,8633913996085943459883),(1308,837755298705260571),(1310,47832514355238),(1311,151044402599570505968350543878),(1312,869298093987987513),(1313,508942496047685664),(1314,265742617134940179),(1315,1819518574713471015),(1316,1121502422369714342),(1317,968358042658816138),(1318,118207768879242),(1320,508965588342104111),(1323,124806113878154),(1324,27179851848),(1325,297140974715081600574473838641),(1326,4362534960),(1328,27381178440),(1330,222109000056931),(1332,10847144907794660253719),(1334,6936696433977169445003),(1337,4464621032524961185832),(1339,213858971246598),(1340,1121530463808970936),(1341,2213875032562933694490),(1342,134697758580796),(1345,106115020071065),(1346,106115489980573),(1348,792729753094307879),(1349,101708516966422),(1350,1121529912375124149),(1351,213858702778378),(1353,34155253821948813988233265),(1355,508942495980576800),(1356,108807751488354105707266086),(1357,544965794837422121),(1358,265742617940451370),(1361,2176950012070290743302),(1362,1010195344037820853437998628902),(1364,481918149437308975),(1365,3911169165217732329512),(1366,222654258888719),(1368,16174710961),(1369,101709188136992),(1371,517972787932512298),(1372,123314861323729655803740198),(1373,297139463151911136130586968102),(1374,2398310943704054120463),(1376,9150404801458388541468),(1378,7084391996402779259034),(1379,10469515325),(1380,842267148361449518),(1382,1278045),(1383,14905383578460452413472),(1385,63228026216477),(1386,1103503417291497651),(1387,105557143191584),(1388,105564995026976),(1389,47834124779545),(1390,50033618018336),(1391,463901001410535438),(1395,1121528813870317752),(1396,981902378725490711),(1397,160949132097950102775195287562),(1399,8117414164280642871450),(1401,120409073868934),(1402,418874352126631976),(1404,837769592356388891),(1405,1080899648656629792),(1406,1080959572443095072),(1408,4464621008333423632416),(1409,75263602219316446341030067),(1410,1094478076094881946),(1411,16108044397),(1412,136351656190009),(1415,4243233079294842822703),(1416,1277985),(1418,106114953126056),(1419,517972784979566639),(1420,1094498966950027442),(1423,12214525975),(1424,8855491099955487432747),(1431,12886147105),(1433,10470228001),(1436,1117012566838542363),(1441,136902151053469),(1442,106115221553309),(1446,136349643145248),(1447,1117012564825538592),(1449,131957099561020),(1452,12953428125),(1454,132504104698013),(1457,8965959893569615552647),(1466,1117026313419038930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569789,get4 s2569789 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569789 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd645880571429 0x289a02bc9830d9d 0x1aa2075ca790a26 0x28e2098c67f068a) (w 0x2a6209ec15f0e06 0x8c11b4143831a 0x11c423a86248047 0x132c1f08568828b)) (q (w 0xaa44fe414d87f2 0x1de20e1c2cb08ba 0x250428e41cb8942 0x82e0938a0e83f3) (w 0x87621680970c39 0x187211bc1b10455 0x24b2148c437011a 0x23c02280150362))) (q (q (w 0x58c0b0822f045a 0x561b583690536 0x2dc070808d02bd 0x70e0e185c4811b) (w 0x70c1d588090599 0x70e24082ff08be 0x40a14ec469098d 0x222154c1510df6)) (q (w 0x136a07dc0fb0df6 0x3cc044430f87da 0x239c35b40f382a2 0xa1404f833482a3) (w 0x4a405183ce813f 0x72e19b81ca8623 0x108c1ae81470939 0xd16458828709b2)))) (q (q (q (w 0x22521a9c59308d9 0x16c13b439f92da 0x4ec1d441f783ee 0x7d60fb81f48277) (w 0x4f61bc813d0d4d 0x1ec20fbcb090d65 0x2a0c0c5416f82de 0xd44198437996b2)) (q (w 0xeae11382be8753 0xa3a1e2c8d30995 0xb6c1b340a98152 0x261c58c864e879b) (w 0xf5e14181890a9e 0x18921f6c3d5077d 0x132a1f9c46508ce 0xcfc2ea44138962))) (q (q (w 0x10de0b586388853 0x27420b5c16b02bd 0xb6c350444384aa 0x46435644478d62) (w 0x9c419044598dc2 0x115421584148643 0x10d42ce441588a6 0x10ae19f84290ba2)) (q (w 0xf3a21ac3990711 0x11b600381290e5a 0x22208fc11f029d 0x1dac24f448982fe) (w 0xed45814491893a 0xa1c514851d06fa 0x12a436143b584f6 0x1b1436686c90d8e))))) (q (q (q (q (w 0x12960b886688947 0x59c5978a1106e9 0x1c40e084508953 0x7063ef816302be) (w 0x1b74369848d0cd1 0x1b4423581c0896f 0x2b5424341c18cce 0x109421d85c289c3)) (q (w 0x12a42f6442593fa 0x9ec212849b020a 0x35c2708287050a 0x10ee16287c1019e) (w 0x138626489cd08a1 0x44c3ed85e307e5 0x7060e086e289e3 0x1f6c03583f909e1))) (q (q (w 0x1c40af81c11032 0x1ad20e0cb2f02c6 0x15ac122866115b6 0x13344e1806b09fe) (w 0x1c41fc840680d7 0x1b2c4dc86c50d86 0x128c2a7806b02c6 0x704361406b896e)) (q (w 0x2c05a82870626 0x1ac2a880d7019e 0x10ec06784a90016 0x2d416287c101ae) (w 0x128a035c267050e 0x1ac34485570ab2 0x10ec3e080d704ce 0xc8c1b7406b850e)))) (q (q (q (w 0x1ac41585f90472 0xb1416387c113b2 0xfa4027406b84f6 0x5460a886b4809f) (w 0x36a0e0c3e5061d 0xeda06dc88b0906 0x109417a430f8302 0xd541ec830f01a6)) (q (w 0x118c07582c3064a 0x15b428c818b00ca 0xc2a980db0ade 0xa1c514828500d6) (w 0x87a17ac27b058a 0x1942b782f50a96 0x7a4001828501b6 0xa1c51485190316))) (q (q (w 0x196035827b058a 0x128a10fc123141d 0x2d40af81050936 0xcc410c807e85eb) (w 0x58c0af806f020a 0xbd4069803b0302 0x146428b80b507b2 0x87c12d854f0586)) (q (w 0x1942e189fd15aa 0x62c0f4800304ce 0x9ec0758a290a32 0x1ac1628553050e) (w 0x8e412983b48077 0x7bc16282c70ab2 0x1ac03b803b00d6 0x3a458140658d12)))))) (q (q (q (q (q (w 0x48c02f814f015e 0x59c1b884a907b2 0x204a03bc2c500d6 0x14542ad40eb88ae) (w 0x28a401d80650442 0x96e143827b058a 0x7a405a83e30661 0x1ac13d825b0316)) (q (w 0x269c1da407780ee 0x12c26d83b10aaa 0x7cc198805100b2 0x9ec1438a2900ee) (w 0x16601d82c500d6 0x9da03bc9630d95 0x145410f84b901d6 0xf9c1f884db0ab6))) (q (q (w 0x23c42e185c101b6 0x27f42e140eb8006 0xc17b849b01b6 0xf643f4805c843f) (w 0x22840c5834f0432 0x87c05a83cb0ab6 0x164192832301d6 0x1ac01d80650442)) (q (w 0xdfc143828504f6 0x17616285c3143a 0xed40c2801b06b9 0x19402c805d0aaa) (w 0x176162827b0076 0x260402e8463099d 0xc9419180eb043e 0xec032822100b2)))) (q (q (q (w 0xb14143828500d6 0x6e032801b04f6 0x1763658a430d65 0x2242ad81c10805) (w 0x71c02e816700be 0x28a428d8515039a 0x9ec00d8351141e 0x1641918325066e)) (q (w 0x1ac01d80650442 0x1b1200dc287058a 0x1464514403b894e 0x288c2b8405985fa) (w 0x62c17e8059059a 0x16600d827b050e 0x62a02ec5f30011 0x276a032c1bd0ebe))) (q (q (w 0x1b242dc8a4914fa 0xdbc33c83370aae 0x12417c824d0172 0x110a035c6cb0d46) (w 0x67c4ed818b0562 0x2e6035804905f2 0xdd41b782ab06b5 0xbe403580b904aa)) (q (w 0x1ae40f882b0092 0xb240cf86a50315 0xbe441589fb00b2 0xb32024c06b0092) (w 0x138436140598036 0xffc2b9406b95e6 0x209450a8211092a 0x261c2f4858b0b76))))) (q (q (q (q (w 0xa1c0c287f907ae 0x174a05cc5510aa6 0x2e419b8355159a 0xa1c4c3858b0b22) (w 0x115c4e1806a8173 0x146422080b5105a 0xb443678a170596 0x193c19b83670866)) (q (w 0xf5c05c818b0a9e 0xa1c4c387b30aa6 0x124359817701be 0x16c1a2807e80d7) (w 0x4ac3d0882f009a 0x6ec0048423037e 0xbec3f089ef10fe 0x2e40c5806b0cc6))) (q (q (w 0x15444c383d70512 0xa1c024854f0aa6 0xb4015879c809b 0x960128b628057) (w 0x17ca016c33706c9 0x19e202dc09f041a 0x290c344406b82d6 0x1e8410680648173)) (q (w 0x16c52b87b280cb 0x16e003809f0146 0xb2c16780651161 0x13e42224065850e) (w 0xb3c03281910ec2 0x16e143800500b6 0x1acc50a82450059 0x1a2426c85350d96)))) (q (q (q (w 0x134024876109f2 0xa1c16782cb05a2 0x108c24b8978805b 0x86c0f085bd08be) (w 0x1ecc032805b064e 0xab40c581ab0056 0xb3c16581bd0b16 0x22942ad402b850e)) (q (w 0x6f40d5818b0056 0xb2c2c582ad059e 0x1624362402b850e 0x24091812b013f) (w 0x19402d804d0056 0xae01687b3080a 0x69c39d8af3013d 0xb43d984050056))) (q (q (w 0xae14382cf00ca 0x2b14082806b0d65 0x1240c4828706aa 0x21740d6402d816a) (w 0x61c15882ab12e2 0x1ae02d800880cb 0x124035812306b9 0xa1c032802b005a)) (q (w 0x1f5c0f7855a80d7 0x16c03587a10012 0xb441b2406b809a 0x62c12281a510fe) (w 0x156434486cb0d66 0xa1c024806500d6 0x134015802d066e 0x1acc4258662805b))))))) (q (q (q (q (q (q (w 0xb450b80cf05a2 0xb60158049066e 0x1acc331816f0d85 0x41402e80cf01ae) (w 0xac01688b1006a 0x253435f402b8092 0x1332016c6bb0d72 0x164164403588d2)) (q (w 0x1660d182fd009b 0x5fc12e830706d9 0x196178870680bb 0xbaa035c0050be1) (w 0xdec20540a3800a 0x5ae003831081d7 0x1820b7c1710919 0x34c0e140618b52))) (q (q (w 0x5de2408a0881a7 0x24820c2c12b04c1 0x167c24c41878686 0x199c05d8696834b) (w 0x4bc02581588357 0x2b1c359404b8266 0x6b602c818a825f 0x6ee20f828b0b1d)) (q (w 0x9e20dec0510265 0xb0415f81bf852e 0x70e0b986c08383 0x1bda0e3c4470d1d) (w 0x73634e86bd05b6 0x85a0f0c2db0e5d 0x5c4331420d819a 0x12e02581528423)))) (q (q (q (w 0x191210bcb070acd 0xf2443042198c3e 0x9364a98692843f 0xc6c02281fb1105) (w 0xe7409c425b863a 0x47e055811e8273 0x15f2130caf90d2d 0x9de20487bb108a)) (q (w 0x25f213cc83309cd 0x30c522427b800a 0xf541ee85288187 0x6e40d884e8850b) (w 0x1aac26886a88513 0xaae4c4869a8517 0xa42156c1db0e25 0x192428842918742))) (q (q (w 0xb0e30281e48563 0xd82162c34d1609 0x144e542c78962 0xbae13385d88593) (w 0x21c426585610851 0xbd65ba87f085e3 0x43a17cc0cf0011 0x43e17182e70b5e)) (q (w 0x299217dc4050bb1 0x76c38e8713155a 0x2ab44a884d4861f 0x90c2ef81830bee) (w 0x76c528830f047e 0x11e420b87ec861f 0x69422d431186fa 0x10aa0d2c88b0702))))) (q (q (q (q (w 0x1332192c8c70ca6 0x2a8a193c56114e6 0xd445ae42e185c2 0xaf419b88388687) (w 0x3ce0bc80f2868b 0x1f7c209813906cd 0xbfc16541398962 0xd6e1ee88cc82f3)) (q (w 0x231c41487cf0c99 0x69c0d4806086c3 0xd9c18a82bc8353 0x124359436582be) (w 0x12740e5833086ff 0x1efc29583b903a2 0x103c2e341cb8a76 0x43608686668743))) (q (q (w 0xc3a1d8c1db1539 0xec4138826904de 0x12cc445838c861f 0x24a436643b5896a) (w 0xf2e2c786cc876f 0x1b321eac7950635 0x9ec36643d791be 0x1aec12c86bc84f7)) (q (w 0x2cbc39f8b3287bb 0x95424243e982ce 0xfc6102854684ab 0x96a201c9e30ddd) (w 0x101e0da827105a6 0xc8413882290581 0x103e181898a8817 0xf4220fc3031225)))) (q (q (q (w 0x107c34986a304e2 0x1dea1e8c049081e 0x57c2388475029a 0x198c20fc0bb0fbe) (w 0x5fc03986cb0cf2 0x1a4c1e8816702fa 0xf4611d804904c6 0x1b3220dc41b0d99)) (q (w 0x1c7c36642838506 0xa3e2ba828e8847 0x1b32212c575084d 0x10643664417882e) (w 0xa4e2ba82928833 0x1b32143c2870d99 0x1f4c36644278efa 0x10ce40586cc8857))) (q (q (w 0x1b3221dc7a70d99 0x237436644418e12 0xa3614686cc8887 0x1b32222c92b0d99) (w 0x15d44984447922e 0x116e2ba892e88af 0x1b32238c57511e1 0x25c4366447592d6)) (q (w 0x12362f486cc88f3 0x1b3224aca090d99 0x28543664497940e 0x12a62ba88f28933) (w 0x1b32258c5750c2d 0x233c36644b59462 0x12e63c186cc896f 0x1b32267c57509b5)))))) (q (q (q (q (q (w 0x15d42b844db9002 0x2c62ba80b089e3 0x8a27bc5430d99 0x15d40ab40238aea) (w 0x32e06586cc82af 0x1b32101c5750405 0x7436641918322 0x13e62ba8866803b)) (q (w 0x15a1c6c38d0d99 0x15d40fa40578aea 0x13ee2ba871683eb 0xe7a069c57501a5) (w 0x15d444a439f8aea 0x144654686cc89fb 0x1b32289c57513f9 0x15d42d1402b8056))) (q (q (w 0x128e2ba84a28a2b 0x21a2016c5750059 0x15d447145178aea 0x5de0bb86cc8a33) (w 0x1b3202dc05b0d99 0x23643664025804a 0x87e10f86cc8a3b 0x1b320ddc1bb0d99)) (q (w 0x69436642c5858a 0xb262ba82c8834b 0x1b32292c8d50d99 0x15d405444bb8976) (w 0xbd617a86cc8153 0x1b32188c3110d99 0xc1436643b5876a 0x14a620d83ce860b)))) (q (q (q (w 0x1b2429ac4d10a55 0x4cc0aa45398d8e 0x14044e741338136 0x143e28785688a87) (w 0x1a422a5c3fb1525 0x156e35c86bb161e 0x2aea0bac1750fbd 0x29a415d456b8482)) (q (w 0x102c0b2456d857a 0x15be0b6867c8817 0xedc0c880a10971 0x2741474191851a) (w 0xa361978153054e 0xe7e024839f06d9 0x7921eec3dd0d81 0x35c164457183fe))) (q (q (w 0x97442b804a8593 0x13bc040807f07d6 0x48c092805100c6 0x1222028c47b02f6) (w 0xd5c1ac818b04ba 0x18c028814f0552 0x3a407780ed08f6 0xc06c817b01ba)) (q (w 0xdc06c40518092 0x72031c0490006 0x24545364081884a 0xc06c817b00c6) (w 0x1e6439840638092 0x3640bd80630206 0x18e02880490006 0x39c277805d0315))))) (q (q (q (q (w 0xc06c8063015a 0x7c0b240e98092 0x5ec03f806f06a2 0x1fc02a849d04ba) (w 0x24540a5814904ba 0x2d403180e501d2 0x12400180d902f6 0x4fc398832a80ab)) (q (w 0x18e0bd8359122a 0x154031805d06f1 0x12400180d900a2 0x156183873480a3) (w 0xda2031c0511495 0x19343bc836714b6 0x38414880e281cb 0xa402640e187b6))) (q (q (w 0x54a074c18905e6 0x21c2076c8810242 0x3be19f872f080e 0x1ef2090c0e90359) (w 0x124349414b897a 0x626127899282a7 0x7cc0f580290011 0x6b610e84508053)) (q (w 0xb0451e803f037d 0x1c520dfc7d50a12 0x93e1af86cb03ee 0xdac0398227037d) (w 0x1e7a148c0c902c6 0x16c2154c0c50336 0xcae28384e70732 0x9521acc0350d9d)))) (q (q (q (w 0x5cc35e425582fe 0xfae0b6868286f3 0xda41b381b51191 0x291c0cd85e0880f) (w 0x109606488150582 0x12263b38abd0455 0xb6616c80bb1459 0xc6a273c4d10ddd)) (q (w 0x2acc1654507866e 0x15ce066845c8597 0x1a743448141057d 0x14600380508283) (w 0x115a040c08112dd 0x1cc2f144578092 0x160618b822c8aeb 0xb022c1c16106d2))) (q (q (w 0x106c24d458584e6 0x16260dd81908b0f 0xb6c2da85770579 0xd2417385de8aef) (w 0x162e47f836906d6 0x163618d80450639 0x38c046800d0bd5 0x45c070408d807e)) (q (w 0x1cac26484cd001a 0x2ec0b880e302be 0x1b3c16f8662801b 0xc34241810281c3) (w 0xd2c09c836881c7 0x2de05b85e08207 0x4e613883450ee9 0xb7e12e830906d9)))))))) (q (q (q (q (q (q (q (w 0xd16024875909dd 0xd2e0e981d90ec5 0xe4e18e8393063d 0x12ae46284ab0cf1) (w 0x1d222c7caad0305 0xd5c02f814f054e 0xd5e2ed8628854f 0x131a2cfc40b0d45)) (q (w 0xfdc1f288ad0076 0x3cc231847f08f6 0x4fc08082af0292 0xc1c106806301f2) (w 0x84412e805d006e 0xe9c1c040f382ce 0x39c03f808700d2 0xdb402580af01e2))) (q (q (w 0x56407a802680ff 0x2452013c0670012 0x3cc0c540e781e6 0x59c073836d0602) (w 0x220401340f98422 0x2401880eb116a 0x3c41d3808881d7 0x4940aa814f1102)) (q (w 0x3e403380eb00a2 0x59c073836d0422 0x3b423f899c8113 0x39c04480cd0156) (w 0x1172044c1670422 0xe5407d80a701ee 0x2ac0c580670266 0x202053c007019a)))) (q (q (q (w 0x2ae025845d087a 0x11ec07b86fb12a9 0x62a025c04b0156 0x20403f81bd15de) (w 0x12c05780f508ba 0x18c1b68301014e 0x8441b68301014e 0x245404480f302ce)) (q (w 0x8c45a404b81e6 0xe7c0f480090062 0x74013402386a2 0x8c0048031116a) (w 0x3ac1a883af09ea 0x62c03383af023e 0x12c27a83510602 0x8e07981670422))) (q (q (w 0xa9a013c0d10fc9 0x2b401380090246 0x3cc0b38b150602 0x62a018c2110046) (w 0x95c07980310a66 0x145400e40318046 0x26c0a780a50566 0xe403e848101da)) (q (w 0x2b4066820d01fa 0xa4c28a82b28073 0x5642408125003a 0x14402f80fd029e) (w 0x2b401380390012 0xc40c580490602 0x95c07981670422 0x8c12b88570046))))) (q (q (q (q (w 0x760b6867901e6 0x8e54d8aab0af5 0x124a013c4d90855 0x1eb41c0401d803a) (w 0x1dd41b18a2c8063 0x12e11c86888073 0x1752028c2450029 0x159c0c184c30402)) (q (w 0x21dc47c86230aca 0x172414e405f8b32 0xb542d8805f07f6 0x17e23485b705ba) (w 0x16ca031c3070801 0x954344406785ba 0x114c1cb84cc80fb 0x1fe2578a6107e6))) (q (q (w 0x206183825106d9 0x22600880131359 0x11e02280470a5d 0x8da04dc2710581) (w 0x79c34440a5836a 0x2ae47386e4814f 0x1142056c5570d11 0xf6c0d640af8aee)) (q (w 0x13241cb8013007e 0x1334229815f02c6 0x34620c851c819b 0x1b12073c01300e9) (w 0x17842ff40eb91ce 0x2bc05540ed833a 0x32404d40ab82a2 0x1b3c02b87ee8137)))) (q (q (q (w 0x2be36186cb0d8e 0x241a078c3fb0999 0x2a5c07740f38bc2 0x3d63ea869281df) (w 0x17a07bc33f01c9 0x7b4367405f8a02 0x1a8c0f086ce81f3 0x33207dc6930d66)) (q (w 0x3f63618b1f0f6a 0x190a08fc5fb0ad9 0x49626b81238bc6 0x4ce35881c70f6d) (w 0xcec19c8249023d 0x29ec21b411f879a 0x161a09fc10b067a 0x13240af84a1020a))) (q (q (w 0x10a41ad85d28293 0x17920a7c33f0996 0x12bc03f88cd030e 0x13842338465029e) (w 0xd9408282d705a6 0x220a7c0c902be 0x156457e4151854a 0x5cc0aac5510d46)) (q (w 0x6b625c86c282b3 0x6f60af810509c1 0x240a0acc1590d65 0x74411c41c794ee) (w 0x2a2434441e78d12 0x83616480608403 0x1dc416d8b01023d 0x47e374869904e2)))))) (q (q (q (q (q (w 0x174417384af07e1 0x1cbc43888ff0ba6 0x1b3c02b8211867e 0x8de351855d0a42) (w 0x11bc239810f0b65 0x1aa428085930e16 0x1b0a11cc6b10d5a 0x1744106856106b2)) (q (w 0x1b2c4388a970d12 0x8e43678593067e 0x43a106c23702b2 0x12b40e6870b08e6) (w 0xcfc4398367023e 0x8e4367820d0b26 0xff2087c23702b2 0x296442684cb0a7e))) (q (q (w 0x47e306860f0c4e 0x11bc31f82850995 0x4cc2d9834915ea 0xad416d83cd0326) (w 0x15ec04c811f04ea 0x15e42ae88ff0656 0x1aa414582390b26 0x14aa08fc6b10d56)) (q (w 0x1d52099c1d70a82 0x8442a986891546 0xb8c17385d1040a 0x184005887106ce) (w 0x1cf20e6c33f0aba 0x61c15586990656 0x12b416d82e305ce 0x21cc1b38211095e)))) (q (q (q (w 0x164c0e68593067e 0x43c08f855d0d9e 0x1f44530418782b2 0x1bdc3bc83610a76) (w 0x1bba0e6c6ed0de6 0x1344195420d864e 0x83412c86e90e7a 0x174425784ad040a)) (q (w 0x7342c988ff10e6 0xcfc438872f036a 0x43c0ac811f030e 0x75c102852a821f) (w 0x61e11d81e6823f 0x128418a82fb0935 0x4142c9884d0ba2 0x43e08786b2839b))) (q (q (w 0x1820d4c1a90599 0x83625c81e781ae 0xba40d480cf0cc5 0x3240d640cf85a2) (w 0x29ec1b341a9816a 0x1e434441ad8d3e 0x7c04286a280f3 0x129c2cd408581f6)) (q (w 0x175c483858a81f7 0x84647f8071155a 0x2425983c9004d 0x161c06b820d0d0e) (w 0x106c06584b9084e 0x33c3444027820a 0xcfc1b38061078e 0x9c36786c30916))))) (q (q (q (q (w 0x21408781590216 0x24410340278d46 0xc7c0da806185c6 0x21c41b3815f063a) (w 0x9c19f82b50d9e 0x12e2013c10f0d46 0x2b04082821f149a 0x64409f8a7b09b2)) (q (w 0x32e19f83670d26 0x10145308397089d 0x12840ae849b104e 0x1d040f6803509c2) (w 0x41408a86cf03c2 0xd9c09d80cb0d86 0x21401386a3067e 0x57a01ac159021e))) (q (q (w 0x29ec18e831f00c2 0xd9c0da8035035a 0x9c351833f10e2 0x1acc0b986b3021e) (w 0xb5c124836a804f 0x4540888936806b 0x21606a827a80c3 0x22fa065c11901f5)) (q (w 0x268c326872f09fe 0x2b7436140cf867e 0x35636286a30196 0x3d4085c0fb0d85) (w 0x43e36286a30232 0xdec1be847d0719 0x1d9c13680608277 0x153c19f86c91552)))) (q (q (q (w 0x1a8c2c18161047a 0x18636385530d12 0x259418f826d038d 0x1cc19f8871044a) (w 0x1a8c2a9868900c2 0x19240a182cc80c3 0x4fe0b18827016a 0x15fc13383150595)) (q (w 0x58405a8925080a 0x44403a41ad82c6 0x6b4044833f0b56 0xf42ab86c909a2) (w 0x1b1c11082c90012 0x57a01ec0a30d46 0xcec1708183016e 0x1cc03882e50672))) (q (q (w 0x14438a8a430cc6 0x9c01e868901a6 0x18436586a301aa 0x140c1fd83a4807b) (w 0x298401783f3070a 0x21c41788249095e 0x2f453b88fd0bce 0x1b1c0b18161018e)) (q (w 0x78a017c6cb0d46 0x57403a807f0112 0x16ac12381150222 0xbc19f887105e2) (w 0x1b2c35186c70442 0x55401e86c300c2 0x554351806115fa 0xf2c437849a805f))))))) (q (q (q (q (q (q (w 0x35c06d83a0807b 0x106c25c84b70872 0xedc2a784d880c3 0x20a030c08500c2) (w 0x4b401080691562 0x1bc49284610062 0xffc0af8161016a 0x10cc1888061020a)) (q (w 0x12842e940218836 0x136424b803d0b22 0x155c05c40318836 0x84365833f0062) (w 0x2a92010c6a3004e 0x7641128223104e 0x90411e840703b6 0x154c344833f10e2))) (q (q (w 0x1a8c15a85a90aba 0x35401780210d86 0x8601381550d8e 0x3dc54b80ad0d91) (w 0xbc35180210d96 0x1d0a010c0270b52 0x15ec33182d10b22 0x134413882d90e5e)) (q (w 0x153c36486c70d26 0x28d40c3402f8d46 0x21c44b2806f031a 0x1a4c13885090136) (w 0x154401786c30d46 0x1a4a017c021004e 0x152c06740318042 0x12b433182d30902)))) (q (q (q (w 0x3bc17888710e5e 0xc435186cb05b2 0x1d2018c027005e 0x26c57d81110022) (w 0x14243ea803f0d46 0x8401886c30d26 0x6c4076402f805e 0x2a145a189148063)) (q (w 0x1f6c0d5403d827a 0x43a030c4630902 0x32c0d540698092 0x15f42c885c30616) (w 0x124030845d080a 0x7640914061816a 0xec454e857b09a6 0x1a2403fc27100ae))) (q (q (w 0x137c05f80c50ab2 0x1fc0ce40838d46 0xb7400885db0bfa 0xaf4160803f0222) (w 0x9c4041816302be 0x1fe26f86cf0d46 0x118c1c8873712bd 0x106c25c84bb08c2)) (q (w 0x1fc05a80c90d86 0x11a40de408380d2 0x118c259838c810b 0x106c0a485870872) (w 0x4144ae80850d86 0x1fc04186cf02be 0x21e422e407f80d2 0x20e18584810e86))))) (q (q (q (q (w 0x28b408880310581 0x20c331403184e2 0x2d406480bb0d86 0x62a041c6a304e2) (w 0xcdc1b682df07a2 0x8a4277817d0636 0x257416880110062 0x57c51682c1007e)) (q (w 0x1a8c138808302c6 0x12ea051c07f09be 0x2ec36186630902 0x69205bc0b50192) (w 0x2e620d813b041e 0x1444472830b09e5 0x6f431a84631372 0x28c05b80b90d86))) (q (q (w 0x124349806900fe 0x1fe240888e80d3 0x26fa051c71d0d91 0xd2c11640b782ce) (w 0x88c283836c8173 0xa7c2bd40c78476 0x31c38e80b909a6 0x6540c788fd0c86)) (q (w 0x56c08882d10136 0x137c138859f057a 0x12434980c902ce 0x1a8c034801d0d86) (w 0xc0c1f4818a8173 0x32e05b830b0612 0x214a05cc0b9091d 0xc6c08888fd03a6)))) (q (q (q (w 0x9c43ba8aa90b1a 0x56c2c040cf832a 0x59c06380cf0816 0x9c406482bd05a2) (w 0x1a4c00e86c30136 0xc3c36540c78092 0x12434986890d92 0x47a067c5590aaa)) (q (w 0x1824321824b09aa 0x6bc0ca8a7711fa 0x56c05180d38ece 0x10843aa40a38d92) (w 0x137c1af86c90146 0x1a4024869302ce 0x1a24067855d0172 0x1a8c2ac80cf0a9e))) (q (q (w 0x1a7451b89dc80d3 0x28e58b82ab0d36 0x1a4c06381970135 0x2e6024801d0d86) (w 0x1b2403480490145 0x31e23582ec8147 0x214052894b0c32 0xc3c0a08aad09c2)) (q (w 0x1b240ed804906be 0x1f5408881050192 0x1e52067c6890a12 0x54a06dc243047e) (w 0x28c0c886c3019e 0x1a402484d90d12 0x3b618786e8819f 0xafa077c1db12a2)))))) (q (q (q (q (q (w 0xab40cb823b1482 0x1d5419b80ed021f 0x1a4c0b380ef02b6 0x3b634980c90092) (w 0x1240c886c3019e 0x28c364806909b2 0x2b7408540a38d12 0x12405182610d2e)) (q (w 0x3be1878458819f 0xc3c085c0fb0dc1 0x33c07787d50d86 0x28e05186890d92) (w 0x28c00e80ed0d85 0x1b2403480490d12 0x73412a86ec8147 0x33e03486690a76))) (q (q (w 0x15fc2bd842f0821 0x18ec06784d101db 0x32406280bb11fa 0x33e13881110232) (w 0x291c29e81d70a69 0x178401884d10af6 0x58c51682c10022 0x44408a8221019e)) (q (w 0xaa4000401184e2 0x164421784110c6e 0x4cc2bf857b084a 0x4437480b109a2) (w 0x45408c806904e2 0x17e424240118222 0x19a4376817b060a 0xf12018c0690e9e)))) (q (q (q (w 0x14b41dc849d0942 0x109432640cf8a76 0x33c18c831703ae 0x119c0428111022a) (w 0x1b2408280c909c2 0x118c23580310d96 0x1b0c064808509c2 0x136402480110322)) (q (w 0x1a40a980a30d92 0xfb42964011820a 0x298403684cb062e 0x2ce2018c53b0c62) (w 0x58c009803d0e9a 0xc447e80c50336 0x1c3422c853b0fa2 0x1b2408c81150022))) (q (q (w 0x4603481530146 0xc637681f900fd 0xc42c9850d00cd 0xd040bd85df0102) (w 0xcdc36181310cd2 0x18dc07684d10dd2 0x7f40ef85d70002 0x6443ba82710642)) (q (w 0x636180490916 0x1d402180410a59 0x1b24018c1610a76 0x57c06280bf0442) (w 0x31405d80010216 0x57c36180b5017e 0x1b2426c80110faa 0x603481530146))))) (q (q (q (q (w 0x28c252827f0e9d 0x2ada008c0690002 0x109424f81d70772 0x13442bf857b080a) (w 0x1a4c00e86c304e2 0x44408a81050092 0xc6427289dc807b 0x2da033c815147a)) (q (w 0x1a4c361806705a2 0x1672033c049003a 0x194442887790682 0x18b4260846508d2) (w 0x32403384150fce 0x44408c86930d86 0x1b2c024801d007a 0x4400080a30d92))) (q (q (w 0x95402f8b38807b 0x4401e845912b2 0x7405186930d86 0x4608c80490002) (w 0x11d201ec0c90271 0xb4440a82670196 0x1a4c00e86c3016e 0x4401e84d90092)) (q (w 0x7436180490d26 0x1a4051800102ce 0x4603486c68003 0x18201ec5570001) (w 0x3ec362406184e2 0xb02036c6c300cf 0xb543674081946a 0x24ec0e981b50ec6)))) (q (q (q (w 0x134c0cb895115be 0x20c321863b01da 0x454088815d11fa 0x324062848b0a42) (w 0x1a2413880010102 0x20e0248069007a 0x2a6c0c583d10d9d 0xa6c1b685df04ae)) (q (w 0x24ec0bf805d05a2 0x1c419b81d3151e 0x1dd41908a350cc6 0x20405d808302c2) (w 0x1a401e86890092 0x8ec1ba405d84e2 0x6ac168817f15be 0x1d74160893b02ba))) (q (q (w 0x1a2402481190e1a 0x1f2a041c27100d2 0x1bdc372814d0782 0x28c54d834a8147) (w 0x24ec317829b00c2 0x1b0c11482250bba 0xc8405f80c500e2 0x57c0b087d50eea)) (q (w 0x1484138805d0106 0x17601e86890002 0x18618c80db0e25 0x1cc04086c70d96) (w 0x41408a81a902c6 0x203423d86628107 0x106c23184c90942 0x2d405d86c30976))))))))) (q (q (q (q (q (q (q (q (w 0x20e041815f0faa 0x13a459c84ff00fd 0xaec55184d705aa 0xc640e982430c86) (w 0x6ac4a88adf11fa 0x1c340ae80c515d2 0x46402480690eba 0xb04039806080ff)) (q (w 0x11643ae807f02c6 0x12408c81150e1a 0x1f54036406180d2 0x12402e808300c2) (w 0xf434480010a42 0x11cc078405d80d2 0x17602e815280c3 0x1b62ab80b90d11))) (q (q (w 0x254202fc05f0d85 0x4403fc1970e66 0x1a4c36180c902b6 0x17400e803d0d12) (w 0x140417640118092 0x49430c84e90512 0xafc0618269155a 0x1b2c3638a350582)) (q (w 0x1c4039804906be 0x1a2400880c902ca 0x14840b8806d007a 0x7436180690002) (w 0x6024805d0d26 0x1b0c064815b00fd 0x7402f4011803a 0x1762a98000807b)))) (q (q (q (w 0x5740d489510db9 0x184c063405f820a 0x6d436181bd010a 0x64413482bf14ee) (w 0x7c0408a35055a 0x1cc024835f0d8e 0x2c5c08c805f02c6 0x19a00fc06903b6)) (q (w 0x7c3ea86c30322 0x1a426c8049162e 0x1b2402e81530d12 0x1a2200fc0010a9e) (w 0x1a4c364805d162e 0x176000854f0092 0x56c00880d30459 0x1240ed869306be))) (q (q (w 0xcdc08786c680bf 0x154c344805f0eaa 0x59c000855d0d92 0x7436180c900d2) (w 0x17400f80490d26 0x1a4c00886c680bf 0x1a42ab86890092 0xe4a008c01f00be)) (q (w 0xb44144836d066e 0x98c06182bf024a 0x1c402486c7146a 0x3240b3816500e6) (w 0x124349801d0d86 0x14842ab86890022 0x4034805d00be 0xe22000c6a3003e))))) (q (q (q (q (w 0x32406280bf06ae 0x9cc13587648023 0x7e0b182c100e6 0xfc0cb80730381) (w 0x7ec2f082c280bb 0x5744a88adf008a 0x58a02fc0bf018a 0x1ca202ec15f00ba)) (q (w 0x1b1c36780e11362 0x11a44a740698d96 0x15ca036c0f91046 0x164c4a6407f883a) (w 0x1b0a040c6c70d9e 0x67c34440858322 0x2de0f886888147 0x1a2205cc1a70d11))) (q (q (w 0x7bc34440c38342 0x33e11a8688818f 0x1a2203dc22100f5 0x8cc34440d384a6) (w 0x3b6110872c81b7 0x1a22077c45b0d11 0x265434440f18bf2 0x42e23c868881f3)) (q (w 0x1aa087c97f0d11 0x8840fa406b8442 0x466110846c8223 0x193a08fc1850d11) (w 0x62434441238442 0x32e0658688824b 0x1b0a096c4bf0d11 0x40134131803a)))) (q (q (q (w 0x4e600086b2804f 0x124a017c001005e 0x506017813d8002 0x157c363801309d5) (w 0xb4c438832500ea 0x1cbc53d811502c6 0xae415b86cb067e 0x6d4169825b04de)) (q (w 0x148419f872f10e2 0x4e40a080270b52 0x20c06a41498d46 0x50415a81490d46) (w 0x186a041c54f027a 0x40ac40d58002 0x1fa041c0830283 0x45401c407f8902))) (q (q (w 0x20540d884250c2a 0x9c409880c90136 0x15ec2c981330b2e 0x9c4268857f081a) (w 0x35459780df0262 0x401783bb098a 0x139c374402f8106 0xbe0a0802e8073)) (q (w 0x14ec04dc3490a1d 0x1324218859c81bf 0xe8c57a413390a2 0xd1c41486530266) (w 0x1a8401385a901ca 0x1a8401780350002 0x20c35586ad0002 0x290c169809a8267)))))) (q (q (q (q (q (w 0x26e58082450e2a 0x13aa06ac0d50265 0x157c373819b070e 0x12b444183d51076) (w 0xbc4123832501ee 0xb5c169833f10e2 0x53c04240f78e5e 0x45407b86ef08b2)) (q (w 0xad419f872f14f6 0x9c2d480d5005e 0x55404184d90272 0x9bc55640278272) (w 0x252c4a88965120e 0x2a5c3748b2110e2 0x20c013813901aa 0x9e09e813902aa))) (q (q (w 0xbe0ea823d0e25 0xb636085930059 0xd9c1b583470ad5 0x35616b8aba810b) (w 0x1222013c80f004d 0x76c554826f056e 0xb4c19f80270d92 0x4e435180830e5e)) (q (w 0x2b9a013c0010926 0x37a041c2d108c6 0x9c34940df8536 0x4f409c80010042) (w 0x1bb2010c3130003 0x1da44a140278c0e 0x3de34d86f30806 0x1b2c08ac6070d8d)))) (q (q (q (w 0x74409cc6c90267 0x5063d48000827b 0x58c047804712cd 0x7ec025806f02c2) (w 0x85c0c680190476 0x134428085430ff6 0x1b2c09986c70042 0x19e40b686cf0033)) (q (w 0x2b409e86c90282 0xcc4093812e8267 0x3dc09e8259066e 0x4cc36586cf0002) (w 0x2b409e40f7815a 0x3bc05483ce825f 0x3be0008909066a 0x3c34980bf00e9))) (q (q (w 0x19b203ac1150082 0x1d434e80bb00fa 0x3bc082816102be 0x2b436480cb025e) (w 0xa04000407581ee 0x4ce141800081ef 0x209ec34d0001 0x7cc000414983d6)) (q (w 0x2de05b8000829f 0x20a9c4230001 0x4a4000412b8256 0x49e09380008253) (w 0x20aac3290001 0xcb4000415986a2 0x596198800082b7 0x20b8c3330001))))) (q (q (q (q (w 0xcd40004185865e 0x62601081e4830f 0x20c7c02104e9 0x29c0004191850e) (w 0x31e0638000814f 0x20cac34f0001 0x7a4000419b8646 0x67e1aa8000833b)) (q (w 0x20d0c0210e71 0x20fc00041a790c6 0x3b607680008357 0x20d6c4430001) (w 0x1dcc00041af90ea 0x6d61eb80008363 0x20e0c8130001 0x115c00041c7888e))) (q (q (w 0x74e0108966839b 0x20ebc7a30001 0x27e400041d98ebe 0x77e506800083b7) (w 0x225a0f0c9c70001 0x126400041e38042 0x7a6299800083cb 0x208ec0210239)) (q (w 0x1ac00041eb91ee 0x7b617b800080d7 0x20f7c2030001 0x13f400041c5838a) (w 0x5ae0b5800083e3 0x20f9c20b0001 0x206c00041f58752 0x46608c80008407)))) (q (q (q (w 0x2103c5f30001 0x47c000402b8056 0x16602c8000823f 0x2026c04d0001) (w 0x145c000401b8036 0x9601280008417 0x20ddc1bb0001 0xd0c000420d84ee)) (q (w 0x85e1628000841f 0x1f0a10fc5250001 0x72c00042218042 0x88e20780008397) (w 0x2114c9090001 0x2b2400041238246 0x8d614680008467 0x211bc0210ae1))) (q (q (w 0x1f0400040e981d2 0x48609080008473 0x6fa014c0290001 0x8414841bf8042) (w 0x602d80008487 0x17a02dc0210119 0x8402e405f8042 0x17629d85388043)) (q (w 0x2360fd81fd15ad 0x24404982ab0afd 0x2340e941fb817e 0x3c36481150082) (w 0x4140af81fb02c2 0x40c341408d81de 0x414093808d0d7a 0x2b403a812f01de))))))) (q (q (q (q (q (q (w 0x49c26881ca811b 0xde436483d9098a 0x1d60568075011a 0x2361db81550a51) (w 0x1b240e584e50d8d 0x11543658013037e 0x142408283cf080a 0x1b0c34980c90faa)) (q (w 0x2b426c80c7011a 0xbd4004401380ea 0x802046c41b0b12 0x10ec15240ef80de) (w 0x125c20d808d0b4e 0xeb4071408d888a 0x67c0a384410316 0xabc0a5888b0702))) (q (q (w 0x161c21c800301b2 0x106c0b285290972 0x54c177849481b3 0x34406c81270256) (w 0x16241db8445011a 0x4c03a80ad09b2 0x142407782c0811b 0x3c434980e38192)) (q (w 0xcdc56c40ef84ce 0x1a6c0728690822b 0x3bc08a80e30d3a 0x5940c3833704ce) (w 0x1f433240e38b52 0x40c339407d82be 0x49c03e87d50d22 0x71c36180e3020a)))) (q (q (q (w 0x1364009808d01fa 0x1a1a009c075015a 0x1c9c4d88469038a 0x85c202818b049a) (w 0x1f606380a7079e 0x4c403e81270cf1 0x1d400980ad02da 0x19fa03ec0130926)) (q (w 0x5b41f58687007a 0xb6c15e408d8282 0x61c06482670d66 0x2340e183d9024e) (w 0x4c349813100fa 0x146c06181ce80fb 0xee40d688c30012 0x34c01b853b0a5a))) (q (q (w 0x2cbc1bc812704ca 0x31c0c5812d07b2 0x1b240b381d1014e 0x120c080408d838e) (w 0x12840a980dd03da 0x1de4186803701f2 0x6d419b819f0316 0xde40938165030e)) (q (w 0x23406583d9165e 0x74364807d038e 0x136403a801302ce 0x13443634013815a) (w 0x43c20282670afe 0x1406384fb079e 0xbac37940758236 0xf3c03a810f080a))))) (q (q (q (q (w 0x46c00280c709f6 0x1b241fa802680eb 0x1b2c03a81270cf2 0x4c056802b03a2) (w 0x19e416386c8804f 0xcdc09383dd00eb 0x1b2c024815b030e 0xb441b3878680fb)) (q (w 0x79c20282cd0afe 0x59427d83cf066e 0xb2046c0490d9e 0x12c11d86790892) (w 0x99c046812700f2 0xc00280b900fa 0x9c01580490236 0x132001c0ad0026))) (q (q (w 0xeca013c2fd0146 0x36c067849f009e 0x19413e82090302 0x4a40c582f303d2) (w 0x12405381210466 0xb60098003004e 0x484027c0b90249 0x61c08f81290012)) (q (w 0x1960098003005a 0xd9c16884f10099 0x1240b283370d66 0x4ac027823880f3) (w 0x1940ed802d00f2 0x13e0098003004e 0x84c05c80250095 0x136c08f835d0012)))) (q (q (q (w 0x13c0c884f703ca 0xc013802d03e6 0x4c02480ad09b2 0xe00980490926) (w 0x4e36187b50499 0x3aa001c80f0005 0x4c234840915d2 0x19e2009c01d0262)) (q (w 0x2b400c402583ea 0x2b436480130d9e 0x4e001812f0d9e 0xdbc0be8731169d) (w 0x3c4246819b06e6 0x2dc26c80a7042e 0x66c3cb810a8033 0xef41e9861c804f))) (q (q (w 0xe3c36283810d92 0x11bc05a80bf08be 0xb6c2b182bd08c6 0x1a4c36780610016) (w 0x1acc013818504ce 0xbd420284170032 0x1b0c36581bb0466 0x2dc26c801300da)) (q (w 0x71433c40198006 0x1a409840278e4e 0x62a025c693005b 0x124c0538217004e) (w 0x4c00c816d0096 0x62c0318b4c8027 0xc0fa81d71302 0x1aca00cc0130452)))))) (q (q (q (q (q (w 0x1b3c3498019079a 0x660098165066e 0x640b680250925 0x2fc01840138026) (w 0x1a4c364815f018a 0x4c08280ad0d96 0x1b2c01e86c68027 0x4c34980198d9e)) (q (w 0x4432281b28027 0x141413c4025951e 0x7f4150859503c6 0x1b245a985cf09a2) (w 0x2b41fc86c7160e 0x9e08b84a71032 0xc622580fb0d96 0x44c08b80e708a9))) (q (q (w 0x3d420480c90a12 0xe7409c80310d86 0x1a4c4a786c51032 0x2c1c4684031815a) (w 0x2064253839d07f2 0x16a436586c50fb6 0x4c0018031015a 0x4c06584928063)) (q (w 0x1182009c80f0062 0xc60f3845f0a32 0x74419b810502e1 0x57c0828186807b) (w 0x9a00dc0b50036 0x2c1c09c80fb0fa2 0x9e36386c50896 0x99c5a9803d0f75)))) (q (q (q (w 0x1b0c251803b0272 0xc36580270d8a 0x16444574003815a 0x1f6c331857908c6) (w 0x1b0c268816f0812 0xa013c6c70d92 0x4c0248493101e 0xdba001c0130056)) (q (w 0x4e27c828f0546 0x3e0b0800f02bd 0xdba001c48f0005 0x4ac004403d8606) (w 0x13e2a486e48097 0xfbc0378a350461 0x1a65668b4c80cb 0x19e40b6806502fe))) (q (q (w 0xc12e803300cb 0x5240c5814f03a2 0xa3c0a780090406 0x131a019c1d10272) (w 0x21c49283f71366 0x8d40e480a90942 0x7145a28203040e 0x1c03d815902fa)) (q (w 0x5240c5825d000a 0x5b401b806880db 0xc12e800700ca 0x7440a4818b0cf2) (w 0x4e4001803300da 0x11ac086400783a2 0x59c066815f0166 0x2d0c03184dd0cca))))) (q (q (q (q (w 0x118c29840338d86 0xdec2508789006f 0x127c248849d0a26 0x171c28989ba80cb) (w 0xcc4c080370f56 0x2d0c031853700ca 0x1c0a4818b0612 0x332003c1d10272)) (q (w 0x19940fa89b31666 0x28449286c300c6 0x2a41058005030e 0x1c0d781870316) (w 0xc1c0bf898c806f 0x96425586de80cb 0x28403280b1009e 0xcdc08c8267013a))) (q (q (w 0x7c410581870316 0xc01b81f503ae 0x11c42434037800e 0xc2403280330362) (w 0x2a404e80a1124a 0x82c0c3818b000a 0x1b2a002c1af03e2 0xcdc36489c50ef2)) (q (w 0x7d40f8820b01da 0xc0038037000a 0x1e12786b2800b 0x1a4423480c90155) (w 0x582019c6c30d82 0x59201bc16300be 0x24e411b404f83a2 0x13c045406583fe)))) (q (q (q (w 0x13e3598a43066e 0x7a034c6010311 0x140c28281dd0022 0x65c30389ad003f) (w 0x1b635c86bb0ab6 0xaea037c0df0dcd 0x21203cc26b05a6 0xe4377802f01aa)) (q (w 0xc02786ca805f 0x2ab421f404f800a 0x65c4a8822b014a 0x1ec0e8818680f7) (w 0xb04133827304d6 0x32435c8197147a 0xc349813102e6 0x16002804f06f2))) (q (q (w 0x7ec06282410ec9 0x1e40b18adf006e 0x1f62a78004809f 0x7dc03c8aeb0ee1) (w 0xaea042c0710d66 0x60a043c26b05aa 0x75426885e10326 0xdc0fd80c503ba)) (q (w 0x65c043816312a2 0x8ac102858e811b 0x9cc0c987650a6a 0x1cc364808109a2) (w 0xc0cb8087011a 0x7742f18ab88103 0x25440fd80c5036e 0x65c274816315be)))))))) (q (q (q (q (q (q (w 0x1b1c04086ce810f 0x150402187628103 0x254429a852f0112 0x17441f0821c8087) (w 0x2641108299118a 0x66400b89ac8113 0x58c0b080470112 0x1a4a044c32b0af6)) (q (w 0x28f204cc07d0102 0x2a641cd83890372 0x2760cb876f09d2 0xde01b84d1010d) (w 0xa24021c7650085 0xafc1608095052e 0x26b41cd802502be 0x1c436484d1161e))) (q (q (w 0x15740cb803700e6 0x1f436380030b52 0x612012c0050132 0x178c158407d832a) (w 0x8bc00b839b036e 0x1a4a00bc9ad139e 0x21642494025804a 0x59c0cb82bf05a2)) (q (w 0xc09886930192 0x1bb41688352810f 0x1541ef83750cd2 0x13140d5818b04be) (w 0x4c40b38005010e 0x1ec3654005804a 0x65c15d82c1017e 0x10b41ed8622804b)))) (q (q (q (w 0x159c42686410a16 0x8fc2a284d30ad2 0x164c2ec80230af6 0x19a420f867e8047) (w 0xf40bf817d0476 0x1ba401186ed0446 0x2c09e8295004a 0x53c13380f70012)) (q (w 0x4f4114818503a2 0x2e2908003000a 0xc00280ff0451 0x1a42ef400b8016) (w 0x2e00586928047 0x8a2012c6070d91 0x96012805583a2 0x64c13980730085))) (q (q (w 0xe437780b1011a 0x9614a80250dee 0x154374805d0dcd 0xf4456f4025804a) (w 0xe609e803d0476 0xfc08385750289 0x5a40ba814d0e56 0xe437486690cfe)) (q (w 0xf411d817f02fa 0x9609e80250446 0x2c3a01cc39b0021 0x7e0cb89ad003e) (w 0x7f400f80710045 0x1c5416b8053009e 0x7e0cb806d1486 0x16a400f802f0d79))))) (q (q (q (q (w 0x1e14a8197000e 0x290c38a82db00dd 0x1c37486b9048a 0xc0058693004a) (w 0x2e2a78007800a 0xf200fc0bf0b09 0xf2011c13d04c6 0xda435d4025827a)) (q (w 0x13440c4802303fa 0x180c3158649013a 0x7c03985dd0bc6 0x1042d481970aba) (w 0x1b1c002871315be 0x1c00580810006 0x1c407986b28047 0xa5400f803700e6))) (q (q (w 0x8ec01281970aba 0x1404085a90046 0xc363800b000e 0x7641b840078d26) (w 0x1c0b38493027a 0xf4401e4005800a 0xe640084007827a 0x15c367870b0e9a)) (q (w 0x1b1c0cb80070d96 0x153c0b0807102be 0x1a4c0018005020a 0x2e0f5818a800f) (w 0x10d43a6401189ba 0x4402b86cf0e16 0x198c0bf85e30c56 0x2fc36381970d96)))) (q (q (q (w 0x3c00387d50176 0x153c0b0807102be 0x1a4c0018005020a 0xd41a38064800f) (w 0x1ba4521809b0116 0x28fa00fc5210d72 0x1e45218245006a 0x7c0cb86b30d96)) (q (w 0x3c0b080bf00e2 0x1c002810502be 0x1e34980030a9e 0x1b2458780391359) (w 0x1c40af86c7032e 0x14082800702c2 0x1dc2002c6930006 0x1acc3678085044e))) (q (q (w 0xf240a784ce800f 0x7e2aa8004801f 0x94009807d0315 0x7340e8822d0476) (w 0x101404f40138232 0x23bc22e81e10026 0x198c02884810d66 0x2ec36181050d96)) (q (w 0x58c2848161016a 0x4e002801f0006 0x104a008c2230021 0x257c0b48109042a) (w 0x5fc0be86630cf2 0x2c1c04d86b30022 0x137c00980730d96 0x4e00f8003000a)))))) (q (q (q (q (q (w 0xcdc33c817b0469 0x21342e884a1026e 0x15c36786b30cc6 0x58405d8105160e) (w 0x8e001824f02c6 0x4dc33c817d0469 0x9619b84a1020a 0x2fc2f1806114c1)) (q (w 0x1cc038802502be 0x15c2e880070d96 0x8c3678b07109a 0x1544001801f0026) (w 0x1532002c693000a 0x53c00781650436 0x7ba003c1a70256 0x7e42df888b0786))) (q (q (w 0x3a409080d70952 0x1ac003800900b2 0xb4438a40078006 0x35c25481f90b82) (w 0x6a007c05901d2 0x3c0ab8009029e 0x1554359806b000e 0x1b2c00180050092)) (q (w 0xa40d181f2800f 0x28943678ac70062 0x290c168811b0fea 0x124359806b0e2a) (w 0x155400386cb0006 0x3040af4007800a 0x59430181050bba 0x8ac0e881fd0312)))) (q (q (q (w 0x1440c6807100e6 0xb4419b804d0d86 0x148438a8a43048a 0xc02486b30d96) (w 0x1c0578007000a 0x37c52140078aaa 0x1dc007c6c90e2a 0x1402484df0d66)) (q (w 0x4e2d480070006 0x20a442885950c49 0x5341fd828915ea 0x1c54521877f09a2) (w 0x1acc12286c70d92 0xc00280490026 0xb9c57a4013800e 0x1c54521806110a2))) (q (q (w 0x1acc36780570d92 0xc00280130092 0x15e2003c6cb000e 0x154400340138112) (w 0xe6c10c83888037 0x89c4d689cf1532 0x20f200fc4d100e6 0x63449b82cf0b2e)) (q (w 0x2d40478047002e 0x90400f816302c2 0x50a00bc4d1047a 0xa242f7804d0c8e) (w 0xdac1a4834705a2 0x4fa00fc5a906d2 0x2f4023866305fe 0x8e2d4816302c2))))) (q (q (q (q (w 0x14fc1df86210c8d 0x89c29a852f1532 0x9c0118071044a 0x7c12080170896) (w 0xdfc36386c909a2 0x6c2a785a90aba 0x5e00380050006 0x176200fc1890461)) (q (w 0x1cc1088097012a 0x15f2011c16302be 0x842012c0910126 0xdfc002402780e6) (w 0x10b42a3884c8053 0x63c2ec841106ee 0x241c481862d0c16 0x23fc00a823d0482))) (q (q (w 0x24dc300801e805f 0x7e00a823d1206 0x15ec22684e30b61 0xbc118818f0bb2) (w 0x240c08b80450c16 0x23fc0b08015003e 0x4a00ac023004a 0x4e2c9801509a2)) (q (w 0x4c0118025004d 0xa436386cf00ae 0xad400180170036 0x16003855d000a) (w 0x19e2003c01d0065 0x4e098856f15a6 0x15c362803b0419 0x1c00981590262)))) (q (q (q (w 0x2e0b3800a800f 0x59c35982230962 0x6740884013800a 0x464093814109f6) (w 0x155400e86b31622 0x2a00ac003000a 0x1a00bc1670446 0x5cc00280150026)) (q (w 0x124c0024007800a 0x18c3c9800a8027 0x83c0b38b3304c6 0x59c00880188017) (w 0x2c00380050d26 0x5cc1bf80050026 0x137400b4005800a 0x14015400782ce))) (q (w 0x4e05d80208017 0x1433186930d8e 0x1b2a00acb2f0006 0xc29182450aa2) (w 0x14a40b588ba802f 0x5c35940198972 0x1b1a00ac00b002a 0x5e00280030042))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12282126450),(1,46),(2,115),(3,16711688225),(5,183),(6,409875948360884249),(7,579392210329569971085731291168),(8,16711688352),(9,4206321549807121072153),(10,1573016),(11,126447528443926),(12,70730241089734077282713714),(14,1761313),(21,1499250),(22,9150666050924544712737),(29,1785949),(36,1581239),(37,120406926311558),(45,1825634758701706757424795370045455),(47,3911173644627768205335),(49,12953395353),(51,119861196095514),(58,128653330358337),(63,1121516718168154259),(65,1121528813869277241),(104,1121520566727778418),(108,338960121814511499895195946880787280969842),(112,136349642858551),(142,34457706651298199509360650),(145,1053945678844493871),(147,14698127515),(153,12148170866),(157,9187519000632232583282),(158,12953559221),(168,8634067138824708964486),(169,98415552807026),(172,12953559197),(187,9187464955233519591538),(188,1121496924475826326),(200,12282388594),(208,86322065752154),(210,75264155635162102235725938),(212,986372988440338455),(222,986336702744494102),(223,34457595840204629315076102),(224,120410617757835),(227,136904365744242),(239,129207314825355),(245,12953428128),(251,136352328237113),(263,16174817437),(271,1058466321237368946),(289,34457595885250522737139744),(375,14563901472),(380,824242854582960266),(418,1116998822071083160),(469,2066283061176164335631),(474,75264155662188648540119154),(475,1017933926738837618),(497,10402136086),(525,120410953375858),(540,120410617782426),(585,1572897),(602,986406527370879090),(605,986407080079573106),(624,8080367507011749019670),(655,50031470288921),(659,3948049129371794194446),(707,990912328974418034),(818,117659959230487),(952,544971292731113504),(988,6107578442),(1007,5905842205),(1044,224854490456104),(1154,222657211752454),(1159,869298094323531929),(1244,14362542169),(1306,126456051392551),(1326,4362534960),(1349,101708516966422),(1383,14905383578460452413472),(1433,10470228001),(1442,106115221553309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569789 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x198c00180050025 0x12434985550d8e 0xf8c00c4013802a 0x4c00a8049000a) (w 0x5f428f86788027 0x6f2008c6c50022 0x4400986c31372 0x1a4c33180bb002a)) (q (w 0x16a008c0150092 0x340b1815f0fbe 0x1b3c07080bb08ee 0x12434980110cc6) (w 0x10e40d2400d802a 0x46002813b0836 0x12434985550059 0x345998007041e))) (q (q (w 0x2a2c5a24013802a 0x99c099818b04ba 0x1400180130246 0x12400e86650d26) (w 0x2ccc003834502b2 0x22003c015001a 0x5dc20d807f03be 0x5a004c005000e)) (q (w 0x2436180c90aaa 0x417c40098d26 0x1c0c88179043e 0x2972000c009000a) (w 0xc359824503ee 0x5a000c0010d96 0x2004c6c30192 0x6002802b0a9e)))) (q (q (q (w 0x19a006c0090d25 0xc363801700be 0x155400085210d26 0x42aa800c8003) (w 0x42000c4930016 0x1c0bb807f0096 0xed42c3400d800a 0x1b2a008c127000a)) (q (w 0x20c0de401380ea 0x32400280030486 0x36009800d0d86 0x89c315882906d1) (w 0x1cc22a81bf0716 0x119416b803f023a 0x90c0af816308ce 0x137c245800509c2))) (q (q (w 0x6a40018127026a 0x443618005024e 0xf9c25e400d801a 0xedc0a981510382) (w 0x1c0bb841b00fe 0x362008c00501a2 0x440d08153096a 0x1c0bb807f076e)) (q (w 0x136406881c70916 0x1acc0068009000a 0x3a006c6930002 0x137c2d486cb048a) (w 0x154435980010006 0x1ee40ae8526801f 0x1b240338a3509da 0xe0c20286c70d8a))))) (q (q (q (w 0x5c05a845f08ba 0x400180070902 0x3c004800d001e 0xeac3b840018d26) (w 0x260b186cf03ee 0x6a425d812705dd 0x143598009016a 0x1aca002c0030002)) (q (w 0x324001800d8012 0x1a4c00080050d86 0xec4828ace800b 0x1dc406281610d8a) (w 0x3c0ae8066801f 0xc35980090d9e 0x32002c0050002 0xc00286c30192))) (w 0x124c00586930002 0x62c09e890e8003 0x40bf806303d6 0xe)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h39 h48 h55 h59 h61 h62 h72 h79 h95 h97 h103 h112 h119 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2569789 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1087 18),(R u72 Z2056 72),Z3517⟩,⟨(R u72 Z401 72),Z1267,Z2259,Z3956⟩,⟨Z616,Z1432,Z2652,Z616⟩,⟨(R (R Z826 u79 79) u112 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2946,(R (R Z826 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1129,Z2109,Z3637⟩,⟨(R u65 Z446 65),(R u18 Z1306 18),Z2329,Z4050⟩,⟨Z651,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2700,Z651⟩,⟨Z949,(R u34 Z1812 34),Z2995,Z949⟩⟩,⟨⟨(R u1 Z206 1),Z1187,(R u98 Z2152 98),Z3773⟩,⟨(R u15 Z525 15),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 Z2448 48),Z4077⟩,⟨Z704,(R u62 Z1507 62),(R u62 Z2762 62),Z704⟩,⟨(R u82 Z1000 82),(R (R Z1875 u33 33) u39 39),(R (R Z3119 u123 123) u128 128),(R u82 Z1000 82)⟩⟩,⟨⟨Z281,(R u72 Z1227 72),(R (R Z2222 u111 111) u123 123),Z3925⟩,⟨(R Z588 u140 140),Z1406,Z2597,Z4129⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z1617,Z2875,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1044 u17 17),(R u34 Z1922 34),Z3325,(R Z1044 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1095 18),Z2076,Z3545⟩,⟨(R u72 Z405 72),Z1277,(R Z2275 u112 112),(R (R Z4022 u39 39) u103 103)⟩,⟨(R u15 Z620 15),Z1438,Z2656,(R u15 Z620 15)⟩,⟨(R u82 Z910 82),(R (R Z1768 u33 33) u39 39),(R (R Z2959 u123 123) u125 125),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1141,(R Z2116 u97 97),Z3644⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),(R u48 Z2333 48),Z4059⟩,⟨Z663,Z1490,(R (R (R Z2721 u55 55) u61 61) u181 181),Z663⟩,⟨Z961,(R u98 Z1827 98),Z3071,Z961⟩⟩,⟨⟨(R u1 Z213 1),Z1200,(R u98 Z2161 98),Z3800⟩,⟨(R u15 Z531 15),(R (R Z1389 u95 95) u123 123),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R (R Z4109 u39 39) u103 103)⟩,⟨Z714,(R u62 Z1515 62),Z2789,Z714⟩,⟨(R u82 Z1010 82),Z1898,(R u62 Z3194 62),(R u82 Z1010 82)⟩⟩,⟨⟨(R u72 Z288 72),Z1236,(R u48 Z2229 48),Z3934⟩,⟨Z595,Z1413,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4154⟩,⟨(R u15 Z778 15),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u15 Z778 15)⟩,⟨Z1057,(R u98 Z1938 98),Z3385,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1109 82),(R Z2086 u33 33),Z3561⟩,⟨(R u1 Z420 1),(R Z1286 u81 81),(R (R (R Z2299 u47 47) u61 61) u173 173),Z4035⟩,⟨(R u15 Z630 15),Z1444,(R Z2673 u50 50),(R u15 Z630 15)⟩,⟨Z924,Z1792,Z2965,Z924⟩⟩,⟨⟨(R u72 Z172 72),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u34 Z2131 34),Z3670⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),(R u62 (R u48 Z2345 48) 62),Z4063⟩,⟨(R Z668 u79 79),(R (R Z1497 u95 95) u125 125),(R u119 Z2727 119),(R Z668 u79 79)⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1213,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3848⟩,⟨Z547,Z1394,Z2499,Z4114⟩,⟨Z719,Z1529,(R u127 (R u119 Z2837 119) 127),Z719⟩,⟨Z1023,(R (R Z1904 u97 97) u103 103),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z1023⟩⟩,⟨⟨(R u15 Z314 15),Z1248,(R u48 Z2236 48),Z3938⟩,⟨Z605,Z1423,Z2623,Z4159⟩,⟨(R u48 (R u15 Z784 15) 48),(R (R Z1655 u95 95) u128 128),Z2897,(R u48 (R u15 Z784 15) 48)⟩,⟨Z1064,(R u98 Z1948 98),Z3489,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1119 82),Z2096,Z3586⟩,⟨(R u1 Z426 1),(R u18 Z1293 18),(R (R Z2323 u111 111) u125 125),Z4044⟩,⟨(R u15 Z634 15),Z1464,Z2691,(R u15 Z634 15)⟩,⟨Z936,(R u34 Z1801 34),(R u62 Z2977 62),Z936⟩⟩,⟨⟨(R u72 Z185 72),(R Z1176 u95 95),(R u34 Z2137 34),Z3704⟩,⟨(R u15 Z517 15),Z1344,(R (R Z2378 u112 112) u126 126),Z4073⟩,⟨(R Z694 u142 142),Z1501,(R Z2751 u125 125),(R Z694 u142 142)⟩,⟨(R u18 Z985 18),Z1852,Z3111,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1223,Z2205,Z3868⟩,⟨(R Z559 u79 79),Z1400,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4121⟩,⟨Z723,Z1540,(R u127 (R u119 Z2850 119) 127),Z723⟩,⟨Z1037,(R u34 Z1911 34),Z3318,Z1037⟩⟩,⟨⟨(R u72 Z332 72),(R Z1260 u17 17),Z2252,(R (R Z3949 u39 39) u103 103)⟩,⟨Z612,Z1427,(R u119 Z2633 119),Z4165⟩,⟨(R u72 Z814 72),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u72 Z814 72)⟩,⟨Z1076,(R u48 Z2025 48),Z3496,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1088 18),(R (R Z2058 u103 103) u112 112),Z3521⟩,⟨(R u72 Z402 72),Z1268,Z2265,Z3957⟩,⟨Z617,Z1433,Z2653,Z617⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1746,Z2947,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z125 65),Z1130,(R Z2112 u97 97),Z3639⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),(R u48 Z2330 48),(R (R Z4053 u39 39) u103 103)⟩,⟨Z652,Z1478,Z2706,Z652⟩,⟨Z951,(R u34 Z1813 34),(R (R Z3012 u114 114) u126 126),Z951⟩⟩,⟨⟨(R u1 Z207 1),Z1189,(R u98 Z2154 98),Z3774⟩,⟨Z528,Z1369,(R u48 Z2450 48),(R (R Z4103 u39 39) u103 103)⟩,⟨Z707,(R u62 Z1509 62),(R u62 Z2767 62),Z707⟩,⟨(R u82 Z1007 82),Z1886,(R (R Z3120 u123 123) u128 128),(R u82 Z1007 82)⟩⟩,⟨⟨Z282,(R u72 Z1228 72),Z2223,(R (R Z3928 u39 39) u103 103)⟩,⟨(R Z590 u140 140),Z1407,Z2598,Z4130⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z1618,Z2878,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1046 u17 17),(R u34 Z1924 34),Z3327,(R Z1046 u17 17)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1103 82),Z2077,Z3553⟩,⟨Z406,Z1280,Z2276,Z4024⟩,⟨(R u15 Z621 15),Z1439,Z2664,(R u15 Z621 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1769 u33 33) u39 39),(R (R Z2960 u123 123) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2119 34),Z3651⟩,⟨Z486,(R u82 Z1325 82),(R u62 Z2339 62),Z4060⟩,⟨Z664,(R Z1494 u95 95),(R (R (R Z2722 u55 55) u61 61) u181 181),Z664⟩,⟨Z963,(R u98 Z1828 98),Z3085,Z963⟩⟩,⟨⟨(R u65 Z225 65),(R Z1208 u8 8),Z2170,Z3813⟩,⟨Z541,(R (R Z1390 u95 95) u123 123),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R (R Z4110 u39 39) u103 103)⟩,⟨Z716,(R u62 Z1516 62),Z2795,Z716⟩,⟨(R u82 Z1011 82),(R (R Z1899 u97 97) u103 103),(R u62 Z3196 62),(R u82 Z1011 82)⟩⟩,⟨⟨Z293,Z1239,(R u48 Z2230 48),Z3935⟩,⟨Z598,Z1415,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4155⟩,⟨(R u15 Z780 15),(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u15 Z780 15)⟩,⟨Z1058,(R u98 Z1942 98),Z3445,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1113 82),(R Z2088 u33 33),Z3581⟩,⟨(R u1 Z421 1),(R Z1287 u81 81),(R (R (R Z2300 u47 47) u61 61) u173 173),(R (R Z4038 u39 39) u103 103)⟩,⟨(R u15 Z631 15),Z1447,Z2678,(R u15 Z631 15)⟩,⟨Z926,(R (R Z1795 u97 97) u103 103),(R u62 Z2966 62),Z926⟩⟩,⟨⟨(R u72 Z173 72),Z1156,(R u34 Z2132 34),Z3692⟩,⟨(R Z510 u66 66),Z1337,Z2362,(R (R Z4067 u39 39) u103 103)⟩,⟨(R Z670 u79 79),(R Z1498 u125 125),(R u119 Z2738 119),(R Z670 u79 79)⟩,⟨(R u18 Z974 18),(R u98 Z1838 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u72 Z1214 72),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3849⟩,⟨Z548,Z1395,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4118⟩,⟨Z720,Z1532,(R u127 (R u119 Z2841 119) 127),Z720⟩,⟨Z1025,Z1905,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z1025⟩⟩,⟨⟨(R u15 Z317 15),Z1251,(R u48 Z2240 48),Z3944⟩,⟨Z606,Z1424,(R u119 Z2626 119),Z4160⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R Z1656 u95 95) u128 128),(R Z2911 u128 128),(R u48 (R u15 Z787 15) 48)⟩,⟨Z1069,(R u98 Z1949 98),Z3491,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1120 82),Z2102,Z3613⟩,⟨(R u65 Z437 65),(R u18 Z1299 18),(R (R Z2325 u111 111) u125 125),Z4045⟩,⟨Z637,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2693,Z637⟩,⟨Z937,(R u34 Z1802 34),(R u62 Z2978 62),Z937⟩⟩,⟨⟨(R Z191 u66 66),Z1182,(R u98 Z2145 98),Z3706⟩,⟨(R u15 Z518 15),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2379 u112 112) u126 126),Z4074⟩,⟨(R Z695 u142 142),Z1502,(R u62 Z2755 62),(R Z695 u142 142)⟩,⟨(R u82 Z997 82),Z1860,Z3112,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u72 Z1224 72),(R (R Z2217 u111 111) u123 123),Z3918⟩,⟨(R Z560 u79 79),Z1401,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4122⟩,⟨(R u15 Z726 15),(R Z1551 u126 126),(R u119 (R Z2855 u103 103) 119),(R u15 Z726 15)⟩,⟨Z1038,(R u34 Z1916 34),Z3319,Z1038⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1262,Z2253,Z3950⟩,⟨Z613,Z1428,(R u119 Z2639 119),Z613⟩,⟨Z815,(R u98 Z1735 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z815⟩,⟨(R u18 Z1077 18),(R u48 Z2028 48),Z3498,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1089 18),Z2064,Z3524⟩,⟨(R u72 Z403 72),Z1273,Z2269,Z3958⟩,⟨Z618,Z1436,Z2654,Z618⟩,⟨(R u82 Z906 82),Z1754,Z2948,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1132,(R Z2114 u97 97),Z3641⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),(R u48 Z2331 48),Z4054⟩,⟨Z653,Z1479,Z2710,Z653⟩,⟨Z952,(R Z1824 u164 164),(R (R Z3016 u114 114) u126 126),Z952⟩⟩,⟨⟨(R u1 Z211 1),Z1191,(R u98 Z2157 98),Z3793⟩,⟨(R u15 Z529 15),Z1370,(R u48 Z2453 48),(R (R Z4104 u39 39) u103 103)⟩,⟨Z710,(R u62 Z1510 62),(R u62 Z2768 62),Z710⟩,⟨(R u82 Z1008 82),Z1887,(R Z3121 u123 123),(R u82 Z1008 82)⟩⟩,⟨⟨Z283,Z1230,(R u48 Z2224 48),Z3929⟩,⟨Z593,Z1411,Z2610,Z4131⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z2880 u55 55) u64 64) u184 184),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1048 u17 17),(R u98 Z1932 98),Z3328,(R Z1048 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1107 82),Z2080,Z3559⟩,⟨(R u1 Z411 1),(R Z1282 u81 81),Z2283,Z4032⟩,⟨(R u15 Z622 15),Z1440,Z2665,(R u15 Z622 15)⟩,⟨Z917,Z1780,(R (R Z2961 u123 123) u125 125),Z917⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2122 34),Z3663⟩,⟨Z497,(R u82 Z1329 82),(R u62 (R u48 Z2341 48) 62),Z4061⟩,⟨(R Z665 u79 79),(R (R Z1495 u95 95) u125 125),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z665 u79 79)⟩,⟨(R Z966 u81 81),(R u98 Z1829 98),Z3087,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),Z1210,Z2174,Z3816⟩,⟨Z542,(R (R Z1392 u95 95) u123 123),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R (R Z4111 u39 39) u103 103)⟩,⟨Z717,Z1527,(R (R Z2805 u114 114) u126 126),Z717⟩,⟨(R u82 Z1012 82),(R (R Z1900 u97 97) u103 103),(R u62 Z3197 62),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1242,Z2233,Z3936⟩,⟨Z600,Z1420,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4156⟩,⟨(R u48 (R u15 Z781 15) 48),(R Z1653 u95 95),(R u119 Z2891 119),(R u48 (R u15 Z781 15) 48)⟩,⟨Z1059,(R u98 Z1943 98),Z3449,Z1059⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1114 82),(R Z2089 u33 33),Z3582⟩,⟨(R u1 Z423 1),Z1288,(R (R (R Z2302 u47 47) u61 61) u173 173),Z4039⟩,⟨(R u15 Z632 15),Z1453,Z2682,(R u15 Z632 15)⟩,⟨Z934,Z1799,(R u62 Z2971 62),Z934⟩⟩,⟨⟨Z175,Z1167,(R u34 Z2134 34),Z3697⟩,⟨Z512,Z1341,Z2364,Z4068⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),(R u119 Z2739 119),Z671⟩,⟨(R u18 Z981 18),(R u98 Z1839 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u72 Z1216 72),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3854⟩,⟨Z554,Z1398,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4119⟩,⟨Z721,Z1534,(R u127 (R u119 Z2843 119) 127),Z721⟩,⟨Z1027,(R u34 Z1906 34),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z1027⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z1256 u17 17),(R u48 Z2241 48),Z3945⟩,⟨Z607,Z1425,(R u119 Z2627 119),Z4162⟩,⟨(R u48 Z790 48),(R (R Z1657 u95 95) u128 128),Z2912,(R u48 Z790 48)⟩,⟨(R Z1071 u81 81),Z1955,Z3493,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1121 82),Z2103,Z3632⟩,⟨(R u65 Z440 65),(R u18 Z1302 18),(R (R Z2326 u111 111) u125 125),Z4046⟩,⟨Z643,(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2696 u114 114),Z643⟩,⟨(R Z940 u17 17),(R u34 Z1810 34),(R Z2989 u50 50),(R Z940 u17 17)⟩⟩,⟨⟨Z194,Z1184,(R u98 Z2148 98),Z3756⟩,⟨(R u15 Z519 15),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2381 u112 112) u126 126),Z4075⟩,⟨Z701,Z1503,Z2757,Z701⟩,⟨(R u82 Z998 82),Z1872,Z3113,(R u82 Z998 82)⟩⟩,⟨⟨Z244,(R u72 Z1225 72),(R (R Z2219 u111 111) u123 123),Z3923⟩,⟨(R Z564 u79 79),Z1403,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4127⟩,⟨(R u15 Z735 15),(R Z1552 u126 126),Z2859,(R u15 Z735 15)⟩,⟨Z1039,(R u34 Z1917 34),Z3321,Z1039⟩⟩,⟨⟨(R u72 Z391 72),Z1264,Z2257,Z3951⟩,⟨Z614,Z1429,(R Z2644 u123 123),Z614⟩,⟨(R u72 Z817 72),(R u98 Z1736 98),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u72 Z817 72)⟩,⟨(R u18 Z1081 18),(R (R Z2034 u8 8) u39 39),Z3500,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1094 18),Z2065,Z3525⟩,⟨(R u72 Z404 72),Z1274,(R Z2271 u112 112),Z3959⟩,⟨(R u15 Z619 15),Z1437,Z2655,(R u15 Z619 15)⟩,⟨(R u82 Z907 82),Z1756,Z2958,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1135,(R Z2115 u97 97),Z3642⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),(R u62 (R u48 Z2332 48) 62),Z4055⟩,⟨Z654,Z1481,Z2719,Z654⟩,⟨Z960,(R u98 Z1826 98),(R (R Z3017 u114 114) u126 126),Z960⟩⟩,⟨⟨(R u1 Z212 1),Z1197,(R u98 Z2160 98),Z3794⟩,⟨(R u15 Z530 15),Z1381,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R (R Z4108 u39 39) u103 103)⟩,⟨Z713,(R u62 Z1513 62),(R Z2776 u50 50),Z713⟩,⟨(R u82 Z1009 82),Z1888,(R (R Z3122 u123 123) u128 128),(R u82 Z1009 82)⟩⟩,⟨⟨(R u72 Z287 72),Z1235,(R u48 Z2228 48),Z3930⟩,⟨Z594,Z1412,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4153⟩,⟨Z777,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R Z2881 u55 55) u64 64) u184 184),Z777⟩,⟨Z1051,(R u98 Z1936 98),Z3351,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1108 82),Z2083,Z3560⟩,⟨(R u1 Z417 1),(R Z1285 u81 81),(R (R (R Z2297 u47 47) u61 61) u173 173),Z4034⟩,⟨Z628,Z1441,(R Z2671 u50 50),Z628⟩,⟨Z922,Z1781,(R (R Z2964 u123 123) u125 125),Z922⟩⟩,⟨⟨(R (R Z162 u2 2) u8 8),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z2125 34),Z3665⟩,⟨Z498,(R u82 Z1331 82),(R u62 (R u48 Z2343 48) 62),Z4062⟩,⟨(R Z667 u79 79),(R (R Z1496 u95 95) u125 125),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z667 u79 79)⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),Z3091,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u72 Z1211 72),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3823⟩,⟨Z546,(R (R Z1393 u95 95) u123 123),Z2488,(R (R Z4112 u39 39) u103 103)⟩,⟨Z718,Z1528,(R u127 (R u119 Z2834 119) 127),Z718⟩,⟨Z1021,(R (R Z1901 u97 97) u103 103),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z1021⟩⟩,⟨⟨Z300,Z1247,(R u48 Z2235 48),Z3937⟩,⟨Z601,Z1421,(R u119 Z2621 119),Z4158⟩,⟨(R u15 Z783 15),(R (R Z1654 u95 95) u128 128),(R u119 Z2892 119),(R u15 Z783 15)⟩,⟨Z1063,(R u98 Z1944 98),Z3488,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1115 82),Z2093,Z3585⟩,⟨(R u1 Z424 1),(R u18 Z1290 18),Z2320,Z4040⟩,⟨(R u15 Z633 15),Z1455,Z2690,(R u15 Z633 15)⟩,⟨Z935,(R u34 Z1800 34),(R u62 Z2972 62),Z935⟩⟩,⟨⟨(R u72 Z184 72),(R u119 Z1168 119),(R u34 Z2135 34),Z3703⟩,⟨(R u15 Z513 15),Z1343,(R (R Z2376 u112 112) u126 126),Z4069⟩,⟨Z681,Z1500,(R u119 Z2742 119),Z681⟩,⟨(R u18 Z983 18),(R u98 Z1841 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u72 Z1222 72),Z2200,Z3866⟩,⟨Z558,Z1399,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4120⟩,⟨Z722,Z1538,(R u127 (R u119 Z2847 119) 127),Z722⟩,⟨Z1032,(R u34 Z1910 34),Z3317,Z1032⟩⟩,⟨⟨(R u72 Z329 72),(R Z1259 u17 17),(R u48 Z2242 48),Z3946⟩,⟨Z611,Z1426,(R u119 Z2632 119),Z4163⟩,⟨(R u48 Z796 48),(R u34 Z1723 34),Z2922,(R u48 Z796 48)⟩,⟨(R Z1072 u81 81),Z2011,Z3495,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1126,Z2106,Z3633⟩,⟨(R u65 Z443 65),(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z4048⟩,⟨Z650,(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2697 u114 114),Z650⟩,⟨Z948,(R u34 Z1811 34),Z2994,Z948⟩⟩,⟨⟨(R u1 Z205 1),Z1186,(R u98 Z2151 98),Z3765⟩,⟨(R u15 Z524 15),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u48 Z2446 48),Z4076⟩,⟨Z703,(R u62 Z1504 62),(R u62 Z2761 62),Z703⟩,⟨(R u82 Z999 82),(R (R Z1874 u33 33) u39 39),(R (R Z3118 u123 123) u128 128),(R u82 Z999 82)⟩⟩,⟨⟨(R u72 Z275 72),Z1226,(R (R Z2221 u111 111) u123 123),Z3924⟩,⟨Z565,Z1404,Z2594,Z4128⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1606,Z2872,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1043,(R u34 Z1918 34),Z3323,Z1043⟩⟩,⟨⟨(R u72 Z400 72),Z1265,Z2258,Z3955⟩,⟨Z615,Z1430,Z2647,Z615⟩,⟨(R u72 Z820 72),(R u98 Z1739 98),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u72 Z820 72)⟩,⟨(R u18 Z1083 18),(R u72 Z2053 72),Z3505,(R u18 Z1083 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
