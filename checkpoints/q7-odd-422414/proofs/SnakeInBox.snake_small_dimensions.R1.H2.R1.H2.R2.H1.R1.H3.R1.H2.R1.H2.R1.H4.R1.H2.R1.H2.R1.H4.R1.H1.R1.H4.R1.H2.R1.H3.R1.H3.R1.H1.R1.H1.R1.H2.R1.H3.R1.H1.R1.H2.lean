import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2512264 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 483379) (lf 203417436569682) (lf 141838208024582)) (node (lf 113811198697607) (lf 1441222253529727008) (lf 3309867) (lf 113811198697607)) (node (lf 990879889489035404) (lf 114363102445710) (lf 3309941) (lf 990879889489035404)) (node (lf 10994520702001000833034) (lf 139103053766813) (lf 10994520702001000833034) (lf 10994520702001000833034))) (node (node (lf 11208417415) (lf 16443220149) (lf 134155989614776) (lf 11208417415)) (node (lf 12013707411) (lf 7047028807) (lf 3375425) (lf 12013707411)) (node (lf 2214846493) (lf 696403) (lf 83572547584016) (lf 2214846493)) (node (lf 4094009387) (lf 7584161833) (lf 4094009387) (lf 4094009387))) (node (node (lf 11476787339) (lf 1414163272303001642) (lf 8658067569) (lf 11476787339)) (node (lf 253975) (lf 50033081278475) (lf 3391835) (lf 253975)) (node (lf 1482925) (lf 16443449557) (lf 119857237147676) (lf 1482925)) (node (lf 1360113478899384334) (lf 1941613) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 25840603750407) (lf 8389107757) (lf 3244315) (lf 25840603750407)) (node (lf 7969822190145161560200) (lf 14832738507) (lf 3441003) (lf 7969822190145161560200)) (node (lf 11342766217) (lf 51133398278171) (lf 119860592590926) (lf 11342766217)) (node (lf 7583703081) (lf 1974385) (lf 7583703081) (lf 7583703081)))) (node (node (node (lf 9799024774) (lf 1482805) (lf 2007157) (lf 9799024774)) (node (lf 97317584773263) (lf 178126521466952) (lf 3522863) (lf 97317584773263)) (node (lf 1302559) (lf 62127843434513) (lf 3187075) (lf 1302559)) (node (lf 129204361732267) (lf 1135028616360984732) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 110511187370119) (lf 170428060811302) (lf 14020102025498287898684) (lf 110511187370119)) (node (lf 14161436819) (lf 14564270279) (lf 3227973) (lf 14161436819)) (node (lf 2214830097) (lf 679955) (lf 113259361976336) (lf 2214830097)) (node (lf 12684992683) (lf 131957033337000) (lf 12684992683) (lf 12684992683))) (node (node (lf 95118293082253) (lf 103916399648939) (lf 3187075) (lf 95118293082253)) (node (lf 86871620378770) (lf 129206509478091) (lf 3318163) (lf 86871620378770)) (node (lf 3154436103) (lf 6376022087) (lf 138548935098396) (lf 3154436103)) (node (lf 96768768688294) (lf 139104396091627) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 87420906365067) (lf 139100906021037) (lf 3440927) (lf 87420906365067)) (node (lf 32437673615379) (lf 15906611405) (lf 3178861) (lf 32437673615379)) (node (lf 15637815465) (lf 12765570287955624935450) (lf 138552290541646) (lf 15637815465)) (node (lf 97318524493969) (lf 13577380161131920359472) (lf 97318524493969) (lf 97318524493969)))) (node (node (node (lf 2617434119) (lf 7852204085) (lf 16980549813) (lf 2617434119)) (node (lf 7674638247921714299016) (lf 14228750536) (lf 3473719) (lf 7674638247921714299016)) (node (lf 10551960966121102983190) (lf 114912858284177) (lf 3416479) (lf 10551960966121102983190)) (node (lf 129204361715851) (lf 778319) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 900812294115631238) (lf 1515577) (lf 139104127525053) (lf 900812294115631238)) (node (lf 954862087519248530) (lf 15638077641) (lf 3457359) (lf 954862087519248530)) (node (lf 88521357598865) (lf 1744981) (lf 131951059927056) (lf 88521357598865)) (node (lf 12684992653) (lf 1630362445917470762) (lf 12684992653) (lf 12684992653))) (node (node (lf 1171471) (lf 103366643826858) (lf 3326211) (lf 1171471)) (node (lf 1253401) (lf 129206509461643) (lf 3457383) (lf 1253401)) (node (lf 3288670247) (lf 1540282755513466950) (lf 128653464518686) (lf 3288670247)) (node (lf 1450033) (lf 139104127639725) (lf 1450033) (lf 1450033))) (node (node (lf 96217938927759) (lf 851282596235411612) (lf 3178789) (lf 96217938927759)) (node (lf 50031738740763) (lf 12322848423588720623630) (lf 3375473) (lf 50031738740763)) (node (lf 1400875) (lf 14765744338) (lf 138553095848026) (lf 1400875)) (node (lf 132503030800529) (lf 132506789224625) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 13355786375) (lf 12685090997) (lf 1908953) (lf 13355786375)) (node (lf 3422740499) (lf 113812943986823) (lf 3473723) (lf 3422740499)) (node (lf 10738720910) (lf 941365585509941392) (lf 3441023) (lf 10738720910)) (node (lf 1053937981860438154) (lf 196819561496646) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 5033287691) (lf 12416622745) (lf 139104060407996) (lf 5033287691)) (node (lf 204823) (lf 8560262142083443769480) (lf 3424599) (lf 204823)) (node (lf 88521156264080) (lf 14832804051) (lf 1245208) (lf 88521156264080)) (node (lf 26941189349415) (lf 15839617226) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 43433863553039) (lf 4094124077) (lf 3482023) (lf 43433863553039)) (node (lf 7969714099905612644488) (lf 1053962173263995018) (lf 3309929) (lf 7969714099905612644488)) (node (lf 7046832169) (lf 1777753) (lf 1523770) (lf 7046832169)) (node (lf 7583703087) (lf 1135039063399416012) (lf 7583703087) (lf 7583703087))) (node (node (lf 113810124955787) (lf 4094107681) (lf 3309861) (lf 113810124955787)) (node (lf 85232590957988797898440714) (lf 113813078204559) (lf 3424627) (lf 85232590957988797898440714)) (node (lf 32438747488267) (lf 1810525) (lf 131957099724906) (lf 32438747488267)) (node (lf 3959857203) (lf 132506722107568) (lf 3959857203) (lf 3959857203))))) (node (node (node (node (lf 1138823) (lf 417811) (lf 203417436569650) (lf 1138823)) (node (lf 113811198828687) (lf 1441222253529661472) (lf 3408175) (lf 113811198828687)) (node (lf 990895282853224596) (lf 113813011087502) (lf 3342709) (lf 990895282853224596)) (node (lf 10994736874783114616842) (lf 139103053717661) (lf 10994736874783114616842) (lf 10994736874783114616842))) (node (node (lf 13355901063) (lf 3825623079) (lf 2072701) (lf 13355901063)) (node (lf 14161191059) (lf 5973352521) (lf 3522881) (lf 14161191059)) (node (lf 2214846489) (lf 5704933395) (lf 85771570872336) (lf 2214846489)) (node (lf 7315234859) (lf 1621357445551554600) (lf 7315234859) (lf 7315234859))) (node (node (lf 13624270987) (lf 1414163272303001626) (lf 1056893) (lf 13624270987)) (node (lf 188423) (lf 58829174300683) (lf 3440987) (lf 188423)) (node (lf 12081004712) (lf 16443482325) (lf 1277980) (lf 12081004712)) (node (lf 1360112928808026126) (lf 68727060930667) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 43432789794823) (lf 8389107741) (lf 3277083) (lf 43432789794823)) (node (lf 32437673631771) (lf 15906480331) (lf 3457387) (lf 32437673631771)) (node (lf 15637749927) (lf 51133398212635) (lf 1687630) (lf 15637749927)) (node (lf 7583703057) (lf 62129722695729) (lf 7583703057) (lf 7583703057)))) (node (node (node (lf 1543626759) (lf 3825639475) (lf 8389566517) (lf 1543626759)) (node (lf 114909770817679) (lf 1679561) (lf 3359031) (lf 114909770817679)) (node (lf 18144022454295) (lf 132505178595533) (lf 3219847) (lf 18144022454295)) (node (lf 129205167038635) (lf 778331) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 92919001391241) (lf 170428060811286) (lf 139104664527069) (lf 92919001391241)) (node (lf 945853788350218387) (lf 15638012103) (lf 3293509) (lf 945853788350218387)) (node (lf 2214797329) (lf 120410819158163) (lf 119856431841296) (lf 2214797329)) (node (lf 15906218155) (lf 1925227) (lf 15906218155) (lf 15906218155))) (node (node (lf 918828891648401546) (lf 103366643826858) (lf 3227907) (lf 918828891648401546)) (node (lf 83573018345606) (lf 129207314784459) (lf 3514795) (lf 83573018345606)) (node (lf 385063) (lf 6376022039) (lf 102265185058846) (lf 385063)) (node (lf 96768768688270) (lf 132507057873101) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 113809185431691) (lf 139100906021021) (lf 3473695) (lf 113809185431691)) (node (lf 50029859659795) (lf 15906480269) (lf 3244397) (lf 50029859659795)) (node (lf 15637881001) (lf 12765570287405265141786) (lf 1785946) (lf 15637881001)) (node (lf 132503030849705) (lf 132507057856721) (lf 132503030849705) (lf 132503030849705)))) (node (node (node (lf 4764917767) (lf 12416622771) (lf 2007273) (lf 4764917767)) (node (lf 7674638256168252850316) (lf 1630279) (lf 3506487) (lf 7674638256168252850316)) (node (lf 10551960966121102983182) (lf 132505178595473) (lf 3359103) (lf 10551960966121102983182)) (node (lf 129205167022219) (lf 778271) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 1138699) (lf 466997) (lf 139104597410012) (lf 1138699)) (node (lf 1237015) (lf 15638143177) (lf 3490127) (lf 1237015)) (node (lf 88521223381137) (lf 7852433491) (lf 85772107743256) (lf 88521223381137)) (node (lf 15906349229) (lf 1630362445917274154) (lf 15906349229) (lf 15906349229))) (node (node (lf 17043571204107) (lf 12550815914) (lf 3350935) (lf 17043571204107)) (node (lf 101715631349911) (lf 129207314768011) (lf 3506535) (lf 101715631349911)) (node (lf 3825541159) (lf 1540282755513466902) (lf 131951999451166) (lf 3825541159)) (node (lf 3288719405) (lf 139104396091597) (lf 3288719405) (lf 3288719405))) (node (node (lf 113810124972175) (lf 1135011022429913260) (lf 3195173) (lf 113810124972175)) (node (lf 50031738707987) (lf 12322848423588720590862) (lf 3457393) (lf 50031738707987)) (node (lf 32438747504683) (lf 14765744330) (lf 1917034) (lf 32438747504683)) (node (lf 797232803100295312) (lf 132506990739664) (lf 797232803100295312) (lf 797232803100295312)))) (node (node (node (lf 10134610055) (lf 12416622741) (lf 1908921) (lf 10134610055)) (node (lf 5570224147) (lf 13423403142) (lf 3506491) (lf 5570224147)) (node (lf 87971601760398) (lf 1080978823225868432) (lf 3473791) (lf 87971601760398)) (node (lf 1053944578930204810) (lf 196819561496614) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 2885902347) (lf 12416524441) (lf 1139544861982818492) (lf 2885902347)) (node (lf 2080563219) (lf 1663051) (lf 3473751) (lf 2080563219)) (node (lf 160532187676712) (lf 16443416787) (lf 138548666662936) (lf 160532187676712)) (node (lf 26941189349391) (lf 15839617194) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 25840603750411) (lf 4094124061) (lf 3514795) (lf 25840603750411)) (node (lf 7969822190145161576596) (lf 7315497035) (lf 3342697) (lf 7969822190145161576596)) (node (lf 7046897705) (lf 1549287205720621080) (lf 128655343566906) (lf 7046897705)) (node (lf 3288702993) (lf 1080994218401956012) (lf 3288702993) (lf 3288702993))) (node (node (lf 113811198697611) (lf 3825606689) (lf 3326245) (lf 113811198697611)) (node (lf 1286173) (lf 114363102478534) (lf 3473779) (lf 1286173)) (node (lf 58827831894059) (lf 139103053766869) (lf 138554169589866) (lf 58827831894059)) (node (lf 434227) (lf 1085497268139327664) (lf 434227) (lf 434227))))) (node (node (node (node (lf 1204359) (lf 102816485367955) (lf 203417436438578) (lf 1204359)) (node (lf 7600770206283894702214) (lf 1441222253261226016) (lf 3457327) (lf 7600770206283894702214)) (node (lf 990895282853224588) (lf 1712209) (lf 3252619) (lf 990895282853224588)) (node (lf 10994736881380184383498) (lf 139103053652125) (lf 10994736881380184383498) (lf 10994736881380184383498))) (node (node (lf 13356032135) (lf 3825623063) (lf 68727329235005) (lf 13356032135)) (node (lf 12013723795) (lf 7047094345) (lf 3547567) (lf 12013723795)) (node (lf 2214846481) (lf 745555) (lf 86871082516496) (lf 2214846481)) (node (lf 7315267629) (lf 16175145161) (lf 7315267629) (lf 7315267629))) (node (node (lf 13624500363) (lf 1414163272302936090) (lf 1056881) (lf 13624500363)) (node (lf 87421443301523) (lf 58829979607051) (lf 3473755) (lf 87421443301523)) (node (lf 1368103) (lf 14832803989) (lf 128653330300956) (lf 1368103)) (node (lf 97318524510351) (lf 68726792478765) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 43433863536647) (lf 103916399665309) (lf 3293467) (lf 43433863536647)) (node (lf 50029859676187) (lf 14832771277) (lf 3506539) (lf 50029859676187)) (node (lf 12416589993) (lf 12765570287955625001034) (lf 128656685744206) (lf 12416589993)) (node (lf 97318524526737) (lf 13577380161132188991536) (lf 97318524526737) (lf 97318524526737)))) (node (node (node (lf 2617368583) (lf 7852171315) (lf 1675407238955171892) (lf 2617368583)) (node (lf 114910844690577) (lf 1745097) (lf 3408183) (lf 114910844690577)) (node (lf 18144022454287) (lf 114912858316945) (lf 3375485) (lf 18144022454287)) (node (lf 102816082649227) (lf 6376087631) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 110511187435657) (lf 170428060712982) (lf 139104664527037) (lf 110511187435657)) (node (lf 86321931657363) (lf 13490512009) (lf 3408207) (lf 86321931657363)) (node (lf 88521357631641) (lf 14228807826) (lf 1179664) (lf 88521357631641)) (node (lf 12685025453) (lf 58830516477995) (lf 12685025453) (lf 12685025453))) (node (node (lf 918828892453707914) (lf 12617998514) (lf 3260675) (lf 918828892453707914)) (node (lf 86871620378758) (lf 129207314800843) (lf 3408231) (lf 86871620378758)) (node (lf 319495) (lf 5570617367) (lf 113260301500446) (lf 319495)) (node (lf 96768768655502) (lf 132507057873069) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 87420906365063) (lf 139100905971869) (lf 3490079) (lf 87420906365063)) (node (lf 32437673615371) (lf 1695823) (lf 3342701) (lf 32437673615371)) (node (lf 15637749897) (lf 121510733439179) (lf 128657491050586) (lf 15637749897)) (node (lf 132503030849681) (lf 132507057856689) (lf 132503030849681) (lf 132503030849681)))) (node (node (node (lf 9597689991) (lf 12685058227) (lf 2007257) (lf 9597689991)) (node (lf 7674638256168252833928) (lf 647239) (lf 3522871) (lf 7674638256168252833928)) (node (lf 10551960966121102950414) (lf 132505178579089) (lf 3383707) (lf 10551960966121102950414)) (node (lf 837765199746654346) (lf 6375989279) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 1812062219) (lf 466985) (lf 139104597409980) (lf 1812062219)) (node (lf 1677910035) (lf 14564270217) (lf 3359063) (lf 1677910035)) (node (lf 88521290514576) (lf 7852499029) (lf 86871619387416) (lf 88521290514576)) (node (lf 15906218125) (lf 1630361895557480490) (lf 15906218125) (lf 15906218125))) (node (node (lf 25840603766799) (lf 1548349) (lf 3416479) (lf 25840603766799)) (node (lf 119307817394327) (lf 981897982156300426) (lf 3211625) (lf 119307817394327)) (node (lf 7046766631) (lf 1540282755513368598) (lf 1425454) (lf 7046766631)) (node (lf 3288719401) (lf 139104396091565) (lf 3288719401) (lf 3288719401))) (node (node (lf 113811198713999) (lf 1135011022027194524) (lf 3227941) (lf 113811198713999)) (node (lf 50031738707979) (lf 12322848423038629232654) (lf 3482023) (lf 50031738707979)) (node (lf 58827026571307) (lf 120960977617098) (lf 1966192) (lf 58827026571307)) (node (lf 1080961229026328744) (lf 132506990739632) (lf 1080961229026328744) (lf 1080961229026328744)))) (node (node (node (lf 11208351879) (lf 16443187381) (lf 16443580633) (lf 11208351879)) (node (lf 3422773267) (lf 13826056326) (lf 3522875) (lf 3422773267)) (node (lf 10671538318) (lf 1728595) (lf 3506559) (lf 10671538318)) (node (lf 1417261) (lf 196819158614054) (lf 1417261) (lf 1417261))) (node (node (lf 5033385995) (lf 1531963) (lf 1056863) (lf 5033385995)) (node (lf 188435) (lf 50033081294923) (lf 3490135) (lf 188435)) (node (lf 1417385) (lf 14295916693) (lf 86871887822876) (lf 1417385)) (node (lf 1360113478899417126) (lf 129758144315562) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 43432789794827) (lf 8389107771) (lf 3547567) (lf 43432789794827)) (node (lf 7969822186296669536392) (lf 6241787981) (lf 3359083) (lf 7969822186296669536392)) (node (lf 11879653543) (lf 14564368537) (lf 131953878499386) (lf 11879653543)) (node (lf 7583703085) (lf 1135037413930401964) (lf 7583703085) (lf 7583703085))) (node (node (lf 96217938911367) (lf 1441184869865881632) (lf 3162411) (lf 96217938911367)) (node (lf 121508719763613) (lf 936862535504150670) (lf 3195253) (lf 121508719763613)) (node (lf 58827026554891) (lf 121510733455517) (lf 138554572243056) (lf 58827026554891)) (node (lf 3557187603) (lf 7852548147) (lf 3557187603) (lf 3557187603))))) (node (node (node (node (lf 1204363) (lf 12081062034) (lf 203416228479026) (lf 1204363)) (node (lf 7600842263877932630150) (lf 11806492700915523780640) (lf 3506479) (lf 7600842263877932630150)) (node (lf 990895282651824268) (lf 62127843434573) (lf 3449251) (lf 990895282651824268)) (node (lf 102816082665643) (lf 995415378645057692) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 84122371432583) (lf 3422871575) (lf 14020102025498824900668) (lf 84122371432583)) (node (lf 14161207443) (lf 14027399367) (lf 3178821) (lf 14161207443)) (node (lf 2214830105) (lf 6107586579) (lf 102264245534736) (lf 2214830105)) (node (lf 11879686315) (lf 16175145129) (lf 11879686315) (lf 11879686315))) (node (node (lf 909820592747806859) (lf 1414162721943142426) (lf 3162371) (lf 909820592747806859)) (node (lf 87421443301511) (lf 120410416455883) (lf 3490139) (lf 87421443301511)) (node (lf 3154452519) (lf 9003002018649834406036) (lf 131951865233436) (lf 3154452519)) (node (lf 96218744414351) (lf 13429788193594314162220) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 43433863667727) (lf 139100906021045) (lf 3408159) (lf 43433863667727)) (node (lf 50031738724379) (lf 15906513101) (lf 3539307) (lf 50031738724379)) (node (lf 11879653513) (lf 12765570287955625000986) (lf 131955220676686) (lf 11879653513)) (node (lf 132503030849709) (lf 13577380161132188794928) (lf 132503030849709) (lf 132503030849709)))) (node (node (node (lf 4764852231) (lf 4094107701) (lf 16980549845) (lf 4764852231)) (node (lf 7674566190327676371080) (lf 1745101) (lf 3424567) (lf 7674566190327676371080)) (node (lf 17044242358287) (lf 132505178595529) (lf 3391869) (lf 17044242358287)) (node (lf 129205167055019) (lf 6376087583) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 756688309946753158) (lf 170427658059798) (lf 139104664395965) (lf 756688309946753158)) (node (lf 99516339658901) (lf 14564335817) (lf 3440975) (lf 99516339658901)) (node (lf 88521357631633) (lf 14631461010) (lf 128652524994576) (lf 88521357631633)) (node (lf 15906250925) (lf 1630362445917470794) (lf 15906250925) (lf 15906250925))) (node (node (lf 918828892453732493) (lf 12617998506) (lf 3293443) (lf 918828892453732493)) (node (lf 86871553228934) (lf 120410416439435) (lf 3424615) (lf 86871553228934)) (node (lf 11275657350) (lf 6375923735) (lf 1294366) (lf 11275657350)) (node (lf 96218677297294) (lf 139104127639757) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 113809185431687) (lf 139100905906333) (lf 3522847) (lf 113809185431687)) (node (lf 50029859659787) (lf 12322848423588720623686) (lf 3285391) (lf 50029859659787)) (node (lf 8560118009301034123400) (lf 120960977617098) (lf 131956025983066) (lf 8560118009301034123400)) (node (lf 132503030833297) (lf 132507057660081) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 11208302727) (lf 16443154611) (lf 2007225) (lf 11208302727)) (node (lf 1812127763) (lf 581639) (lf 3391803) (lf 1812127763)) (node (lf 10738720918) (lf 132505178546321) (lf 3408255) (lf 10738720918)) (node (lf 1053944579064430763) (lf 876643) (lf 1053944579064430763) (lf 1053944579064430763))) (node (node (lf 2885804043) (lf 466969) (lf 139104597278908) (lf 2885804043)) (node (lf 2080579607) (lf 15638012041) (lf 3408215) (lf 2080579607)) (node (lf 88521290481808) (lf 14564368595) (lf 102264782405656) (lf 88521290481808)) (node (lf 1433647) (lf 130307900137643) (lf 1433647) (lf 1433647))) (node (node (lf 43432789811215) (lf 4094124085) (lf 3449251) (lf 43432789811215)) (node (lf 6789122479188201341064) (lf 1053955576194228362) (lf 3260777) (lf 6789122479188201341064)) (node (lf 3825606697) (lf 1540282755110715414) (lf 119859250413626) (lf 3825606697)) (node (lf 3288719377) (lf 132507057627309) (lf 3288719377) (lf 3288719377))) (node (node (lf 96217938911371) (lf 4094107697) (lf 3260709) (lf 96217938911371)) (node (lf 85232590831888008332066826) (lf 114912858300559) (lf 3391859) (lf 85232590831888008332066826)) (node (lf 58827831877675) (lf 14698561738) (lf 2064508) (lf 58827831877675)) (node (lf 1466419) (lf 132506990543024) (lf 1466419) (lf 1466419)))) (node (node (node (lf 13355835527) (lf 12685058197) (lf 16443580601) (lf 13355835527)) (node (lf 10134659219) (lf 1646665) (lf 3350935) (lf 10134659219)) (node (lf 1318945) (lf 6107603027) (lf 3539327) (lf 1318945)) (node (lf 3288703019) (lf 1908841) (lf 3288703019) (lf 3288703019))) (node (node (lf 13624254603) (lf 33539064487979) (lf 25636634718) (lf 13624254603)) (node (lf 2080563207) (lf 58829979639883) (lf 3178841) (lf 2080563207)) (node (lf 1482921) (lf 14832836821) (lf 102265050841116) (lf 1482921)) (node (lf 1360113478899417102) (lf 15772237994) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 43433863536651) (lf 8389107765) (lf 3383707) (lf 43433863536651)) (node (lf 7969822190145161576584) (lf 14027432139) (lf 3391851) (lf 7969822190145161576584)) (node (lf 12416524455) (lf 14564270233) (lf 138550948364346) (lf 12416524455)) (node (lf 3288670225) (lf 1135039063399170220) (lf 3288670225) (lf 3288670225))) (node (node (lf 113810124955783) (lf 1441222253529727024) (lf 3244331) (lf 113810124955783)) (node (lf 121508719730829) (lf 114363102478478) (lf 3277173) (lf 121508719730829)) (node (lf 58827831861259) (lf 139103053766861) (lf 58827831861259) (lf 58827831861259)) (node (lf 3959840787) (lf 6644457523) (lf 3959840787) (lf 3959840787))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfa2bfc2af0521 0x12822c0c303054e 0x3c408845838a2a 0x161e18682fe8b0b) (w 0x1174251458980ea 0x162e07885588947 0x116c2c6c51d087d 0x164608a858f88da)) (q (w 0x164e22f8513087d 0x4ec25584c908f1 0x116426845958512 0x15fa2ccc39d0b2f) (w 0x1676180859b85be 0x167e289851509e1 0xc3618683110521 0x73a237c45d08dd))) (q (q (w 0x52c0de45a1831e 0x16960ec82848b47 0x169e21f845d0a3d 0x16a624284f508d5) (w 0x46a2d5c2930601 0xe2c2b545ad818e 0x16762ce83028b5f 0x14b22d8c17b037d)) (q (w 0x97413f45b3824a 0x6a40d584348b6b 0x16e61e483f28b6f 0x4622ddc26b0499) (w 0x13d425845bd8106 0x12ce26584b28963 0x115c2474487890e 0x123e22d849a88af)))) (q (q (q (w 0x119c24dc511092d 0x123e24784c68b7f 0x17062ac826b0aed 0x10fa2e1c4430aed) (w 0x169c24a45198a32 0xdfc16383728b4f 0x171e22c84848b8b 0xe4400480790ac5)) (q (w 0x172e04185548b93 0xb3c02345cd8ac6 0x122a2e7c5630012 0x8b428ac4a10a2a) (w 0x12e628384b88ba3 0x115c23445d388d2 0x121427a851a8bab 0x175e0e08485887e))) (q (q (w 0x12ba244c45d0911 0xdfc14845d98972 0x143e288850e8bb7 0x12d222dc45b08d9) (w 0x20c08e446d8b06 0x177603c8118896b 0x11ea2efc0830395 0xdc2229c13b08a6)) (q (w 0x1dc08c447b814e 0x178e06281168bc3 0xa1a2f2c3930a9d 0x144426042878ba2) (w 0x11aa2f4c4b70bcf 0x96c2a445eb8962 0x160c289454984ba 0x98c289c43f0506))))) (q (q (q (q (w 0x17b61cb85508b07 0x15aa2f7c3970ae5 0x72a072c54301ca 0x4522f8c07b031a) (w 0x14722d4c1c10b52 0xacc1fc451d8996 0x116427945f3855e 0x17d60eb828489e7)) (q (w 0xb622fbc50709f1 0xc042fcc30305be 0xfd417383dc8bf7 0x4b408b45fd87f2) (w 0xddc17082d68bff 0x5940f9460186e2 0x84c10c824c8c07 0x181e0e685548c0b))) (q (q (w 0x462304c1450296 0x10f4142860b823e 0x183e0d381428c1b 0x184620382270739) (w 0x134420383490739 0x124422a845909ee 0x6a40cc4349891a 0x1e422ac24d04a6)) (q (w 0x13461c885e50ac6 0x11c4309c509088d 0x5f430ac13b0002 0x144427b461782ea) (w 0x80426885588c33 0x12842fa44d183ee 0x17340db84d08c37 0x1332268c5e50722)))) (q (q (q (w 0xe74266c4f70a22 0xd2e1a5834f080e 0xd2c1a4c349045d 0xd2e1cb84d10296) (w 0x17941c885cd0ae6 0xad615a8030869f 0x111e22484470001 0x32a224c2a70535)) (q (w 0x474268c003000e 0x187e01183008c3b 0x181a23dc47b0239 0x24296802103ae) (w 0x9342a180a5025e 0x1834140825504c6 0x8b4245845f0942 0x10f406882370c3a))) (q (q (w 0x46408f811d0166 0x112417f40d18bca 0x2416784498606 0x14e4310c0c5018e) (w 0x17942d7811d01a2 0x472068c3910ac6 0x158c2f285af0c42 0x182c14046238722)) (q (w 0x8b4245845f0942 0x188c29c82370172 0x1824068855904ba 0x66a068c5e5087a) (w 0x14442414609834e 0x188e0e785548907 0x182414381450296 0x47c29c861d046e)))))) (q (q (q (q (q (w 0x47408c80b30c42 0x16bc21e823d04ba 0x7441c885630bca 0x15d40f58142850f) (w 0xecc09c83c304ca 0xc0c18082bb011a 0x11ec07e8388811b 0xa6c004828b051a)) (q (w 0x61c0b8808d0046 0x7dc2aa8253049a 0x1374116822b0296 0x1834250845f0916) (w 0x188429c861d046e 0x156408e81190166 0xd3c06881d1050e 0x15cc2bb85e50b5e))) (q (q (w 0x732046c3910ac6 0xe22068c1cf0c12 0x85410342658672 0xd3e1878290850f) (w 0xe7221ec45d0939 0xb34181445d8296 0xfdc158831888bf 0x10c1df448b87ea)) (q (w 0xb341df449d8082 0x16bc1c88563011a 0xe2407e824c89bb 0xee40d582e9032a) (w 0x2a4195811709ba 0x17241bb8373014e 0x20c03f82cd00f2 0x2341c885e50ac6)))) (q (q (q (w 0x29c19644dd8b5e 0xce426e8609823a 0x17942d7837706e6 0x18361c8856289bb) (w 0x2342d784dd059a 0x16bc1668562811b 0xf241dd44dd8722 0x189e20484328c4b)) (q (w 0x10ca314c0250399 0x1f4004462b8792 0x18be26e83be8c5b 0xf44218824d0329) (w 0x1724054862f0772 0x1fc041837706e6 0x16bc26e808d00f2 0xa441bd83728b93))) (q (q (w 0xbfc15383b9079e 0xdec2ed462f8606 0x2342e4862e8bb7 0x179430685af09ba) (w 0x1726011800889bb 0xdc2317c0a7022d 0x120c27b46318702 0x18ce134814289ef)) (q (w 0xf04313463584ce 0xb3c1bb46278802 0x13d627a84e28c6f 0x18e621c82210865) (w 0x18ee0d581af0395 0x18f60d481ad0395 0x72a31dc63b0872 0x840a7463f82ba))))) (q (q (q (q (w 0x19060e581cf02ba 0x137a321c2010485 0x191e24686458a22 0xa9c324c5db06e5) (w 0x16bc046830305fe 0x172408e464b8c1a 0x183416785e508f6 0x4e2326c64b0b5e)) (q (w 0x170413483db0626 0xcb419d84370866 0x46408e8371018e 0x170623d8423047a) (w 0x116424c82010481 0x15540bd83b309c6 0x66c1ed83ef0396 0x10cc12a83c10366))) (q (q (w 0xb1c15d808d086e 0x15cc2d7864b059e 0x1834326830109ba 0xcec19644598ab2) (w 0x170422c83710933 0x11ec004864d0602 0xb3c16385e5011a 0x13742d7860d0c96)) (q (w 0x52c068855488b3 0x8041cb8349028a 0x2cc26e8573059e 0x16bc2f2864b023a) (w 0xc021a4c5590c1a 0x17241ed84e3861e 0x93412780a50356 0xb3c16384dd0862)))) (q (q (q (w 0x47404685db0c1a 0x17942d7864b08b2 0xc4409c45c18692 0x173c2e480c70602) (w 0x176c1c88249014a 0x1342f2811d0232 0xb3c163834904d2 0x11641c0860d0c96)) (q (w 0x4e2124c5af011a 0x242188c3110c42 0xab4062813903d2 0x115418883010b92) (w 0x99c02681430492 0xb1c26e843504d2 0x176c1c0860d059e 0x116408e8119011a))) (q (q (w 0xd242f285af0c96 0x85c10341e98b82 0x7a4217824d014a 0x23422c811d0692) (w 0xfbc1ed408d8bca 0x85e062800883d3 0xebc27c850709c1 0x10f412042498802)) (q (w 0xd2624184de8623 0xe44046834b0b99 0x23626e85730bca 0x10a21a5c07f0b59) (w 0x1fc18144598786 0x133e28384ce8907 0xbfa26ec33f0521 0x189c1d744df8106))))))) (q (q (q (q (q (q (w 0x141e041830289f3 0xa240008613094d 0x7e40ff8614894f 0x16b6034811883f3) (w 0xbea2d7c3410865 0xb841b845c1859a 0x144423345c986ee 0x173e2f385168b9b)) (q (w 0x129a2f2c43f06ca 0x10ca15ec2bd0582 0x175408a42c18366 0xf0c1d7460d8456) (w 0x16142e684c08c27 0x129a260c0f106d2 0x44218fc327063e 0x18fc0e7432781c6))) (q (q (w 0x145e28b843e894f 0xb241e7c3cf0771 0x169e2d3822a8b9b 0x44228dc51b087d) (w 0x175411546218b1e 0x10fc28e84bc8bab 0x163e2c785848a3b 0x472288c5110a2d)) (q (w 0x1e4181462780f2 0x192e08f81168c7f 0x147a25ec4cb0979 0x91e21f8247087a) (w 0xbea24ac4a50929 0xc0a252c2ff003e 0xa6a326c11d0046 0x442252c2fb094a)))) (q (q (q (w 0x167c21f464f8182 0x12a625482888b3f 0x129224bc511092d 0x12ac14445118592) (w 0xe740aa83a28513 0x132c26344ab8732 0x132e060822a898f 0xb5224bc4970485)) (q (w 0x19461dd83b9008a 0x173e21f85cf06cd 0x1612329c29505dd 0x110c2c14585871e) (w 0x113e22780008b07 0x2228c4510001 0x1134000444b8896 0x1136238813a8003))) (q (q (w 0x4ea238c4730275 0x11dc09d447388ea 0x4ee23c813a88eb 0x11f221fc51f087d) (w 0x142c27e44778a12 0x11c6285847088f3 0x11ca225c5050895 0x141425444738a0a)) (q (w 0x12a627784d688fb 0x11d2000c4ef0001 0x1324232447589de 0x113e264844e88cb) (w 0x1142144c4c90511 0xb9c0f44451893e 0x127e22185b483d3 0x1302264c3930c9d))))) (q (q (q (q (w 0x43c17a438f871e 0x12e4258836b06ae 0x145c28c851b0bce 0x135e15f86528983) (w 0xa02277c5e70959 0xba41fb44fd84b6 0x14260d482748a0b 0xf9a285c00708a9)) (q (w 0xb1c252451f8b3e 0xbec02182d88b3f 0x6bc1ee45b58602 0xf6a327c3f307f2) (w 0x114a329c4370366 0x1040cc465584c2 0x16560bb85948caf 0x12ba28fc3c30a3d))) (q (q (w 0x134a32cc4010bee 0xe641b284d3898e 0xc0232dc2bf052a 0x197602180030536) (w 0x1986252865f85b2 0x10da19dc33b086d 0x6ac1ef466384d6 0x199e1dc83bf0ccb)) (q (w 0x136a144c28909b1 0xf24328466988a2 0xebc27a84ba8cd7 0xafc14a839706a2) (w 0x1b408d466d864a 0x194e32984328cdf 0x103c2194671881e 0xc7415d836e8ce7)))) (q (q (q (w 0x19de12e85128ceb 0xfca110c2210871 0xafc2f24679873e 0x19ee17083b88bcb) (w 0xe0e1c183850521 0x16ba33ec45309d9 0xa9c1f945af867e 0xac41fa467f8556)) (q (w 0xb8c16b42b187ee 0xf2c16583b88d03 0x1a1622984da8d07 0x1a1e12982690331) (w 0xfca33cc6790731 0xa1c1274689860a 0x16e2346c2530d17 0xd42347c2af0566))) (q (q (w 0x2a42854691852a 0xdca349c32d0a17 0xcb4003869585ae 0x27c058469786e2) (w 0x199204fc0df01c2 0x2c61dc83bf05d2 0x60e239847f0305 0x13e2239c3d30865)) (q (w 0xdc41b9831d0576 0x19961e583b889f3 0xa4234cc3a50521 0x15fa34dc35f06ba) (w 0xa022bfc33f05ca 0x974141469d84ba 0xf3e16583ce8d3f 0x1a862088267086d)))))) (q (q (q (q (q (w 0x1a8e22684770301 0x1a9628c85f70801 0x1a42353c26f0871 0x147628e8691864a) (w 0xdba354c1ef07f5 0xa421b7c2e905c6 0xf5421a46ab85ca 0x2c605883728d5b)) (q (w 0x1abe17d82a90949 0x1032358c1ab0329 0x1ace2008407041a 0xa42338c6710521) (w 0x2c2339c5db0ce6 0x6406e46b5859a 0xbfa35bc29b0046 0xb2433246b98082))) (q (q (w 0x7740f084528ccb 0x1aee060811483bb 0x161a26ec2e109b9 0xb8c1f945878592) (w 0xd3e185834e8d7b 0xa4418783a50c9d 0x144614585108d7f 0xf2434785af0521)) (q (w 0x1af635e864e8d83 0xed2361c32b06e1 0xc941a9417f82fe 0x1b1e19283508d8b) (w 0x17a61b285e906ad 0x16d2247c48f0489 0x1a3e14582a90d1e 0xfca364c3eb0865)))) (q (q (q (w 0x10ca365c29105d2 0x1b361e983f3083a 0xa44367c33706e1 0x1b4e054832c8da3) (w 0xec2280c44f0a01 0x39c1b346d582e2 0x113423b818486cf 0x1b660c782528daf)) (q (w 0x113236dc19304a5 0x113a36ec1d303aa 0x4ea36fc0eb01de 0x1622370c1d303aa) (w 0x85412945898592 0x63c12746e3849e 0x129c0a781ce8dcb 0x1ba601281ce8dcf))) (q (q (w 0xc02367c33f0d9d 0xb522fcc5f90106 0xb561df83bb05c6 0x53a375c1ed0be5) (w 0x6b41fb46ed82c6 0x40c0d8804a8ddf 0x165c33c46f18202 0x1bce2ed83708cf3)) (q (w 0x15da200c4cd0801 0xb7c18c46f58c26 0x85610a82748def 0x1aaa37cc0a50011) (w 0x1aae1bb83730672 0x1a3237dc1a10c29 0xc4c29646fd831a 0x1bfe0ec81d70aea))))) (q (q (q (q (w 0x1ac61df86b10771 0x1aaa1d9c3490765 0xa9e18182ff054e 0x1012380c4770899) (w 0x12240de47038c32 0x1c1e10082288e0b 0xdca384c16701b9 0x1a1c126470b8702)) (q (w 0xcb419c83728d0f 0xa64271470d86ee 0x193c155830089c7 0xcec379464f861e) (w 0xa6a19dc28d06f6 0xe5c1d8470f861e 0x15b61cb856c8e23 0xa6a155c2ab0535))) (q (q (w 0xe5c20147138552 0x1c5e1d283f28e2b 0x1c661dd82e3077d 0x70a38dc29505e5) (w 0xf341dd4485890a 0x1836060860c879b 0x974188c311087d 0x1c7e22784808e3b)) (q (w 0x1f408d41818302 0x31408e4721818e 0x18b603b862c8e47 0x722392c0a906ed) (w 0x19ba393c16502be 0x9a4127466f8262 0x1f603e811c8e53 0x18f60c3863d049d)))) (q (q (q (w 0xbba395c3c907e9 0x81c129472d857e 0x1cc617483da8e5f 0xefa16ac18f05a9) (w 0x18bc3004733831e 0x1cc421b462f800e 0x840e64731886a 0x79c0a147358036)) (q (w 0x176c1c3473783d6 0xe1e1a1838305ca 0xfd239cc28f0631 0x1040cd473b82ca) (w 0x57c09e8727039a 0x9ac127473d82ca 0xf24110862a8e7f 0x10d41c384388443))) (q (q (w 0x10441338434870f 0x1d0e1e484348e83 0xe623a2c3170521 0x9b421b44018802) (w 0x1d260bd83b08e8f 0x146a3a5c4870381 0x17a22ccc3970b32 0x1334203474d864a)) (q (w 0x1040e444cd8732 0x58c0e64041839a 0xa2c327416382d2 0xa2c16c85808c9f) (w 0x1d461d385fc8e9f 0x934127818d0df1 0x16ce2d9854e8ea7 0x1a6c11c80af01c1)))))))) (q (q (q (q (q (q (q (w 0x7a60d781e88eab 0x1a7a3abc025029d 0xc3c38b469f8886 0x116622084588eb3) (w 0x19ba362c38b0d89 0xe3426b466f818e 0x1a461c6869089af 0x1aea347c2af0d1d)) (q (w 0xe3428e43938726 0x1aee09e87508a3b 0x17a22cfc28b0b3d 0xe4432d45e98716) (w 0xe561ca84c08cb7 0x32606480050199 0x1bf2066c38b0d8d 0xe342f244c1800e))) (q (q (w 0x17e604185f88bcb 0x1c7233bc4430ced 0xe2c3a646c78886 0x19b61c8866c8717) (w 0xe6a0d5c1ab07b5 0xb3415346fd872e 0x1d3601286ec8e3b 0x141e26f870f0a0d)) (q (w 0x1122387c74f0535 0x1140ca4751808a 0x158a3adc3bb0772 0xf7a184c52d0612) (w 0x18b23aec3bb0e32 0xb44224475f8c5e 0x1b142b542d18006 0x1d8e15f83b48ec3)))) (q (q (q (w 0xee2026c2eb0099 0x1a8a3b2c3f705ee 0x18a418146a38342 0x1c9412646298102) (w 0x1d9e0f681ca8e4b 0xdda32dc3250cb5 0x80411547698576 0x1dae133824c8457)) (q (w 0x1502160c2c1086d 0xe5c32d476d81c6 0x5ec1d985b08cb7 0xebc1a481c08767) (w 0x6f21a4c3970296 0x15aa27bc40309ee 0x1db23b7c563057e 0x191c114476d81e2))) (q (q (w 0x8041cb814b0e92 0xb6c19982888c8f 0x100c15081590746 0xe6c1ce83b5080e) (w 0xe5c0bd8647037a 0x124427a85970b8e 0x804114848d0c32 0x23430642898296)) (q (w 0x740cd81ca891b 0x52c2d4460d8006 0x149c2a580b700aa 0x121c17840b78a6e) (w 0x1c1421f4487837e 0x152e18983f88a6f 0x8b22d4c4410a35 0xdc37d46478182))))) (q (q (q (q (w 0xa0a382c1c1037a 0x7fc117474983b2 0xbae17583de83ff 0x8460a982110275) (w 0x1d821efc4110b85 0x59c0fa4771897a 0xda20fac093011e 0x2342c94369891e)) (q (w 0x195612f86548ee7 0x6123bac1b3049d 0x1dde0de81c1006e 0xec23bcc0710231) (w 0xb3c17f477b89ea 0x1dfe07684468efb 0x1282363c08d0d8d 0x1e0e14087818ee6))) (q (q (w 0x111a3c2c08d092d 0x2b40674787817e 0x35c00b82b48f13 0x35e10c821f01b6) (w 0x1bb215ac2b10bb5 0xccc206478b803a 0x103604685168667 0xa1221fc08d087d)) (q (w 0x1e3e0e8878d8f02 0x19da24bc201092d 0xa841d1479183b2 0xa423c9c39b073a) (w 0x1e561fb85f305d2 0x1134074c0e90efd 0x1e1e05d87868eff 0xd3a188c17b0621)))) (q (q (q (w 0xccc2034797881e 0x16c22743338806 0x5cc0de479980c2 0x1e761e483f68f37) (w 0xa9a3cac33f0f29 0x6bc1de42a7893a 0xf5c34c41af834e 0x1d121dec3f707f2)) (q (w 0xef61de83d7862a 0x24a34cc1ef0285 0x86421a40938092 0xe5c203421d843a) (w 0x1040cd81c88e8b 0xfdc15883868f3f 0x19f633e83c68f43 0xcca3d1c2db078d))) (q (q (w 0x19141da47a58a06 0x1e4a28bc3970a2e 0x1ea622987a789b6 0x197a3d5c7990dc1) (w 0x61c2fe465f8d1e 0x93428482528f5b 0x112c23080f88a13 0x118604081cc81f3)) (q (w 0x77e11a81df0509 0x175606085d50991 0x11323d7c29508b9 0x15429147b18466) (w 0xc615b80308a47 0xfe215bc5930c35 0x164e18983a703e2 0x186e06080b90a69)))))) (q (q (q (q (q (w 0x175a3d9c1d90a25 0xa542cc45d78296 0xedc34047b58296 0x98c2be43b7808a) (w 0x1d2c38d45478a8e 0x7bc04946818296 0x12602481048127 0x151e14085a50a8d)) (q (w 0x40a024c26f0091 0x1eca057c0af04da 0xc94203474b888a 0x6c408047b38402) (w 0x3d4227410184e6 0xde41ba40f381e6 0x9ce18e83748363 0x1bf21bac1690c1d))) (q (q (w 0x15429347b78296 0x1eee16686b08f73 0xb423adc3c90eb5 0xcec36942d1893a) (w 0x1b4e1c08371049a 0x15429580f10a4d 0x1502293c1150222 0x13e2193c3270b0a)) (q (w 0x13e60718545072e 0x132058c2cb0161 0x6d4175404d836a 0xb2e1c8871a836b) (w 0x932175c38d0e59 0x11142d2438d814a 0x35e09f80d68a83 0x1b4a1c8c3910f69)))) (q (q (q (w 0x110428f426b84d6 0xef60f783bc8a3f 0x1ce2058c6830161 0xa3c34a4585851a) (w 0xce6300832d0672 0xfea2d2c3c30ae5 0x6cc3ae4695873e 0x1c6e0e282fe8da7)) (q (w 0x50a396c14501a1 0x7640de4739830e 0x1ef609885e28f6b 0x1ae23dfc0710271) (w 0xc943a246b9808a 0x18940d4875a8e8b 0x1f0e003870c8f83 0x10c415a47c5808a))) (q (q (w 0xbee1a782fa856b 0x1d9a2d5c3130b55 0xab432e476780ea 0x1ac2248301011e) (w 0x59439c408f8626 0xae2156c1cd039e 0xb8c1b94739805e 0x1f260c781f28f8f)) (q (w 0x1f0a3e5c2cf06e5 0x59c01747c3859e 0x1f22017c3f90572 0xeec1f98169034e) (w 0x63437347c987ee 0x1f3e11884208f9b 0x47224ec49d0231 0x48c29c47d180fe))))) (q (q (q (q (w 0x19de04686768fa7 0x14b2091c1230a65 0x1212299c5390256 0x1412242c08d0296) (w 0x141617081af05ca 0x15d2091c1210245 0x4842a745a58b4a 0xf2415841218a86)) (q (w 0x1f5e0ec827e8fab 0x14f2289c08d0a25 0x48e0918535024e 0x146229ac5a50aed) (w 0x2342e74519811a 0x45c3df811c8a7b 0x173e1d383f28b4b 0x452088c08d0221))) (q (q (w 0x2341a84115811a 0x44e046811286a3 0xd521b2c08d06c9 0x2341ab4355811a) (w 0xd4e046835286af 0xbc21b5c08d06d5 0x23417942f1811a 0xbbe04682ee85e7)) (q (w 0x164217ac08d05e9 0x2342c14591811a 0x169e04685a68b07 0x146a2c6c08d0b19) (w 0x234123451b811a 0x18860468620848f 0x16621b3c08d06cd 0x2343524599811a)))) (q (q (q (w 0x121e04684868d4b 0xda205bc08d016d 0x2342d44369811a 0xc4604683108b53) (w 0x1e4228fc08d0a3d 0x23428b4791811a 0x14de04685368a2f 0x1a022ebc08d0bad)) (q (w 0x2343a54681811a 0x125e04684968e97 0x149a193c08d064d 0x23415b4527811a) (w 0x236046858e856f 0xda22c7c4bd06a9 0x174c1ab47bf81ce 0xa7614e87388fb3))) (q (q (w 0x5600f80150571 0x760e5801d029d 0x53c02080850399 0x7243c581ca803f) (w 0x1ce602b81148083 0xc023c5c0550229 0xde422c406b80d6 0xbce2f582f28fb7)) (q (w 0x1bea083c0a3020d 0x25c01d801102a6 0x45408981c1037e 0x46107846f0912) (w 0x45a2f5c3d50ddd 0x44141412f825e 0x9fa008c4a3050a 0x113c09d823304ae))))))) (q (q (q (q (q (q (w 0x51c0a4817302f2 0x128c24481c1037e 0x526237843e828f 0x1f6a0e0c50f0819) (w 0x63c373427f84aa 0x18f631e81428a1f 0x176616585d90d21 0x19ca29ec3250a79)) (q (w 0x1752377c317062a 0x7ac2aa45d58402 0x5c3ab82b88df7 0x19d41ab4017829e) (w 0x124c25884bd05de 0xbcc39c414f8922 0xfc02642f380ae 0x150a048c2ff0122))) (q (q (w 0x6b40a1449184b6 0x1ce622285748927 0x1554144c2890ae5 0x1d0431984348fb7) (w 0x1c6c0cc46338b86 0x1c6e0d386b905b2 0x10840b2821d0285 0xfc41f7834f081e)) (q (w 0xb8425247dd834e 0x1ce43ee871b0516 0x104c23947df8b86 0x1ce41e983f30fc3) (w 0x170a3f1c5c30e36 0x1f8c39c87e58fba 0x123c1b347e38fbe 0x150c192825b01ce)))) (q (q (q (w 0x170c20785b686cf 0xc03d8750891f 0x18ca0cbc1970336 0x1f9e1fa85b7874e) (w 0x153c24681f70499 0x73402880830b66 0x195c0018750891b 0x71c24647518332)) (q (w 0x17c416c86290892 0xfac21082310ea2 0x123c0cb87e70862 0x1f8c1a7840f0616) (w 0x10ea0e3c7390b86 0x15ca21dc3d50352 0x45423386450e22 0x16cc2a7861b00a2))) (q (q (w 0x18a4283823b0892 0xf041f582d90842 0x1a843f385f10286 0x71c21d81970ea2) (w 0x1ce4185834f081e 0x71e3f181710b86 0xf4c1d282d90949 0x1ce41fb83f90d72)) (q (w 0x71e2e187e3038e 0x1d641a785110521 0x1f243f287e68877 0xee415d87bf0ab2) (w 0xe0c12a85430ad6 0x103c315843506f2 0xf243ac81710876 0x71e0e385c30e72))))) (q (q (q (q (w 0x59410e8493070d 0x170c0f483f10842 0x15540bd836683d3 0xde42b9856b0082) (w 0xfd421985c30706 0x170c20787e70ab2 0xa4420781e9038e 0xd9e18785c30616)) (q (w 0x9f40a580b90ba1 0x155429986ff0a72 0x8640a187270476 0xf541f584210462) (w 0x103c0e3825506ce 0x170c187830b0522 0xa24127855886cf 0xfac1c342898462))) (q (q (w 0x740e4443b8842 0xa242aa8727003b 0x7a41b3843b07c2 0xc2c148840f038e) (w 0x170c31285c3061e 0x5941fc41e9838e 0xe943304367874e 0x1e741fb83f907a6)) (q (w 0x17ac10c8142891b 0x107c21a448f8b86 0x175220fc48d07da 0x20c2d9854f01e2) (w 0x1d5c12581cf0ab2 0x7cc0a185b50426 0x16e41f983d507a6 0x71c2b5848f083e)))) (q (q (q (w 0xd9c11885c3091a 0x5ec388441f83d2 0x168a249c5590ae6 0x5ec24984e70912) (w 0x50c2b981eb0aaa 0x1044216824f0ab2 0xf541e483ed0842 0x14462e181d10782)) (q (w 0x10e431c85eb0285 0xb6417085d18b86 0x12941d3865d0c4a 0x107c288875907e6) (w 0x71c2e181e9091a 0x1cf43ed41c78e72 0xa1a0f4c2310ab2 0x73437984550656))) (q (q (w 0x7a43e186ab05ee 0x108410c814302be 0x10dc1f083eb07de 0xa3c14686730582) (w 0x71c39c840f0c56 0xd9c21042878b86 0x186c1ab441f874e 0xc0408c82930a23)) (q (w 0x153c30d81148bab 0x14403f85f18b66 0x36a330c1390baa 0xc0403f801b026a) (w 0x11bc25c86610d6e 0x2424984e709c2 0x10418e832b0aaa 0x9b41f68197068e)))))) (q (q (q (q (q (w 0x50c21086a1043e 0xa1c3e5841f091e 0x10dc160862b0782 0xa34147840f0ce6) (w 0x36e2e181c70e72 0xf7c143c2390841 0x50c1b387088cc3 0xeba384c3f90cc2)) (q (w 0x175425d84f5072e 0xbc17c8609026e 0x28c00280a70e12 0xd3c1b8831d065a) (w 0xe9416685730576 0xa443ac83d50782 0x71c06d8373058e 0x138a051c7390b86))) (q (q (w 0x1ec02340db802a 0x8aa023c2cf0d72 0x156408a846908ae 0x16cc2a7861b00a2) (w 0x10c426f85810e4a 0x2421082390462 0x13c1fc81f3008e 0x107c0a1838106fe)) (q (w 0x36c3ac83d50856 0x28c2ed830f074a 0x4de39c85c3038e 0x4dc17c860501a1) (w 0x7cc11c802f008e 0x107c2108143002e 0xf241fc80db009e 0xc3c1d283d50856)))) (q (q (q (w 0x176c1bf83810eb2 0x170c0e387390146 0x11e0838370805f 0x17c404183490aa9) (w 0xe5c1d784e708de 0xaec02883c103a2 0xa342ce85c10ae6 0xabc1f9835f0552)) (q (w 0xbc15987390be6 0x28e1b3848e809f 0x1ce417d804f0d1d 0xbc2e1828d0552) (w 0xa4419b86f2809f 0xb1c2e1804f005e 0x170c0278648820f 0x13c2524107820e))) (q (q (w 0x4e0098500826f 0x8dc1a9846d04f9 0x14cc37f85390172 0x15ac192802f06b2) (w 0xd4a0e3c255020e 0x14430d85f10ba6 0x155431484490a0e 0x10dc2d783ef038e)) (q (w 0xc2c34d857f06b2 0xc9409b834f0682 0x41c2e1802f0ad6 0x1b0439c41378e72) (w 0x4dc01785c30592 0x197436682d8838f 0x1acc05a801284fb 0x12e42fb86c5019a))))) (q (q (q (q (w 0xf042d74013864a 0xe5c00984e1075e 0xd7416c85390066 0x108c2cd830b0662) (w 0x1ce415d83590b86 0xbc09b81070ad6 0x71c13e81c70ae6 0xbc2e1873909ba)) (q (w 0x4e09b8107009e 0xa4c2ce80730c35 0xc7419b835106a6 0xdc432f402f86b2) (w 0xebc27084b9005e 0xf0434d86af0576 0xf242b9839707a6 0x1ce42c985c30ba2))) (q (q (w 0x64180402f8026 0xcac004806f0122 0x129424683470cba 0x10841d283ed0522) (w 0x28c136821f005e 0xf4c0a183df086e 0x1ce42c985d107aa 0x1ce200cc5c30026)) (q (w 0xa22017c0130626 0x7b421085550ea2 0xfe42dc84310856 0xdec1d28759077a) (w 0xbc00985c30bb6 0x1082019c73907c2 0x10c41f687df0512 0x7b42aa83e10792)))) (q (q (q (w 0x12340f7814307be 0x164c2e1802f0066 0x1892027c7390026 0x197417082d9032a) (w 0x13c3ac8741094a 0x12340f781ed0286 0xbc00c85c30066 0xce00987390b26)) (q (w 0xecc2ac820504a1 0x14403786570012 0xbec2ce806b0576 0x10c414885730552) (w 0x170c1e083d30792 0xcfc1de814303a2 0x1e540f685550b26 0x4c01780190066))) (q (q (w 0x10641f940138e72 0xbc39c80330026 0x12ea00cc5630027 0x19b434883c10cf2) (w 0x922017c397052a 0x17dc1b086b3066a 0xba019c3af09c2 0x15ac00c873906b2)) (q (w 0x176c36686d0805f 0x1ae26787ae809f 0x7ac2aa849309c2 0xe5c11e80190e72) (w 0xca4334406f8ae6 0xd44255805f001a 0x12e426785b1037a 0x124c27384e10912))))))))) (q (q (q (q (q (q (q (q (w 0x8f439c83e102f6 0x6414a8573072e 0x186c3af811a8123 0x5dc23840a38166) (w 0x12ac1d8815509aa 0x165c27a8399073a 0x4e405183550976 0x1bc0a182090dd6)) (q (w 0x15cc1cb873907c2 0xe0400c829506be 0xa3414580130d2e 0x74404885550b86) (w 0xf041ea8359053e 0xbc02785f30e2e 0xbe39c85c30ae6 0x170c01784190b71))) (q (q (w 0x1074319402f8e72 0x170c1e485b90b9e 0x10742db406f8e72 0x15aa048c73907e6) (w 0x2d600c83590cda 0x55426a817508e1 0xe641ce84ab0762 0x472066c59709ea)) (q (w 0x2cc30d824f0cae 0x155406684bb06aa 0x92c0fb8332819b 0xec426a817108f2) (w 0x165c27a86190956 0x28c1aa84bb096e 0x82406686eb0272 0xf841ac80130846)))) (q (q (q (w 0xa7c00c82950e72 0x15cc1cb85c304d6 0x3363e281988147 0x28c0a1824f03d6) (w 0xf0400986970862 0x1ce41e9869b07aa 0x1a5a051c28d0b86 0x28c2f941078856)) (q (w 0x2441e080b5009e 0xbc2ac806f0ae6 0x13da017c7390b86 0x14b2027c14b0402) (w 0x15aa037c01900b2 0x170c37780918bb2 0x28e18280190e72 0xc5436080b50ae5))) (q (q (w 0xd6405183c10b86 0xcdc1b8802f0e72 0xbc2bf873907ae 0x4c37b86aa8147) (w 0x641ac80a30122 0x24601782af060a 0x641ac83c10cd9 0x1b041b8856b0ae6)) (q (w 0xf5c19b857f062a 0x16bc2e18739005e 0x1ce42e1802f07ae 0x246048806f0147) (w 0x79c0f586390285 0x11ca05ac7390b86 0xb9c05a83f5083a 0x2442aa80a30632))))) (q (q (q (q (w 0x1ce4017857f055e 0x1962017c0130b86 0x24619284d7072e 0xc9417784ef06c9) (w 0x30417940a3852a 0x4de03786808237 0x170c1ef821d0841 0x4dc2aa4155805e)) (q (w 0x74439c81eb026f 0x5ec1cb804e832b 0x1894027c5550ae6 0x6b40d384350812) (w 0x7440ca814303ce 0x1c5c1588305062e 0x176c1d281550ab2 0xc942e1856b06e2))) (q (q (w 0x18020dec739063a 0x9a412780450316 0x11439741c786ee 0xc5c0ca4205800e) (w 0x18042dc87d5060a 0xddc0e38143040a 0xe940098155037a 0xc942b583710bb6)) (q (w 0x6f62e18739063a 0xa2408e86410aa9 0x4c16b80450086 0xddc021c5c306fe) (w 0xf24218842b0842 0xdc42ed83a5037a 0x170c18e83250ad6 0x6f639c83e1005e)))) (q (q (q (w 0x6540a181a70c49 0x1f540aa8305062e 0x176c1d283c90b72 0x6562e1873906e2) (w 0xc5c0e8806f090d 0x5ec38b82b1060a 0x1ce41b885db0ab2 0x15cc1bb82bb0b86)) (q (w 0x1cdc2aa41c7832a 0x8140e382b1043b 0xb5c2ed83a502aa 0x1ce41b8837f032a) (w 0x71e1bb80130b86 0x10c421580430841 0xe941bb8195038e 0xbc2e183710bb6))) (q (q (w 0xcb2021c73907c2 0xf4c16b8007051a 0x65600985c30792 0x8640a1820503d1) (w 0xa44207833b0842 0xf8400982d7032a 0xbc1e483d307aa 0x19242e141958b86)) (q (w 0x155433085a4838f 0x66c0f482890286 0x10c400380a70e4a 0x4c2108697065a) (w 0x1c2c01783c907c2 0xf541e981c7051a 0x71c14681070b86 0xf241e98013032a)))))) (q (q (q (q (q (w 0x80426641958b86 0x1a841cb8559052a 0xe941d385db0286 0xf242b98195073e) (w 0x170c0de873907aa 0x176c3f041958086 0x66e2e183a50ce6 0x10e40e3c1ad07e9)) (q (w 0x8162e1837f03d3 0x13a0f4c1e90b85 0xac40e881e7035e 0xdb40e384350812) (w 0x170c102867303d2 0xee402741af8ab2 0xac420481d103d6 0xdb41c08271086a))) (q (q (w 0x6bc0a185590bb6 0x1552027c5c302aa 0xf5c05a82f100de 0x12c41f983f5060a) (w 0x101438584fb0576 0x10e4204840f04e2 0x6bc100804f0866 0x6540cd81550ab2)) (q (w 0x170c39c81bd0086 0x74405a8136809f 0xfcc1fa830507ae 0x170c219840f0e72) (w 0x1be0ca87390336 0x1a4c05481c504a5 0xfd41dc832d0c12 0x13c037836d06f6)))) (q (q (q (w 0x170c02181950336 0xa8c25540438e72 0x19b414a84d70952 0xdac1b2803309fe) (w 0x139426784b3098e 0x108c1cb83af09c2 0x170c15f873907c2 0xb842e785d08067)) (q (w 0x170c1dc866b05be 0x1a54200404f8026 0x10240a18295035a 0x170c21c84330c72) (w 0x13c2b98397037a 0x242037c7390086 0xc14048c4330812 0x15cc2b585c300de))) (q (q (w 0x1be39c8043009e 0x15cc2b580910b85 0x1a2439c8043009e 0x1be39c806f074e) (w 0x17a42cb85f70c21 0xd9426284c3052a 0xafc1cb806f06f2 0x15ac0de804f0ae6)) (q (w 0x15ca027c7390086 0x13c1e083c90066 0x1ce42e180430ad6 0xd42234033837a) (w 0xe64269836a8087 0x1be1ea8716809f 0x12e41b5810f06ad 0x135c25684af0bce))))) (q (q (q (q (w 0x28a048c2bf052a 0xb943358573057e 0x15ac00985c3060a 0x15ca051c3790e72) (w 0xfe43ce839f0cb6 0x15ac2e183790146 0x13a051c73903da 0x15640788325072e)) (q (w 0xa540a182bf0d42 0xe7c1d383d50ae6 0x170c1fc83f70f3a 0x13e019854f0e72) (w 0x18ac2b983250121 0x13c18283d7081e 0x155429681ed0146 0x153c2b5806700ae))) (q (q (w 0x13e01987390b86 0xfac20787cf0c8d 0xc1437783d7029e 0x1a8430640918182) (w 0x1e741d386ed0286 0x51414a809107f2 0x7b4028863b039a 0x19c2aa80570a5a)) (q (w 0x170c017804f0a9e 0xfe2048c7390066 0x176c1eb80a3874a 0x14b40f6809106f6) (w 0x153c03380570aaa 0xcc39c85c3009e 0x10c40668288809f 0x50c1ef81550842)))) (q (q (q (w 0x7b40f781f10aaa 0xe941fc85b907c2 0x1ce41bf837b0522 0x19fa02bc5c3005e) (w 0x59c21082b9020e 0x16e400981f30c06 0xdec14883a507f2 0x170c017873906fe)) (q (w 0xdec148806f00ae 0x2462e1873906fe 0x119c0e786450da9 0xe5c14e85f1002a) (w 0x50c1e08661002e 0x2440f581e70e2e 0x16e42b983f900ae 0xe9402780330026))) (q (q (w 0x1ce41bf837b0522 0x46a009c5c3005e 0x14b4019854f052a 0xa440098305062e) (w 0xdfc1c0837b0242 0x4e2e180330e72 0x12c41ab867505e9 0x304234846b0972)) (q (w 0x4c02782950726 0x1a9a00ac0330a9e 0x1f4c2a7401787aa 0x37c010878880af) (w 0x8ec015816f01c2 0x1d1a048c3a703e2 0x24405ac14307be 0x16cc090801700ae))))))) (q (q (q (q (q (q (w 0x1ce40178015023e 0x4e00985c30066 0xcc2a7804f0725 0x15ac15f8572802b) (w 0xb2c17a83050b72 0xa5400a846b0962 0xe9c009804f0b86 0x24402b40158e72)) (q (w 0x1ce401785b30242 0x5600a811f0066 0xc5c330869907f1 0xbc2e18383074a) (w 0x4842d980150e72 0x2d2017c03300ae 0x170c090802f002e 0x5600a80330e72))) (q (q (w 0x30419282950fb1 0x153c00a804f0726 0x4e009856b0066 0x6200ac6c90841) (w 0x1442c840138026 0xbe2ed84368033 0x912019c38b0aad 0xcc3b683270b7e)) (q (w 0x12d42a7861b0246 0xa4c15580230d6e 0x1d043e081c50602 0x18941a281710286) (w 0x9542f582d90522 0x197417083790706 0x129421984350576 0xe9c209841b07da)))) (q (q (q (w 0x1e32019c48d074a 0x7cc047804f823e 0xbe4001803f039e 0xfe0e8801305b2) (w 0xbfa047c0130b21 0x1f4c0478051007e 0x1d5c1ea854f0c36 0x8e411885b5027e)) (q (w 0x16e41f983d30e36 0x10440198421091a 0xbfc30e82d8807f 0x20c03981f2816b) (w 0x108411c803f016a 0x16e4246813f0822 0xcc1f983d307aa 0x3362eb8554807f))) (q (q (w 0x74400980510106 0x149a05ac0b5020f 0x164c12985550292 0x1c0a186e7040e) (w 0x46e17f82d90006 0x46a091c32506ad 0x153c30d87d30032 0x1c6c1ea8013016a)) (q (w 0x16e41f983d3091a 0x33205ac03f0066 0x744028814303d6 0x46a066c48d07aa) (w 0x59c06f811f0182 0x1c0a180cf06ce 0x33417f82d90006 0x1c6c1ea80130a9e))))) (q (q (q (q (w 0x15aa066c48d07a6 0x146425c8357064a 0x334083811d0166 0x16d4149803f016a) (w 0xcc2dc83f307a6 0x107a019c013091a 0xfe0a1847b0856 0x50c148840f083d)) (q (w 0xb3c01f800909c6 0xfe201fc59f05fe 0xfc0a183a7020e 0x176c361403f8066) (w 0x13c08c40b58522 0x10840e88231020e 0x2405a83a507f2 0x1044019859f0026))) (q (q (w 0x1e43be403f807e 0xc04011811c809f 0xcc027803f00fe 0x13e3ac8672807f) (w 0x2d614986b70a21 0xc04066c0510725 0x163425c845b016a 0x4841a3831d0a32)) (q (w 0x50c10c826d043e 0x107c21b854f0026 0xa442ed83d5081e 0x50a05ac59f009e) (w 0x41e1ea842d083e 0x17dc32284f90c41 0x1464206861b016e 0x11c1278135013e)))) (q (q (q (w 0x12c2d987510aaa 0x50c2c981eb02ce 0x41c21b84170012 0xf242cf80130f96) (w 0xfe40e883d50a9e 0x1084118878c808f 0x11c1c0842b0242 0x11e1fc81d10026)) (q (w 0x23a025c36d0155 0x12e02582ff00a2 0x12c004832d0c6d 0x10dc30d80c90fa6) (w 0x84c10d82190472 0x36c02384110842 0x153c05a828d074a 0x167c02783d5007e))) (q (q (w 0xf540a140338066 0x19cc3b68496807f 0x18d42a7855904de 0x4c12a803f0286) (w 0xfe019830b061e 0x4c2ac84fd0a85 0x12e0098772808f 0x50c18783d5070d)) (q (w 0xe0c2078436809f 0x13a04fc30f069e 0x11a01fc033007e 0x13e11880130f02) (w 0x93c3a880190399 0x16cc009809f009e 0x57c09e854f0626 0x8ec30d81650e56)))))) (q (q (q (q (q (w 0xd3c20783a70842 0x13e00987828033 0x1084118801904aa 0xfc1d3834f081e) (w 0x6601983130b66 0xa0c02086ff0aa9 0xfe1f88781032e 0x15aa055c0e50c41)) (q (w 0x35c30d8559071e 0xaec0e686ed0042 0xfc1dc87650f82 0x4d41f883eb0ce6) (w 0x86413682670842 0xc2c187801304aa 0x153c20883130b66 0x186c05540b58282))) (q (q (w 0x27c017843b0472 0x64208854f016a 0xc4c2d9830f0026 0x16cc02740198066) (w 0x5411882550626 0x641bc8797086e 0x1cec21040198066 0xaec1b4402f874e)) (q (w 0x18941dc80e702e2 0x176c094803f0ad6 0x108429685430ab2 0x50c10c826d04ce) (w 0x954189830f0026 0xbe218842f005e 0x176c2b580e7092d 0x9a400985430ab2)))) (q (q (q (w 0xc3c12a802f04de 0x14437f85d6805f 0x1934004403f8026 0x34c268409f85b2) (w 0x1122055c6270232 0x2ac16c809f000a 0x1e5c2ed843b007e 0x1894185830f0aaa)) (q (w 0xfbc1c3403f805e 0xbc01f830f0bbe 0x27e1e48386807f 0x2ac0af87570bf5) (w 0x176c3ee843b039a 0xc3c04f80830f2e 0x1e5c35687508157 0xbc01f809f0156))) (q (q (w 0x1e5c21b402f861e 0x50c11d8532807f 0x86412a8231009e 0x10cc1ea803f002a) (w 0xbc18980158f2e 0xbc1bc8014805f 0x5601980190626 0xbe1dc82df0ca1)) (q (w 0x189428281a90871 0x542b1403387aa 0xfe009840c802b 0x169a055c0130b19) (w 0x2de10080b58026 0x109a06bc4bd06ad 0x4c35240db8382 0x46e0ec878c820f))))) (q (q (q (q (w 0x144a09ac7030819 0x12c428d41378026 0x52618983f6827f 0x4440a7c45b0155) (w 0x57e27a851a82ab 0x36e1e1844101b5 0x146a0b2c1b30dc9 0x175a0b3c39b0b2e)) (q (w 0x2a4103416f8026 0x46e222811a832b 0x65e0a084110e61 0x18920cdc255026d) (w 0x1dd42fe41af831e 0x88c3c941b387ea 0x71e0398300837b 0x6ca0f4c013087d))) (q (q (w 0x70421441b38f5a 0x7be09f84d68383 0x16320f8c25b026d 0x14620f9c2950b1e) (w 0x9740e042058026 0x57e0af83b48383 0x1a2a109c0130f19 0x57a0c9c6db0326)) (q (w 0x4c18842198026 0x87e10082468437 0x1a7211cc6c10029 0x14da11dc22b0a2a) (w 0x1dfc08942458026 0x2fc119823504b2 0x16443c6851308de 0x1132123c013087e)))) (q (q (q (w 0x43c3c3824304ae 0x169c07487b08493 0x10f40fc82490c42 0x1740318013087e) (w 0xa141238259046a 0x4c3b984a10506 0x7e616682a681d3 0x91e003850b0c01)) (q (w 0x5a63ce81690b71 0x63c0e5815d0b41 0x496092878a82bb 0x72e1b9826506ed) (w 0x9262b087450ac9 0x48a0f9c01303e5 0x1c542a24123852a 0x94618485748497))) (q (q (w 0xeea132c6210a9d 0x7641f4426d831e 0xb7c180426f8026 0x1ca41ed42718606) (w 0xe9c1fc41ab8356 0xa261c6811c84fb 0xf3214ec6310241 0x110c34e418b8316)) (q (w 0xa9e2228748853f 0x9b2154c2e90f8d 0xf3c058416582ca 0x8ee221823a8163) (w 0x2420d5c1ab07b1 0x1c0c940918266 0x64e00982828267 0xe4a0e0c4430381)))))))) (q (q (q (q (q (q (q (w 0x1f201ac0f9006a 0x75c296407d818e 0x59e2f7816681f3 0xbc1fb837507e5) (w 0x40a017c7190796 0x62400e41018202 0x1400380848207 0x47c0828120810b)) (q (w 0x626017866a820b 0x78e2a981e30a49 0xa0e2a980670acd 0x152429f82630abd) (w 0x87e009821e84c7 0xaae19f857f0d95 0x4a62a181290a59 0x60a13ec1eb04f9))) (q (q (w 0x90c120803b033e 0x78e0f185128307 0x1792157c0030bf5 0x4c29e42b18026) (w 0xb26009851a8567 0x18c18f42d78b2e 0x4c0f142d980ba 0xb860ec83e683c7)) (q (w 0x1132172c2370a41 0x8cc11a86dd0f36 0x7fe05e81fe85cf 0x54e0ad81530735) (w 0x28e148834f0145 0x150a017c683005d 0x156a093c539024e 0x9415742e9872e)))) (q (q (q (w 0x9604181cf0dce 0xbd2041c17b0b45 0x4c09f417b8966 0x14641d6806a839f) (w 0xa5409f82f5090a 0x4fe240818480d7 0xabe1e4867b0cd5 0x42018c16d0061)) (q (w 0x3620b6c1d700aa 0x17bc37a42ef866e 0x14ba178c5750ae6 0x1dc42c642f38e8a) (w 0xbce179852a85f3 0x15da0b6c16d087d 0xbee2ac85750f22 0xbba17fc01b0c3d))) (q (q (w 0xa415c42ef867a 0x1ec3e640298532 0x854372407b8006 0x1b4c1dd42158db2) (w 0xae60b2875c8533 0x1b1a018c0310841 0x13d41e183b107fa 0xc2612e80db0b52)) (q (w 0xb7418482a50b29 0x127c28f83e5046a 0x10fc25185a909e6 0x70412e80db066a) (w 0x2cc32540db8786 0xae60c782b8854b 0x10e20fcc1f90f75 0xada16ec26907aa))))) (q (q (q (q (w 0x26c1b542b78026 0x163426380eb0c42 0x27e3ea809e81d7 0xc2618180450bf5) (w 0xa6c22480450e9d 0x7343a683008617 0x27e04f879c861f 0xbaa187c30f07f1)) (q (w 0x9fc12741cf839e 0xec415d817106e6 0x101a13fc3c30c26 0x111c23e81fd0646) (w 0xf1c33e84e909d6 0x3c0d2815907c6 0x70c29b82a10072 0x165c21f84890dfa))) (q (q (w 0xb6c20686190a36 0x4420afc39702be 0x6e41204035806a 0x1d82088c2010e0e) (w 0x1ee20d2c5390172 0x148c310859101c6 0x7ec30b41c38b22 0x12540f441fd8406)) (q (w 0x57431e42db845e 0x14e20aec18f0dc6 0x4c3eb42eb8172 0x80411981828623) (w 0x4c142415782ae 0xa1600983e48307 0xe52140c0130501 0x4c28e43158026)))) (q (q (q (w 0xc7e00985988633 0x145a191c0130f09 0x4c2fa43278026 0x77e00981de8663) (w 0x125a19dc0130721 0x4c046433f8026 0xd060098484811b 0x51a008c0130021)) (q (w 0x4c27e41478026 0x7be00981ee868b 0x59a132c01304c9 0x4c09a41678026) (w 0xd1e0098546826b 0x5b21a4c0130f1d 0x4c035416d8026 0x36e00980da80d7))) (q (q (w 0xbe2170c01305c1 0x4c07542f98026 0x57e009815e81d7 0xbc2009c0130385) (w 0x8dc02741c38ede 0x1dc0c886e686a3 0xe5c3bd40778006 0xc7c2ad41918592)) (q (w 0x7760ee87a486ab 0x1a321aec7b70ab5 0x2b4004436182e2 0xd9e337800886cb) (w 0x1d341ee82e305f9 0x734189854b0292 0x6b415a414980ea 0x1640b741cd8d5a)))))) (q (q (q (q (q (w 0xbf60e881e70aaa 0x1bc1eb852d0f42 0x176c217837b002a 0xd220e6c3d5039a) (w 0xfec1b4c539046e 0xdfc0e6857f0d36 0x7361ea85db074a 0x73218bc3170d51)) (q (w 0x176c1d283170252 0x100a0e6c38107aa 0xba437e804f0446 0x8142fb84cf0ab6) (w 0x804139840486eb 0x9cc094837484e7 0x5c2f583bd05be 0xe7c10285f70812))) (q (q (w 0x6a431283a50ce6 0xb741ea843904aa 0xfd40e682c1081e 0xf540e68439035a) (w 0x7363bc8554835b 0x47c2d685e306cd 0x49e09481270242 0x5a139c3a5062d)) (q (w 0x9ce1ea82730706 0x5417e87590915 0x5c1c283830d36 0x49c139852d0a66) (w 0x1bc1c1412787aa 0x135c2b9406f802e 0xabc16484b10ad6 0x1bc182801505da)))) (q (q (q (w 0x692037c017035a 0xd6434d82050972 0x6b400b838500de 0x136c0de8332802f) (w 0x8d423a845309fe 0x9543d0406f8466 0xf840378349009e 0x49c1ea819d0846)) (q (w 0x69610285f7099e 0x720dec1d50f51 0x8e20c3c13d030e 0xce019866b05da) (w 0x159420e87590555 0x14ba139c3d5002a 0xf543d083bd05fa 0x10e421a840f04e6))) (q (q (w 0x6941cb82e904d2 0x6960d6803307aa 0x5c4312856d00dd 0xd14321824101ce) (w 0x67421183e104b6 0x10f42518201024e 0x8142fb84cf03d2 0x1512073c1ad034a)) (q (w 0xcc125425b872e 0xce1ea84350812 0x13c312825b00dd 0x39c01982550352) (w 0x80410284cf0bee 0x67421183e1034a 0x5e0d68017024e 0x41a019c43106e1))))) (q (q (q (q (w 0x87a073c321066a 0x2e411540f581ea 0x35c05541278ab2 0x6760e8813681af) (w 0xcfc15984250269 0x64209ac201064a 0xc7406b41a58786 0x14ba0d4c0b30526)) (q (w 0x1edc2a841ad8f6e 0x1492092c1ad024a 0x1bc42848013056e 0xa1c11880d3040e) (w 0x2cc092839f0842 0x116c06780030192 0x4e10284cf0156 0x108414382ad01a1))) (q (q (w 0x3441f8846081a3 0x3242d980130aaa 0x33c00d80210006 0xc0c1b682ed002a) (w 0x117c24c80c90d36 0xcb4146831b067a 0x8c00d827105fe 0xea2009c0a7019e)) (q (w 0x34600180d102c6 0x11540cc8141040d 0x4841a341258d1a 0xa1c11880d30202) (w 0x1edc2bc40d38842 0x494069839f04de 0x13c426780d10aaa 0x7a402582050946)))) (q (q (q (w 0xcf400983130ce2 0xc1968499051a 0xbfc182845f0042 0x32434d830306da) (w 0x33c011801b04e2 0x4e053832f014e 0xb3419b80150ca5 0xcbc19685c506da)) (q (w 0x29c2bb849905da 0x15641b083268043 0x2cc16685730476 0xcbc01082bb014e) (w 0x8629c8237014e 0x22064c0a7065d 0x29c06380c9059e 0x22010c0130042))) (q (q (w 0x6a431f40a7814e 0x29a064c0130042 0x8400980c90906 0x1fc08c40218352) (w 0x8408f8013014e 0x1fc08f85dc80ff 0xba009c0210026 0x52c12240218cca)) (q (w 0x1fe06080d6805f 0x97414f81570d3d 0x3260d086d6814f 0x17602e80ef0225) (w 0x472067c3d707ed 0x4f4081406d80da 0x34e095833081a3 0x460f480670021))))))) (q (q (q (q (q (q (w 0x17e032805f088d 0x12fa032c2af0441 0xd6c17a836b0086 0x1940c44043857a) (w 0x3be0f583f880cb 0x4061c9805102b9 0x8bc108814d089d 0xd5a081c0c10996)) (q (w 0x15e2092c31f044e 0x8dc069412b872e 0x4f6101822e81a7 0x1d8c1d781a30301) (w 0x1640df4163857e 0xb5c37e405983ae 0x5fe161817e8303 0x626120803b0485))) (q (q (w 0xd2c00480c50c95 0x68e2d9811f0bba 0x2aa0afc15f0321 0xb6a0bdc29502f6) (w 0x9e405b41a98296 0x1d9c2aa40b7867e 0x7ae03a8554835b 0x90210fc1ed0aa9)) (q (w 0x113417381730446 0x8cc13c814700be 0x51e244827b046a 0x1254028872d045d) (w 0xc7a110c1e9011e 0x862006c00d001e 0x8ba01ec03b007a 0xffc11742278402)))) (q (q (q (w 0x150a11dc14b0f5e 0x4042aa42438702 0x5760ae85548203 0x155201ec03d0225) (w 0x1ccc2aa424584fa 0x96e2c5856a8497 0x8ac0abc27702ad 0x89e060822684d3)) (q (w 0x1564060826901d1 0x125401f849b0ac6 0x79c0c340e983d2 0x12c25080a6830f) (w 0x342053c03f0936 0x7b406740d183ca 0x79613d8646819f 0x1d40f680930291))) (q (q (w 0x5dc12040938626 0x45605f81148293 0xaec06b810f02f5 0xe043188373063a) (w 0x38e14a80e30a86 0x5de0bb83c50761 0x8fc1d887a30431 0x114c27685030666)) (q (w 0x8142fb825704b2 0x5640a8818083cf 0xe5c027821303ce 0x33e067855482a3) (w 0xc3414880290011 0x37c17780ad02d6 0x1f0c009835901b2 0x158c16383530056))))) (q (q (q (q (w 0x38c1b9831d0286 0x90c14e80af0092 0x15c05584bd023e 0x42c08485b30242) (w 0xae06082f88027 0x12611a81e10305 0x232031c0630229 0x2362ac856b0182)) (q (w 0x18943ad81a7013d 0x1bbc3ce409f8f82 0x29c2bd40ad8792 0x194c1b78432815f) (w 0x100c2038409063a 0x37e1c0812081b3 0x1b9a071c31d0361 0xc3a084c3030dd2))) (q (q (w 0x57a03ac31300ea 0x1840fe410b834a 0x81422b808f045e 0x42c14b8616822b) (w 0xd541d0820303f6 0x156c0a5835d045e 0x42e10284cf08ae 0xec0cf844f027d)) (q (w 0x2fc087834102de 0xb4c386403b8176 0x178c004410f800e 0xc743b48218827f) (w 0x5ae10285f7080e 0x15520c0c18f0aa9 0x6dc04340818102 0x60e0e48554810f)))) (q (q (q (w 0x15520c7c1b70331 0x1c42aa418d831a 0x6660e2855480e3 0x142a0cfc4a70aa9) (w 0x16242aa41a5836e 0x6c60db86b0834f 0x15520e2c5f90aa9 0x6dc34341c98982)) (q (w 0x7b6390855483c3 0x15520fec2d50aa9 0x1d4c2aa42578c5a 0x9a625a855484b3) (w 0x7d2137c7350aa9 0x6dc0fc41f5836e 0x9c62f0855483f3 0x115204fc1b7013d))) (q (q (w 0x1042aa4273836e 0x7e00f85548083 0x155213ec6e50aa9 0x5942aa42878db2) (w 0xa5e2de855482cb 0x1552136c26d0aa9 0x742aa41af835e 0x6ce0d98554803b)) (q (w 0x15520dbc1b7048d 0x942aa407d80fa 0x1ee03d8554804b 0x1552123c2b90aa9) (w 0x61c2aa4215842a 0x1de03b8554830f 0x155214ec79f0aa9 0x3bc2aa42ad8a1e)))))) (q (q (q (q (q (w 0x886110855481df 0x155203ac0750aa9 0x3442aa41098212 0x24e049855481a3) (w 0x181a157c2a50169 0x1c1c109814503a2 0xa5a159c1e9092a 0x7b409f42b7825a)) (q (w 0xae6061844e827f 0x4fa0a3c1ff028d 0x1c7412d413f823e 0x153c264839300a2) (w 0x153a15ec1e908de 0x3a615e83ab01d2 0x30405b801304b5 0x48407d85590a9e))) (q (q (w 0x85c2ff401381d2 0x7b609681ed01d3 0x1dc09380470a72 0x4dc0f68490824f) (w 0x49c11b81570a72 0x128424a843d0ab2 0x1dc1d5804b03d2 0x8dc11541278026)) (q (w 0x4fc29c82eb0ab2 0x1dc09fc1e9092a 0x1c12009c1270026 0x52c11781ff0186) (w 0x3220f6c23f024f 0x3260b785a3006e 0x83c0648201024d 0x7643a580490236)))) (q (q (q (w 0x1254244804b0942 0x4c1d5857503d2 0x46e06184468193 0x6840c280990e3d) (w 0x8a411680370016 0x52c0b785a30e0e 0x38204cc1d90622 0xb4014804d06ca)) (q (w 0x103c0d1829103ea 0xa14182839f0842 0xeec1e083d105c2 0x5bc2d1805102e2) (w 0x173434d81d9023e 0x26411882370a72 0x12c27884a10756 0xb440f484950912))) (q (q (w 0xa62ba80130192 0x5cc117811b0899 0x8cc2ac820103fe 0x168c01b8099046a) (w 0x7641d5814b02de 0x1360a38706805b 0xb42ae814b0ace 0x1254244804b0942)) (q (w 0x32400981e9087a 0x2c22340138052 0x52c0b781ff045e 0x6241208173089a) (w 0x26413c82350466 0x15da005c20103b2 0x4c1d58029814e 0xadc131402d8ab2))))) (q (q (q (w 0x55c11b853b026e 0x2662e582b3014e 0xb600982fb0059 0x15ac09a80f10a9d) (w 0xde408240a78aee 0xa641e081b50382 0x15dc36381710776 0xb400985590402)) (q (w 0x14cc06282568027 0x3260e681170232 0x386016811f0026 0x804152814b045d) (w 0x7a424a80130ab2 0x111a009c02d01c2 0x8bc0ff80c30312 0x173411c402d85ce))) (q (q (w 0x10f404c40e185da 0x5e407a409983d2 0xb9c0ff80c3088e 0x15c40a58707045e) (w 0x8040f484950912 0x8bc04b811a81e3 0xcfc0c481b9089a 0x1b1c0e981d50466)) (q (w 0x3c433b829f04ba 0x1564100809903f2 0x4c1d580e1057a 0x10f424a804b0942) (w 0x9783d2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,6491148593216099116995074639388705),(6,7180771335),(8,355810761995714591),(9,16108052666),(10,139104395919438),(11,16980517037),(12,1139543211373093022),(14,96768433127470),(15,62266173720758956741148718),(16,132506923409588),(18,8634058125025700208686),(20,1134965384173436960),(21,14630453279),(22,6369444229647094704826939649417254),(23,3221610538),(24,9002983986654507769990),(25,1139541012551188669),(26,5800991993382054225358219242520582),(29,3910970978245416280087),(30,86442144147048117584379915),(31,416),(32,128104917188654),(33,3858483551709777971779721876748079383850401798),(35,1441254145809383456),(36,175929444081696),(37,413),(38,1072150986135316208962087731233),(39,4026990624),(43,10604445729),(44,1360130521329647633),(46,10551947481160811274251),(47,1751943688910684175),(49,1288072926284996615),(50,1139543212648251598),(53,58829174071310),(54,87421241925767),(55,111838846741617907721510956),(56,87420906364974),(58,1085481321462112302),(59,129203287711790),(61,113812003971118),(62,87421443170350),(63,5503500319),(64,113809051148334),(65,1360145915297792047),(66,927828394523099279),(67,7600707155339020124207),(70,119859249938463),(71,17594266599438),(72,72845750386416459283898513),(73,623994626214471999547338006574),(75,129206509322272),(79,1139543212647989295),(81,1085484072322039984),(83,138553096126523),(85,428),(86,9335137998014543954065),(87,9298212913740494782496),(88,15772377293),(90,3758506006),(91,32437807824918),(100,87971600908321),(102,157239759601695),(103,1085497266796634158),(104,129204227285038),(105,175925014765585),(107,5503500310),(108,916152102484763147375018262578),(109,4612194984013112705072),(111,1139532216457740321),(112,139104396075215),(113,120410079993939),(114,119857236664347),(115,6577430613),(116,716158662683476102),(117,409868250168680467),(119,1085495067505139758),(121,1824007880823758854),(124,9664077871),(128,10552596058881720057887),(129,93696067783451181779664906),(131,7785431122),(132,932356184949768238),(133,8633913958153060737046),(135,15772377227),(136,94912114091322507130183727),(137,1288047087694594062),(138,264933374872052005938200305686),(144,10604478497),(145,188022595903510),(146,1540289901936295987),(148,10470162465),(149,131957099724899),(151,87421711728785),(153,15772115083),(155,4026925088),(157,222104838832168),(158,170426852622355),(159,837756951126720545),(164,11585037196439035723821),(167,287),(168,109412361972116206377173024),(169,196819158507561),(170,17594266632214),(174,129205166784558),(175,4575274454475914690598),(177,60149737269758787654810196241998233606),(178,129205167038510),(179,15704326182),(180,1139543212648169641),(181,986347148843302954),(182,25840670990353),(183,3221610510),(187,13356005718149585920045),(189,5302206478),(191,13355924648407215857675),(192,129205167022126),(193,96768433111086),(195,132503701921838),(196,1414163272303001611),(197,132506923262125),(198,102815813951534),(199,1053936882281431087),(200,7248633898),(201,175925887369248),(202,14161445043),(203,1139542662825083061),(204,97318255845422),(205,12683968544),(206,11878760480),(207,93469830922286),(210,1053958323831988271),(211,1058459725644046382),(212,3355828246),(213,1080994218401956027),(214,1085481321059459118),(215,1139543212647997486),(216,1058456975589851183),(217,76171219020335034714685486),(219,8634062628076712517679),(222,886398921667077539013549457446),(224,68726725247035),(225,109417084915129657985712235),(226,70730204160225929273098286),(227,936862535235395729),(228,12550496302),(229,1135027516312469660),(231,481935193277063238),(238,111830213615844116081819697),(239,175924612169745),(240,9335106446426121519151),(241,8855148803290573307934),(242,1396142825070141471),(243,896306069275575984082613919784),(244,432),(245,113809185431598),(246,6288294711354041900247051667857448),(247,58829979648079),(248,32438814507037),(249,5906227222),(252,1058466322848366639),(254,8670951612624504176686),(255,170428262039571),(258,420),(264,1819518574713471015),(265,3758489632),(266,9298217461877927280686),(268,58830449360938),(269,481918149437308975),(270,132503232192558),(271,132503030603822),(272,579412158527696618525533921302),(275,170428262039583),(284,1139543212648136782),(285,13209264918295558348822),(289,139103053766684),(290,132505111175214),(291,1135039063264813102),(292,13651644576718465384498),(293,129206173786158),(296,131955220938833),(300,846779544417386542),(306,86863566290966),(308,113810125013038),(309,139102919286941),(310,129758144192558),(311,96767157788718),(312,87971601670190),(313,1053945129088401455),(318,129205234262062),(319,940943845724080279005808124002),(320,175925887434784),(321,8855364983772758269967),(323,129205167079470),(324,846779544954364046),(331,113810192195630),(334,8633913992795328397358),(335,1441220604195176480),(338,10670579735),(339,1441214007192444960),(340,15906595021),(341,1085495068377948360),(342,1058448726299820078),(343,87414932914209),(344,481935743771099215),(346,9335137990317962666160),(348,222652648275978),(356,424),(357,183623811194894),(364,27506124911575206346350607),(370,83572547854352),(371,14316033520725496553510),(372,128655343509562),(376,1630441619681263690),(377,13651644576714304405520),(388,8634058125027579355278),(389,70730204160226479834251398),(394,3357676760020258701343),(396,6107627599),(399,7181221926),(401,32989308665882),(403,7181254698),(412,1053962723153559690),(413,7181295663),(415,4027015194),(416,3154460686),(423,132505379938511),(424,4026794009),(427,188021991850006),(430,13208922701350404833327),(436,11879514144),(454,103366643605651),(457,157232310509582),(475,130305953980587),(491,132505379938449),(542,3547451),(547,213856219643910),(549,218254266155014),(550,213308745809960),(551,222652312666118),(552,224851335921670),(555,3449143),(556,14020088508102268911676),(557,3514655),(558,196819158614063),(562,3318043),(567,3547423),(569,1139544862318362829),(571,3186987),(580,3547439),(586,3547447),(590,129203354984587),(591,1441220604195176496),(593,3547457),(601,3514703),(606,3514711),(611,3514715),(612,157232310509594),(613,170428060811295),(615,3449191),(616,10201784459),(625,1085481323139809415),(634,3481963),(665,10201727009),(666,138554573144173),(672,1441214006924009504),(704,113813011112078),(705,68722698223645),(706,117112015798416),(707,1058459725644046478),(713,132505044066449),(715,3481959),(719,120410483581133),(721,166029477404714),(725,1085481319381712967),(729,10604380193),(733,139100771729565),(738,139102919450829),(739,3481903),(740,14698561741),(741,113810124955694),(749,139103053766856),(750,113810192195723),(753,87971601784979),(758,128653464461342),(759,1917027),(763,3449203),(765,8634058125027579117706),(768,1053962723422486666),(771,96768164479022),(773,10671472673),(775,98967926169768),(778,1918659564040838266886),(779,32340684347767820887670790),(785,93469629595694),(786,139104396075178),(787,113810125013131),(791,8634062628074900676755),(802,3416427),(803,170428060712991),(807,9298244509316563935374),(810,224858516987944),(817,1139544860908806301),(818,132506923425997),(819,1135039063264952522),(824,9335133493865228107976),(825,1139540462795325640),(827,68723436552224),(833,132506923524301),(834,198465338834984),(838,12550750354),(839,9335137988668561154249),(843,8634067138824843673804),(845,14564294809),(849,18438258805648117498970122),(853,120410550649032),(858,1135039063265075407),(861,1135039612953428137),(862,9298244509318241714379),(863,9298244509316899528908),(867,68723436568618),(871,14698619093),(878,213308745850927),(879,1824007878944710662),(880,222104838873135),(881,12550840490),(887,9335137998564300038289),(889,139102919475400),(892,98416425255046),(893,132503030800430),(895,114912857038895),(896,164380478373928),(898,6125438744705404038538038238920710),(899,170428262187046),(902,14698496146),(903,70730204160226477888061574),(905,14564253830),(910,129207314800782),(913,87421443268750),(916,139100771688618),(927,139100771664029),(928,139104060137653),(929,1139544862318485692),(930,203416832532530),(933,62126433886240),(938,7527086821577518686344),(942,1135039063264690346),(949,139100771754162),(951,119860592730187),(955,747805852612901954708832616486),(963,213857092165642),(969,13283268083316703952934),(972,1823983689688825871),(979,15054155514392820908070),(980,108202993367563175813513254),(981,1918682085888138297359),(985,203416228552763),(986,1360149213027319846),(987,196819762872367),(990,87421443268753),(993,14698537099),(1000,113810125013127),(1002,1139543212648112304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2512264,get4 s2512264 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2512264 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x168c107823503d9 0x125424481370426 0xa5c2d9409983d2 0x87c03a40f1823e) (w 0x1562078c0f100eb 0x9c3aa40a7814e 0x80415281a8804f 0x3840fc80a70ab2)) (q (w 0x25e009809701e2 0x183c12a84110e85 0x5c43ea82410df6 0x1a0c1e486250ce6) (w 0xeac0f4843d0052 0x3c600985590402 0xaec0bd810d0a9d 0x1b1c19f8171077e))) (q (q (w 0x87c056857704ba 0x15642d985630402 0x3d604b801301e2 0x4c07a8065014d) (w 0xa42ac40a7812e 0x25c1d580f100ca 0x29c03b813f0026 0x3dc00084628053)) (q (w 0xc8c0c480bd0186 0x60f4843d016a 0x1c1c0ff805f05cd 0x17e2b4814b02f6) (w 0x1b840ff82b9045d 0x19dc11981790372 0x80402f829f0d8e 0x1254244804b0942)))) (q (q (q (w 0x6c415d855903d2 0x4c04f8097021e 0x30c079405f8052 0x8bc119833f0dc2) (w 0x80414f825d0cee 0x15642bb856b0296 0x125402584a100be 0xa4009809f03d2)) (q (w 0x158c0a5804c8027 0x10f424a80130ab2 0x4e04b802903d2 0xaba014c11f0191) (w 0x127a026c5590402 0x128c24a843d0222 0xc4c0e3405f84ba 0x25e09884d080ef))) (q (q (w 0x27e00980c10441 0x1c38680450c45 0x89c04f8051028a 0x8042a780c1011e) (w 0x1160f484950ab2 0x116022808d0a9d 0x30408180ed016d 0x23610081e9092a)) (q (w 0x97406d827b0001 0x5dc205808d0aa6 0x100c3d9803f0c8a 0x17dc1cb84070652) (w 0x36204fc201040a 0x15ac04f857701be 0xe5c10080fb0f66 0x1142b985590242))))) (q (q (q (q (w 0x11600982050bee 0xc2413480230615 0x80406c4025804a 0x77204fc2050bee) (w 0x90c02381f10466 0x15d42f7809f0702 0x17dc100804b0942 0x15642118013040a)) (q (w 0x15cc3a2856a808f 0x4c10285f7008e 0x38a023c5590402 0xbc40e084070576) (w 0x17dc29a85770bde 0x4c01f8645040a 0x27e02385590402 0x11400985cb0049))) (q (q (w 0x70c0574025813e 0x1564023809f004a 0x96009803f0c8a 0x47c138862f0671) (w 0x1c412882ca813f 0x12cc124860b00a2 0x80410285f70156 0x47c2ac8297013e)) (q (w 0x960098045004a 0x1c1a022c25f0d45 0x86c0a5808304ee 0x83408340838402) (w 0x1ed41a68617080e 0x11741d080c3017a 0x156c2ae810b0296 0x7a424482e906ba)))) (q (q (q (w 0x4c10285f7099e 0x2c2bc409f804a 0x1254244804b0942 0x9400981e9087a) (w 0x27c0418047013e 0x940f484950912 0x9740a5802c8017 0x804041857b00be)) (q (w 0x10f4012800b013e 0x4c0f48489092a 0x17142ed86708017 0x5140e8829c804b) (w 0x11e34283a2805b 0x27e0ba81d30b45 0x1ba053c0130ae5 0xb410940b78292))) (q (q (w 0x125400b80130e0e 0x2da016c00b03d2 0x7a421e839703ce 0x80401f8645099e) (w 0x2de11a82050bee 0xb4005842307c2 0x1c1a016c559014e 0xb40f484950296)) (q (w 0x9dc0c440a78ab2 0x30c0ff8099088e 0x12240a5822f05ce 0x8040f4843d092a) (w 0xb42ac80a70133 0x1be04f806e805b 0x1254265804d0a9d 0x1564100802d03d2)))))) (q (q (q (q (q (w 0x2c1f08559016e 0xb600985730846 0x13614582ab08e5 0x7a423780530079) (w 0x1e1c10180b4807b 0x136c3c9814d089e 0x98432a813b089a 0x12c250828104be)) (q (w 0x160a029c205099e 0x3401a810303b6 0x1d1406083930652 0x12542378403080e) (w 0xf410285f703d2 0x5c435d801c806b 0x2dc33b86c703a2 0x128414f8150803b))) (q (q (w 0x7401f86450096 0xf842ac8201015e 0x76009802d0016 0xa04109825f0379) (w 0x814267804b0942 0x2be11a87a8814f 0x52c04f80a70466 0xf842ad82e90abe)) (q (w 0x133c0f484890016 0x2d6009802d040a 0x20c2bd809900bd 0x122424a801d016a) (w 0x76009802d03d2 0xcfc108846501ed 0x9740468001063e 0x158c194817f052a)))) (q (q (q (w 0x24c0bb8403080e 0x16cc1cb874501f6 0x2c01485770242 0x17dc00e8573023e) (w 0xb401f8645040a 0x20c2ac82010026 0x7a424484950ab2 0x1afa000c0130ae6)) (q (w 0x17ea005c34f0b3e 0x8f400040138e1e 0xb61438000803b 0xfe00082cd0495) (w 0xca02fc68d0001 0x402f824f0152 0x604136824704a6 0x14d40c840338002))) (q (q (w 0x7240ca86008107 0x23600086e304a6 0xc9c15d80cd0b01 0x94090854f0ae6) (w 0xcc0f4846f04d6 0x15ca012c00102e2 0xcc01280838106 0x99c000402582e2)) (q (w 0x2660c080008127 0x205ac24f0001 0x94c00040b7849a 0x33600e81848193) (w 0x206cc18d0001 0x72400040db834a 0x38e0f0800081bf 0x2076c1fd0001))))) (q (q (q (q (w 0x1cfc00040f18e82 0x3d612c800081e7 0x207bc01d0eed 0x9ac00040fb8ed6) (w 0x41613980008207 0x2083c27d0001 0x9b4000410b82ca 0x43e0d78000821b)) (q (w 0x2088c1b30001 0xe34000411b836e 0x4c60998000824f 0x2099c1ab0001) (w 0xa2400041358b76 0x4fe0c580008277 0x20a3c7290001 0x1ec00041498cc6))) (q (q (w 0x53610a800080f7 0x20a8c27f0001 0x61c00041578dc6 0x5ce156800082cb) (w 0x20aec15d0001 0x740b140018202 0xee00e803a8203 0xd2022c01d0089)) (q (w 0xc74300401d803a 0x158c060829506ae 0xcc05584bd0a9e 0x50a012c02501b2) (w 0xe4c0f14035833e 0x95401a805103d6 0x171409980f1016a 0x2340a381e908de)))) (q (q (q (w 0x54206cc0f30242 0x15d42b98577072e 0x143427a802501b2 0x96019804b0592) (w 0xd3c271859f0521 0x17bc0b540338102 0x3f404a40818ae6 0x53204ac27501fe)) (q (w 0x58404a83d706fa 0x8740a183710306 0x17c0ab80850152 0x216064815d020e) (w 0xddc02082f701dd 0x2a410e8143006a 0x17c04681570192 0x264042404182ca))) (q (q (w 0x940b2803f021e 0x6643898300807f 0x1b3c0518033069e 0x20200cc5c50032) (w 0x59a019c0b703ee 0xe7c17b8607028a 0x2061fb83f50d56 0x2040e8819b0065)) (q (w 0x2c146828f07ba 0x59402081710032 0x1d42d98025007e 0xb8c34b4019804a) (w 0xe9c15a83f506e6 0x2dc07d81430df6 0x33c15482908067 0x1aec088801f074a))))))) (q (q (q (q (q (q (w 0x2a41958033000a 0x59406f83390c02 0x2dc12a819d003f 0x37c30083390152) (w 0xce01f8019004a 0xcc2d9821f003d 0x66012803f0032 0x3b200fc1a10325)) (q (w 0x53c000402581be 0x5cc01380348003 0x34404c81eb034e 0x6000854e804f) (w 0x1d1407281f70269 0x44a019c56b0992 0x114028845906c6 0x5c415d82c50212))) (q (q (w 0x15cc2ba808305e2 0x15ac2a780330aee 0x12c286846f0ae6 0x8142fb82c909ea) (w 0x7a425185750092 0x402019c0190002 0x17403180eb0bde 0x13d401985630ede)) (q (w 0x15cc0f482c908de 0x642b5854f0002 0x48401385b28067 0x94019811f00ae) (w 0xc9406b40278032 0x1ec0f585fb0526 0xa8c18382d8806b 0x7bc0f9817b062a)))) (q (q (q (w 0xd42b1876f052a 0x30401385730b66 0x15d42a7856b0066 0x6b42d940278032) (w 0x9404c80270002 0xd6401540018032 0x64176854f002a 0x3c36f402b804e)) (q (w 0xe74132808f09b2 0x7411182250f26 0x77c2f7803d00a6 0x7a416484a30b2e) (w 0x15ac2bb85730a5a 0xf8400c802b0a9e 0x16cc013800100ea 0x48a000c02700ea))) (q (q (w 0x153c05580c1097a 0x64000856b0ac6 0x1d742c282448003 0x45c21880fd0712) (w 0x43405283710286 0x17c03881950216 0xb408381570162 0x3e000809902ba)) (q (w 0x6612a83510a71 0x7600480f5018a 0x7403e836904dd 0x7600087c304d2) (w 0x5ac300831d0249 0x2342f780df02e2 0x12f42b182950ae6 0x3e00e800f0156))))) (q (q (q (q (w 0x5740e280230025 0x4e2e5807b04d2 0x4a00ec03101b9 0x10a009c001001e) (w 0x2e405e82a301ce 0xac425984c70186 0x2ac2f780d7039e 0x9419283190ae6)) (q (w 0x4c2b182950ad6 0x60008029001e 0x1fa007c1570285 0x72009c56b064a) (w 0x7642d1401d8d36 0x23c01d8112804b 0x68438080f6804f 0x4da014c5a30092))) (q (q (w 0x171c012402b8e0a 0x11dc066402d8592 0x7ec11982288063 0x4dc13080f68067) (w 0x112c3cc847f0dc2 0x15bc33382bb01d6 0x18402d86b50b0e 0xeac01380510506)) (q (w 0x154c0b685310afa 0x29a01ac2c90b8e 0x4ac2bc809f015e 0xf60b880c88077) (w 0xf201fc14b0001 0xfc11787b503ee 0x115c16485c70182 0x15d42a78001040a)))) (q (q (q (w 0xfe0af831e807b 0x2ec05f81d50c2d 0x116c047816f004e 0x81422b80330156) (w 0x440e887d48083 0x1942a782390ce6 0x407080210792 0x50c2c985648023)) (q (w 0x15401f80438a5e 0xfe0a5834100ce 0x10c109839700dd 0x10403380550376) (w 0x171c1f0814b007e 0x8142fb82c90b2e 0x442a78423002e 0x9a008c03d0002))) (q (q (w 0x1e9a00bc0ab08b6 0x2fc0ac817d08a2 0x23c0b783410176 0xb242cb814b0736) (w 0xf1401c8614804f 0xd040c88219001a 0x52c060822e8073 0xfe000820508ae)) (q (w 0xe6c3c9815b0c8d 0x1b7401540438296 0x16c0308447046a 0x80c1d580170b8e) (w 0x304116803f03f6 0x52c10284570592 0x9a015c54f0002 0x35a00bc017072e)))))) (q (q (q (q (q (w 0xe5c1ff852f0b56 0x80c3cc84d90086 0x165c1f080c1007e 0x14410284570592) (w 0xe2013c00100aa 0x27410581530c2e 0x3040aa822d045e 0x9c2b28569072e)) (q (w 0x52c00b806100ce 0x115c164859707c2 0x11a01cc001040a 0x5bc1a0815902ea) (w 0xac01c854e808b 0x5ba008c03d0022 0xa4c009403984f6 0x158c189871d0602))) (q (q (w 0x16cc01c805100ce 0x3041028457045a 0xf400880010296 0x19c01385628027) (w 0x3040a5822d0072 0x4c000820508ae 0x242009c011007a 0x16cc09080570d36)) (q (w 0x8609f81430042 0x14418083130b65 0x15341498033008a 0x1edc19d831f0542) (w 0x165c22b80210aa2 0x4c0a582c9040a 0xf41f080010022 0x4e0b881568023)))) (q (q (q (w 0x4401f81f701f5 0x116c0a580348043 0x55c0b8802d0156 0x400882090042) (w 0x9e018844c8043 0x52c0ec80290e95 0x4410480210aa6 0xb242e3804b0942)) (q (w 0x65a010c3ab0002 0x30408a40298126 0xb242cb87b70742 0x16c013402d8296) (w 0x1ed402081a1005a 0x12843a58541046a 0x52c16485c70096 0x9c01d857c804f))) (q (q (w 0x171c104814b0052 0x101a013c2c90b2e 0x185c101822f0136 0x7643da816f001a) (w 0x17b40a587b70742 0x82401385530aa2 0x115c16485970b8e 0x401082050bee)) (q (w 0x171c0df400d8022 0x2ec09e40218592 0x4009802e804f 0xe5c00f80cc8027) (w 0x114423f84db0086 0xf8401380610896 0x5bc2a780370296 0x165c02584a1005e))))) (q (q (q (q (w 0x410284570592 0x1eac00b401f801a 0x115c1f08209004e 0x1ea200bc14b040a) (w 0x5c2f681d503a6 0xf840088209003e 0xac1648597001a 0x42006c0010296)) (q (w 0x115c0f240118026 0x34000814b040a 0xd5a006c0110a9e 0x14401040118476) (w 0x5c401285748027 0x7a4244800100be 0x4ec0b88012802f 0xa9c12a8013816a))) (q (q (w 0x128c00b857503b2 0x5e006800103d2 0x1a408e80970231 0x81c0a0818e803f) (w 0x17a012c10500be 0x764010802782e2 0x15d408f811900a2 0x8dc0a5822c8043)) (q (w 0x125401085e30a72 0x47c08b80b303d2 0x5e00b800d0002 0x1c3de80870e45) (w 0x14a419d852e8043 0x7c013802f03ae 0x3400080090262 0x3c40b4860e804f)))) (q (q (q (w 0x2b41e486250dde 0xe9c1db800e8053 0x2240e583f907ee 0x4fc014812f0116) (w 0x45c08e80010236 0x1c000811d010e 0x3c00c8126801f 0x9c010811b0162)) (q (w 0x3e000800d002e 0x15ac29c80b90245 0x3c05584bd0ac6 0x3400080270042) (w 0x660988008801f 0x133c08e80b30021 0x81402884bd092a 0xa540bd80ab03d2))) (q (q (w 0x1c3415d800d0002 0x4600780050ac6 0x14b403680b30245 0x7a425e848900b2) (w 0x5c4008856b0156 0x14006800100be 0xb92007c563001e 0x28c146829b00ee)) (q (w 0x13c0c981d103ae 0x4062812704aa 0x128c00b800f001a 0x66c009401183d2) (w 0x47403980f90027 0x6400086650022 0x460068017001e 0x128c29680d30a71)))))))) (q (q (q (q (w 0x31c011807703d2 0x3400080110fa2 0x38a008c017001e 0x7c08e80198df2) (w 0x200fc00100e6 0x35400a40198032 0x3400c85dd09a2 0x4400b800f05da)) (q (w 0x4e41af80148033 0x5c17681030de6 0x52434d81388043 0x105434782ab009a) (w 0x8417680150832 0x189c08b800901b6 0x34000801f0032 0x560088017001e))) (q (q (w 0x15dc2a186ff0b05 0x193c096829b0602 0x1e400440198232 0x41200cc0cb0032) (w 0x400c8007014a 0x3c0088017002a 0x7409c4007801a 0x1af41a1837d0836)) (q (w 0xdc42e482f70016 0x41406d80a106ee 0x4400b8001004a 0x1cc08b8627002a) (w 0x340078007023a 0x7dc0eb82f28017 0x8142fb81050026 0x1cc004800b0002)))) (q (q (w 0x440038627023a 0x92003c00d001e 0x440038003000a 0x5c41a040038002) (w 0x424e86f90192 0x45c08c801b00a2 0x160068003023e 0x464028806b0ac5)) (q (w 0x40028573023e 0x14ca000c003001a 0x6c039812901d2 0x47c2ee81170232) (w 0x680030002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h32 h48 h55 h59 h61 h77 h95 h96 h97 h112 h123 h124
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u51 := (R (R (R Z4135 u48 48) u112 112) u115 115)
  have u57 := (R (R (R Z4138 u48 48) u112 112) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2512264 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u57 (R u27 Z1248 27) 57),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z345,(R u32 (R Z1629 u31 31) 32),Z3524,Z345⟩,⟨(R Z719 u77 77),(R (R Z2009 u111 111) u119 119),Z3848,(R Z719 u77 77)⟩,⟨(R Z1044 u17 17),Z2365,(R Z1044 u17 17),(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1332 82),(R (R u124 Z3123 124) u128 128),(R u65 Z128 65)⟩,⟨(R u65 Z440 65),(R u34 Z1802 34),Z3614,(R u65 Z440 65)⟩,⟨(R u32 Z780 32),(R u57 (R u43 Z2067 43) 57),Z3895,(R u32 Z780 32)⟩,⟨(R u18 Z1081 18),(R u51 Z2654 51),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1469 u31 31) u61 61),(R u63 Z3266 63),(R u65 Z232 65)⟩,⟨(R u43 (R u27 Z531 27) 43),Z1867,Z3735,(R u43 (R u27 Z531 27) 43)⟩,⟨(R u82 Z910 82),(R u98 Z2157 98),Z3951,(R u82 Z910 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2753,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z317,(R u32 Z1515 32),Z3445,Z317⟩,⟨Z617,(R u98 Z1936 98),Z3805,Z617⟩,⟨(R u82 Z999 82),Z2283,Z4104,(R u82 Z999 82)⟩,⟨(R u32 Z1200 32),Z2859,(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1288,Z2965,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z387,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3543,Z387⟩,⟨Z724,Z2021,Z3866,Z724⟩,⟨Z1053,(R Z2381 u112 112),Z1053,Z1053⟩⟩,⟨⟨Z176,(R (R (R u27 Z1363 27) u31 31) u59 59),(R Z3201 u61 61),Z176⟩,⟨(R u65 Z452 65),(R u98 Z1827 98),Z3635,(R u65 Z452 65)⟩,⟨(R u32 Z791 32),(R u57 (R u43 Z2080 43) 57),Z3906,(R u32 Z791 32)⟩,⟨(R u82 Z1107 82),(R (R Z2696 u114 114) u115 115),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z287,Z1478,Z3318,Z287⟩,⟨(R (R Z561 u91 91) u107 107),Z1881,Z3756,(R (R Z561 u91 91) u107 107)⟩,⟨(R u27 Z934 27),(R u43 Z2181 43),Z3960,(R u27 Z934 27)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2781,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z328,Z1535,Z3463,Z328⟩,⟨Z630,(R u98 Z1948 98),Z3810,Z630⟩,⟨(R u82 Z1009 82),(R Z2300 u61 61),Z4113,(R u82 Z1009 82)⟩,⟨Z1214,(R Z2884 u55 55),Z1214,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1303 18),(R u124 Z3004 124),(R u1 Z102 1)⟩,⟨Z402,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3577,Z402⟩,⟨(R Z747 u31 31),Z2044,Z3875,(R Z747 u31 31)⟩,⟨Z1065,(R u63 (R u43 Z2399 43) 63),Z1065,Z1065⟩⟩,⟨⟨(R Z190 u66 66),Z1394,Z3223,(R Z190 u66 66)⟩,⟨(R Z510 u66 66),(R u98 Z1837 98),Z3684,(R Z510 u66 66)⟩,⟨Z808,Z2117,Z3914,Z808⟩,⟨(R u82 Z1119 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z300,(R (R Z1498 u77 77) u125 125),Z3327,Z300⟩,⟨Z565,Z1894,Z3789,Z565⟩,⟨(R u18 Z971 18),(R (R u43 Z2191 43) u59 59),Z3976,(R u18 Z971 18)⟩,⟨Z1182,Z2788,Z1182,Z1182⟩⟩,⟨⟨Z334,(R Z1547 u96 96),Z3488,Z334⟩,⟨Z634,(R Z1982 u55 55),Z3826,Z634⟩,⟨Z1023,(R (R (R Z2325 u77 77) u111 111) u125 125),Z4132,Z1023⟩,⟨Z1227,Z2904,Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1325 82),(R u124 (R u123 Z3105 123) 124),(R u65 Z118 65)⟩,⟨(R u1 Z420 1),Z1779,Z3594,(R u1 Z420 1)⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R Z2059 u112 112),Z3883,(R (R (R Z774 u77 77) u95 95) u111 111)⟩,⟨(R Z1072 u81 81),(R (R (R u51 Z2615 51) u55 55) u59 59),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),(R u124 Z1436 124),(R (R Z3227 u125 125) u128 128),(R u1 Z207 1)⟩,⟨(R u43 (R u27 Z522 27) 43),Z1850,Z3719,(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z2148 98),(R (R Z3931 u48 48) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨Z1130,(R (R (R Z2747 u113 113) u119 119) u125 125),Z1130,Z1130⟩⟩,⟨⟨Z310,(R u32 Z1502 32),Z3335,Z310⟩,⟨Z613,(R Z1903 u97 97),Z3799,Z613⟩,⟨(R u18 Z983 18),Z2223,(R (R Z4056 u48 48) u112 112),(R u18 Z983 18)⟩,⟨(R u32 Z1191 32),(R Z2800 u114 114),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨Z341,(R u32 Z1618 32),Z3495,Z341⟩,⟨Z643,Z1997,Z3837,Z643⟩,⟨Z1037,Z2329,Z4158,Z1037⟩,⟨(R u27 Z1236 27),(R (R Z2910 u119 119) u128 128),(R u27 Z1236 27),(R u27 Z1236 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 (R u27 Z1251 27) 57),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z24 65)⟩,⟨Z346,(R u32 (R Z1630 u31 31) 32),Z3538,Z346⟩,⟨(R Z720 u77 77),(R (R Z2010 u111 111) u119 119),Z3849,(R Z720 u77 77)⟩,⟨(R Z1046 u17 17),Z2374,(R Z1046 u17 17),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1343 27),Z3177,(R u65 Z129 65)⟩,⟨(R u65 Z441 65),(R u34 Z1810 34),Z3619,(R u65 Z441 65)⟩,⟨(R u32 Z783 32),(R u57 Z2074 57),Z3896,(R u32 Z783 32)⟩,⟨(R u18 Z1083 18),(R (R Z2673 u50 50) u60 60),(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1470 u31 31) u61 61),(R u63 (R u32 Z3268 32) 63),(R u65 Z233 65)⟩,⟨(R u43 (R u27 Z532 27) 43),Z1868,Z3737,(R u43 (R u27 Z532 27) 43)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2160 98),(R (R Z3952 u48 48) u112 112),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2755,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z318,(R u32 Z1516 32),Z3446,Z318⟩,⟨Z621,(R u98 Z1937 98),Z3806,Z621⟩,⟨(R u82 Z1000 82),Z2285,(R (R Z4105 u48 48) u112 112),(R u82 Z1000 82)⟩,⟨(R u32 Z1202 32),Z2872,(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1290 18),(R u57 Z2972 57),(R u1 Z99 1)⟩,⟨Z388,(R u98 Z1735 98),Z3572,Z388⟩,⟨Z725,Z2040,Z3868,Z725⟩,⟨Z1058,(R u63 (R u43 Z2394 43) 63),Z1058,Z1058⟩⟩,⟨⟨Z184,(R (R (R u27 Z1364 27) u31 31) u59 59),Z3220,Z184⟩,⟨(R Z455 u77 77),(R u98 Z1828 98),Z3639,(R Z455 u77 77)⟩,⟨(R u32 Z794 32),Z2097,Z3908,(R u32 Z794 32)⟩,⟨(R u82 Z1109 82),Z2700,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1495 u95 95) u125 125),Z3321,(R Z296 u66 66)⟩,⟨(R (R Z562 u91 91) u107 107),Z1886,Z3763,(R (R Z562 u91 91) u107 107)⟩,⟨(R u51 (R u27 Z935 27) 51),(R u43 Z2183 43),Z3965,(R u51 (R u27 Z935 27) 51)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2782,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z330,Z1536,Z3464,Z330⟩,⟨Z631,(R u98 Z1950 98),Z3813,Z631⟩,⟨(R u82 Z1011 82),(R Z2302 u61 61),(R (R Z4124 u48 48) u112 112),(R u82 Z1011 82)⟩,⟨Z1215,Z2897,Z1215,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1316 82),(R u124 (R u123 Z3099 123) 124),(R u1 Z103 1)⟩,⟨Z403,Z1746,Z3578,Z403⟩,⟨(R Z748 u31 31),Z2047,Z3880,(R Z748 u31 31)⟩,⟨Z1069,(R u63 (R u43 Z2401 43) 63),Z1069,Z1069⟩⟩,⟨⟨Z194,(R u32 (R u27 Z1395 27) 32),(R (R Z3224 u125 125) u128 128),Z194⟩,⟨Z512,(R u98 Z1839 98),Z3686,Z512⟩,⟨Z814,(R u34 Z2125 34),Z3918,Z814⟩,⟨(R u82 Z1120 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z302,(R (R (R Z1499 u77 77) u95 95) u125 125),Z3328,Z302⟩,⟨Z597,Z1898,Z3791,Z597⟩,⟨(R u18 Z972 18),(R (R u43 Z2193 43) u59 59),Z3977,(R u18 Z972 18)⟩,⟨(R u32 Z1184 32),Z2793,(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨Z335,(R Z1548 u96 96),Z3489,Z335⟩,⟨Z637,(R Z1983 u55 55),Z3829,Z637⟩,⟨Z1025,(R (R (R Z2326 u77 77) u111 111) u125 125),(R (R Z4136 u48 48) u112 112),Z1025⟩,⟨(R Z1229 u96 96),(R (R Z2906 u119 119) u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1328 82),(R u124 (R u123 Z3106 123) 124),(R u65 Z125 65)⟩,⟨(R u1 Z421 1),(R (R (R Z1796 u97 97) u107 107) u115 115),Z3595,(R u1 Z421 1)⟩,⟨(R (R Z775 u95 95) u111 111),(R Z2063 u112 112),Z3884,(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1074 u81 81),(R (R (R u51 Z2616 51) u55 55) u59 59),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R u124 Z1440 124),(R Z3229 u128 128),(R u1 Z211 1)⟩,⟨(R u27 Z524 27),Z1852,Z3721,(R u27 Z524 27)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2151 98),Z3939,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1132,(R (R (R Z2748 u113 113) u119 119) u125 125),Z1132,Z1132⟩⟩,⟨⟨Z314,(R u32 Z1503 32),Z3337,Z314⟩,⟨Z614,(R u34 Z1911 34),Z3800,Z614⟩,⟨(R u18 Z985 18),(R (R Z2249 u48 48) u60 60),Z4060,(R u18 Z985 18)⟩,⟨(R u32 Z1196 32),(R Z2802 u114 114),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨Z342,(R u32 Z1623 32),Z3496,Z342⟩,⟨Z671,(R (R Z2005 u111 111) u119 119),Z3839,Z671⟩,⟨Z1038,Z2361,Z4161,Z1038⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2911 u128 128),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1267,(R (R (R u57 Z2935 57) u59 59) u61 61),(R u65 Z25 65)⟩,⟨Z348,(R u32 (R Z1631 u31 31) 32),Z3540,Z348⟩,⟨(R Z721 u77 77),Z2011,Z3854,(R Z721 u77 77)⟩,⟨(R Z1048 u17 17),Z2375,(R Z1048 u17 17),(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1344 27),Z3196,(R u65 Z130 65)⟩,⟨(R u65 Z446 65),(R u34 Z1811 34),Z3620,(R u65 Z446 65)⟩,⟨(R u32 Z785 32),(R u57 (R u43 Z2076 43) 57),Z3897,(R u32 Z785 32)⟩,⟨(R u18 Z1089 18),(R u124 Z2690 124),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1471 u31 31) u61 61),(R u63 (R u32 Z3273 32) 63),(R u65 Z239 65)⟩,⟨Z539,Z1872,Z3738,Z539⟩,⟨Z917,(R u98 Z2161 98),Z3956,Z917⟩,⟨Z1158,Z2762,Z1158,Z1158⟩⟩,⟨⟨Z319,Z1532,Z3447,Z319⟩,⟨Z622,(R u98 Z1942 98),Z3808,Z622⟩,⟨(R u82 Z1007 82),(R Z2297 u61 61),Z4109,(R u82 Z1007 82)⟩,⟨Z1211,(R Z2881 u55 55),Z1211,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1297 18),(R (R Z2991 u50 50) u60 60),(R u1 Z100 1)⟩,⟨Z399,(R u98 Z1736 98),Z3574,Z399⟩,⟨Z726,Z2041,Z3873,Z726⟩,⟨Z1063,(R u63 Z2396 63),Z1063,Z1063⟩⟩,⟨⟨Z185,(R (R (R u27 Z1366 27) u31 31) u59 59),Z3221,Z185⟩,⟨Z486,(R u98 Z1829 98),Z3682,Z486⟩,⟨Z804,(R (R (R Z2114 u97 97) u107 107) u121 121),(R (R Z3909 u48 48) u112 112),Z804⟩,⟨(R u82 Z1113 82),Z2719,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1496 u77 77) u95 95) u125 125),Z3323,(R Z298 u66 66)⟩,⟨(R (R Z563 u91 91) u107 107),Z1892,Z3786,(R (R Z563 u91 91) u107 107)⟩,⟨(R u51 (R u27 Z937 27) 51),(R u43 Z2185 43),Z3969,(R u51 (R u27 Z937 27) 51)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2783,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z331,Z1545,Z3465,Z331⟩,⟨Z632,Z1958,Z3817,Z632⟩,⟨(R u82 Z1012 82),Z2307,Z4128,(R u82 Z1012 82)⟩,⟨Z1218,Z2898,Z1218,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1319 82),(R u124 (R u123 Z3100 123) 124),(R u65 Z115 65)⟩,⟨Z405,(R u51 (R u43 Z1763 43) 51),Z3579,Z405⟩,⟨(R Z749 u31 31),Z2053,Z3881,(R Z749 u31 31)⟩,⟨(R Z1070 u81 81),(R u63 Z2402 63),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),(R u32 (R u27 Z1399 27) 32),(R (R Z3225 u125 125) u128 128),(R u1 Z205 1)⟩,⟨(R u43 Z516 43),(R u98 Z1840 98),Z3716,(R u43 Z516 43)⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z2134 34),Z3919,(R (R Z827 u96 96) u112 112)⟩,⟨(R u82 Z1121 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z308,Z1500,Z3331,Z308⟩,⟨Z598,(R Z1900 u97 97),Z3794,Z598⟩,⟨(R u18 Z974 18),(R (R u43 Z2195 43) u59 59),(R (R Z4025 u48 48) u112 112),(R u18 Z974 18)⟩,⟨(R u32 Z1187 32),Z2794,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z336,(R Z1552 u96 96),Z3491,Z336⟩,⟨Z638,(R Z1984 u55 55),Z3830,Z638⟩,⟨Z1027,(R (R Z2327 u77 77) u125 125),(R (R Z4137 u48 48) u112 112),Z1027⟩,⟨(R Z1230 u96 96),(R (R Z2907 u119 119) u128 128),(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1329 82),(R u124 Z3111 124),(R u65 Z126 65)⟩,⟨(R u1 Z423 1),(R (R (R Z1798 u97 97) u107 107) u115 115),Z3596,(R u1 Z423 1)⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),Z2064,Z3885,(R (R (R Z776 u77 77) u95 95) u111 111)⟩,⟨Z1076,(R (R (R u51 Z2620 51) u55 55) u59 59),Z1076,Z1076⟩⟩,⟨⟨(R u1 Z212 1),Z1447,(R u63 Z3235 63),(R u1 Z212 1)⟩,⟨(R u43 (R u27 Z528 27) 43),Z1854,Z3722,(R u43 (R u27 Z528 27) 43)⟩,⟨(R u82 Z906 82),(R u98 Z2152 98),Z3940,(R u82 Z906 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2750 u119 119) u125 125),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z315,(R u32 Z1504 32),Z3339,Z315⟩,⟨Z615,(R u34 Z1916 34),Z3801,Z615⟩,⟨(R u82 Z997 82),(R u124 Z2265 124),Z4061,(R u82 Z997 82)⟩,⟨(R u32 Z1197 32),(R Z2804 u114 114),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨Z343,(R u32 (R Z1627 u31 31) 32),Z3517,Z343⟩,⟨Z713,(R Z2006 u111 111),Z3843,Z713⟩,⟨Z1039,Z2362,Z4164,Z1039⟩,⟨(R u57 Z1245 57),(R u57 Z2921 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z28 65)⟩,⟨Z349,(R u32 Z1632 32),Z3542,Z349⟩,⟨(R Z722 u77 77),Z2014,Z3861,(R Z722 u77 77)⟩,⟨Z1051,(R Z2377 u112 112),Z1051,Z1051⟩⟩,⟨⟨Z172,(R u27 Z1355 27),(R Z3199 u61 61),Z172⟩,⟨(R u65 Z447 65),(R u98 Z1826 98),Z3632,(R u65 Z447 65)⟩,⟨(R u32 Z789 32),(R u43 Z2077 43),Z3902,(R u32 Z789 32)⟩,⟨(R u82 Z1103 82),(R u124 Z2691 124),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z1473 u31 31) u61 61),Z3317,(R Z244 u77 77)⟩,⟨Z543,Z1880,Z3739,Z543⟩,⟨(R u27 Z922 27),Z2166,Z3957,(R u27 Z922 27)⟩,⟨Z1167,(R Z2779 u50 50),Z1167,Z1167⟩⟩,⟨⟨Z320,Z1533,Z3462,Z320⟩,⟨Z628,(R u98 Z1943 98),Z3809,Z628⟩,⟨(R u82 Z1008 82),(R Z2299 u61 61),Z4110,(R u82 Z1008 82)⟩,⟨Z1212,(R Z2883 u55 55),Z1212,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1299 18),(R u124 Z3003 124),(R u1 Z101 1)⟩,⟨Z401,(R u98 Z1739 98),Z3575,Z401⟩,⟨Z735,Z2043,Z3874,Z735⟩,⟨Z1064,(R u63 Z2398 63),Z1064,Z1064⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R u27 Z1367 27) u31 31) u59 59),Z3222,(R Z188 u66 66)⟩,⟨Z497,(R u98 Z1836 98),Z3683,Z497⟩,⟨Z805,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3913,Z805⟩,⟨(R u82 Z1115 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z299 u66 66),(R (R (R Z1497 u77 77) u95 95) u125 125),Z3325,(R Z299 u66 66)⟩,⟨(R (R Z564 u91 91) u107 107),Z1893,Z3787,(R (R Z564 u91 91) u107 107)⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),(R u43 Z2188 43),(R (R Z3972 u48 48) u112 112),(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2787,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z333,Z1546,Z3467,Z333⟩,⟨Z633,(R Z1979 u55 55),Z3823,Z633⟩,⟨Z1021,(R (R Z2323 u111 111) u125 125),Z4129,Z1021⟩,⟨Z1224,Z2901,Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1323 82),(R u124 (R u123 Z3101 123) 124),(R u65 Z117 65)⟩,⟨(R u1 Z417 1),(R u51 (R u43 Z1766 43) 51),Z3591,(R u1 Z417 1)⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z2056,Z3882,(R (R (R Z773 u77 77) u95 95) u111 111)⟩,⟨(R Z1071 u81 81),(R u57 (R u51 Z2499 51) 57),(R Z1071 u81 81),(R Z1071 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),(R u32 (R u27 Z1400 27) 32),(R (R Z3226 u125 125) u128 128),(R u1 Z206 1)⟩,⟨(R u27 Z518 27),(R u98 Z1841 98),Z3718,(R u27 Z518 27)⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z2145 98),Z3924,(R (R Z828 u96 96) u112 112)⟩,⟨Z1129,Z2736,Z1129,Z1129⟩⟩,⟨⟨Z309,(R u32 Z1501 32),Z3333,Z309⟩,⟨Z612,(R Z1901 u97 97),Z3797,Z612⟩,⟨(R u18 Z981 18),(R (R u43 Z2196 43) u59 59),Z4055,(R u18 Z981 18)⟩,⟨(R u32 Z1190 32),Z2795,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨Z340,(R u32 Z1617 32),Z3493,Z340⟩,⟨Z640,Z1988,Z3835,Z640⟩,⟨Z1032,(R (R (R Z2328 u77 77) u111 111) u125 125),(R (R Z4140 u48 48) u112 112),Z1032⟩,⟨Z1235,(R (R Z2909 u119 119) u128 128),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1331 82),(R u124 Z3112 124),(R u65 Z127 65)⟩,⟨(R u65 Z434 65),Z1799,Z3613,(R u65 Z434 65)⟩,⟨Z777,(R u43 Z2065 43),Z3886,Z777⟩,⟨(R u18 Z1077 18),Z2647,(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1452,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z227 65)⟩,⟨(R u27 Z529 27),Z1866,Z3725,(R u27 Z529 27)⟩,⟨(R u82 Z907 82),(R u98 Z2154 98),Z3945,(R u82 Z907 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R Z2752 u113 113) u119 119) u125 125),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z316,(R u32 Z1513 32),Z3341,Z316⟩,⟨Z616,(R u98 Z1932 98),Z3803,Z616⟩,⟨(R u82 Z998 82),(R u124 Z2269 124),Z4064,(R u82 Z998 82)⟩,⟨(R u32 Z1199 32),(R Z2805 u114 114),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨Z344,(R u32 (R Z1628 u31 31) 32),Z3521,Z344⟩,⟨Z717,(R (R Z2008 u111 111) u119 119),Z3847,Z717⟩,⟨Z1043,Z2363,Z1043,Z1043⟩,⟨(R u27 Z1247 27),(R u57 Z2932 57),(R u27 Z1247 27),(R u27 Z1247 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
