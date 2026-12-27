import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2500203 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 4094107701) (lf 12765570287955625001034) (lf 3539327)) (node (lf 3691192343) (lf 4094074909) (lf 62129454243881) (lf 131956025983066)) (node (lf 123705863938193) (lf 129207314800843) (lf 136904835801273) (lf 123705863938193)) (node (lf 7315234859) (lf 1522266157846528083) (lf 3293509) (lf 7315234859))) (node (node (lf 5033385995) (lf 1396146674501828630) (lf 53332555702301) (lf 119856968712216)) (node (lf 6789122479188201341064) (lf 175925618933792) (lf 1630362445917274154) (lf 1966192)) (node (lf 56628003266567) (lf 15906513101) (lf 3482023) (lf 56628003266567)) (node (lf 26941189316623) (lf 14832803989) (lf 3539287) (lf 26941189316623))) (node (node (lf 43433863536647) (lf 8120639541) (lf 778331) (lf 102266795671606)) (node (lf 120409073885339) (lf 127007486189767) (lf 130307833036972) (lf 120409073885339)) (node (lf 3288670217) (lf 114363102478478) (lf 3309861) (lf 3288670217)) (node (lf 3288719405) (lf 118211594469526) (lf 3457383) (lf 3288719405))) (node (node (lf 7674638256168252833928) (lf 1414163272303001642) (lf 1917155) (lf 131953878499386)) (node (lf 1812127759) (lf 14564335817) (lf 203416228479026) (lf 1812127759)) (node (lf 58827831877675) (lf 132505178595533) (lf 3424567) (lf 58827831877675)) (node (lf 132503030800529) (lf 136903762043093) (lf 3424627) (lf 132503030800529)))) (node (node (node (lf 4764852231) (lf 12685058227) (lf 121510733439179) (lf 100065222246416)) (node (lf 5838921751) (lf 103916399599773) (lf 13282160193960348811304) (lf 128657893703776)) (node (lf 123156108083344) (lf 1679437) (lf 2040033) (lf 123156108083344)) (node (lf 11879686315) (lf 14698602707) (lf 3342663) (lf 11879686315))) (node (node (lf 112711552966797) (lf 828762948696850582) (lf 123709890977997) (lf 1245208)) (node (lf 7969822190145161576584) (lf 1745101) (lf 129758144512170) (lf 7969822190145161576584)) (node (lf 10847144912192706764806) (lf 1695823) (lf 3244303) (lf 10847144912192706764806)) (node (lf 1360113478899384334) (lf 12617996333166656897094) (lf 3490139) (lf 1360113478899384334))) (node (node (lf 11678122127) (lf 136901614297269) (lf 1843297) (lf 123157516910646)) (node (lf 121506572230797) (lf 126457663258823) (lf 62129454063665) (lf 121506572230797)) (node (lf 12416524455) (lf 53331750412365) (lf 3309863) (lf 12416524455)) (node (lf 62125695688721) (lf 53332287348809) (lf 3391851) (lf 62125695688721))) (node (node (lf 1728661) (lf 103916399648939) (lf 1612345848116068390) (lf 123159127523406)) (node (lf 1288081172219478030) (lf 1663051) (lf 1675405039931916340) (lf 1288081172219478030)) (node (lf 10994520702001000833034) (lf 114912858284177) (lf 3391803) (lf 10994520702001000833034)) (node (lf 3691421747) (lf 123709622509721) (lf 3375481) (lf 3691421747)))) (node (node (node (lf 92919001391241) (lf 16443220149) (lf 120960977617050) (lf 123154966773776)) (node (lf 118209782161559) (lf 103915929829532) (lf 132506789404841) (lf 128658296356966)) (node (lf 1482921) (lf 6241787981) (lf 3187075) (lf 1482921)) (node (lf 11879686285) (lf 6241853525) (lf 3457359) (lf 11879686285))) (node (node (lf 1140973579) (lf 100617260679318) (lf 123709890928797) (lf 119857237147676)) (node (lf 6107144219) (lf 56630687899719) (lf 62129722712109) (lf 6107144219)) (node (lf 127005875364007) (lf 12322848423588720623630) (lf 3408159) (lf 127005875364007)) (node (lf 96218744414351) (lf 119311441748167) (lf 3318163) (lf 96218744414351))) (node (node (lf 44533509398543) (lf 136901614280857) (lf 12986944728738332016672) (lf 136351656640566)) (node (lf 6936696433977169445004) (lf 5973286983) (lf 1657386792259289136) (lf 6936696433977169445004)) (node (lf 11879653513) (lf 62128917192783) (lf 3359023) (lf 11879653513)) (node (lf 7583703081) (lf 66526426882073) (lf 3309933) (lf 7583703081))) (node (node (lf 1466523) (lf 103366643826842) (lf 128108608413863) (lf 136353267253326)) (node (lf 270361) (lf 50033081278475) (lf 2039929) (lf 270361)) (node (lf 129204361732267) (lf 123709085556881) (lf 3375425) (lf 129204361732267)) (node (lf 102816619602099) (lf 123709622493337) (lf 3219847) (lf 102816619602099)))) (node (node (node (lf 1812062219) (lf 31339772796951) (lf 53332555817045) (lf 1179664)) (node (lf 101715094462601) (lf 3825606689) (lf 1117024664621220008) (lf 131957099724906)) (node (lf 56628003282983) (lf 14832738507) (lf 3326211) (lf 56628003282983)) (node (lf 15906218125) (lf 14832804051) (lf 3342675) (lf 15906218125))) (node (node (lf 5301723147) (lf 3825655833) (lf 6510338127) (lf 1277980)) (node (lf 6107389979) (lf 12027664488512367419398) (lf 132507057873101) (lf 6107389979)) (node (lf 1384489) (lf 114912858300559) (lf 3178789) (lf 1384489)) (node (lf 96768768688270) (lf 972895731106496662) (lf 3162467) (lf 96768768688270))) (node (node (lf 6493974569610265067656) (lf 33539064487979) (lf 1859683) (lf 119859250413626)) (node (lf 8117414157133615890572) (lf 7047159881) (lf 7852417075) (lf 8117414157133615890572)) (node (lf 8560118009301034123400) (lf 53331750363153) (lf 3309875) (lf 8560118009301034123400)) (node (lf 132503030849709) (lf 53332287234073) (lf 3457393) (lf 132503030849709))) (node (node (lf 10537345173) (lf 1548349) (lf 127558852591782) (lf 136353804124246)) (node (lf 794657) (lf 12175328519691929477130) (lf 1693419988130136120) (lf 794657)) (node (lf 128654538801323) (lf 8855378520966094717072) (lf 3547567) (lf 128654538801323)) (node (lf 1482805) (lf 136903761928345) (lf 3408255) (lf 1482805))))) (node (node (node (node (lf 1006706695) (lf 4094074901) (lf 12765570287955625000986) (lf 83572547584016)) (node (lf 5838675991) (lf 4094009373) (lf 66527500755017) (lf 136354072559706)) (node (lf 123705863905425) (lf 119860593524939) (lf 1121530463204868280) (lf 123705863905425)) (node (lf 4094042157) (lf 120410953392339) (lf 3342661) (lf 4094042157))) (node (node (lf 5033517067) (lf 1396146674501730326) (lf 12839352759550854397980) (lf 123155503644696)) (node (lf 7969714099905612644488) (lf 178126521466952) (lf 1630361895557480490) (lf 2031736)) (node (lf 56628540137479) (lf 15906611405) (lf 3514795) (lf 56628540137479)) (node (lf 25841409253391) (lf 9003002018649834406036) (lf 3211609) (lf 25841409253391))) (node (node (lf 5301985295) (lf 8120639529) (lf 6376054863) (lf 113261912113206)) (node (lf 14698373275) (lf 127008023060679) (lf 131957301805228) (lf 14698373275)) (node (lf 7046832169) (lf 114363102445710) (lf 3326245) (lf 7046832169)) (node (lf 3288719401) (lf 1777753) (lf 3211625) (lf 3288719401))) (node (node (lf 1237141) (lf 1414163272303001626) (lf 1892455) (lf 136351925076026)) (node (lf 1288081172622163990) (lf 15638077641) (lf 2007157) (lf 1288081172622163990)) (node (lf 58827831894059) (lf 114912858316945) (lf 3506487) (lf 58827831894059)) (node (lf 1080961229026328744) (lf 119311441764505) (lf 3178869) (lf 1080961229026328744)))) (node (node (node (lf 2617434119) (lf 12685090997) (lf 121510733373595) (lf 102264245534736)) (node (lf 47832446984199) (lf 103916332548268) (lf 13282196222757367775272) (lf 131956428636256)) (node (lf 368681) (lf 5436448843) (lf 1974497) (lf 368681)) (node (lf 12684992683) (lf 1744981) (lf 3293515) (lf 12684992683))) (node (node (lf 112161729937549) (lf 101167352135846) (lf 123709890977949) (lf 100066027552796)) (node (lf 7969822190145161560200) (lf 14228750536) (lf 129758144315562) (lf 7969822190145161560200)) (node (lf 100617059377319) (lf 44535523139599) (lf 3490073) (lf 100617059377319)) (node (lf 1360112928808026126) (lf 12617996333166656897046) (lf 3178845) (lf 1360112928808026126))) (node (node (lf 13825605775) (lf 101717107875993) (lf 53332555800657) (lf 126456051843126)) (node (lf 121508719763613) (lf 126458200129735) (lf 1657386792527921232) (lf 121508719763613)) (node (lf 11342766217) (lf 62127843434573) (lf 3162411) (lf 11342766217)) (node (lf 3288702993) (lf 66526963769431) (lf 3457387) (lf 3288702993))) (node (node (lf 1269911) (lf 102816351084699) (lf 1612345298024710182) (lf 126457662455886)) (node (lf 1318945) (lf 50033081294923) (lf 136905641074869) (lf 1318945)) (node (lf 10994736874783114616842) (lf 132506252353743) (lf 3522875) (lf 10994736874783114616842)) (node (lf 3959857203) (lf 136903762043081) (lf 3424633) (lf 3959857203)))) (node (node (node (lf 110511187435657) (lf 9002857885867424759956) (lf 120960977551514) (lf 126453501706256)) (node (lf 14429905047) (lf 4094107697) (lf 136904835915977) (lf 131956831289446)) (node (lf 1482925) (lf 7315529805) (lf 3195139) (lf 1482925)) (node (lf 15906250925) (lf 7852466261) (lf 3490127) (lf 15906250925))) (node (node (lf 3154255887) (lf 1515577) (lf 123709890863261) (lf 123155772080156)) (node (lf 50031738724379) (lf 56630687948871) (lf 62129722466349) (lf 50031738724379)) (node (lf 100067236446375) (lf 12322848423588720590862) (lf 3440927) (lf 100067236446375)) (node (lf 792729753094504590) (lf 119311441649815) (lf 3375457) (lf 792729753094504590))) (node (node (lf 97316511015053) (lf 136901614182553) (lf 15101305049) (lf 1490998)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 16175177905) (lf 8117288054694580748428)) (node (lf 15637815465) (lf 53331750412305) (lf 3457327) (lf 15637815465)) (node (lf 7583703057) (lf 66526963769429) (lf 3342701) (lf 7583703057))) (node (node (lf 1728667) (lf 103366643761306) (lf 127008828350631) (lf 1687630)) (node (lf 6509830169) (lf 58829174300683) (lf 66528306077785) (lf 6509830169)) (node (lf 129205167038635) (lf 132505178579089) (lf 3440961) (lf 129205167038635)) (node (lf 12282405043) (lf 136903762026649) (lf 3416479) (lf 12282405043)))) (node (node (node (lf 2885804043) (lf 31339772698647) (lf 53332555817037) (lf 100065759117336)) (node (lf 119307280507017) (lf 175925887434800) (lf 1925227) (lf 136355146301546)) (node (lf 56628540153895) (lf 15906480331) (lf 3350935) (lf 56628540153895)) (node (lf 8707709976289488486540) (lf 14295916693) (lf 3408215) (lf 8707709976289488486540))) (node (node (lf 43433863536651) (lf 8120639543) (lf 794719) (lf 131953073193006)) (node (lf 10404369013426366930954) (lf 12027736546106405347334) (lf 132507057873069) (lf 10404369013426366930954)) (node (lf 3288670247) (lf 114912858267791) (lf 3195173) (lf 3288670247)) (node (lf 96768768655502) (lf 118761685926038) (lf 3309923) (lf 96768768655502))) (node (node (lf 7674566190327676371080) (lf 33539064487963) (lf 7181492323) (lf 123157785346106)) (node (lf 2214813719) (lf 14027399367) (lf 203417436569682) (lf 2214813719)) (node (lf 1400875) (lf 62128917192721) (lf 3326259) (lf 1400875)) (node (lf 97318524493969) (lf 66526963769369) (lf 3482023) (lf 97318524493969))) (node (node (lf 99516339658901) (lf 4094124085) (lf 127008761233574) (lf 1753174)) (node (lf 6509830173) (lf 120410416455883) (lf 1693419987324829752) (lf 6509830173)) (node (lf 128655344107691) (lf 1728595) (lf 3178821) (lf 128655344107691)) (node (lf 3825639475) (lf 9150562459341049888920) (lf 3441023) (lf 3825639475))))) (node (node (node (node (lf 1543626759) (lf 7852236853) (lf 12765570287955624935450) (lf 85771570872336)) (node (lf 3691175943) (lf 11658617006051033448476) (lf 66527500754985) (lf 1785946)) (node (lf 123156108116120) (lf 128656686547147) (lf 3129438) (lf 123156108116120)) (node (lf 7315267629) (lf 14430150867) (lf 3162439) (lf 7315267629))) (node (node (lf 95118293082253) (lf 1396146124410372118) (lf 12839366271999003951132) (lf 131951596797976)) (node (lf 7969822190145161576596) (lf 1679561) (lf 129207851638955) (lf 7969822190145161576596)) (node (lf 10846928735012546469894) (lf 15906480269) (lf 3547567) (lf 10846928735012546469894)) (node (lf 1360113478899417126) (lf 1761367) (lf 3359067) (lf 1360113478899417126))) (node (node (lf 81605370723237347941498886) (lf 8120639513) (lf 778327) (lf 117659958689846)) (node (lf 119859250954395) (lf 127008023109831) (lf 1974385) (lf 119859250954395)) (node (lf 7046897705) (lf 113813011087502) (lf 3162407) (lf 7046897705)) (node (lf 3288719377) (lf 53332287348821) (lf 3309929) (lf 3288719377))) (node (node (lf 1269909) (lf 1414163272302936090) (lf 1612345848116297798) (lf 1523770)) (node (lf 1288081172622163982) (lf 14027399305) (lf 8121131093) (lf 1288081172622163982)) (node (lf 58827026554891) (lf 123709085573321) (lf 3522871) (lf 58827026554891)) (node (lf 1466419) (lf 123709622509769) (lf 3342709) (lf 1466419)))) (node (node (node (lf 4764917767) (lf 16443187381) (lf 120960977617098) (lf 113259361976336)) (node (lf 12282175639) (lf 103916332548252) (lf 13282196226605859799080) (lf 136354475212896)) (node (lf 160532187676712) (lf 6241755211) (lf 16644964576) (lf 160532187676712)) (node (lf 15906218155) (lf 6241820755) (lf 3342667) (lf 15906218155))) (node (node (lf 112161730035853) (lf 101167352135830) (lf 121510733455517) (lf 102265050841116)) (node (lf 1269787) (lf 1630279) (lf 129207784521898) (lf 1269787)) (node (lf 127005338443943) (lf 44535523106831) (lf 3244315) (lf 127005338443943)) (node (lf 97318524510375) (lf 12617996333166656798742) (lf 3244381) (lf 97318524510375))) (node (node (lf 13825851535) (lf 136901614297257) (lf 12986944728738600517664) (lf 128655075131446)) (node (lf 121506572181645) (lf 1646665) (lf 1657386792527921200) (lf 121506572181645)) (node (lf 15637749927) (lf 53331750412361) (lf 3244331) (lf 15637749927)) (node (lf 7583703085) (lf 53332287348761) (lf 3178861) (lf 7583703085))) (node (node (lf 1466519) (lf 846779546229620890) (lf 128108608643271) (lf 128656685744206)) (node (lf 270365) (lf 58829174317131) (lf 16645005492) (lf 270365)) (node (lf 10994736881380184383498) (lf 123709085573265) (lf 3277117) (lf 10994736881380184383498)) (node (lf 3959873587) (lf 119311441666201) (lf 3449251) (lf 3959873587)))) (node (node (node (lf 109962438246537) (lf 1499191) (lf 120410617757850) (lf 131951059927056)) (node (lf 84628054252200188107210772) (lf 4094107681) (lf 136904835915945) (lf 136354877866086)) (node (lf 12081004712) (lf 7315628109) (lf 3227907) (lf 12081004712)) (node (lf 12684992653) (lf 7852499029) (lf 3539279) (lf 12684992653))) (node (node (lf 5301739535) (lf 3825655861) (lf 995415378645057692) (lf 131951865233436)) (node (lf 3959644171) (lf 47834057990151) (lf 1639370194860736556) (lf 3959644171)) (node (lf 126455515512999) (lf 12322848423038629232654) (lf 3490079) (lf 126455515512999)) (node (lf 96768768688294) (lf 118211661586583) (lf 3490145) (lf 96768768688294))) (node (node (lf 97316511015049) (lf 1116994424628740264) (lf 15101305041) (lf 113262180548666)) (node (lf 8117414157133615939732) (lf 5973352521) (lf 1085497268139327664) (lf 8117414157133615939732)) (node (lf 12416524425) (lf 62128917192781) (lf 3522863) (lf 12416524425)) (node (lf 91882494582086001678942224) (lf 53332287332377) (lf 3285391) (lf 91882494582086001678942224))) (node (node (lf 1728691) (lf 846779546229620890) (lf 127558852821190) (lf 119861129461846)) (node (lf 270353) (lf 58829979607051) (lf 66527500640313) (lf 270353)) (node (lf 129205167055019) (lf 123709085524113) (lf 3506497) (lf 129205167055019)) (node (lf 12550840499) (lf 123709622395033) (lf 3359103) (lf 12550840499)))) (node (node (node (lf 5033287691) (lf 30239992635415) (lf 53332555816989) (lf 102264782405656)) (node (lf 119309428007061) (lf 175925887434784) (lf 1630362445917470794) (lf 1917034)) (node (lf 30239724199943) (lf 13758980237) (lf 3416479) (lf 30239724199943)) (node (lf 1433647) (lf 14832836821) (lf 3424599) (lf 1433647))) (node (node (lf 3154239495) (lf 66524279136297) (lf 6376087639) (lf 136351119769646)) (node (lf 12550643867) (lf 12027736550504451858438) (lf 130307900154029) (lf 12550643867)) (node (lf 3825541159) (lf 113813078204559) (lf 3227941) (lf 3825541159)) (node (lf 96218677297294) (lf 972895731106496662) (lf 3342691) (lf 96218677297294))) (node (node (lf 7674638256168252850316) (lf 33539064422427) (lf 194620672491619) (lf 126456320278586)) (node (lf 2214813711) (lf 14564270279) (lf 203417436569650) (lf 2214813711)) (node (lf 32438747504683) (lf 101553310987325458780586000) (lf 3359031) (lf 32438747504683)) (node (lf 132503030849705) (lf 103972048106303450790821912) (lf 3539313) (lf 132503030849705))) (node (node (lf 117108525703317) (lf 4094124077) (lf 1908841) (lf 123159932829786)) (node (lf 6509830169) (lf 129206509478091) (lf 16712016089) (lf 6509830169)) (node (lf 3288703019) (lf 5839167571) (lf 3195205) (lf 3288703019)) (node (lf 4094074931) (lf 1794139) (lf 3473791) (lf 4094074931))))) (node (node (node (node (lf 2617368583) (lf 12416622771) (lf 12765570287405265141786) (lf 95667175669776)) (node (lf 5838659591) (lf 103916399665309) (lf 66528037642313) (lf 126458870415456)) (node (lf 123156108116112) (lf 128657491853515) (lf 2040049) (lf 123156108116112)) (node (lf 7315365933) (lf 14698586323) (lf 3211591) (lf 7315365933))) (node (node (lf 112710479126669) (lf 101717107859607) (lf 123709890978005) (lf 136349643374616)) (node (lf 7969822186296669536392) (lf 1745097) (lf 129758144512202) (lf 7969822186296669536392)) (node (lf 10847144907794660253702) (lf 8707854109071898132620) (lf 3383707) (lf 10847144907794660253702)) (node (lf 1360113478899417102) (lf 48934106587159) (lf 3391835) (lf 1360113478899417102))) (node (node (lf 113811198713999) (lf 101717107974297) (lf 778319) (lf 119858981978166)) (node (lf 1286173) (lf 117661570236615) (lf 62129722695729) (lf 1286173)) (node (lf 11879653543) (lf 1712209) (lf 3211559) (lf 11879653543)) (node (lf 7583703087) (lf 66526426882133) (lf 3342697) (lf 7583703087))) (node (node (lf 1466517) (lf 1414162721943142426) (lf 1612345848116297766) (lf 119860592590926)) (node (lf 1288081172622131214) (lf 15638143177) (lf 8121131061) (lf 1288081172622131214)) (node (lf 58827831861259) (lf 132505178595529) (lf 3359035) (lf 58827831861259)) (node (lf 32439284441139) (lf 136904298930391) (lf 3252619) (lf 32439284441139)))) (node (node (node (lf 4765048839) (lf 12685058197) (lf 990912328639266970) (lf 119856431841296)) (node (lf 14429659287) (lf 103916332482716) (lf 132506789404873) (lf 1835104)) (node (lf 1417385) (lf 7315497035) (lf 3162371) (lf 1417385)) (node (lf 12685025453) (lf 7852433491) (lf 3359055) (lf 12685025453))) (node (node (lf 1171471) (lf 101167352037526) (lf 121510733389981) (lf 113260167282716)) (node (lf 3959660571) (lf 47834058006599) (lf 62129722712141) (lf 3959660571)) (node (lf 127005875314855) (lf 12322848423588720623686) (lf 3359007) (lf 127005875314855)) (node (lf 97318524477583) (lf 12617996332616565440534) (lf 3342685) (lf 97318524477583))) (node (node (lf 1187857) (lf 136901614297241) (lf 12986944728738600452128) (lf 131953610063926)) (node (lf 121508719730829) (lf 5436416071) (lf 1657386792527724592) (lf 121508719730829)) (node (lf 12416589993) (lf 62127843434569) (lf 3309867) (lf 12416589993)) (node (lf 3288670225) (lf 66526426882121) (lf 3244397) (lf 3288670225))) (node (node (lf 1728663) (lf 103366643826858) (lf 128108608643239) (lf 131955220676686)) (node (lf 6509830173) (lf 58829979639883) (lf 16443408564) (lf 6509830173)) (node (lf 102816082665643) (lf 132505178595473) (lf 3350935) (lf 102816082665643)) (node (lf 1378133375436881971) (lf 136903762043033) (lf 3187075) (lf 1378133375436881971)))) (node (node (node (lf 109962438312073) (lf 31339772796967) (lf 1810525) (lf 136349106503696)) (node (lf 84628054252200188107210760) (lf 4094042145) (lf 1117020816129196200) (lf 1884262)) (node (lf 1368103) (lf 14027432139) (lf 3293443) (lf 1368103)) (node (lf 15906349229) (lf 14564368595) (lf 3342673) (lf 15906349229))) (node (node (lf 3154239499) (lf 3825655849) (lf 1008927826794610844) (lf 136349911810076)) (node (lf 6107127819) (lf 56630151012359) (lf 1639371844329504812) (lf 6107127819)) (node (lf 126456052383911) (lf 114912858300615) (lf 3522847) (lf 126456052383911)) (node (lf 792729753094504590) (lf 118761685926086) (lf 3514795) (lf 792729753094504590))) (node (node (lf 114908697043081) (lf 1531963) (lf 1013430876934635680) (lf 117660227125306)) (node (lf 8117414155484147122316) (lf 7047094345) (lf 7852548179) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 62128917192777) (lf 3211569) (lf 15637881001)) (node (lf 97318524526737) (lf 66526963769417) (lf 3375473) (lf 97318524526737))) (node (node (lf 945853788618670228) (lf 102816283967642) (lf 127558852821158) (lf 123159664394326)) (node (lf 6509830161) (lf 12175328513094859710474) (lf 1693419988130267192) (lf 6509830161)) (node (lf 102266259734699) (lf 132505178546321) (lf 3522881) (lf 102266259734699)) (node (lf 12550856883) (lf 136904298930329) (lf 3383707) (lf 12550856883)))) (node (node (node (lf 2885902347) (lf 1396146674501828646) (lf 53332555767837) (lf 117657945423896)) (node (lf 119309428007049) (lf 175925887369248) (lf 1630362445917470762) (lf 136355548954736)) (node (lf 56628540203047) (lf 14832771277) (lf 3449251) (lf 56628540203047)) (node (lf 26941189349415) (lf 16443482325) (lf 3490135) (lf 26941189349415))) (node (node (lf 5301723143) (lf 3825639449) (lf 6376087631) (lf 1425454)) (node (lf 14698127515) (lf 118211393167559) (lf 132507057627309) (lf 14698127515)) (node (lf 3825606697) (lf 114363102478534) (lf 3260709) (lf 3825606697)) (node (lf 1450033) (lf 118761685827734) (lf 3424615) (lf 1450033))) (node (node (lf 7674638256168252850312) (lf 32439015923739) (lf 1884387) (lf 128655343566906)) (node (lf 2214780943) (lf 15638012103) (lf 203417436438578) (lf 2214780943)) (node (lf 58827026571307) (lf 123709085573325) (lf 3408183) (lf 58827026571307)) (node (lf 132503030849681) (lf 123709622509781) (lf 3391859) (lf 132503030849681))) (node (node (lf 1237015) (lf 4094124061) (lf 66528037642343) (lf 126458467762266)) (node (lf 88521223381137) (lf 129207314784459) (lf 16712016057) (lf 88521223381137)) (node (lf 4094009387) (lf 6107619411) (lf 3227973) (lf 4094009387)) (node (lf 7852171315) (lf 51133398212635) (lf 3506559) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x181e0e981c70c0d 0x1a961a88439065d 0xd02170c2e10555 0xb6c1a046a7868e) (w 0xcc0d346a9868a 0x14be2fb852e8d57 0x11fc34646ad8ae2 0x17dc2b846af8d0e)) (q (w 0x1ace05c80e28d63 0x11c35ac3630681 0x15de29285768d6f 0x14d415085230ae9) (w 0x1ae605682708aeb 0x15cc2f5c5ed0bd5 0x1aee05c865a8ae7 0x15421f6c3ed0555))) (q (q (w 0x10ec22845518bee 0x16ca35fc0f90d7b 0x17d428246c18a5e 0x17dc2f445278a4e) (w 0x1b162fb85f48d87 0x1144363c5050b66 0x159e2fb85668d93 0x11ac2e0c5210b81)) (q (w 0x1b1636285e88d97 0x1032361c6c30ab9 0x53424c46cd8602 0x1b4618b82e08d9f) (w 0xda415546d38686 0x149429b46d586c6 0x173e2f385ce8daf 0x15fa36cc4b50a7a)))) (q (q (q (w 0x12d615184b50b9e 0x6922e7c1750379 0x71c15046db823e 0x1b7e2ff85048dbb) (w 0x14dc28285250c01 0x1b8613f86348a6f 0x1b8e14e827f0c61 0x8b2372c08d0459)) (q (w 0x2e407246e780fe 0x1b4e36983448dd3 0x4bc23c81570455 0x1bb60b181a68dd7) (w 0x1bbe07c80f50c21 0x114427ac4f509a1 0x15c42d985d70542 0x1bce1b683428de3))) (q (q (w 0x125a37ac23b043d 0xaaa37bc2df08e2 0x1be616d82c906c2 0x39a35cc2790d71) (w 0x15c2079c0f30102 0xe5c36846fb8ace 0x1bf609884768da3 0x16422dac5b70b69)) (q (w 0x16dc2c945918bb6 0x147e28f85608b27 0x15a22b0c5f70b49 0x169629885698be6) (w 0x1bfe05e80bf0cb1 0x150c151851b0b05 0x1c0e1b282aa8e03 0x1c0a382c2c5067d))))) (q (q (q (q (w 0x17ec28247038852 0xfb61f183ec8bf7 0xaaa383c5210aa5 0x111433d470986be) (w 0x15762fb855c8e17 0x14cc2cec5ed0b39 0x14ca387c3ad0e1b 0x176c2fe47118a3e)) (q (w 0x6a42a9c5050aa6 0x155629285548e27 0x89238ac1310461 0xf2c328471783da) (w 0x14d238cc6490c8a 0x8ec34645238a46 0x15ec15145358c92 0x43428d85428e37))) (q (q (w 0x14742ef84de8a37 0x9cc038826e8a3b 0x1c76363844e8a87 0x12aa38fc3890775) (w 0x1b64086472182ea 0x1c8e0f682628db3 0x163e2d985f70b1d 0x166c2fbc5f30b4d)) (q (w 0x1c9609884788b37 0x18e2393c1310379 0x1ac42fa472984fe 0x11a22fac505053e) (w 0x15d407346b188fe 0x1cb622d86888e57 0x1cbe31980b10cf9 0x12fe1b084bf09a9)))) (q (q (q (w 0x1cc61f183850775 0x39a2ffc5b70bfd 0x7dc11645378a6e 0x176239ac08d0e67) (w 0xdec20a45218a42 0x17862f685e08bb3 0x95239bc317060d 0xc1212ac10f0226)) (q (w 0x1ce620884150632 0x19fa39dc1f704e1 0x157a33fc647023e 0x13ea39ec5df0be6) (w 0xd1c1a1473f8bd2 0x81c10582708e83 0x1d162f7850e8e87 0x1d1e08680010a72))) (q (q (w 0x13e23a4c15f02ca 0x17cc2ef474b89ca 0x1d360b181aa8bbf 0x23a7c23b0d35) (w 0xb2a287c5110a1e 0x14461a2834105b6 0x5ea3a8c45b0945 0x7b4110417b8312)) (q (w 0x8e411d86268ea7 0x198c0b1863c8eab 0xd9e1b382aa8c7b 0x15aa3abc1ed04cd) (w 0x47c23545258a4a 0x30c1c484148ad7 0xfb404783b88eb3 0x1d6e06184108773)))))) (q (q (q (q (q (w 0x6e22e5c5db0b95 0x6e22edc18b031e 0x17cc2e4475d828e 0x1d7e29282608b93) (w 0x1052381c4270e05 0x71430a47618602 0x1d8e0ce81c70c76 0xf041dd82dd0591)) (q (w 0xf9415f83be8ecb 0x16fe2f685be8ecf 0x17b609a81490459 0xaaa3b4c2c50689) (w 0x10a4206476b8852 0x1dbe1ce82aa8edb 0x10423b8c3190821 0x1b441df477380d6))) (q (q (w 0xf7c1f282aa8da3 0x1dd61cc82aa87cb 0xeda3b5c4270ed5 0xd943844777866e) (w 0x17b62f682308e13 0xa8c00087450af5 0x79e0f387468af7 0x1142380c7010219)) (q (w 0xc0419f474586b6 0x1dc63b884148ef3 0x8b2239c47308bd 0x17cc298477b83e6) (w 0x141436284f88be7 0x1b1e363844c8d8b 0x15ea3bec5f70bf1 0x11e2175c2eb05e2)))) (q (q (q (w 0x10323bfc2e305b6 0x1c440734781860a 0x17cc2d347838442 0xfd41f882aa8b4f) (w 0x394360845087e3 0x38a2f9c03506a6 0xe0c1814785815e 0xb141e047878556)) (q (w 0x1d763ae81bc8f13 0x522fcc5f90a09 0x16320aac0a502aa 0x417b85190ade) (w 0x1e2e17d86b485ef 0x132a3c6c7110441 0x1c3c071478f86a2 0x124423b470f8112))) (q (q (w 0xd342284791825e 0x1e560a381348f27 0x17fe28285ff0b3d 0x160c1514797875a) (w 0x167e2db859e8b07 0x18023cbc0890f2d 0x141413387998a4a 0x15962bc85648f37)) (q (w 0x15e628282210c02 0x38a3cec2cb067d 0x11fc232479f8112 0x15fe2bf82a28f43) (w 0x11ea3d1c2c708e9 0x99a367c4750d9e 0xbfc3b642678172 0x1e9605c84048edb))))) (q (q (q (q (w 0x12d22c0c5810545 0x16dc2d444b5830a 0x1e663cc85048b53 0xe8a3d3c0890441) (w 0x1e6413147a980fa 0x15ce2b9829c8f33 0x1df6282877d0805 0x3923d5c2b30d49)) (q (w 0x8e415047ad806a 0x3ce21d80f28f5f 0x1aca398c08f0e61 0x111c2f946b38882) (w 0x145e28b80008be7 0x228cc5190001 0x145400045138a26 0x145629c810c8003))) (q (q (w 0x43229cc53b0219 0x14fc086453b8a7a 0x4362a0810c8a7b 0x1412151c57d0545) (w 0x17f4282453f8c02 0x14ae2db852a8a0b 0x16122a0c5ef0b71 0x17bc2a2457d8bde)) (q (w 0x152e2f7854a8a8b 0x14e2289c5f10a25 0x17c415145398be2 0x62f380008547) (w 0x15fa29dc5e70a75 0x175429e457f8bce 0x16162d8858a8a7b 0x160228bc5b10a2d)))) (q (q (q (w 0x15bc2ad45818b62 0x14662b785188ab7 0x1e7a2b7c14d0ded 0x3dc2f9458b888a) (w 0x16de22287968b63 0x101c1d780e10669 0x14142fb859d0b22 0xa722dcc5f90bf6)) (q (w 0x121438045d584fe 0x1bc2f644838906 0x9c40c581788bcf 0x17c603985ef84ee) (w 0x1e722f9c5270ae1 0x21c28c45fd85f6 0x15ea37bc0e70c03 0xa82380c2b5055e))) (q (q (w 0x148c07147978be6 0x15dc14e479f8dbe 0x1ece2f9829c8f63 0xefa3dac18d0985) (w 0x79437347b780fe 0xad415782ea8f73 0x14e42e18488855f 0x170e1c38410856b)) (q (w 0xeea3ddc06b0775 0x162415d47738ee6 0x2b420945898a32 0x1efe1bd83ba8f7b) (w 0x174a2f3c0750bcd 0x3f414e45d38a36 0x1f0603783b681fb 0x123c23a47c3877e))))))) (q (q (q (q (q (q (w 0xb0c23a448f8586 0x1f1e16184788f8b 0x1f26188830d065d 0x10423e5c21903dd) (w 0x16b421147cd817e 0xbfc253457f8afe 0x7417c45ad8972 0x12d23e7c333065e)) (q (w 0x11fc26584d1062a 0x1f4615683be896b 0x5623e9c51b0b8d 0xb7c23b40118022) (w 0x15c4150415988f6 0x1f5e03984128fab 0x1db621482ff0eda 0x17c23ecc2b30751))) (q (q (w 0xb0c3e145f180ea 0x1efe03f87be8fb7 0x104a3eec2e90825 0x1e040398305860a) (w 0x2a403180aa8f03 0x10bc21682aa8fbf 0x12b419187b4885f 0x15340b547b5894e)) (q (w 0xe24208453b8a76 0xfac1f082aa8a9b 0x1f8e24984748fc3 0x1e8a3e2c4930f89) (w 0xb823d1c47505ba 0x1032170c39d063e 0x14642c647e58fae 0xccc3e78039007e)))) (q (q (q (w 0x178426d458d8566 0x11f423a47cf8bf6 0x1fa60fb82308fcf 0x84427747eb8126) (w 0x1404237822e89df 0x17fc1bf87d88a03 0x1f6618f82aa8bff 0x1f923dec4170f79)) (q (w 0xb1423a47b58f6a 0xcfc16e879c8fdb 0x1fc61cb86cc8fdf 0xaaa3f9c2fb0fc9) (w 0x6340bb47f585fa 0x1fde39882aa831b 0x1fe60ea85390aad 0x136c27081ff09d1))) (q (q (w 0x1fee16287c283ff 0x104a3fec3010f69 0x3415d47ff885e 0x1f0a400c3ab0752) (w 0xe743f847c3857e 0x200e160833e8fe3 0x1f5e18087d70d99 0x146a402c08f0775)) (q (w 0x119a403c1cd03a2 0x39a08dc4850236 0xc643b744858112 0x1b7c2d484049013) (w 0x1ad617e86b49017 0x1aca1b0c36106cd 0xc643ba43678112 0xf0419e840e8eeb))))) (q (q (q (q (w 0x1cc0358788901b 0x20461e187fa901f 0x204e23a82e70d9d 0x4ca3f1c2c10fc5) (w 0xc841554815828e 0x13ec26482a08643 0x16d42f5857108a2 0x114636f85fb0a4e)) (q (w 0xea2264c37f0755 0x166c1d7481786fe 0x118240cc37f0802 0x160a40dc33f05fa) (w 0x9920f7c1ef0ab6 0x54c24c42658a4a 0x152c0b6455b85ce 0x9fc2fa481d8a2a))) (q (q (w 0xf0419e8414903f 0x91432848218712 0x20960ba82769047 0x1452413c0b50a31) (w 0x145a414c1c10386 0x10c4155482b816e 0xc4c25b482d8866 0x9ec11f829c905f)) (q (w 0x7040e1810c847f 0x1ade17e86b69063 0x20ce139820904ed 0x6e20d7c1af1029) (w 0x5d4139481583be 0x1d7409b81bc906b 0x20e600e82f6906f 0x5ee0dd817b0379)))) (q (q (q (w 0x11da41dc1df0375 0x166c1d4483d825a 0xc6c181459b880e 0x4da181c4ad0952) (w 0x4b40da483f829a 0x3540ca802a9083 0x1104072402b81a6 0xb0415548438162)) (q (w 0x14d41f78622908b 0xe7420848478472 0x16fc23348498556 0x213627185029097) (w 0xa42427c43b0d1d 0x214e0c788518412 0x105420983990fb1 0x1cdc1a147d985b6))) (q (q (w 0x1b4636883428e6f 0x1d1a42ac3890ec9 0x1dc4424485782fe 0x2166098822e9093) (w 0x11d423d814d0265 0x216e0f6821e8267 0xf0242ec0730775 0x211c324485f80e6)) (q (w 0x21861b78610908f 0x636256818d094d 0xd02431c2c508f5 0x4ca3ecc3450fb2) (w 0x4643a34865858a 0x15540d241198242 0x1ebe0e387ae8243 0xb143b486d10f11)))))) (q (q (q (q (q (w 0xe5c1d886d28da3 0x219e17484a28ed3 0xefa434c2c508f1 0x130a16fc2e705be) (w 0xf0c3e842e7832e 0xeec16188488fa3 0x9e439d48498782 0x21b6036822a90d7)) (q (w 0x1d4116486f845e 0x47c343487180de 0x21d616e82ca90e7 0x21de254831b0959) (w 0x21e602180330c19 0x14da43dc2b30665 0x21cc324487d8086 0x21fe04483aa90e7))) (q (q (w 0x220632a80af0c5d 0x220e33080af0c69 0xcc2442c0890f05 0xb9c139488786a2) (w 0x14fa173c8770952 0x145c2a7475f8ebe 0xb1a0b4c1691113 0x82c137488b82b2)) (q (w 0x53c0a481b4911b 0x5bc2ed8272911f 0x2236103888c9123 0x1882449c41d0c71) (w 0x125a44ac68307b6 0xbbc197449785be 0x224e4498684865f 0x225e27384830d2d)))) (q (q (q (w 0x11da136c06d04d9 0x5d4181489988fa 0x226e0ba84ac8607 0xa9e15282a70869) (w 0x9c244ec8930d1d 0x227e061841500ea 0xdc61b883750555 0x1332450c351089d)) (q (w 0x4c05148a388fe 0x1f2e0fd87ca914b 0xaaa453c2ef0809 0x58c24f437786ee) (w 0x22ae24a84769153 0xd02456c3010681 0xa3a457c36d008e 0x1412146c28d0226))) (q (q (w 0x202a147c45b0d96 0xf4431140b38166 0xf3434646cb8796 0x187a313c6cb0c4e) (w 0x101a365c67707b6 0x1b2c33c480b86fe 0xbbc34e46278c4e 0x54c0a681ba8cf3)) (q (w 0xa9418386a8829b 0x105c208889c8d97 0x22ce03d80aa9163 0x1e9245ac39f09dd) (w 0x111443f47a58882 0x132621e84c890ff 0x1ba23d6c4470f59 0x111424246e98882))))) (q (q (q (q (w 0x22de21d86de890b 0x17f22ffc43f0bfd 0x10f42cd45fd854a 0x225e27288968b37) (w 0x16e237bc4450ded 0x111c2c645b9888e 0x205e21e88168b1b 0x221a1f5c3eb0f85)) (q (w 0x10e445048878872 0x10f621e88189143 0x11600085290089 0x1042294c40b060d) (w 0x116c2334819882e 0x22ee18087d89173 0x186245ec471107d 0x6ea45fc67306a6))) (q (q (w 0x1d92460c02f022e 0x1182461c22d00ea 0xacc34b48c582e2 0x1b2c16548c78ce6) (w 0x11dc0ac84988597 0x1a5c23f86a282b3 0x1b2e097886e8933 0x4920bbc1770951)) (q (w 0x1f4c24548c98a8e 0x166e1bf859a8fa7 0x130a465c1f30455 0x11ea466c4a910ee) (w 0x132433b488b9116 0xbbc25148cf8cfa 0x234e0b881b491a3 0x9c246ac31b0981)))) (q (q (q (w 0x7c408a48d780d6 0x14f629e856c91b3 0x104a2b6c47f09ed 0xa2446c48db8182) (w 0x160a46ec27704e6 0xb743b748df900e 0x9ba3b7c3bb0782 0x64c25448e183ee)) (q (w 0x14e446448e3919a 0x239617484149193 0x8aa473c0930459 0xdec40c48e98262) (w 0x223444781149033 0x1b7c2c98334911f 0xedc204833e91d7 0x19ac08f864291db))) (q (q (w 0x224040861e91df 0x187404186568c3f 0x186c041864491e3 0x48429f461f8c3e) (w 0x194408f86948243 0x23ce04482228c8b 0x6a40d2801b10ad 0x23de0e3829e91eb)) (q (w 0x23e611c80f10539 0x134e25484d311c5 0x19a2192c3250985 0x167c46748fb8086) (w 0x193408f8690919f 0x78a47ec1a90dda 0x5440f148ff829e 0x1e5a0a8c05d00b6)))))))) (q (q (q (q (q (q (q (w 0x1b41dd47978476 0x91407e490180ea 0x23340cb854281fb 0x2162481c1750952) (w 0x2416098886d90da 0x4a21ebc3d70f25 0x1e4e0d281a7000e 0x9c2483c4911079)) (q (w 0x21b2484c0bd03ea 0x1bf4098815902ae 0x21b600581268dfb 0x53623b814d02b1) (w 0x11dc0ac815710dd 0x4c427f886e82b3 0x242e119886e89ff 0x22b2486c11710dd))) (q (q (w 0x15143c948ad805e 0x56c43347938a2a 0x127e2e5849e90cf 0x219e13b88670825) (w 0x143a487c1f704ed 0x4b44554911816a 0x996132853e9157 0x1ece21d80f90f65)) (q (w 0x244e25c82fd0955 0x12e625c82ff0955 0x17f248ac02f0375 0x10a43f9491786be) (w 0x6ce08b81b29233 0x6da48dc0850a1d 0xd5446f41b782b6 0x247601781b691bf)))) (q (q (q (w 0x1452274c38f09d1 0x7b43cc491f8a8a 0x11ac169848c9243 0x244428a446b88ce) (w 0x1d7e0b1875e891b 0x1382491c5710535 0x1174274c4dd09d2 0x145428d85410bca)) (q (w 0x117427384dc8a83 0x145a2ddc5bb021a 0x122a492c03d006e 0x61c26784cd05ae) (w 0x168c1ee448b8306 0xdcc1bb42a38546 0xdde03f86b286e7 0x29a1eec45b09c1))) (q (q (w 0x174c25b40a78026 0x17e42e484a28b47 0x4ac43745d388b6 0x24a62e3846a924f) (w 0x826104820b0455 0x18aa105c9251061 0x62c148492b8476 0x2ea0c5c27104ee)) (q (w 0x18fa000c0010a5a 0x45c0d080bb8376 0xa82296c1bf005e 0x1e342c5492d839e) (w 0x14f4142478d8112 0x12f625e84aa850b 0x229ec2350a29 0x11e2497c039007e))))) (q (q (q (q (w 0x75c0dc4931892a 0x186a49ac16f1267 0x6ea30dc7551046 0x17d2411c1db0256) (w 0xe9c2014937838e 0x1fd425349398b52 0xbde18682f6894f 0x1e7a389c11f0e25)) (q (w 0x1fd636386df1272 0x24e630b823b0c11 0x160a49dc5811061 0x24ea20fc421083e) (w 0x2e43fa44218482 0x24ee05c879e8feb 0x904121827d0219 0x8cc117493d8b02))) (q (q (w 0x24fe0d482a1022e 0x19d633a80890c8d 0x1012421c5231085 0x17e438e85f70616) (w 0x2e432049418836 0x251601380d29287 0x6aa31ec63d0d35 0x71c3cb45538aa6)) (q (w 0x20a42a28128928f 0x252e12581149293 0x145a0aec15d034d 0x24ac31b494d8036) (w 0x190c11d86709257 0xfcc03e80a4929f 0x207e07d881e87e7 0x34a09ac14b0269)))) (q (q (q (w 0x1e3a0cac28b032a 0x15ea3c7c2ad0fce 0x58c13347e786fa 0x2dc17a840684cf) (w 0x25460c4811485eb 0x3924a9c11f1171 0x58c34c4955815e 0x1ba433249578cc2)) (q (w 0x256e021865492b3 0x1b22077c0ef0f09 0xf6c331478586a2 0xf3433d43db8c3a) (w 0x2274363495d8c52 0x2586365845e92bf 0x39c07180431101 0x25664ac86849103))) (q (q (w 0x258e33280b90d09 0x257a4b2c813077d 0xb144b2495f8892 0x19940b1869c92cb) (w 0x204c3ed86ce92cf 0xb141df47db858a 0x1cfe293873e92d3 0x2343bd496b88fe)) (q (w 0x25b6180818c8ef7 0x195a3dac2ff0f69 0x5a4b7c61d079a 0x5e02c805d05ca) (w 0xc9202cc3190a51 0xa1c48441998332 0xc96221887a85cb 0x3ba197c43f065d)))))) (q (q (q (q (q (w 0x110417a40ef8876 0x10ee03688d685eb 0x22121ebc43907ad 0x11143874439888a) (w 0x42e085848a8887 0x23aa222c44710f9 0x10fc453448b887e 0x14a62d687b4887f)) (q (w 0x5e2387c3530661 0x126439f41798312 0x65e0cb88cc8f6b 0x196a3dac7b50d41) (w 0xa3a32bc6570796 0x19ec34e8697118e 0x21f61e5867a90f7 0xab43db48858d1e))) (q (q (w 0x229e05782628f6f 0x235e33289550c71 0x5ea32bc6570cc5 0x7dc47348eb822e) (w 0x255607b87449213 0x6924b8c0930e3d 0x9143144973838e 0x11c165834292eb)) (q (w 0x7dc04985ec92ef 0x25ee224850c92f3 0x2824bec0750461 0x19ea4bfc07901fe) (w 0x26061e183cb0776 0x2441ed86b31129 0x3fc068409180fe 0x22560ba890e8d67)))) (q (q (q (w 0x8fc39f827d0905 0x149c2b8824501fa 0x17d449e82a081fb 0x149c2b8805106b2) (w 0x8fe009805a80a3 0x1cc41f687c30555 0x1f0e00e880a86b3 0x202e08680051299)) (q (w 0x205c04382b10af5 0x21f4363493d8992 0x7ba43ec449113a 0x1f3c27082cf09ce) (w 0x1a5c22d837f0752 0x106420d869d0cf6 0x1b7c2cf86c70d92 0x7be44285fb0bc2))) (q (q (w 0xa721eec37f07b9 0x9e416785f50842 0x19ec39d837f0752 0x1b1c36484190836) (w 0x149c2b886df0b3e 0x25e431f8449110a 0x7be22481ee8843 0x108444a821504ae)) (q (w 0xa840c1829c8843 0x1b142b8841b112e 0x225e29386c70e7e 0x8cc2f9886b0539) (w 0x108634284211212 0x168c0c383ff04c9 0x90c22d88a90946 0x225c34e86970482))))) (q (q (q (q (w 0x17e42e4866512ce 0x24b22f9c6c70836 0x106c028486b8486 0x199430c89590832) (w 0x1b7c36386c90a46 0x2442f3898080a3 0x146c017815c9153 0xd0c2c185811062)) (q (w 0xb3c46382410486 0x199440b8897055a 0x155420c841b068e 0x14fc36386c90b3e) (w 0x1420aec3cb0dbe 0x2274117813512fe 0x199407e86290892 0x1a5c36384190836))) (q (q (w 0x19ec04988970466 0x22a2496c63f02ba 0x57433d86df0a46 0x576210892d0c7e) (w 0x231c1a1804700a1 0x167c1a38817055a 0x5741e586df0d92 0x12fa454c4210cf6)) (q (w 0xd6408a849703be 0x1dec461892700a2 0x3f444b86290466 0x1b1c20c841b0d2e) (w 0x22a44bd80930cca 0x135207ec42102ba 0x197c08a81d90976 0xf6c37c828f048e)))) (q (q (q (w 0x120a1acc2ad0cba 0xa740c1825b1282 0x13cc26f81eb0542 0x149c2b883d308d2) (w 0x1a5c2fd85e10b7e 0x24c1e183bf055a 0x4ac2b783590466 0x1d44be88e7022e)) (q (w 0x26041df837b070a 0x22a404980fd0786 0x3f64bd815d0842 0x5760ee812b0369) (w 0xea207ec0fd0d09 0xe1633d8359918e 0x116c20b85c910cd 0x1a7436385f903ee))) (q (q (w 0xd62210c0fd0d2e 0x1044209837b0602 0x1b1c36f84170b3e 0xd6607e84210cf6) (w 0x3f436384170a99 0x25c4442435986b2 0xf0c07e84218892 0xf0c210435986b2)) (q (w 0xa7412185a28843 0x1274273825902c2 0xba43e784e10946 0xc44208841306f6) (w 0x15c42f085c9082e 0x17e436386c908b6 0x199434e85270bf6 0xe12241c4c50d2e))))))) (q (q (q (q (q (q (w 0x104c1bd83010712 0x1b1c2cf84170822 0x3f41ac84830dbe 0x3f607e842112f6) (w 0x257a1acc361067d 0x2f443e4361817a 0x19ea1c2c0fd12f2 0x2461e589810122)) (q (w 0x242241c5f30d09 0x1b7c29184830bce 0x25ec26283850c7e 0x95c0f786848123) (w 0xe161b080fc83df 0x3f410a87bb03dd 0x3f403983850786 0xd1c4bb887a83df))) (q (q (w 0x8a408b86c900a2 0x1c404888970466 0x14607e81ef00d6 0x144048c23311cd) (w 0x3f40388685112e 0x1ac039898080a3 0x14607e805103df 0x1994394896704c9)) (q (w 0x6e401788d6870b 0x17d413281bf02b6 0x1b7c33285230e52 0x2b405f83850c7e) (w 0x14607e80510186 0x12b41e0833d0371 0xc0c035807309a6 0xd821c2c97902ea)))) (q (q (q (w 0x1442248385110a 0x3f406180fd08be 0x1a5c3e1893c86c3 0xc4407286850832) (w 0x1b24291859f0b52 0x19ec05686df0d8e 0x24444b438581fa 0x1a1407e838500e2)) (q (w 0x235a048c0fd03de 0x4342ab81d5124a 0x5f40fd82430a72 0x17d43cc829d009e) (w 0x1b3439488bf04ca 0x19942b88523082e 0x149c36f86c70d92 0x10840568073017e))) (q (q (w 0x131402883610122 0x14607c80fd12f6 0x2052048c45b11a1 0xdbc1a140fd808e) (w 0x7be02886a283ab 0x1a120fdc3c30775 0x111c33943618882 0x10863bb840c870b)) (q (w 0x1f92220c45b0f41 0x24c42a431b8636 0x120e1c4875a888f 0xf9224bc2ff0fc9) (w 0x134e42784bf85f6 0x134c20683b1067d 0xe243b943b1870a 0x213a1d8c70b0762))))) (q (q (q (q (w 0xe0c38443e587ca 0xec41af83e50842 0xd84385884f070a 0x23b415f82aa86bf) (w 0x213c213842908a6 0xd7a1c2c35f070a 0x1c2c1c2884f08aa 0x47c37a435f86c2)) (q (w 0xe160f486f486c3 0xd8632783610d25 0x18ea1d8c1910059 0xd7c293436186c2) (w 0x19cc21f868487cb 0x3b430244218d3a 0xd430c442781ea 0x115607c86688853))) (q (q (w 0x18c2269c0f90d11 0x47c2a944f381da 0x3e433e452786be 0x199c1a886808a9b) (w 0x155e07a860c8aa7 0x15be07c80ed0c65 0x18e22d1c2410a29 0x10c29345f381da)) (q (w 0x18ee09689308c0b 0x1b3614e82790a85 0x1be6349811f0c9d 0x181634986050c9d) (w 0x1df2385c0f90d19 0x24c118477386be 0x38e1af80e28eef 0xea2073c35f01cd)))) (q (q (q (w 0xd7c22643a986be 0x3961af80e4889b 0x1012074c35f01d1 0xd7c201440586be) (w 0x10061af84008807 0xeb2227c35f089d 0xd7c1d743ad86be 0xeae1af83aa875f)) (q (w 0x1bc2203c35f080d 0xd7c19846f186be 0xcce1af83328663 0x14da19ac35f0669) (w 0xd7c395453786be 0x1df61af87828e57 0x1d12363c35f0d8d 0xd7c2bc474586be))) (q (q (w 0x1b161af86c48af3 0x17ea29fc35f0a7d 0xd7c2fc45fb86be 0x1b7e1af86de8bf3) (w 0x1e6a282c35f0a09 0xd7c3cf478386be 0x1e7e1af87c88f37 0x1b223ddc35f1001)) (q (w 0xd7c05946c986be 0xa3e1af828e8167 0x1c723e1c35f0f9d 0xd7c3cc471d86be) (w 0x1e5e1af87968f33 0x17d23afc35f0ebd 0xd7c2e945f586be 0x4861af81208ba7)))))) (q (q (q (q (q (w 0x1c4a3e4c35f0fe9 0xd7c4a0471386be 0x9961af82648f9f 0x251a3fac35f103d) (w 0xd7c49b480186be 0x207e1af8920902b 0x25aa3dac35f0f69 0xd7c387484f86be)) (q (w 0x1cfe1af873e8e1f 0x14242ac35f1101 0xd7c3c2405186be 0x11461af84508f0b) (w 0x2552433c35f1275 0xd7c0f7487b86be 0xd7e42186de83df 0x18fa421c5a90dbd))) (q (q (w 0x167c1d6487d8372 0x1c3638683ae9103 0x39a41fc83f0369 0x1f843fd4897806a) (w 0xd8e38283631153 0xcca0cdc16f0335 0x1b0422747b78f6e 0xf541ec85828d83)) (q (w 0xf66482863e87ab 0x23dc14e88bf8466 0x6d4462888a9187 0x7cc47348c583ae) (w 0x113c18a84ce83e7 0xd561aa85b30bae 0x66a46bc0430665 0x3920cdc289004a)))) (q (q (q (w 0x30446e48ed815e 0x24b61c6857a9243 0x215a0d2c13d0349 0x69c00f800b027a) (w 0x155407380e50352 0x1e2242bc2010dae 0x92c00849318712 0x113a008c12f0922)) (q (w 0x5143e944918b1e 0x6960d287928b1f 0x15dc1508857053d 0x15dc2aa893e8f27) (w 0x215e36b853e8fa7 0xf94491493781d2 0x24ee0b187829247 0x6f425484730685))) (q (q (w 0x1aaa49ec175008e 0x1cdc1a241c98392 0x1cde098847a8d57 0xb9e25484bb05cd) (w 0x205a25dc37f0ee5 0xdfc203493f8b3e 0x251e22d869a9283 0x3924a6c1a90c7d)) (q (w 0x4522cac5950dae 0x1982128c25304a2 0xdfc1d7425383da 0x16562ca833092ab) (w 0x19023eac3e50fa9 0x23f647e865d0e26 0x19624afc37f0805 0x1754319496b887a))))) (q (q (q (q (w 0x105c22749778cb6 0x26160f287a69307 0x1eea4c3c1750d99 0x133a3ddc57d06fe) (w 0x148427a498983a6 0x24ca27ac5050faa 0x71c3ea452182e2 0x147628e85f89267)) (q (w 0xc0a4c5c04301d1 0x1ec429f498d88be 0x10ce21989448f63 0x446088811303c5) (w 0x6d2089c5cb0a09 0xbec4224137826e 0x211636a83410686 0x1af24a2c35b089d))) (q (q (w 0x50c15a46bd86a2 0x263e2c986de856b 0x264614482870229 0x19341bf82ef080d) (w 0x23f2326c6470c86 0xf242c148fd8aaa 0x220436f4993878a 0x1d1a4cac2b31103)) (q (w 0x50400181830406 0x39c04b82a1012a 0xd0c16e88088007 0x3b42ea40958682) (w 0x506123894a812f 0x1a12001c0030539 0x28c33d807f087a 0x20b42158013057e)))) (q (q (q (w 0x10cc1f88457082e 0x22bc174811500f6 0xdb40238343055a 0x4c016805a80f7) (w 0x81c03b42038632 0x1b410942dd814a 0x24f414682dd0132 0xb416ec05b060e)) (q (w 0xaac1cf83a1022a 0x80c261876b0eea 0x11c4578319012a 0x1b7a21ec07b06da) (w 0xdfc1d488098b3e 0xfc433d878b09e6 0x10f422b83c307d2 0x11c1a182ad00f6))) (q (q (w 0x44c251407b86da 0xfc444680a48227 0x19ea21ec6b702ea 0x115c1e183e90b36) (w 0x454032843d00b2 0xba427980c500d6 0x11c1a182ad115e 0x115a251c36d015a)) (q (w 0x102c17d859b87e2 0x205c33a83ac8817 0x1ade11d8662875b 0x1dec3c5c8090759) (w 0x19ec013805b013e 0xab41e183e907e2 0x22bc20580470686 0x8fc416488d86da))))))))) (q (q (q (q (q (q (q (q (w 0x223422b80c98192 0x1ec20584a3022a 0x1ee02388af06da 0x31403580650879) (w 0x115c02c81150192 0x1661b68047115e 0x4543bd84430ca5 0xc7402d867b013e)) (q (w 0x1641e183e907e2 0xd0c15688af015a 0x16603d836d008e 0x1dec032c5b70ca5) (w 0x16c33d809f022a 0xf0c1f483f1063a 0x11c1a182ad115e 0xe8416e40c986da))) (q (q (w 0x10d40168775073e 0x8fe18c80470406 0x22cc16ec2330fa9 0x130c11f882d0026) (w 0x32422b8319022a 0x1ec1b688af00b2 0x6fc0ed81d703be 0x10ac101876a80b3)) (q (w 0xdb417d83f108ae 0x22bc02381d700b2 0x1961e1806480b3 0x8bc08b89670241) (w 0x26c04f854300ca 0x16c1568189031e 0x19ec0df834302a2 0x19631f83e906da)))) (q (q (q (w 0x6bc23c88fd0a7d 0x1ee01781bf011a 0x118436787b50d45 0xf0c03d80a10466) (w 0x26e1fb855b07ea 0x118429f847b11f9 0x19c04e822d035e 0x6fc2a1807b0136)) (q (w 0x1ee01783f70ab6 0xa4403c80bd0865 0xfc403d818f0516 0x19419e817900aa) (w 0xbf418e81110c7e 0x19602c83f10a16 0x1ee4b5827f0535 0x26e31887a50c59))) (q (q (w 0x205c32c84f30dc5 0x79403d84e1074e 0x314119809900ee 0x15c42fd85e10b3e) (w 0x1b7c2d4809b07ca 0x2cc27985f480ef 0x29403f896b04fe 0x1b7c2d4809b00ee)) (q (w 0x63c254854308b2 0x54402d81930312 0xe84398867b0762 0x6fc41687750556) (w 0xc64183841705d2 0x23fa03bc2ad08ae 0x1e402d80ab0322 0xcf403b82a70026))))) (q (q (q (q (w 0x19422b850b00b2 0x23412a407786da 0x1ee05580a311fe 0x1ec1d080790869) (w 0xc6403b834300aa 0x19428584570a12 0x14fa032c05906da 0x45c0d480778aaa)) (q (w 0x1ec03380998462 0x23fc12a863f011a 0x4c02d87df005e 0x1424215876b0762) (w 0xbec1f8850b08ae 0x1640df836d00ca 0x8c4038841480b7 0x9543ca808d0bce))) (q (q (w 0x1dac3ef82c111fe 0x1f94285850908a6 0xdb41a0833f00aa 0x952032c05b00b2) (w 0x19c05488ff0132 0x6fc229807b00c6 0x1ee31f850b0a12 0x25841f483c30f15)) (q (w 0x78c47f814708ee 0x19ec43a83270326 0x115c1f483f10ab6 0x15402982ad00f6) (w 0x14241a0833f005e 0x16c02c836d0a16 0x2e4330405380ca 0x7428740558d02)))) (q (q (q (w 0x16e0f6878280b3 0x8dc13e848d01c9 0x17d436b8085046a 0x19629f85370faa) (w 0x246c131827b0a29 0x244429e407b81c2 0x79c03d879b0af2 0xfc03dc53f0a4a)) (q (w 0x9f411b80998072 0x15c414f82a100ca 0x96414e406587ca 0x26e09d813f043e) (w 0x27606185f10e71 0x1aa204fc0ff1149 0x51c2e740a18602 0x2632059c1750372))) (q (q (w 0x5d40ed80471082 0x91c08a40c58166 0x3fe02183348193 0x1212088c2e90f79) (w 0x19ca0a3c0890e1a 0x17ea0a8c68f110e 0x9e42fa41799096 0x6460ec81148313)) (q (w 0x5760f8815d036a 0x64e07c80f10c45 0x180a0d7c72d0d0d 0x20641d541b9879a) (w 0x78e2fd859d0d8e 0xb20f3c2b312a9 0x107438e402d863a 0x80e0e386a083e3)))))) (q (q (q (q (q (w 0x8fe33288ed0c71 0x45212ac8570dd1 0x1b220a4c1490e86 0xc5c1a1429b868e) (w 0x1ee43cc42a7868a 0xdec1d443078f36 0xc661e5844c862f 0x1dea18ec1c712ad)) (q (w 0x7840084327848e 0x786191831a8023 0xeb2029c10300a5 0x13c4028431b874a) (w 0xb9e0ba82e680a3 0x23ca1cfc4f10f69 0x6fc48a43a18a5a 0x1aa41908340874f))) (q (q (w 0x20e04186208643 0x5e21d6c95d0d91 0x3920bcc687035e 0x191a1d8c4030b4e) (w 0x3521e6c6210102 0x91433140d5832a 0x54c42041958c3a 0x2e432a4153907a)) (q (w 0x19e434243f78cce 0x19cc35081510807 0x3dc1a9871c82a3 0x102e35b864081ef) (w 0x10ce327823b0d3d 0x17d221ac7850d3d 0x10c337443d83a6 0x114e39486648887)))) (q (q (q (w 0xea20c8c1dd0321 0x23442c44a38566 0x13840f2871489e7 0x192a29ec45908be) (w 0xbc19a455b8112 0x188e1a886608b4f 0x98400f817d0a75 0x210c21f453b84c6)) (q (w 0x11061598440887f 0x183a318c1630cd9 0x250c323460f81ea 0x19e607686348cdb) (w 0x10d633884350d19 0x113c35f83c9083d 0xc2c189849c889f 0x51409e84668617))) (q (q (w 0x3c41f88602828b 0x116c32e46a98dde 0xf2c36446b78cbe 0x1b8e0b186da8d9f) (w 0x5b2374c5930669 0xdac3b1470d8a9e 0x3d430a436b86da 0xfd41b284568c2b)) (q (w 0x11d427e881286cb 0xe1c21787cc87eb 0xdfc05c84068e53 0x1cc642b80e48e5b) (w 0x1dd60e280330f25 0x1a123bdc3970145 0x1b24467478b86fe 0x55c46c47958dbe))))) (q (q (q (q (w 0x14fa0abc22f0462 0xe6c3bd47758eea 0x1e96061890e8ef7 0x1ed6037806b0ec1) (w 0x1ee641288511069 0xeba3dec0890a6d 0x13d436447df9012 0xbc0a344f5838e)) (q (w 0xe842424147855a 0x15dc36b85650542 0x65e0cb84a88743 0x204e16282a70555) (w 0x10fe344843f0cd1 0xba420b84910661 0x1032248c4150822 0x14bc17485b31306))) (q (q (w 0x124405680e50b2a 0xc4e18986d88923 0x2043cd825b0441 0x1c522cac53f0aca) (w 0x3ec0f84207840e 0x7c628c83d481f7 0xad21eac23b0f61 0x4c43f446d985ae)) (q (w 0x20f609880509033 0x210e0dd88bd0685 0x15e2425c18f111d 0x21463cd87b104b6) (w 0x6d4474884b04dd 0x143c2e6484b8262 0x240c284c7096e 0x22e40d58121003a)))) (q (q (q (w 0x14142e0853f0aaa 0x61622d8113061e 0x1342187c98f065d 0x225a197c4f70532) (w 0x48225bc0350f6e 0x1c6a2e6c265052e 0x98220dc4190836 0xa640f6885b033e)) (q (w 0x204314419f852e 0x2cc4488114852f 0x17d23dbc1751066 0x21d633086e10cf2) (w 0xd3c26882990e7d 0xd3e1f285d7090e 0x19cc243c0430e61 0x184e07a86128e63))) (q (q (w 0x180a326c58b0c99 0x150a446c0f501e2 0xbc4203489782e6 0xabc19842f1816e) (w 0x7b411a853a855f 0x76446948a5827e 0x181e303894c9167 0x29a370c6e10cc1)) (q (w 0xe2439c40a787f2 0x21761f4885c87f3 0x15e245ec61b0fa9 0x116c24f48cf83da) (w 0xf2c341449f8a0a 0x1c5433a48d38cfa 0xa3c32e48d980fe 0x11fc45c48fd8cbe))))))) (q (q (q (q (q (q (w 0x1d06017874091ff 0x1b1a46fc35711bd 0x1e1432a490f882e 0x24ea48ac6610cb6) (w 0xfc074493b83da 0x250e40484c8927b 0x3944a5c01d1281 0xb3c20d850f016e)) (q (w 0x250c04386c90d8e 0x253636f85a90a46 0x115a4aac0790145 0x1f4066895786e2) (w 0x63e0c7828a819b 0x20b401380570b35 0x334051428b8026 0x187a013c02707e2))) (q (q (w 0x1f72066c07f12d2 0x235426a459b8856 0x11c1b783411086 0x43c0b781368c3f) (w 0x8ec2b984f6826f 0x3b4058848689ef 0x884436821e8ae7 0xdf41ca87c28fbb)) (q (w 0x1eee3dd841a872b 0x150216bc2d70afd 0x6e430847c384fa 0x1f4e03f87d28373) (w 0x5b2421c23b0539 0xf2c228486d8302 0xd6c4c448d58476 0x2586499866092bb)))) (q (q (q (w 0x25ae1b6810308ad 0x7224c1c8850d45 0x8aa4c4c6a112ce 0xf8c369498d8466) (w 0x260c27d43b38766 0xa544c2827087c7 0x75c0cd498584f2 0xabe15783328337)) (q (w 0xd62199c21b0fa9 0xc043fd82c50fe2 0x1fc60bf881c86b3 0x1d8240ec27f114d) (w 0x1fc03780e3015a 0xbfc3c38410914f 0x1fec17087048f0f 0xa841d380e685c3))) (q (q (w 0x1b4a1d3c5770dae 0xf7e16287fb07be 0x392369c0c31129 0x1f52382c039016e) (w 0xef244ac1d301ea 0x119427082ad06f6 0x15d62ba80e4932f 0x13ec27c84e70569)) (q (w 0x266e21584569333 0x23ba204c4090edd 0x24b41d5476f8086 0xb142db867a925b) (w 0x24c49845b7855a 0x267617487e49263 0x154a43bc8770555 0x267e36386c9083a))))) (q (q (q (q (w 0x15c447b84330f61 0x253c49949a187ca 0x10c3c949a38cde 0x268c4d2c1c70a7e) (w 0x10401d850e934f 0x96413786608077 0x20a401d81ab02b6 0x87c3cb81e503fa)) (q (w 0x193c37c869f0866 0x17ec28f89a3134e 0x268413c85050e0e 0x6ac00f80e48077) (w 0x20a4418891b124a 0x148c1b0822303fa 0x26843cb851f0e0e 0x1be42fd85050dbe))) (q (q (w 0x10cc34f864f033a 0xfb436a881a8083 0x18944b482c5072e 0x20433d878912ca) (w 0x193c29b848500fe 0x14521b0c6df0a46 0x88c10f891b03fa 0x70c1b081a1006e)) (q (w 0x1e5c28f81c10ec6 0x1a7c32785fb1342 0x1b42020c0410866 0xd8633d81fd80fe) (w 0xf2400c80090b11 0x250c29b879b0fbe 0x934493458986fe 0x643cf857a8dab)))) (q (q (q (w 0xbac2458401080e 0x1d8e1bf83cf078e 0x106a40dc59f03cd 0xb4418748319236) (w 0x135220dc44b0836 0x43e08781dd0982 0x162c01780ad0f6d 0x1c4407141dd890a)) (q (w 0xb7c3e3444b8442 0x1fec1f787da85bf 0x13564c788d68983 0x12a3e3c289112d) (w 0x1ec2059c0b3018a 0x202c47640c58dc2 0x148c0f5817d027e 0x1e6413280c510ea))) (q (q (w 0x18d433086df0f36 0x1b22062c6790dc2 0x3120f5c881065a 0xcf40bd40c59106) (w 0x1de2132c7370262 0x1bb20a3c8bb028e 0xbc3a6407780ee 0x1d341058120865b)) (q (w 0x1a2a105c5050e0e 0x116c34c46358a12 0x9e14580268cf3 0xd24159879f0e39) (w 0x14642a48993024e 0x2d401f81eb0a2e 0x164c222879b0a6e 0x169440e46e18dbe)))))) (q (q (q (q (q (w 0x164c15745a581de 0x202e1a382af8dbe 0x14c02f828b00b9 0x7b4225405386da) (w 0x1ec202fc66100aa 0x9740d3428b8d72 0x39443ac29f0d73 0x14fc29185770aaa)) (q (w 0x142c37748838dbe 0xa740e98938912f 0x235e29f85770bea 0xe5c1cd81550ef5) (w 0xe5e388822482ab 0x51c24283470d81 0xf241e2857e828f 0x164438e86bf0f3e))) (q (q (w 0x1afe1f285b30a0a 0xd3410281830569 0x1b1439f87b30faa 0x54215ac0f90d9e) (w 0x255c30c4151931e 0xfa42f980f5105a 0xa9407580f10c52 0x3e434746c18552)) (q (w 0x1fda360c6c10e23 0x17cc1dd8069013e 0x1b04078862907da 0x1fde07a86188d83) (w 0x1a405146c18d82 0xaac07a86190026 0x34a051c3f101d6 0x3d430c805700e6)))) (q (q (q (w 0x1dec1cd84570be6 0xfc407580a30732 0x29410684ec80af 0x142403e84310f52) (w 0x15c1f880eb0be6 0x4c4aa85f280af 0xfc407582ab0fee 0x3c4314401380ae)) (q (w 0x1ac2009c01300af 0x5a203ec84f0fa2 0xbbc468849d0302 0x13e426c82208147) (w 0x2f439d40a58476 0x9f414186650c72 0x144c2a340d384f2 0x1e6410c879a8303))) (q (q (w 0x17c3c68360841b 0x17e02a866103da 0x124210cc4170975 0x61424f428386a2) (w 0xacc37486de830b 0xe6e2b2853e8733 0x163a129c2530c9d 0xa8435e820105b2)) (q (w 0xb662b885b3053e 0x210a103c20710b1 0x20c2218c7230df6 0x148c2da870507ae) (w 0x13e61e186c689b3 0x14b410d828b01c9 0xa2e36f85230666 0xd24198830d0e39))))) (q (q (q (q (w 0xb622c7c6df0b26 0x133e26884cf030e 0xcd601f82b70669 0x9ec13e813b0ff1) (w 0x1af642187970dea 0x14fa374c4870c7d 0x75c37746fb8f26 0xe6e1cd885a83af)) (q (w 0xe8a2c3c5130b0d 0xe8e20b889d0706 0xece36883b30ff5 0x196a161c2c30555) (w 0x18fa03bc68900ee 0x3e4343477b82f6 0x1f4607c865a8f1b 0x6ec0de814f12a1))) (q (q (w 0x23e04786c0829f 0x233a0ddc42b0f99 0x1f020dec81f052a 0x18fa14ac767057e) (w 0x11c31f40fd81fa 0x1b0640f8652857f 0x15a3b3c1df0c7d 0x3d449c408f811e)) (q (w 0x1bee0e386fa8f83 0x1da61df87690781 0x1dca3fbc0890ea5 0x1c723b9c79b0f7e) (w 0x15f415d47bf86a2 0x23ac11242bb8e36 0x14fc29b8565005e 0x1c004828e8afb)))) (q (q (q (w 0x7c01081128e37 0x213e04482249063 0x18fa468c1d90c7d 0x8cc3d8416f82de) (w 0x2246448863e91d7 0x1a0a31dc63b0c7d 0x7ac29b44c98992 0x23b613e81a483d7)) (q (w 0x18fa4aac27d053d 0x1edc31f495783ba 0x167405283aa8f6f 0x24fa052c5eb0a3e) (w 0x3922f5c8b7129a 0xc4449648b79062 0x167c16780090032 0x22043cd85370d8e))) (q (q (w 0x250c3ca867d0dbe 0x24b64c3863e8f2b 0x167c40b82cf0f75 0x1eee36f86c70d92) (w 0xe407280210731 0x1e7c1a684a30fce 0x21c36b859d0b22 0x17ec28286c70d92)) (q (w 0xd3615989950a7e 0x1f52251c89b0c7d 0x49a44dc233037e 0x1aec33e493f8302) (w 0x250441c80e48d77 0x1b7c2d485230f9e 0x229614988a4929b 0x2d449b49658ea6)))))))) (q (q (q (q (q (q (q (w 0x49c2a385130072 0x7b43a98225047a 0x261a093c53f0aca 0x294264423d8d5a) (w 0x8f40ee44c98b3a 0x13ec361885a83bb 0x22438b423d88fa 0xacc3cf858c89f7)) (q (w 0x264a2c6c8a106a2 0x1eec2c487cf0c02 0x4de0ec81368b3b 0x76633587850d25) (w 0xbcc192803f0af5 0x1eac1a8858d0f3e 0x115a179c8a10566 0x1f7c1e180db0432))) (q (q (w 0x1b7c2cf80eb102e 0x252c12a421986fe 0x1924320866d0b3a 0x1aea192c6df0b52) (w 0xc94044858b0b12 0xc9633d86df0a46 0x24122bdc14f10b1 0x247c3ee458d849e)) (q (w 0x6ac18e81a88c03 0x4c4103857a863b 0x1c7419584048af7 0x1fc017857a8657) (w 0x1b7c291879b01ca 0x19ac05c86648cd7 0x7b435e466d8d0a 0x1a8c26c86528d5b)))) (q (q (q (w 0x148c072879b0656 0x17dc4b1868f0dbe 0x12da195c66d0bf2 0x19d41a984b78786) (w 0x60c46786bd1332 0x8ec1eb81ed1086 0x1964341864700ca 0x118c336832b0cfa)) (q (w 0x16d42c98523098a 0x14fc2b285770dbe 0x1c440ce83e50bd2 0x122e006848a8657) (w 0x10c36f852312b1 0xcae388832b0c7e 0x139413d84f70251 0x160c41485470912))) (q (q (w 0x146428785130b8e 0x3fa244c1c30016 0x161428b82f9001a 0x360d5825f0b76) (w 0x15ea12fc50b0655 0x231406442f98096 0x460988011120a 0x7f2064c50b0a99)) (q (w 0xbdc4a041fd805e 0xf4368867b0976 0x16a403f802f006e 0x2e436f886704aa) (w 0x1674430834085ef 0x1b4433d894105d2 0x1fc01780370066 0x17e443382550bee))))) (q (q (q (q (w 0x18fa195c0b908c6 0xfdc26cc66b0e62 0xcac33243f784be 0xfdc12f866d0c7e) (w 0x204433d432b8a16 0x219c0fe825487ef 0xc9227bc66503fb 0xcac33984f70a16)) (q (w 0xcb212fc25f08c6 0xcae23d8343022e 0x8f212fc25f0d09 0x218c3f683c3022e) (w 0x142c22a423d8ff6 0x13de2858710865b 0x2e4335425f84be 0x18fa289c0b90dd2))) (q (q (w 0x24c2bd45858cd6 0x161624385848b8f 0x744336c91b0a29 0x219c13e827b0036) (w 0x1e643c1806504aa 0x194434f86bd83da 0x74403d46c38172 0x199428986728dd3)) (q (w 0x1c5e12f86a08a27 0x9f432986e90f2d 0x95401c803f0d82 0x199405c86c30e2e) (w 0x1a14339825f0a26 0x74c1ad86f08a27 0x6541ed80028d83 0xbc33d83b30c3a)))) (q (q (q (w 0xca423185370b12 0x15dc36f85230a56 0x11c2bd40038a7e 0x1fc07086fb0c7e) (w 0x1b0430580b70006 0x19ea001c66307ca 0xbc01b86d10b3a 0x3941edc63f00fe)) (q (w 0x148c001866b0f36 0xe19484630dbe 0x14ae1e187fb0cad 0xe33080030cb5) (w 0x182c3ba88bf1129 0x1294393459d8cc2 0x1bf402384610c3b 0x14c2294657915e))) (q (q (w 0x24cc01781950206 0x167432b863f0df6 0x198429f85771186 0x144c12f86590006) (w 0x219c33583da8007 0x2e4194846304aa 0x14bc1bb857a8207 0xa842ba8571005e)) (q (w 0x58c0d241958172 0xbdc120827d034b 0x18fc36e88f7038e 0x14fc33585770aaa) (w 0x2e410a832908c6 0x144c00186a10d46 0x952001c68504be 0x1984219805f005e)))))) (q (q (q (q (q (w 0xc289825f0c9e 0x102c228865a80bf 0xf0c0fe82f78cc6 0xca423183250ff6) (w 0x7f602f80030a26 0x114217bc52b05ed 0x191c46a823b07ee 0x7f434186810cfa)) (q (w 0x7f6001851304be 0x2241d783a10b41 0xf7c156867b06fe 0x182c1b680470686) (w 0x102c400863f112a 0x7f402f86a30c82 0x194a02fc5130006 0xbc1ef867b06ce))) (q (q (w 0x17c29f82550dae 0x1a140fe80030a26 0x11741ca84248007 0x143c28c85ab0b7a) (w 0x16ac004805880bf 0x1fc21287df01d2 0x1bf422c853d072a 0x101c186853f0dae)) (q (w 0x12ec1bf86df0b52 0xf1c15d40598172 0x250c07482d10012 0x14fc36b898b0fbe) (w 0x1b7c2d48407061a 0x17a0fec4bb06fe 0x21c0d386ed0046 0x18fc0e381fd01be)))) (q (q (q (w 0x101c18686a300b2 0x12ec2aa85a90bbe 0x97c29f86df0bf2 0x2e41bf80ed01f2) (w 0x23c33d87170cca 0x8e34284630006 0x22433280b90379 0x233a02cc08f0cf6)) (q (w 0x1964341805f8476 0x8c329808900b2 0xe001808f0cf6 0x8e1a882d909a1) (w 0x114202cc5170ab1 0x5ea0dec6490e32 0x1c3a12fc0470262 0x161401a80f70222))) (q (q (w 0x164c32a865b0c16 0x242c1d340358dbe 0x14fc09882f900fe 0x2d4244800c81ef) (w 0x155429b86df0b26 0x121c0e081c30a7e 0x185c006c3d70b1e 0x220c0e286110c1a)) (q (w 0xd407b863f10f2 0xf942fc85b30bbe 0xc24d83fd08c6 0x4e408a4035898a) (w 0x9ec03f87f9040e 0xa8414e83a701a6 0x4c448288b30466 0x15dc02784c5033a))))) (q (q (q (q (w 0x16cc006867281a7 0x15542bb887507ca 0x10c339400d8a7e 0x3dc006868e81ef) (w 0x34c31f84d9001b 0x17e42ef86650d46 0xff423180350a7e 0xd6262849b0006)) (q (w 0x1a8c069c7970ca5 0x5ae444816a8223 0x1b2436b8593096d 0x1f720e2c53f0dbe) (w 0x81e2a485bb0e7a 0x2d42d883c30e3d 0x1fc04282070a2e 0x73c21c877d0cf6))) (q (q (w 0x18640f6823b0396 0x1a8c00184630ca6 0x126c01a86650222 0x185a088c6730852) (w 0x177c00641cf8eea 0x1832006c4870bf2 0x4440e7800d0eea 0xff423186650d1e)) (q (w 0x446262849b0006 0x1d5a0e7c7870ffd 0x73c0568575123a 0x19ec31c82df085e) (w 0x1e9c40e811700fe 0x15742b386f50ea6 0x8ec0f682a10ae2 0x1fe409d839a839f)))) (q (q (q (w 0x13c262827d04f6 0x145c10342bb8476 0x984005813b02fa 0x15742b386f50ea6) (w 0x2d415d88430ae2 0x8ec0f6849b08c6 0x1d5c01c816a840f 0x157c291856901ca)) (q (w 0x1fe409d885b0ac6 0x112c13e827b010a 0x126c0e782070862 0x18fc0ef804f098a) (w 0x34329823b03da 0x1994351849b07fa 0xc26280350222 0x1bf201ac67308c6))) (q (q (w 0xbc021863f0c3a 0x8e2eb8022809f 0x22942a0827b0f61 0x7340e885250bbe) (w 0x19429f85f9038e 0x446328869f03da 0xf401b827d0e8d 0x1bec40a82410486)) (q (w 0xd4427a41cf9266 0xd601a850c83bf 0x1802103c6fd0c7d 0xaee13e827b03a2) (w 0x70415a89110b45 0x121c44180870386 0x1e141e5804303d6 0x74404c41eb8796))))))) (q (q (q (q (q (q (w 0x2660328537039a 0xb662b889550045 0x1c544be80710ec1 0x10bc3eb42df8262) (w 0xf2c48787e485f3 0xc9618083590cf6 0x1a3a16fc7b505bd 0xd400186a3064a)) (q (w 0x18dc05f87d8864b 0x71c37d87f5005e 0xb7c33183010c7e 0xd4001868d0d3e) (w 0xbc3534359864a 0xd9e33086fb09ea 0x13d444183471159 0xc041b386a1038e))) (q (q (w 0xc9416f863f06b2 0x18ca1acc003006a 0xbc13f87d9017e 0x196c34586fb102a) (w 0xc9416f863f06b2 0xc9600180350602 0x1054017837b028d 0x18dc21780bf0142)) (q (w 0xb8433d80890b4a 0x1a340f687e5082e 0x28618086630ca2 0x16ca052c0890149) (w 0xb8433d831907ca 0x1a3c3eb8301082e 0xc01a83250142 0x1612050c50b006b)))) (q (q (q (w 0x10ac3398639015e 0xd433287e50006 0x226c43742e18006 0x1bf409884a5036a) (w 0x18fc1018882864b 0xb84050804f064a 0x1ec2170c6730cca 0x444331432588a6)) (q (w 0xfa438f41118ce2 0x233c03f829706b3 0xc01a86530476 0xb8405081110cca) (w 0x24ba1b3c4630936 0xc943cd8537018e 0x1954320840b0112 0x22402f432587fa))) (q (q (w 0xd9c33d83250ca6 0x118c17080a10222 0x200a02fc0030936 0xc043f2876b0e06) (w 0xd6001803500be 0xd202fc03f024d 0x22446740a18e22 0xcfa088c6530a6a)) (q (w 0x1f92093c2c106d2 0x181a093c127085e 0x1c9408b87e5009e 0xde417182db0efe) (w 0x1aa428284570e0e 0x3d407585570c2a 0x3b431c842b0a16 0x28400180350eda))))) (q (q (q (q (w 0xdd43948370809f 0xd216dc3f108ae 0x10ac16d405780ae 0x3ac027805705b7) (w 0xd43b680ed0c72 0x182a027c0a10006 0x15e32987c1119e 0x199416d861b119d)) (q (w 0x13c329808900ae 0x18e407a867b01d6 0xd4047876d01da 0x10ac3eb80a10006) (w 0xd405080ed0c72 0x10c11f40358006 0x8cc482863f0ce6 0x114c36f87b10a46))) (q (q (w 0x196c3df8660809f 0x1c8c32940578caa 0x1ec4292892b015e 0x13c33284530a7e) (w 0x18bc02f862a809f 0x3bc29b88550c6e 0x1b7c29183bf00fe 0x1a8c18c868e80bf)) (q (w 0x123c33d83e50b66 0x1a3a050c03508c2 0x16cc33986a11142 0x13c21780a107ca) (w 0x13e38884170006 0x1044050c3b512f9 0x19ac39b883d015a 0x60409440ef88c2)))) (q (q (q (w 0x2d4376813b0016 0x161402184450e9a 0x155410a8463001a 0x5ea005c6730a7e) (w 0x19a420782e90b4e 0x3bc05682ad0142 0x18fc33587370262 0x13141fe86a30016)) (q (w 0x164c001804f08c2 0x1cda006c0350dbe 0x1a8c005863f058e 0x118426283fd001a) (w 0x2e00180350cca 0xc00582a50f01 0x2072005c04f006a 0x198c328863703da))) (q (q (w 0x3be4218652801b 0x194a0c0c3530389 0x2d424441c58d5a 0x11143a684870b1e) (w 0xf5c0c081c50086 0x147c1f285b30ae2 0x34c29f85550bf6 0x1a7435186650d1e)) (q (w 0x2c26284630ce6 0xd4c0e24181806a 0xf942b881eb0d9e 0x199434785fb0a3e) (w 0x60433d86730d46 0x2e23184c50016 0x71c16c8551034d 0x1a3434f863d0086)))))) (q (q (q (q (q (w 0x60631f86710cc6 0x195432d81df0cc1 0x1a64244874c83bf 0x220c2c780b5038e) (w 0x10c2c2844507ae 0x16cc29f855508c6 0x73c33741eb87ca 0x23ec37d41cf83d6)) (q (w 0x6040ef81cf0d16 0x118423186fd0c7e 0x19ea0c0c00b006a 0xf0c03f80890e3e) (w 0x194434f84350132 0x201a04cc6710cc6 0xc120e7c41f0502 0x18b42bf86ff0612))) (q (q (w 0x1e5c4218391039e 0x190448a805707ae 0xff432a865b0cc2 0x15e1f285b30ae2) (w 0x151448884870fb9 0x9ec042813b0a2a 0x210c428885b04fa 0x193c21982530f2e)) (q (w 0x147c1f285710cde 0x267435241cf8bf6 0x164c231805f055a 0x17e3c283c30dbe) (w 0x77e18a878f0f3d 0xff402f80c70afd 0x1e142d988a10722 0xf2c33d81df07ca)))) (q (q (q (w 0xc1eb88a10f0a 0xf942eb85b308c2 0xd40e786df0b26 0x7b415d405f88c6) (w 0x190c4d187b30542 0xf942b8805f129e 0x118c0e785fb0a3e 0x7b415d884280bf)) (q (w 0x192429a88010f2e 0x26402b81cf00be 0xf942fd85710a3e 0xc231800b0302) (w 0xf8a005c04f006a 0x1d3414c81171132 0x4431f804300ee 0xf942f480f908c2))) (q (q (w 0x46047853f0aaa 0x23c3e881110cf5 0x10c0e38076809f 0x4434586fd0c7e) (w 0x134c22a80f9009e 0x64c3e8870b0dde 0x2e01a84610016 0x249447a85490251)) (q (w 0x4644185f5007a 0xab40568317081d 0x167c39b866b04ca 0x2524105404f8dbe) (w 0x58c12182410022 0x175416b83e28023 0x21c1be80110622 0xcac15688810752))))) (q (q (q (q (w 0x105c34e804f0c7e 0xf2c3678319068e 0x15542bb83fd08c6 0xf942f485b30a7e) (w 0x199410a86df0b3e 0x2c498867b0d46 0x1a3c001803508c2 0x60c27386d88023)) (q (w 0x1e5c42186c50e7e 0x14ac320840b0d92 0x8f2027c4630cb6 0x194a02bc6530476) (w 0x19ec2fd83cb014a 0x19ec088846100ae 0x15dc008804f00ae 0x118426286a30a7e))) (q (q (w 0xea2027c00b006a 0xd0c2bf82ad06fa 0xf2c1aa834706ae 0xf942d986cf0632) (w 0x198202bc6df0b3e 0x1fd402b405f85ee 0xff4422838b11be 0x1bec31f40578d9e)) (q (w 0x182402b802f008e 0x193c0de86c10482 0xf942fd83cb014a 0x192429a87f680af) (w 0x4402f86a300ae 0x1f6c33d85fb0a3e 0xd42308003009e 0x25a005c7110016)))) (q (q (q (w 0x15c4057827f041a 0x214073401187ca 0x15e285800a809f 0x17e330895b0df5) (w 0x3dc072820310e9 0x15c37e863f00be 0x14fc2b885230aaa 0xd423083e50dbe)) (q (w 0x256c0e381a880ef 0x18c42e640978cc2 0x25c18e80dd0086 0x56204bc53f0aaa) (w 0x1bf431f8097022e 0x2c01a850b08c2 0x1ca41fd407780ee 0x115c1fa83f10582))) (q (q (w 0x25e21587db0fe6 0x14fc2aa89890c31 0xdb408080968133 0x2c40a84530132) (w 0x1bf431f80030d42 0x15c01a807708c2 0x25e07580968133 0x25c052c36d0c31)) (q (w 0x118428585f301ea 0xc00580350132 0x24bc32a407780ee 0x31c46785370f36) (w 0x114c077800c812f 0xa5c1ac867a801b 0x8ec04b807f0112 0x149400686530d46)))))))))) (q (q (q (q (q (w 0xff41f2853f0ae2 0xe03b800b0006 0x194a005c0471089 0xe8429f400d80ee) (w 0xc3ed867b0816 0x1dc02b800d08c2 0x8ec3514097806a 0x22404b88510133)) (q (w 0x15c3ed867b001a 0xe01a800308c2 0x1992006c1171115 0x19ec0448099119e) (w 0xc03b8653011e 0x15e21f867c8007 0x16c01781b70c7d 0x7b405c825504ce))) (q (q (w 0x18fa03bc53f0a4a 0x8cc03e40978366 0x1d944be8871022e 0x14b416e822e80fb) (w 0x1da415686b1022e 0x26601785fb0b7e 0x12ec396830d1071 0xf4c25a4111800a)) (q (w 0xd443c288a107ae 0x58e01786aa82b3 0x1a420c0c45b132d 0x24443d641a5834a) (w 0x4ec08f87f90a2a 0x1bd413d827d0246 0x1a5c32981ed1086 0x7bc33986a301a6)))) (q (q (q (w 0xf942b884c50cca 0x17ec28f86df0a46 0x19b20d9c68f0006 0x9ec13e801b0136) (w 0x34c32988430eae 0x258c4ac886700a2 0x148c1f285710d0a 0x14942fd851f0dbe)) (q (w 0x214246409b8a7e 0x1d5c43581cb04f6 0x194c0e2884312ca 0x67425680d302b6) (w 0x26c4b6830100a2 0x126c22f86a30cca 0x17ec28f83e50ae2 0x1a3c001853f0a4a))) (q (q (w 0x26a0d9c1b3098a 0x175c0ac86730ffa 0x1a8c35083e50b66 0x199424d845f0d2e) (w 0x26e34781b30006 0x146c03b85990701 0x9ec13e8117071e 0x6fc3d384e109ba)) (q (w 0x8ec421885b0236 0x14432980d303da 0x15dc2b285bf0bc2 0x1a7429f845b0bf6) (w 0x26c33286970d46 0x145a03bc68f0006 0x3940898005003a 0x13a412d82590f36))))) (q (w 0x9f428d810d0bca 0x178436f852304f6 0xa5c3a9409b8bf6 0x566285807681a7) (w 0x228c26881870625 0x11fc12082430526 0x30f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3320675157441081589766),(1,16644890810),(5,8523382166934332498065),(6,1040455773099507751),(8,32439284269085),(9,123708749561889),(11,53198934889711963091353740),(17,8356649896469834682729152039452704),(19,68007981018575742337949837),(21,66498447071048940483936400),(22,111611974221965),(26,136355214319802),(29,74962256289203565623631904),(32,74962256185607575356956704),(34,2877899249878648832006),(39,1288059732145324039),(40,126456119107681),(41,68009715026031669142495374),(42,1080983769819512859),(43,70730425570698803507068954),(44,20602503174),(45,32439284351002),(47,8855364999162297180192),(50,355816809846669344),(59,136354475753504),(61,146093548989188213653976989702),(62,7261672155512732973785459335241831),(65,981868287690989591),(71,1761313),(72,13355924651156800397354),(74,995414828620832910),(75,792727002435403815),(76,4361230627275264104171549103489039),(77,36271722633056951631937568),(78,1053962723153895598),(79,65289410557456870878118033),(80,968389931717550246),(81,7342497225312352008643822783381510),(82,123709085573136),(83,75263048690874751508447377),(89,8670951612624504479913),(93,96768164479022),(98,131953878859888),(100,132505781616673),(102,8523368653384993406999),(105,1396199451328446519),(106,66497783078335928956305556),(113,157232310468630),(114,157232310468622),(115,157232310435854),(116,157231907782670),(119,1441251944437350432),(121,1288082823433101326),(123,13824811023),(125,53332421509149),(126,1085481321059459118),(127,1504245711217672239),(129,69823103859003414823788576),(133,111234457600773039487164461),(134,222104838832168),(135,72846414752957380297089193),(136,7017976193658078948318875018780687),(137,58830449360938),(140,3800263492206267260938),(141,13208413748962376736809),(144,26391433527334),(147,8523382164185217736849),(153,1040455772025569454),(154,126455515504777),(155,8892366574258851537069),(160,101717107900569),(162,1612345298024603689),(163,319901816720906870535434266008458533011470),(164,842274846687944858),(166,74962256293718159898493070),(167,833264898855452814),(168,8855491120853323202574),(169,1040455770481967273),(170,64383085321286005657092240),(171,8597025012095827361942),(172,136355616604192),(174,72844680538322124993282214),(177,1053962173465280527),(180,2140029502325308604422),(181,3910916933401425559558),(183,102815948431406),(187,8707921672960638042284),(188,8634112177562647789606),(189,1053944579131490446),(192,7505377983709173423877756247924786),(194,3948067141571280453670),(195,111225640025576760706310201),(196,12683968544),(197,842272098311438490),(198,1058470170803519662),(199,103916332548273),(200,132503232192687),(201,15033630753),(202,571983612962863342091923488800),(203,1080993118353334442),(204,16108069005),(205,8707705472140105195665),(207,94912114086816708009779233),(210,411099983824577139094696388581190034382892),(215,1053968771675086944),(220,8264825971336050040848),(221,123709756686493),(228,1360149213027319825),(234,1085481322938507406),(235,1008903635055517729),(236,72544035606949261717733408),(238,71031291772820798690484256),(240,15906595021),(241,66194370657973198062354454),(243,12618036867212570648598),(247,136354878382177),(248,3579069212449608646662),(249,118209849516213),(253,118211594076249),(254,36573769589008967284244502),(255,13726043988679308509266),(257,16106528815),(259,9150666051479267631150),(260,103916131229862),(268,8301971631925409398817),(287,1288131758478589966),(296,136901614207129),(298,50031738748942),(303,70730683775565250262589585),(310,846779545692618903),(321,66196436765371994835517454),(322,2250764014361208225820),(325,6899883954540231524375),(326,12685099164),(327,58830784872486),(330,1013428677844263113),(331,10200997911),(333,114905475383328),(337,36271058496239748084465688),(339,113813212414094),(343,3357699280767577350158),(346,299615343193583924727434043448),(351,113809185431598),(353,1040449725651321031),(357,70730646931632093518160014),(364,8356649896469834682729152777682976),(367,8671010166567828119727),(370,12550840477),(371,8670987630975357657242),(373,3357685767219580567558),(376,1558295504352829451),(377,479173070185672706974628658898742538731552),(378,1558304301049856011),(380,1058466322848481437),(385,8670987648019868377263),(387,6789226010846232313882),(389,1630361895557537869),(391,481935193277063238),(396,12987052816778924843040),(397,12618554831197564493894),(400,1067469673812541582),(403,12282405017),(406,132504976212001),(407,931042135182645058132087799841),(408,1504246261309063182),(409,247724370401951767),(410,1504258905692782599),(422,3800466176732373311520),(423,4464621020979418177569),(426,15200626076826045120544),(431,50029926785038),(432,1040445322906222615),(433,9187518998432672465041),(434,8302025738900263403673),(437,1013424829015400495),(441,132505379938449),(450,1396182408629755942),(458,53882311598165),(459,1292563332980850710),(460,463918595677175822),(463,1080990362527006776),(465,604182446987125824255425675357),(468,1540279456911474758),(469,1540279456911474710),(470,963853889651212320),(471,1540278906820018198),(472,3394610782210772647950),(473,1040449725315358862),(476,968389382297403545),(486,981884784526180375),(490,66524480462880),(491,12987052816778052313120),(492,127005942538286),(494,13651072556336153288754),(498,413),(501,136903627759817),(502,119311441690777),(504,123709622419609),(505,75263491412736369298186390),(506,1080990919330308294),(508,1053962723758031002),(512,1558296054712647754),(513,128657490829387),(514,1558296054712582170),(515,1558295504352788506),(516,8154447287109207810198),(525,117269752542751101043810383),(527,1837521980522823709),(528,12766200861180407021594),(531,10470162465),(535,121510733349021),(537,1117024661197946937),(541,12617998487),(542,62126433763345),(544,108203325476540737525571663),(545,1080977167783157775),(546,43433863675926),(547,1035948325248549047),(550,1585320401323098144),(551,123323420545417065324085277),(553,12483526717),(554,123159127375905),(565,891425031574052344718489354278),(569,15235342503),(577,120960977658043),(578,1288077325875019790),(579,43433863675930),(581,3357663246469174509575),(582,2176950012070290743302),(584,66196436693305054948753422),(587,129207382008013),(588,136354877808745),(591,59380809392170),(593,1058470170803527726),(595,8707921672962383143112),(604,1085496717511073962),(605,50583642497050),(606,1058458625931321514),(607,8302021240799134081227),(608,8855477611153751400601),(612,127248593081333383692738582),(615,560846487607681651636061303842872865718304),(617,128657893703713),(618,43985767284783),(628,13726043988679308247090),(631,16443408573),(633,1040432681274695833),(635,1974305),(636,119303521927200),(637,1396163717200535590),(639,1121524415823536303),(640,75264229494205337832972438),(642,424),(647,26105430022),(648,1035945575932575886),(650,213308745809960),(651,27179171846),(652,27447607302),(653,224853617901608),(654,7785300018),(655,3449143),(656,1058442131310518414),(657,3514655),(658,3547451),(659,463901001343385614),(660,129207784661197),(662,3288653839),(663,3383583),(667,2147663886),(668,216057524879400),(669,6368939076971017257972522568499240),(671,432),(672,916111900756938981679667970088),(673,12617998506),(674,3186983),(677,3186987),(678,123159932780577),(681,8855419053355559501905),(682,3547439),(685,1035927976699158551),(688,3383643),(690,3547447),(693,13208332681418425950255),(694,13872496542763753201720),(695,15033663521),(697,50033081049117),(699,3547457),(700,30790016974870),(702,70729023424411401388818454),(703,3431499767861029175324),(704,222656742391880),(705,224306009833544),(706,1040432124538388506),(707,21944680454),(708,30831187478398743689297942),(709,1288077325875019802),(710,1121523313090617497),(711,436892599731879950),(712,3481935),(713,3514703),(714,2250768520160596983833),(717,1013430323218956363),(719,3514711),(722,436881602803638294),(724,3514715),(726,1085496717980950733),(730,3514721),(731,1040445326731444279),(732,3357699279667998572614),(733,1000367381845491118793814278184),(735,3449191),(736,3481959),(737,120960977641626),(739,1040449723704926350),(740,3416427),(741,3481963),(743,1058448728514674830),(745,58830784905258),(748,120410080493651),(749,103915594293390),(752,3449203),(755,126457998663854),(757,436899197540294688),(758,1035928531555958934),(759,1053945129088696474),(760,128657021952174),(761,1277985),(762,4026925088),(763,3416411),(764,416),(765,420),(766,8486488679886492393677),(767,463920795304517711),(768,6287799533827022899667315317899304),(770,72544035498868367010684970),(775,119856431841313),(777,126453501706273),(783,596757828733772546724802691217),(785,8855274878243026100282),(787,1117015867252736089),(794,136905304703072),(797,1121523314097201198),(802,9150620988537844391975),(806,7018421895296153359916519964016666),(822,2029376059480614297610),(826,981902378725490711),(828,1080992560946405475),(831,8486484158686758821927),(853,1053962173465280654),(855,9150621011627119288416),(857,56825306493165181198278796),(858,1058459725644046478),(859,1053968769124950074),(860,91276150149420264703877134),(861,1008926175781453851),(862,34155512067351499170381850),(863,240187571662398902717919789084),(866,66528238829624),(867,53332488683552),(868,53332220182560),(869,127005942538409),(870,1441254696504721440),(873,1058466321506164911),(874,136901480013993),(875,3547423),(877,11142297321521979711530),(878,1441214006924009504),(879,428),(880,240186664672791689531954036758),(881,91277847448039477437923375),(882,101167352135833),(883,101167352135703),(885,1040440377856114857),(887,15033565217),(889,1013423728900579470),(890,1396182408629731366),(891,15090724729618744590346),(892,8855473083357954695207),(893,62125561348110),(895,86322065391674),(896,3210111814629971255306),(898,1288079526508888075),(899,3481903),(900,123709286916303),(901,136354475212833),(902,14905446625006609326090),(904,1835041),(905,463901001410535438),(908,9150593984536427307062),(909,58830784421895),(910,53332488618016),(912,1062978718233223343),(914,1044962120432017583),(915,1040432130981970062),(916,120410819068061),(917,252227969559478286),(918,1558295504688332859),(919,1008926173768187931),(921,102816686727318),(922,102816686727321),(924,1053962723422486682),(925,103366643867802),(927,66527433523256),(928,113812741693455),(929,102816753819802),(930,12987016787981636993041),(931,234211372563513350),(932,3947837444795876573190),(933,1693419986251063352),(935,1117021357562339383),(936,1630361895893024810),(937,1396148323836420118),(938,136349642858551),(940,120410953302203),(941,120960977617083),(942,96218677321870),(943,481918149437308975),(944,1058466323049865370),(945,7018540703383084352341530127155206),(947,132503030603822),(949,123709890977992),(951,8486430115488344629263),(952,120410617782426),(953,7969961764346053001242),(954,3154378769),(955,118209782366374),(956,1058466322915647686),(957,1053944578527313966),(962,508960090113040416),(964,1040449725517127830),(965,14630445139),(966,126458870415393),(968,1085494518957400233),(969,1950085030084870158),(970,67707889642654075755692054),(971,66524144861216),(973,2147696662),(974,8486466158589753508040),(976,13208413754460270772294),(977,8560329705974532849870),(978,120409074098346),(979,1396163716999209010),(980,73752592536779443454320793),(983,11806425144171730042905),(984,4026990624),(985,6510051384),(987,1058448727105191982),(988,8670811983992618975386),(990,47832447057934),(993,7504788691000844178457184996573224),(994,1121523315976626377),(995,129205167038621),(996,3579082731498989117472),(997,1378133375638200343),(998,120960977617053),(999,436899196801646618),(1000,123157785034785),(1001,130872971697813208642543630),(1002,3758489632),(1004,986402131404865678),(1005,9150666051479267893455),(1006,767611684168065468537604784168),(1007,47834259308566),(1008,136903762043084),(1009,1121523315976560841),(1010,14765744330),(1011,3210107309380807507974),(1012,102816619479190),(1013,118210050842790),(1014,1044962122311327951),(1015,8486479672687237652682),(1016,32038784983802034270830602),(1021,127008090284239),(1022,1080993118353580239),(1024,544997681010171936),(1026,118761685926041),(1027,224857711607857),(1028,343),(1029,7711148898211076890638),(1030,544759813907237043329574289551),(1031,127008023109787),(1033,8523364152535823220878),(1034,62126433886240),(1035,1540281106246066246),(1036,1040434330542137494),(1037,15827770336038032629782),(1039,32989308706842),(1040,8080642292014457733263),(1041,824254950418817166),(1042,1058448728716075162),(1043,224854087524358),(1044,213308745850927),(1045,222657211752454),(1046,123709890822301),(1047,1639371844329545772),(1048,58830448975883),(1049,102816485294234),(1050,1058449279075868826),(1051,1035927981598785678),(1053,1085463728604979342),(1055,8597218666330316988586),(1056,1040428282691272873),(1057,1441218405239021600),(1059,8265118744350733107257),(1060,8523382168583801094294),(1061,8523238035801391882410),(1062,1121523865061097589),(1063,1396163716932059174),(1064,265743168031686678),(1065,103915862761628),(1067,287),(1069,1396148323836420134),(1070,1013428124061474966),(1071,118210788810902),(1073,1040455773166624934),(1074,8523413693780991590574),(1075,50031738748950),(1076,1044962121573064870),(1078,10994750418568285085706),(1079,12349530278),(1080,14161477815),(1081,8486511180284925698087),(1083,1058470171474722986),(1085,1585329197751664657),(1086,96768432914478),(1087,1540279456911474743),(1089,265738769448304654),(1090,123159664599129),(1091,12322934001327489499150),(1092,20065632262),(1093,1040455773099507878),(1094,10201727009),(1095,842274846889312426),(1096,842268248410013742),(1097,119857237205085),(1098,7583760401),(1099,16174415905),(1102,123159933321309),(1103,120410080772283),(1104,12987016787981905813536),(1105,13577348635934797389872),(1106,94904587815235734427017262),(1107,10552596076484711604256),(1108,1121523315238363340),(1109,1121523315976298665),(1112,1008921775722152029),(1114,16443482301),(1115,10552019549200209526795),(1116,1612347497450889254),(1117,1058466322848104590),(1118,1116992773346951200),(1120,96768767614991),(1121,11806956639300933353504),(1122,69823362217046124644319377),(1123,126457662332999),(1124,16322417233370934451429382),(1125,101167352160422),(1126,1080993118353195178),(1128,132503030833198),(1129,9150593986729276547159),(1131,9150404794864540024864),(1132,69823509827029160740732951),(1133,990912328102273181),(1134,6899906535768945041562),(1136,103366643867818),(1137,1080993118353236138),(1138,120410617364555),(1139,118209849516210),(1140,1040432681274720431),(1141,12415631392),(1142,50180425797706665224329715836525076522),(1143,8486430115490425069607),(1144,963872585039691799),(1145,1396163716999208998),(1146,747734221765796391423100370950),(1147,1441214007192444960),(1148,175925887426585),(1149,1008919572671488015),(1150,8634112156669644849190),(1151,13208413754460539248678),(1152,14497276083),(1153,1080993118353318063),(1155,1085494518957334697),(1156,118210050850999),(1158,12349530151),(1159,121502545149984),(1160,213858971246598),(1161,1085496716705767594),(1163,8486515704233438339277),(1164,123709756661965),(1165,213858702778378),(1168,8080516178031825715357),(1169,4026990640),(1170,27179474959),(1171,101167352111273),(1172,1010267275345448851108805279782),(1174,11806974655894640771104),(1177,62126165450784),(1178,842269349196734606),(1179,1745010702),(1180,1116992772810154000),(1181,481917599413035034),(1182,1288072925882269703),(1183,3763342978612457455622),(1184,1558295504688332826),(1185,50033685356566),(1186,12987016787981905428497),(1187,1117021358502240355),(1190,262472608137325550501921767430),(1191,1117005969499996217),(1192,98967926169768),(1193,13208350699117684908079),(1195,86446866914381592246206496),(1196,1288149352677900302),(1197,927843781712404495),(1198,1657386792527863825),(1199,1558296054712688666),(1200,8855274856800871374880),(1201,14631256091),(1203,128655343083563),(1205,8302025743848468324497),(1206,8670987648569691291822),(1207,7896044216647773003834),(1208,120411020517559),(1209,1360149213027319846),(1210,10201538617),(1211,96722330548270654896406560),(1212,1035946124346056878),(1213,16644964449),(1214,116010759012502),(1215,6789108968389319205000),(1216,945838393240854617),(1217,136354475982937),(1218,93698650796019503876988961),(1220,11142914413086481178641),(1221,1288072927291588630),(1222,100617260679225),(1224,103916399558813),(1225,1837521980254511180),(1227,7505377983709173423876106913333298),(1229,8302021240248908120221),(1231,72543592885088743304986653),(1232,9150666024530091565088),(1234,62127708954656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500203,get4 s2500203 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500203 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c4ac809900f9 0xf44329867b12e2 0x1b7c291862901a6 0x19942fd85bf0a3e) (w 0x36203ec3c30d2e 0x1e4013809f105a 0x392013c101011a 0x216c091852d1222)) (q (w 0x145403e80270ca6 0x22540e883c30c32 0x9f40c387d5073e 0x175c13c845304f6) (w 0x147c36f852307ca 0x1a8434b86650bf6 0x79437240278936 0x90c329853b0c52))) (q (q (w 0x20541198241048a 0x9c3d885f51086 0x15c435180770936 0xc29f852507ca) (w 0x9e0ac86a10cca 0x494243898906b9 0x151c48884af059e 0x145445184d10b2e)) (q (w 0x90c149851b0a72 0x15541f285d70476 0x3c34e86a10a7e 0x1f6332827d04f6) (w 0x26618584af0995 0x201c1c982d10b05 0x1f43ea839f0ada 0x19941f285e904f6)))) (q (q (q (w 0x1a7422d87a111fe 0x1a842fd85bf0d2e 0x90c0e688c880fb 0x17d442188150482) (w 0x3c04c807d0f62 0x1a7422d88ff0f42 0x1a5c3508499004e 0x15c42eb85bf0b92)) (q (w 0xc1f285fb0bf2 0x56435180770892 0xf4c2c085d0801f 0x1b1c18582d5105e) (w 0xba41a240278e3a 0x1f6285868680ef 0xe40e881cd00f5 0x8cc183406580ca))) (q (q (w 0x21c3b140998f62 0x164c2ff82b303ce 0x27e36f85a90b3e 0x23c28880470319) (w 0x21c07440478dde 0x10942d5850f0e36 0x1a240d782f5072a 0xc3404f8455008e)) (q (w 0x148c2d4894105d2 0x117c07686df0976 0x3e438580030f1a 0x3c047867b06fe) (w 0x3c07c854d0d76 0xe4406f880a808f 0x12ec0f385ff0432 0x1a5434186710566))))) (q (q (q (q (w 0x23c36f859f0cf6 0x366001869681a7 0x19ec06c809f0d09 0x11c4b180d3011e) (w 0x34e3398003001e 0x22341b687ef08ad 0x1e7206cc08f01d6 0x3ac06c8365014a)) (q (w 0x105c17480f5011e 0x23c33d84bb1282 0x258c34286df0b52 0x11c007800301a6) (w 0x19ec1e7834e808f 0xd2c19740a5811e 0xebc01c87e709ae 0x23c33d80e9127a))) (q (q (w 0x148c1f285e90bae 0x34e05286df0b3e 0xe6206cc711001d 0x1a5c33985f30b36) (w 0x19ec00180ad01ba 0x3a6023800f011e 0x34c24b807f0025 0x11fc22087a10d3a)) (q (w 0x231c285842b0d42 0x1a8c34b86730be6 0x17ec2df80470cf6 0x3a4001800f011e) (w 0x17f41f840d381b2 0x1864314836d12d6 0x34c31c842b011e 0x3b407a800301b2)))) (q (q (q (w 0x3e023800f01e2 0x163c21140478a0e 0x74415040d38b5e 0x19cc4b1858481b3) (w 0x194c4b186bc81d3 0x1a8433986650d0a 0x1952074c04701d2 0x8dc06c40f58c46)) (q (w 0x13e01f804e81b3 0xb22080c24903e5 0x7c41df82a3059a 0xf0c20c807f000a) (w 0x219c12a87cf0e0a 0xd4429186c90e3a 0xe9427886a10dbe 0x49633986650172))) (q (q (w 0x106c15b87050a1d 0x1b24187871d0a46 0x195407a865f0dbe 0x3a409241598cba) (w 0x205a092c047001e 0x44438085191326 0x1f3c20c801d000a 0x1f24396886704aa)) (q (w 0x167c24d86650172 0x205a0c6c6df0b52 0x160c4c981d90562 0x106400e80050a32) (w 0x1cb443382550f9e 0x6340ac80b90f92 0x19ec36f859f0b52 0x7602380e9024a)))))) (q (q (q (q (q (w 0x2e633d83c905e5 0x45200ec01d0d09 0x1a3a074c5211046 0xe24141401d803a) (w 0x18fa0acc661024b 0x564017895b0b8e 0x56600e80470caa 0x25bc0c6c58d0c7d)) (q (w 0x3c0ac86c900be 0x177202fc04701ea 0x10c0e384d10f26 0x6ce27f863e82b3) (w 0x11f4350835102b2 0xd443504159801e 0x2840178490836f 0x28609887250b8e))) (q (q (w 0x28431f80430249 0x11c0ac81b70d42 0x7442a040a1803a 0x9ec13e825b0046) (w 0x13c424d86a11186 0x15c4023805f08c6 0x16142fd85e107ca 0xc542504023801e)) (q (w 0x9742bf869d05da 0x230c45083c50792 0x15c41fe86a10f0a 0x161405783e50b66) (w 0x17e42e480230cf6 0x11c02f801d0142 0x264c1a640238ce6 0x164c22380b880bf)))) (q (q (q (w 0xf9436f83910b66 0x198407a871d0d92 0x111a050c3fd0cba 0x17a057c01d0046) (w 0x14dc0728087104e 0x2e636f85230b1e 0x17c06383490d7d 0x1afa02fc2b3018a)) (q (w 0x16cc02f8351089e 0xe428c82b307ca 0x19ec34b80b9007e 0xff402380a1015e) (w 0x1a3c3398023003a 0x1194240809a8047 0x1e9c09e86e080bf 0x147c0f6808909f6))) (q (q (w 0x133c2fa40a18bf6 0x392057c3e50bae 0x148c0278065104e 0x9f403d40b98dbe) (w 0x1bec40a80b5007a 0xf942b880d91276 0x2e41c880d2818b 0x16cc3c288a100ca)) (q (w 0x148c027801107ca 0x1992008c6a10dbe 0x4433240658142 0x46339865307fa) (w 0x8e011801d008e 0x18a2050c13d127d 0xe0c16140b987de 0x892069c3bb077e))))) (q (q (q (q (w 0x2860f687530142 0x3d629b87410d91 0xd544c941258b6e 0x1fec1f08812827b) (w 0x6de1f680d282b3 0x1ae20dec3e9052d 0x12043a341c581ba 0x98c26e8997040a)) (q (w 0x14942fd85e10b7e 0x1a8a0e5c07f0a7e 0x72c28a80b90236 0x59c26e891b040a) (w 0x7b402d845b02fe 0x17ec2f085bf103e 0x2e63cd8081010a 0x16c00d817f02d5))) (q (q (w 0x3940b3c005103e 0x14dc460822482d7 0x1b1a0e5c5fb0a3e 0x105c0a341cf871a) (w 0xb4c20f414786f6 0x447e88b9128a 0x5ec08b80450a32 0x16fc1f285b307fa)) (q (w 0x1adc418819d0bf6 0x197c29b871b005e 0xae20bdc3290cba 0x74604480850b0e) (w 0x89401e81e90e91 0x7662fd851f0a6e 0x7c0be85170e19 0x21407085270e26)))) (q (q (q (w 0x394010888683bf 0xf0c48740218072 0x7ae1c488048073 0x44a0f8c3eb02b1) (w 0x1784270837b11ca 0x4ac31f420b8bf6 0x5c60b8863e8257 0x1220bac1750c7d)) (q (w 0x6d431f4049833a 0x4c6098863e836b 0x1320d8c1b10c7d 0x4b431f404d833a) (w 0x76e0ed863e825b 0x18fa0d6c1ad0c7d 0x1d7431f420d8bb6 0x90e0ce85f0847b))) (q (q (w 0x18fa122c19d0bcd 0x20dc31f42538e42 0x96e0ce85ec84b3 0x2192099c19d0265) (w 0x210431f425d833a 0x996181863e84c7 0x18fa133c5cf0c7d 0x223c31f427f8e4e)) (q (w 0xa0e483863e8503 0x18fa0bbc19d02ed 0x24d431f42a19046 0xa96493863e8547) (w 0x25b2158c19d12f1 0x67409a42b9833a 0xaee455863e826b 0x18fa161c19d0bdd))))))) (q (q (q (q (q (q (w 0x20d431f42c7907e 0xb36412863e8593 0x18fa168c2e70c7d 0x67404e42d5918a) (w 0x676474863e813b 0x18fa0aec15d0c7d 0x64431f42d789e6 0x54e0a9863e8323)) (q (w 0x18fa16dc83b0c7d 0x1ee431f42dd9206 0xb8e40c863e85c3 0x18fa173c84b0c7d) (w 0x53431f42ed91b2 0x4de09b863e829b 0x18fa179c61f0c7d 0x1b4c31f419b8336))) (q (q (w 0x43e087863e85eb 0x18fa059c0b30c7d 0x15f431f414f829e 0x75e0eb863e85ef) (w 0x18fa0eec1dd0c7d 0x72c31f417b82f6 0x3a6074863e8397 0x18fa181c6d50c7d)) (q (w 0x2c31f42df85be 0x97e12f863e8017 0x19ea0cac1950c7d 0x257c33d4305811e) (w 0x264c259895c860f 0x1aec3ca848d00aa 0x1c45d8827008a 0x13ec0568019005e)))) (q (q (q (w 0xca42c584850112 0x22c47a40558cf6 0x1fc2185c11f044a 0x197438986db0036) (w 0x9f41858540861b 0x24cc100830d03da 0x15c40e3881501b2 0x14fc2b2855507ca)) (q (w 0xc32185c5fb0bc2 0x71c40a80d9046a 0xf942b8866112c2 0x2132186c53f0aaa) (w 0xdec234851d08fa 0x1fc1df83bb055a 0x16fc29f8565044a 0x24440b543118bf6))) (q (q (w 0x60c13d80850a2a 0x1b5c3d987d510a2 0x24443cd416b8a7e 0xc4428a821b0246) (w 0x1542fa83ef04fa 0x8e411a88a50c52 0x8c06c816b0466 0x149434786970d42)) (q (w 0x15c42eb86d70aca 0x3c24d83e50a7e 0xc4202ac66503da 0x18a408f867b07de) (w 0x1ebc11986970616 0xf942b884f11266 0x15418686a103da 0x1424388800f0936))))) (q (q (q (q (w 0x59c3cd4055801e 0x14fc36b895912c6 0x104c01781468247 0x51e18088bb0ec2) (w 0xb6a0b3c58b015a 0x11c02a416b857e 0x8e42ca88f880ab 0x86e1f285710c52)) (q (w 0x9f413d813b0c01 0x15943d887d510b6 0x15209dc1ed0a7e 0x22844bb4035806a) (w 0xf9411985710b66 0x19cc1d1828d0426 0x1b403186a10e52 0x1f8415580d309d6))) (q (q (w 0x18e3fe808f0f8a 0x84e32d80650ca9 0x9f409d82370a81 0x126c10981ed04c2) (w 0x1494278805508c6 0xd42fd85e10a7e 0x4540fc815b0ffa 0x15428388cd0576)) (q (w 0x18c38880350cf6 0x130c0bb82bb022a 0x14a402a80350a0e 0x138405685d880c7) (w 0x17ec2f081ed00b6 0x5de011865a80b7 0xdec281846d076d 0x1374270823309c6)))) (q (q (q (w 0x159422c81ed0ea6 0x5dc2fd85e10a7e 0x1fc454808f00c6 0x15401a87e101a6) (w 0x2be0e380ae81a7 0x59e32d87d102cd 0xc04255815b00b6 0x1a3a0bbc53f0dae)) (q (w 0x16a032c67300ca 0x16e22c815b094a 0x11640bb871100c9 0x8e011868e80cb) (w 0x34c33d806500c5 0x19601a85070986 0x18c255805b0cc9 0x1940f0806505fe))) (q (q (w 0x18e24d812280b7 0x16e02d86650e22 0x229434782d90d41 0x14fc339813b0a4a) (w 0x8d43e1406587ca 0x1a84499881501b2 0x17ec2b885e103da 0x13c4231849b07ca)) (q (w 0x1c4401a80550cca 0xd4283805b01a7 0x48e42b816680b7 0x22405f85a50c71) (w 0x48c0f6868f028e 0xc0425e88a90cf6 0x16c0b8803500aa 0x141c069866500c6)))))) (q (q (q (q (q (w 0x2bc032405b806a 0x126c350867306a2 0x16c23184f10cca 0x141c3478055006a) (w 0xd42848711006a 0x2240bd858a806b 0x14fc36b86610cb6 0x7aa02ac67b006a)) (q (w 0x3c332821b07de 0x1d4202ac05500b7 0x1ec05082e902c2 0xbc05a80070a22) (w 0x224242858b09f6 0x172429f85650dae 0x13a2031c67b0bf2 0x28411a85e308b6))) (q (q (w 0x162c3d38911016a 0x14fc2b286d70112 0x1a742fd85e103da 0x19404582f680cb) (w 0x16c33d805503da 0x15600784f1006a 0x15410a80110d1d 0x1a5c4b180b88023)) (q (w 0x1a7435080d900c6 0x4401a83e50ae2 0x1c44008801d0cca 0x7633c86928023) (w 0x4402ac509001d 0x1b8c149885a8023 0x1a5c0f6875f023e 0x159400886650d3a)))) (q (q (q (w 0x4601a853f0aaa 0x162c05a80070141 0x1e27d8089090a 0x189415f87450c05) (w 0x13040ac83c3108e 0x19ea02dc7c50ff6 0x854011805b000e 0x1b5c1f285b308c2)) (q (w 0x8e401a853f0aca 0x199400184630276 0x4400185090022 0xc00840078e22) (w 0x1a72001c0070a12 0xc33286a1018a 0xd434e4007806a 0x24ec0e2875e8023))) (q (q (w 0x14fc2aa80070022 0x67c001866503da 0x159429280070cca 0x22da001c0030a7e) (w 0x1e29f86d70062 0x194c001c0470005 0x5c4471887c8023 0x1a12018c101022a)) (q (w 0xc201ac02f04aa 0x1cb4342403188be 0xc433d851105d2 0x17e42fb8665006a) (w 0x3c22f87fd0606 0x26c2fa40318022 0x16e24e8481098e 0xbec1a0829b0d1d))))) (q (q (q (q (w 0x3c4b883c30fc2 0x116c34e40638022 0x264156805e80cb 0x1b5c4ac896302c6) (w 0x1942fd85bf0a7e 0x18c35086970d3a 0xc4008866509e2 0xe4406405f801e)) (q (w 0x2b401a838912e2 0x14dc072868f00fe 0x14fc36b805f005e 0x16a01ac0110cca) (w 0x1a7434b88b908b6 0x13c4350877b022e 0x17e42e485fb0b7e 0xc4332851105d2))) (q (q (w 0x21ea018c035001e 0x16cc30c81d3027a 0x39405a83e50dee 0x1a3c350853f0dae) (w 0x19ec018802f057e 0xf62018c665006a 0x9fc05d89510492 0x1e2201ac1310606)) (q (w 0x1cac03f88f112fa 0xe6330860b03a6 0x218c43480930a01 0x20a02dc1310ff6) (w 0x6d40df872b032a 0xbc098811502e2 0xe402d867b05be 0xf64119824f0492)))) (q (q (q (w 0xc0c01a802f057e 0x3c01880110262 0x11840d98476806b 0x4409880350073) (w 0x3a2018c00f0062 0x1bbc0c982bf064e 0xd600180310ca6 0x21f419381d70229)) (q (w 0x144417485d302b6 0x1bbc0c9878d057e 0x1bbc15f82a1011e 0xc4329803509a6) (w 0x91c16b40358006 0x1bbc0c982bf01d2 0x16c12f86ee80b7 0xc401a80030ca6))) (q (q (w 0x1aaa018c00f0a12 0x11c01840358596 0xf942eb81868063 0x1a3a023c9a11266) (w 0x9ec476405b83de 0x14fc40a89330aaa 0x9141dd405f838e 0x44435a867b0fc2)) (q (w 0xcc3cd861900fe 0x25644b18685005e 0x17e436f85f70a46 0x126c00780110652) (w 0x1994018845f0572 0xf4070894c80c7 0x196c32c86fb0b12 0x19601883290cc2)))))))) (q (q (q (q (q (q (q (w 0xbc16082f9047d 0xd1c29183410ef2 0x105c347871d0dbe 0x1ee03183010fca) (w 0x7c417e83630091 0xc4032867b1152 0x18c231849b001e 0x40c342404980f6)) (q (w 0x1ec03180110d1e 0x1c4400785090092 0x482008c00f0a12 0x69401b89670232) (w 0x804332888304fa 0x14fc40a89330aaa 0x4401881c70006 0x259c02f40498d42))) (q (q (w 0xc423180030d42 0x1c4400880490cca 0x3c283800f0a12 0x8e02a80230023) (w 0xfcc053817110ed 0x23403c8327022a 0x117c127856f01d6 0xc329800f0606)) (q (w 0xa3a018c0230326 0x93c01884d3121a 0x1e3422a82b30326 0x194c0078011060a) (w 0x25fa018c0030046 0x15bc437808d026a 0xc3298193049e 0x1424018800f0046)))) (q (q (q (w 0x14243774031801e 0x18d2024c023001e 0x634018405581f2 0x8c32981930092) (w 0x17202fc00f0006 0x1acc06a831f031e 0x45403882ab004a 0x1341f9822d014e)) (q (w 0x440468079064e 0x1b2c02f856f01d6 0x64c12780490062 0x3c00180230ca6) (w 0x342001c00f0a12 0x1052007c07100ce 0x95c0014011848a 0xc22f82dc8047))) (q (q (w 0xc0422f84a2804b 0xc6434d40318006 0x1d6c17484170ba6 0x126001889f00ea) (w 0x1214056802f0fb1 0x174c17486530b16 0x246c2f1404d8cf6 0x2b41bd879b03fe)) (q (w 0x44c1748413081a 0x8422d84170722 0x19cc34b87851142 0x1b5c1f285b30ca6) (w 0x178428285910a7e 0x1d439c405d8bf6 0x1a5a02fc00304ee 0x13629f86d7009a))))) (q (q (q (q (w 0xba4089845b0d2d 0x134001815b0eb2 0x1c44012869d02b6 0x1960fa800280c7) (w 0xa038c2870005 0x5d4001407982e6 0x20e061800280f7 0xa045c0c10005)) (q (w 0x2f4001408d84d6 0x26613780028127 0xa04dc2730005 0x9c400140a184ea) (w 0x2be13b8002814f 0xa05ac02302d9 0x7dc00140b982de 0x2fe1348002817b))) (q (q (w 0x1bfa060c2890005 0x1cd400140c38046 0x34e1218002818b 0xa06ac2530005) (w 0x150c00140e98eb6 0x44601181688207 0xa08cc7e90005 0x994001412184da)) (q (w 0x4ee01187ca8247 0xa09ec2670005 0x1d0c00141479122 0x58646e800282b3) (w 0xa0b1c43b0005 0x23840014167913e 0x5b6140800282d3 0xa120b7c2e50005)))) (q (q (q (w 0x8c00041718046 0x5ce15180028003 0xa0bac2b10005 0x1cec00141779212) (w 0x61e366800282f7 0xa0c5c18b0005 0x236c001418d8586 0x6563f58002831f)) (q (w 0xa0cfc7330005 0xb3400141a58592 0x71616880028367 0xa0ebc9210005) (w 0x27400141e19322 0x7ae4968002813b 0xa0f6c4830005 0x524001415d82ba))) (q (q (w 0x55e0ab80028293 0xa0f7c7a50005 0xb8400141f585ba 0x7fe171800283ef) (w 0xa109c2e70005 0x8c436421b9066 0x4de09b80028473 0xa11fc9850005)) (q (w 0xbd4001419b8336 0x91e3ac80028487 0xa129c7b70005 0x1f1c001425592ae) (w 0x2ce059800284af 0xa051c0230145 0xa2c00141dd83ba 0x8e01181de8007)))))) (q (q (q (q (q (w 0x1a820efc0250d39 0x13c40ef868f00ba 0x1c44031815b0a1a 0x77e11e811480c7) (w 0x8f6327843d0c11 0x4440be817f0be9 0x1fc410401b8036 0xbc0728537015a)) (q (w 0x44629f86d704b2 0x51e10d814703bd 0x162c24280ad005e 0x1b5c088867b0ca6) (w 0x172088c0630a7e 0x13c4347869d0036 0x14fc36b80e5000a 0x1a8402f80ad0f36))) (q (q (w 0x9428680630222 0xbc04b401b8e22 0x1b5c0448485044a 0x1bc114405d8aca) (w 0xba43d884150466 0x29c089811704f2 0x1a2435781af02f2 0x1a844bd80bd0106)) (q (w 0x9600d802502b6 0x7ba031c083015d 0x6e2012c01b004a 0xb4363835b002e) (w 0x105445883ad0cf6 0x1a3c08281ad0362 0xc9c08088cb10e2 0x20c08a824902de)))) (q (q (q (w 0x9418186a10172 0x6c05e80630036 0x93c06240178e22 0x194c42186a28037) (w 0x9e41f28571004b 0x25e041802d814e 0x16cc1e580490d29 0x3a420b83e50d8e)) (q (w 0x72a024c67b00ea 0x19ec02486490112 0x3a43b881910812 0x1b403a806502ce) (w 0x2340f2815b002e 0x12603d8097017e 0x82a04bc5d30d35 0x1a52082c689035e))) (q (q (w 0x32c0304111928e 0x7da030c291019e 0x52c0308373085a 0x64408a80e9036a) (w 0x69410d804b00ea 0x4dc031808304a6 0x1860188049002e 0x43a031c577053d)) (q (w 0x10543b882c70672 0x1d40c8811503be 0x4dc02f821b015e 0x12400b80830197) (w 0x1d9c179404980c2 0x126388804880c3 0x1260248507002d 0x33e0ca814902ed))))) (q (q (q (q (w 0x4ec003808700b1 0x184433b85370f62 0x14434481af020a 0x5ac05d802f0d46) (w 0x78c34740078a0e 0x3140cf862700fe 0x56c00381490cf6 0x2e4067817b04f2)) (q (w 0x5c283824303de 0xafc15040078092 0x1c2b786ef03c2 0x17d2003c04902f6) (w 0x1c0df87670dde 0x5c024817b04f2 0x9e44758870800f 0x5e121873902f6))) (q (q (w 0x5a028c189014d 0x1e02480070e22 0x1a00bc2790131 0xafc01a40078106) (w 0x16604786ef0093 0x26a048c0910d2d 0xab4147409984f2 0x24c2b740038006)) (q (w 0x3a622f8122819f 0x41629b80890479 0x1b5c242802f0069 0x2404001410f8a7e) (w 0x1a7431483ef077e 0x14dc079800380fe 0x117c0fa853f0dae 0x1141ff894481e7)))) (q (q (q (w 0x1a7422d871b0226 0x9640ad83e50b66 0x7d419480f3005e 0x194c34280b708be) (w 0xa022c6a10d2e 0x38c34b86530102 0x7d429f86d7008a 0x43c329400388be)) (q (w 0x7d400180458cf6 0xe286800708be 0x116c010804f0145 0x1a1434b869d0ce6) (w 0x1b5c22f81f50d42 0x172c36f85930a7e 0x94a010c6530a0a 0x38c07380ad005e))) (q (q (w 0x1c0018020809f 0x94a001c68f01f2 0xdec05683bd067a 0x861748401080a) (w 0x6cc19e80750771 0x8444e809304a6 0x1fc040862907da 0x19ec2978561009e)) (q (w 0x8ec0f581dd0ae2 0x1a14329807b1226 0x1ec351845f095a 0xc28380070006) (w 0x8407e86ee8043 0x1c074807b0006 0x14b441580e48043 0x88437a8549010a))))))) (q (q (q (q (q (q (w 0x159436b823b0fba 0x1b141028170809f 0x45403a81391302 0x31c049816f014e) (w 0x58c3cb81830476 0x14fc2bb884304f2 0x116c013849e818f 0x172c449869d0d2e)) (q (w 0x210c0c180c70a0a 0x15dc262815b0f2e 0x61a013c1370a7e 0x14fc2bb80270476) (w 0x1c01080030d46 0x1a3c00185070ca6 0x4dc03086ef004f 0x28a001c0210006))) (q (q (w 0x172c34b869d08b6 0x14fc36b87050a0a 0x1b7c044881a8043 0x194c3c6854d08aa) (w 0x1c0018027060a 0x17aa013c05b0007 0x141c0fa40618796 0x38e22f869d018f)) (q (w 0xafc0b981010229 0x8040b840e98606 0x17d407d84b1028a 0x74c1ad895d112a) (w 0x17041f285d70c32 0x3a4079c45b0a0a 0x3a402480f281d3 0x117c06386a10d0a)))) (q (q (q (w 0x164283869701c6 0xc013845f018e 0x9244374003800e 0xc0c05c81b1022a) (w 0xe001868e8093 0xd4418782b70041 0x1a5c34e86850ce6 0x31c00180070d42)) (q (w 0x28a02cc02708be 0x28e177845b066a 0x166013850700b1 0xacc1bf82ef0b71) (w 0x134c3c6854d08aa 0x1c1405140e3860a 0x141429185930b96 0x19f434486690dbe))) (q (q (w 0xc07180590d0e 0x9c003845f018e 0x1e04b86948007 0x1daa013c41d0975) (w 0x91c0f684bf052a 0x13434e40598006 0x136018815b00b2 0x1a8413c82bf11ad)) (q (w 0x134065810304b2 0x1ec1fc40318062 0x29c13c8024809b 0x1ce41f280750ae2) (w 0x6ea012c03100f6 0x2bc0e2829100ea 0x9402f821b0206 0x96018845f0006))))) (q (q (q (q (w 0xc622f850b03e9 0x148c073835f0799 0xbc1af40598dbe 0xf0c23f818080bf) (w 0x1e5c11d839f009e 0x4e434e86a30ca6 0x794032806d022a 0x1a843428045005a)) (q (w 0x14142e0853f0172 0xc01885fb0bc2 0x116001850b004a 0x19cc34280910d39) (w 0xc428285cb02b6 0x960018025008a 0x15c4351809901dd 0x96012804587ca))) (q (q (w 0x13e01782bf0209 0x19ea048c4850ca5 0x162c03f829710ba 0x148c05680030f36) (w 0x9601286530dbe 0xe5a018c0310005 0x22432940978112 0x6ea063c79b0147)) (q (w 0x245c2f9801300de 0x225430c4013811e 0x184c1ee88ff042e 0xab435582bf0d42) (w 0x167c2e085e1075e 0x17ec351808906fe 0x1a7434286df0a0a 0x4c2858653060a)))) (q (q (q (w 0x4e00180250062 0x1a8435184410d2d 0xc285869d0ce6 0x14142e08025060a) (w 0xc28480310026 0x9628480028027 0x1a1433981e70d2d 0x1bc47582288197)) (q (w 0xc0f081bb0256 0x4c05e817b04f2 0x39e193801281c7 0x10541748975000d) (w 0x5643d880e710e2 0x56c0bd82790316 0x38c00980bd015e 0x1bc08c40078062))) (q (q (w 0x17cc0f081bb0256 0xc0bd8509000e 0xa9408a40078026 0x1c406087b10466) (w 0x1be009817b04f2 0x7cc342805f0069 0x1ec411980bd0316 0xc40bd82790c72)) (q (w 0x17e0378013000e 0xafc115824b1119 0x2fc08a80350256 0x2f4057406f811e) (w 0x1c4060806f017f 0x1c02f85f302f6 0x1ec202fc0130062 0xfc28b406f931a)))))) (q (q (q (q (q (w 0x7e431c810d06be 0x4fc0e6811503c2 0x1bc3d885f50256 0x148c05c86a10e0a) (w 0x9e434286730dbe 0x36c2018406807f 0x167c18280cb06fe 0x1a1433986df0b52)) (q (w 0x4c053803f00df 0x2f4018805f000e 0x142c00980bf0026 0x143cd40078006) (w 0x1636f852301ca 0xe7a01fc083000d 0x8cc113807303f6 0x234009877711ce))) (q (q (w 0x109c072405f800e 0xd401782bf0126 0xd600380ad0062 0x19cc03780050041) (w 0x1a14351805f006a 0x2b436f8523007e 0xc2858031000e 0x8cc373879a8007)) (q (w 0x5c29f8577053a 0x4c0018007015a 0x18e404980068007 0x4c05e800301da) (w 0x1c440164003804a 0xdfc04487de800f 0x19ec18d88d30e32 0xaa009c6df0b3e)))) (q (q (q (w 0x6ec1c380690016 0x24642f980030856 0x864307400b81d6 0x11ec15f82ad0676) (w 0x5bc08a812d029a 0x17cc23080b90006 0x1c01681b30016 0x118400187db0cf6)) (q (w 0x3447940078366 0x118400186a30476 0x23c0d9853f0aca 0x1c0168653060a) (w 0xfa44804007815e 0x15e43d382970cf6 0x143435186530476 0x1c0f2853f0aca))) (q (q (w 0x2e0ed8262800f 0xb1443181b10d55 0x11c4355400d80f6 0x1a3a00bc07b0176) (w 0x452010c68500c2 0x1c230828300ca 0x1ec01680b90006 0xa0c0b78114804b)) (q (w 0x1184012850b0ade 0x1c001807b0172 0x19ec0308648804b 0x13dc01280448057) (w 0x31c33d4007800e 0x118400187db004b 0xb600380ad00f6 0x1e6a018c083000d))))) (q (q (q (q (w 0x194c4cf868f037a 0x1cc31c83bb0786 0x1c056806b0126 0x19ea01ac031005a) (w 0x16a401880350c9a 0x2b401686df0a46 0x17ca016c07b000e 0x1c01680358126)) (q (w 0x18ac0138648805b 0x19ec3cd808905da 0x17dc4af88d2804f 0x22429885330992) (w 0xac323403f8b16 0x19ec44e803f0ca2 0xc00680930a16 0x1ec2308007015a))) (q (q (w 0x15a006c031005a 0x1cc44e83bb09f2 0x2b4285806b0126 0xc4016807b000e) (w 0x84351400d801a 0xae33d850b0043 0x360168031001a 0xb4006850b019d)) (q (w 0x1ac42f400d800e 0x9e4081402d88e6 0x34351865307aa 0x3401a8006801b) (w 0x1ec05e8212800f 0xc003820708c2 0x55c1048162801b 0x11843c88477022a)))) (q (q (q (w 0x34098807b0172 0x672018c003000e 0x6d40ae88d102da 0x1c00681310062) (w 0x1c7434740078006 0xd1c15583871162 0x6c400b8343054e 0x5bc284847508f6)) (q (w 0x1f8c05c82bb022a 0x1ec2308003000e 0xaac04a85c2801b 0x11c419b82fb0a06) (w 0xc600180bb0fb2 0x13f405580cd0a6d 0xafc23b8015020e 0x1424018802f0362))) (q (q (w 0x844107815902de 0xaec08a8065014e 0xc00387e30172 0xf0c404831a8063) (w 0x2ac02c40358cf6 0xbc15f8015020e 0xc401a8503002e 0x1f8c00682ad058a)) (q (w 0x5bc31c81590a12 0x1940538211041e 0x1ec23082bb022a 0x3605c8003000e) (w 0x6428c89930d1d 0x1f7c1d5879b0012 0x167c29180910146 0x124c15583090dbe))))))))) (q (q (q (q (q (q (q (w 0x140a004c0070006 0xe1c33d80090f46 0x142439c804d06f6 0x194053821102b2) (w 0x1c23082bb022a 0x1ec00680b90006 0xf0c05887728013 0x1a3c38e899f0aa6)) (q (w 0x1c740588552802b 0x22743478015004e 0x5bc31c800d0012 0xaec08a80650a12) (w 0xc003807b08c2 0x19402840098172 0x6fc05c82bb022a 0x1ec23080070012))) (q (q (w 0x5bc2b740098006 0x118415d81150a12 0x1c05c800300f6 0x3604180098012) (w 0x2274013880f0029 0x2b400680930c72 0xc0048509011a 0x2428480cf000e)) (q (w 0x23ac2814009800e 0xb5421b846f073a 0x7d4005811503c2 0x19ec02787390096) (w 0x10443b88849116a 0x1424036807504f2 0x86c057809b028e 0x360048003000e)))) (q (q (q (w 0x28409080750f11 0xb1431d81150182 0xc6c03185a0802b 0xaa427785030786) (w 0xcf40df80d50986 0x18ec24a8263055a 0x95c13c81e102da 0x194a00bc253034a)) (q (w 0x26a00cc53f00ba 0x11840a9802783c2 0x1c00a867b002e 0x5600680090006) (w 0xec200bc09704a9 0x5c323837f0162 0x6d433d8117002f 0xbc429889d0f12))) (q (q (w 0x18e40f2807500da 0x6cc12981a50a12 0x340048003000e 0xb141fa4031802a) (w 0xd623080030ff6 0x26c0f288530031 0x2401a867b015e 0x2410d80150062)) (q (w 0x95c0598114802b 0xc8c0cd81088033 0xf9c01480d101ae 0x1c1dd83ef0fc2) (w 0x213c32940298182 0x45c29f85650063 0x19c014867b1116 0x28409081e500ea))))) (q (q (q (q (w 0x11840a981150182 0x3400480030032 0x5c33d4019802a 0x6d408b84730782) (w 0x18e40178853113a 0x79403a806d0a12 0x7d40d98253034a 0x640068009000e)) (q (w 0x8340178150802f 0x1cbc02b4029822a 0x1d41dd83c3089a 0x227401480a10242) (w 0xc23081530032 0x5c36f85b50012 0x1a006c00d002a 0x2ba006c00d0a12))) (q (q (w 0x79401840198012 0x19ec44581170032 0x118429f800d0aca 0x86c00a8003002e) (w 0x203c012400d8012 0x5600680ad0006 0x394017802d0279 0x5e05686df0a46)) (q (w 0x5c2fb83070ce9 0x7d405685f90f36 0x108200bc509113a 0x142436f85a9113a) (w 0x20c0498017015a 0x36003800d002a 0x1bbc12b800b0229 0x15ba005c5090ade)))) (q (q (q (w 0x54c01380158a12 0x24006800b08c2 0x52005c003000e 0x3400580158126) (w 0x54004821b000e 0x1c2838007001a 0x6940b088528013 0xc0c0da80390366)) (q (w 0x21bc124814f0092 0x2400180070262 0x1c03581fe800f 0x254a001c0030012) (w 0x194c34b869d0932 0x8ec023864a800f 0x1c1c4b989330c8a 0x10cc47940098a0a))) (q (q (w 0x1dbc0d3400b8df2 0x19ba006c1c712e6 0x1414383800d0c0a 0x36001845f0ffa) (w 0x2601d80090081 0x19fc2ad80dd03f9 0x25cc0d386db0c8a 0xc142828707038e)) (q (w 0x2c00ac0030ca6 0x147c00483050ca6 0xc24d800d0bf6 0x1c350400982b6) (w 0x2400185050b82 0x14dc01180e48013 0xc04c89a0801b 0x3c05040178012)))))) (q (q (q (q (q (w 0x18e425481970332 0x1c075845f01da 0x5c18286530016 0x14142fd85c10a3e) (w 0x23d2003c0030012 0x1b6c34b40098346 0x242828707038e 0x36411a86fb007a)) (q (w 0x15c40e388151266 0x194c282870707ca 0x3e2a580b48013 0x5e0f48235043d) (w 0x2600180090d41 0x21ca00cc15b015d 0x62011c0030a12 0x8c112897303ca))) (q (q (w 0x194c182808901f2 0x17ec28f85050e0e 0x1c00480550006 0x2140e18748800f) (w 0x148c29b8713001a 0x17ec28f80170dbe 0xdc48d88288013 0x1e5c00680170446)) (q (w 0x1b7c29186a30476 0x3608f85fb0a3e 0x1e5c414891b0445 0x17ec28f894f002e) (w 0xa00cc0370086 0x194c34b849b001a 0x57c33681d88047 0xa3c08d818502ca)))) (q (q (q (w 0x14142e0869d08b6 0x17ec28f811f070a 0x59428c8928804b 0x1c4c29380850286) (w 0x170408f84670a6e 0x75433840278a0a 0x185c156802f0086 0x1a6c3ba856b004e)) (q (w 0x170426280250222 0xc34b80258a0a 0x8e00380230ca6 0xbc1a1836f0c31) (w 0x1c2838022804f 0xa614c87128047 0x22ec1a182ad0025 0x10c196836f0a16))) (q (q (w 0x23c44b8029005e 0x2242fd851f0446 0x194c001811f060a 0x4e00380230a0e) (w 0x4c016c0f900f9 0x11aa009c023000e 0x1d3c22d823b028a 0x24942e28507098a)) (q (w 0x22408f82230052 0x14142e083050ca6 0xb400185fb0a3e 0x1e01180070026) (w 0x742007c00f0a29 0x7440ec401385a6 0xb4c0b28481134a 0xa3c28285c112a6))))) (q (q (q (q (w 0xdc0074023823e 0x25cc004817f0046 0x15c440a86dd046e 0x47c282870707ca) (w 0x141438381a68013 0x7c44480b4801f 0x126c283800c8047 0xa632986970006)) (q (w 0xf8417e8321094d 0xfac03983bb0fc2 0x1e6c03f849b001a 0x162c33d80e5005e) (w 0xc05686df0a46 0x71c06c88f4801b 0x34221801711ee 0x140728697023e))) (q (q (w 0x148c00380ad08be 0x1c1c1f285710dbe 0xa42fd851f0a0a 0x119a002c6530006) (w 0x170400e856b0026 0x92006c11f0a0a 0xc00286970a0e 0x3400b80088027)) (q (w 0xdc34b811f0026 0x2b4243879b01ca 0x147c36f8523000e 0x194c00180050bf6) (w 0x1714085810c800b 0x1e6c2c583608013 0x1e5a006c53f0dae 0x10c33880190342)))) (q (q (q (w 0x5e0d082228027 0x6a200cc25d0005 0x2494004401d8666 0xf9411b82350bae) (w 0x19ea004c933102a 0x200400440258f7a 0x22f42b280168013 0x7200bc7550a7e)) (q (w 0x14fc29b85550406 0x5f401140298006 0x1382011c1a90356 0x56c1bd81ab043a) (w 0x16b425c877108b2 0x17ec2f0853f0aaa 0xc40db86288063 0x16ea018c07f0006))) (q (q (w 0x20ac421817103d2 0x19cc34286a30ae6 0x2b40e081c30062 0x15542f080e5003a) (w 0x20404285230aee 0x14dc36f853f0bf6 0x9424d84630006 0x7601480050a0e)) (q (w 0x7600e80f70005 0x3dc00186fb0d41 0xe243b840298006 0x204314807f036e) (w 0xb3c2c382bc8063 0x1a1407f83310e0a 0x118c01880358806 0x21400184850b26))))))) (q (q (q (q (q (q (w 0x148c07280ad0a6e 0x1d240d540318dbe 0x1214018867a806f 0x4c33986df0a46) (w 0xc00280290a0e 0x8740114013803a 0x1e2422c837b09c2 0x214072867b0032)) (q (w 0x15542f0807f0112 0x14fc2fd85370a46 0x7624d80030dbe 0x7423080190049) (w 0x7c41d980168033 0xbc00280130006 0x1a840048002802f 0x1400984630032))) (q (q (w 0x1400e80128013 0x19ec3c583ae8033 0x9c45d8017055a 0x342cf80ad01c2) (w 0x1400980090dbe 0xc00c8033005e 0x260c092868e801b 0x141c12e867b0112)) (q (w 0x24285800308c2 0x194c0028013001a 0x2612686ca800b 0x10c29f87d30889) (w 0x4bc03c8114801b 0x8b411880af02b2 0x5e11981768027 0x20a42a28129006d)))) (q (q (q (w 0x141c01440198386 0xf4c0e784de803b 0xf5c2dd858109ca 0x16d434786a30b1e) (w 0x7942fd85e10dbe 0x2b40e081c30026 0x1114243800d00fe 0xc24d804308c6)) (q (w 0x1a1424580348047 0x118c04e80430806 0x111436f85930a46 0x9601183a50006) (w 0xad404382410031 0x1a8c34e867b110a 0x10c29f85550d1e 0x8c222800d004a))) (q (q (w 0x118c00e84c5042a 0x142c00180050052 0x16a006c6730052 0x7401480050a16) (w 0x5d4001400d801a 0x25cc0ad81688033 0x8cc13c886f022e 0x15543508933102a)) (q (w 0x1400185070a7e 0x2f40b1822c803b 0x24cc40a823304f2 0x8e00286a10006) (w 0x9600180bd0319 0x203c00940278106 0x1a3c07a807f017a 0x1fec1e182c50a16))))) (q (q (q (q (w 0x8c404181488027 0x7bc05e8079045a 0x4c33d8021114e 0x4e28586df0a46) (w 0x1fec1e180170e7d 0x11843f6847d0d46 0x9c01540178026 0x1400980170043)) (q (w 0x4e0068023003a 0x2f400188a704b5 0x6436f85230056 0x14006801d0026) (w 0x4c00c400d8046 0x8c0068021000a 0x1a3a002c01d000a 0x474000400d8a12))) (q (q (w 0x262c00781a9003e 0x148c044845511f6 0xc1429f85550dbe 0x3b407c83fd0a12) (w 0xc0028055038e 0x11f411c84cc8003 0xab428b84790a9e 0x2dc3ef8117023a)) (q (w 0x262c1bf800f0352 0x22422a854d11f6 0x14fc2aa86df0a46 0x142418283e50bae) (w 0x15407c81c70002 0x126c00180050ca6 0x1c041a582ae8003 0x10c3ef82f1078e)))) (q (q (q (w 0x1a8c339837f1286 0x1b7c2d486850d42 0x199c0fe86708027 0x6611f8922802f) (w 0x1d405784a50265 0xdec0c787df055a 0x22c28681bb0856 0xc1432980890c72)) (q (w 0x1407680010006 0x71c11d8018803b 0xc1400186810d06 0x4a00cc53f0aca) (w 0x194c0448001003a 0x2740018005060a 0x3e400640018006 0xc0008013000a))) (q (q (w 0x1418286530112 0x3627b80048003 0x22c31c40018002 0x23cc284894e803b) (w 0x159402188fb11de 0x22407c853f126e 0xc00283050ca6 0x60008007015a)) (q (w 0x56c0eb80090a19 0x1a2c47d81c7001e 0xcc2004c0f90ade 0x266c1a386730086) (w 0xdec07583ab0786 0x10ac0c782e90376 0xc1436f859f0b26 0x118425280be803f)))))) (q (q (q (q (q (w 0xab41a3845707ea 0xba407580ff0662 0x164c00f80df0ce6 0x18e4215818f0dbe) (w 0x14076801d0012 0x21ba004c0030002 0x45c286801d849e 0x1a2c47d81c70352)) (q (w 0x3e429f85550326 0xc00280010a12 0x862f98004803f 0xbac11983c70e95) (w 0x21c08b822f080e 0x2940d4807f01b6 0x1a8c101801306fe 0x1b7c2d486850d42))) (q (q (w 0x14fc2aa83e50bd2 0x2400f8013860a 0x19cc00280010006 0x37c06e80168047) (w 0x2400f80230086 0x118c00283050006 0x42004c00509ee 0x22c021839905d2)) (q (w 0xc143c6856f08aa 0x8412281ba8023 0x2400080050022 0x4d405440118006) (w 0x1fc1e1824f003a 0x27c0f385ff0e16 0x1e3422a81930a9a 0xc1436f859f01d6)))) (q (q (q (w 0x10c2848012802f 0x40048011002e 0x4e3398003000a 0x13541a38219002d) (w 0xcb415980110192 0x40048013005a 0x600283050006 0x10bc15583870f99)) (q (w 0x1f8c28640098ade 0xc0417d84610012 0x15bc3778001024e 0x1ff40124009800a) (w 0x22c004845f000e 0x2600080050ade 0x10ac0c7830101a5 0x400180210376))) (q (q (w 0x125408a40098012 0x29c12880710a06 0x136c27084e303ca 0x178412b813308b2) (w 0xdfc3ef82ad0bf6 0xbc03b4011860a 0x1b7c2d48937080e 0x4423081328027)) (q (w 0xf0c1568013015a 0x194c044887f0fbe 0xdfc0c9856f0002 0xc36f859f0a9a) (w 0x6c0048005060a 0x4628680050326 0xcfa00bc0c30031 0x56c252800f06d6))))) (q (q (q (q (w 0x116427081e5015e 0x4cc23085fb0bc2 0xab400980ad01ba 0xc00b837f0fbe) (w 0x2418286530112 0x8400280010a12 0x50406240138022 0x3c40bd86210182)) (q (w 0x5543d440178186 0xf0c1b68709111a 0xea410c882d00fe 0x3ac15682c10fbe) (w 0xdfc36f859f0002 0x1baa00cc005060a 0x116408a84e103ca 0x11ec09781148037))) (q (q (w 0x1c427680190036 0x1784284817b0182 0x4c00b837f0bf6 0xc1400480110042) (w 0x460108093000a 0x24e2009c7110009 0x68c479875500a6 0x2b449b802f0066)) (q (w 0x1c00580150112 0x14fc2b280eb0ca6 0x2418280030022 0x8400280010a12) (w 0x71c00740078026 0x86415686f3005e 0x72430c830506da 0x2f404980af02b6)))) (q (w 0x5c29f85550d42 0x4c01080070006 0x3400480050002 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h62 h73 h79 h95 h96 h97 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s2500203 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u18 Z1299 18),(R Z2297 u61 61),Z3886⟩,⟨(R u15 Z518 15),(R u32 Z1512 32),Z2654,Z4129⟩,⟨Z818,Z1892,Z3117,Z818⟩,⟨(R u18 Z1083 18),(R (R Z2086 u9 9) u33 33),Z3639,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1364 u31 31) u59 59),Z2344,Z3930⟩,⟨Z612,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),(R (R Z4164 u62 62) u126 126)⟩,⟨Z936,(R u98 Z1943 98),Z3335,Z936⟩,⟨Z1135,(R u98 Z2161 98),Z3724,Z1135⟩⟩,⟨⟨Z319,(R u32 Z1407 32),(R u63 (R u15 Z2398 15) 63),Z4034⟩,⟨Z654,Z1778,(R (R Z2804 u114 114) u126 126),Z654⟩,⟨(R u18 Z982 18),(R (R Z2008 u111 111) u119 119),Z3495,(R u18 Z982 18)⟩,⟨(R u32 Z1184 32),(R (R Z2222 u111 111) u123 123),Z3789,(R u32 Z1184 32)⟩⟩,⟨⟨Z405,(R (R Z1469 u31 31) u61 61),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z4061⟩,⟨(R u15 Z735 15),(R u98 Z1836 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u15 Z735 15)⟩,⟨Z1032,Z2040,Z3575,Z1032⟩,⟨Z1227,Z2252,Z3837,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1319 82),Z2307,Z3901⟩,⟨(R u15 Z531 15),Z1534,(R Z2670 u50 50),Z4136⟩,⟨(R (R Z828 u79 79) u96 96),Z1905,(R u128 (R u127 Z3296 127) 128),(R (R Z828 u79 79) u96 96)⟩,⟨(R u82 Z1103 82),(R u73 Z2103 73),Z3651,(R u82 Z1103 82)⟩⟩,⟨⟨Z293,(R Z1388 u95 95),Z2357,(R (R Z3939 u62 62) u126 126)⟩,⟨Z616,(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125),Z616⟩,⟨(R Z941 u17 17),Z1958,Z3385,(R Z941 u17 17)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2191 u59 59),Z3739,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z1424,Z2435,Z4041⟩,⟨Z706,(R (R Z1795 u67 67) u97 97),Z2878,Z706⟩,⟨(R u82 Z998 82),Z2013,Z3505,(R u82 Z998 82)⟩,⟨Z1192,Z2228,Z3803,Z1192⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1478,(R (R Z2619 u55 55) u59 59),Z4105⟩,⟨(R (R u15 Z750 15) u31 31),Z1852,(R (R Z2991 u50 50) u62 62),(R (R u15 Z750 15) u31 31)⟩,⟨(R Z1044 u17 17),Z2044,Z3591,(R Z1044 u17 17)⟩,⟨(R u57 Z1239 57),Z2256,Z3858,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3909⟩,⟨Z548,(R (R Z1552 u96 96) u126 126),Z2680,Z4153⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),Z3318,(R u82 Z907 82)⟩,⟨(R u82 Z1114 82),(R u34 Z2128 34),Z3684,(R u82 Z1114 82)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1393 u95 95) u123 123),Z2368,Z3951⟩,⟨(R u15 Z622 15),Z1754,Z2757,(R u15 Z622 15)⟩,⟨Z961,(R Z1982 u55 55),Z3462,Z961⟩,⟨Z1167,Z2198,Z3756,Z1167⟩⟩,⟨⟨Z363,Z1436,(R Z2460 u64 64),Z4048⟩,⟨Z718,(R u34 Z1801 34),(R (R Z2884 u55 55) u64 64),Z718⟩,⟨(R u82 Z1008 82),Z2019,Z3536,(R u82 Z1008 82)⟩,⟨(R u32 Z1200 32),Z2233,Z3816,(R u32 Z1200 32)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1496 u95 95) u125 125),Z2630,Z4112⟩,⟨(R u32 (R u15 Z783 15) 32),Z1867,Z3071,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1053,Z2052,Z3614,Z1053⟩,⟨Z1262,Z2262,Z3868,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1344,Z2330,(R (R Z3917 u62 62) u126 126)⟩,⟨Z599,(R u32 Z1623 32),(R Z2699 u114 114),Z4158⟩,⟨Z924,(R u98 Z1936 98),Z3327,Z924⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),Z3706,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z315 15),(R u32 Z1400 32),(R u63 Z2390 63),(R (R Z3960 u62 62) u126 126)⟩,⟨(R u15 Z634 15),(R Z1768 u33 33),Z2782,(R u15 Z634 15)⟩,⟨Z970,Z1988,Z3488,Z970⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2218 u111 111),Z3765,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z400,Z1452,Z2488,Z4055⟩,⟨Z723,(R u34 Z1813 34),(R u57 Z2922 57),Z723⟩,⟨Z1021,Z2029,Z3560,Z1021⟩,⟨Z1212,Z2241,Z3829,Z1212⟩⟩,⟨⟨(R u73 Z486 73),Z1500,(R (R Z2645 u119 119) u123 123),Z4122⟩,⟨(R u32 (R u15 Z787 15) 32),(R Z1877 u33 33),(R (R Z3094 u59 59) u64 64),(R u32 (R u15 Z787 15) 32)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2060,Z3620,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1288,Z2269,Z3882,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u18 Z1305 18),(R Z2299 u61 61),Z3895⟩,⟨(R u15 Z519 15),(R u32 Z1514 32),Z2655,Z4131⟩,⟨Z821,(R (R Z1900 u69 69) u97 97),(R Z3121 u123 123),Z821⟩,⟨(R u18 Z1087 18),Z2091,Z3641,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1366 u31 31) u59 59),(R Z2354 u62 62),Z3931⟩,⟨Z613,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2726 u55 55) u61 61),(R (R Z4167 u62 62) u126 126)⟩,⟨Z937,(R u98 Z1948 98),Z3337,Z937⟩,⟨Z1141,Z2166,Z3726,Z1141⟩⟩,⟨⟨(R u15 Z320 15),(R u32 Z1412 32),(R u63 Z2399 63),Z4038⟩,⟨(R u73 Z663 73),Z1780,(R (R Z2805 u114 114) u126 126),(R u73 Z663 73)⟩,⟨(R u18 Z983 18),(R (R Z2009 u111 111) u119 119),Z3496,(R u18 Z983 18)⟩,⟨(R u32 Z1187 32),Z2223,Z3794,(R u32 Z1187 32)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1470 u31 31) u61 61),Z2594,Z4063⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1837 98),Z2965,(R (R u15 Z747 15) u31 31)⟩,⟨Z1038,Z2041,Z3578,Z1038⟩,⟨(R Z1230 u96 96),Z2253,Z3842,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1325 82),Z2311,Z3902⟩,⟨Z532,(R (R Z1548 u96 96) u126 126),(R Z2671 u50 50),Z4137⟩,⟨(R u18 Z890 18),(R u34 Z1906 34),(R u128 (R u127 Z3298 127) 128),(R u18 Z890 18)⟩,⟨(R u82 Z1107 82),Z2117,Z3668,(R u82 Z1107 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1389 u95 95) u123 123),Z2359,Z3944⟩,⟨Z617,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2750 u119 119) u125 125),Z617⟩,⟨Z948,Z1962,Z3437,Z948⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2193 u59 59),Z3742,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z1428,Z2446,Z4044⟩,⟨Z713,(R (R Z1796 u67 67) u97 97),(R (R Z2880 u55 55) u64 64),Z713⟩,⟨(R u82 Z999 82),Z2014,Z3517,(R u82 Z999 82)⟩,⟨(R u32 Z1196 32),Z2229,Z3806,(R u32 Z1196 32)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1490,(R (R Z2620 u55 55) u59 59),Z4108⟩,⟨Z777,Z1854,Z3007,Z777⟩,⟨(R Z1046 u17 17),Z2045,Z3596,(R Z1046 u17 17)⟩,⟨(R u57 Z1242 57),Z2257,Z3860,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z185,Z1337,(R (R Z2326 u111 111) u125 125),Z3912⟩,⟨(R u73 Z554 73),(R u32 Z1617 32),Z2681,Z4154⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),Z3319,(R u82 Z910 82)⟩,⟨(R u82 Z1115 82),(R u34 Z2131 34),Z3686,(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1394,Z2370,Z3952⟩,⟨Z628,Z1763,Z2769,Z628⟩,⟨(R (R Z964 u67 67) u81 81),(R Z1983 u55 55),Z3463,(R (R Z964 u67 67) u81 81)⟩,⟨(R Z1176 u95 95),Z2205,Z3758,(R Z1176 u95 95)⟩⟩,⟨⟨Z382,Z1440,(R u128 Z2473 128),(R (R Z4049 u62 62) u126 126)⟩,⟨Z719,(R u34 Z1802 34),(R u128 Z2900 128),Z719⟩,⟨(R u82 Z1009 82),Z2020,Z3540,(R u82 Z1009 82)⟩,⟨(R u32 Z1202 32),Z2235,Z3817,(R u32 Z1202 32)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1497 u95 95) u125 125),Z2636,(R (R Z4113 u62 62) u126 126)⟩,⟨(R u15 Z784 15),Z1868,Z3085,(R u15 Z784 15)⟩,⟨Z1058,Z2053,Z3616,Z1058⟩,⟨(R u73 Z1264 73),Z2265,Z3875,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1349,Z2331,Z3923⟩,⟨Z600,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2700,Z4160⟩,⟨Z926,(R u98 Z1937 98),Z3328,Z926⟩,⟨Z1126,(R u98 Z2152 98),Z3718,Z1126⟩⟩,⟨⟨Z316,(R u32 Z1401 32),(R u63 (R u15 Z2392 15) 63),Z4030⟩,⟨(R Z643 u9 9),(R Z1769 u33 33),Z2783,(R Z643 u9 9)⟩,⟨(R u18 Z971 18),Z1991,Z3489,(R u18 Z971 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3773,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z401,Z1453,(R u57 Z2499 57),Z4056⟩,⟨(R u15 Z725 15),(R u98 Z1826 98),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u15 Z725 15)⟩,⟨Z1023,Z2031,Z3561,Z1023⟩,⟨Z1214,Z2242,Z3830,Z1214⟩⟩,⟨⟨Z497,(R u32 Z1501 32),(R (R Z2646 u119 119) u123 123),(R (R Z4123 u62 62) u126 126)⟩,⟨(R u32 Z793 32),Z1880,(R (R Z3096 u59 59) u64 64),(R u32 Z793 32)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2064,Z3632,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u18 Z1290 18),Z2273,Z3883,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u18 Z1306 18),(R Z2300 u61 61),Z3896⟩,⟨(R u15 Z529 15),(R Z1525 u62 62),Z2656,(R (R Z4132 u62 62) u126 126)⟩,⟨(R (R Z826 u79 79) u96 96),(R (R Z1901 u69 69) u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R (R Z826 u79 79) u96 96)⟩,⟨(R u18 Z1089 18),(R u73 Z2094 73),Z3642,(R u18 Z1089 18)⟩⟩,⟨⟨Z287,(R (R Z1367 u31 31) u59 59),(R Z2355 u62 62),Z3936⟩,⟨Z614,(R u98 Z1735 98),Z2745,Z614⟩,⟨(R Z938 u17 17),(R u98 Z1950 98),Z3339,(R Z938 u17 17)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,Z3733,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z323,(R u32 Z1413 32),(R u63 (R u15 Z2401 15) 63),Z4039⟩,⟨(R (R Z668 u69 69) u79 79),Z1789,Z2859,(R (R Z668 u69 69) u79 79)⟩,⟨(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),Z3498,(R u18 Z985 18)⟩,⟨(R u32 Z1190 32),Z2224,Z3799,(R u32 Z1190 32)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),(R (R Z4064 u62 62) u126 126)⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1838 98),(R u57 Z2968 57),(R (R u15 Z748 15) u31 31)⟩,⟨Z1039,Z2042,Z3579,Z1039⟩,⟨Z1235,Z2254,Z3849,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3906⟩,⟨(R u73 Z541 73),(R (R Z1549 u96 96) u126 126),(R Z2673 u50 50),Z4139⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1910 34),(R u128 (R (R Z3316 u96 96) u126 126) 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1109 82),(R u34 Z2122 34),Z3670,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1390 u95 95) u123 123),Z2362,Z3945⟩,⟨Z618,Z1746,(R (R Z2752 u119 119) u125 125),Z618⟩,⟨Z950,Z1965,Z3445,Z950⟩,⟨Z1156,(R Z2195 u59 59),Z3745,Z1156⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z1429,(R Z2458 u64 64),Z4045⟩,⟨Z715,Z1799,(R (R Z2881 u55 55) u64 64),Z715⟩,⟨(R u82 Z1000 82),Z2016,Z3521,(R u82 Z1000 82)⟩,⟨(R u32 Z1197 32),Z2230,Z3810,(R u32 Z1197 32)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R Z1494 u95 95),Z2623,Z4109⟩,⟨(R u32 (R u15 Z780 15) 32),Z1855,(R (R (R Z3013 u114 114) u121 121) u126 126),(R u32 (R u15 Z780 15) 32)⟩,⟨(R Z1048 u17 17),Z2046,Z3602,(R Z1048 u17 17)⟩,⟨(R u57 Z1248 57),Z2258,Z3861,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1341,(R (R Z2328 u111 111) u125 125),Z3914⟩,⟨Z588,(R u32 Z1618 32),Z2682,Z4156⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1922 34),Z3321,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1119 82),(R u34 Z2134 34),Z3688,(R u82 Z1119 82)⟩⟩,⟨⟨(R u15 Z309 15),(R u32 Z1395 32),(R Z2380 u126 126),Z3957⟩,⟨(R u15 Z632 15),Z1764,(R (R Z2778 u50 50) u62 62),(R u15 Z632 15)⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1984 u55 55),Z3465,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2211,Z3762,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z385,(R Z1442 u96 96),(R u128 Z2475 128),Z4053⟩,⟨Z720,(R u34 Z1810 34),(R Z2908 u119 119),Z720⟩,⟨(R u82 Z1010 82),Z2025,Z3543,(R u82 Z1010 82)⟩,⟨Z1205,Z2236,Z3823,Z1205⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z1498 u125 125),(R (R Z2641 u119 119) u123 123),Z4114⟩,⟨(R u32 (R u15 Z785 15) 32),Z1872,Z3091,(R u32 (R u15 Z785 15) 32)⟩,⟨Z1064,Z2055,Z3618,Z1064⟩,⟨(R u73 Z1267 73),Z2267,Z3880,(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1355,Z2333,Z3924⟩,⟨Z607,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),(R (R Z4161 u62 62) u126 126)⟩,⟨Z934,(R u98 Z1938 98),Z3331,Z934⟩,⟨Z1129,(R u98 Z2154 98),Z3719,Z1129⟩⟩,⟨⟨(R u15 Z317 15),Z1403,(R u63 Z2394 63),Z4032⟩,⟨(R u73 Z650 73),(R Z1770 u33 33),Z2789,(R u73 Z650 73)⟩,⟨(R u18 Z972 18),Z1997,Z3491,(R u18 Z972 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2220 u123 123),Z3774,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z403,Z1455,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4059⟩,⟨(R u15 Z726 15),(R u98 Z1827 98),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u15 Z726 15)⟩,⟨Z1025,Z2033,Z3572,Z1025⟩,⟨Z1215,Z2247,Z3832,Z1215⟩⟩,⟨⟨Z498,(R u32 Z1502 32),Z2647,Z4124⟩,⟨(R u32 Z796 32),Z1881,(R u128 Z3114 128),(R u32 Z796 32)⟩,⟨(R u18 Z1077 18),(R u57 Z2067 57),Z3633,(R u18 Z1077 18)⟩,⟨(R u18 Z1293 18),Z2276,Z3884,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1316 82),(R Z2302 u61 61),Z3900⟩,⟨(R u15 Z530 15),Z1532,Z2664,Z4135⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z1903 u69 69) u97 97),(R u128 (R u127 Z3295 127) 128),(R (R Z827 u79 79) u96 96)⟩,⟨(R u18 Z1094 18),(R u73 Z2097 73),Z3644,(R u18 Z1094 18)⟩⟩,⟨⟨Z288,Z1375,Z2356,Z3938⟩,⟨Z615,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z615⟩,⟨(R Z940 u17 17),Z1955,Z3341,(R Z940 u17 17)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2174,Z3735,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z336,Z1423,(R u63 (R u15 Z2402 15) 63),Z4040⟩,⟨Z671,(R (R Z1794 u67 67) u97 97),Z2872,Z671⟩,⟨(R u82 Z997 82),Z2011,Z3500,(R u82 Z997 82)⟩,⟨(R u32 Z1191 32),Z2226,Z3800,(R u32 Z1191 32)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z4104⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1839 98),(R u57 Z2969 57),(R (R u15 Z749 15) u31 31)⟩,⟨Z1043,Z2043,Z3589,Z1043⟩,⟨Z1236,Z2255,Z3854,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1331 82),(R Z2324 u111 111),Z3908⟩,⟨(R u73 Z542 73),(R (R Z1550 u96 96) u126 126),Z2679,(R (R Z4140 u62 62) u126 126)⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),Z3317,(R u82 Z906 82)⟩,⟨(R u82 Z1113 82),(R u34 Z2125 34),Z3680,(R u82 Z1113 82)⟩⟩,⟨⟨Z300,(R (R Z1392 u95 95) u123 123),Z2364,Z3949⟩,⟨(R u15 Z621 15),Z1751,Z2756,(R u15 Z621 15)⟩,⟨Z952,(R Z1979 u55 55),Z3460,Z952⟩,⟨Z1161,(R Z2196 u59 59),Z3749,Z1161⟩⟩,⟨⟨Z353,Z1430,(R Z2459 u64 64),Z4046⟩,⟨Z717,(R u34 Z1800 34),(R (R Z2883 u55 55) u64 64),Z717⟩,⟨(R u82 Z1007 82),Z2017,Z3524,(R u82 Z1007 82)⟩,⟨(R u32 Z1199 32),Z2231,Z3813,(R u32 Z1199 32)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1495 u95 95) u125 125),Z2624,Z4110⟩,⟨(R u15 Z781 15),Z1866,(R (R (R Z3016 u114 114) u121 121) u126 126),(R u15 Z781 15)⟩,⟨Z1051,Z2047,Z3613,Z1051⟩,⟨(R (R Z1256 u9 9) u17 17),Z2259,Z3866,(R (R Z1256 u9 9) u17 17)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1343,Z2329,Z3916⟩,⟨Z590,(R u32 Z1620 32),(R Z2697 u114 114),(R (R Z4157 u62 62) u126 126)⟩,⟨Z917,(R u98 Z1932 98),Z3325,Z917⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),Z3696,(R u82 Z1120 82)⟩⟩,⟨⟨(R u15 Z314 15),(R u32 Z1399 32),(R Z2381 u126 126),Z3959⟩,⟨(R u15 Z633 15),Z1765,(R (R Z2779 u50 50) u62 62),(R u15 Z633 15)⟩,⟨(R (R Z967 u67 67) u81 81),Z1985,Z3467,(R (R Z967 u67 67) u81 81)⟩,⟨(R Z1178 u119 119),(R (R Z2217 u111 111) u123 123),Z3763,(R Z1178 u119 119)⟩⟩,⟨⟨Z392,Z1447,(R Z2483 u111 111),Z4054⟩,⟨Z722,(R u34 Z1811 34),(R u57 Z2920 57),Z722⟩,⟨(R u82 Z1011 82),Z2028,Z3546,(R u82 Z1011 82)⟩,⟨Z1211,Z2240,Z3826,Z1211⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1499 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z4115⟩,⟨(R u15 Z786 15),(R Z1875 u33 33),(R (R Z3093 u59 59) u64 64),(R u15 Z786 15)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2056,Z3619,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u73 Z1273 73),Z2268,Z3881,(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),Z2342,Z3929⟩,⟨Z611,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2722 u55 55) u61 61),Z4163⟩,⟨Z935,(R u98 Z1942 98),Z3333,Z935⟩,⟨Z1130,(R u98 Z2160 98),Z3722,Z1130⟩⟩,⟨⟨(R u15 Z318 15),(R u32 Z1406 32),(R u63 Z2396 63),(R (R Z4033 u62 62) u126 126)⟩,⟨(R u73 Z651 73),Z1777,Z2795,(R u73 Z651 73)⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),Z3493,(R u18 Z981 18)⟩,⟨Z1182,(R (R Z2221 u111 111) u123 123),Z3787,Z1182⟩⟩,⟨⟨Z404,Z1464,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z4060⟩,⟨(R u15 Z729 15),(R u98 Z1828 98),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u15 Z729 15)⟩,⟨Z1027,Z2039,Z3574,Z1027⟩,⟨Z1218,Z2250,Z3835,Z1218⟩⟩,⟨⟨Z512,(R u32 Z1503 32),Z2652,Z4127⟩,⟨Z814,Z1886,(R u128 Z3115 128),Z814⟩,⟨(R u18 Z1081 18),(R u57 Z2076 57),Z3635,(R u18 Z1081 18)⟩,⟨(R u18 Z1297 18),Z2285,Z3885,(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
