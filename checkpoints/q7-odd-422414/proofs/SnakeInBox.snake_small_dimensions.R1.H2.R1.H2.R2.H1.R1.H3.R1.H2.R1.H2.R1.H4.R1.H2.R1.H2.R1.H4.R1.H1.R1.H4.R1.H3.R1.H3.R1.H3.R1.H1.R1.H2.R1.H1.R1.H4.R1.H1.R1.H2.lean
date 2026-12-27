import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2514915 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 12416524441) (lf 3178789) (lf 17314168838)) (node (lf 118208171548823) (lf 14027399305) (lf 3449251) (lf 118208171548823)) (node (lf 2214797329) (lf 14832836821) (lf 119859250413626) (lf 2214797329)) (node (lf 12685025453) (lf 1884387) (lf 12685025453) (lf 12685025453))) (node (node (lf 1171471) (lf 4094124061) (lf 3506491) (lf 1171471)) (node (lf 32437673631771) (lf 6241787981) (lf 100065222246416) (lf 32437673631771)) (node (lf 30239724216359) (lf 5973401625) (lf 30239724216359) (lf 30239724216359)) (node (lf 96768768688270) (lf 1630362445917470794) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 1187857) (lf 1548449) (lf 3539279) (lf 1187857)) (node (lf 1286173) (lf 12322848423588720623686) (lf 1245208) (lf 1286173)) (node (lf 11879653543) (lf 1810525) (lf 11879653543) (lf 11879653543)) (node (lf 3959873587) (lf 7852417075) (lf 3959873587) (lf 3959873587))) (node (node (lf 1728691) (lf 127008023109831) (lf 3514795) (lf 1728691)) (node (lf 88521357615255) (lf 663629) (lf 128653464518686) (lf 88521357615255)) (node (lf 58827831861259) (lf 778271) (lf 58827831861259) (lf 58827831861259)) (node (lf 101717107957927) (lf 3293443) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 92919001391241) (lf 11584834534455804051498) (lf 3162411) (lf 92919001391241)) (node (lf 14429905047) (lf 1663051) (lf 3391869) (lf 14429905047)) (node (lf 10805829785) (lf 12617996333166656897094) (lf 119860592590926) (lf 10805829785)) (node (lf 1433647) (lf 1612345848116297766) (lf 1433647) (lf 1433647))) (node (node (lf 43433863553039) (lf 12685107357) (lf 3178821) (lf 43433863553039)) (node (lf 50031738740763) (lf 14027432139) (lf 119856431841296) (lf 50031738740763)) (node (lf 10847144907794660253702) (lf 119311441666201) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 3288719401) (lf 129207851638955) (lf 3288719401) (lf 3288719401))) (node (node (lf 7674638256168252850316) (lf 103366442483872) (lf 3424599) (lf 7674638256168252850316)) (node (lf 8117414157133615939732) (lf 113813078204559) (lf 102265050841116) (lf 8117414157133615939732)) (node (lf 12416589993) (lf 6241869853) (lf 12416589993) (lf 12416589993)) (node (lf 12550856883) (lf 958549) (lf 12550856883) (lf 12550856883))) (node (node (lf 1237015) (lf 1646665) (lf 3457383) (lf 1237015)) (node (lf 87971601793166) (lf 663569) (lf 113261375242286) (lf 87971601793166)) (node (lf 129204361732267) (lf 6376054863) (lf 129204361732267) (lf 129204361732267)) (node (lf 101167352135830) (lf 3449251) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 2885804043) (lf 103916399648939) (lf 3522863) (lf 2885804043)) (node (lf 119309428007049) (lf 129206509478091) (lf 3408255) (lf 119309428007049)) (node (lf 10805813393) (lf 118761685926086) (lf 119861129461846) (lf 10805813393)) (node (lf 11142112670088899674150) (lf 127558852821158) (lf 11142112670088899674150) (lf 11142112670088899674150))) (node (node (lf 81605370723237347941498886) (lf 4228341815) (lf 3211591) (lf 81605370723237347941498886)) (node (lf 120407194837147) (lf 14832771277) (lf 85772107743256) (lf 120407194837147)) (node (lf 127005875364007) (lf 12765570287955625000986) (lf 127005875364007) (lf 127005875364007)) (node (lf 11879702697) (lf 1941613) (lf 11879702697) (lf 11879702697))) (node (node (lf 1269909) (lf 1745101) (lf 3391835) (lf 1269909)) (node (lf 1302559) (lf 114363102445710) (lf 1277980) (lf 1302559)) (node (lf 15637749897) (lf 6241755165) (lf 15637749897) (lf 15637749897)) (node (lf 7852171285) (lf 208914457788476) (lf 7852171285) (lf 7852171285))) (node (node (lf 47832447000599) (lf 5973352521) (lf 3285391) (lf 47832447000599)) (node (lf 18144022470681) (lf 6107619411) (lf 113261912113206) (lf 18144022470681)) (node (lf 128654538801323) (lf 1585318752055656528) (lf 128654538801323) (lf 128654538801323)) (node (lf 31339772813337) (lf 3383707) (lf 31339772813337) (lf 31339772813337)))) (node (node (node (lf 95118293082253) (lf 102816283967642) (lf 3309881) (lf 95118293082253)) (node (lf 7969822186296669536392) (lf 128656686547147) (lf 3539327) (lf 7969822186296669536392)) (node (lf 1482921) (lf 118211594469526) (lf 1785946) (lf 1482921)) (node (lf 97318524510375) (lf 7047274537) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 113811198828687) (lf 4228309023) (lf 3342667) (lf 113811198828687)) (node (lf 12550660251) (lf 15906480269) (lf 102264782405656) (lf 12550660251)) (node (lf 3825541159) (lf 120960977617050) (lf 3825541159) (lf 3825541159)) (node (lf 797232803100295312) (lf 15906472108) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 1466519) (lf 12027736546106405347334) (lf 3408225) (lf 1466519)) (node (lf 86441664369572614550798358) (lf 5436465225) (lf 113260301500446) (lf 86441664369572614550798358)) (node (lf 58827831877675) (lf 121510666338508) (lf 58827831877675) (lf 58827831877675)) (node (lf 11437260579666835947558) (lf 3187075) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 10671562903) (lf 14564270279) (lf 3506545) (lf 10671562903)) (node (lf 2214846481) (lf 7852433491) (lf 128655075131446) (lf 2214846481)) (node (lf 11879686315) (lf 1585317652275527712) (lf 11879686315) (lf 11879686315)) (node (lf 12416639145) (lf 3359007) (lf 12416639145) (lf 12416639145))))) (node (node (node (node (lf 1543626759) (lf 1531963) (lf 3309861) (lf 1543626759)) (node (lf 118209782161559) (lf 15638143177) (lf 3187075) (lf 118209782161559)) (node (lf 88521357631641) (lf 16443449557) (lf 126456320278586) (lf 88521357631641)) (node (lf 15906250925) (lf 1917155) (lf 15906250925) (lf 15906250925))) (node (node (lf 17043571204107) (lf 4094074909) (lf 3522875) (lf 17043571204107)) (node (lf 50029859676187) (lf 7315529805) (lf 102264245534736) (lf 50029859676187)) (node (lf 30239724199943) (lf 5973286937) (lf 30239724199943) (lf 30239724199943)) (node (lf 96768768655502) (lf 1630362445917470762) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 97316510998665) (lf 1515697) (lf 3277139) (lf 97316510998665)) (node (lf 85837127663781805736280084) (lf 12322848423588720623630) (lf 86871887822876) (lf 85837127663781805736280084)) (node (lf 12416524455) (lf 6241869901) (lf 12416524455) (lf 12416524455)) (node (lf 102816619602099) (lf 203417436569650) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 10537345173) (lf 117661570236615) (lf 3539297) (lf 10537345173)) (node (lf 88521357615247) (lf 5436448785) (lf 1294366) (lf 88521357615247)) (node (lf 10994520702001000833034) (lf 6376087639) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 101717107859607) (lf 3326211) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 109962438312073) (lf 11584834534455804051482) (lf 3309867) (lf 109962438312073)) (node (lf 118209782210711) (lf 58829979639883) (lf 3416479) (lf 118209782210711)) (node (lf 10805829777) (lf 12617996333166656897046) (lf 126457662455886) (lf 10805829777)) (node (lf 26941189349415) (lf 1612345848116068390) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 25840603750411) (lf 12685058205) (lf 3195205) (lf 25840603750411)) (node (lf 10404224882845128286218) (lf 14832738507) (lf 126453501706256) (lf 10404224882845128286218)) (node (lf 100617059377319) (lf 119311240331416) (lf 100617059377319) (lf 100617059377319)) (node (lf 3288719377) (lf 129758144512202) (lf 3288719377) (lf 3288719377))) (node (node (lf 7674638256168252850312) (lf 178126521466952) (lf 3490135) (lf 7674638256168252850312)) (node (lf 8117414157133615939724) (lf 114363102478534) (lf 113260167282716) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 761941) (lf 15637815465) (lf 15637815465)) (node (lf 4094107701) (lf 958517) (lf 4094107701) (lf 4094107701))) (node (node (lf 17044108140551) (lf 5436416071) (lf 3359083) (lf 17044108140551)) (node (lf 87971601760398) (lf 114912858316945) (lf 119858445107246) (lf 87971601760398)) (node (lf 129205167038635) (lf 6376054815) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352037526) (lf 3482023) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 5033287691) (lf 103366643826858) (lf 3424567) (lf 5033287691)) (node (lf 6789122479188201341064) (lf 129207314784459) (lf 3441023) (lf 6789122479188201341064)) (node (lf 10805780625) (lf 118761685926038) (lf 1753174) (lf 10805780625)) (node (lf 11142112670088899674126) (lf 127558852591782) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 96217938927759) (lf 4228341807) (lf 3342663) (lf 96217938927759)) (node (lf 12550643867) (lf 15906513101) (lf 86871619387416) (lf 12550643867)) (node (lf 100067236446375) (lf 12765570287955624935450) (lf 100067236446375) (lf 100067236446375)) (node (lf 11879702673) (lf 893035) (lf 11879702673) (lf 11879702673))) (node (node (lf 1466517) (lf 14228750536) (lf 3490139) (lf 1466517)) (node (lf 18144022454287) (lf 113813011087502) (lf 95668115193886) (lf 18144022454287)) (node (lf 1400875) (lf 761885) (lf 1400875) (lf 1400875)) (node (lf 12685058227) (lf 778303) (lf 12685058227) (lf 12685058227))) (node (node (lf 30238650327047) (lf 7047094345) (lf 3375473) (lf 30238650327047)) (node (lf 2214846493) (lf 1522266157846528083) (lf 117659958689846) (lf 2214846493)) (node (lf 128655344107691) (lf 1585318752055656480) (lf 128655344107691) (lf 128655344107691)) (node (lf 1405154423310975000) (lf 3244303) (lf 1405154423310975000) (lf 1405154423310975000)))) (node (node (node (lf 112710479126669) (lf 1548349) (lf 3359035) (lf 112710479126669)) (node (lf 7969822190145161576584) (lf 128657491853515) (lf 83572547584016) (lf 7969822190145161576584)) (node (lf 1482925) (lf 1777753) (lf 128658296356966) (lf 1482925)) (node (lf 97318524510351) (lf 15638003880) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 113260302041231) (lf 4228243487) (lf 3359055) (lf 113260302041231)) (node (lf 14698143899) (lf 1695823) (lf 113259898847256) (lf 14698143899)) (node (lf 3825606697) (lf 120960977551514) (lf 3825606697) (lf 3825606697)) (node (lf 1466419) (lf 7047094321) (lf 1466419) (lf 1466419))) (node (node (lf 1728663) (lf 12027736550504451858438) (lf 3440993) (lf 1728663)) (node (lf 86441664369572614550798350) (lf 663631) (lf 117658348077086) (lf 86441664369572614550798350)) (node (lf 32438747488267) (lf 778331) (lf 32438747488267) (lf 32438747488267)) (node (lf 11437260579666835947542) (lf 3195139) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 12282175639) (lf 15638012103) (lf 3391859) (lf 12282175639)) (node (lf 18143888220177) (lf 7852433429) (lf 1490998) (lf 18143888220177)) (node (lf 12684992683) (lf 1859683) (lf 12684992683) (lf 12684992683)) (node (lf 12416639129) (lf 3473695) (lf 12416639129) (lf 12416639129))))) (node (node (node (node (lf 2617368583) (lf 33539064422427) (lf 3326245) (lf 2617368583)) (node (lf 12282224791) (lf 14564270217) (lf 3219847) (lf 12282224791)) (node (lf 10805829789) (lf 1761367) (lf 1523770) (lf 10805829789)) (node (lf 15906349229) (lf 1892455) (lf 15906349229) (lf 15906349229))) (node (node (lf 25840603766799) (lf 12685107381) (lf 3350935) (lf 25840603766799)) (node (lf 50031738724379) (lf 5436448781) (lf 113259361976336) (lf 50031738724379)) (node (lf 56628540203047) (lf 12691760790363645214744) (lf 56628540203047) (lf 56628540203047)) (node (lf 96218677297294) (lf 1630362445917274154) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 6493974569610265067656) (lf 1515681) (lf 3342675) (lf 6493974569610265067656)) (node (lf 85837127663781805736280076) (lf 12322848423588720590862) (lf 95667980976156) (lf 85837127663781805736280076)) (node (lf 11342766217) (lf 761947) (lf 11342766217) (lf 11342766217)) (node (lf 12282405043) (lf 203417436438578) (lf 12282405043) (lf 12282405043))) (node (node (lf 12147990677) (lf 126457663258823) (lf 3342691) (lf 12147990677)) (node (lf 88521357582479) (lf 663625) (lf 100067235512366) (lf 88521357582479)) (node (lf 10994736874783114616842) (lf 6376087631) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 828762948696850582) (lf 3350935) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 1006739467) (lf 11584834534455803985946) (lf 3457327) (lf 1006739467)) (node (lf 1253401) (lf 12175328513094859710474) (lf 3359103) (lf 1253401)) (node (lf 88521223381137) (lf 12617996333166656798742) (lf 128656685744206) (lf 88521223381137)) (node (lf 26941189349391) (lf 1612345298024710182) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 25840603750407) (lf 12684992669) (lf 3293509) (lf 25840603750407)) (node (lf 10671595675) (lf 15906480331) (lf 128652524994576) (lf 10671595675)) (node (lf 127005338443943) (lf 1794139) (lf 127005338443943) (lf 127005338443943)) (node (lf 3288702993) (lf 129758144512170) (lf 3288702993) (lf 3288702993))) (node (node (lf 7674638256168252833928) (lf 1679561) (lf 3211609) (lf 7674638256168252833928)) (node (lf 8117414155484147122316) (lf 936862535504150670) (lf 117658213859356) (lf 8117414155484147122316)) (node (lf 12416524425) (lf 6241820701) (lf 12416524425) (lf 12416524425)) (node (lf 7852204085) (lf 2007252) (lf 7852204085) (lf 7852204085))) (node (node (lf 30238650343447) (lf 5973286983) (lf 3391851) (lf 30238650343447)) (node (lf 87421510402190) (lf 114912858284177) (lf 1425454) (lf 87421510402190)) (node (lf 129205167055019) (lf 6375989279) (lf 129205167055019) (lf 129205167055019)) (node (lf 100617260679318) (lf 3514795) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 2885902347) (lf 103366643826842) (lf 3506487) (lf 2885902347)) (node (lf 7969714099905612644488) (lf 129207314800843) (lf 3473791) (lf 7969714099905612644488)) (node (lf 160532187676712) (lf 972895731106496662) (lf 126458467762266) (lf 160532187676712)) (node (lf 11142112670088899641358) (lf 127008761233574) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 113810124972175) (lf 4228341791) (lf 3162443) (lf 113810124972175)) (node (lf 14698127515) (lf 15906611405) (lf 95667712540696) (lf 14698127515)) (node (lf 126455515512999) (lf 12765570287405265141786) (lf 126455515512999) (lf 126455515512999)) (node (lf 11879686289) (lf 7315742765) (lf 11879686289) (lf 11879686289))) (node (node (lf 1728661) (lf 1630279) (lf 3318163) (lf 1728661)) (node (lf 18144022421519) (lf 1712209) (lf 100066161770526) (lf 18144022421519)) (node (lf 32438747504683) (lf 121510733455517) (lf 32438747504683) (lf 32438747504683)) (node (lf 9002857885867424759956) (lf 25636356158) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 47830836371463) (lf 7047159881) (lf 3457393) (lf 47830836371463)) (node (lf 18144022437905) (lf 14698602707) (lf 119858981978166) (lf 18144022437905)) (node (lf 4094009387) (lf 1585318752055590944) (lf 4094009387) (lf 4094009387)) (node (lf 12416639157) (lf 3244315) (lf 12416639157) (lf 12416639157)))) (node (node (node (lf 112161729937549) (lf 4094124085) (lf 3440955) (lf 112161729937549)) (node (lf 7969822190145161560200) (lf 5436448843) (lf 85771570872336) (lf 7969822190145161560200)) (node (lf 12081004712) (lf 5973401685) (lf 1884262) (lf 12081004712)) (node (lf 96218744414351) (lf 1925227) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 113261375783055) (lf 1548473) (lf 3457359) (lf 113261375783055)) (node (lf 120409073901723) (lf 44535523139599) (lf 117657945423896) (lf 120409073901723)) (node (lf 7046832169) (lf 990912328639266970) (lf 7046832169) (lf 7046832169)) (node (lf 32439284441139) (lf 202317388120144) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 1466523) (lf 127007486189767) (lf 3473761) (lf 1466523)) (node (lf 86441664369572614550765582) (lf 5436465169) (lf 119857371365406) (lf 86441664369572614550765582)) (node (lf 58827831894059) (lf 778327) (lf 58827831894059) (lf 58827831894059)) (node (lf 11437260579666835849238) (lf 3227907) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 14429659287) (lf 13490512009) (lf 3424627) (lf 14429659287)) (node (lf 2214830105) (lf 14564368595) (lf 113262180548666) (lf 2214830105)) (node (lf 11611234445) (lf 7181492323) (lf 11611234445) (lf 11611234445)) (node (lf 101717107875993) (lf 3490079) (lf 101717107875993) (lf 101717107875993))))) (node (node (node (node (lf 4764852231) (lf 32439015923739) (lf 3309863) (lf 4764852231)) (node (lf 14429708439) (lf 15638012041) (lf 3375485) (lf 14429708439)) (node (lf 88521357598865) (lf 48934106587159) (lf 117661569302606) (lf 88521357598865)) (node (lf 15906218125) (lf 1612345848116297798) (lf 15906218125) (lf 15906218125))) (node (node (lf 43432789811215) (lf 12685107373) (lf 3547567) (lf 43432789811215)) (node (lf 32437673615371) (lf 7315628109) (lf 117657408552976) (lf 32437673615371)) (node (lf 56628540137479) (lf 119311441764505) (lf 56628540137479) (lf 56628540137479)) (node (lf 1450033) (lf 1630361895557480490) (lf 1450033) (lf 1450033))) (node (node (lf 7674638247921714299016) (lf 1450145) (lf 3359063) (lf 7674638247921714299016)) (node (lf 6936696433977169445004) (lf 12322848423038629232654) (lf 100066027552796) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 6241869853) (lf 15637749927) (lf 15637749927)) (node (lf 12550840499) (lf 203416228479026) (lf 12550840499) (lf 12550840499))) (node (node (lf 99516339658901) (lf 126458200129735) (lf 3424615) (lf 99516339658901)) (node (lf 87971601793174) (lf 5436416017) (lf 102266258800686) (lf 87971601793174)) (node (lf 102816082665643) (lf 6376087583) (lf 102816082665643) (lf 102816082665643)) (node (lf 101167352135846) (lf 3416479) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 1812062219) (lf 11584834533905444192282) (lf 3506479) (lf 1812062219)) (node (lf 48932092911641) (lf 12175328519691929477130) (lf 3383707) (lf 48932092911641)) (node (lf 10805813401) (lf 12617996332616565440534) (lf 1687630) (lf 10805813401)) (node (lf 25841409253391) (lf 127558852821190) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 43433863667727) (lf 851282596235411612) (lf 3342661) (lf 43433863667727)) (node (lf 102815008792731) (lf 13758980237) (lf 1179664) (lf 102815008792731)) (node (lf 127005875314855) (lf 12765570287955625001034) (lf 127005875314855) (lf 127005875314855)) (node (lf 11879702701) (lf 129207784521898) (lf 11879702701) (lf 11879702701))) (node (node (lf 1237141) (lf 1745097) (lf 3359067) (lf 1237141)) (node (lf 8117414157133615890572) (lf 114363102478478) (lf 119857237147676) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 761933) (lf 15637881001) (lf 15637881001)) (node (lf 7852236853) (lf 208914994659388) (lf 7852236853) (lf 7852236853))) (node (node (lf 47830836387863) (lf 7047028807) (lf 3457387) (lf 47830836387863)) (node (lf 1318945) (lf 1728595) (lf 102266795671606) (lf 1318945)) (node (lf 102266259734699) (lf 6241853473) (lf 102266259734699) (lf 102266259734699)) (node (lf 1515577) (lf 3547567) (lf 1515577) (lf 1515577)))) (node (node (node (lf 5033385995) (lf 103366643761306) (lf 3522871) (lf 5033385995)) (node (lf 7969822190145161576596) (lf 119860593524939) (lf 3506559) (lf 7969822190145161576596)) (node (lf 1417385) (lf 118761685827734) (lf 128657491050586) (lf 1417385)) (node (lf 11142112669538808283150) (lf 1908841) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 113811198713999) (lf 4228309039) (lf 3244363) (lf 113811198713999)) (node (lf 120409073885339) (lf 14832738445) (lf 100065759117336) (lf 120409073885339)) (node (lf 126456052383911) (lf 120960977617098) (lf 126456052383911) (lf 126456052383911)) (node (lf 11879653521) (lf 130307900154029) (lf 11879653521) (lf 11879653521))) (node (node (lf 1269911) (lf 56630687948871) (lf 3375457) (lf 1269911)) (node (lf 17044242358287) (lf 5436465229) (lf 102265185058846) (lf 17044242358287)) (node (lf 58827026571307) (lf 121510733389981) (lf 58827026571307) (lf 58827026571307)) (node (lf 1499191) (lf 3162371) (lf 1499191) (lf 1499191))) (node (node (lf 47832447049751) (lf 14027399367) (lf 3482023) (lf 47832447049751)) (node (lf 2214846489) (lf 6241820755) (lf 126456051843126) (lf 2214846489)) (node (lf 7315234829) (lf 1585318751787155488) (lf 7315234829) (lf 7315234829)) (node (lf 101717107974297) (lf 3490077) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 112161730035853) (lf 4094124077) (lf 3473723) (lf 112161730035853)) (node (lf 1269787) (lf 6241755211) (lf 86871082516496) (lf 1269787)) (node (lf 1368103) (lf 5973401673) (lf 1917034) (lf 1368103)) (node (lf 96768768688294) (lf 59930564976683) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 113261375897743) (lf 1548465) (lf 3490127) (lf 113261375897743)) (node (lf 14698373275) (lf 43435743043599) (lf 119856968712216) (lf 14698373275)) (node (lf 7046897705) (lf 120410617757850) (lf 7046897705) (lf 7046897705)) (node (lf 3691421747) (lf 202317387923504) (lf 3691421747) (lf 3691421747))) (node (node (lf 1728667) (lf 127008023060679) (lf 3490145) (lf 1728667)) (node (lf 86441664369572064459407374) (lf 5436465169) (lf 126454441230366) (lf 86441664369572064459407374)) (node (lf 58827026554891) (lf 778319) (lf 58827026554891) (lf 58827026554891)) (node (lf 11437260579116744491030) (lf 3260675) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 100615985504407) (lf 14564335817) (lf 3252619) (lf 100615985504407)) (node (lf 2214830097) (lf 14832804051) (lf 117660227125306) (lf 2214830097)) (node (lf 15906218155) (lf 194620672491619) (lf 15906218155) (lf 15906218155)) (node (lf 12416622745) (lf 3522847) (lf 12416622745) (lf 12416622745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148616d835f0581 0xb3a291c27f04a5 0x64a292c2d304ee 0x123c1fc4527804a) (w 0xbae17582ce87f3 0x94a294c27f0655 0x2a428143298652 0xfe422b45038a2a)) (q (w 0x12341ea452b81ba 0x123c22b452d87e2 0x115c247848c8a5f 0xddc299c3d50a63) (w 0x106e247841a8a6b 0x11a229bc2e9093d 0x14e61c6846987d6 0xe6a29dc295066d))) (q (q (w 0xaa4291453d828e 0x123424784728a7f 0x150e1f783fe8a83 0x6422a2c16d0349) (w 0x125c1ea4547824a 0xf541f784988a93 0x95416843ff87fe 0x3ac02b80e88a97)) (q (w 0x153e03481e88a9b 0x1546174810106ed 0x36a2a9c0bb0671 0x5740c945558152) (w 0x156612280ea8aaf 0x116229fc2fd0a7d 0x3a22adc4890916 0x118422f455d8072)))) (q (q (q (w 0x10f623b843c8abf 0x103c21fc461087d 0xfa4209440f858a 0x104e11884d687d3) (w 0x115c227c48f089d 0x2cc05a85008ac3 0x92c1f2842e8ac7 0x124c1ea4565880a)) (q (w 0xc9e19383288927 0x39a194c3eb0819 0x15a6084856780f2 0x11222b5c35b0a31) (w 0x123c22344498902 0x103423b8494888f 0x15b60ca840d87aa 0x7b2208c3ef0821))) (q (q (w 0x7040ef456f8262 0x15ce22384568ae3 0xff2244c48b0911 0x8c42b843ed87da) (w 0x15c601c81a087fb 0x10122bac4290495 0xf121f2c11507ca 0x159a1f3c3e708f6)) (q (w 0x14cc1ba44058172 0x15de11c84e288f7 0xb122bcc2f50625 0xfc622b83f10876) (w 0xde22bdc03901d9 0x914073455b8ab6 0x15fe04380e68afb 0x10ea2c0c0bb01cd))))) (q (q (q (q (w 0x160e22b843b891e 0x139a228c48b08a1 0x135a273c4d3046a 0x139e273823b0466) (w 0x125a2c2c37d09c1 0xffc06e449788c2 0x161e0e481e887ff 0xfac23a458980f6)) (q (w 0x11ae247846a87d7 0x11d6110815d0419 0xa6a23ec48108f9 0xaac14c42a98552) (w 0x145214cc339067e 0xb42247c4f5024a 0x120c1eb458b85aa 0x45400084010b1b))) (q (q (w 0x57e0ab815f0b1f 0x13f426b80350945 0x164e0ae81968b23 0xf5e1ec83d70001) (w 0x76a0b9c17902e5 0x57427643d98382 0xd7c28445958a0a 0xfbc211459786b6)) (q (w 0x108e03480ec87df 0xb4a2ccc1250719 0x54c0d2459b852a 0xbd419f459d823e) (w 0x16c073459f817e 0x168e05f83388b43 0x682237c47708dd 0x6820c0c17b0302)))) (q (q (q (w 0x122c23644778282 0x122e1f7820888db 0x2ec05c835b0a01 0x169e1ad85148b4b) (w 0x146221ac4830869 0xa5419f45a98176 0x16b61d983d08b57 0x9922a9c05b0aa5)) (q (w 0x99618c831304f2 0x7a2233c48108cd 0xb4a240c1350286 0xe416745af84c2) (w 0xaae15583388b63 0xc5a2d9c0bb01d9 0x11bc1d2453f8a7e 0x16de01c82d28b6b))) (q (q (w 0x10a2240c48103d9 0x10a612580010b1a 0xdda2b2c5650229 0x118423c458d85d2) (w 0x16e614a82ca88f3 0x7a2155c2ab067d 0x14cc1b941c5838a 0x16f622884908b77)) (q (w 0xd142dfc3d5065e 0x2f410a45c186b6 0xb0c2c183708b87 0xecc1d045c585b6) (w 0x171e13e800a8743 0x15cc1bb45c9829a 0x28406c4573861a 0x98418c45cb846a)))))) (q (q (q (q (q (w 0x173e1a283328b9b 0xf5223bc4770349 0x15841b944918922 0x41c07545618662) (w 0x117e23c845e8ba3 0xef223cc0b101d1 0x125c22545d385b6 0x16ea24bc30d07aa)) (q (w 0xd142dd45d586a6 0x10be217824a8baf 0xdc2272c23909c9 0x112a246c48d0a5e) (w 0x8e424b444b88c2 0xfbc24c449780ee 0x83e1ea820f0a5f 0x126420bc427082d))) (q (q (w 0x82a213c3d503b6 0x105c0ef45d98442 0x177603b80d88bb7 0xc2a2a0c54107a9) (w 0xe5222dc45b0892 0x92a29ec38f0a7a 0xd9c1ea442d885a 0x123624683d48bbf)) (q (w 0x1786161858306e9 0x114a2f1c3f106ed 0x14bc1ea445388c2 0x76e03b81da8a5f) (w 0x134a297c52f0415 0x14c41ba44d389ca 0xcc2272c3450bbe 0x852298c3d50b7a)))) (q (q (q (w 0x16407345bd8452 0x179612b82c08bbf 0xc42290c2570a41 0xd6c2e7431184c2) (w 0x177611c85dc8b9f 0x175a2b9c35d0ae5 0xd6c2b045d786b6 0x13961b084e48ac3)) (q (w 0x21f0c3e10001 0xf6c00043e387c6 0xf761ee800087b7 0x452000c3df0001) (w 0x100c08a43df8802 0x92e215824a822b 0xf52200c49907a9 0x11841fb43d5892a))) (q (q (w 0x100e241840887ef 0x92a1edc48507b5 0x11fc1ee424b890a 0x6238800087bb) (w 0x10b21f0c45507c1 0x10941f1440988aa 0x10961b585dc87c7 0x1712215c23308e9)) (q (w 0xdac24b442d86be 0x118614585e488ab 0x1202238c0a50bb1 0x5ec0b8447580b6) (w 0x17c0b8c219042a 0x11fe2a083be82f7 0x11fa241c0a30849 0xbbc19c447f8766))))) (q (q (q (q (w 0x362242c30b013e 0xcc224ac54907da 0xf061e784710782 0xebc24bc17f0771) (w 0x6ec2a744998756 0xc34010854a8a9f 0xef62a083bc8a97 0x9661f1843304b1)) (q (w 0xc4a2a0c2950931 0x2941e045c585de 0xd2419843c18692 0x18423a45d98146) (w 0x10c6218825a88eb 0x12322dfc28b0b7d 0xa24161448d85b6 0xe5413d83908bbb))) (q (q (w 0x116e22d837284f7 0x7a22f2c05f0675 0x95c18445e780ba 0x5ee030817a8613) (w 0x17a6113816b042d 0x2722e2c0690b89 0xdd2027c09b009e 0xd54129409b86a6)) (q (w 0xad424b435586ae 0x5ba15ac3ab075e 0xd5e1d583af076e 0xede18082b10a45) (w 0x85a24bc5e5066d 0x58a291c21300ba 0xc220b1c3df0806 0x1b406c430985e2)))) (q (q (q (w 0xac615882528807 0x125a1e0c2210781 0xd40744497856a 0x17b617e853a8bd7) (w 0x125a0bfc17f02dd 0x6fc1e145ef852a 0x16c18b41bf8796 0x17b21e5c31104c2)) (q (w 0x179429d45ed8602 0xa0c29e453b852a 0x14f603b80dc8507 0xbaa2f2c05d0671) (w 0x16c18842918522 0x17c02b85cc85d7 0xa0e141838e8623 0x39a2f8c2f10615))) (q (q (w 0xfbc10645f3810a 0x17de01a80ea8beb 0x159a157c2af0039 0x1582081c103015a) (w 0xb2419f45f985e2 0xdc2164c2f50632 0x5b410c43f187e2 0x17f60d981a28bf7)) (q (w 0xf8a2ffc22107a1 0x74c10c4601814e 0x2dc10b4603842e 0x181e0b682168c0b) (w 0x182623b81370349 0x5ce0d181730349 0xa5a0d2c12d0721 0xa5e1d783ad055a))))))) (q (q (q (q (q (q (w 0x472305c5830585 0x33a306c22d0456 0x67a028c0cb00a2 0x89408e40cb825a) (w 0x29421540cf844e 0x7fc100811c8857 0x28c1b380da8c1f 0x184e07f84c28c23)) (q (w 0x185612983010671 0x156e174855b0b59 0x64a30bc36109c5 0x21c2d946198822) (w 0xcec17f82b08b67 0xb42158c277067e 0xbfe2db82a98552 0xb42128c2510655))) (q (q (w 0x16cc30b453f8a7e 0x21c2c045b78b2e 0xaac13c86148c37 0x21c17a83190626) (w 0x165c05d86168c3b 0x185615586148c3f 0xd7c283861d0c2d 0x187630f859706ba)) (q (w 0x144a30fc13103d5 0x187401c85b306ba 0x16a407646218c2e 0xd6c30b861d0072) (w 0xd6c3108511010e 0x4ca30ec61706ba 0x4ce1c78395028e 0xeaa1c7c1c103b1)))) (q (q (q (w 0x144a0bfc3af02fe 0x188630b835d010e 0x15aa311c2610729 0x188631086170b02) (w 0xac616982b1059d 0x1592167c2610265 0xa940bb8273027e 0xf3c1e881d105f6)) (q (w 0x30c062837903b2 0x157c1f484870716 0x107420d846907ee 0x704105841f0842) (w 0x3bc1e983530442 0x13ac0928621013e 0x133c27a861d06b6 0xc4c12a831b06b6))) (q (q (w 0x17c2d384810632 0xc442d280ad00ba 0x185c070861d0176 0x21c07640e18c42) (w 0x38630b80e1027f 0x17320bbc4110321 0x74613085af0a7e 0x992070c0e10b6d)) (q (w 0x188430b80e505ea 0xcea0ecc59701c2 0x6141dc4273856a 0xc4c12f861486f3) (w 0x165c07182f50632 0x185c07080e503b2 0x38c16441d98c42 0x3840ec862101ca))))) (q (q (q (q (w 0xd74289856b0c2e 0x2ec02d80ec81c3 0x39602c821881c7 0x79a0ecc3570a81) (w 0xd5e0f5825f80b2 0x8c40de821d0411 0xeb415683ae837b 0xa4017849e855b)) (q (w 0x136401284a48717 0x95c162438b8716 0x8ec11b84d4883b 0x14fe01783fe883f) (w 0x159616d860b06ed 0x85a2b5c2db0585 0xde615683ad06f2 0x102a245c48b0801))) (q (q (w 0x104c26a440b87c2 0x159e05d85668827 0x165e11c823509dd 0x141220fc41f09a5) (w 0x134e27d8231080a 0x148a209c5970825 0x107c209811d02ce 0x80411e824509a6)) (q (w 0x3b2209c1fb03fe 0x134e03c841f8172 0x3ac2cbc0390269 0xb7414585e08b4b) (w 0x9ec13145a787a6 0x7b402e85f284c7 0x5240a1819e8b5f 0x16de1a385a68293)))) (q (q (q (w 0xf22acc08b0ab1 0x165a2f0c2650262 0xb6c16245978b9a 0xdcc22b843b0c17) (w 0x14042c88615868e 0x164601083d30992 0x13ac262861509d1 0x841e985910466)) (q (w 0x131407e84b489d3 0x12e407e84c8896b 0xc6c27484b50466 0x2ec05680d10082) (w 0x178420982550626 0x50c2cb82650262 0xc6402e81ed0ab2 0x15f2020c08b00be))) (q (q (w 0x178a020c0410116 0x13ea0a1c3d305ba 0x141402081ed8462 0xb0614582c08083) (w 0x15fa25ac0ad0afd 0x10412284c58172 0x39607280e68083 0x133a274c3450ac1)) (q (w 0x13ea275c34506a6 0xdf427b4559846e 0x116e1e9845a8ac3 0x13ea2bec55909d9) (w 0x4722bfc4e30472 0x66c0d781b10c06 0x164607f85b68337 0x165e2bf84050981)))))) (q (q (q (q (q (w 0x50a2dbc5df0429 0xadc00e45df84ae 0xa5a15bc0c70192 0x5b41d7429782da) (w 0x178e05c80e88bc3 0x16da2d0c5a10531 0x169c28f46158172 0xc8421645a78202)) (q (w 0x169c25684a70516 0x10b627580210a1e 0x144407d83210ab5 0x10b426785170952) (w 0xcc262859709d6 0x168430a82290436 0x15f42f1803902da 0x39605c80e50172))) (q (q (w 0x2fc19f80610429 0x396072857e81f7 0xdd2216c3b309c1 0x10fc16144a785b6) (w 0x12b61b2828b0a92 0xef228bc28b0665 0x44400f43bd8766 0x93413e804b008e)) (q (w 0xdf429c83d4803f 0x9f62098096808f 0x16ba29cc3210981 0x14e4289455b810a) (w 0x12ec19085068a73 0x15f602085388a0f 0x22c189806103d1 0xc6c2be85978a72)))) (q (q (q (w 0x15f60f6823509c6 0x7a4084805304f9 0x104c18d84fb00fe 0x26a03fc2310afa) (w 0x43c24f84c305d2 0x138a04dc0ef0226 0x68a03fc23500fe 0x14920a3c14b028e)) (q (w 0x100a118c24d0536 0xce427540f181e2 0xd8c2f8427d8682 0xd8e1b284608537) (w 0x1552201c3670bb1 0xd94184436786ce 0xdae1b5853c8613 0xd9a230c0bb0b41))) (q (q (w 0x8e41b54367846a 0x14961af856a86d7 0x1592253c35f094d 0xd7c246453d86be) (w 0x12361b285be86bf 0x26a17fc03905fd 0xfcc018409b8212 0x2b415b403187ba)) (q (w 0x108a032c22b00ca 0x50e0a185730042 0xe22115c3410671 0xa5415842b786fa) (w 0x127416e84ca8713 0x7e40fa811c87e7 0x155604281c48847 0x1040f4806104c9))))) (q (q (q (q (w 0x15ae0b483828acb 0x99a2b9c0ad0be5 0x1042f3457d8462 0xe4413d839a8b43) (w 0x15ae2b584228b4f 0x7ac2d7c1f90b4e 0x79a2dfc19f03da 0x67c2df80590b5e)) (q (w 0x8d427145af83da 0x10ec22b85508b7f 0x12bc16f8257058a 0x1304287851d0a26) (w 0x104c010807f07a6 0x16fc01980390082 0x7b41ab81a30b5e 0x144c2ef84ae8b5f))) (q (q (w 0x179c2f945d98a1e 0x7b42df85df810a 0x130407e85d88bcf 0x84019851d09a2) (w 0x169407380eb015a 0x179c20981e30082 0x16bc098812b00fe 0x12ba020c5bf03da)) (q (w 0x10408581e385d2 0x47421185548827 0x99c118842382d2 0x3b42d080bb0256) (w 0x4c401c81a1010a 0xbfa118c1ed0b5e 0x3b405d82310846 0x4ac01c81a1010a)))) (q (q (q (w 0x1592118c1ed0b5e 0x16a40a142ff810a 0x143c25782570612 0x115c223810b0a3a) (w 0x7b4098823106ee 0x104077807f0b5e 0xbfc289841307a6 0x8c40f685af0262)) (q (w 0xd5a020c23509c6 0x104276407f825e 0x91c2ef40418466 0x7b410184e70486) (w 0x111c14d412f8082 0x7d40e2414388ae 0x4bc0d881af023a 0xee2020c1ed0082))) (q (q (w 0xe52097c3ad055a 0x214020423184c6 0x148a020c1ed0b7e 0x15c10a41ed82da) (w 0x70e0e1811c8467 0xf320b1c17502c5 0xba41ba42358606 0x89e113852284c7)) (q (w 0x60e09781830759 0x7a2156c1ab093d 0xbbc11542ff8112 0x32e0d880ca8457) (w 0x494278430382da 0xdf428a43098a16 0x47c0a9819e879b 0x1dc03684bc87a7)))))))) (q (q (q (q (q (q (q (w 0x13bc0ae84f88827 0x3fc07e849a8847 0xe3e020838e888f 0x104c25b806f09e5) (w 0x5de0bb84008827 0x12de253802f0a55 0x92225ec04107a9 0x10429744e783de)) (q (w 0xae615c83b889e7 0xee609c81cd0229 0x324063801b06b1 0x14ae11d84e28037) (w 0x78610981e1033d 0x14be03080590625 0x148a204c34b0811 0x5b41d6812f030a))) (q (q (w 0xd3c1a5842e8aab 0xd3e1a784088697 0x169a204c0e10a59 0x187a0a3c391028e) (w 0x3a212fc13104be 0x86c12445658066 0x169623783a28b43 0xd2a2d7c34506e9)) (q (w 0x90429145bf87c6 0x2bc08285b68bb3 0x29c1eb40af8452 0xecc2d284bc8b6f) (w 0x179e2fa8400897b 0xe7e1e8839f0665 0xf5a2d7c2e90b5d 0x9c421443d780e6)))) (q (q (q (w 0xa9400682fb0006 0x3641b98375079e 0x121c06280c301b6 0x106c1fb83ed0abe) (w 0x2841a9820b0842 0x361b080410442 0x13ca061c2e9077d 0x35c0ef40c58382)) (q (w 0x16dc1ef42a5832e 0xa9410f81230242 0x10441078209037a 0x10420083ef082e) (w 0x1040ae848a837b 0xb401583e085f7 0x106e20984da87ef 0x92e125844d0649))) (q (q (w 0x12f2192c15d0411 0xdf41e3442186fa 0x122e2a78494889b 0xdf4248846d074d) (w 0x136e0958356874f 0x14b2279c02f06cd 0x1a40f5454f8082 0x17c60cb80dd023e)) (q (w 0x14622fac2810129 0x11c28f4615868a 0x68c276461784ae 0x187e12a82cc8c3b) (w 0x16621e7c345079d 0xbc4201459984ae 0xba416d84a48807 0x1886174847a894b))))) (q (q (q (q (w 0xc1420980710965 0x18962eb8508860b 0xc1e22983070661 0x1252313c1250ad9) (w 0xc1e2dd8549060e 0x174a30bc6170a39 0x12a222fc4a708be 0xd3421745d3868a)) (q (w 0x2a4183434d86a2 0x144403b84f4860f 0x14461f6861086a3 0x11ec228829d0665) (w 0xc1a14ec3430922 0x147a183c519068a 0x18041a543438b2a 0x5e00b828c8b2b))) (q (q (w 0x2aa206c40d032d 0x25a055c3dd07ea 0xecc28643f580a6 0x70417883c68c23) (w 0xcf61a0833c8c53 0xada30bc6170a1d 0x3e424e42b7824a 0x10ac28c462b81e6)) (q (w 0x10ae282851f09a2 0x184e3158613093d 0x13f627e802f09ad 0x14d2315c0f30b95) (w 0x2a4282462d85b6 0x12941ba462f8a32 0x12c4080849c8c63 0xd4c2684447888e)))) (q (q (q (w 0x18d61a984ca8c67 0x143a31bc3450c61 0x18ee1ba863985b6 0x18f607c81010965) (w 0x18f424f80f70935 0x12ec07e84ca8c7b 0xb42df44cb86be 0x18fe1ff82e50056)) (q (w 0x190622b852b0a59 0x190e08881b50491 0x124c24a84490909 0x11242a5448580de) (w 0x14d416a849307fe 0x16ec1a084848a97 0x1892242c32101ee 0x1bc07b853f0642))) (q (q (w 0x191629584848c4b 0x14ac322854b0c49 0x152e037832101ee 0x1462312c07f0701) (w 0x8b432146378c6e 0x14642d784ae8c87 0x191e14183168c8b 0x2c2e48285062d)) (q (w 0x141400684d0850b 0xddc17485d2801b 0x18d22e4c53306e6 0xbc29e45d385b6) (w 0x191e13086468a7b 0x19041b9863f06ed 0xa0c175463f8a56 0xa540ec428384c2)))))) (q (q (q (q (q (w 0x147c1a1842083b3 0x144a175c5050a3a 0x19062a584218112 0x10cc1aa826904b5) (w 0x284300833b09a2 0xb140358519013e 0x10ec06e84f301b6 0xa2423184570a86)) (q (w 0xbc16d853d06ee 0x2a4274425b81ee 0xbf429485b90a32 0x173413082ef062e) (w 0x3dc046825b0a1e 0x1ac2ca425b870a 0x115c06e80db0c76 0xb14220843b0a86))) (q (q (w 0x984287802f05b6 0xc6c191831704aa 0x96e07b850504b6 0xdcc1bb82e50b7d) (w 0xa1402542698a66 0x144a142c2450486 0x19042a5852b04b6 0x32411f804a84b7)) (q (w 0xc6413e85c70222 0x7a4030805d00a6 0xd0416a84a5050a 0x36a142c37306ee) (w 0x10442a18197002a 0xac01f828508c6 0x23431f806b04d2 0x14ac289864101ee)))) (q (q (q (w 0x169c08f81890a96 0x65a035c25b0706 0xbc16d8255081e 0xc6c28783170686) (w 0x169c08f864700d6 0x144c0c4825b0706 0x1ae320854b0a56 0x32212dc62d0a1d)) (q (w 0x17402981eb047a 0x13ac0888481026a 0x6242dd83410b92 0x11d42f2848084d3) (w 0x3dc2dd834104d2 0x62403586410a56 0xa1623a831284d3 0x190403582690636))) (q (q (w 0x1ae2a581890a26 0xbac0b7c16f025d 0x45c0fc862500fe 0x852035c18900d6) (w 0x36c04f82698392 0xb6c1bb84630a86 0x161c11e850f005e 0x1ac29585130112)) (q (w 0x148a172c0f70a96 0x14a411e82cb0752 0xc5c1c182fd0b0e 0x144c13086470b9a) (w 0x152c04682e50842 0x72424042e580d6 0x62417285130112 0x922172c06b0a96))))) (q (q (q (q (w 0xcea17ec2290222 0x14642b1843d0bba 0xd041a2863307f6 0xbc10184b701ba) (w 0xbd428c420385b6 0x10ec22b863b068a 0xc4c18b8255058a 0xbc16d820300d2)) (q (w 0x23429585390a1e 0xb9418d806b01ee 0x1084130831680d7 0xc6c046806b0a72) (w 0xa12035c54b05ca 0x62403585390112 0x1ae172831b011a 0xc4c18c82790655))) (q (q (w 0xa1608880c88407 0x922035c06b09c5 0x8b408e42e5845e 0x71603d81c48647) (w 0x3cc268432b823a 0x3e401285f08677 0xfee03584c08687 0x47c25780250ad9)) (q (w 0x183412481a706ae 0x190c195440f821e 0x12ba03fc07f081e 0xcae30986330c42) (w 0x134400680a10915 0x1fc26880f30a0a 0x60a03fc52b07f6 0x183412481b902f2)))) (q (q (q (w 0x6e6295832a82f3 0x4bc25781530685 0x6e40878179022e 0x152420083ed0822) (w 0xfec29581890702 0x3cc006417980fe 0x6dc172400d89a2 0xd5a0dcc119022e)) (q (w 0x190c0b742e5826a 0x6e4172416f8702 0x6241fd811302de 0xbaa0b7c17900fe) (w 0x138c03f816f0312 0x1fc0fd84c080ff 0xfec0fd858900d6 0x1fe149849680d7))) (q (q (w 0x5be114810f0491 0xfca061c0c3095d 0xba424e417986a6 0x12e419084fe8373) (w 0x12c419084cc8527 0xbae020850485cb 0x14d4195c3530371 0x4142b943438b76)) (q (w 0xc6c2cb43f380d6 0xfcc223806b0686 0x42c2b943f385d6 0x103e26585ba87f7) (w 0xfcc035810b0bbd 0xfcc08485de87e7 0xc4401e43f380d6 0x4d609a855a8843))))))) (q (q (q (q (q (q (w 0x11402482810015 0x11612283f28017 0x22c073842101d5 0x111c17583428093) (w 0x62402485390ae6 0x1141f981fb00d6 0x1ac0c48045026a 0x103a022c3f303f2)) (q (w 0x2ec07584eb006a 0xbac08580850be6 0x14e4035804507f6 0xfc201ac3f303f6) (w 0x95418d850f0c72 0x17c18883190626 0x186c01084eb026a 0xd404580e701d6))) (q (q (w 0x7e4022810b07f6 0xd6035818907e6 0xc12022c1870571 0x104105404983ae) (w 0x4d6020820c810b 0x11c20c3c0410411 0x1042ab42098082 0x8361b4841c8417)) (q (w 0x18aa140c3650581 0x16411942b986c2 0x3c611c80f08467 0x16ba032c11b00c9) (w 0x9dc00f411b86b6 0x9de11b8626803f 0x14fa107c041041d 0x1042f342c186da)))) (q (q (q (w 0x98e1ae8262860b 0xa9218cc0410781 0x41403242a58476 0xd0e02083d880cb) (w 0x145a0edc23903b5 0x104192423986ca 0x8ee11d82c0864b 0x9a601a824104d1)) (q (w 0x144c29c85f90a31 0x13ac04f810901de 0x41401a8269017a 0xbc4289426980d6) (w 0xd6e05c85f28583 0x9a601a806b04d2 0x1ac122808b0b0d 0xd42628269006a))) (q (q (w 0x172a01ac06b04d2 0x8a4302406b80de 0x9a60c2812e8117 0x12521aec1310b4d) (w 0x33c28280410142 0x134426084e300de 0x185c28943618a26 0x134403584e286cb)) (q (w 0x1ae28984c10a0a 0x191a1b4c1ab0955 0x4ac0f342838506 0xf060fc84da86db) (w 0xf6610d8153030d 0x1d41a6802307c5 0x28415c826301b6 0x134427184af063e))))) (q (q (q (q (w 0x5ca011c5130a0a 0xd427640a1823e 0x5ce0e482fe806b 0x7a215cc0f90b19) (w 0x90412281c90466 0xdb21adc35b069b 0xd8611983610392 0xd821b6c1830491)) (q (w 0xd41ad85890c26 0xd5c09580ce86b7 0xd341ad81b30492 0x84a1adc587006a) (w 0x6c40e181e70332 0xd6c1148249035e 0x4720e1c035069a 0x7e411e81e102ce))) (q (q (w 0x70c0f0c1f50486 0xd40f08173006a 0x147c1d980c282e7 0x4bc17583d507d6) (w 0x69c0f580c38332 0x5cc01a81b3035e 0x79a097c0590702 0x6bc0d3812f0186)) (q (w 0xe040b980350366 0x14e408786328187 0x157c257858d04c6 0x144c17580ef0a92) (w 0x4be0f18534821f 0x104097831b0a5d 0x92408780ef0a0a 0x138a0ccc1730186)))) (q (q (q (w 0x664088810b001a 0x5cc06182490376 0x92417f810e8333 0x43e0cc81730186) (w 0xdcc231854300d5 0x14e402d805704fa 0x444085811305fe 0x5cc0cc81e9021e)) (q (w 0x1ae061824901de 0x4bc1f6860d0045 0x153c020854908ae 0xf0412085050bbe) (w 0x177c30686128047 0x9040b983c10046 0x1832011c03500d6 0x183431940c38256))) (q (q (w 0x10425782e908f6 0x5cc01a83c10a0a 0x30c0f5410f80d6 0x43c309863d0106) (w 0x90401a80230bbe 0x7c133402380d6 0xb5401b818105a2 0x1414020825b0a6a)) (q (w 0x1ec1fa81e8803f 0x1214260801f0636 0x177c02084e3060e 0x8fc12081730a0a) (w 0x144c011803500d6 0x474116800c803f 0x138c17f81bb03a6 0x4ac12085df02e6)))))) (q (q (q (q (q (w 0xd4035801f06ae 0x13440e28322801b 0x138c07b80f30982 0x1ac12083c10bbe) (w 0xd2006c00d006a 0xd92006c00d04be 0x67c0d0811f006e 0x147c1be84bd02a6)) (q (w 0x143a00fc0410a3a 0xebc01b82890a42 0x12bc00f81690342 0x130428985390aa2) (w 0x10fc29684570702 0x7e28e80410a92 0xc6c32280890af1 0x130425785510202))) (q (q (w 0x14b422b800d03f6 0x8e0b985050082 0x2a035c0f709c5 0x1462005c1a102fa) (w 0xbd416d80f709ca 0xcc132850f09c6 0x8c044800b006e 0x9141218035003e)) (q (w 0x13040fc81f5023a 0x1414020800d03f6 0x15ac0cf400b82e6 0xd4005813106ba) (w 0x2e00681f90486 0x1012006c2d50c3d 0xcc2e8401f820e 0x18c08680928047)))) (q (q (q (w 0x1ee08680c6806b 0x168a041c2f10899 0x12420d408985ea 0x93412783588093) (w 0x384092840c8187 0x40616d850881ef 0x138c27d80a301e1 0x3c607084c109a2)) (q (w 0x41e25581250941 0x5ba086c0e10c15 0x384298410f8402 0x36607080d8825f) (w 0xdda06ec0e101b9 0x3841b9413181c2 0x36e07080da82df 0xcca06fc0e101bd))) (q (q (w 0x384198417381c2 0x606070832e82fb 0xdc20ccc0e106e9 0x38418641c381c2) (w 0x74e070830e838b 0xcd20f0c0e10615 0x38416141e381c2 0x7a607082c483cf)) (q (w 0xffa0f5c0e1058d 0x3842dd41f581c2 0x7ee070858c83f3 0x1002109c0e1084d) (w 0x384249422d81c2 0x8fe0708490847b 0xf52121c0e10a91 0x384107424581c2))))) (q (q (q (q (w 0x93e0708494841f 0x14d212dc0e10631 0x3841de425f81c2 0x11e070804684c7) (w 0x26a133c0e108f5 0x38425e409b81c2 0xb16070839e8587 0x11fa163c0e105f5)) (q (w 0x3840de42d181c2 0xbee07083a6837b 0x9da0bbc0e102ed 0x38414e427781c2) (w 0xbfe0708304853b 0x18ea182c0e10c61 0x384062430781c2 0xc2e0708636818b))) (q (q (w 0x103a186c0e10ba9 0x384005430f81c2 0xc66070862c8017 0x90a070c0e10571) (w 0x114c12142b98a22 0x71622581c48647 0x126209804909a9 0xefa197c25703a5)) (q (w 0x115c2398199054e 0xbdc21442a785c2 0xbde17a85cc85c3 0x70a198c5830331) (w 0xedc02641c38abe 0x150c116404d812a 0x83a199c0df012b 0x424073433582ba)))) (q (q (q (w 0x9fc13c85b8869b 0x14ac0d5852684f3 0xaa4169427f81a2 0x2fc02d82988553) (w 0xd5e178812e85a7 0x36a1acc2f103c5 0xd6e0f384410a86 0x5f21aec02501b5)) (q (w 0xd040cc417d85e2 0xd9603b824e86c3 0x37a1b8c3e7047d 0x16d412240df805e) (w 0xdd6114821686e7 0x67a113c167044d 0xba40cc4137826e 0xe7e181838086ef))) (q (q (w 0xdca1d3c43f0485 0xa2c0f143738516 0x13c427c81e385e2 0x78c27043af89ea) (w 0x10ba0f1c4d909ba 0xd8a18fc31d063e 0x50c0984363874e 0xd4c13341318642)) (q (w 0x7160e282428287 0xb9e17182e70ae9 0x8b21d3c44b0485 0x70410743b78bb6) (w 0x2fc0bd8298841f 0x6840a08544877b 0x8cc07643c182da 0xf9e190849a87ab))))))))) (q (q (q (q (q (q (q (q (w 0x11240fc822b03c1 0x5b41d6422b847a 0xd9e04a836687e3 0xcce06885770665) (w 0xe42ae805701d5 0x394120823287e7 0x5b42ec41d783ae 0xe40eb841e87eb)) (q (w 0x143c27180410a0a 0x75c11b84ec83af 0x15fa0ebc00b09f6 0x75c06883fb8016) (w 0xffe08585f683af 0x44c0db82010491 0x103611b85468803 0x3da207c59103ad))) (q (q (w 0x5b41bc40f7846e 0xcbe03b832e8827 0xb9612f814305c9 0x7e220dc40908ad) (w 0x13d20bcc25f02f2 0x4da20ec4bf00da 0x106c183413782d2 0xd603e803482d3)) (q (w 0x14c10881490125 0xc8c11c441b80b2 0x107e14581e68647 0x143a210c15d05fd) (w 0x158427c44278632 0x10360ae840c8853 0x94e2f6827904a5 0xeaa04ac09501b5)))) (q (q (q (w 0x16aa022c2af008a 0x74a157c05b00ae 0x53c2d341d3874e 0x5441cd442f8722) (w 0x9a41d64151850e 0x206040834c84d3 0xa1e276800b0ab1 0x3f4190807108b5)) (q (w 0x2c1fa80e48867 0x12d21fac2eb050e 0x42c2a6443d820a 0x88c0b144418066) (w 0x1c00880ab027a 0x8e41d283bf07a2 0xfac2448281083e 0x116421d844f08d6))) (q (q (w 0x344020845708ba 0x41427582870312 0xaec08584a5065a 0xfec00582eb01ca) (w 0x129c1d981d70516 0x3bc1fa81d70a3e 0xbac072810509d6 0x2ae19683fb0016)) (q (w 0x13ac07783b308bd 0x3940eb832d020a 0x147c1fd800b05d6 0x16f2055c0ab07ea) (w 0xcc40f34163816e 0xcfc19c82890682 0x115c1b083368447 0x36c1ad83f90512))))) (q (q (q (q (w 0x50a111c223013e 0x5041c9423985b6 0x2ac25f41418296 0xe3c1e981868503) (w 0x7040ae81bc8517 0x12bc013850e8663 0x138c07c84ae866f 0x2c01086088673)) (q (w 0x27c12183ed01b6 0x2e427182bb03ae 0x2e4271833b070a 0xd9427d435b8166) (w 0x1474188856f0a26 0x2cc271833b06b6 0x27c02b805d0172 0x138a188c2bb03ae))) (q (q (w 0x75c010803901ba 0x33c10b435b8576 0x67a1b0c311042f 0x66e23b83110336) (w 0xc9c155861503f1 0x106c04c80ef0636 0x1dc03685130982 0x14c03082bb03ae)) (q (w 0x3d404984c080db 0x10541f6835b01de 0x164029806d03be 0x75c29182190376) (w 0xe427181490576 0x51408f8037095e 0x4ac27d84770622 0x12ba036c3610336)))) (q (q (q (w 0x12b428c40938366 0x1b413240998a3e 0x18402c80830a26 0x6ec11e847d0a3a) (w 0x20c14c85188107 0x20e03680610a3e 0x144c044834107a1 0xf0401081eb04ae)) (q (w 0xa241d88185023a 0x20c2f0829707e2 0x90c204843f090e 0xe04036851d0a1e) (w 0x20e291821b038e 0xf4414c83b107e1 0x2ac22c85190912 0x42c1148633060a))) (q (q (w 0x20c072857701de 0x18427d85230436 0x8641c0806d0392 0x2260b682168107) (w 0x5b404483030105 0xfb407980da8107 0x8405984d10486 0x20c05c84e3013e)) (q (w 0x20e04180b907f6 0x10ca044c00b09f5 0xbbc17a85130c66 0x130420785190532) (w 0x394082810909a2 0x147c010800b09f6 0x12bc1fd81d70576 0x20c1fd80330172)))))) (q (q (q (q (q (w 0xbd407782e481eb 0xa6423080af069a 0x12bc16f809905a6 0xe401980b90a1e) (w 0x4ae07a80830042 0x1dc26880f303e9 0xbd403085130b7a 0xa6400584fb017e)) (q (w 0x138c07a8021017e 0x2620a2c0830256 0x143c07a802105b6 0x47204cc083028a) (w 0x7240f281fd03ee 0x1dc03784fb0982 0xecc1d1406f80d2 0x5161be824508de))) (q (q (w 0x144c311851d01ea 0x4ac271816700de 0x20c28f8383033a 0x1be04c806d02a6) (w 0x1bc271833903e9 0x3d40958099006e 0x8d40ea406f8042 0xe6c0a7809c8107)) (q (w 0xbc04a409982a2 0x27621283ae812b 0x83c0e0818f076d 0xa418440f5846e) (w 0xe7c08e4029820e 0x5b405c8603044e 0x53e05584f48293 0xc8a095c12b027d)))) (q (q (q (w 0x4aa055c0ab0692 0xb1409a412b8172 0x29605283490442 0x31209ac09f041d) (w 0xdf42d24151813e 0x142c2868185848a 0xf341d1419b83ae 0x726122846f06e6)) (q (w 0x162a0eac537077d 0x70419a41e58042 0x7f607e830c83ef 0xa6a10bc24d04a1) (w 0x9413b4235874e 0x13d41b384d4804b 0x3d4199423789de 0x84c047823481eb))) (q (q (w 0x3cc267408f80e2 0x4840d48194849b 0x6a606a83d707be 0x9461bf83b90785) (w 0x32610a80530191 0x8d603882350a31 0x8c212bc1c10515 0xf52145c1470072)) (q (w 0xaae05c8523033a 0xfcc05c824107a9 0x91c2f142c58072 0x33c15581a2848f) (w 0x91e12381a3025a 0xc0c09683830515 0xe0a145c225023a 0x67429141498292))))) (q (q (q (q (w 0x91c14581490462 0x6ac0124149858a 0x127c1748262804b 0x3e4254419d89c2) (w 0x98e1c18282848f 0x13d4263834706ed 0xa430c42ab8942 0x31a014c177045a)) (q (w 0xbbc18a42c580ce 0xb4e1c383c704aa 0x70404784b50a25 0x1414260800b09f6) (w 0x80a047c0ef0a32 0x4da101c3130602 0xb840f04137822e 0x98422a851283c3))) (q (q (w 0xd1c08042df84aa 0x742080c1f904be 0xfea170c51300d2 0x10428282870256) (w 0x18412085c28083 0x3940eb82bb0532 0xfec00582eb017a 0x17a414583808607)) (q (w 0x2f418185550c0e 0xa1c175804107f6 0x1c40988518850f 0x1294143814f0502) (w 0x394077810b0212 0x1041fd851305d6 0x10600581d70576 0xb940bc82dd07cd)))) (q (q (q (w 0x10412140718082 0x4c6020822c81cb 0x10c20a7c04104bd 0x79c0f583db05b2) (w 0x90c0fa843f00e6 0x49c1f041d78082 0x1dc0ed81df0772 0x10411f41278082)) (q (w 0x7ae10d818683b7 0x67e0cf83d90491 0x7e2116c0410811 0x1041ab41f98082) (w 0x6560208194847f 0x6420c9c0410325 0x1040cb41918082 0x36602080d8832f))) (q (q (w 0x36a06ec04101b9 0x1040ee40db8082 0x77e02081de83bb 0x17020fac04103e9) (w 0x1042eb42438082 0x84e020821284bf 0x8f2140c04106bd 0x104122423d8082)) (q (w 0xa1e020848c848b 0x11a127c041049d 0x10413340478082 0xa2e02082d084cf) (w 0x5da168c04105f5 0x10414e41778082 0xb76020830c853b 0xc62175c041061d))))))) (q (q (q (q (q (q (w 0x10409742fb8082 0xae602082b8825f 0x50a181c04106e5 0x1041b141438082) (w 0x8ae020822a860b 0xb920e2c0410389 0x1040bc42e58082 0xc36020837082f3)) (q (w 0x5a2187c041084d 0x1041ae41698082 0x88e02082228623 0x25211cc0410471) (w 0x1040ce40958082 0xa60208028833b 0x8da0a2c0410289 0x1040fe42378082))) (q (q (w 0x74e02081d283fb 0x61206fc04101bd 0x1040e441858082 0xc5602085928393) (w 0x8d20d4c0410351 0x10404742358082 0x1060208100811f 0x64a080c12b0291)) (q (w 0xb541454149840a 0xc661bb84a08517 0x560c380150109 0xc8e25f83450501) (w 0x18f422380650239 0x1960d981b1035e 0x8fa111c2db0445 0x354069829b06de)))) (q (q (q (w 0xa6e20b813081ab 0x85e1e5821704a5 0xb5c0f3829f04cd 0x13020f3c0e5087e) (w 0x3f4268843d00d6 0x8740ad81a880d7 0x4c4062820f0822 0x3f600584fb01ea)) (q (w 0x13ec07e821f0189 0x1ac26040fd8016 0x5540ad858e80d7 0x16dc0aa83de82b7) (w 0x13ec0e080fd037a 0x13f419940fd8016 0x80401a41a981ea 0xc4a0dec06b0012))) (q (q (w 0x1ec026805f0122 0x18c08e801900a2 0x1ac12481ff00fa 0x6f430681bd01de) (w 0x31c02e80828033 0x1f401a80970086 0x1ac08e81ff00ce 0x640da81bd01de)) (q (w 0x138c19d81bd0c1a 0xd607984e28033 0xce2021c1c301c9 0x2d430940198032) (w 0x141412d84d0809b 0xfbc05c80ad0b52 0x394098848708a6 0x640408051845a))))) (q (q (q (q (w 0xdc276401980d6 0x93c2e2812e80bb 0x1ae177830c80cf 0x1ee17a80870625) (w 0x105c01080a103bd 0x64203ec13103ea 0x13b2040c13b0272 0x59c2764083844e)) (q (w 0x3c15081e08123 0x7e4225826b000e 0x3940e2824f03ea 0xafc1d04007829e) (w 0x2c0d78136801f 0x4a41f08406812f 0x2b603b83fc8143 0x147428f82db0609))) (q (q (w 0x143a05cc50f0a32 0x6842764129850e 0x99c15e8172825f 0x3941f680db068a) (w 0x5962058164826f 0x59e12e82ed0595 0x646056811f0729 0x4da0d7c1c90335)) (q (w 0x4de07284530152 0xd1412f831b00cd 0x28609c80a080cf 0x93a09cc1370a31) (w 0x2a403341b58c5e 0x6f409c8508837b 0x14140da80770a26 0x13c409b84f48273)))) (q (q (q (w 0x4de09c800b09de 0x840d081b3066d 0xfb410780db02a6 0x15d209cc4ed01ca) (w 0x7a42db82d90792 0xc5c1778255078a 0x11f4072843f0626 0xc6c17d41bd847a)) (q (w 0x4e406b81e7037a 0x4e60e0807300d2 0x10e40eb8331051d 0x2540f38601014e) (w 0xcb41c28139005e 0x144c282807300ee 0x68a09bc13700ee 0x13b40ef811f0126))) (q (q (w 0x8ec1f48021004e 0x14140e0823d03ea 0x77a013c50f026e 0x24e0e083430142) (w 0x9e005802709f5 0x3941f6862f01b5 0x1dc28981d10042 0x144c17b802700d2)) (q (w 0x286013806900ee 0x166c1314137836a 0x4e60fa82610042 0x6d60fa81e5029d) (w 0x6d209cc139004d 0x70428241b585be 0x8404f838900fa 0x4dc01381f5049e)))))) (q (q (q (q (q (w 0x10640f9407d8142 0xb1c04083f70396 0xc840e0834302ba 0x147c0da85130a0a) (w 0x1044010809f0712 0x4c40fa824f07d2 0x4dc09c8027047a 0x22403e84ed0142)) (q (w 0x8bc0318098804f 0xb7c124831b0a72 0xe5408c81170296 0x3bc13d83910b4e) (w 0x2c01384fb0032 0x1f6105851e80c7 0xd0c08f81ef00c5 0xfa41c18077015a))) (q (q (w 0x13ec00c8513047a 0x206282800b004e 0x74c04cc2f10a31 0x4d2050c07704aa) (w 0xbbc0e685ab02b6 0xf1c1e181230242 0x84c1f4847d015a 0x141403b81c1047a)) (q (w 0xdec27d80190a26 0x13b4013800b03b2 0xfa40c840818102 0x13ec00c8513047a) (w 0x3f208bc00b004e 0x45c1bd83c3039a 0x2b41a181230242 0x11f41f480770382)))) (q (q (q (w 0x13ec00c8513047a 0x284282800b004e 0x64289800b09f6 0x2062768081004e) (w 0x16ac02680370bf9 0xdec1c183c705de 0x7bc056811f00c6 0x8f410983e908fa)) (q (w 0x13ec03b80d10382 0x9c00c85130016 0x17d201bc5050102 0x16ac2dc863d00aa) (w 0x2d412e827902ce 0xabc14a80ef06aa 0xdec3148518809b 0x11f4282811700ab))) (q (q (w 0x2c27d823d0142 0xdc01380190a26 0x10440ad8192806f 0x7ac12440638262) (w 0xf0a040c1a70316 0x82c031837f039a 0x48430084650102 0xfbc0f780ad0246)) (q (w 0x34c1f4847d0822 0x6a411e81310426 0x3bc1c280d10382 0x144c00584fb00ee) (w 0x141401b80270032 0x67c0d98338806f 0xfbc0f780ad023e 0x8f4098821307d2))))) (q (q (q (q (w 0x1dc07780d10382 0x64289800b09f6 0xdc27680270a0a 0xf842328250804f) (w 0x540c3860102aa 0x11f40e080c5064a 0x48c09883ef047a 0x3d40698148802b)) (q (w 0x10440778081002a 0x84c0f7813107de 0xfa405681c100ee 0x13ec00c8513047a) (w 0x2a412340158016 0x7bc08f819e806f 0x8f41f4821303be 0x1682031c13107de))) (q (q (w 0x108c16140a183de 0x9c198842909f2 0x2b205ac51f0016 0x144c27d8015024a) (w 0x77200ac00b0032 0x103409281a709ce 0x2d605a84ec81a7 0xf1c2d682ef0679)) (q (w 0xe8410382050512 0x27c27b8429028a 0x11f411684870a3e 0x9c0ed846d047a) (w 0x54c30440f58016 0x13dc05a851f028a 0x3f601080270016 0x3941f680f501b6)))) (q (q (q (w 0x73c1cc858e81eb 0x119c04283c305a6 0x4c41f7823d08fa 0x3f411b408580d2) (w 0x3d600580f501a2 0xbca07ec0270a39 0x45e1e383c305f2 0x180422280fd06fa)) (q (w 0x8f423e807700e6 0x61208cc1c10152 0xf0c1dc83b502b2 0x141f0809306fa) (w 0x4640fa834303be 0x8f423e83e90312 0x2d428f81c1014e 0xdf428e400581ea))) (q (q (w 0x5840008443022e 0x11f419681c1041e 0x19c28a4001847a 0xc6c30a81f880cf) (w 0xdf40ba8161010a 0x1cc06281c1041e 0x4033851f049e 0x1094127851300e6)) (q (w 0x3941f6851f000a 0xb42000c02701ea 0x49c19f81590512 0xdf41e383c305de) (w 0x13ec00c85130382 0x147c053809f0016 0x411e847d07d2 0x2b2002c62f01fa)))))))) (q (q (q (q (q (q (q (w 0x8f41f4820f0b3a 0x21603b83330042 0x6428984fb000a 0x600580b50002) (w 0x10fc06b85250a1d 0xcda002c28901ca 0x77c010811f0bfa 0x8f41f4800503ea)) (q (w 0x27c13982950382 0x18bc00080270702 0x592002c00b09f6 0x314107801102ea) (w 0xfb406d80890006 0x624002824f01ca 0x77a002c001073a 0x88a008c23b0612))) (q (q (w 0x163c0e6850f00d6 0x9dc1c781550276 0x45c1bf812501ee 0x35c3008465088a) (w 0xcb423e839d014e 0x764008807700e6 0xfa40e080010702 0x9c00284ed047a)) (q (w 0x25428740118016 0x13b400081d90022 0x460138381000a 0x9dc0d382690491) (w 0x10740a981ef0226 0xa941c784a901ae 0x140c247802503be 0xfa4276800b0152)))) (q (q (q (w 0xe040988411047a 0x173a012c1c1004e 0x10dc28c82a7051a 0x1cc015818d07ba) (w 0x25412780db041e 0x41ce8011004a 0x114c1f6822d09da 0x16044800501ca)) (q (w 0x183408e801d0589 0x6c40d980650c26 0x13ec077806301de 0x212008c0970016) (w 0x34403f8011013e 0xe0400c851300ee 0x4600584fb0382 0x44276829b0029))) (q (q (w 0x600280270002 0x21403181b3006d 0x3bc0e0801509da 0x427d851300ee) (w 0x1400c823d07d2 0x2840ee40018016 0x68c0a9811f05fe 0x1611e83e90342)) (q (w 0x202000c0010a09 0x4c41f7821303de 0x138a00ac1c10023 0x7bc1b6401d8002) (w 0x83c1a1821b02a6 0x12012c381018a 0x15c2f540058366 0x39a013c01d07fe))))) (q (q (q (q (w 0x144a01bc0bb055e 0x159c30d82930456 0x18e05d80e700d2 0x12ba032c11b020d) (w 0x3942af85190236 0x140408d84a280d7 0x77c008820a80e7 0x39c07480690042)) (q (w 0x18c0e081f7013e 0x13b409884170822 0x138c01b851f07e6 0x9c03540118002) (w 0x4600584fb0022 0x159c287853905f5 0x9e008801d0c36 0x3942af8615060d))) (q (q (w 0x46008802700c7 0x9e1a085530b01 0xb72035c5670a71 0xacc2d8407f8a72) (w 0xa540ec83ab0a82 0x85c03f84d08103 0x41408480810702 0x12a203fc011003a)) (q (w 0x1cc0e082e90412 0x99c2af83ef0372 0x1ce27580e50262 0x74082810b00fe) (w 0xd4c2ff407f8022 0x8740f882568103 0x6b41a584ed07ca 0x9d40d382ad027a)))) (q (q (q (w 0x6740ea837703f6 0x2042618111093e 0x121c216809b0966 0x157c20b83ef08e6) (w 0x135c0728131045a 0x603f80110002 0x50a042c3b30101 0x24e25184c905d2)) (q (w 0xc6c0a7832b03f1 0x2140dc407b80f6 0x1cc049807b05ca 0x1fc28f822d090e) (w 0x4082810b0212 0x8e426840018022 0x129408282670c6a 0x4008801d0216))) (q (q (w 0xd0429d84ea8003 0x46072855f02de 0x1c60bc80710a0d 0x1ce24e80a50951) (w 0x13b203dc1b309d9 0x62401e407f82da 0x24e0d884ec807b 0xfa019c03309d9)) (q (w 0xe4276403f8312 0x25e09684ec8073 0x5fa04dc18902f5 0x62409940a18312) (w 0x29e0c482ce814b 0x13b2054c29709d9 0x6240b840ad8af6 0x2ee2b284ec816b)))))) (q (q (q (q (q (w 0x13b2062c1ed09d9 0x104c27640d18bf6 0x3f62b884ec81eb 0xef2082c55d09d9) (w 0x69427641178312 0x8e01184ec8233 0x13b208dc44109d9 0x1bc27641218aaa)) (q (w 0x1b603684ec80df 0x13b2091c14709d9 0x40427641278256 0x32e06584ec8203) (w 0x13b2095c3f309d9 0x642894005800a 0x4077812a825b 0x6ac13b4133803a))) (q (q (w 0x3ac1ff8021095e 0x14140e081df00d2 0x4098841701de 0x1474099801d024a) (w 0x28414485208267 0x7408d859906f6 0x39421f823d08ce 0x4099850f025a)) (q (w 0x27c03480248143 0x83401080e901d6 0x141428780a1094a 0x4c420b801d01de) (w 0x409680e5087e 0x12012c51d0266 0xcc04f80eb00d2 0x4ac23040058176)))) (q (q (q (w 0x4077801d004a 0x4b4077812b0172 0xce012801d0002 0x1a4210821b01a5) (w 0x8407480eb013e 0x4c420b841101ee 0xcc282851d02ba 0x3bc00e80250a3e)) (q (w 0xc8c25d40258002 0x28619082348067 0x1f418a80690029 0x11e4058802101ce) (w 0x1044095851f0a0a 0x3bc00e80370262 0x21426840158002 0x147c1168487002a))) (q (q (w 0x7400080ef006e 0xa0428740158a0a 0x64077802700d6 0x1ae29c82ea804f) (w 0x5400e80270001 0x74081808e802b 0x17aa013c001002a 0x3fc11084af02a2)) (q (w 0x4077802709a2 0x65a03ec505003a 0x12bc1d6802302a6 0x20403583b100f2) (w 0x1344275802101fe 0x8c4013811f0a9a 0x121c208847d00aa 0x3bc1168131047a))))) (q (q (q (q (w 0x94000812d0032 0x1f400a8505003a 0x10ac00240238a3e 0x9c26880ff00e6) (w 0xe74282801d01de 0x4c41f7822d090e 0x5401181db08a2 0x14ea000c0890002)) (q (w 0x15f41544005809a 0x762758266802b 0x8e00083810241 0x54c012c1450a39) (w 0x1b400040278a3e 0x1560458000809b 0xd42878633094d 0x115c026805509a2))) (q (q (w 0x8e0118027045a 0x2035c1c70001 0x5ac000406d844a 0x1e603f800080e7) (w 0x203ec0bf0001 0x2f4000407f816e 0x21611480008103 0x2044c0b30001)) (q (w 0x864000408b842a 0x2460488000811f 0x2058c2110001 0x26c00040b3880a) (w 0x2de2d180008137 0x205cc3790001 0x2a400040bb89a6 0x2f626280008153)))) (q (q (q (w 0x205fc2330001 0x33c00040d38a46 0x3a607d8000819f 0x2075c2fd0001) (w 0x43c000401f803e 0x2be057800081f7 0x205ac0b50001 0x34400040c5818a)) (q (w 0x3d607a800081a3 0x207fc3750001 0x45c00041038b7a 0x20e0418000821f) (w 0x208bc1210001 0x180c000411b82c6 0x1be03780008243 0x2064c0c90001))) (q (q (w 0x4040004127824e 0x62cf80008203 0x138c28e832f0a1d 0x147a095c51309f6) (w 0x45c0134133804a 0x51427b40278702 0x4d607f84d0822f 0xd601a808909a1)) (q (w 0x18c013c0270099 0x4aa09bc02300c7 0x4b4072844b0132 0x8c01381370032) (w 0x114c1ac83508047 0x9e28980e5049e 0xf8c14e831f01c1 0x4c1a880750062))))))) (q (q (q (q (q (q (w 0x144c01380d901b6 0x8b422b81310a86 0x9e308819a8027 0x8a018c3810151) (w 0x20407a40238016 0x8ac084853880eb 0x2b408280690102 0x8c09380810a26)) (q (w 0xa6403780e28133 0xe0403a80810132 0x41423040998046 0x20403a809901de) (w 0x3f203ac0230702 0xe0403c80310306 0x5601c80148063 0x5201cc07500c5))) (q (q (w 0x2cc0194015824e 0x5428984fb0142 0xce093803101de 0x14641b782f10251) (w 0x5428f85130066 0x1d409380310072 0x107200ac00b0046 0x3941f680dd0572)) (q (w 0x137c0a284e08047 0x137421683028063 0x13e2019c4e109b2 0xc1274039822e) (w 0xe07283ed01b6 0x13ec178807703a5 0x48a031c5130a32 0x1b408e809700de)))) (q (q (q (w 0x22c00a83830122 0x672037c08f01a2 0xe5c010805d06d6 0x47404b81190246) (w 0x144c048806f00d6 0xfb41c180150506 0x17627d807901ca 0x8c101828509a1)) (q (w 0xec0fa84010092 0x25c049861d0042 0x16414c811d0066 0x174030805300d6) (w 0x2c4048807902a6 0x922011c01500de 0x47404b8093085e 0x2c4048801500d6))) (q (q (w 0x1e401180ef0706 0x20c08e402380de 0xce00a80cb0242 0x32c06740238046) (w 0x13741a4823e8077 0x1f415d84d10026 0x5414185130112 0x8c04f80790706)) (q (w 0x12603e80228027 0x1344189831b0081 0x8c02b808900be 0x78a020c0490026) (w 0x1240208513013a 0x4c07283ed08a6 0xd403c8023013e 0xec06240138046))))) (q (q (q (q (w 0xe6a01dc013002a 0x4c02640418282 0x157c03d830a809b 0x36c010812f01ca) (w 0x1240098023013e 0x4e02680e507da 0x136405580890985 0x13400984e109ba)) (q (w 0x8c04f803b0092 0x4e0058023006a 0x4c00a80910201 0x14400940158066) (w 0x9fc0834013802a 0xe2c0148197055a 0x146200ac2450652 0x44c027402381e2))) (q (q (w 0xc6c011860f0012 0x47427180f30022 0x21407283ed00e6 0xe042f7808509a2) (w 0x14bc16081808013 0xad418085190512 0x444142801b0682 0x14c07284530702)) (q (w 0x3941f680230116 0x24039811d0802 0x92a004c3810bde 0x23424183c90546) (w 0xf3c18c83d104e2 0x7400880230a32 0x157c271861309d6 0x3941f6808509a2)))) (q (q (q (w 0x6e10d822d090e 0xa2403282a502e5 0xad427183190a32 0x31c06680ef0682) (w 0xca4072855f08a6 0x6ec11e83e9048a 0x194247401d8116 0x5dc0d584ae8047)) (q (w 0xe0400e86130046 0x22c02980e50abe 0x17bc00480450036 0x4cc0a9838100e6) (w 0x50a004c1530026 0x3cc26881690ba6 0x10a00dc4d109c6 0x12c13282d50a72))) (q (q (w 0x3240a680610682 0x3ec0758103017e 0x6dc01f80850222 0x54c00a8073023a) (w 0x5600980090036 0x3dc28d83b3035d 0xc40878027005e 0x4c00480150072)) (q (w 0xe0405c400982a6 0x16b428f40158012 0x7611684870037 0x121c05b83410035) (w 0x4c10d809b045a 0x86c275801c8037 0x5407f80d30036 0x63c0ef40098012)))))) (q (q (q (q (q (w 0x1b4035808a802b 0xca40c940098012 0xa242e7401b848a 0xc6c008401d8932) (w 0x143c044805f0626 0x1a404a84250a26 0x27c07283ed049e 0x13d2013c0130012)) (q (w 0x12842f78291003a 0x36c010802709e2 0x2541f684530622 0x2404f838101ca) (w 0x19a00ec4e30026 0xfb4212851300fa 0x57a013c09f01ca 0xadc01281bf0732))) (q (q (w 0x914234851f06fa 0x27c11e847d0006 0x4c004801d004e 0xeec1a781988007) (w 0x9bc072855f04ee 0x55c08a8125008e 0x11f42c281bf0062 0x138415b8399047a)) (q (w 0x137c00e824508d2 0xb32012c0130006 0x94010818d0516 0x11bc01883a10512) (w 0x11c12a8585048a 0x137c092801d09c2 0x92013c0130006 0x11bc01384d9001e)))) (q (q (q (w 0x13840238585048a 0xc26f8125003a 0x341c640038026 0x63c0c683bf0512) (w 0x11cc01c83b30742 0x11b411e8467045a 0x13e427b842903b6 0x25406d84f10042)) (q (w 0x4c42a1800309aa 0x4c004801d013e 0x93c21282e08007 0x7d2006c1310a86) (w 0xc3a007c51300ee 0x10fc086401d8636 0x6ec081402581ca 0x954012850e804f))) (q (q (w 0x7d4034801d062e 0x138c0fa80770a26 0x96017850e803b 0x76271801d0026) (w 0xc6c1e380270021 0xa0c1e582ef06f6 0x1a4289809f0b9a 0xfb40fa836b01b6)) (q (w 0x9e11e847d01ca 0x9c1c18283001d 0xf2c18d81b4801f 0x18c1368258804f) (w 0x9c003c513000e 0x3404f80d70712 0xac01082bb070a 0x4c00e800f005a))))) (q (q (q (q (w 0x541d240278006 0xac405a82890376 0x4c420b80210026 0xecc00381db08da) (w 0xb401582bb070a 0x3406b851f013e 0x9c1c182830042 0x4c001801d001e)) (q (w 0xe00584fb09c6 0x47c13d83a901d1 0x6ec06481df06aa 0x1fc08d8055010a) (w 0x1dc19d84fb01de 0x4b4098841709f6 0x100c26840078006 0x3aa006c12d049a))) (q (q (w 0x84c25781a703de 0x40c0a981bb0036 0xbc06f809f026a 0x4b407283ed00ee) (w 0x3428780f90182 0x36072845309f6 0x43c0098003000e 0x4c001800d0026)) (q (w 0x1dc0128332800f 0x4c001812d09f6 0x2c0038009013e 0x3619d8002800f) (w 0x292002c0050005 0xd5412e80050706 0x3403f80850192 0x2c00180ef0026)))) (w 0x1fc19d4005800e 0xc00580050012 0xb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14698602698),(1,1294368),(2,14698135583),(4,126456052301978),(5,183),(8,1058459722355245088),(9,46),(11,12175328513094859710491),(12,1761313),(13,26391433527310),(15,10671562897),(17,871579308935135705144066629664),(27,1058466322848153759),(30,113259362508847),(32,1049465720193728689),(40,1302683),(49,981902378725326879),(56,64685132110586143599943712),(66,1548445),(68,1286299),(69,12617924762),(77,15705202735),(83,8523413693780991590447),(87,1302685),(90,128654807089199),(92,129207784259738),(93,10671562894),(94,14429716639),(97,14832845001),(100,990895282853224602),(106,12617982821814394675215),(114,428),(116,14698496188),(123,463901001343385614),(129,11946664090),(150,704545),(152,432),(159,118208171557006),(180,13825179680),(190,1558296054712688666),(202,1360113478899384334),(239,1396146124410372118),(252,6174736416),(254,5905817625),(265,30790016974870),(278,413),(286,420),(287,50583642497050),(289,6107578442),(294,981870486713802783),(307,6174670880),(318,115459191160925),(341,106393515726244408491163680),(347,13208350699117684908079),(356,8080642292014457733263),(371,213310893596689),(409,247715023680618510),(436,1035907085977919535),(443,193520220766225),(499,684626314170916880),(511,113810125013137),(520,3547439),(523,3547447),(538,3187019),(542,14429708445),(547,85772108693537),(549,3514711),(553,3514715),(563,3449191),(629,14631010397),(668,14362542169),(687,3514721),(692,10671571097),(729,120410952949902),(742,1040449725517127830),(757,932333094467485841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2514915,get4 s2514915 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2514915 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x13ac26880a3047d 0xe4a003c12d049a 0x7bc08f82490082 0x6ec061821303be) (w 0x13ec07781030192 0x4c420b80850016 0x2c27d80770112 0x2c0318255025a)) (q (w 0xc0028019000e 0x112c06a8518800f 0x13ec03b833301ca 0x2404f812d0016) (w 0xc00280070016 0xf409f400389c6 0x2ea002c0030026 0x16ca003c01f007a))) (q (q (w 0x16405a40098592 0x42c05e400d8026 0x5a2002c003000a 0x42c073805b04fa) (w 0xc0578071015e 0x4c00380050a26 0x1600180510006 0x173412080610115)) (q (w 0x614a8000801f 0x6c15580f706d1 0x2e407281530abe 0x8400783810002) (w 0x21c05e80ed07fe 0x140058013015e 0x3400440018006 0x3608585ea8013)))) (q (q (q (w 0xda413383bb056d 0x157c1558023032a 0x119c098841101ca 0x3b401084eb047a) (w 0x24006843d010e 0x41c1851f014e 0x1400580030026 0x402880028003)) (q (w 0xdc12080e88003 0x5c1214009852a 0xb9c178817d086a 0xc8418e82e3097e) (w 0xf9c072845304ce 0xe7428982bb0022 0x4004856909d6 0xc0578005001a))) (q (q (w 0x7e41bb83e68013 0x9f4289822d08ae 0x4c00680af0136 0x15a400280010012) (w 0x600180510006 0x14e426881fd0981 0x6400980af000e 0x111a002c0010006)) (q (w 0x3400080af0ad2 0xc0288003000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h48 h55 h57 h59 h60 h61 h62 h67 h69 h95 h96 h97 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u56 := (R (R (R Z4163 u60 60) u120 120) u124 124)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s2514915 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u96 Z1437 96),Z3488,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z545,(R u98 Z1838 98),Z3861,Z545⟩,⟨(R u48 Z795 48),(R u98 Z2154 98),Z4055,(R u48 Z795 48)⟩,⟨(R u82 Z1113 82),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z300,(R u62 Z1510 62),Z3595,Z300⟩,⟨Z621,(R u34 Z1916 34),Z3901,Z621⟩,⟨Z922,(R u48 Z2230 48),Z922,Z922⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2721 u55 55) u61 61),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z353,(R u128 (R u96 Z1648 96) 128),Z3688,Z353⟩,⟨Z671,(R Z1979 u55 55),(R (R Z3938 u60 60) u124 124),Z671⟩,⟨(R u82 Z997 82),Z2329,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u57 Z1248 57),(R u57 Z2922 57),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1789,Z3763,(R u73 (R u65 Z452 65) 73)⟩,⟨Z751,(R u56 (R u48 Z2025 48) 56),Z3976,Z751⟩,⟨Z1043,(R u63 (R u48 Z2392 48) 63),Z1043,Z1043⟩,⟨Z1369,Z3325,Z1369,Z1369⟩⟩⟩,⟨⟨⟨Z184,(R Z1469 u61 61),Z3517,Z184⟩,⟨(R u73 Z554 73),Z1852,Z3874,(R u73 Z554 73)⟩,⟨(R u96 Z809 96),(R Z2191 u59 59),Z4104,(R u96 Z809 96)⟩,⟨Z1129,(R (R Z2616 u55 55) u59 59),Z1129,Z1129⟩⟩,⟨⟨Z310,(R u96 Z1529 96),Z3632,Z310⟩,⟨Z634,(R u98 Z1932 98),Z3908,Z634⟩,⟨(R Z940 u17 17),Z2258,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u56 Z1189 56),Z2745,(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z403,(R u96 (R Z1653 u95 95) 96),Z3719,Z403⟩,⟨Z720,Z1997,Z3945,Z720⟩,⟨(R u82 Z1007 82),(R u62 Z2339 62),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u73 Z1273 73),(R u62 (R u57 Z2971 57) 62),(R u73 Z1273 73),(R u73 Z1273 73)⟩⟩,⟨⟨Z512,Z1799,Z3789,Z512⟩,⟨(R (R Z774 u95 95) u111 111),(R u56 (R u48 Z2031 48) 56),Z4022,(R (R Z774 u95 95) u111 111)⟩,⟨Z1053,(R u63 Z2399 63),Z1053,Z1053⟩,⟨(R (R Z1390 u95 95) u123 123),Z3333,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1478,Z3543,(R u1 Z206 1)⟩,⟨Z611,Z1881,Z3882,Z611⟩,⟨(R u96 Z817 96),(R (R Z2217 u111 111) u123 123),Z4114,(R u96 Z817 96)⟩,⟨(R Z1151 u55 55),(R (R Z2642 u119 119) u123 123),(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩,⟨⟨Z323,(R u63 Z1566 63),Z3644,Z323⟩,⟨Z648,(R u98 Z1942 98),Z3918,Z648⟩,⟨Z961,(R Z2299 u61 61),Z961,Z961⟩,⟨(R u96 Z1213 96),Z2753,(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u98 Z1739 98),Z3735,(R u73 (R u65 Z437 65) 73)⟩,⟨Z724,(R (R Z2009 u111 111) u119 119),(R (R Z3959 u60 60) u124 124),Z724⟩,⟨(R u82 Z1012 82),(R u48 Z2344 48),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u18 Z1308 18),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨Z522,(R u34 Z1810 34),Z3823,Z522⟩,⟨Z778,(R u57 Z2076 57),Z4038,Z778⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R u48 Z2456 48) u64 64),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1397,Z3341,Z1397,Z1397⟩⟩⟩,⟨⟨⟨Z287,(R (R Z1499 u95 95) u125 125),Z3586,Z287⟩,⟨Z615,(R (R Z1901 u69 69) u97 97),Z3886,Z615⟩,⟨(R u82 Z907 82),(R (R Z2222 u111 111) u123 123),(R (R Z4131 u60 60) u124 124),(R u82 Z907 82)⟩,⟨Z1156,(R u56 Z2654 56),Z1156,Z1156⟩⟩,⟨⟨Z346,(R u63 Z1572 63),Z3670,Z346⟩,⟨(R u73 Z656 73),(R u98 Z1950 98),Z3924,(R u73 Z656 73)⟩,⟨(R u18 Z972 18),(R (R Z2325 u111 111) u125 125),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1231 u120 120),(R (R (R Z2805 u114 114) u120 120) u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R Z1769 u33 33),Z3759,(R u73 (R u65 Z446 65) 73)⟩,⟨Z747,(R u48 Z2016 48),Z3969,Z747⟩,⟨Z1032,(R (R Z2376 u112 112) u126 126),Z1032,Z1032⟩,⟨(R Z1363 u59 59),Z3318,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u73 Z539 73),(R u98 Z1827 98),Z3831,(R u73 Z539 73)⟩,⟨(R u48 Z786 48),(R u34 Z2125 34),Z4045,(R u48 Z786 48)⟩,⟨(R u82 Z1103 82),(R (R u48 Z2461 48) u64 64),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u96 Z1425 96),Z3460,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1447,Z3495,(R u1 Z99 1)⟩,⟨Z548,(R u98 Z1839 98),Z3866,Z548⟩,⟨Z804,(R u98 Z2157 98),Z4059,Z804⟩,⟨(R u82 Z1115 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z302,(R u62 Z1519 62),Z3596,Z302⟩,⟨Z622,(R u34 Z1917 34),Z3902,Z622⟩,⟨Z934,(R u48 Z2241 48),Z934,Z934⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2722 u55 55) u61 61),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z391,(R u128 (R u96 Z1650 96) 128),Z3703,Z391⟩,⟨Z694,(R Z1982 u55 55),Z3940,Z694⟩,⟨(R u82 Z998 82),(R u48 Z2331 48),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1262,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1262,Z1262⟩⟩,⟨⟨(R u73 Z486 73),(R (R Z1794 u67 67) u97 97),Z3764,(R u73 Z486 73)⟩,⟨Z752,(R u48 Z2026 48),(R (R Z3979 u60 60) u124 124),Z752⟩,⟨(R Z1044 u17 17),(R u63 Z2394 63),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1375,Z3327,Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1470 u61 61),Z3524,(R (R Z191 u66 66) u67 67)⟩,⟨Z557,Z1866,Z3875,Z557⟩,⟨(R u96 Z811 96),(R Z2193 u59 59),Z4108,(R u96 Z811 96)⟩,⟨Z1130,(R (R Z2619 u55 55) u59 59),Z1130,Z1130⟩⟩,⟨⟨Z314,(R u96 Z1538 96),Z3633,Z314⟩,⟨(R Z639 u9 9),(R u98 Z1936 98),Z3912,(R Z639 u9 9)⟩,⟨Z948,(R (R Z2275 u112 112) u124 124),Z948,Z948⟩,⟨(R u56 Z1192 56),(R (R Z2747 u119 119) u125 125),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z404,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3722,Z404⟩,⟨Z721,(R (R Z2005 u111 111) u119 119),Z3949,Z721⟩,⟨(R u82 Z1009 82),(R u62 (R u48 Z2341 48) 62),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1299 18),(R u62 (R u57 Z2972 57) 62),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z517,(R u34 Z1800 34),Z3801,Z517⟩,⟨(R (R Z775 u95 95) u111 111),Z2041,Z4024,(R (R Z775 u95 95) u111 111)⟩,⟨Z1058,(R u63 Z2401 63),Z1058,Z1058⟩,⟨(R (R Z1392 u95 95) u123 123),Z3335,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1495 u95 95) u125 125),Z3575,(R u1 Z207 1)⟩,⟨Z612,Z1886,Z3883,Z612⟩,⟨(R u96 Z820 96),(R (R Z2219 u111 111) u123 123),(R (R Z4122 u60 60) u124 124),(R u96 Z820 96)⟩,⟨(R Z1153 u55 55),(R (R Z2645 u119 119) u123 123),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨Z334,(R u63 Z1568 63),Z3651,Z334⟩,⟨(R u73 Z650 73),(R u98 Z1943 98),Z3919,(R u73 Z650 73)⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2300 u61 61),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u96 Z1216 96),(R u62 (R u56 Z2755 56) 62),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3739,(R u73 (R u65 Z440 65) 73)⟩,⟨Z726,(R (R Z2010 u111 111) u119 119),Z3963,Z726⟩,⟨Z1023,(R u62 (R u48 Z2345 48) 62),Z1023,Z1023⟩,⟨(R u82 Z1319 82),(R u63 Z3246 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z529,(R u34 Z1811 34),Z3826,Z529⟩,⟨(R u48 Z781 48),(R (R Z2086 u9 9) u33 33),Z4039,(R u48 Z781 48)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R u48 Z2458 48) u64 64),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1420 u32 32) u60 60),Z3385,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩⟩⟩,⟨⟨⟨Z288,Z1500,Z3589,Z288⟩,⟨Z616,(R (R Z1903 u69 69) u97 97),Z3895,Z616⟩,⟨(R u82 Z910 82),Z2223,Z4153,(R u82 Z910 82)⟩,⟨Z1158,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1158,Z1158⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u63 Z1573 63),Z3680,(R (R Z348 u67 67) u69 69)⟩,⟨(R u73 Z657 73),Z1958,Z3928,(R u73 Z657 73)⟩,⟨(R u18 Z981 18),(R (R Z2326 u111 111) u125 125),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1235,(R u56 Z2878 56),Z1235,Z1235⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1770 u33 33),Z3760,(R u73 (R u65 Z447 65) 73)⟩,⟨Z748,(R u56 (R u48 Z2019 48) 56),Z3970,Z748⟩,⟨Z1037,(R u63 (R u48 Z2385 48) 63),Z1037,Z1037⟩,⟨(R Z1364 u59 59),Z3319,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u73 Z541 73),(R u98 Z1828 98),Z3835,(R u73 Z541 73)⟩,⟨Z788,(R u34 Z2137 34),(R (R Z4048 u60 60) u124 124),Z788⟩,⟨(R u82 Z1107 82),Z2488,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u96 Z1426 96),Z3464,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1455,Z3496,(R u1 Z100 1)⟩,⟨(R u73 Z550 73),(R u98 Z1840 98),Z3868,(R u73 Z550 73)⟩,⟨(R u96 Z806 96),Z2170,(R (R Z4063 u60 60) u124 124),(R u96 Z806 96)⟩,⟨(R u82 Z1120 82),Z2594,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z308,(R u96 Z1527 96),Z3613,Z308⟩,⟨Z628,(R u34 Z1918 34),Z3906,Z628⟩,⟨Z935,(R Z2247 u60 60),Z935,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2724 u55 55) u61 61),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z400,(R u128 (R u96 Z1651 96) 128),Z3706,Z400⟩,⟨Z695,(R Z1983 u55 55),Z3943,Z695⟩,⟨(R u82 Z999 82),(R u62 (R u48 Z2332 48) 62),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u73 Z1264 73),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u73 Z1264 73),(R u73 Z1264 73)⟩⟩,⟨⟨(R u73 Z491 73),(R (R Z1795 u67 67) u97 97),Z3774,(R u73 Z491 73)⟩,⟨Z755,(R u56 (R u48 Z2028 48) 56),Z4017,Z755⟩,⟨(R Z1046 u17 17),(R u63 Z2396 63),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1388 u95 95),Z3328,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z1471 u61 61),Z3540,(R u1 Z195 1)⟩,⟨Z565,(R Z1875 u33 33),Z3880,Z565⟩,⟨Z814,(R Z2195 u59 59),Z4109,Z814⟩,⟨Z1132,(R (R Z2620 u55 55) u59 59),Z1132,Z1132⟩⟩,⟨⟨Z317,(R u96 Z1540 96),Z3639,Z317⟩,⟨(R u73 Z645 73),(R u98 Z1937 98),Z3913,(R u73 Z645 73)⟩,⟨Z950,Z2276,Z950,Z950⟩,⟨(R u56 Z1198 56),(R (R Z2748 u119 119) u125 125),(R u56 Z1198 56),(R u56 Z1198 56)⟩⟩,⟨⟨Z405,(R u98 Z1735 98),Z3726,Z405⟩,⟨Z722,(R Z2006 u111 111),Z3950,Z722⟩,⟨(R u82 Z1010 82),(R u48 Z2342 48),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u18 Z1303 18),(R (R (R (R Z3012 u114 114) u121 121) u124 124) u126 126),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z518,(R u34 Z1801 34),Z3803,Z518⟩,⟨(R (R Z776 u95 95) u111 111),Z2044,(R (R Z4032 u60 60) u124 124),(R (R Z776 u95 95) u111 111)⟩,⟨Z1064,(R u63 Z2402 63),Z1064,Z1064⟩,⟨(R (R Z1393 u95 95) u123 123),Z3337,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1496 u95 95) u125 125),Z3578,(R u1 Z211 1)⟩,⟨Z613,Z1892,Z3884,Z613⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2220 u123 123),Z4127,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1154 u55 55),(R (R Z2646 u119 119) u123 123),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨Z335,(R u63 Z1569 63),Z3661,Z335⟩,⟨(R u73 Z651 73),(R u98 Z1948 98),Z3922,(R u73 Z651 73)⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2302 u61 61),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u96 Z1222 96),(R u56 Z2757 56),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1746,Z3756,(R u73 (R u65 Z441 65) 73)⟩,⟨Z729,Z2011,Z3964,Z729⟩,⟨Z1025,Z2362,Z1025,Z1025⟩,⟨Z1337,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1337,Z1337⟩⟩,⟨⟨Z530,(R u34 Z1813 34),Z3829,Z530⟩,⟨Z782,(R u73 Z2103 73),Z4040,Z782⟩,⟨(R u18 Z1081 18),(R (R u48 Z2459 48) u64 64),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u96 Z1421 96),Z3445,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u62 Z1507 62),Z3593,(R (R Z296 u66 66) u69 69)⟩,⟨Z617,(R u34 Z1906 34),Z3896,Z617⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2224 48),(R (R Z4156 u60 60) u124 124),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1167,Z2700,Z1167,Z1167⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u128 (R u96 Z1645 96) 128),Z3684,(R (R Z349 u67 67) u69 69)⟩,⟨Z660,Z1962,Z3929,Z660⟩,⟨(R u18 Z983 18),(R Z2327 u125 125),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1236,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z1236,Z1236⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1778,Z3761,(R u73 (R u65 Z449 65) 73)⟩,⟨Z749,(R u48 Z2020 48),Z3971,Z749⟩,⟨Z1038,(R u63 (R u48 Z2388 48) 63),Z1038,Z1038⟩,⟨(R Z1366 u59 59),Z3321,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u73 Z542 73),(R u98 Z1829 98),Z3837,(R u73 Z542 73)⟩,⟨(R u48 Z790 48),(R u98 Z2145 98),Z4053,(R u48 Z790 48)⟩,⟨(R u82 Z1108 82),(R u57 Z2499 57),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1428,Z3465,Z1428,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1464,Z3505,(R u1 Z101 1)⟩,⟨(R u73 Z551 73),(R u98 Z1841 98),Z3873,(R u73 Z551 73)⟩,⟨Z808,Z2174,Z4103,Z808⟩,⟨(R u82 Z1121 82),(R (R Z2615 u55 55) u59 59),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z309,(R u96 Z1528 96),Z3620,Z309⟩,⟨Z632,(R u34 Z1922 34),Z3907,Z632⟩,⟨Z937,Z2253,Z937,Z937⟩,⟨Z1182,(R (R Z2726 u55 55) u61 61),Z1182,Z1182⟩⟩,⟨⟨Z402,(R u128 (R u96 Z1652 96) 128),Z3716,Z402⟩,⟨Z718,(R Z1984 u55 55),Z3944,Z718⟩,⟨(R u82 Z1000 82),(R u48 Z2333 48),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u73 Z1267 73),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u73 Z1267 73),(R u73 Z1267 73)⟩⟩,⟨⟨Z497,(R (R Z1796 u67 67) u97 97),Z3787,Z497⟩,⟨(R (R Z773 u95 95) u111 111),(R u48 Z2029 48),Z4018,(R (R Z773 u95 95) u111 111)⟩,⟨Z1051,(R u63 Z2398 63),Z1051,Z1051⟩,⟨(R (R Z1389 u95 95) u123 123),Z3331,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1473 u61 61),Z3542,(R u1 Z205 1)⟩,⟨Z584,(R Z1877 u33 33),Z3881,Z584⟩,⟨(R u96 Z815 96),(R Z2196 u59 59),(R (R Z4112 u60 60) u124 124),(R u96 Z815 96)⟩,⟨Z1141,(R (R Z2641 u119 119) u123 123),Z1141,Z1141⟩⟩,⟨⟨Z320,(R Z1551 u126 126),Z3641,Z320⟩,⟨Z647,(R u98 Z1938 98),(R (R Z3916 u60 60) u124 124),Z647⟩,⟨Z952,(R Z2297 u61 61),Z952,Z952⟩,⟨(R u96 Z1210 96),(R (R Z2752 u119 119) u125 125),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u98 Z1736 98),Z3733,(R u73 (R u65 Z434 65) 73)⟩,⟨Z723,(R (R Z2008 u111 111) u119 119),Z3951,Z723⟩,⟨(R u82 Z1011 82),(R u62 (R u48 Z2343 48) 62),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u18 Z1306 18),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z519,(R u34 Z1802 34),Z3806,Z519⟩,⟨Z777,Z2064,Z4034,Z777⟩,⟨(R (R Z1070 u69 69) u81 81),(R u48 Z2448 48),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1394,Z3339,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1497 u95 95) u125 125),Z3579,(R u1 Z212 1)⟩,⟨Z614,(R (R Z1900 u69 69) u97 97),Z3885,Z614⟩,⟨(R u82 Z906 82),(R (R Z2221 u111 111) u123 123),Z4128,(R u82 Z906 82)⟩,⟨(R Z1155 u55 55),Z2647,(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨Z336,(R u63 Z1571 63),Z3665,Z336⟩,⟨Z654,(R u98 Z1949 98),Z3923,Z654⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2323 u111 111) u125 125),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u96 Z1225 96),Z2789,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1763,Z3758,(R u73 (R u65 Z443 65) 73)⟩,⟨Z735,(R u48 Z2013 48),Z3965,Z735⟩,⟨Z1027,Z2364,Z1027,Z1027⟩,⟨Z1341,Z3317,Z1341,Z1341⟩⟩,⟨⟨Z531,(R u98 Z1826 98),Z3830,Z531⟩,⟨(R u48 Z784 48),(R u34 Z2122 34),Z4044,(R u48 Z784 48)⟩,⟨(R u18 Z1095 18),(R (R u48 Z2460 48) u64 64),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1423,Z3456,Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u62 Z1509 62),Z3594,(R (R Z298 u66 66) u69 69)⟩,⟨Z618,(R u34 Z1910 34),Z3897,Z618⟩,⟨Z917,(R u48 Z2228 48),(R (R Z4160 u60 60) u124 124),Z917⟩,⟨(R (R Z1177 u95 95) u119 119),Z2710,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u128 (R u96 Z1647 96) 128),Z3686,(R (R Z352 u67 67) u69 69)⟩,⟨(R u73 Z663 73),Z1971,Z3930,(R u73 Z663 73)⟩,⟨(R u18 Z985 18),(R (R Z2328 u111 111) u125 125),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u57 Z1239 57),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1780,Z3762,(R u73 (R u65 Z450 65) 73)⟩,⟨Z750,(R u56 Z2021 56),Z3975,Z750⟩,⟨Z1039,(R u63 (R u48 Z2390 48) 63),Z1039,Z1039⟩,⟨(R Z1367 u59 59),Z3323,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z544,(R u98 Z1836 98),Z3854,Z544⟩,⟨(R u48 Z792 48),(R u98 Z2148 98),Z4054,(R u48 Z792 48)⟩,⟨(R u82 Z1109 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 Z1432 96),Z3467,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
