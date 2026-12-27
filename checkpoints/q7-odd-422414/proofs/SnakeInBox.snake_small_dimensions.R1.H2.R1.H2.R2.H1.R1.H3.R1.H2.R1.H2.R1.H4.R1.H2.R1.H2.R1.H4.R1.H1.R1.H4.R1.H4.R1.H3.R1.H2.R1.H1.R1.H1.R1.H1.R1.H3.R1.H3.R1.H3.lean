import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 548871) (lf 35738222010417) (lf 136904835801273) (lf 548871)) (node (lf 12282175639) (lf 495439944778072134) (lf 3309941) (lf 12282175639)) (node (lf 106113677861009) (lf 68725987057741) (lf 12214640694) (lf 106113677861009)) (node (lf 7852204085) (lf 139104396091597) (lf 15435874390) (lf 7852204085))) (node (node (lf 13355901063) (lf 811075) (lf 8255135803) (lf 13355901063)) (node (lf 50031738724379) (lf 50033618231379) (lf 131951059927056) (lf 50031738724379)) (node (lf 1908903) (lf 128658297348290) (lf 131953878499386) (lf 1908903)) (node (lf 1515577) (lf 4722875449008145956912) (lf 16107044960) (lf 1515577))) (node (node (lf 112160656171146) (lf 56630687948871) (lf 1056879) (lf 112160656171146)) (node (lf 8117288054694580748428) (lf 531473140380483606) (lf 126454038577176) (lf 8117288054694580748428)) (node (lf 11879669927) (lf 1044962122311188646) (lf 639043) (lf 11879669927)) (node (lf 1531963) (lf 134156727894194) (lf 138554572243056) (lf 1531963))) (node (node (lf 12013707411) (lf 112163810721930) (lf 8657969249) (lf 12013707411)) (node (lf 35736342732817) (lf 136354006204568) (lf 131951865233436) (lf 35736342732817)) (node (lf 16174817457) (lf 59930565173323) (lf 16643981379) (lf 16174817457)) (node (lf 68723839311925) (lf 7986896999) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1204359) (lf 4722659250934311682080) (lf 1121530463204868280) (lf 1204359)) (node (lf 819738705199775878) (lf 1712209) (lf 85771570872336) (lf 819738705199775878)) (node (lf 1499303) (lf 121510263619740) (lf 133053121708086) (lf 1499303)) (node (lf 4353710855362368127014) (lf 7584211051) (lf 16643981398) (lf 4353710855362368127014))) (node (node (lf 10268778631) (lf 1859779) (lf 4722929499901061333052) (lf 10268778631)) (node (lf 102814874558611) (lf 116562394103954) (lf 85772107743256) (lf 102814874558611)) (node (lf 1515657) (lf 860261) (lf 12885450816) (lf 1515657)) (node (lf 66524279136281) (lf 132506990739632) (lf 16912449637) (lf 66524279136281))) (node (node (lf 1187983) (lf 5973352521) (lf 1007679) (lf 1187983)) (node (lf 10805797007) (lf 53332287348821) (lf 136349643374616) (lf 10805797007)) (node (lf 96768433111182) (lf 1908841) (lf 737347) (lf 96768433111182)) (node (lf 4501284809600976371738) (lf 68727597867123) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 12013756563) (lf 5436448781) (lf 3350935) (lf 12013756563)) (node (lf 53328528744465) (lf 549489738181656650) (lf 548899) (lf 53328528744465)) (node (lf 16174686353) (lf 4501501008774590709802) (lf 704590) (lf 16174686353)) (node (lf 106115557187741) (lf 7986798647) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1597587) (lf 106115490054320) (lf 8389615723) (lf 1597587)) (node (lf 3246879176145877778440) (lf 53331750412305) (lf 9664225296) (lf 3246879176145877778440)) (node (lf 15503646887) (lf 576514084792107088) (lf 12482797626) (lf 15503646887)) (node (lf 101717107957927) (lf 7449960527) (lf 15704342618) (lf 101717107957927))) (node (node (lf 10403045515) (lf 1646787) (lf 139104664527037) (lf 10403045515)) (node (lf 837755303000948874) (lf 16443416787) (lf 105563317338136) (lf 837755303000948874)) (node (lf 1400875) (lf 4353927054535982366758) (lf 12885639232) (lf 1400875)) (node (lf 136902151184567) (lf 1990771) (lf 136354877866086) (lf 136902151184567))) (node (node (lf 114909770817679) (lf 15638012103) (lf 576527830432464958) (lf 114909770817679)) (node (lf 1319055) (lf 53332287348761) (lf 105563585773596) (lf 1319055)) (node (lf 11409866894) (lf 132506789404873) (lf 827459) (lf 11409866894)) (node (lf 103366643826858) (lf 139104933028053) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 117108525703317) (lf 13758980237) (lf 3178821) (lf 117108525703317)) (node (lf 10805813393) (lf 1810525) (lf 102266795671606) (lf 10805813393)) (node (lf 102816619585683) (lf 129758144315562) (lf 15704342606) (lf 102816619585683)) (node (lf 105565801365660) (lf 66528306077785) (lf 105565801365660) (lf 105565801365660)))) (node (node (node (lf 10134610055) (lf 1597507) (lf 8255332443) (lf 10134610055)) (node (lf 7969822186296669536392) (lf 132505178546321) (lf 9664413712) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 1859683) (lf 12482986042) (lf 127005875298439)) (node (lf 101167352135846) (lf 4722875450107926216784) (lf 16912449626) (lf 101167352135846))) (node (node (lf 13624500363) (lf 1745097) (lf 139104597278908) (lf 13624500363)) (node (lf 103914386186389) (lf 16443482325) (lf 10201251864) (lf 103914386186389)) (node (lf 129205167022219) (lf 128108608413863) (lf 131954281152576) (lf 129205167022219)) (node (lf 12953526425) (lf 134706483716275) (lf 136355146301546) (lf 12953526425))) (node (node (lf 7674638256168252850312) (lf 15638143177) (lf 8658067521) (lf 7674638256168252850312)) (node (lf 87971266216078) (lf 136903762026649) (lf 10469720092) (lf 87971266216078)) (node (lf 1581233) (lf 16712081641) (lf 15705071722) (lf 1581233)) (node (lf 1548349) (lf 8121147507) (lf 1548349) (lf 1548349))) (node (node (lf 47832447000599) (lf 15906611405) (lf 3318163) (lf 47832447000599)) (node (lf 12953329809) (lf 53332555816989) (lf 12214452278) (lf 12953329809)) (node (lf 102266796662930) (lf 68727060930637) (lf 16912449614) (lf 102266796662930)) (node (lf 4362592315) (lf 4722911483303528431672) (lf 4362592315) (lf 4362592315))))) (node (node (node (node (lf 548875) (lf 35738222010401) (lf 136905574121688) (lf 548875)) (node (lf 100615582834823) (lf 495439944778072078) (lf 3187075) (lf 100615582834823)) (node (lf 811043) (lf 68725987057693) (lf 126456051843126) (lf 811043)) (node (lf 4094074901) (lf 131957302051020) (lf 15704342614) (lf 4094074901))) (node (node (lf 13356032135) (lf 1630403) (lf 2072701) (lf 13356032135)) (node (lf 10537361555) (lf 63228026216531) (lf 133050571571216) (lf 10537361555)) (node (lf 1515697) (lf 133056343859394) (lf 133053390143546) (lf 1515697)) (node (lf 35737953558581) (lf 132507057856721) (lf 16241279072) (lf 35737953558581))) (node (node (lf 1171471) (lf 126457260597442) (lf 1056831) (lf 1171471)) (node (lf 8117414157133615939732) (lf 531473140380385302) (lf 128653061865496) (lf 8117414157133615939732)) (node (lf 11879669903) (lf 1044962122311188646) (lf 1597518) (lf 11879669903)) (node (lf 4501284810151336230954) (lf 134156727763122) (lf 136355683172466) (lf 4501284810151336230954))) (node (node (lf 10403111059) (lf 1679437) (lf 8657969217) (lf 10403111059)) (node (lf 53328528777233) (lf 136354006106264) (lf 133051376877596) (lf 53328528777233)) (node (lf 16174686353) (lf 4501501009324950700106) (lf 16644595832) (lf 16174686353)) (node (lf 68723839311917) (lf 7986896983) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 1597575) (lf 4722659250934043246624) (lf 136904768684216) (lf 1597575)) (node (lf 1253401) (lf 53331750412365) (lf 100065222246416) (lf 1253401)) (node (lf 1368199) (lf 138553297895580) (lf 136351656640566) (lf 1368199)) (node (lf 4353710855362368126998) (lf 7584211047) (lf 16912449622) (lf 4353710855362368126998))) (node (node (lf 10268844169) (lf 598083) (lf 4722929499901061201980) (lf 10268844169)) (node (lf 102814874558603) (lf 5973385237) (lf 10200834072) (lf 102814874558603)) (node (lf 1908921) (lf 958565) (lf 13087801408) (lf 1908921)) (node (lf 66524816023577) (lf 1085497268139327664) (lf 128658296356966) (lf 66524816023577))) (node (node (lf 1171595) (lf 5436416009) (lf 974959) (lf 1171595)) (node (lf 1319067) (lf 66526426882133) (lf 138548666662936) (lf 1319067)) (node (lf 11812552870) (lf 66528037642343) (lf 1597530) (lf 11812552870)) (node (lf 103916399648939) (lf 112434676543674628493180980) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 14161436819) (lf 14027432139) (lf 3260709) (lf 14161436819)) (node (lf 53330676293657) (lf 549489738181656602) (lf 704547) (lf 53330676293657)) (node (lf 132504104607889) (lf 130307900334251) (lf 737358) (lf 132504104607889)) (node (lf 139101174472891) (lf 7986667575) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 106662426919046) (lf 106115490054304) (lf 8389615707) (lf 106662426919046)) (node (lf 6789122479188201341064) (lf 62127843434513) (lf 13087408144) (lf 6789122479188201341064)) (node (lf 12282290311) (lf 576514084792107040) (lf 13087752250) (lf 12282290311)) (node (lf 101717107957911) (lf 7449927759) (lf 16107044954) (lf 101717107957911))) (node (node (lf 11476787339) (lf 1679555) (lf 139104127525053) (lf 11476787339)) (node (lf 1286173) (lf 14832836821) (lf 10201096216) (lf 1286173)) (node (lf 12550758539) (lf 4353927053985891008550) (lf 12885688384) (lf 12550758539)) (node (lf 12416639129) (lf 4501537042520553046098) (lf 138553901154406) (lf 12416639129))) (node (node (lf 114910844559497) (lf 13490512009) (lf 8658067577) (lf 114910844559497)) (node (lf 1269911) (lf 66526426882121) (lf 13087506460) (lf 1269911)) (node (lf 1450033) (lf 16175145191) (lf 15435874371) (lf 1450033)) (node (lf 103366643826842) (lf 136355885498580) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 116558434312338) (lf 14832771277) (lf 3195205) (lf 116558434312338)) (node (lf 12953329821) (lf 53332555817045) (lf 105565330604086) (lf 12953329821)) (node (lf 133603213631667) (lf 129207784521898) (lf 16107044942) (lf 133603213631667)) (node (lf 138551351550138) (lf 66527500640313) (lf 138551351550138) (lf 138551351550138)))) (node (node (node (lf 11208351879) (lf 581699) (lf 8255332411) (lf 11208351879)) (node (lf 7969822190145161576584) (lf 131955422757064) (lf 9664462864) (lf 7969822190145161576584)) (node (lf 1450151) (lf 63229100089443) (lf 12483035194) (lf 1450151)) (node (lf 101167352135830) (lf 4722875450107926216752) (lf 827488) (lf 101167352135830))) (node (node (lf 86321394720907) (lf 1745101) (lf 139104060407996) (lf 86321394720907)) (node (lf 121508719763613) (lf 14832803989) (lf 10201284632) (lf 121508719763613)) (node (lf 128655344099466) (lf 127008828350631) (lf 133053792796736) (lf 128655344099466)) (node (lf 16711688377) (lf 134706483585203) (lf 138554169589866) (lf 16711688377))) (node (node (lf 7674638256168252833928) (lf 14564270217) (lf 8658034801) (lf 7674638256168252833928)) (node (lf 1318945) (lf 136903761928345) (lf 10469769244) (lf 1318945)) (node (lf 1450129) (lf 16712016073) (lf 16107044931) (lf 1450129)) (node (lf 35738222026781) (lf 8121147495) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10268893331) (lf 14832738445) (lf 3309923) (lf 10268893331)) (node (lf 88521223381137) (lf 68725718605901) (lf 12214517814) (lf 88521223381137)) (node (lf 133053390700723) (lf 139104396091627) (lf 737366) (lf 133053390700723)) (node (lf 4362592311) (lf 4722911483302723125304) (lf 4362592311) (lf 4362592311))))) (node (node (node (node (lf 9518817198302440800262) (lf 4722659250934311747632) (lf 136905574121656) (lf 9518817198302440800262)) (node (lf 12282159251) (lf 495439944778039310) (lf 3219847) (lf 12282159251)) (node (lf 1315106070263595042) (lf 139103053717661) (lf 128655075131446) (lf 1315106070263595042)) (node (lf 1499191) (lf 138554371817676) (lf 16107044950) (lf 1499191))) (node (node (lf 7305658333200028598407) (lf 1663171) (lf 68727732084797) (lf 7305658333200028598407)) (node (lf 10537361547) (lf 50033618214931) (lf 136349106503696) (lf 10537361547)) (node (lf 1450121) (lf 133056612294850) (lf 136351925076026) (lf 1450121)) (node (lf 35737953558553) (lf 132506789224625) (lf 16643981408) (lf 35737953558553))) (node (node (lf 9731956875) (lf 109964519030918) (lf 1007735) (lf 9731956875)) (node (lf 8117414157133615939724) (lf 531472590289027094) (lf 131951596797976) (lf 8117414157133615939724)) (node (lf 11879637135) (lf 127558852591782) (lf 704579) (lf 11879637135)) (node (lf 4501284810151336230938) (lf 133605831098546) (lf 138554706460786) (lf 4501284810151336230938))) (node (node (lf 12013723795) (lf 6241755211) (lf 8657838145) (lf 12013723795)) (node (lf 53330676293661) (lf 67626206978131) (lf 136349911810076) (lf 53330676293661)) (node (lf 12953460881) (lf 4501501009324950700074) (lf 16912449603) (lf 12953460881)) (node (lf 68723839311901) (lf 7986896951) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 1204363) (lf 106115557105825) (lf 1121530463204868280) (lf 1204363)) (node (lf 48932092846103) (lf 53331750412361) (lf 102264245534736) (lf 48932092846103)) (node (lf 1892519) (lf 138553297830044) (lf 138550679928886) (lf 1892519)) (node (lf 4353710855362368028694) (lf 7584211023) (lf 786522) (lf 4353710855362368028694))) (node (node (lf 110511187435657) (lf 630851) (lf 4722929499900524331068) (lf 110511187435657)) (node (lf 12550627475) (lf 14564368595) (lf 100065759117336) (lf 12550627475)) (node (lf 1908873) (lf 1892455) (lf 12885540928) (lf 1908873)) (node (lf 12953526455) (lf 132506990543024) (lf 131956831289446) (lf 12953526455))) (node (node (lf 1171591) (lf 14027399367) (lf 974911) (lf 1171591)) (node (lf 10805764239) (lf 53332287348809) (lf 100066027552796) (lf 10805764239)) (node (lf 11812552846) (lf 13282160193960349040712) (lf 786499) (lf 11812552846)) (node (lf 103916399583387) (lf 139104933028083) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 7748434236364146507923) (lf 14832738507) (lf 3326245) (lf 7748434236364146507923)) (node (lf 53330676293649) (lf 549489738181591066) (lf 786467) (lf 53330676293649)) (node (lf 1466419) (lf 129758144512202) (lf 786510) (lf 1466419)) (node (lf 139100906021021) (lf 2039929) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 9597689991) (lf 106115489988768) (lf 8389615675) (lf 9597689991)) (node (lf 7969714099905612644488) (lf 62128917192721) (lf 9664315408) (lf 7969714099905612644488)) (node (lf 15503646887) (lf 576514084792041504) (lf 12482887738) (lf 15503646887)) (node (lf 101717107859607) (lf 1974385) (lf 16241279066) (lf 101717107859607))) (node (node (lf 13624270987) (lf 1745091) (lf 139104597410012) (lf 13624270987)) (node (lf 3394471143134332141588) (lf 16443449557) (lf 13087473688) (lf 3394471143134332141588)) (node (lf 15772115115) (lf 128108608643271) (lf 126456722931776) (lf 15772115115)) (node (lf 16711622839) (lf 4501537042520552914994) (lf 131957099724906) (lf 16711622839))) (node (node (lf 6493974569610265067656) (lf 14564335817) (lf 8658067569) (lf 6493974569610265067656)) (node (lf 1269903) (lf 66526426882073) (lf 10469621788) (lf 1269903)) (node (lf 62126769446957) (lf 16712016103) (lf 15436636262) (lf 62126769446957)) (node (lf 103366643761306) (lf 138554908754132) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 116558702747794) (lf 15906513101) (lf 3293509) (lf 116558702747794)) (node (lf 10805780625) (lf 53332555817037) (lf 12214362166) (lf 10805780625)) (node (lf 133602945163411) (lf 1941613) (lf 16241279054) (lf 133602945163411)) (node (lf 138551150198940) (lf 4722911483303528562776) (lf 138551150198940) (lf 138551150198940)))) (node (node (node (lf 13355835527) (lf 614467) (lf 8255266907) (lf 13355835527)) (node (lf 7969822190145161560200) (lf 114912656949392) (lf 126453501706256) (lf 7969822190145161560200)) (node (lf 1515687) (lf 106994141370980030466244642) (lf 126456320278586) (lf 1515687)) (node (lf 101167352037526) (lf 4722875450107926020144) (lf 15435874400) (lf 101167352037526))) (node (node (lf 85771571798154) (lf 116561924391106) (lf 1056891) (lf 85771571798154)) (node (lf 121508719730829) (lf 16443416725) (lf 10201333784) (lf 121508719730829)) (node (lf 3288702989) (lf 127558852821190) (lf 136352327729216) (lf 3288702989)) (node (lf 136902151184537) (lf 133605898215603) (lf 133057014022256) (lf 136902151184537))) (node (node (lf 10134659219) (lf 1663051) (lf 8658034785) (lf 10134659219)) (node (lf 35736342732825) (lf 136354006204616) (lf 126454307012636) (lf 35736342732825)) (node (lf 1974449) (lf 1117024664621465800) (lf 16107724912) (lf 1974449)) (node (lf 68723839311931) (lf 8121147479) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 100615582834835) (lf 15906480269) (lf 3211625) (lf 100615582834835)) (node (lf 106113677893785) (lf 68725718605853) (lf 12214550582) (lf 106113677893785)) (node (lf 133053122240658) (lf 132507057873101) (lf 786518) (lf 133053122240658)) (node (lf 4228341815) (lf 136905641238745) (lf 4228341815) (lf 4228341815))))) (node (node (node (node (lf 1138823) (lf 4722659250934311747616) (lf 136905573990584) (lf 1138823)) (node (lf 12282159239) (lf 495439394686681102) (lf 83572547584016) (lf 12282159239)) (node (lf 1368103) (lf 139103053652125) (lf 131953610063926) (lf 1368103)) (node (lf 34638441930775) (lf 138554573168844) (lf 16241279062) (lf 34638441930775))) (node (node (lf 84122371432583) (lf 1728707) (lf 4722929499901061333084) (lf 84122371432583)) (node (lf 12550643867) (lf 133055135768770) (lf 138548129792016) (lf 12550643867)) (node (lf 1908913) (lf 827491) (lf 138550948364346) (lf 1908913)) (node (lf 66524816023607) (lf 132506990739664) (lf 16912449632) (lf 66524816023607))) (node (node (lf 9731956871) (lf 1646665) (lf 1007727) (lf 9731956871)) (node (lf 8117414155484147122316) (lf 1777753) (lf 133051108442136) (lf 8117414155484147122316)) (node (lf 11476983951) (lf 127008761233574) (lf 1597526) (lf 11476983951)) (node (lf 4501284810151336165402) (lf 2007157) (lf 138555109113976) (lf 4501284810151336165402))) (node (node (lf 14161207443) (lf 6241787981) (lf 3162371) (lf 14161207443)) (node (lf 35736342700049) (lf 50033349713947) (lf 138548935098396) (lf 35736342700049)) (node (lf 16174817457) (lf 4501501009324950503466) (lf 16913031292) (lf 16174817457)) (node (lf 95509714816837451367415836) (lf 7986798679) (lf 95509714816837451367415836) (lf 95509714816837451367415836)))) (node (node (node (lf 1597579) (lf 869298094524989600) (lf 8389615731) (lf 1597579)) (node (lf 3246879176145877778452) (lf 62128917192783) (lf 105562780467216) (lf 3246879176145877778452)) (node (lf 12282290311) (lf 53332555800657) (lf 105565599039546) (lf 12282290311)) (node (lf 4353710854812276670486) (lf 7449960551) (lf 15435874394) (lf 4353710854812276670486))) (node (node (lf 900803498022609030) (lf 11953940565911115726914) (lf 139104664527069) (lf 900803498022609030)) (node (lf 12550627467) (lf 14832804051) (lf 102264782405656) (lf 12550627467)) (node (lf 1044936280432230536) (lf 4353927054535982596166) (lf 12885606464) (lf 1044936280432230536)) (node (lf 106115288719513) (lf 132506722107568) (lf 133056342933606) (lf 106115288719513))) (node (node (lf 1187857) (lf 14564270279) (lf 909375) (lf 1187857)) (node (lf 1319063) (lf 66526963769431) (lf 102265050841116) (lf 1319063)) (node (lf 11812520078) (lf 136905372803303) (lf 1597536) (lf 11812520078)) (node (lf 102816351084699) (lf 136905641320661) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 86321931657363) (lf 15906480331) (lf 3277117) (lf 86321931657363)) (node (lf 10805813401) (lf 549489187821797402) (lf 16912449571) (lf 10805813401)) (node (lf 63225878470707) (lf 129758144512170) (lf 15435874382) (lf 63225878470707)) (node (lf 139101174472861) (lf 66528440164409) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 11208302727) (lf 106115221553312) (lf 8255332459) (lf 11208302727)) (node (lf 7969822190145161576596) (lf 132505178579089) (lf 9664380944) (lf 7969822190145161576596)) (node (lf 15503515783) (lf 576514084523606048) (lf 12482953274) (lf 15503515783)) (node (lf 100617327796375) (lf 62129856716849) (lf 16643981402) (lf 100617327796375))) (node (node (lf 11476885643) (lf 1679561) (lf 139104597409980) (lf 11476885643)) (node (lf 3394471143134332141580) (lf 14564368533) (lf 10201186328) (lf 3394471143134332141580)) (node (lf 15771984011) (lf 128108608643239) (lf 128655746220096) (lf 15771984011)) (node (lf 136901614297241) (lf 4501537041969656250418) (lf 133056611369066) (lf 136901614297241))) (node (node (lf 7674566190327676371080) (lf 15638077641) (lf 8658067553) (lf 7674566190327676371080)) (node (lf 1237135) (lf 66526963769369) (lf 10469687324) (lf 1237135)) (node (lf 62126769446929) (lf 136905372803273) (lf 15704342595) (lf 62126769446929)) (node (lf 102816283967642) (lf 138555110105300) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 1237015) (lf 14027432077) (lf 3342661) (lf 1237015)) (node (lf 12953329817) (lf 68725987057755) (lf 13087719478) (lf 12953329817)) (node (lf 133603213598867) (lf 68727060930667) (lf 16643981390) (lf 133603213598867)) (node (lf 138551351550108) (lf 4722911483303528562744) (lf 138551351550108) (lf 138551351550108)))) (node (node (node (lf 11208417415) (lf 680003) (lf 8255266875) (lf 11208417415)) (node (lf 1269787) (lf 1728595) (lf 128652524994576) (lf 1269787)) (node (lf 1368201) (lf 133606435250403) (lf 128655343566906) (lf 1368201)) (node (lf 100617260679318) (lf 4722875450107657584688) (lf 15704342624) (lf 100617260679318))) (node (node (lf 112159850864778) (lf 1630279) (lf 1056887) (lf 112159850864778)) (node (lf 6936696433977169445004) (lf 531473140380483654) (lf 10201374744) (lf 6936696433977169445004)) (node (lf 7315365933) (lf 127558852821158) (lf 138551351017536) (lf 7315365933)) (node (lf 16711622809) (lf 134156727894226) (lf 136355548954736) (lf 16711622809))) (node (node (lf 10403094675) (lf 58829979639883) (lf 8658034753) (lf 10403094675)) (node (lf 53328528777241) (lf 119311240331416) (lf 128653330300956) (lf 53328528777241)) (node (lf 12953460881) (lf 1925227) (lf 16241942642) (lf 12953460881)) (node (lf 68723570860061) (lf 8121147447) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 10268893319) (lf 61028331806795) (lf 3285391) (lf 10268893319)) (node (lf 106113677893777) (lf 68725987057749) (lf 12214599734) (lf 106113677893777)) (node (lf 133053390676114) (lf 139104127639757) (lf 827478) (lf 133053390676114)) (node (lf 1581121) (lf 136905641107641) (lf 1581121) (lf 1581121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1726147838d0501 0x172e1c5838d0add 0xcba2e6c2550479 0xd2c2d245cf87b6) (w 0x173c2d245d18b3a 0xc7c19e45d38b3a 0x175e21084508bab 0x67c2ecc11d0335)) (q (w 0x7ec0d381888bb7 0x894114836c8bbb 0x178607683168bbf 0x16742e8838b0ba5) (w 0x178e09a81508ba7 0x7422f2c289062d 0x3a418b45e782e6 0x107420f85188bd3))) (q (q (w 0x7e40fd84f08bd7 0xf6c1ee85808bdb 0x16c41f385888bdf 0xfac28545f18bde) (w 0xf7c27d45f387ba 0xc5a2fac5f30b12 0xfcc1cf45f7859e 0x4a1f9c20b062e)) (q (w 0x77410245f982ee 0x17ee1a583fa840b 0xcfa2fec37b074d 0x14d41a785ff822a) (w 0x180629e853909e6 0x149a301c3cd0785 0x143a302c53f03d2 0x181630281ef03da)))) (q (q (q (w 0x4a303c5470025 0x182e27b86098096 0x822304c5670c11 0x104c293460d83f2) (w 0x7b42d3460f8a32 0x11642d346118a36 0x18562a580128c27 0x4a30bc52b0025)) (q (w 0x144c00946198a9e 0x18760fa82128c37 0x11b4117846908ed 0x162c1ee85c68c3f) (w 0x14bc1f584f28c43 0x189627b80128c47 0x14bc27d81a70b11 0x18a61f5850c8c4f))) (q (q (w 0x142a315c115033d 0x18b627f84fb059e 0x1692317c1270809 0x66a318c57d07ba) (w 0x103c2154633836e 0x414234846c8c6b 0x11b61e6840688d3 0x74a31bc1210815)) (q (w 0x7ac109463983d6 0x2bc05686148c77 0x18fe09a814a8c7b 0x190629681fb09f1) (w 0x13fa321c13506e1 0x14ea322c53303f6 0x14f2323c53d07b2 0x14ea324c4f307be))))) (q (q (q (q (w 0x842325c52f07c6 0xf341e0464d82c2 0x194618f836e8c9f 0xbaa329c31f0789) (w 0xf3420146558546 0x115c22985a48caf 0x116c23085a48cb3 0x14cc22e853c8cb7)) (q (w 0x119422f85a48cbb 0xd4c1a2465d8cba 0x1174285465f821a 0x10842c8466189fe) (w 0xd122f5c5eb0a3e 0x4540a84663822a 0x16bc151858e8ccb 0x88c11483468ccf))) (q (q (w 0x15a41c985808cd3 0x19b62a180128cd7 0x19be2ce845d0b61 0x424338c159029d) (w 0xf9c1f085868ce7 0x168422e85be8ceb 0x5c40cd465b8cb6 0x95412c83ae8cef)) (q (w 0x169c17e858c8cf3 0x5bc0e2467b89b6 0x19fe13a83848cfb 0x4ac340c3af0752) (w 0x1a1616b83f88d07 0xfda233c48308cd 0xadc03a44838692 0x1a1e0928092856f)))) (q (q (q (w 0x10a2344c3770859 0x54c104468b878e 0x1a3e0b6818a8d1b 0x632348c1d9040d) (w 0x54c1054693820e 0x6940d384c88d2b 0x1a660fa82108d2f 0xdca34dc1a907f1)) (q (w 0x82a01ac033006a 0xdec1b7469d834e 0x6260b781888d3f 0x1a861e381d90871) (w 0x10e2351c37b0869 0x46c0a646a5878e 0x6a407b84b88d4f 0x822354c1850c4e))) (q (q (w 0xf1c1fc46ab83b2 0x1abe03c818a8d5b 0xfea358c3c90af1 0x7ac21c46b38692) (w 0x1ade16a83fa8d6b 0x63a35cc3c707ed 0xddc1ce46bb80ee 0x1afe1a583f68d7b)) (q (w 0x1b061d381270759 0x100a361c3c90765 0x5bc1da46c587aa 0x1b261a4840a8d8f) (w 0x101a365c34b0735 0x102a366c4030256 0x4dc0a846cf824e 0x1b4e25a80128da3)))))) (q (q (q (q (q (w 0x8bc002846708e1 0x8540918212800b 0x11c60b9819e88cf 0x75a36ac34b073d) (w 0x187c08246d782e6 0x1b6615a84348c3f 0x135a36dc3cd0869 0x14fa36ec57b0142)) (q (w 0x91236fc45708ca 0x8ec18646e1849e 0xa5418b430b8616 0x1b8e15c83be861b) (w 0x1b96224843d040d 0x10f4373c2d10625 0x1bae0b983c48dd3 0x1142376c3d908a1))) (q (q (w 0x9341a246ef88ae 0x117c10346f184ae 0x13f415184fa8de7 0x1bde0b383a88deb) (w 0x1be61c6828f0505 0x10441c4837706c5 0x1bf61a783ae8df7 0x1237fc0fd0425)) (q (w 0xda2002c2a50542 0xa4418b42a184be 0x1c0616b83fa854b 0x1a9c0a847038696) (w 0xe6614783988d4f 0x362382c0790585 0x1dc161470781ea 0x1a3e34783c28e13)))) (q (q (q (w 0xc4a385c2910505 0x4e436b470d85f2 0x1c4617b83128e1f 0xb0a389c1ef0425) (w 0xbdc21347158482 0x1c6618183128e2f 0x43c38dc1b30339 0x1bfe0f486fe821f)) (q (w 0x114223bc477045d 0xd2c2e7471d882a 0x1c8607582068e3f 0xa2418a472383ba) (w 0x1c9e20984508e4b 0xc42394c3a30805 0x904140472b85ee 0x1cbe0d4818a8e5b))) (q (q (w 0x1cc60ef80a10389 0x1a6a399c1b7080d 0x774216469b85aa 0x8c010819c885b) (w 0xe6623083988e6b 0x67239bc241057d 0x47420547398246 0x1cf61aa833f0e77)) (q (w 0xcf419f80230489 0x1cfe1a784028047 0xc523a0c2f705d1 0x37c189474385ee) (w 0x11d623a822e8e8b 0x81a3a3c3d7077d 0xa5c1d6474981ba 0x108405082ec8e97))))) (q (q (q (q (w 0x1d3e09881c28e9b 0xbee1bc82fb084d 0xde605381e903a5 0x1d2191c2290645) (w 0x89c154407580c2 0x90e11182428553 0x982122c2230489 0x89c1534261844a)) (q (w 0x1b8611186e0854f 0xf2a1a6c3290699 0x40c18e43cb8656 0xc7602586d08207) (w 0x812087c083021d 0x1aa42c4420583f2 0xc36230830c8d53 0xba2368c4130ddd))) (q (q (w 0x87c00247518826 0x1c0e22e8702800b 0x11423a9c2d10e09 0x7e4391475587d6) (w 0xfce22f83f28e47 0x8ba082c46b0209 0x412117c48508e6 0x11e423a410588fe)) (q (w 0xc9c110810288d7 0xc9e11483208207 0x4a239c2290025 0x157c00944758aaa) (w 0x11fe2ae801288f3 0x4a242c4d30025 0x156400947578ac6 0x1d6e24980128eb3)))) (q (q (q (w 0x1772102c4590409 0x115c38845dd87be 0x1c0e1ed87028ebb 0x11aa3a9c3eb0ea5) (w 0x1cb23afc2d30596 0xf02396c38f04be 0x1d861df82a900d6 0xba23b1c41d08a1)) (q (w 0x92430f476584be 0x187e0ee860c8493 0xb023b3c25f05dd 0xabc371476980f2) (w 0xf0415883c4855f 0x1d8e1c887628dc7 0x81a3b5c39108a1 0x29c0e9476d8356))) (q (q (w 0x78e0f184688edf 0x1dc6043808508e5 0xeb23b9c0670551 0xa7c1e147758d2a) (w 0x1dde00480b08787 0x1de60ba80850335 0x1dee1a7868d075d 0x1a2a3bec1eb0875)) (q (w 0x97c3a8468b83b2 0xecc1b084268ea3 0x284175436185d2 0x1e0600d80128eff) (w 0xfe23c1c38d08a1 0x1cda350c2070d42 0x97c14047378546 0xe0c21a47858722))))))) (q (q (q (q (q (q (w 0x8a3c4c3d10f0f 0xf1c203478b869e 0x1e3e20c82e88f1b 0xc423c8c26d06d9) (w 0x1e4e22882e904fe 0xc1618283070479 0x1b62183c1110e35 0x95c1d446d98566)) (q (w 0xc7c1b6471b875a 0x18360a9860c8f2b 0xfd41fd81810795 0x99c13282808303) (w 0x11f41a683f484cb 0x9c402b422f845e 0xd1c128833e80af 0x99e147831684a3))) (q (q (w 0x75a138c1eb03a9 0x9642fe434d82fa 0x9742e443cb84aa 0x2ae05581d488fb) (w 0x6623cbc2410e09 0x97c141479982e6 0x1e7618183148f37 0x1dea0b5c16b042d)) (q (w 0xa3c18a477b8e4a 0x1e860d882108f3f 0x21c08c817f033d 0xcf412780228f47) (w 0xb6c16c823c8f4b 0x1ea60de82168f4f 0x173615982730b99 0x1eae11c83570d89)))) (q (q (q (w 0x7440ea806902f9 0x1ebe0b8819e8f5b 0x102a3d8c0ed0629 0x102a3d9c355036a) (w 0xdec1ac83a90246 0xcd619a836c8f6b 0x1b823dbc289075d 0x27c06c47b98042)) (q (w 0x1cde1f087368f77 0x74a3dec1dd0ef5 0xdf411e47bf82e6 0x1f0e15182be8f83) (w 0x8f23e2c2d10ed1 0x38c18a47898f12 0x1b6416e47c7852a 0x18d23e4c37b0796))) (q (q (w 0x8e418446358792 0x5560aa84688f97 0x8f2234c1eb03a1 0xf2e1bd83cb0db2) (w 0xb723e6c123075d 0x8523e7c2370476 0xd4c37b47d181e6 0x1f560bb81d68fa7)) (q (w 0xeda3ebc23f0585 0xf1c1da47d982da 0xd540df840a8fb7 0x11ac24081808fbb) (w 0x11ae11d83828303 0x1142240c2a30581 0x17e40e947df8be2 0x1f8e1f187c28fc3))))) (q (q (q (q (w 0xbb2201c42f0805 0x6ec20547e585f2 0x10d41fe83a68fcf 0xad41ea43a78702) (w 0x674042817e87ab 0x110c18947e98332 0x7c03380128fd7 0x53c08b83208fdb)) (q (w 0x10742824321826a 0x14141c884f88fdf 0x1fce09981d48fe3 0x142a3fac0a30c49) (w 0xbe418a47f78356 0x1fee09a81d68ff3 0x1d723fec31709fd 0xbdc27e47ff85ae))) (q (q (w 0x1af61c486bc9003 0xc5a3fac0a50fe9 0x4e40eb480385a2 0x201e0ab8208900b) (w 0x1a22404c41509e1 0xa4424546898822 0x19e40b183111017 0x141c27f8441058e)) (q (w 0x3ac152480d871a 0x5840b184f30916 0x1e9c25684ff0cf2 0x8dc22082c709ee) (w 0x8ba407c38d0a0e 0x112c220830105fe 0x13d427f838d0726 0x203412382c70a02)))) (q (q (q (w 0x1434407850b0792 0x9541c685070bfa 0xe4428285d50a12 0x96412783930a06) (w 0x1e4c27c422f89f2 0x113c22082f70dea 0xb1c27f844b088e 0x1a8a123c4fd0a12)) (q (w 0xd3c1fe83230f22 0x17f41bd83cb0f92 0x1fc427b82470a1a 0xbfe1c984f8848f) (w 0xc0615a82ad077d 0x194217fc2ff0a05 0x8f41be83ad0282 0xbfc18f83470602))) (q (q (w 0x1fc411784f7048e 0x141c1c684f8848f 0x11c0a74247848e 0xbfe220872a808f) (w 0x14061a281410751 0xdc4280834f05b9 0x8bc11d827504d6 0x141c1c98503048e)) (q (w 0x200418842dd871a 0x13fc28682890882 0x91c2e682c70d46 0x8f415a838d0a0e) (w 0x91e27b822f05ba 0x75216ec1630299 0x91c27c4501826a 0x175618f8300848f)))))) (q (q (q (q (q (w 0xcde19b83a5029d 0x542123c2470fe1 0x58c0a743a58276 0x122c14885e08ca3) (w 0x17860b0816309e6 0x141c22082c7075e 0xcfa395c4f9071a 0xcec0114791821a)) (q (w 0xa740b18049029e 0x91c11784f70e56 0xe3428383930a06 0x74370422f89f2) (w 0x178419c814f0e57 0x91c22082c7045e 0xe3428383930a06 0xdf41d6422f89f2))) (q (q (w 0xe44282838d0a0e 0xe3428384410bc2 0x178419a83a88673 0xdf4123833904d6) (w 0x140c1c68507045e 0x13e41c885050726 0x8be27f82c70882 0x1892123c2ad0ee5)) (q (w 0x98219ac0af015a 0xce61b9836f04de 0xb86170823905c5 0x594171c1b9042d) (w 0x1dce0bb81d28bc3 0x52a3c9c0f9042d 0x1a40e847f1821a 0x124405480d83aa)))) (q (q (q (w 0xf8c240480b89f2 0x141c149848a901f 0xbb612f82ec9023 0xe7a409c31906d1) (w 0x1a4c1a3481582ae 0x205e135829c8d27 0x4a40cc1a5040d 0x5e41e2481b80ca)) (q (w 0x207e18d8332903b 0x6721a6c1330699 0x3ac25d4821822a 0x209612c83449047) (w 0xc22413c6270415 0x20a621c843704f2 0xe6e20583490735 0x20ae00d801d068d))) (q (q (w 0x20b604380850c0d 0x6740cc80871035 0x1f0633c87c0905f 0xc04418c3cd0ec1) (w 0xdca419c3cd0d9a 0x2052137c36f04de 0x20561c684630526 0x20d62bc875d0ad5)) (q (w 0x7da41bc2410509 0x14c2060c0c1042e 0x118413348398eba 0x1f161f587c49077) (w 0x10121ccc38d0731 0xfac2bd483d8246 0x11f41b9483f89fa 0x1f9622487e488fb))))) (q (q (q (q (w 0x210628c81fd09f9 0x210e099804b0299 0x1e02422c4430629 0x1e060a6814b0062) (w 0x7523f2c25f0fc9 0x20343c04847815e 0xa8c1da484983aa 0x213614986bc9097)) (q (w 0x10ec21b82b907a5 0x2136221884c909f 0x21461e086e307ad 0x214e025804d0c2d) (w 0x215629782cf0a65 0x14ea42bc2910629 0x216629685310e6e 0x113c22682410665))) (q (q (w 0x2b4057861690b7 0x45c0fe850f10bb 0x1e6a42fc11509e6 0x218e22788618522) (w 0xd1c0cf81750649 0x14ac0fe84f310a6 0x219e128824490cb 0x14ba434c31f068d)) (q (w 0xcfa435c5350482 0x48c0a7486d863e 0x21c6120852c90df 0x47443748738a5e) (w 0x21de08e814a90eb 0x21ee09a88798246 0x6cc27981fd0a1e 0x97c143487d8372)))) (q (q (q (w 0x21fe2248654850f 0x220602188630c81 0x1243208861091d 0x21d4299844f0086) (w 0x6e40d9887d0a6e 0x16ea430c1b90a62 0x21d62cc857910c6 0x122a43ec2f910ad)) (q (w 0x10c024850510c6 0x4740a5814f026a 0x13e40fc84f10246 0x6cc43081fb09fa) (w 0x21840fd81b309fe 0x220e091814c90c3 0x221614882950ae5 0x139e17b82f909cd))) (q (q (w 0x53a43fc2f910fd 0x1c0c29c4887809a 0x222e14982849113 0x13ca152c4430549) (w 0x22362f6850f03fa 0x223e28d82f9099d 0x852448c37b0751 0x12c3ad4893839a)) (q (w 0x75a44ac04d0092 0x110c3864897828e 0x211614888449133 0x226e29b81fb0a09) (w 0x182a44ec2f70a19 0x227e026885303f6 0x167c2b682870b19 0xc0c2cc4287889e)))))))) (q (q (q (q (q (q (q (w 0x15d2273c4e709b2 0x110c1fc46b18d62 0xf3421b48a1889a 0x229618d85029147) (w 0x102453c2410a05 0x10602a805904ee 0x22a62278443073d 0xade04d82b70125)) (q (w 0x85a455c07f0052 0x22be0dc88ad82b2 0x564458c1bb042d 0x22d6014809a9167) (w 0x130a45bc2790705 0x12a425e84b70fca 0x22e610988610976 0x14b429b82f905d9))) (q (q (w 0x112429984d10a62 0x27c09a81cd1172 0xbb4085815085db 0x12c2176c1fb009a) (w 0x7c03f814f02b2 0x1340fd82ed01b2 0x54400b82b685db 0x243f2889b026a)) (q (w 0x13e406c809f10c2 0x1fc27f84cd09fa 0x42c0a742b7809a 0x218445682b69173) (w 0x13f215bc2ed095a 0x12424584ff1102 0x1892176c861115a 0x36403d814d0266)))) (q (q (q (w 0x1fc419148bb866a 0x4d43ea8339117b 0x12c30582ed1136 0xcd443088ad1176) (w 0x75c030868685db 0x50c305807b1177 0x542305c33510c2 0x1ec31281330236)) (q (w 0x12b4176860b01b2 0x1a9a176c2b7066a 0x22b430b460b8266 0x1ec06c48bf8c16) (w 0x218445f88c1815a 0x213431d8608917f 0x50c23f83390eb2 0x19b410b815302c2))) (q (q (w 0x218444f889508e6 0x50c45d46098096 0x123c071887c8c77 0x134429985310a5a) (w 0x2b403d863b042e 0x218445f80490c12 0x218c25e46098886 0x75c09a84c30976)) (q (w 0x121c05684b70086 0x72c43b487d8092 0x56410b887d042a 0x1824258804b0da6) (w 0x21de15b82ed03f6 0x30443ec11d029d 0x7ac01e830b02b2 0x36402e806503a6))))) (q (q (q (q (w 0x1b4a01ec00d015a 0xbb40fd86090c16 0x85a060c877056e 0xf40af88bb90fa) (w 0x182425888770182 0xf615b82ed03f6 0x12c4060c1e908cd 0xade01e84ad03f6)) (q (w 0x14d4176c2910e59 0x19042978531091e 0x122c07682a48c13 0x4d444d860903f6) (w 0x47c096814b068a 0x1b8410b86450c82 0x24c04b863b058e 0xadc430807b00de))) (q (q (w 0x124026803d014e 0x5640f4820e8c13 0xf4304889f041f 0x14aa304c2b710c2) (w 0x189400988ad03f6 0x230406c860b00fe 0xadc4308609014e 0x21cc161403d807a)) (q (w 0xb4409383450a6a 0x229c16142b78a5e 0x13e41688127068a 0x53c15b81fb09f6) (w 0x1dc0448021003e 0x113444f80d90c8a 0xade053803d0116 0x182610a814303a9)))) (q (q (q (w 0xce215bc0c1056d 0x218c3ac863b826a 0x19b423986190c2a 0x10c026804b112a) (w 0x22400f867090ef 0xf4045887701b2 0x14d40fd850290ef 0x22fe16887ea914f)) (q (w 0x22fc27d48c38a5e 0x230e32288c303f6 0x231626681fb09a1 0x14c4463c2f91185) (w 0x231c27e48c98c8a 0x231406f88c903f6 0xf443b88c78c8a 0xb443864877856e))) (q (q (w 0x231c01e48c981be 0x4d41b948cb856e 0x233e0ac8780919b 0x167c2a788d1826a) (w 0x134c46884de91a7 0x151c468858289a7 0x4d400588ce91a3 0x2344464863d0b22)) (q (w 0xf0a269c8d309a6 0x110c26943c3878e 0x232c43b82b7007a 0x232616a870489a7) (w 0x1e02467c1591195 0x232c43b88cf1126 0x1f942a148938016 0x134c04f80130a9e)))))) (q (q (q (q (q (w 0x224c30a82b7090a 0x85a15bc877015e 0x7ec29844d3823a 0x22ea449c4fd10ef) (w 0x231e01e88c702b2 0x232e29f81fb0a19 0x233e32280e91185 0x234624581fb091d)) (q (w 0x21de40082f710ed 0x14bc43982d10585 0x43445388c301d6 0x233c468815b029e) (w 0x7b432288cb10ee 0x1940e988c706f2 0xf422680d900ee 0x232a43bc2b7015a))) (q (q (w 0xa4444984430e86 0x12446880e90c82 0x7b43fc88c48e87 0x224c221813503aa) (w 0x1fe4440889a8ff3 0x224c14880e90e86 0xf432088d10c8a 0x21dc02482b7015a)) (q (w 0x9c40a182148c83 0x2b4304474383d6 0x139e273867a8c13 0x167c2d086890b4d) (w 0x164c32f858e8cf7 0xb0c344823f0482 0x13f42bd807905a2 0x110c2c8856b0b32)))) (q (q (q (w 0x1a042b947f9889a 0x110c431812b0d12 0x220445f85829103 0x128243ac0e910ea) (w 0x97c37c812b0d02 0x1fe443a849f092a 0x4ac340867a8df3 0x10c01e84430df2)) (q (w 0x18240ec87430092 0x85c15b80ad026a 0x139c43b81430c82 0x18240f480ad0e86) (w 0xf632082b710ee 0xf432084d30295 0x10e201ec64102b2 0x11a15bc437116e))) (q (q (w 0xe8c14d46098216 0x53a320c27504ae 0x19ee40d8019003e 0xc2237cc19d0332) (w 0x9ce15c830504e6 0xa72184c1210809 0xcc09d429d8476 0x47443c8743829e)) (q (w 0x7ac10847f98246 0x10dc139843a90eb 0x22061a783a884e7 0x21d23bfc4210efd) (w 0x119439048b78376 0x22fe15183b68e43 0x8f2461c1bb0809 0xd5419f48c78532))))) (q (q (q (q (w 0xcfc093814e919f 0x2356178843a91a7 0x19642d3845d0b8d 0x1b7c30985328cb3) (w 0x149416a84ae8c27 0x13fc16884fa8dbf 0x235e0fe84ad03fa 0x236636982d50ead)) (q (w 0x236e16782d50979 0x236c26482d10b49 0x15f416b84b891bb 0x237646e858911bf) (w 0x564470c1ad042d 0xb4429948e391ae 0x12c4473c52f11cb 0x5fa471c1f911c6))) (q (q (w 0xcc20bfc3bb00d6 0x7e429943bb8482 0x7e4258852f05a2 0x1dfe17c877e91d3) (w 0x16ea475c4e50b4a 0xb442b448ed84be 0xb4426148ef896e 0xb442d148f18b3e)) (q (w 0x34433948f3898e 0x235e47488e311ae 0x672019c0330295 0x23a604088e38212) (w 0x22b247ac861111a 0x23d447bc86101ee 0x53a46bc8d70382 0x9f401f40338066)))) (q (q (q (w 0x101415a87c084fb 0x53a15ac40b0d02 0x1a023e0c1270242 0x21433b48f586b2) (w 0x23e605787f28cef 0x23ee108814103a9 0x151c03c82d10e29 0x21dc23a80f70da6)) (q (w 0x150c084810d09ee 0x21de22680130c32 0x23f6163840b11b9 0xc9a47fc1210fd6) (w 0x23f43cb4901821a 0x12f42ce857d0ada 0x43447f812109fe 0x3cc07b81eb09ce))) (q (q (w 0x19dc06c88fb01b6 0x1e5e43b844d015a 0x23e406c820d1085 0x4743cb420d815e) (w 0x1d40cd420d841a 0xb4425a8861012e 0x1bac2af87c3058e 0x19b41208227046a)) (q (w 0x4c30c84730c0e 0x2bc31e80ad08ea 0xf406c8115014e 0x4243124797889a) (w 0x1f0e008852b03f6 0x13e42848241103d 0x21de227844d09f6 0x7ec439881f0a75))))))) (q (q (q (q (q (q (w 0x229c09a889b10ee 0x17e408d810d029a 0x207e083844f089a 0xea429c828f0e59) (w 0x229c090836706ea 0x14bc322844f0892 0x434449852d04be 0x4d444d81410262)) (q (w 0x141a43bc67703ae 0x1cb4144828f075e 0x13e40868121114e 0x191443b81fb09f6) (w 0x4d444d81411126 0x19dc40f867703ae 0x32c10687c30026 0x46c421420d8f2e))) (q (q (w 0x11243b3420d841a 0x1d9c31d85588ecf 0xcd4375855f0546 0x181c0fd82270a86) (w 0x2b442e801308e6 0xcd604f80af0c7a 0x14ba106c11d0419 0x83a3cbc4fb03f6)) (q (w 0x17d422841bd837a 0x76c0728208841f 0x1ec03f86248f87 0x8dc11d82de8c4b) (w 0xc9611483248477 0x17823f6c2270fd9 0x236c46f41018202 0x6f607e81bc8bc3)))) (q (q (q (w 0x187a312c0810c49 0x115435e481f88b2 0x18d622986348d7b 0x1cc2344c4550d11) (w 0x11843cf47318826 0x1c8e22b87228f3f 0x1a6a3d1c0090f45 0x114c376469b87d6)) (q (w 0x21de23087828ddb 0x1db244dc4590855 0x7e438e476d88ba 0x237e22e83168e3b) (w 0x1a4a3bac45f0ee9 0x7e43de469387be 0xdbc01c82608f7b 0x341a6403986da))) (q (q (w 0x22ae00488aa869b 0xa82376c40f0dd9 0x115c3ce48f98722 0x187e232861e8f3b) (w 0xc823b6c0eb0ed9 0x116438e43218016 0x1ef623287bc8e3b 0x1c7a3bdc4650ef5)) (q (w 0x36c3fe471f8716 0x1ff60fe88d70886 0x85427e81ef1139 0x37c24584cd02be) (w 0x2184456489d81d2 0xc4418b889d095a 0x235c22187fd09fe 0x1ff60fe81c1111a))))) (q (q (q (q (w 0x20423bbc0070eed 0x13fa408c15f02c2 0x22760fe87fd051e 0x227428387c1075d) (w 0x7f40e0888d1022 0x7f427c87fd0512 0x204440584fe9023 0x23840fec1fd0ffa)) (q (w 0x202e22187188ffb 0x20462bc8291094d 0x2276244829109a9 0xebc470c0d10f81) (w 0x52a3fec7fd0512 0x4430b47438e86 0xa4429948fb801e 0x240e02487c091ff))) (q (q (w 0x14cc2968291091e 0x1ede3db87fd03f2 0x21cc3fec7e30a61 0xea41b5833f0a6a) (w 0x5d4297853b0256 0x235c0a5882f033e 0x214006801103f2 0x110c188490583fa)) (q (w 0x24261358260920f 0x24160fe81091209 0x7f4485c109029d 0x113c41b8534921b) (w 0x243429680430f6e 0xc94128490f83f2 0x21940cf824502ea 0x7e4486890f022a)))) (q (q (q (w 0x24140fe80850012 0x14ca128c1f90a5e 0x110c06c80db062e 0x90438481f911ae) (w 0x14d43db88d7089a 0x185c01b852f022a 0x7f40a6814f0226 0x14b40fc825110a6)) (q (w 0x1134161425183f2 0x1ede33981fc8e13 0x34410b486584a2 0x15e412085b2920b) (w 0x336066819c921b 0x7f40d68109042e 0x672128c25110ca 0x3cc0fa48658032))) (q (q (w 0x6c4488c217121f 0x20de41b852e9227 0x7041e6891303e5 0x6d4202491383fa) (w 0x1de4429491583fa 0x244c48a812b0f82 0x53a48ac1f903fa 0x6c410b8309019a)) (q (w 0x3360fe8913122a 0x244e3bc88531215 0x24560428175033d 0x6d4489491790a6) (w 0x7e40fe80cd0f42 0x3340da87e8819b 0x20da3d0c1fd0382 0x45429a81f9089e)))))) (q (q (q (q (q (w 0x12424782930086 0x7e429c81fd0a5a 0x14ba3d0c2510f42 0x45429a88730ffa) (w 0x235c29d87a1029e 0x33606681fd03f2 0x6c410b80d10f6e 0x185a066c1fd019a)) (q (w 0x53c0a68113006e 0x14d23d0c06910a6 0x66c42f81a10bf6 0x235c2268443033e) (w 0x94429c87a10a7a 0x1e860fc81fd019a 0x23ec30b80370f01 0x7f43d08087010a))) (q (q (w 0x21c438447a183f2 0x214c0a781150a6a 0x235c03b80850a5e 0x14ca384c1f903fa) (w 0x110c06c80db04ce 0x14b4128853911ae 0x99e0fc87a10e12 0x45429a834b0775)) (q (w 0x7e4227844d020e 0x3a415243bb83fa 0xeec37c88610962 0x7f446b852f0a66) (w 0x4402580cd0a7a 0x99c024848f10a6 0x9440fc85390a5a 0x99c0d6819c84cf)))) (q (q (q (w 0x21400943bb83fa 0x53c01983bb0032 0x4ba1ddc1fd0cd2 0x124040835d005e) (w 0x66400c881b0462 0xbe019814f033a 0x1d5c23f85fb08e9 0x1134221804d06bb)) (q (w 0x684066825111ae 0x334128802f122a 0x7f41dd8033029e 0x113422185fa805f) (w 0x99c0d681fc819b 0x7f40e0802f0fd2 0x9462268714805f 0x12c0a6803701b1))) (q (q (w 0x7f4084802e84cf 0x126c149856c805f 0x17ee39b858c8777 0x1c4a157c2af0ec1) (w 0x235c48346f981e6 0xbc0a988a88e13 0x20bc08980128e27 0x21404380128e2b)) (q (w 0x1ede0fc852c8f43 0xa3c3db815f0929 0xeec3fec02f052a 0x20dc0af8532906f) (w 0x1ff63fe802f03f2 0x112441bc2a305dd 0xdbc137838690bf 0xdbe3fe871284df))))) (q (q (q (q (w 0xd1a389c30d0b39 0x1ff4396486790ce 0x21ce091802e90e3 0x18ba384c7fd0e11) (w 0x21c47d462f879a 0x50409b819d105e 0x11f431783229153 0x90438482f70a7e)) (q (w 0x14bc43885371152 0x7e40fe802f065a 0x7e429887b70a66 0x97c409886688fb) (w 0x7f408a844f0892 0x14b409881f90a6e 0x21c025831d0cca 0x4543348821105e))) (q (q (w 0x7e4298847d0a6a 0x21cc0fc853d03fa 0x1634407857c88fb 0x56423e47098b46) (w 0x564017447d805e 0x208436a85348f6f 0x7f40fc844f0886 0x1edc3fe802f02a6)) (q (w 0x1b56017812308fa 0xd2c29a87d70cc5 0x235c226836f0692 0x1b54297847d00ee) (w 0xbc0ac81f903fa 0xdbe192886683fb 0xbc0fe815d0a71 0xbe017815903f2)))) (q (q (q (w 0xd9a0fcc2d71141 0x110c38041fd84be 0x18c0e9447d889a 0x1c0616787ea8dab) (w 0xea23dbc37b0ef9 0x1acc1d747fd86d6 0x21c60b988509027 0x1d5a439c2d504a1)) (q (w 0xc6c1db48a1901a 0x416082846e9153 0x11be0dd81590421 0x1a2246bc1351091) (w 0xc0c3cf48fb85ee 0x1f1e22187c69227 0x85248cc1e50d11 0x7c0cd491b81fe))) (q (q (w 0x11da48ec1730f32 0x110c359415582aa 0xb5440746b3889a 0x213c23583d2923f) (w 0x6c432446b856e 0x95c12a840a90cb 0x2486367814a84af 0x219a491c1150331)) (q (w 0xf0c21549258222 0x5643f843c385d6 0x10ae209842a924f 0xd5420283d50815) (w 0x4d449349298376 0xbc01e84ae9257 0x21404386d2925b 0x24c61c684b6925f))))))))) (q (q (q (q (q (q (q (q (w 0x71a499c1b311c5 0x10c437b41c7805e 0x24d63268359080a 0x19f249bc3cd0809) (w 0x6ec49a467d8836 0x24e622e8450926b 0x121430c82f90c29 0x38c06f84869277)) (q (w 0x6260178188927b 0x71249fc0f90429 0xd543f341c5805e 0x250e04287149283) (w 0x161a363c2a30d8d 0x16aa4a2c3e507d6 0xa14141824104be 0x89c11a8746928f))) (q (q (w 0xf428a47478452 0xcc4174949805e 0x253602482dc9297 0x253e12083930509) (w 0x3624a8c7c309ad 0x2556026895380fe 0x81a0f0c1e103c5 0x49c2ff41e38c4e)) (q (w 0x251418f858092af 0xc7c2c3495987d2 0x256e2c485f107b2 0x219a4aec1370299) (w 0xc0c26b495f9056 0x1a260ec81e90d12 0x832393c7270af5 0xbc0f14961828e)))) (q (q (q (w 0x233e08688ce92c7 0xbc1034965863e 0x25a60ee845912cf 0x81a4b5c02f08a1) (w 0xbdc44d496d88b2 0xf042bd83c70afa 0x77420a866b063e 0x1dec2c2489b8a5e)) (q (w 0x15ec2be838d05ee 0xbc4b386270ad2 0x259e29781dd08b2 0x161424b874f1299) (w 0x15a42be838d01da 0x5bc0ee8415005e 0x226c33589670b0e 0x226e29784fb0b06))) (q (q (w 0x226c4b3c3910ad1 0x15ec368857c9137 0x13ec017858107d2 0x3624b7c5171136) (w 0xaa24b8c07b0146 0x16121e2c3c50dc6 0xda437d813105ba 0xc6418f858304be)) (q (w 0x135c0248971078a 0x39425c82dd892e 0x25b406d80eb01da 0x15a40ee8415005e) (w 0x16121b4c57b0afa 0xbc3bd86e38f3e 0xb7237dc2f703ba 0x1bec06d80ed01ca))))) (q (q (q (q (w 0xda431381a50972 0x25bc2bd85690afa 0x226c297841509f6 0x1c7429742dd8a2e) (w 0xb7428b84fb128a 0x15a216ec5171136 0x226e2c28369871a 0x15ec17b866b0ef6)) (q (w 0xb8a3bdc1dd005e 0x8540fa80fd81fa 0x3f60ac80fc92db 0x532377c6ef0af9) (w 0x12e23a7c02f0e9e 0xb724b7c4d701fa 0x237446f497382b2 0x25d62be858911bf))) (q (q (w 0x11424bbc8dd07f1 0x1b740e2497988aa 0x4740fa864c92f7 0x161407980d1029e) (w 0xdac42841f586d2 0x1fe443c812b0dee 0x16140fa82170376 0x7d616e842306d2)) (q (w 0x135c0ef80d10e9d 0x1bde0b7841501e6 0xdac1a0824d0489 0x21e409587d3075e) (w 0xe342c18585023a 0x1342b4866b0722 0x161c37b821710fa 0xb7427d851703ea)))) (q (q (q (w 0x114c39341f592e6 0x3dc3d485890bea 0xb744b981f5005e 0x1b741e146f78a2e) (w 0xc0c22b84150af6 0x3cc2be84d703be 0x15f414889748787 0x12424b856910fb)) (q (w 0x4740dd814f12fb 0x145c37b83c3042e 0x1bba1e1c2dd12e6 0x251428b8415005e) (w 0x7d627d81f50786 0x25b21e1c0e90af9 0xf0c24b46ef81b6 0x85c08e814f0092))) (q (q (w 0x108c37784b901b6 0x7d616e81f512e6 0x1164017877b03c5 0x12e216ec52f03ba) (w 0xb742be43c39032 0x1240b1874e85bb 0x5b420a80ed092e 0xda42c2852f03ba)) (q (w 0x15f428b81f505ba 0x15ec37d856885bb 0x1c742fa83e90b02 0x145c2be852f09f6) (w 0x25c40bc42dd85ba 0x135c25c84970092 0x7d407280eb01da 0x15f416e80db0a5e)))))) (q (q (q (q (q (w 0x11660af891a85bb 0x362377c87d092d 0x22c4032806912fa 0x3cc07e817902b2) (w 0x25ea37bc2dd03ea 0x77c0fa816d082a 0x1bde37b851709ae 0x125c07480e312dd)) (q (w 0x1a406c857d0092 0x1bdc06d817900ca 0x16020fac1f505ba 0x160c3a1838f021a) (w 0xbc35542dd86f6 0x1e9a355c15308ca 0x101c451843904f2 0x82c0d08627079a))) (q (q (w 0xbc2a381530d56 0x11940fa858b0a2e 0xd4c33546ab8a5e 0xb7644d82dd0752) (w 0x54c21c83cd104d 0x1d0a37bc52f08c6 0x24dc3d3812106fe 0x15ea37dc1bf0d9a)) (q (w 0x1d3e4b5871d8842 0x160a3bdc9010e85 0xe2c2c28891071e 0x21f608681210b02) (w 0x82a2ebc02f0bad 0x76c4b1491b88c6 0x1f0e23287c292c7 0x102c24b82c70619)))) (q (q (q (w 0x574093815b0b0a 0x5742c2496d8afa 0x25aa4b9c38d12df 0x25ee2c3841b128a) (w 0x160a4bec38f0b01 0x25fe1bd896792ce 0x16124bdc97b09f5 0x3ec13e46f78dee)) (q (w 0x1a403080c3018e 0xee40bf881d001a 0x31e0bd84390876 0x10ec1c6897f0b09) (w 0x5bc355858682ff 0x9f62be851709f6 0x1aae1e686fb0db5 0xbc16e820f0a8e))) (q (q (w 0x5bc2c381f50b16 0x9f437dc51709f6 0x9f62bd85170842 0x17d432789590ef5) (w 0x25660fa858b09f6 0x145c017827d0785 0x1d3a13ec52f09f6 0x145c297860d05ba)) (q (w 0x17d216ec1f50b16 0x162c2a382dd0d56 0x145c0fa852f0c1a 0x4c443e814a85bb) (w 0x15ec210802f0386 0x14bc13e860d0b16 0x2514228851703ea 0xbc2bd842105ba))))) (q (q (q (q (w 0xbc1e184fb0a2e 0x9f629784fb0a2e 0x15f216ec4650af9 0x56c24b43c381da) (w 0x108437d460d8786 0xb7413e860d0af6 0x4c40e185170a5e 0x15ec210802f029a)) (q (w 0x18341e184970092 0x145c29782dd04fa 0x12e4075857c8d57 0xb7413e86ab0df7) (w 0x57437b427d8a5e 0x9f40ec8517005e 0x1142355c1f50b16 0xbc355894512e6))) (q (q (w 0x108429782dd09f6 0x1aae2b4857b0a2e 0xb74017895908a1 0x145c21080c70a5e) (w 0x764355817f0af6 0x7d42c5856904fa 0x162c2b4817f12f6 0x9f40ec82dd03ea)) (q (w 0x1a52355c52f0a2e 0x25da34ac2dd005e 0xf1c1e685890bea 0x1bde0fa858b0872) (w 0x7d42c5817f0ad1 0x25aa0bfc27d03b2 0x161c4a2817f0836 0x1aac25c81a50dee)))) (q (q (q (w 0x9f40ec82dd09f6 0x24020bfc5170a5e 0x62216ec3c506d6 0x41c16e8587128a) (w 0x25c421d814f029a 0x7d42c584fb018e 0x12430686fb0a2e 0x36c1e18203092e)) (q (w 0x14bc13e81d902fe 0x5fe017867c818f 0x10e20c4c0e50af9 0x11944b14203879a) (w 0x71213ec52f01ca 0x7c20e2c58702de 0x80c0e242dd818e 0x15f4210827d05ba))) (q (q (w 0x135c0ed857b0dba 0x162c27d8517018e 0x82a063c52f03ea 0x16120e2c4650786) (w 0x125c0b182dd90ee 0x18362be8153038a 0x1c6c1bd876b0b05 0xb7428b8421005e)) (q (w 0xbc2a383050c1a 0x15f423285170842 0x183413e84d68c1b 0x7d42c585f50c4e) (w 0x15f42b480c70a5e 0x11b213ec5170af6 0x6944a284b905b6 0x125c0e284510342))))))) (q (q (q (q (q (q (w 0x5742c2838d02b6 0x54c2328547060a 0x1084017815312a2 0x1c6a0e2c4650af6) (w 0xd5e1ab86790806 0xb402c81bf04ad 0x3ac24b84b90092 0x16143cf80db0786)) (q (w 0xbc42a3830506ae 0x9a409e8248805b 0xc5418981a30556 0x81c10480b5016e) (w 0x135c36e81db01ca 0x119413e81c5005a 0x31c17885690afa 0x13ac2bf85450a5e))) (q (q (w 0x162c27d8517005e 0x22443fc402d83ea 0x107c4b540b58256 0xa244ba40b78b06) (w 0x1a8c3a18121075e 0x162c05a821701b6 0x2374356802d03ea 0x2d410b80f70d52)) (q (w 0x17d42c4857d08ba 0x13ec0fa858b005a 0x4f607b82e2818f 0x7161e3845b0d7d) (w 0x4f425c88dd0e89 0x76e17881ef09ae 0x15f401780c705b9 0x15a401685f502b2)))) (q (q (q (w 0x31e28b857b0842 0x15a42bd842110ed 0x16142fa802f0afa 0x11740ed424982c2) (w 0x1bba0edc5890afa 0x85449f80db01ee 0x31c124856903b6 0x145c0fa858b005a)) (q (w 0x76e1aa8936818f 0x9261f489450b02 0x1d3a134c9351135 0x11840dd82690492) (w 0x13ec2be89350b0a 0x7d42c5802d018e 0xbc0e1402d8a2e 0x70e20a81c6818f))) (q (q (w 0x15f40fac46512d5 0x9a618f88328493 0x5e213ec3551185 0xdec1d642ab80d6) (w 0xd5e0ec817e85bb 0x12e41e1c0811265 0x7742be802f0eda 0x162c01685890a2e)) (q (w 0x183618f88668807 0x231a33ec1dd0c69 0x4244a54297852e 0x207c0d081530d47) (w 0x11940178547040e 0x15f4016851703ba 0x29438a46ab8b16 0x1afe08a87e88d5b))))) (q (q (q (q (w 0x20840cc80330cf5 0x1aac297467b822a 0x25c435680d88d57 0x6dc356c0810092) (w 0x3b426b84b9092e 0x1aac06d80e501d6 0x14bc01685470806 0x57405a44038afa)) (q (w 0x1aae0ae86a2816b 0x68434a46dd8a8e 0x1c6c13946958a2e 0x1b7401646ef875a) (w 0x1b762c28403016a 0x15ea37bc1b50059 0x4243f446fb85f2 0x1d3e1ec85868e8b))) (q (q (w 0x1fa62c485f11271 0x12424b815707e5 0x10843f48115029e 0x15a42bd838d051e) (w 0xb42be8517005e 0x181a1f9c5890d2a 0xfcc297469580fa 0x1c740fa43f38dba)) (q (w 0x9220fac5f10a2e 0xc7c4ad85870836 0xda40fa867b12ae 0xb42be85170a8e) (w 0x119401787de83eb 0xe2428b841f0afa 0x82c1f7830c8493 0x54c05b815b092e)))) (q (q (q (w 0x145c01785470cf6 0x160c1c4858908ca 0x7d42c18249005a 0x1b742be852f07e6) (w 0xf34184894a816f 0x7d43a2802c83eb 0x1bdc016854712da 0x17fa05bc403016e)) (q (w 0xa641d741f58256 0x56c0a7424986a2 0x29430381130533 0x204024897101b2) (w 0x3b426b84b9092e 0x2dc06d80e501d6 0x2de297857d005a 0xea21a8c1dd0385))) (q (q (w 0x6b405b42b5856a 0x59410b4369805a 0x81a1b4c0b706d2 0xe442ba43ef834e) (w 0x104c2c843f38b6e 0x20e429f44038822 0xb3c42b85768bff 0x103c2ca46dd8626)) (q (w 0xf741f185c28def 0x2ae09980aa8e3b 0x23d23efc1f703a5 0x4140f347e9826a) (w 0x79e17b842a820b 0xad2215c4130ded 0xc7c2dd46f786b2 0x207e1c983910b66)))))) (q (q (q (q (q (w 0x20e609a81f703a9 0x1f6e16387db080d 0x21f62e284190b31 0x1b7418982cf0949) (w 0xe441c485728dbb 0x139444e85f69137 0x171c40885f69187 0x17de36e88c30606)) (q (w 0x128236ec1670ded 0x22164428495051e 0x167a215c42b10f9 0xd541a2487d8822) (w 0x231e22a85a09187 0x140a49cc2d10961 0x15aa49fc3eb07ce 0x96416f49518522))) (q (q (w 0x256620384050566 0x12b24adc83b0a0d 0x12ea34bc6970fee 0xd3c20547f78eba) (w 0x242e0ad890a92c7 0x25b60848739029d 0xed615184190769 0x25ce20c841d0b6d)) (q (w 0xc9a4bac41d0b3d 0x5a41d441db83b6 0xbdc24c497786b2 0x103c2c3497b894e) (w 0x112c223884a92ff 0x260620a85988897 0xca6195832907e9 0xcae11482230679)))) (q (q (q (w 0x5cc48e84730789 0x164420b859487eb 0x1d74286491d92e6 0x260e1ac840a92e7) (w 0x24924c0c4211301 0x10842c64925863e 0x4ac08e833e930b 0x3940768488930f)) (q (w 0x10e41b582ae9313 0x1d3c2c4498b886e 0x6fc4c1471d8e3a 0x1d2e1be874a8e9f) (w 0x100c2cc841d0b75 0x69c16783fa8807 0x1fbc27e498388ca 0x26361f187628fdf))) (q (q (w 0x263e27c81a70aed 0x13ea314c6290b15 0x264649f858107d2 0x19d42c083e30b5d) (w 0xb6403880968ceb 0x22fe0b788be80e3 0x264e2dd82f70b21 0xaae1df82ab0781)) (q (w 0x1342454c3e31151 0x107429846058c0a 0x19263248450932b 0x14c24cbc4190a61) (w 0xee42024999901e 0xf941f085029337 0x161c20b8582933b 0x16d449a85b8933f))))) (q (q (q (q (w 0xb3c16149a18b76 0x1d8c2cb49a38482 0x16e420e8596934b 0x118422b85c0934f) (w 0x26ae07b82169353 0x183a4d6c11b0339 0xf742bb460f9302 0x26be4ac84389303)) (q (w 0x26c626280eb0a71 0x26ce20c84210a45 0x26cc28c841b0b29 0x12ec21084ae8837) (w 0x12ec20c84c69367 0x13f421084f0936b 0x26e61bd87d2936f 0x26ee25b82d70aed))) (q (q (w 0x121a4dec2d70a49 0x26ec14884a505ae 0x26b216bc313062a 0x6b41098211019e) (w 0x12e40748496935b 0x12a40748488937f 0x184039493d927a 0x26f64de84ae9383)) (q (w 0x15e24e1c30309c9 0x162a4e2c4d50606 0x171a4e3c4cb05a2 0x3fc45849c39386) (w 0x3fc10b49c982ca 0x26042b449cb82ca 0x273616884c09303 0x273e2cb83dd0af5)))) (q (q (q (w 0x274625b80df09a9 0x3a425d82f70995 0x37c27049d392f6 0x29c0ea49d5898a) (w 0x31415d807283ab 0x3fc0b54073817e 0xc041ad82de818b 0x11c20b5c93708da)) (q (w 0x3fc1b442bb8032 0xf641ed85ae81ff 0x16c41f085c286b7 0xf642df435b86b6) (w 0xddc38b43698b7a 0x161441d856887b3 0x1454210856a87c3 0xc261e683088e2f))) (q (q (w 0x1a02447c88f0a31 0x27660b389d786a6 0x24a4edc28f096d 0x49c19f49dd80de) (w 0x27861f1887693bf 0x204640883031139 0x278e26282d10b09 0x1612478c8f10b05)) (q (w 0x135a4f2c5ad07ce 0x145a4f3c4dd07ce 0x135a4f4c4af05a2 0x12ea4f5c4a905a2) (w 0x46441749ed85a2 0xc0c31a49ef8026 0x275443b89d093e3 0xa2440949d18626)))))))) (q (q (q (q (q (q (q (w 0x24be040892e9027 0x72207fc0ff016d 0xbc39841c9805e 0x25c607789708e63) (w 0x1b5247cc41d11f1 0x116c365406580ca 0x1b561ef89828d97 0x22fa363c4190d8d)) (q (w 0x11741fc48bf8832 0x1a760fd869c9307 0x79a356c0f50d59 0xf6c1fd41e788ae) (w 0x22a620b88a893ab 0x60236ec9350db9 0xe2c36541818652 0x1b1e1f586c68653))) (q (q (w 0x1f0a365c3eb117d 0x117c34e47c3805e 0xa7611c829c8d3b 0x15b245fc3770b3d) (w 0x103c1b045fb8bf6 0x130c20f84ae86c3 0x27ce11383be881f 0x133a36fc6df0a2d)) (q (w 0x163a4fac51905fa 0xb0c40789f78482 0x1374050858e93f3 0x27f62fd859c93f7) (w 0x4a4ffc1090c7d 0xb3c28d4a0182e2 0xe4c2b945178a2e 0x19ea2e5c5cb0b5a)))) (q (q (q (w 0x160a33dc1150cd2 0xe4c2b6497d92fa 0xe4c2bc4a038b3a 0x169c167858a940b) (w 0x25ee14a897a940f 0x85a504c2f70b1d 0xe442b74a0b835e 0x281650285b2941b)) (q (w 0x283e28e84210b1d 0x16fc2c282cf0b41 0x145e28b85249423 0x167a509c2f90b2d) (w 0xca50ac51b083e 0x1144ae4a178212 0x27561a589d492bb 0x225250cc0e9091d))) (q (q (w 0x79a44ac85301da 0x3ac2574a1b83ba 0x78423b4a1d8a1e 0x21fe43f84d0943f) (w 0x15aa510ca0103a5 0x12c2511c5750832 0x108430a4a199432 0x10842984a258c36)) (q (w 0x28a62108592944f 0x28ae09a817103ad 0xe5e18b83970415 0x1142513ca270a1d) (w 0x28a42904397872e 0x149421085969453 0x2b40578756945b 0x285e0ae8a16945f))))) (q (q (q (q (w 0x574518c1090295 0x1fce3f98a209467 0x288628e83930a29 0x26612782530131) (w 0x16aa129c86b0a59 0x25fc2c54a0d941a 0xe3c1c9857092ff 0x254424c438f941a)) (q (w 0x3b4075848692a3 0x28d60728484941b 0x262426880e3091d 0x28de09981d69313) (w 0x13e424588150a0d 0x2b4057847e9473 0x1cbe0b6872e9477 0x8a411380111039))) (q (q (w 0x28f61bd8038903b 0x28fe25780dd099d 0x16d644d838d0b69 0x15b429680ed0929) (w 0x126407685309483 0x2916076849e9487 0x13623d8c2910f61 0x14c2523c4bb01ba)) (q (w 0x3ac26148239046 0x6a43494a498a6e 0x29361f484509497 0x126a522ca450b3d) (w 0x283650684bd01ce 0x14da527c1671161 0x15aa528c52d0722 0x14d22c8c5910722)))) (q (q (q (w 0x15c2529c52d0726 0x22c22dac89b0b6a 0x1682367c1bb0d9e 0xa3c2c9489b917e) (w 0x29242cf48bf8ad6 0x15b41c8859e9493 0x9260b1824894ab 0x1f2a38dc37b0e35)) (q (w 0x39426c47cb846e 0x119429c4a578a62 0x28642994a5988c2 0x11742c64a19941a) (w 0x9f41934a5b8b2e 0xddc22a842684fb 0x123442b851a94bb 0x1f8605587e094bf))) (q (q (w 0x230a023c117008d 0x2a400948c3821a 0x169a054c0ab0fc2 0x4cc00940ab9136) (w 0x212244dc1d70fc3 0x2986103815303b2 0x9b613c826d0c85 0x9e64d488c70b4d)) (q (w 0x14da463c9a708a1 0x82a4d4c4df01ca 0x7ac15b4a6194c2 0x130c20e84ba94c7) (w 0x7ac0dc864c94cb 0x4d40ac884894cf 0x48c3174a6983d6 0x29b620e876494d7)))))) (q (q (q (q (q (w 0x179e3df80370bcd 0x15da234c13508d1 0xe442dc46b18d62 0xe442dd47bf8aee) (w 0x21e40ce4a6f8af2 0x640a84a718212 0x29ce0b881970026 0x115c2de89350b89)) (q (w 0xd643f34a7588c2 0x27ce11489f28fcf 0x1d3612f82fd0e99 0x52a4a7c043129d) (w 0x251c2c14a778242 0xa8c162494784be 0xbf45364a798482 0x29f645b858a94f7))) (q (q (w 0x215a53fc23f0509 0x215a540c5c50606 0x1b841a14a8385ee 0x19d21a1c3550f66) (w 0x2a164a285091042 0x11e408a831d06dd 0x2a1404280870cea 0x14240da89450a12)) (q (w 0xc5a1b7c71d128a 0xdbc2284a85858e 0x1fc03d8478950f 0xbc01e85229513) (w 0x201605788049517 0x1a86224843d0d41 0x1792543c02f150d 0x29d42e145e5858e)))) (q (q (q (w 0x29cc0ce4a7588ba 0x2a3609a81090332 0x29c408480d70bc5 0x2a3e20d891d026a) (w 0x21fe04f80a710fd 0x2162548c72d0a59 0x3c40e9803d02e6 0x14fc268809f03da)) (q (w 0xc3c17b82f905de 0x97c017850f0892 0x11241748a910a66 0xbb429942ef84be) (w 0xbb4177848e85db 0xbbe49c853285db 0xbba140c2890501 0x14c4407852f0102))) (q (q (w 0x217430b870f0a76 0x1dc04280870a5e 0x1c3e09a8a70861f 0x123a42cc30d0a71) (w 0xa8c176493990c6 0x66c0898a009523 0x18ec29b4a93833a 0xbc28782a305da)) (q (w 0xbdc2994a958a5a 0x2a66067803c952f 0x2a6e017850f010a 0x2a660178a990a1d) (w 0x2a7624781630a71 0xc3c29b8a910a61 0x14ec017850f1532 0xd0c48f853c953f))))) (q (q (q (q (w 0x14c4472880e8687 0x14ec04084b100ee 0x2a64043885d0dae 0xd0a472c02f0a1e) (w 0x20425880770222 0x143c1878531064a 0xec454f8535005e 0xd0e2968a99010e)) (q (w 0xf14150c3190541 0x4c429b844f0892 0xd0c29d81730a5a 0x2a6c54c830f11ca) (w 0xc3e298802f0a1e 0xd0e47f844f0505 0x1c3e017870f0a1d 0x239609a80d10d4d))) (q (q (w 0x14dc187870f007a 0x143c298834304be 0x1243dd4343805e 0x1c3c29b825f10be) (w 0x1342387c531061e 0x3c429988db0e1a 0x14c422180db01ea 0x1c34387803c8e1b)) (q (w 0xc72386c02f0a1e 0x2a540038537041a 0x143c29a83231522 0xec4298830f005e) (w 0x1eee08b820c8e1f 0xd1c11f8855057d 0x1c3c3dd85e3064a 0x1c3424783430086)))) (q (q (q (w 0xc3c017850f089a 0x14b429882a30762 0xbc43f850e8687 0x2a52386c5330a62) (w 0x14d4191870f0096 0x1c3e29683b10a62 0x143c31d88630a6d 0x12c0218531005e)) (q (w 0x21562968049091e 0xc6419287d90ff5 0x143c226844910aa 0x14c415183b1005e) (w 0x233a386c70d0a66 0x1c343dd85e3064a 0xc3c017850f0e1e 0xd0e1a1853d0762))) (q (q (w 0x11c4386c1130419 0xc3c085820c8e1f 0x14e242ac02f0a1e 0x5741e3853f07b2) (w 0xa7c0e583bf0406 0x14d419382ed078a 0x14dc29884490886 0xbc287814f0bc6)) (q (w 0xd0c29d885502a2 0xbb415088ce85db 0x113c22481510262 0x21542f185370a62) (w 0x24150c02f0a1e 0x2a5c17c860485db 0x56c24743d9805e 0x1dcc0a783d9108a))))))) (q (q (q (q (q (q (w 0x2154176885d0542 0x143c387803d01b6 0x14ec298830f005e 0x2112150c5330686) (w 0x11c401e80db07b2 0x2b43ea8773028e 0xa840248853091e 0xc3c017850f0a66)) (q (w 0xa861a1853b0a62 0xbb60b985d908e1 0x178a1ecc02f0a1e 0x1766017850f10aa) (w 0x176444f80c90fa9 0xf4017850f026a 0xc3c017850f07b2 0x227c0a387d48bb3))) (q (q (w 0x1816017850f10aa 0x211602180491271 0x57442ac859091d 0x1fac17c84d101e2) (w 0x14c43028845029e 0x14dc29e8533059e 0xd0c29d82a10bb2 0x226426845d981b6)) (q (w 0x36c017850f014e 0xb3c1ec803d0bb2 0x143c150853d0a66 0x14ec298830f005e) (w 0x21ba150c52d0686 0x4243d7819d10a6 0xd0e187802f0a1e 0x984321843303ed)))) (q (q (q (w 0x9b41a685010176 0xbc287803d0542 0x1d9429b42618686 0x112429d82a304c2) (w 0x14b415082f10a62 0x14f4380853284c3 0xf406d82a105e2 0x9b6017850f0686)) (q (w 0x2184077846d0615 0x1fac16382d10962 0xa84178826d0a66 0x9841a1803d01b6) (w 0xf2130c02f0a1e 0x214c387826d8196 0xbc287830f015a 0x195429d430b84c2))) (q (q (w 0xbc4130809f0616 0x14bc22485310542 0xa8620c845084c3 0xc2e1ac815d0751) (w 0x14cc52c830f8cba 0x118c18785a08687 0x1672187c34308ca 0xd0e11f8241068a)) (q (w 0x474163843f0586 0x10140da84ff00f2 0x1e9c25e857d0746 0x118c2d083810e52) (w 0xc3c2a786130a66 0x16321ecc56d0cba 0xcf42ce857d0e5a 0x8f4192856d049a))))) (q (q (q (q (w 0xe8c1ec83d1079a 0xe042a7865d0512 0x118c2d0837b0b3e 0xe8e309830f0a66) (w 0x23f41e8c7370b39 0xebc08d8123067e 0xf342d1832506b2 0xeba1ecc58d0afa)) (q (w 0xf64219c359107a 0xf6623185a10116 0x153c2ecc7a70e9d 0xe8c1bd83d88c0b) (w 0x16841c08605097a 0x184c187853308c6 0x21aa1d1c56d0cba 0x1a3a19ec23f067a))) (q (q (w 0x19e403c823d055a 0x48c0da86cd09e6 0x10fc49b83cd0342 0xd6429583810886) (w 0x2964232830f0c26 0x1f8a1ecc3a30cba 0x11941ec853b05a2 0xcf429644638746)) (q (w 0x14c41ec832508c6 0xc3c309835906f6 0x1194297865d14b2 0x14ac2ec84b10746) (w 0xe8c52c84650702 0xc3e32e8613061e 0xcaa19ec079101d 0x7b410143a3869e)))) (q (q (q (w 0x7260b781c88407 0xc92011c32b0045 0xd6432b873d0f6a 0xdec2ef827287b3) (w 0xdb4135803884e7 0x18160da86a288c7 0x14b2309c13514c1 0x55c34e4643931e)) (q (w 0x19764af88d28cab 0x172a347c6c70a29 0xa0a351c5b5063e 0x1ee42054701928e) (w 0xc3c309470f833a 0x5743f8472983fe 0xb23b2c1350e7b 0x15f23dac0b71416))) (q (q (w 0x135c0dc84b901be 0x6260c4852e8f73 0x37c25c815f0f69 0x15f406d80ff09ae) (w 0x85c0f487b881ff 0x36c07f8165042a 0x181a0c4c18901ff 0x3644b8807f0c16)) (q (w 0x3ac25c80a70092 0x14bc0c484d70afa 0x3fe06d80ff016e 0x26fc29780fd09ad) (w 0x125c2be80ed01c6 0x55c19440ff81fe 0x1bfe0dc86fe8313 0x2723dac8270a5d)))))) (q (q (q (q (q (w 0x4cc303806f150a 0x53445c8289023a 0x3ec07f8059029e 0x1bfc187802b0afa) (w 0xeba07dc15b005a 0x12407d46ff86a6 0x160c1f5850481f7 0x57439286fc8f73)) (q (w 0x80c26b472581fe 0xbc417b82f90b16 0x80c39286e28407 0x10fc07f883f0ad2) (w 0x25144c8802d0bea 0xa5418a420389f6 0x80e101857c8dc7 0xf3432b85e50865))) (q (q (w 0x7412245e581fe 0x25043958670803b 0x53a392c10d1186 0x1044228472b8092) (w 0x7443747eb8712 0x162c32b8937049e 0xd5408688c30fd6 0x1fae392830f0b06)) (q (w 0x9a441ec13504dd 0x1c943cb87eb063e 0x1c961ca802d0406 0x1fae101841112f1) (w 0x19c241fc20308a1 0xf406780d10f76 0x15ea422c02d0f2e 0x160c1018451083a)))) (q (q (q (w 0x1c942c4845b108a 0xd12392c5830712 0x544093804314fe 0x1fc2422c10d0fe2) (w 0x4d442cc10d13be 0xb4392831f10bb 0x14bc3138a608e4b 0x29a4187879710bf)) (q (w 0x151c09a826f1066 0x21ae1ca802d01fe 0x1e5c18780ff104d 0xc342be48278a5e) (w 0x125c413840b058e 0x56c0ac8123024e 0x114243fc0ff02a6 0x10441c582030f2e))) (q (q (w 0x4a44fc58b08aa 0xf406888431172 0xb42a381770fd6 0x1c9443f85810716) (w 0x1a2c23747eb8b16 0x227c3f588510782 0x162c208837708aa 0x1c9443585830b02)) (q (w 0xadc0e285888d17 0x21d40f588b70342 0x7161ca8203005a 0x1a441ca86b9056d) (w 0x3fc2c486270696 0x14bc3cb830f0406 0x21ac43f868b038a 0x52a0e2c7250b02))))) (q (q (q (q (w 0x72c43c86918612 0x1ae61e6864f056e 0x1fae2978157104d 0x21fc34586b90389) (w 0x716016839510d6 0x10141dc80d50ff5 0x46c09387eb0bc6 0x56c24b887902b2)) (q (w 0x1c940e28327026a 0x1154393468b805a 0x217a22ac5810716 0x162c5348309061e) (w 0x80c07f854708aa 0x4d4345814b023a 0x1c9401681c5064e 0x1154068803c88ab))) (q (q (w 0xc9c09a868b029a 0x716392802d038a 0x161a22ac7a708d9 0x1f74191446d838a) (w 0xb41ca813504de 0x13ec0d284b90c4e 0x8041cd468b8a5e 0xddc20383c70852)) (q (w 0xc3c34585830712 0x162c29786270342 0x80623683b112fe 0xb1c2be87110af5) (w 0xc3c07f858b0402 0x3ec37d84d68403 0x15f4189830d092e 0x1142186c0ff058e)))) (q (q (q (w 0x1e7c2b4439b8712 0x135c07f857d0df6 0xa5436483a08d17 0x824082813f0afa) (w 0x2cc07d849702ae 0x804211830d0d16 0x189c0d281a30972 0x3fc275857f0342)) (q (w 0xc3c01681c109f6 0xe6a07dc52f0f2e 0x151c3098583133e 0x11b41d880fb01fe) (w 0x80c18787970a5e 0xe2441f40fb805a 0x15f2082c583082e 0xc0c371413f88c2))) (q (q (w 0x7e20d1c13f01fe 0x29f42c48a63078e 0x8440d081a30b16 0x12e407984d7072a) (w 0x15f407c849701ee 0x68e016803d02b2 0x68c0f586890b15 0xb409f81050afa)) (q (w 0x416236858301f6 0x7ac137892b0645 0x32c280413f826a 0x1eec0a841a388ce) (w 0x71409f81a283f3 0x3ec0168395020a 0x416237846a81f7 0x1a7a09fc0ff0d39)))))))))) (q (q (q (q (w 0x204c18b41a3826a 0x299c07f857d0bc2 0x7ac0b082110342 0x80622e857c838b) (w 0x3ec2c282030389 0x720e2c201005a 0x53c1a0826f849a 0xc361a9810d0dfe)) (q (w 0x160c101876b0ad1 0x3ec2c281a3133e 0x7143cb8201005a 0xdd41ac83a8838b) (w 0x1032100c13106ca 0xe0421884b90f4e 0x298443c83a9034a 0x151c100884914ee))) (q (q (w 0x14bc01684fb01fe 0x161449a830f0f2e 0x25f418d815d01f6 0x3ec2c285830b02) (w 0x267c0e28589119e 0x161401685870346 0x1e9439f41a381f6 0x6962c4834f0a8e)) (q (w 0x151c1ff87ab0f15 0xf544b141c58b12 0x16240d181a5038a 0x1ed20d2c0fb0b0a) (w 0x3fc0a981610f2e 0x3ec2c2845307da 0x71601681350fe2 0x54c0b0869d0a5d)))) (w 0x3ec2c284fb01fe 0x403 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2028466291749516060052333485178886),(14,13423403151),(17,127558852821192),(22,12483739734),(23,516155),(25,11812520075),(26,129207784038539),(28,129758144512204),(30,102816552321087),(32,53198639723788536736989320),(35,127005405356167),(43,62871706699349633019265160),(50,103366643605651),(56,75263491412736369298186390),(57,56825417187140972361957516),(58,116560246309013),(76,7416487435122425118868),(84,8965991421517195616390),(85,1135039063197065312),(90,139104395673785),(91,12886425686),(96,106115422748829),(98,1085473625417687185),(99,549472143847866410),(102,4464621029226359283768),(125,12214739030),(126,12953297049),(127,704545),(128,12953264273),(129,194621209395299),(130,9335142504363957166268),(135,12282175623),(158,12953452697),(159,544982838274351152),(170,18777373889419200718953653516160606242),(181,9335174031210079256728),(191,517946946456313882),(192,174245177351918909838624457204208132227138),(196,4464621031976145002513),(209,1139543761799790678),(210,8929264587446374301782),(222,1121502422637977753),(225,562982942729912346),(226,8671010146221359571030),(227,549472143847800858),(228,4501523500381562552346),(234,103366643761309),(237,9335174031210616479928),(240,15089999657227778498594),(241,5030513005691547397458282919985184),(243,563013731606028348),(250,127008761127095),(252,8523238028652686983231),(254,36876296268389995665547306),(256,100067437387862),(257,12214788182),(258,562985691509096496),(262,6899834467178045816895),(263,9150404786069051392062),(279,119309226336310),(285,14564303000),(289,15436677319),(290,13423403142),(291,14564352151),(292,132506654941329),(296,3800425643785434161174),(297,126456722677824),(299,136903225057464),(304,12885426239),(306,495447091603677254),(307,96767761891467),(308,1139547611231772903),(310,102816552280127),(311,14027382927),(312,1139516821147566234),(313,9335137998013873062076),(316,16913399937),(318,1121530463339176129),(320,941312800562167878),(323,1053895094060965902),(331,1085484072456175761),(332,11141259406),(334,14295900304),(336,4722897970854976249918),(338,3579064710501799034897),(339,16242082003),(340,14228807826),(341,1099011914909302966),(343,134156727894237),(346,76171514199765411928932528),(347,1139544862251368636),(349,8965959893569615552647),(363,74959009274894138131316768),(366,1139543212648169648),(368,16644776088),(369,106114684551321),(374,133603213631638),(375,864774697312247872),(381,38690238463189494776160333),(383,4612185971318447603792),(384,133605831155925),(386,1139532215182966941),(387,127005875183766),(388,1139547611231355047),(389,16712081644),(390,132506655146160),(391,1572993),(398,15771943051),(400,8375664079362954739847),(401,16242229475),(402,16242262243),(403,15705358563),(404,544997684567400496),(405,15571148995),(410,864793943195303999),(411,8892380109250009637006),(412,129207784259722),(414,4243161012903638130713),(417,8560036900521772703815),(422,1089973926375932043),(424,562985691508981786),(427,851243555451494426),(429,136355684073591),(430,41210936217133817416515543698040881208),(432,2596457949944827000563421409927250),(436,1117025764601946224),(439,16241320050),(444,106115422896285),(455,15705358447),(459,21270122678718304475071195484671901728),(460,508966138500882511),(465,136905372786883),(466,1053944578527314058),(467,76473745654662473696542925),(474,4353954082180255375410),(477,79172421288017),(481,1499289),(482,133605830836370),(485,9335137998014409965762),(488,69517477811373728655401039),(492,1139547611097522392),(496,1080917242789150752),(503,38690090632502035968614432),(505,133056611369071),(506,8965959894120512241802),(513,16913350779),(519,1053944577587634200),(525,16241868923),(533,16913416315),(534,38690238463185095320150075),(537,136905574195408),(549,4280162600086766542898),(554,76473745663660875314561177),(556,106115489833105),(561,129758144512209),(563,12953551008),(564,1139539911294542002),(567,16711688380),(568,1094477526070509718),(569,124804368777350),(570,1035908187906162790),(571,15052993570294320398402),(572,1089951383434608754),(574,4464580493529500287001),(575,1080944184179867760),(576,4353949565386287144982),(577,8596759265629327753272),(578,702641815480746012),(617,106114684608672),(627,16912711773),(640,129205234262170),(651,136351924822074),(712,15704383578),(730,16108044399),(740,508960089509019718),(741,16108011631),(742,121510599205058),(743,4464607518978239905862),(744,1117019159009239136),(745,9150620950603217240134),(746,1094503917571219669),(747,576525630872182843),(748,1121528812058198169),(749,12282380438),(750,544971292731129894),(751,15839617219),(753,129205166981262),(754,626472924476876544650060243030),(755,1094478076094898315),(756,4722803380417380687889),(757,15704998011),(758,102266795728959),(759,15436030071),(760,16644882551),(761,136351656632407),(762,16644489335),(763,623996738956680505276966297632),(764,8965991420966902775942),(765,517970588439609431),(766,1139543212648366288),(767,9298023757610289201184),(768,68311392898444387619962934),(769,1139547611231568050),(770,136902218277040),(771,80273610948694),(772,11812348039),(773,12550520971),(774,1094503917570801798),(775,16912957563),(776,851266649558089786),(777,581890458266038818775526473760),(778,80273610948698),(779,864771402066083904),(780,80273610948704),(781,837749804301860922),(782,9298028310144627245212),(783,4612122903329330561056),(784,138555109113975),(785,105565331054656),(786,84122774093878),(787,1116998272918667321),(788,138550679928951),(789,127005875388566),(790,136351656386614),(791,1139547611231355057),(792,16643973216),(793,1121496924475826326),(794,563016481593065532),(795,136903694680231),(796,1139516821147631770),(797,129207784398986),(798,102814740168794),(799,129205167063206),(800,15906709713),(801,1116998272918601785),(802,105565330866239),(803,1117025761380720704),(804,614076294640081489210523516990),(805,133053792837696),(806,132504104698040),(807,1139547611231699122),(808,132502292406414),(809,1094503917571162290),(810,4464621008333423509521),(811,1139547611231748312),(812,16913465473),(813,16644964481),(814,15503999142),(815,16175128774),(816,136351656714294),(817,127558852591799),(818,127005875323022),(819,1089997560506671187),(820,15503745190),(821,15435948118),(822,80273610948686),(823,136354877939814),(824,12953370766),(825,12953510030),(826,16242229367),(827,102816686727315),(828,132505715417264),(829,127005942538416),(830,4612231017210392879163),(831,138554371817681),(832,1135039612953886896),(833,1135039612953501872),(834,38690090871222505516236825),(835,6789199044230358679700),(838,6530723898583773839392),(839,56219330774669348005593143),(840,9335174031207260618922),(841,571996609764109536384279568406),(842,6752197464743073595478),(843,1116992773347090489),(844,9298028310144627376284),(845,4722911482202070376473),(848,5131994360520091781268433927602208),(849,133606770761839),(850,139102986403957),(851,1392782),(852,1116981224045748279),(853,132504171774135),(854,7158165463546593484945),(855,35666521691354353029759001),(856,1135043461780512846),(857,1049405239536902200),(858,1139544860908855483),(859,38690090871215907775381529),(861,5571448169104866164774),(862,563012083009585200),(863,1089998115900424375),(864,16175169744),(865,37783433413511580656353362),(866,9298280542513307254996),(867,4280162589091381600311),(869,4243192539750297198647),(870,16712106200),(871,136903694753952),(872,4612217503663067455550),(873,684627416971264024),(874,4464580493531110973495),(875,1094477526070542490),(876,139104060383445),(877,1139547611231781084),(878,1121528811387101368),(879,1116994972370542650),(880,14564253830),(881,4722875442960026304529),(882,553978492321464352),(883,4722803382616873762841),(884,4538335941879778246681),(885,1094498968359362743),(886,563016481593212990),(887,9335137998562622144688),(888,127007620407462),(889,4464404833902378024992),(890,100063276326966),(891,9298280541961001042096),(892,139101174431901),(894,1121528813870252208),(895,132506654998704),(896,70730646445175705273229326),(897,4464621029226963206169),(898,4353827965996116664345),(899,693638465322098830),(900,133047350132758),(901,4058720588815631785998),(902,6899906534118469517375),(903,9187523493234663153830),(905,8486011236745285468177),(906,873799495061749898),(907,12483256398),(908,4722929486155286315037),(909,1139543212648112304),(910,16644980855),(911,544997684231815238),(912,3578961118364319547417),(913,4612122903329330626585),(916,71031550081268931927408672),(917,11812520081),(918,3948067152569081397327),(919,54103895071279337860964374),(920,562999985160208413),(921,1121530462130856089),(922,109413756493959),(923,4243215057748501389391),(924,100617193570454),(925,136904768684199),(926,16175128746),(928,4612235510914348630090),(929,128655344140454),(930,133053390717111),(931,138555110088899),(932,38688024583653881836445721),(933,1085496716571312273),(934,4612167953620597694493),(935,136905372663961),(936,4612167954171159003215),(937,436896997308817433),(938,4722915982503162921015),(939,1116972981198831736),(940,1053922586415644778),(941,657604719695413264),(942,563003285842886688),(943,122408203798455938494070850),(944,134156727894228),(945,4722897966455654572094),(946,132506923622587),(947,3948013104425213616154),(948,4353827965996921970713),(949,4722915986902551748670),(950,4464548950739855573017),(951,103366643826845),(952,124806851911818),(953,1094478076094660755),(954,596758433233301061579059953696),(955,102265051635847),(956,133603012305043),(957,128658095685808),(958,1139540462862344379),(959,436899197137412125),(960,873795096142897298),(961,4722915986902954401854),(962,481935193277063238),(963,9335151511563212128460),(964,626472924366164548418442690754),(966,136903694680181),(967,517964540790063178),(968,15571149026),(969,106115221553297),(970,1094504467595583690),(971,105565330784319),(972,1094477526137757862),(973,4058765631409378418702),(974,563003285104230429),(975,508960090381475872),(976,106664910053514),(977,1089998115900416135),(978,1044962122311344322),(979,1121515617918664857),(980,1121502421899804825),(982,1089974476467519658),(983,842273746773524627),(984,4722803382616337162257),(985,136904701575351),(987,9335137998014611202235),(988,128655075237994),(989,8523238027003419541567),(990,5050916748228279694518374927654944),(991,136355146301551),(992,1908878),(993,436884901942657053),(994,436896998114123801),(995,4169401060403976577041),(996,1139547061341741273),(997,14832705692),(998,132506722107577),(999,16644776141),(1000,106115489988765),(1001,132506990731457),(1002,1094477525197996179),(1003,896281202939060246),(1004,6604483882421463040082),(1005,616549754653358691810852618290),(1006,136904701575321),(1007,9298023807094353002650),(1008,873801143523885190),(1009,517963990832963654),(1010,32342344752912631104512026),(1011,136905372664001),(1012,9298280541960531214507),(1014,116009685147786),(1015,128655075270710),(1016,15503589546),(1017,7158183480145871061126),(1018,819741454247182390),(1019,5608373201693344792600),(1020,15704998073),(1021,129205167079578),(1022,8892389116999019921579),(1023,4612231007314720849945),(1024,819723858168487990),(1025,4722803379867624931353),(1026,129205167079563),(1027,38689795484596856615600145),(1028,837769594638655542),(1029,4612122915973982584861),(1030,103366643761299),(1031,517963990832963606),(1032,9297861653862831333457),(1034,508963937799643153),(1035,114912589840528),(1036,38688024583653881769361433),(1037,873796744135131270),(1038,133603750527158),(1039,9298253512661957206095),(1040,127005942538390),(1041,864774697849143329),(1042,1040450824424702118),(1044,1139544860371943580),(1045,127008760782983),(1046,100615448510550),(1047,873799495061913738),(1048,1139547611231699156),(1049,139104933011682),(1050,1134960438317531168),(1051,4501523517975896342554),(1052,9298217464627712983194),(1053,508960090113040416),(1054,1135039063265132731),(1056,102266795933759),(1057,12550799499),(1058,1040424979793576015),(1059,103366643761291),(1060,873801694353686698),(1061,36876591452328370083913778),(1062,37783101309046415134425105),(1063,1139547061408858300),(1064,1135043461848514738),(1065,105562915332160),(1066,72542633375173733511594016),(1067,4722803382616336891921),(1068,15503999146),(1069,3800470679781707866150),(1070,129208120262843),(1072,12416393279),(1073,32342344752912631104413710),(1074,101167351849095),(1075,127008760971398),(1076,1094503917571063974),(1078,1094503917638443174),(1079,12416499854),(1080,9298276039463032807607),(1081,36573806464478319221088278),(1083,4501537040870077489214),(1084,1515690),(1085,15772115129),(1086,128651250065504),(1088,1121528814205984944),(1089,12416532622),(1090,131951059804241),(1091,11812520071),(1092,594269251760900024081905549337),(1093,4169459600052776476686),(1094,105565600006207),(1095,102265051127866),(1096,1139543212648366256),(1097,105565330817087),(1098,864771402401325089),(1099,842270998061596815),(1100,3579078226248483471389),(1101,7158178971596495143046),(1102,702640713217220636),(1104,74960337634145321691955320),(1105,1139547611231781052),(1106,8486321992267675230262),(1107,1035933479626129471),(1108,4243233078744013488178),(1109,828750302836629639),(1110,12953518240),(1111,12953321625),(1112,136902151110816),(1113,16711688352),(1114,7969822190145161576583),(1115,1139547607875936432),(1116,11812323463),(1117,106114684551310),(1118,133056142114986),(1119,131947905630289),(1120,842261101517365390),(1121,16711999686),(1122,864791194482761756),(1123,74962034468860235822776382),(1124,4464643538427195088921),(1125,1135012671428460607),(1126,129207784521915),(1127,16711999714),(1128,864791193677455376),(1129,127008760971406),(1130,139104060145757),(1131,1058452577677959344),(1132,74959009283906837427200087),(1134,16644243545),(1135,9150269674230261612576),(1136,1908897),(1137,12349530262),(1138,15772115105),(1139,105559089479705),(1140,12349530265),(1141,9150287688078612643899),(1142,9298212923638247186507),(1143,83569393999950),(1144,128653061865561),(1145,1089954680358510679),(1146,1135044011470176432),(1147,12953264191),(1148,481939042305957930),(1149,4612194984015663161404),(1150,127555698098265),(1152,15705333927),(1153,1908881),(1154,106115221553295),(1155,436899747296051263),(1156,14027415690),(1157,12282110094),(1158,1135033558256771143),(1159,1135013221654544545),(1160,9298028311794029101232),(1161,4612194978516896579613),(1162,133602945056915),(1163,8965982411567752405056),(1164,4612194984015327404061),(1165,4169256928722756698144),(1166,16242262139),(1168,1121515066820477094),(1169,127005942538418),(1170,1094503917570941062),(1171,15503728810),(1172,1135044011537260737),(1173,129208119992507),(1174,819743103312715800),(1175,100615448510488),(1176,83570467921944),(1177,12282175638),(1178,139104932995265),(1179,1139547611231748280),(1181,702641815480746077),(1182,702645114417979425),(1183,126456051982423),(1184,136904701575361),(1185,873799495061790858),(1188,100066296184895),(1189,873799495061995686),(1190,16174629009),(1191,644071377401937999),(1192,79171347497041),(1193,720660613043437703),(1194,87971266240647),(1195,127008761110705),(1196,1121530462466408600),(1197,72542264228618128427761696),(1198,129204428611723),(1199,127008760971407),(1200,6899852490922941005887),(1201,1121528813870317752),(1202,136905507037415),(1203,15704383574),(1204,562985691509096480),(1205,576527830432464955),(1206,12282151054),(1207,11879186518),(1208,86321931640974),(1209,76169041687463665823301664),(1210,128651115626587),(1211,136905372827793),(1213,9297807593624872656977),(1214,128658296397910),(1215,138554706452566),(1216,16643973198),(1217,4464643554371925901368),(1218,8255176763),(1219,15503999161),(1220,864776900026572833),(1221,9335151513212546416811),(1222,38689869460740280534294590),(1224,15436529783),(1225,1135035756072149085),(1226,105561371533376),(1227,105561371598912),(1228,7084067686645966045206),(1229,9187573050975391776947),(1230,126456051982451),(1232,8633945489401927565418),(1233,36574359938868021761269782),(1234,74958123723086712128790590),(1235,136355146326136),(1236,8633941003393546592289),(1237,106115221553305),(1238,12953551031),(1239,9335174031757284933784),(1240,8855301930079440609313),(1241,102264782938136),(1242,133051108515864),(1243,102266796204086),(1244,1139543212648358081),(1245,1116976276981882958),(1246,9150422813660022513722),(1248,116560246276245),(1249,9298275991627162722397),(1250,1134992874514653262),(1251,1134990677303369817),(1252,136902150955153),(1253,106115221397649),(1254,8486186877131357364311),(1255,16643973210),(1256,39880004305818107918220651356184313918),(1257,9297843639464321851425),(1258,4722911480553876947000),(1259,1135039612953878704),(1260,1135039612953878721),(1261,684609272277508120),(1262,55616491367525793297227912),(1264,36876480758343233071341630),(1265,1080947480969617497),(1266,131956831346800),(1267,126454307151900),(1268,837753100084912186),(1269,702645111263797276),(1270,684600475714789463),(1271,8523269561548874596490),(1272,4612231017210728382493),(1273,16376553667),(1274,837755300987248698),(1275,1035877398157582407),(1276,69517588577404914498134038),(1277,1035913683047768091),(1278,1035891142656983127),(1279,129205167120560),(1280,7158178974346951868550),(1281,15435948128),(1282,138553901154415),(1283,138546787590233),(1284,1035896640617848925),(1286,83572547919905),(1287,126456320450662),(1288,136355548889177),(1289,1116958684795871261),(1290,128655343706208),(1291,16174735499),(1292,105563317993505),(1293,4612208489316584267835),(1294,7084387477404552478753),(1295,2535548813854562320350264173240354),(1296,126456320352314),(1297,16241352782),(1298,837749804301860987),(1299,105565599522880),(1300,131953878589552),(1301,1058448729051447443),(1302,136351925100664),(1303,1116995522328051832),(1304,12282364074),(1305,16174735530),(1306,47153494035810483368894497),(1307,102816283836555),(1308,8855256889684583260214),(1309,1080966725309087856),(1310,1139543212648317132),(1311,6862891440529069260833),(1312,105562780581921),(1313,864770299802632225),(1314,1053921484755968033),(1315,702645110793838625),(1316,1053947876122378273),(1317,571996609764109536384212213782),(1318,4722915982504236662839),(1319,136905372475552),(1320,128655746261056),(1321,126456723005504),(1322,15704383584),(1323,864776896872398881),(1325,16644055130),(1326,4612235521361185693788),(1327,56220363850884820115079200),(1330,128653062004760),(1332,1139539911361700027),(1333,139104933011633),(1334,481935743771099215),(1335,138554169589871),(1336,12282314902),(1337,58639802157850231854784650),(1338,1089977221353717857),(1339,15637807274),(1340,35667554893689309088047126),(1341,4612167953620799184925),(1344,5111766421789067593097294580523025),(1345,38690238350585757914365969),(1347,8928800659505587011643),(1348,1089955232597753970),(1349,1089971176120139839),(1350,8670843515787885863050),(1351,16241844347),(1353,7158178974896976216202),(1358,864788442750910480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb4101862707ed 0xd963dd814e8683 0x6940e2820113ad 0x68c2c580fb0b0a) (w 0x4d42418680834b 0x7160b0858b08a6 0x5840a688791209 0x135c4f8857c8403)) (q (w 0x68410881d903d2 0x80c0b08201038a 0x162c07d8585005a 0x1a041a48340838b) (w 0x3ec2c2802d026a 0x1a02100c58b08a6 0x151c1008a770c26 0x3ec2c2802d01fe))) (q (q (w 0x14bc3cb858b08a6 0x4fa100c3ed0c4e 0x714297820102a6 0x4fe0d1858709f6) (w 0xa0a0e2c97d08a1 0xa2412e85690cd6 0x23d41d7804306e6 0x1614100ca77029a)) (q (w 0x4d40e2425d81f6 0x1e5c4b7825d84ba 0x3ec0168203061e 0x16240d281a312fe) (w 0x5843f44283827e 0xa0c0b082010683 0x1614016813f0b12 0x4fe0d281a301f6)))) (q (q (q (w 0xdcc0288255102d 0x22c40dd83af081a 0xd0453b814d11ea 0x3ec2c2802d02c2) (w 0x80c12e802c80a3 0x16240288797061e 0x5741e3858b0792 0x68c4bf81a5027e)) (q (w 0x1462c380fb0b0a 0x14419287650645 0x14607d8585005a 0x10ec42785cd07b1) (w 0xc8c1a985fd06f6 0x69c379413f864a 0x69622b857c8347 0x162407f88df0af9))) (q (q (w 0x6e449a83af0512 0x7ac0b382110256 0x80607d8585005a 0x7f61c8841d03f9) (w 0x4c41ba85690af6 0x57442481350b06 0x151c0ae86ef0a8e 0x97607d8585005a)) (q (w 0xc3c1ac85e50af9 0xc3c02880ff03c6 0x764100852f0f2e 0x78e12e80fb0b0a) (w 0x69410183530389 0x10441af80fb0b0a 0x29da0d2c1e30b16 0x6942c1813502ba))))) (q (q (q (q (w 0x69607d8585005a 0x15f42c486a908f9 0x56409e83590972 0x13ec0d28797007a) (w 0xd2407d8585005a 0x71607d896e834b 0x17e2100c0ad0f01 0x6c10087fb1086)) (q (w 0x1a0409a814b029a 0x151c02881e3034a 0xb40e280fb0b0a 0x53c378801c805b) (w 0x146480801d8cbe 0x13c207dca3909e5 0x14ea0d2c02f007a 0xb3423b41c5932e))) (q (q (w 0xe4c22841e38592 0x133406f84ac8403 0x1600282be8407 0x976471813310f1) (w 0x1ebc23f804d10dd 0xa0e12e8109033a 0x21c23f8a3b146d 0x64c164c283010a)) (q (w 0x12042c942cd8506 0x204262858505aa 0x16f414185bf00ee 0xb26164817306d2) (w 0x65c0a8803114e5 0x1fb419386ea8683 0x4cc3d04369822a 0xa0c2ae894286e7)))) (q (q (q (w 0x203c2c94381859a 0x524093840b058e 0x161436b85bd0212 0xa0c03b8a3b0096) (w 0x4cc00382c9059a 0xf7422842838702 0xb361f2896a8593 0xc4a1c0c0850f5d)) (q (w 0x9ac02b439b859e 0xb7409385fc80af 0xe86120875284d7 0x4d40a6811b0bc5) (w 0x76434687f087ab 0x18ec076880d0646 0x12c02684a30026 0x112421e83d50092))) (q (q (w 0x247409a85a30abe 0x7b40ea43e58836 0x1036041869483ab 0xe7414a80f90945) (w 0xdd42d18447087a 0x119c3db85bd0efa 0x24741f281c503d6 0x170a14ac41b0856)) (q (w 0x6e44da88b70d0a 0xa540a982110342 0x7140f586b5078e 0x106c222843d07ca) (w 0x288a14ac5a30856 0xb742de839d851e 0x168c48e842b0512 0x168c21e831487cb)))))) (q (q (q (q (q (w 0xc5220bc29505e2 0xbc42d1843d07ca 0x1c6c1394295852a 0x105a1f2c2dd04e7) (w 0x168c0ae85bd073a 0x7ac3d64295852a 0x3940ea84e2873b 0x4d4547839d038a)) (q (w 0x10ac20d85a3052a 0x75426c4295923a 0x1064215858d01ca 0x106c48e8135052a) (w 0x84c0d787ac873b 0x36c1ce81c503d6 0x106c48e81350856 0x84e2a58a68835f))) (q (q (w 0x5f408d83410339 0x112421e820b0342 0x10ac0d78213038a 0x4d440681d10a02) (w 0x152c48e88d702a6 0x74614a84190836 0x1143f883230c75 0xd061ea813502b6)) (q (w 0x48444888070b25 0x4d4224843d0296 0x7640d78213038a 0x10ac0e883410932) (w 0xa5420c841b123a 0x10f40e881d90d1a 0x6bc10981c50892 0x10ac48e82950832)))) (q (q (q (w 0x55c2c941af8836 0x7141a088910932 0x235c0a581eb0242 0x10642a5842b02a6) (w 0x106c48e8135052a 0x4d443c8a8c83a3 0x76428080310f5a 0xd0424c80e70412)) (q (w 0x152c224843d07aa 0x247409a82950832 0x7440d789b50836 0xc453481c48063) (w 0x152c48e842b0836 0x1632018c2950832 0x7b43b740e79046 0x4e609c8846835f))) (q (q (w 0x185415187db101d 0x64c03b816d07c6 0x20b40b9817108f2 0x121a0e2c1730062) (w 0xf8c1b741d185a2 0xa5601884508427 0x14ba1a0c21308a1 0x7121cec53b1332)) (q (w 0x199c16041c5810e 0x278c2d042c18402 0x71406b860a882f 0x27e4407856a838b) (w 0x106e07589da8833 0x1682215c2130ad1 0x1d621ddc8850776 0x28c2229c2a314da))))) (q (q (q (q (w 0x11ae4d681cb02b2 0x11ac236c1090331 0x177c09d446b835a 0x6b4019814b1296) (w 0x11de23581590212 0x6b43a289f31295 0x26b421881590212 0x53223bc47708d6)) (q (w 0x1d1c4a5447d81a2 0x56408481ad0e8a 0x17020d6c46b08ee 0x261428d428f851e) (w 0x19cc06b819c88d7 0x6b60d681b10212 0xc4a0d8c2a31151 0xe8c2ae447793d2))) (q (q (w 0x12bc4f487048747 0x7ec45b82608903 0x120c4e283148907 0xbc28a844302b2) (w 0x3e444280f301b6 0x9840c289490ada 0x26ec18b448383f6 0x36c22188850906)) (q (w 0x252407b856d01f2 0x120e0fd8261030a 0x7ac275c7190af1 0x13ee01785150886) (w 0x20a2275c44309d5 0xebc14e8983078e 0x6a427d84eb0d66 0x36c22685771376)))) (q (q (q (w 0x15b407984d501f2 0x6144a480f7096e 0x120c0fd826102c2 0x13ac49a88f489d7) (w 0x120c0fd826102c2 0x13ac09a847c89d7 0x252428a848302c2 0x7ec1308185005e)) (q (w 0x120e48c850688fb 0x178a23ec47d09f1 0x25b423e44eb8e1a 0xbc44b851489f7) (w 0x19b40568171033e 0xbc28a84fb009a 0x145423e825d08fa 0xb5420c425d805e))) (q (q (w 0x11340eb81c50aee 0x20425b80770ad2 0x199405786d70aea 0x12c01785150266) (w 0x97404380850cda 0x4243a1425d88fa 0x7160e2819c8833 0x1baa00dc01b0575)) (q (w 0x89e0098473044e 0x253c3e0406580ca 0x11f60b183ae8577 0xfba0e2c1c50331) (w 0xeba1f7c449087a 0x4243cc44fb86b2 0x6c441455d923a 0x157405780ad0eb2))))))) (q (q (q (q (q (q (w 0x1b5a0e6c91d039a 0x734176837386e6 0x11c20e6c559123a 0x1564084855d8f42) (w 0x73648e81cd0bce 0x2472032c5e700c9 0x4443cc436986d2 0xc9c1e2457f923a)) (q (w 0x66c1b4800d0afe 0x14c2006c91d0f32 0x10f426c8a650e92 0x10740f581ed0892) (w 0x6cc0ec81a1039a 0x3448e808700ca 0xb3c4c1400d8806 0x247400682ec80cb))) (q (q (w 0x143c20f8536801b 0xda617886a0839b 0x26a2006c00d0bd5 0x16322bfca57083a) (w 0x6bc2bf458592ea 0x119a2bfc5850bd6 0x17ac06d857f03d6 0x29d4187457f8806)) (q (w 0xefe1e683be8bbf 0x222a2f0c4610dc5 0x1f9412e45e5871a 0x17f6431825c8bcf) (w 0x1e92152c2a504b9 0x213412e46138656 0x946128825c8c4f 0x1b72333c87304b9)))) (q (q (q (w 0xf8c15046738376 0x1a161f182c28543 0x972100c3e70401 0x116c1fd46898ece) (w 0xc360ae830c8d17 0x19221cbc465072d 0x4d40824649861e 0x117e22f8450820b)) (q (w 0x2752346c1350299 0x12c305445b88b6 0x192613086488c17 0x1bf234ac9c71075) (w 0x169a33fc8810cfe 0x265429b469d90fa 0x1fbc53288190d3f 0x10f40e981d903d6))) (q (q (w 0x100c2bf800d0892 0x8fc09280248d43 0x11cc08b814f0ea6 0x34c1e28585064e) (w 0x2bc00680d50fde 0x247435080ad14ca 0x18f420e875881a7 0x13435346a1815a)) (q (w 0x75c05786a10d53 0x32c09188aa8d67 0x1341908403035e 0x247400483c50d66) (w 0x764104869e8d6b 0x54c35a81d30ce2 0xf141938321022e 0x112421e8009009a))))) (q (q (q (q (w 0x1acc48e80d30afe 0xc861aa83268413 0x269c32781bf03b5 0x7640f5869f07de) (w 0x4cc10486a103a6 0x100c2bf891d0d66 0x34e00687ef01a6 0x526026810b0291)) (q (w 0x76e2ab841f0a21 0x1562069c0d30bd5 0x13fa104c54b083a 0x246a1f7c5071076) (w 0x34c016441f82ae 0x28426d40d3801a 0xa144fb857a8aff 0x5cc2f542858e02))) (q (q (w 0x2044189400d801a 0xb443ae4671862e 0x271c17b84ba8d43 0xc5618b831505a2) (w 0xf52359ca1d0a35 0x4541a34035806a 0xd601a863a8d6b 0x1b021c3c3870071)) (q (w 0x1c8a1bec37d08c6 0x7cc06144638356 0x12bc0d585248d73 0x2a60f680a88d93) (w 0x1234247861f094d 0x1b7608d87388c3f 0x7f22ccc8ed0b31 0x16342b6859f0156)))) (q (q (q (w 0xdf61be8a3c8157 0x14d429e88890961 0x20ec2df46e38a66 0x1bee2bb85a50de7) (w 0x182230fc61f0935 0x48c3cc470182b6 0x266a382c10913fe 0x6d43028199024e)) (q (w 0x15b2386c1090452 0xbdc2bc4711862e 0x1c6e163875c8e33 0x5600b8015029d) (w 0x15aa00bc8f90a3d 0xe4c2d847198e32 0x5b431547238aee 0xec418c8323076e))) (q (q (w 0x1c9e404850c8e4b 0x2de05b81ad0059 0x289c02d8a0d0dc9 0x48c0f880bb017a) (w 0x1b960d081d90376 0x136c29980e10935 0x6fc22a40e19312 0xf343664237846e)) (q (w 0x1ce61b5887888ab 0xf3415785eb1146 0x96c4ac86e50062 0x27cc2e68305046e) (w 0x4f211bc031079a 0x1f2c16f81f114d6 0xf3415982371052 0xc41e686cd0062)))))) (q (q (q (q (q (w 0x57427d42378c1e 0x1fc0268024855f 0xcbc1208716860b 0xc642228447141e) (w 0xdfc3d3834902d6 0x100405b89f30db6 0xf3411b86cd06aa 0x52a197c0310c1e)) (q (w 0x1b6c419840186d6 0xcbc49b8123023a 0x17ac018860f046e 0x3ac4c286b2846f) (w 0x28b2197ca271366 0xd2c34544fb846e 0x74c15e89c08b9b 0x4c447c40c38186))) (q (q (w 0x1a2e08b8150857b 0xa8c3f1808d0589 0xb161ad8450811b 0x137a1adc42f0071) (w 0x1a7c324442f8722 0x84e10982948c93 0xeba217c42f09a9 0xd4c3c8815d00a2)) (q (w 0xc643654051871e 0x1b96086865c8db7 0x16d239fc1ef08cd 0x212c2ba405180a2) (w 0x10ac01885690ad6 0x169407684a48857 0x227417c89508ad3 0x22723a4c313062e)))) (q (q (q (w 0x125a3b2c0f301f2 0xb4424b476787d6 0x115c07b84870626 0xc0e06d849b0606) (w 0xf43b384110ed5 0x122c24d830308ae 0x1d342464303835a 0x18c31543038606)) (q (w 0x394258406382ea 0x136a24bc4a9097a 0x2294282474d81ba 0x1dbe52884508ecf) (w 0x2523bec5f90ff5 0x5bc225409580de 0xa442f4444b8792 0x1e0616782be8bd3))) (q (q (w 0x14ca006c00d0061 0x19c176478b90aa 0x1bae0b986eb078a 0x1e5e25d84130995) (w 0xc3c22e84571341 0x1eae11f87528f4b 0x2932244c8570911 0x45c46947b58716)) (q (w 0x7d40ce47b79056 0x4ac19f41198232 0x2140438484867f 0x29405187568f97) (w 0x1f961f5802c8fb7 0x1f3420547e9830a 0x27342ce47cd86b2 0x23ec0ae85068fd7))))) (q (q (q (q (w 0x1eec41c814f0a0a 0x32c06880cf0c8a 0x223401e88c503ca 0x32e13081fb0846) (w 0x19940988133002d 0xbc04384730096 0xc9448a831904ba 0x11c43fc4017822a)) (q (w 0x45419280171042 0x148c43d882e802f 0x45400b831f063a 0x5e11480cb005e) (w 0x45443381f50e69 0x32c00b81e58d6a 0xd1c39a8866802f 0x8e403a80988197))) (q (q (w 0x2dc151872480eb 0xc743b8844d0826 0x11ca04cc3b1064a 0x2642f187af009a) (w 0xc9408a831d0ee2 0x26600b83b103ca 0x4d406880cf03f1 0xbf437a875083f3)) (q (w 0x7e42828017118a 0x9840fd888d007a 0x234200bc25d0132 0x36c07886451506) (w 0x974221888d007a 0x79235ac0170133 0x1340094751864a 0x1fb6515831d0bc6)))) (q (q (q (w 0x1fb43a8837308e1 0xdce08a8669014e 0x1fee239804d0749 0x1fec02582bd0cc9) (w 0x1d4448a81e50632 0xbc08a825d0a3e 0x202618f81e4900f 0x79415187710e49)) (q (w 0x201c18e88090a46 0xbc08a8373016e 0x1ad400b8413089a 0x796043896c802f) (w 0x28c30d8373809a 0x186a35ac02f014a 0x2a0c24641e583ca 0x36406d80f10a36))) (q (q (w 0x97422181e5010a 0x1ec2078c6b5005e 0x146c12e844305ee 0xbc0788049091a) (w 0x11da078c2610bda 0x11da0f2c0db01de 0x79406c80810d66 0x3c4025851b05ee)) (q (w 0x110c01785ed0d6a 0x65c10640f184c2 0x12c00381d702a2 0x79605381978266) (w 0x186417b80eb0dcd 0x214043892f105a 0x114c12e46b58886 0x1ec6026896c88a7)))))))) (q (q (q (q (q (q (q (w 0x1ebc403c96103ad 0xbdc229481182e2 0x204430384790c32 0xbb4191863b0f62) (w 0x5c13081e50d6a 0x26604c80f1014e 0xcd2078ca7b04b9 0x3c20f2c19f0226)) (q (w 0x1bac3ac84790546 0x2143b8882d0c76 0x7dc3f940f1810e 0x7de043800f015e) (w 0x108c0fb80f10f95 0x6c43ac40f18132 0x5c423a860708f2 0xc8c31d87df02da))) (q (q (w 0x26400b833505da 0x3c43d880f10846 0x6c6057819681e3 0x7de13680f181e2) (w 0x17e445c815d0905 0xf421180d10fbe 0x9840fd88c509ee 0x7ec21188390a0a)) (q (w 0x1bd43c7426d84c2 0x97c13081fb0a12 0xc8c31d850504ba 0x7ec00b81f704da) (w 0x3c446282fd04c2 0x8340a840178132 0x5c003804b0266 0x5e078803d019e)))) (q (q (q (w 0x3c606d80f514bd 0x28fc4fa844308ed 0xbc00b809904c2 0x26601780170a36) (w 0x17b4040886111c5 0x5e13080170132 0x26622180df0dcd 0x13403f877701b1)) (q (w 0x9b60fc803c83ef 0x12bc43080f70c39 0x5c211802f0132 0x5c49580b305ee) (w 0x3dc04c84c08167 0xbc059851d007a 0xb417b8017035a 0x137204cc017035a))) (q (q (w 0x6b401e80f304da 0xfe40c3880e8167 0x110c29285170792 0x6b4278802d089a) (w 0x148c494802f002e 0x61e2118017005e 0x14740c3831f0dc9 0x26400b802f0166)) (q (w 0x12407c88ba8133 0xbc24040b382be 0x5643d44187889a 0x3dc483851704db) (w 0x2cc2468291030e 0x90401784f105ee 0x26400b81ad005a 0x56434640b384ba))))) (q (q (q (q (w 0x324114877c830f 0x12c026863b0646 0xcb4059803d030e 0x26600b81ad0132) (w 0x18643ea81591179 0x12c02680c90c76 0x6b401e8187026a 0x26401780170a36)) (q (w 0x2ce0dd80168133 0x2cc0ac891108dd 0x1a02059c0170846 0x26f440542fd82c2) (w 0x3cc07b851b099e 0xcd6017821701b6 0x12321e4c0b3002e 0xf240a9815f0c4e))) (q (q (w 0xbc04c851f002e 0x14840b083348793 0xbc05980170792 0x2cc04c87f88167) (w 0x26435e859e8167 0xf407c83950776 0x1e7c00b81ad0166 0x3cc27380db02a6)) (q (w 0x6b4059803d04ba 0x53219ac0170846 0x1e6c1b380430262 0xe541dd844f0826) (w 0xddc12f833501f2 0x6b4059803d04ba 0x1f1c24f4335802e 0x26419a84df0b3e)))) (q (q (q (w 0xf407c80f309ce 0x5c21181ad0166 0x974181849e866b 0x2cc01e80f90132) (w 0x110c42b8017035a 0x3cc27380db04ba 0x108c0d680b3007a 0x9742218489002e)) (q (w 0x3cc27380f901b6 0x108c0d680b3007a 0x9041434303802e 0x27643e0859d0086) (w 0x2640b0868104ba 0xcd421183030b42 0x5c0d6802d002e 0x2663c185bc802f))) (q (q (w 0x14241b9855f0fe5 0x11e2143c53b03f6 0xc0e0d8820d0f5e 0xcd62e283350b29) (w 0xd9e08487a1033d 0x14ec0fd85090266 0x74c0eb833503d6 0x74e01785230abe)) (q (w 0x41401782870a45 0xbc29183950396 0x12c23c410583a6 0x199c2634377809a) (w 0x71403b80810b86 0xddc1b988830606 0x161c3f687510b5e 0x7ec28481710212)))))) (q (q (q (q (q (w 0x157c08282710a76 0xcd40e9802f0a46 0x165417c85e0820b 0x3e42d184e30946) (w 0x6b454580db01e6 0x14241b9847883a7 0x74c29d81fb015e 0x414017852300d2)) (q (w 0x11e404381e483a7 0x7ec05780ad0a12 0x41401785230a76 0x11a42e2430383a6) (w 0x16542f380170b6e 0x2a2c07985a309c6 0x27c0e98303035a 0x4160178523020a))) (q (q (w 0x165434685e70b6d 0x148c2d1809f0192 0x2a2c07984e3005e 0x4142de81ad02c2) (w 0x171400b85948193 0xbc29180c90c72 0x157c305836683a7 0x148c29d81fb0a12)) (q (w 0x14220e9c1d3005e 0x73c29d81fb1466 0x16f401785230192 0x532064c1d3020a) (w 0xddc0ae82870396 0xbc29181ad02e2 0x4142de80c903a6 0xc0e03c8250850f)))) (q (q (q (w 0xc342c388dd0b5e 0x4d432683250376 0x3dc26381d30396 0x7ec29d802f0a46) (w 0x16f41438a8b0a12 0x9c45404105820a 0x168c27184a3020a 0x36c29d80f301f2)) (q (w 0xa1c2848a8b03f6 0xbc291825d0886 0xdbc14a40c98192 0x177c2d141058192) (w 0x4162ef810483a7 0x9c62e186d50a11 0x6600f80190bc5 0x138c3e881610131))) (q (q (w 0x14ec0e181d903be 0x3241b7857506a2 0xfca00fc1d3082a 0xb741f941c384e6) (w 0x71c0ae81d90386 0x74c543801f0b8a 0x70e0908742803f 0x168a00fc031003d)) (q (w 0xd4c3fe4105820a 0x1e0a0e9c30d0e7a 0x177c01880c906de 0x170a0efc5a30aea) (w 0xb1c47982cf0e9e 0x74a139c5a30b0e 0x20441041d382ba 0xcd60b089aa850f))))) (q (q (q (q (w 0xa442ef8273062d 0xb8a139c5a30aea 0x3a429d84c702c2 0x168c13980db01da) (w 0x16f41c6810484e7 0x1e4a082c57504e6 0x1243288163023a 0x16da139c1050946)) (q (w 0xeb416e837503fa 0xc5c3ae82890b8a 0x23cc2ef85950aea 0x253409881630b0e) (w 0x14ec07581050946 0x168c0ef85bd04e6 0x27c00f41df898e 0x1a34544852301b2))) (q (q (w 0x77c07a804912ba 0x128c4a6813102c6 0x22042e1401f820a 0xc5c39682cf0b5e) (w 0x7f41ba83ad0512 0x16542ba801f0b6e 0x58c2d185df0b0e 0x414251894d0262)) (q (w 0x4544408270803f 0xa241a4872d0b5e 0x7f41ba83ad0752 0x161c2ca85750b6e) (w 0x12432881630b46 0x414251894d0262 0x11e20fec2730a76 0x25c40fe895d0c12)))) (q (q (q (w 0x14ec00f80e509c6 0x1242d1816304e6 0x26408284a303be 0xdbc01880c90aea) (w 0x248a00fc5a30bbe 0x48c0a5409990f2 0x2112064c135022a 0x4c022848f0526)) (q (w 0x14b41c680c910ca 0x4542f1852b02e2 0x6b409a873d0a72 0x1992022c1350132) (w 0x18ac04281ad10a6 0x3260d688e68133 0x1dc06486530739 0x185c03e84b100ce))) (q (q (w 0x6b43158099026e 0x6d435b853c8133 0x12c4297864b0692 0x840418869068a) (w 0x18ac49181a10132 0x8608a81ad061e 0x9341d585e50a71 0x12411f8245091e)) (q (w 0xdac0a786630086 0x1b7409588790a5a 0xc7440d882f03ea 0x8408a852b0f46) (w 0x8640481ad008a 0x1dba022c3410a5d 0x2474130830f0c8e 0x112041c1ad0042))))))) (q (q (q (q (q (q (w 0x6141f686010712 0x14dc1968261061e 0x6b40108325123a 0x1dac29640458106) (w 0x20e29b8261061e 0x45402281ad122d 0x3260ae867a8133 0x198c296823f0bc9)) (q (w 0x53c2478539024e 0x5740d681150132 0x26608a8099029e 0x6b4295855d0749) (w 0x73404141058086 0x45402281050266 0x8404c80430cca 0x20e0d6852f07ba))) (q (q (w 0x20c29e870d12ad 0x264021814f008a 0x56c041c1ad022a 0x6d4164853c8133) (w 0x29440ba80d30a5e 0x19ec01980470c2e 0x8402280830132 0x6b4130830f022a)) (q (w 0x12dc1c684c48043 0x132c00b84ba808b 0x2660b488908107 0x41632083370071) (w 0x16408287fd0045 0x58c328874b023e 0x13140248249129a 0xe4c1c684c30982)))) (q (q (q (w 0x1942082c4b70722 0x130a0c2c049021a 0xbdc21641cd8e5a 0x2641d484cb06ea) (w 0x1acc19783310692 0xf9c12081cd026a 0x119414481850982 0x7fc41180db020a)) (q (w 0x58c4a684b70972 0x12f40248651020e 0x4b402c4099941a 0x36c0b18099075e) (w 0x16204cca0d0092 0x12406d814f023e 0x56c5064185941a 0xcbc00c8a6483bf))) (q (q (w 0x12b449683eb08a2 0x28340ad81848033 0x1244858088830b 0x4d41974089941a) (w 0x43426081cd0402 0x208c23281df029a 0x106c25b84b903fe 0x28340248099098a)) (q (w 0x12f40448085125a 0x2834024829901b6 0x29405186d28113 0x125c06d808901b2) (w 0x226506804903fe 0x90c00f82750f29 0x12b412682cd0536 0xe9402986dd004a))))) (q (q (q (q (w 0x1c4848049029e 0x14e4c88450804b 0xbc0128113022e 0x36405386b3065e) (w 0x36c24b810508ca 0x264506804903fe 0x960448185097a 0x22401280870031)) (q (w 0x36c506810508ca 0x6625e84b903fe 0x2332012c877096d 0x53a044c229044a) (w 0x84410a811d01a2 0x13fa04cc1eb02b2 0x1632082c50708c2 0x141a0c2c59308c2))) (q (q (w 0x1c220e6c4c500f2 0x1e920efc4bd00f2 0xefa0fec59f08c2 0x1492108c9370642) (w 0xefa10ac51b08ba 0x5ec03583cd04fa 0x196c13c81eb02f2 0xc3a112c30f035a)) (q (w 0xec442742458132 0x1484230851a8493 0x138423084da849b 0x286050818484e3) (w 0x9f20c2c32b0aa9 0x1b1a139c64f079a 0x180c00f427d8f1a 0x153c22b85668527)))) (q (q (q (w 0xb260dd830e8533 0x196c32682450169 0x916187846f061e 0xb7632d87c11121) (w 0xb7432d80b51209 0xb76187824503d6 0x71c00f81310d21 0x93413880a102fe)) (q (w 0xb7449a81bb020a 0x7bc0ec81ad087a 0x564187824503d6 0x564187417f861e) (w 0xb761ab8244838f 0xd8c1db82e714b5 0x10f40b7831b05ba 0xdd40fe8441087e))) (q (q (w 0xea43a1810d0cde 0xc3c0f5865b0386 0x7f612281c702fe 0x7f4155c2ab003d) (w 0xea43a189010862 0x5fc0e3865b0386 0xc3c12281ad03d6 0x9cc1ab801e83fb)) (q (w 0x9140fe8935044a 0x9c4050830f02fe 0x9140f781fd126a 0x24d408240a1861e) (w 0x28418781ad0cc2 0x28449a824c8143 0x854187824503d6 0xc3c12281eb0142)))))) (q (q (q (q (q (w 0x416428801e8143 0x19620bfc3c1003d 0xb2437b41fd8142 0x9e40fe80a10532) (w 0x83c050c1c70142 0x18c00d8756838f 0x2bc2f886650e3a 0x1b5c38e401b8bea)) (q (w 0x231a00dc01b0bea 0x28422840638142 0x182c35485f883fb 0x29c2107c56303ae) (w 0x24107817d010e 0x114210ac8a102fb 0xc405087230036 0x270c16b4225841e))) (q (q (w 0x7a40f580f70b4a 0xf413080db01f2 0x142c10a822503f6 0x2840be875702e2) (w 0x5f40d8834c82fb 0x6c0fe417d841e 0x83c391817d0062 0x7ec14a417d83ae)) (q (w 0x6c2b187ed0a16 0x49c436892b0a7a 0x1cf42df838d021a 0x4d42bb817d0fe2) (w 0x134517401b8142 0x17f42cb401b8036 0x12942dc80430b4a 0xb120bec01b0092)))) (q (q (q (w 0x21406982ed0c56 0x6c3df817d02e2 0x284025804d0eae 0x142c3f489a483d7) (w 0x15dc0be85b903d6 0x1daa00dc0a10036 0x1f5400f417d8142 0xf9c010853483d7)) (q (w 0x1eda107c52f0c46 0x20cc2014215863e 0x130c20884ca844b 0x6843578a64848b) (w 0x1fbc2018211037e 0x11142248225077a 0x8dc0b9802d02da 0x64258422581a6))) (q (q (w 0x185c380848e849b 0x93430580eb01d2 0x1212138c0db1166 0x2254026804b037a) (w 0x29c4a985f8837b 0x6f4070852b0c16 0x9b402780ed01c6 0x13e06d817704e2)) (q (w 0x1fc06c81cf0d4d 0x297423f41bd81b6 0xe141e382f712ee 0x27cc2a585590ace) (w 0x3e112800f0466 0x5dc007860b0bf1 0x3c305875a801f 0x9b40278895037a))))) (q (q (q (q (w 0x3e06d817704e2 0x4b437083450509 0x290404980970776 0x51c037805111ea) (w 0x50c0df80430092 0x1f54460807b0fbe 0x13e06d8009015a 0x21bc06c80a71155)) (q (w 0xc9c239811700fe 0x182c02783c5112a 0x36c457800f01b6 0x24f40af88b0809f) (w 0x23d20dec0db06f2 0x123c43b89b102c6 0x3a42968261041e 0x13c0de824d01d6))) (q (q (w 0xc42007c00f044a 0x272416389d30776 0x28406d8a4f0d9e 0x2841128450809f) (w 0x14c41078762837b 0x1acc075802f0a5a 0x8ce0508a49049a 0x2104059c0b30a4d)) (q (w 0xd3c17e426d805e 0x80a138c38f0b6a 0x9c40de804f07d6 0x3fc11981ad04da) (w 0x36c457404f801e 0x141c0b1867e837b 0x13f424581dd11f6 0x1ee449f862909e2)))) (q (q (q (w 0x3b407f83eb001e 0x77602781bd041e 0x279c2aa86ad0939 0x3940ee81b7050e) (w 0xf9c0de820f01da 0x13a0eec04f01fe 0x1d8c52142038786 0x7740ff8a451482)) (q (w 0x284007820304da 0x14fc52886d083ff 0x9b40ff88af1486 0x774027800f01b6) (w 0x57c3d441ff8406 0xe3c33f85b48467 0x9ce0ad81fe84e3 0x2234139827108a1))) (q (q (w 0x77410181ff0466 0x36c112800f009e 0x284029400f8142 0x14e0508754809f) (w 0x776050838d073d 0xbea0ffc2a30d85 0xc7c38e42038142 0x28416642338be2)) (q (w 0x9ce358898284e3 0xf4a13cc31f003d 0x17e400f42858762 0xa661d88324852b) (w 0x7a162c3b9003d 0x28410542c9877a 0xb3605083168417 0x7a16bc0a10625))))))))) (q (q (q (q (q (q (q (q (w 0x2841fd42dd879a 0xb9e05083f685c7 0x109a153c3b1054d 0x28421442fb8142) (w 0x5ce0b9801e861f 0x7a0bdc3b102f5 0x5dc00f4311879e 0x5d60ba801e82ef)) (q (w 0xc8a103c0a1040d 0xec436243138762 0xc7e238801e862f 0x7a191c0a10ec5) (w 0x28434d43258ef2 0xcde050896a865f 0x7a1a0c761003d 0x175400f43018602))) (q (q (w 0xd361d8834c86a3 0x7a0c0c0a10301 0x21c400f43578ee6 0xd9e3cc801e86c7) (w 0x24a21b7c747003d 0x24dc00f43778762 0xe761e2801e86f3 0x175a134c269003d)) (q (w 0x259400f439f8142 0xeae1fa801e874b 0x17da1d6c81f003d 0xec438e43b78142) (w 0xef61d887ac8773 0x7a1dfc3b10ce9 0x262c00f43c1924a 0xd76050835c878b)))) (q (q (q (w 0x7a0b5c16b003d 0x2844e843098612 0xd8605083608793 0x1d121e6c3b10d7d) (w 0x207400f43cf8762 0xfb61d886b087a7 0xa821f9ca6b003d 0x1b5c00f42a18142)) (q (w 0xfde418801e87eb 0x7a1fcc9f3003d 0x21b400f43fb8cae 0x105605088028823) (w 0x2632100c0a10401 0xec409f441b8142 0xe6e050839a827f 0xb0605083b10581))) (q (q (w 0xc218ac0a10629 0x89c00f40318762 0xbb6176801e844f 0x19c2213c3b11239) (w 0x2843a444298142 0x2a6054801e885b 0x7a215c3b10855 0xec4109443188aa)) (q (w 0x1c1400f42138142 0x3c605080f0887b 0x1d4221fc809003d 0x2843da44418762) (w 0x113e05086e68887 0x17a2228c77d003d 0x1bac00f44538142 0x115e48a801e88ab))))) (q (q (q (q (w 0x1c4222ec60d003d 0xec40ef40a18142 0x846108801e83bf 0x7a230c62f003d) (w 0x89400f4215842a 0x3e007801e844b 0x9ca00fc6a3003d 0x69c27d42738762)) (q (w 0x5c42ed43b1936e 0x1340258619010a 0x11a60d98a0c88cb 0x11a405a841f0b41) (w 0x684232851b005e 0x107e24d81ad0a66 0x186433b83cf0649 0x2052232c04d0096))) (q (q (w 0x107c23244698ba2 0x9041f38330883f 0x232a198c56d0afa 0x169a232c893002e) (w 0x982238c58d002e 0x284c2d241fb83f6 0x2b4057801288ef 0xc4c22844798112)) (q (w 0x11e4044860b1256 0x12062e581fc88f3 0x120e27e80170a19 0x169a242c99d03f9) (w 0x15e42cc84a70e16 0x123e3ae84ca8913 0x125e02581370d4d 0x128e09b829910cd)))) (q (q (q (w 0xe72253c62d101d 0x53a263c1791202 0x69406884db82ba 0x1d9c42d850289c7) (w 0x34427181070f76 0x13c409a802d019e 0x138e017825d034a 0x2ce01780b30a31)) (q (w 0xe6a282c8eb0a49 0x3ac00c439b85f2 0x146c41d85148a13 0xa8427e45238a42) (w 0x14de16382d68a6b 0xb5a29dc7370a05 0x13f427f855985f2 0x13340d280db058e))) (q (q (w 0x157e14882cc8abb 0xb42ae822f0a69 0x15760d281fc8a6b 0x13ca2bac0990a19) (w 0x1caa2c3c0eb1392 0x1666086859582b6 0x13fa2d1c7c30999 0x11622d7c4cd01be)) (q (w 0x122c26681ef83de 0x3ac07480df09e6 0x13fa22cc4ad09fe 0x1164080848b01c6) (w 0x39607284fe8b6f 0x16de07285b709e5 0x3b427981b90df1 0x16dc26684ff08b2)))))) (q (q (q (q (q (w 0xec0ad80548373 0xee02480d90c4a 0xac01d87010fe9 0x13ca22cc0db0077) (w 0x116426680e50202 0x11642d784ac88b3 0x13cc07584fe8b5f 0x16bc22c84ad03de)) (q (w 0x7bc0dc848a83df 0x12b4080848a8373 0x133427f80df01c6 0x38c07284f281c7) (w 0xd240ee40e3899a 0x3b401d848a81cb 0x36c27f81bd09e6 0x1664281403b81c6))) (q (q (w 0x68428588dd08b6 0x122c0b28587042e 0x3ac27980db01d2 0x38c01d84ad09fe) (w 0x1c9c2fa855c8203 0x161c23381b903d2 0x38c06d80e90916 0x12b427f80eb09e6)) (q (w 0x104428141bd8076 0x6e40de83930d06 0x40428384f9023a 0x122c0b282170256) (w 0x3ac27980db01d2 0x40601d84ad09fe 0x76408088010c69 0x122c2c384670a16)))) (q (q (q (w 0x13fc07580e909e6 0x38c0dc850d01b6 0x7f201dc03b095a 0xd3c07d40e38726) (w 0x9e428140fb8692 0x164417c842e8203 0x6f652a81fc8373 0xb9a0f7c23703f9)) (q (w 0xd2417142e7878e 0x11662b4853c885f 0x163222dc2d70a9d 0x26428e44678afe) (w 0x93c412455d805e 0x15fe075874c8ad3 0xb22c3c2890599 0x8be11781fd07c6))) (q (q (w 0x14d40d280ef05c1 0x138c1c188d48b5f 0x29c0ea844f0a02 0x16bc3d3802d095a) (w 0xbc24184f103da 0x13fc29a84f70076 0x1432117c031045e 0x141c1788289074e)) (q (w 0x20ec16b82cd0eba 0x8bc3e784fd09f2 0x8be163803b09fe 0x12c02688950c31) (w 0xe9e481840a8707 0x13fa227c7c10815 0xb421681df83be 0x3cc07c80db035a))))) (q (q (q (q (w 0x250446e448381ee 0x120e07b8483058e 0xb5a271c2a10975 0xf405944f791ba) (w 0x14d614c86e48a03 0x13e22d7c0790d09 0x12f21f7c03b07de 0x1a142d781cd004a)) (q (w 0x4ac1a2823f07de 0x4340ac88dd042e 0xf8c018837703a6 0xb424188af0a02) (w 0x13fa012c535035a 0x22bc271437792e6 0x138e24181ad005a 0x1444dc88af0089))) (q (q (w 0x116012848309c6 0xd141f7823f0b5d 0x14408e812b1372 0x6b401681bb11ba) (w 0x22b401280450116 0x6b401682130906 0x120c3e281a4808b 0x6b401688410546)) (q (w 0x264022802f0a36 0x22b443084af004a 0x9404c8045005e 0x74c29040258906) (w 0x2184191851f13c2 0x146428a851b095e 0x11605b83e30062 0xa8c174827f05fd)))) (q (q (q (w 0xa8601882a104ff 0x11c4ae89710025 0x81422c81530092 0x13942dc856312d2) (w 0xb3c316816f0e62 0xf8c19180250542 0x9fc3764047805e 0xc4023853d059e)) (q (w 0x1682023c02f004a 0x19f42d2420583a6 0x6fc01280470a66 0xbdc05b81a10366) (w 0x11e0d984ff0a1a 0x8161c6820514a9 0x261a109c02f0425 0x2dc02386cb0632))) (q (q (w 0x16440e98592808f 0x11c19b82a1871a 0x11e05b83e30062 0x84c22581bf0aed) (w 0x11c2b584f90af2 0x1312023c0b70366 0x9fc1c688dd0f7a 0x12dc25d82f703fa)) (q (w 0x93425884cb097a 0xf8c0128031008e 0x11e022802f016e 0x84e1c680b50989) (w 0x2dc1f1803103fa 0x11c02281bf005e 0x1fe41b5824885d3 0x25217fc9870fe2))))))) (q (q (q (q (q (q (w 0x13406b80130dc2 0x8a40a78033068a 0x474095812901de 0x9417f81f1130e) (w 0x117c26440958246 0xba404a84b10426 0x2dc1f180250062 0x1160238045005e)) (q (w 0x11425b81bf0129 0x4d414c4045808e 0x11e09189870fe2 0x73c3324045808a) (w 0xa2418a40958c56 0xb1c4b188dc8253 0x132c4f084c50eba 0x12ec25e80310106))) (q (q (w 0xd5447e40838972 0x84e1aa840a839f 0x184c09f883b0989 0x73c10989af07fa) (w 0x12d425b84bd049a 0xef440689ee827f 0x8c14c836b0272 0x8e12482850472)) (q (w 0xd241a983990989 0xb5c17884390046 0x4fc46e824906ea 0x12dc04184b5097a) (w 0x8e0228025049a 0x12f417c824d09ed 0x4e40e782d68273 0x8c0f684a905f2)))) (q (q (q (w 0x12f425b84bb0106 0x8e0228025049a 0x20e0e982990619 0xa6209cc0af0699) (w 0x1343db81170bc6 0x52c0688686827f 0x18408681350bc6 0x11cc056807b03ae)) (q (w 0x4fc29a81350c76 0x185a09fc2870272 0x4fc01141cf946a 0x1aec06c4023808a) (w 0x7b636d8866827f 0x15aa109c88f05d5 0x146401882710542 0x11414384fd0046))) (q (q (w 0xcdc28a42398116 0x13fc23381c88493 0x1382138c0310a36 0xe441c684df03a6) (w 0x20c290428589aa 0xa143bf8515071a 0x3c2142c0b70546 0x1392078c2f90efe)) (q (w 0x3c426784cd04fa 0x10b412482c7059e 0xc40988271050a 0xa8c1f18045050e) (w 0x22c01180b70472 0x34435380ef01b6 0x8e436d84fe81e3 0xa1c011851b016e))))) (q (q (q (q (w 0x92642c808b008a 0xa440c280e50745 0x396196866d0026 0x45c07280a5027d) (w 0x22340a88971020e 0xf8c0128045050e 0x3c40458023016e 0xa9a072c24902a6)) (q (w 0x1ec037806d00e2 0x1c6239886680db 0x9f6026804b028a 0x54406c81070d75) (w 0xf8c446806d04fa 0xa1c0bd80f1016e 0x9404580450046 0x39408b875a80db))) (q (q (w 0x35405280a302a2 0x5140f6406d80da 0x2dc11c81f70d4e 0x396078808b0046) (w 0x35c13e806f0d0d 0x1f6c2ee8616828b 0x41c08b813f014a 0x1b40a2815112e2)) (q (w 0xa1c446816f01ca 0x2dc1f18025008a 0x1b6078808b0046 0x1dc25380fb0815) (w 0x54408b87f501b2 0x8c05b8025028a 0xa1c11780f10472 0x13cc2d1808b008a)))) (q (q (q (w 0x114143802500da 0x1b612481530116 0x1484282853712c5 0x133c447838d0736) (w 0xf8c446803103fa 0x123407685150546 0x51435340a58a1e 0x2dc124806d014a)) (q (w 0x8c0128045050e 0x1b607882390116 0x39633484a30025 0x10ec05c80290125) (w 0x2e41b5865c8173 0x50417882f70a4e 0x27c17580070276 0x25c4072807f01b2))) (q (q (w 0x94018851b014a 0x8e41518045050e 0x3c40458023016e 0x29603681430282) (w 0x39205cc1c9045d 0x2e404b805f116a 0xa1c01880d9013e 0x504098808b008a)) (q (w 0x1fc07240b98286 0x50405280b900f6 0x1efa036c0f100da 0x392052ca55059e) (w 0x1ee03d807f021a 0x102c078812d0135 0x2e60458045074e 0x1bc13882cf0a09)))))) (q (q (q (q (q (w 0x4b40c282670026 0x3c403680970136 0xa8c0228287065a 0x22c01180b70472) (w 0x2e603d80b90262 0x1b407a80270135 0x1140268117029e 0x72430d40278116)) (q (w 0x17c05887f501cb 0x1c1c04b809f006e 0x4c401880f50092 0x384216827080bf) (w 0x614009806f0163 0x25c04d8267025a 0xcb4078806d0172 0x8c0128045050e))) (q (q (w 0x1ec01381310116 0xa1c011802700be 0x9e03d808b008a 0x39405181c90425) (w 0xa8c018809f006e 0x4b41a240378262 0x25c403781470126 0x124383405f81de)) (q (w 0x2e6070842c8147 0xdc05181310161 0x8e401382c7045e 0x8c0228287016e) (w 0x2c603d80250116 0x2c4133805f08e5 0x1b406c814712be 0x1b8401b80a301e2)))) (q (q (q (w 0x1ec11c8023016e 0x1141438027045e 0x56c03640238116 0x13408b814f004f) (w 0x13434540238046 0x8c013814c806f 0x12403687f0804f 0xc5a011c023004e)) (q (w 0xd3c37e829d07b2 0x77c016402791ba 0x17e477856c808b 0x82c1a481a111f9) (w 0x126a036c157102a 0x1ecc46e407b83a2 0x2dc023867a8147 0x2c6407854a808f))) (q (q (w 0x286404183bb0599 0x169a041c0250046 0x261c20f831903fe 0x169408a867b029e) (w 0xf8c01880830b1a 0x8c02380a30f66 0x3440678364808f 0x12c2041c88d007a)) (q (w 0x1ec16889e300da 0xb450c802700be 0x3662af84868147 0x157c24c833d0915) (w 0x1da206cc02d01b2 0x15ac25b84f90546 0x8c50c80a301b2 0x11c041802d07c6))))) (q (q (q (q (w 0x1b420b40a3804a 0x15b424d8045004e 0x286404180a30a66 0x9e02380250046) (w 0x11e14486fd0775 0x9450c82cd0089 0x9c1708047058e 0x6d433d40478046)) (q (w 0x8c01382e1008e 0x1ec03682ee804f 0x1ecc01640479432 0x17c0ae8417008e) (w 0x8c01282c711ba 0xf842be4047804e 0x9402380231432 0x4541a1808c80db))) (q (q (w 0x12f402283490416 0x20ec0ee858d0a66 0x1682022c3e31432 0x114050407b859a) (w 0x28641dd806d00f6 0x9c0a980250046 0x8e013815d008e 0xc743348123105d)) (q (w 0x9e0138441022a 0x7e43dd82990cb9 0x22340d280d1019e 0x9401181fb004e) (w 0xdc03840238b32 0xe240fe4025826a 0x1160ae85b4804f 0x20dc3ac825f0cd9)))) (q (q (q (w 0x109c04f80ad0c7a 0x1b641d825c808f 0x7f2038ca070b8d 0xac4366407b8c1e) (w 0x19e03382470552 0xcec0c7816d02fd 0xc4242408d820e 0x1fa401781bc8143)) (q (w 0x85a051c1ad09fe 0xcda06cc0f30ff2 0x146a072c4ff0fd2 0x13fa051ca150146) (w 0x1682078c1ad0fca 0x11c40de40fb804e 0x28a078c0f10d3a 0x1632051c0f10132))) (q (q (w 0x3ec2cf40f1873e 0x9a42c281bc81f7 0xb41f580990c8a 0x10742a4411789fe) (w 0xd7c04c89d88277 0x7f41c88540827f 0x1fa4017835f03b6 0x151209fc13f0a22)) (q (w 0x7ec09d817d07d6 0xf9209dc541027e 0x82c0d1815303b2 0xdf42b2413f834e) (w 0x50613c85490826 0x155c0a1c2790619 0x1d0209dc0230276 0x1e020a2c21f043a)))))))) (q (q (q (q (q (q (w 0x15820abc21f0436 0xafc2a682cf055e 0xe4c140821b043e 0x87410d85450a82) (w 0x4ee09d855307d2 0x15320bdc34905cd 0x150410e821b0b92 0x4ee09d81858ab6)) (q (w 0xafa0c7c27910b9 0x15320d1c21f0436 0x15942098145828a 0x15241a783fb034f) (w 0x152410d8784837b 0x13d40a0800c83a3 0x55c2a641418276 0x6f42b0854507ba))) (q (q (w 0x5040a28548837b 0x7442a041418aca 0xa240de83510aae 0x124407682cc828b) (w 0x14a410c8145052e 0xb1c09d84f5035a 0x5162a681bd0512 0xd3c37e812306f1)) (q (w 0x15141ee81a283a3 0x7442b081bd058e 0x55a0a0c141028a 0x1ccc259414587ce) (w 0x4ec27a82c705a2 0x5142b082dd000a 0x13a42a8822d0436 0x152411580030002)))) (q (q (q (w 0x15140a0855307ce 0x6142a481a70a9a 0x15141f181a28003 0xc43ec40038002) (w 0x158425980810c66 0x88400182cf05a2 0xf8c09d84f5043e 0x62a680010a8a)) (q (w 0xe2d380990a65 0x136a002c0890411 0xbdc147413b821a 0xb3416b88bf0e32) (w 0xa0c29041418156 0x3c6078851a828b 0x1f7420582bb0b1d 0xb1c16884bb037e))) (q (q (w 0x15ac2c688bf1076 0x10420abc3950af6 0x27b4166418586aa 0xa2413a858d0bb2) (w 0xd640ae82af0752 0x15ec2a581570b26 0x1d3c16c829682af 0x152c33988231486)) (q (w 0x9dc14d41a38b1a 0x1240ad802b00aa 0x6fc45782571486 0x68e0d1858d01b6) (w 0x56c015804900b1 0x39c0d1858d1486 0x55e0ab80db1166 0xb7a0d1c0db1165))))) (q (q (q (q (w 0x16420282570622 0x1f040a7811f023a 0x36c50c815b0092 0x1cec0a741a78346) (w 0x28640ad80490f82 0x53a0d1c1a3034e 0x27404d805d0706 0x18dc205812d024e)) (q (w 0x68c0df80db0d9e 0xf4c01a88f480bb 0x9dc3d3829b0452 0x242c02c805506f2) (w 0x6fc01580490f82 0x68c02e80db05b6 0x14ac076849280ab 0x35c4ee40598a9e))) (q (q (w 0x131a04ec0db0706 0x42c3f08013026e 0x69e0a786a712e2 0x7cc35c827b017d) (w 0x3e00780aa837b 0xad409881bd0c7e 0x4b408f83790296 0xe0c06a809d00de)) (q (w 0x16411e8605034e 0xb6c0df805501c2 0x17416c80db1166 0x20436e40558346) (w 0x90c18280128157 0x4c400783a5092e 0x2741bc815112e2 0x49409380e100b2)))) (q (q (q (w 0x15408d815d02b6 0x6fc02e82db1166 0x1142007c0db0346 0x7bc04483d501aa) (w 0x264416d8243060a 0xc742e5840b08ca 0x56409281270156 0xe940df811b02ba)) (q (w 0x3540f5801280ab 0x1a3402cc135009a 0x172c0f7405d8112 0x3d40d38040813b) (w 0x26a020c02b0092 0x53c09680d701a2 0x26e0df86370816 0x1741e986f70139))) (q (q (w 0x6fc23284971322 0x15602a813d074a 0x24c21b806f03e1 0x35c068837f0026) (w 0x1e9c09e805d060a 0x49c09087c10486 0xde416d83f9025a 0x125c02a843105ba)) (q (w 0x1560df88e9074a 0xde416c83210681 0x2ae0df843105ba 0xd541fe83270681) (w 0x1d742a782948237 0x354244809d03ae 0x52402180490096 0x26440a081310d4e)))))) (q (q (q (q (q (w 0x16d4232800f02ae 0x54370404391ea 0x10c08688c3025e 0x26c16382d90236) (w 0x2ac0df88e9027a 0x4c40a0401580aa 0xb1c46186e1006e 0x114232840b009e)) (q (w 0x540ae8159024e 0x23a402a82250156 0x170200ac1bf001e 0xb343ae82d712f6) (w 0x6640b984188087 0x1c3c1a240458212 0x13e1aa81b50222 0x19e4339823505bd))) (q (q (w 0x10d202ac1670fce 0xc2423089590802 0x26e0dd82dd02d6 0x26c237890f1165) (w 0x26e45988e5002a 0x43410689910791 0x1f040a788b911fa 0x7a427380cf01a2)) (q (w 0x28c0ac88b308de 0x5402a81bb035a 0x10a055c09b044a 0x28c0ac81c311fa) (w 0x1a62021c0550376 0x2ac02181651396 0x6ec00a800f02ae 0x25643c340438136)))) (q (q (q (w 0x10c21882dd0476 0x540dd80550136 0x5ac19083788087 0x5e416681168137) (w 0x10cc14486e10012 0xacc15687890526 0x3c1a2856905be 0xfe4218823b058e)) (q (w 0x47409581b505ba 0xfda04dc0150136 0x26c19340ab8602 0x1b6204dc4310156) (w 0x10c4055809b0e72 0x33c184814a819f 0xfcc05586d906d6 0x1e2a067c4310136))) (q (q (w 0x2f405d805b040e 0x10dc21a81d903e2 0x21e443d836b111a 0x96c1bc81a1036a) (w 0x33c16f825504b2 0x2ac04d83cb07e6 0xb74163823b07f2 0x10c00a800f0862)) (q (w 0x18a43ae84fe80b7 0x170204dc02d07d6 0xb5c3ae8993004e 0x1194112868301f6) (w 0xb1c04d81230086 0x26e0ab800f00b6 0x92c0c181550b81 0xa24048808f0866))))) (q (q (q (q (w 0x1c8410582f505e6 0x14fc16b82cd00f2 0x13bc2d485a70996 0x21ec28d408f8002) (w 0x23c3ae853312d2 0xb400a800f02ae 0x684021805b08ca 0x55c1ff809b06ee)) (q (w 0x23e163805b001e 0x1c6a048c2c706ed 0xad204dc157001e 0xe2c2d0835902ba) (w 0x11942ce81fd0a9e 0x93c46140ab87d6 0xd54202831105be 0x104c04d80ab0177))) (q (q (w 0x16c021808f0122 0xb40ab800f002a 0x5404780ba8137 0x2ae4868752811f) (w 0x26c2d384cb011e 0x3c0ab802d0122 0x1702047c05b002a 0x3c2bc883b0d56)) (q (w 0x169c04781b5058e 0xc9a048c05b0ace 0x11540b983ab100a 0x6d4236409b864a) (w 0xf9c38989e48177 0x54c0ad861f013a 0x5c1638387008a 0x26c05b80bb058a)))) (q (q (w 0x5411d804f036a 0x10c02d808f0122 0x8c43558157001e 0x54202831105be) (w 0x252a00bc08f036a 0x49c09083fd07f2 0x5e04781b5002e 0x12d42a786a10acd)) (w 0x49c1b380b70c0a 0x55c0da840b0c6e 0x5c02d8015001e 0x8b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,102812659482688),(2,13087760507),(6,15704973435),(7,16711041057),(10,16711360626),(11,16711884914),(12,83567246057496),(13,136351992373368),(14,1085494517816492198),(15,131956629979247),(16,15503646784),(17,1892467),(18,8671010148972890308746),(19,549504033309417534),(22,1491030),(23,516155),(24,1007731),(25,11812520075),(26,15772434619),(27,15503540359),(28,129758144512204),(29,12214255649),(30,102816552321087),(32,58639617658870002038685810),(33,16711688306),(34,16711606386),(35,70729060227873191630889047),(40,1917039),(41,549499633517707319),(42,136905372475544),(43,7564079388915934544008),(44,8670843515785134030962),(45,16980582514),(46,1058448728581554290),(47,10201276494),(49,9150638968851359711294),(50,4464643554371925893176),(51,16711835799),(54,508960090112909344),(56,138555109113945),(57,56825417187140972361957516),(58,60755865068537200627622038),(61,1135009368598495294),(65,1040437079254106175),(68,15772180667),(70,4949479931739378698965985494753302),(74,8523238035799848173710),(76,16980123835),(77,1035930730981941362),(80,1035927977571762238),(81,15705055328),(82,1117021357898145879),(84,9334926302439617380466),(85,76170812696495230347042841),(88,878265155162136598),(89,16912957503),(90,139104395673785),(91,1523798),(92,864776900026572888),(96,106115422748829),(97,606657117106733172121756975256),(98,1085473625417687185),(99,549472143847866410),(100,132506654802103),(101,1040455771086053542),(102,4464621029226359283768),(105,15704932475),(108,1053948428160467101),(112,105563586428961),(113,549504032638099518),(114,819722209773486139),(115,105563317551137),(120,102262501130336),(125,8855491064771518398526),(126,12953297049),(127,704545),(128,8670992131822111735862),(129,194621209395299),(130,1135043460707270770),(135,12282175623),(140,1040455771018674311),(148,9298100349041128431648),(156,102816552149107),(157,16175128718),(158,12953452697),(159,626470506329548886443423096864),(161,132506923622514),(162,131953677172794),(171,2039898),(185,102816619585650),(186,100617327632498),(187,102816350888050),(189,1103510009931546680),(190,549504032906534974),(191,134155586650226),(192,20605488398416545376658199142807961666),(194,1121525515335024754),(195,129205569806478),(196,4464621031976145002513),(199,129208119943282),(203,842273745968128063),(210,100066296062006),(211,58639617658872201598845042),(214,1581239),(215,139100771729565),(216,102816619257919),(220,1053928082161541213),(222,623983744332474390100988608660),(226,1121499123901980838),(227,1116992771334193214),(228,4501523500381562552346),(230,8855256894083166822423),(231,58034195383254618657792033),(233,16175161575),(234,139100771664029),(240,15089999657227778498594),(241,123314123386405015691821122),(242,58035339248042366504976447),(243,563013731606028348),(250,127008761127095),(253,12885418039),(254,67078129041470),(256,549495785227149374),(257,4612235521361185562701),(258,127001042878543),(262,6899834467178045816895),(263,12885876800),(264,9335174026261203189874),(266,129208119517298),(275,6899906522572792053874),(281,136355214286967),(283,16711630971),(289,15436677319),(290,1135035759159369752),(294,105563317084184),(296,463919145969770518),(297,126456722677824),(302,639039),(304,12885426239),(306,495447091603677254),(309,139104396075216),(310,138550948839487),(311,14027382927),(313,5111781274954066488362274646507576),(316,129208120270962),(318,127005472473231),(319,20771662172870716324128207566990401615),(323,127005942538393),(330,7158178972145177116786),(336,127001042829391),(338,436897546594680849),(341,1099002566376079474),(347,1139544862251368636),(350,770174366729855055),(352,4665256301877024656428058299318294),(354,134705409581170),(356,124808731189362),(358,53332220182560),(363,53332488683552),(369,545000433077911608),(374,102816619348082),(381,563017031416119388),(382,1135039612953886913),(385,3800425643784360353817),(386,891803995953234055),(387,127005875183766),(389,16712081644),(390,16175128802),(391,563017031416119356),(392,136905641074802),(393,15436898419),(398,15771943051),(399,842273746773524594),(402,101167351881842),(403,15705358563),(404,544997684567400496),(405,15571148995),(407,544999332425162777),(408,495453140528398374),(410,132504104665241),(412,129207784259722),(415,127008761127078),(427,846779544618819698),(429,9335156012413523566796),(430,5030631862443092946351994408992824),(432,309520677413186298173245317202),(433,9298276030114566692978),(435,842274297670320242),(436,5131754199547896714633355968577568),(439,138555109695602),(441,1499271),(446,139104396075234),(448,102816619479187),(455,15705358447),(459,2474746159650508610282520186388512),(462,124256760512626),(464,3800466176182080430105),(466,136904970133618),(470,9298181398442399359055),(472,837769594503962681),(474,4353954082180255375410),(475,76171476923422911161360416),(476,16643973235),(477,16107307089),(479,15436013683),(480,1058472918307094642),(481,1499289),(482,9335151508811345649778),(486,1040433780853497971),(487,102266930913395),(488,69517477811373728655401039),(489,107214867447922),(490,15772115086),(498,1139543212648005808),(502,1135043453391888462),(503,131953609867318),(506,842273747041992818),(513,16913350779),(518,824242854582894678),(519,1053944577587634200),(520,1058473471284396146),(522,436896997979717657),(523,131951596798041),(524,128655344197808),(525,4243233072146943696958),(531,15704481907),(532,9297861653862831292448),(533,63779392569394),(535,1049405241550372920),(542,129205167120498),(543,129208119910514),(544,128658364096627),(545,549501283858890807),(551,136903694680206),(552,71031550081317865295757426),(553,436897547668365329),(554,124257364795506),(555,100616455217266),(557,107208558444576),(558,1058472917166243954),(559,4501550554418610970686),(561,4612231007312976240665),(562,138551351492671),(564,74961886827340454978658321),(565,12483256416),(569,124804368777350),(570,1035908187906162790),(571,136347495669789),(572,1058470719955361926),(574,132506722107537),(575,1080944184179867760),(576,1080990362594361406),(583,76167934882819243250024472),(587,1925259),(617,106114684608672),(627,16912711773),(629,8670811988389188976703),(637,12483256440),(644,83569393803297),(651,136351924822074),(657,1080966171056357408),(669,569507428439228404984684601398),(684,436899197539844125),(686,1139537162514776127),(698,869297544634531894),(703,85766269313049),(706,15704481888),(707,114905475383328),(712,15704383578),(714,1360017),(716,1892497),(730,16108044399),(741,16108011631),(742,4464643552723061112888),(743,4464607518978239905862),(745,9150620950603217240134),(748,1121528812058198169),(757,15704998011),(759,15436030071),(760,16644882551),(761,136351656632407),(762,16644489335),(765,517970588439609431),(767,9298023757610289201184),(771,80273610948694),(773,1532043),(775,16912957563),(776,851266649558089786),(778,80273610948698),(784,138555109113975),(788,138550679928951),(789,127005875388566),(790,136351656386614),(792,16643973216),(795,136903694680231),(797,129207784398986),(798,102814740168794),(801,1116998272918601785),(802,105565330866239),(804,9150639008438073278528),(808,132502292406414),(810,4464621008333423509521),(814,15503999142),(815,16175128774),(819,4464575984432314523670),(820,15503745190),(821,15435948118),(822,80273610948686),(827,102816686727315),(829,127005942538416),(836,481935193411149850),(839,56219330774669348005593143),(841,571996609764109536384279568406),(842,76167935004428528421298208),(843,1116992773347090489),(847,128655746359360),(848,4612122917624860639257),(850,139102986403957),(851,1392782),(853,132504171774135),(860,623988277804297944960393756820),(864,16175169744),(868,9150422813657874776121),(870,16712106200),(873,684627416971264024),(879,1116994972370542650),(880,14564253830),(881,74962256289195867029110840),(884,4538335941879778246681),(887,9335137998562622144688),(888,127007620407462),(889,74962255793747676921192480),(893,1117024657037000736),(895,132506654998704),(896,1187975),(897,4464621029226963206169),(906,873799495061749898),(907,12483256398),(908,138544975421518),(911,544997684231815238),(913,136354877866095),(914,68613292447068205595123794),(916,71031550081268931927408672),(919,54103895071279337860964374),(922,109413756493959),(923,4243215057748501389391),(927,139101174235293),(929,128655344140454),(933,1085496716571312273),(937,436896997308817433),(939,1116972981198831736),(940,1053922586415644778),(942,563003285842886688),(943,122408203798455938494070850),(946,869283245278765084),(950,4464548950739855573017),(952,124806851911818),(954,596758433233301061579059953696),(957,128658095685808),(968,15571149026),(971,138548666654744),(974,563003285104230429),(976,106664910053514),(981,896269657999597593),(983,842273746773524627),(987,15503999111),(991,136355146301551),(992,1908878),(994,436896998114123801),(996,1139547061341741273),(998,136905372664016),(1001,132506990731457),(1003,896281202939060246),(1009,517963990832963654),(1013,1035911484024758359),(1019,5608373201693344792600),(1020,15704998073),(1021,8634098645877205909642),(1023,4612231007314720849945),(1026,129205167079563),(1027,56523849860059964751527999),(1031,517963990832963606),(1037,873796744135131270),(1040,127005942538390),(1046,100615448510550),(1047,873799495061913738),(1050,1134960438317531168),(1053,508960090113040416),(1054,1135039063265132731),(1057,12550799499),(1072,12416393279),(1075,127008760971398),(1079,12416499854),(1083,4501537040870077489214),(1085,15772115129),(1091,11812520071),(1096,1139543212648366256),(1100,3579078226248483471389),(1101,7158178971596495143046),(1107,1035933479626129471),(1108,4243233078744013488178),(1110,12953518240),(1111,12953321625),(1119,131947905630289),(1121,16711999686),(1124,4464643538427195088921),(1127,16711999714),(1128,864791193677455376),(1132,74959009283906837427200087),(1134,16644243545),(1136,1908897),(1144,128653061865561),(1147,12953264191),(1148,481939042305957930),(1154,106115221553295),(1156,14027415690),(1157,12282110094),(1158,1135033558256771143),(1161,4612194978516896579613),(1168,1121515066820477094),(1169,127005942538418),(1171,15503728810),(1175,100615448510488),(1176,83570467921944),(1177,12282175638),(1178,139104932995265),(1181,702641815480746077),(1190,16174629009),(1194,87971266240647),(1195,127008761110705),(1197,72542264228618128427761696),(1203,15704383574),(1208,86321931640974),(1216,16643973198),(1219,15503999161),(1224,15436529783),(1233,36574359938868021761269782),(1235,136355146326136),(1241,102264782938136),(1243,102266796204086),(1251,1134990677303369817),(1255,16643973210),(1268,837753100084912186),(1269,702645111263797276),(1277,1035913683047768091),(1278,1035891142656983127),(1280,7158178974346951868550),(1281,15435948128),(1282,138553901154415),(1284,1035896640617848925),(1287,126456320450662),(1288,136355548889177),(1291,16174735499),(1292,105563317993505),(1293,4612208489316584267835),(1295,2535548813854562320350264173240354),(1296,126456320352314),(1298,837749804301860987),(1299,105565599522880),(1300,131953878589552),(1303,1116995522328051832),(1305,16174735530),(1312,105562780581921),(1315,702645110793838625),(1317,571996609764109536384212213782),(1320,128655746261056),(1321,126456723005504),(1322,15704383584),(1335,138554169589871),(1340,35667554893689309088047126),(1353,7158178974896976216202),(1358,864788442750910480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe242d983a50b75 0xc2a027c1fd0716 0x1702047c7cd04ea 0x13e11b8629009e) (w 0x110c2cf83a50b39 0x1d7427f8027804e 0x286c2784091846e 0x24410783eb09fe)) (q (w 0x12c2048c04f005a 0xb44f482d11436 0x13fc1f58026813b 0x8dc0168091013a) (w 0x286c2904027809e 0x13c01385a10a72 0x15b4100859c804f 0x38c3f5404f8eba))) (q (q (w 0x2644016804f00be 0x169c4e382cc809f 0x8f408e86f1009e 0x1f34047840b0512) (w 0x8dc1e9802706b2 0x9e3668311078e 0x4743a981851219 0xd64047840b070a)) (q (w 0x170441d8578809f 0x1434016804f0123 0x13c1858090809f 0x1142d384cb138e) (w 0x3c00a805b002e 0x246350802c809f 0x79c0f0820303c5 0x12ac25884c505ae)))) (q (q (q (w 0x1b341e38091097e 0x417b8413005a 0x24409487cc8123 0x16c00b8045005a) (w 0x13c00780150086 0x21ec1c2409182ae 0xd64047840b0616 0x4d431b8920811f)) (q (w 0xfac04780fb10f6 0x13c209809109fe 0x1140168465004e 0x54021805b002e) (w 0x3ea007c157001e 0x41200ac40308ca 0x111400785c70e5e 0x5e2c580790062))) (q (q (w 0x9e42d380ab0b15 0x112400b80310806 0x10440bd817e802f 0x5b408380d304f2) (w 0x9e1ef818b031a 0x164c01187370b59 0xbc0a240438ae6 0x13e421805c808b)) (q (w 0x157202dc8610669 0x1d4c4d1823f0cbe 0x974226802d00f2 0x16c29284f1095e) (w 0xbc28d802f126a 0x15202ec0b3035a 0x238417e405580b6 0x2640118313006a))))) (q (q (q (q (w 0x13c1db80a280b7 0x2640b0805500b6 0xf407980f901b6 0x1560d6805d005a) (w 0x12bc28d82d10605 0x13c4016855d027a 0x5640d68099005e 0x27a4166405b8046)) (q (w 0x36c07c851b0776 0x6b4136405d80aa 0x27aa048c05b011f 0x1b612e806d1226) (w 0x27625084170549 0x28c04e806d0d29 0x36c02d805504ba 0xf407980f701f2))) (q (q (w 0xc4a036c1ad0122 0x154036883d0046 0x271a02dc09100b6 0x36c16689eb0f3a) (w 0xeec04c80f301ee 0x6b401e80f900aa 0x61c0268478807b 0x28a036c099107a)) (q (w 0xf602a806d007a 0x15601e802f00b9 0x94202ec03d011d 0x23dc02a406d8dbe) (w 0x23e13c898680ab 0x12bc27883030059 0x23dc017851b13d2 0x1fe2048c03d035a)))) (q (q (q (w 0x16c048855d011e 0xf402e8055115a 0x1561518688807b 0xbc29286c90b99) (w 0x16e01e8261089a 0x2dc36f87d70689 0x2084143812700ee 0x42422687f90832)) (q (w 0xbc01e81fb09e2 0x246151851880bb 0x20bc0fa8279016e 0x424289805d063a) (w 0xf40fd802f09e2 0x1b841628408813b 0x230c1e789230e6a 0x27446781b506aa))) (q (q (w 0xf40fd802f09e2 0xc7410880b2813b 0x144c0da83cf105e 0xf40fd84f10212) (w 0x1b405b40a3805e 0x4240ce80770102 0xbc01e81fb09e2 0x2ae017851d00db)) (q (w 0x24205dc05b0089 0x4a048c0b7005e 0x4242898a17110e 0xf40fd802f09e2) (w 0x24422b80bb017b 0x2ac0d981230dbe 0x42404e851d0146 0xf40fd802f09e2)))))) (q (q (q (q (q (w 0x115c208835c8123 0x1b7c09581a1089a 0xcc3fc81b50366 0x424091814f009a) (w 0xf40fd802f09e2 0x14743928866813b 0x13404e87a100b6 0x48c36f814f0066)) (q (w 0x113422481b50366 0x13c402281090a26 0x16e01e81fb005e 0xd1402e86e10811) (w 0x255c093843f058a 0x248c33d83cd010e 0xbc27881091042 0x1b202ec03d03f6))) (q (q (w 0x16c02e851d0146 0x1aac02ec091005e 0xbc28981fb09e2 0x2d40594091807a) (w 0x67a02ec05d0122 0x57405e87a100d6 0x13c40848513142e 0x17401e81fb005e)) (q (w 0x1ac02d806c80d7 0x672036c05d053e 0x42428e806d00ce 0xf40fd802f09e2) (w 0x17414f806b00b6 0xf3416480ca80cf 0x1ac02d80671246 0x13c4084805d053e)))) (q (q (q (w 0xbe01e81fb005e 0x9202dc1731245 0x19dc08a8441063a 0x96017805b005e) (w 0x1d6445482a30a95 0x1554044816d02e6 0x2a4c0cd800b0a8e 0xbc33b80250362)) (q (w 0x24bc33384748017 0x940578a2f105a 0x2c04380770cee 0x96084802f038a) (w 0x206c41688d90161 0x20404380770cee 0xbc1b381c50016 0x940cb81090332))) (q (q (w 0x29e422a400b805e 0x1dc04387710c7a 0xbc057825d089a 0xbc0578046804b) (w 0x2c43088f0808f 0x90404f80550fc6 0x2bc19683130c76 0x163202ac25d005e)) (q (w 0x2c43084bb05a2 0x176166858c80b7 0xa4445f86510931 0x13402e858d04ba) (w 0x154523805b0226 0x984189863b008e 0x29c057800b10c2 0x11e196803d005e))))) (q (q (q (q (w 0x94023817303c9 0x1672012c02f007a 0x163c26e80dd1132 0x21c02680950982) (w 0x29c005886104c2 0x11d2023c03d005e 0xbc05680af0046 0x11c04a87ea80ab)) (q (w 0xbc02a8087009a 0x96012800b10c2 0x5cc22a877103c9 0xf401780af004a) (w 0x97415e8150804b 0xc7c2c185810636 0x13408984eb012a 0x94303882d0af6))) (q (q (w 0x9601780af015a 0x834023c7af0c0d 0x1561b9802f0362 0x15404281931135) (w 0xdcc2a38025005e 0x20b402340558016 0xbc1b980550096 0x280401281d6808f)) (q (w 0xbc2a380550096 0x51c023405b86e6 0x89a023c05500b6 0xbc099837308ae) (w 0xc6c47c861480ab 0x4c412e875908ea 0x4cc1b980230702 0x15602a802f026a)))) (q (q (q (w 0xb5400581a10199 0x6d42b14047808e 0x1b4c0118475008e 0x28cc0d880451402) (w 0x2c43081d702e2 0x94017805507ea 0xdcc403404586e6 0x2c02281950322)) (q (w 0xb0a005c025005e 0x9040fd844d0c5a 0x974005803d005a 0x9601e800b114e) (w 0x18b4041815d12b5 0xec12e80250c8a 0x3c01e81fb0016 0x8c53c88a6804b))) (q (q (w 0x13f4016825d089a 0x9401e81fb0016 0x2c0fd862c804b 0x1c041064045807a) (w 0x141c14888d10ca2 0x1dc01d883b059a 0x3443228045004a 0x7ec12e802f034a)) (q (w 0x229a012c00b007a 0x97400780230e6e 0x7ec00584fd005a 0x113a017c025007a) (w 0x191416884ad10c2 0x9401782c701a2 0x7ec00581a5005a 0x9620d800b807a))))))) (q (q (q (q (q (q (w 0x5bc20383c70769 0x125c31d851d037e 0xc4c26085ab0b62 0x38c01683e30046) (w 0xf8c16882cf058e 0x2c0168031004a 0x940718502804b 0xb4011803107c6)) (q (w 0x2c10040258016 0x269c00d83d4805f 0xb3c01784fb001e 0x219a00dc025005a) (w 0xf613c8215021a 0x1efc00582cf00c5 0xb3c2d885f5007a 0x3c00d8025005a))) (q (q (w 0x2c0fe401b804a 0xfac022c585004b 0xca45084047814a 0x1560a6894d02a6) (w 0xe423d82630ebd 0x41af83190206 0xe4015805680b7 0xae02480f506da)) (q (w 0x1c7c08386511421 0x280c2ce82410666 0x166c02d802b04f2 0x169401684ff07d6) (w 0x1672015c04911ba 0x169413c836b00aa 0x39201cc3750092 0x280a02ac51708d6)))) (q (q (q (w 0xd402a8057840a 0x13fc023802b0072 0x11ac029402b805a 0xb427f8047006a) (w 0x7f201cc0570016 0x14e005813508d6 0x24242e986c11421 0x154029837080ab)) (q (w 0x14e2ce82411406 0xbec1878265143d 0x420985cf07e2 0xdec0c48a1080ab) (w 0x14c1ba805500e2 0x280c24b859d0482 0x126c01c831904f2 0xb4c16580470056))) (q (q (w 0x13b4299800f0b4a 0x6c27f83eb0b36 0x280c0fe402b805a 0xfac01580230062) (w 0x2c016801b09fe 0xae09c863a8037 0x5bc18d85150ae2 0xc42b7842b0766)) (q (w 0xfac15180230626 0x15da01cc02d09f2 0x6fc02f4047801e 0xb42b682cf0aee) (w 0x1561b0857080a7 0x15424b863b0d1d 0xfac2b685790e32 0xc4c01682a309f2))))) (q (q (q (q (w 0xf1c01c40558046 0x15dc0238053080e 0xb1c00d856d059e 0xa842c7401b805a) (w 0x55c2cb40398726 0xb400d858d059e 0x11e00788dc8037 0xbdc010850905ae)) (q (w 0x15e3f5858080a7 0x16e189802b071d 0x9fc02b80fd0035 0xce409881c913f6) (w 0xc428184970b02 0x281417b805b0a3a 0xc4c1c785cb06fa 0x2c050405b8b1e))) (q (q (w 0x18e0af853880bb 0x92033c00b0901 0x45422b406b8062 0x16d4086845c80db) (w 0x21da004c5cb0012 0x2c3ba40718016 0x20e005876c80ef 0x1a4a000c0010301)) (q (w 0x2c0be40858016 0x2260058396810f 0x292a048c00b08bd 0x2c39440958016) (w 0x27e00582c0813b 0x71a046c00b0119 0x2c09f40a18016 0x1ee005807a8147)))) (q (q (q (w 0x92005c00b004d 0x2c01240278b6a 0x29605683568017 0x192055c3dd1191) (w 0xf6c4d1406587ba 0x2be011800e815b 0x92047c023011d 0x10bc1d740b1877e)) (q (w 0x149a059c2cd0512 0x29bc01240bb85da 0x149c0b980d30c42 0x20143b880ba817b) (w 0x149c0b98363017a 0xd9c088809a8177 0x26c0da80ba8137 0x17c4033409b8382))) (q (q (w 0x2ee1c9802480cf 0x2f624e80e90981 0x249c3e9836b0f21 0x13040b082170256) (w 0x32e1c883930986 0x33610b812b075d 0x1c426280cb0049 0xec26483df01b6)) (q (w 0x332067c797049a 0x43405e40cd82c2 0x3a404584950726 0x3ac2cc8a5281a3) (w 0x43406285ac81bb 0xe4c06880dd023a 0x58c03140c5871a 0x137c047821680c7)))))) (q (q (q (q (q (w 0x18c06284d109ba 0x36c1c88393071a 0x23e06880eb01be 0x23c296815f09a5) (w 0x23e07580db01a2 0x18c062c38d0a59 0x18e024814f02be 0x23c03180e90929)) (q (w 0x7406640d181d6 0xe3405e84a102c2 0x18c50c80d10726 0x3a404580db011e) (w 0xe3423f401d81d6 0x32c26240638cda 0x36c4578931096e 0xe3424a408b803a))) (q (q (w 0x31429c408f8942 0x2f4076808e817b 0x74c24e408f8116 0x29041c88393093e) (w 0x294205ec08f0116 0x2f40768a5303a6 0x4a045c08b011e 0x53c4b881370216)) (q (w 0xd1a047c15d0d4e 0x11cc111832b0242 0x2ec33640bd8026 0x289205dc0bd08ea) (w 0x1600980bb000a 0x11d400283e70c0d 0xe4c5044005817a 0x136205dc719140a)))) (q (q (q (w 0xe3c01240bd8182 0x32e2f58024818b 0x3362f580990805 0x26406c81b905ad) (w 0x8fc05540d182c2 0x9401183be81b3 0x11e02380dd8062 0x23c2071c0231405)) (q (w 0xe4420b805703a6 0x11c02f838d0726 0x15e1dc806a808f 0x94c07583d10ad9) (w 0x11c07380230fc6 0x1624048852e80bf 0x13e429d84fc80d7 0x3a62ac84d681cb))) (q (q (w 0x3b602b80230e45 0x10541bd828900ed 0x3e62318a0481eb 0x172c5108a5306fa) (w 0x15c0118313071e 0xe3a07dc0ed035a 0x3ec0118313006a 0x3ee02b80e300ae)) (q (w 0x3f60d6802114a5 0x9cc02dc39300b5 0x172c072837d0352 0x3b40118313071e) (w 0xb402b83b9008e 0x15e02b80e301f6 0x14c2c581af01d1 0x5cc2c480470bde))))) (q (q (q (q (w 0x20b417640e9816e 0x3a4035800d100a 0x15c05b857b02e6 0x1c1e0406b835a) (w 0x32606486f2800f 0x4643ab81750c55 0x17c411980070f42 0x1fe406440e98ac6)) (q (w 0x17c41ee80e9008e 0x32602b806b1302 0x12940b4826b0831 0xb3422985c70512) (w 0x165c37d85770eba 0x1c5450b853881d3 0xc94295852d1076 0x3a40d681a10356))) (q (q (w 0x4640368a2481db 0x3413c80070f42 0xdec2c3807681f7 0x283c3818a2900ef) (w 0x108428980fb81f6 0x2ca081c091001a 0x1b8c41d8453153a 0x3b408180210a5a)) (q (w 0x15c06480e9035a 0x3ec00640b3808e 0x152c29881ab0122 0x32407481ad0166) (w 0x32403d804700ae 0x6bc2ac84e4801b 0x17c4029807b8136 0x5cc02383dd139e)))) (q (q (q (w 0x20143b882ec8167 0x165c3ae807a8193 0x32203dc173008e 0x24401040c982e6) (w 0x5cc21e80d3064e 0x34059807b08aa 0x1bea006c05700d6 0x8639187bf0286)) (q (w 0x18a035c1ab01e9 0x172c00f80070f6e 0x1e028806b0012 0x2628a84630af1) (w 0x29ba031c0f91441 0x18c21f859100a6 0x19aa035c0b7000e 0x164203dc967087e))) (q (q (w 0x26c064838f00a6 0x1ac22a807b000e 0x11c006802101fa 0x1094032400780ae) (w 0xf7401281ab0106 0x10f431880f0801b 0x18c4022800700ae 0x10fc52a4021800e)) (q (w 0x1c01080571406 0x2864024890a800f 0x92003c007035a 0x1c050402189f6) (w 0x28c41d8a2880a7 0x24438b860f136e 0xb42f980470042 0x1d9439f4065800e)))))))) (q (q (q (q (q (q (q (w 0xb342e3847709ca 0x165c29e875d05ae 0x9e4042406b808e 0x2b411f8a0f00f7) (w 0x1c5c0d480790ea6 0x1ac02989b70107 0x1c016805700ca 0x1c01685f30196)) (q (w 0x1c8c13c837c80a7 0x1d742e387bf0df6 0x14c02b80470b2e 0x1ae06c809480cb) (w 0x13e41be802f0201 0x1aa042c02d07de 0x21405185cb003e 0x402042c447005a))) (q (q (w 0x73427c837d0726 0x224016808500f2 0x1aa042c447008e 0x2403183ad00f2) (w 0x11c3ae80850a1a 0x1eac04a4009805a 0xe4c03c858f04f2 0x15c004856b09fa)) (q (w 0x1a5c029802d0be6 0x14c0288065000e 0x1bec0a187228013 0xe4c0e9850280c7) (w 0x6a4032c3ef09f2 0x2412035c007008e 0x58444887c10256 0x2243ff8a048113)))) (q (q (q (w 0x8fc03d85cb14a6 0x25601680790ea6 0x19404a80390ad5 0x15c023806300d6) (w 0xe60048053000e 0xb5c06882f714dd 0xe42c885b514a2 0x2602380530012)) (q (w 0xd413c83a10b61 0xe6016850b0aee 0x140c38180770a0d 0x34286803504f2) (w 0xb94374400d805a 0xb4048800d0f8a 0x1ec2c7400d808e 0x1e43a980ad047e))) (q (q (w 0xe4006856b09fa 0x2401685f300ae 0x1c8a006c0070d2e 0xdbc04e4039831e) (w 0xe434b85f3010a 0xb402b8009001a 0x269c012400d800e 0xda416b40398be6)) (q (w 0x11c01c80910806 0x1c34b802d0be6 0x360068051001a 0x14f43ae80990b8d) (w 0x13ca028c5970073 0x26448640538aea 0x1d4c11f807b04a6 0x1d7402980790352))))) (q (q (q (q (w 0x1eac03d4063805a 0x163a032c1a900f2 0x13f403c8065015a 0x14402b80630ad6) (w 0x1c0168009001a 0x2643244051808e 0x139c07980c080c7 0x3416b80630bfe)) (q (w 0x14402380070012 0x11c3ae805280a3 0x14e0068009000e 0x172c5298161009d) (w 0x6a43a9823f00f6 0x11c01c805300f2 0x24003802d00ae 0x29ba01cc051001a))) (q (q (w 0xb5c17b8a510132 0x3400480470072 0xe4c2b5400980a2 0xb402b80650b1e) (w 0x164400384fd0b2e 0x15b2004c0510012 0x8fc03d859d0482 0x6a42c2800d8156)) (q (w 0x1e4006403980f2 0x295427f81a9005a 0xb427f8039004a 0x17cc02b80090b4a) (w 0x1d4a004c007005a 0x82006c09904a6 0x17cc272853d0182 0x74003802d01b6)))) (q (q (q (w 0x8600480eb01be 0x8403c81a90015 0xb42f9801d0076 0x2e0048057000e) (w 0x39a006c0eb0019 0x36c00b8413017a 0x2406f80070076 0x5c005800c802f)) (q (w 0x15c01080250106 0x1c016803b0be6 0x1a7a005c009003a 0x3ac0058025019a) (w 0xb400485f3003a 0x9ec1ad400b800e 0xf1403982c50186 0x6bc05381d5014a))) (q (q (w 0x169c001857f0c22 0x36c23584210826 0xf1c19740038b1a 0x1ec10a845d011a) (w 0x15c00180251406 0x6a401680790be6 0x2401d800b0b4a 0x29540224003800e)) (q (w 0xb42f9800b0006 0x8c2604003800e 0x12dc25c80470e6e 0xbc26040078976) (w 0x20ec262837d04f2 0x12e4023843d1366 0x12dc2588019097a 0x11c2478003000e)))))) (q (q (q (q (q (w 0x12ec2588019097a 0x28c26240098006 0x12f426480471076 0x12b425b84b10032) (w 0x12ec24780090006 0x11c25884bd0032 0x22426240098006 0x13241ee89b300e2)) (q (w 0x12f400480990972 0x2e00184b70006 0x12ec25e80cf0eb9 0x132c00481ad008e) (w 0xc25b80030016 0x2e00180068013 0x11f2006c0470fed 0xbcc24380010692))) (q (q (w 0xa241458291051a 0x20ec16682d7098a 0x13241ee80470976 0x12f4211800b0972) (w 0x12dc00184b10032 0x3426540018006 0x12da000c0030002 0x425e400b810e)) (q (w 0x6001824d0006 0x2c1228099081d 0xf7400484c30002 0x600184b90992) (w 0x38c1be80bb05ad 0x11c06e838f0b96 0x2001c0230626 0xe0018009801e)))) (q (q (q (w 0x3fa005c0af0001 0x4007800300be 0x203c04f856a8007 0x3c01880e500f2) (w 0x6b4016800b1322 0x1c00080470006 0x103449940018012 0x92001c02d0002)) (q (w 0x172c05840079406 0x42a185d88013 0x361e180008017 0x9ca00bc05b00b9) (w 0xefc00b85770c86 0xc4c006801b06fa 0x8c00d89fd0046 0xf3a00cc00d016e))) (q (q (w 0x20d200ec001036e 0x27f4189837d002e 0x2dc011801d0036 0xf0c01540178032) (w 0xc4c00b80198002 0x1a9438c40178046 0x20ec16b842b05e2 0x4c406381d913fa)) (q (w 0x394021833902de 0x3400d84970a46 0x8c00b83130062 0x8c1898019016e) (w 0x8c1df80c4802f 0x2a00bc017084e 0x58c02a83ed0e96 0x172c02d856b06fa))))) (q (q (q (q (w 0x8c18980dd0116 0x372005c00d002e 0x2e011800b071e 0x5c07f801b0bf5) (w 0x8c005859d001a 0x2c0b0813c8017 0xc4004400b8002 0x12004c00b0046)) (q (w 0x24cc0878a1700fa 0x1dec186400b8002 0x9a00bc1d302ba 0x9f443740198bd6) (w 0x1b419f87fb0066 0x421f8115050e 0x2401e401d8012 0x5c00e85f30032))) (q (q (w 0x3842144017816e 0x6c24b83e50082 0x7c4005815d07a6 0x17c406280010012) (w 0x5743774019802e 0xdf41bd81f10452 0x1a00ec60f0bd6 0x5c2f8801d0032)) (q (w 0x47c3e48742800f 0x4c0378093012e 0x69c026804b01ae 0x2c0ae80b507a6) (w 0x6600080ef0012 0x1bc05f81bd007d 0x12c06a80490026 0x3bc04781f3009a)))) (q (q (q (w 0xae435c401d8002 0xf5c0bc806900c2 0xc9c00582ab020a 0x3bc00c836f003a) (w 0x5c0008009000e 0x2e0ad8040800f 0x6600b800700cd 0x2e004800b0001)) (q (w 0xd2c00683b105c5 0x13ec5078a29059e 0x17c405b8019144e 0x126a006c007002e) (w 0xcc408384690b2a 0x16742d285a10696 0x172c00685330ada 0x22ba003c017000e))) (q (q (w 0x4003800d81ee 0x1bfa003c009001e 0x4ec0ae865f04de 0x40408306802f) (w 0xdc0e582b68033 0x100c0698295058a 0x9e400c85f3004a 0xc334865d003e)) (q (w 0x2400b860b021a 0xe004800f000e 0x2422a843d064d 0xc9c02c83d4803b) (w 0x116a00fc0090452 0x182c00981cf1276 0x1c001801d0036 0x4400580b88027))))))) (q (q (q (w 0xc305801d0036 0x1d4121400b800e 0x42c014886f060a 0xe74009807f009a) (w 0x24305801f0016 0x2e00180070002 0x440bb80a90209 0x4e4aa80008023)) (q (w 0x7c00980110009 0x3bc053860b001e 0x400480030016 0x19542d04003800e) (w 0x1694070849b09fe 0x3c2cc8019002e 0x1600185330012 0x6431880170029))) (q (w 0x182c0548451001e 0x1407780a70026 0x153c00380010012 0xd402240058006) (w 0x16741f38a03003e 0x1430580030afa 0x800d000e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h84 h87 h95 h109 h112 h119 h123 h125 h128 h143
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1617,Z3117,(R u1 Z11 1)⟩,⟨(R u79 Z544 79),(R (R Z1979 u47 47) u167 167),Z3848,(R u79 Z544 79)⟩,⟨Z820,Z2343,Z4042,Z820⟩,⟨(R u18 Z1303 18),Z2793,(R Z4118 u107 107),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1669 1) 34),(R u63 Z3140 63),(R u65 Z129 65)⟩,⟨Z628,Z2065,Z3914,Z628⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2537 u81 81) u114 114),Z4061,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1394,(R Z2885 u184 184),(R Z4137 u112 112),Z1394⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1763,(R u63 Z3234 63),(R (R Z298 u66 66) u86 86)⟩,⟨Z719,(R (R Z2193 u47 47) u171 171),Z3934,Z719⟩,⟨(R u87 Z1156 87),(R Z2643 u119 119),(R Z4079 u103 103),(R u87 Z1156 87)⟩,⟨Z1447,(R (R Z2960 u123 123) u125 125),Z4164,Z1447⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1900 u103 103) u109 109),(R u63 Z3272 63),(R u65 Z440 65)⟩,⟨Z791,(R (R Z2272 u107 107) u112 112),Z3957,Z791⟩,⟨(R u87 Z1217 87),Z2706,Z4099,(R u87 Z1217 87)⟩,⟨Z1513,(R u63 Z3029 63),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1630 u160 160),(R Z3121 u123 123),(R u65 Z25 65)⟩,⟨(R Z562 u107 107),Z2011,Z3896,(R Z562 u107 107)⟩,⟨(R u87 (R u84 Z948 84) 87),(R (R Z2377 u109 109) u112 112),Z4047,(R u87 (R u84 Z948 84) 87)⟩,⟨(R Z1363 u155 155),(R u63 Z2808 63),(R Z4122 u107 107),(R Z1363 u155 155)⟩⟩,⟨⟨(R u84 Z175 84),(R u98 (R u65 Z1695 65) 98),(R Z3199 u190 190),(R u84 Z175 84)⟩,⟨Z650,(R (R Z2112 u107 107) u109 109),Z3918,Z650⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u34 (R u18 Z2557 18) 34),Z4065,(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1404,(R (R Z2907 u119 119) u128 128),Z4151,Z1404⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R u34 Z1810 34),(R u63 Z3240 63),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u79 Z752 79),Z2224,Z3938,(R u79 Z752 79)⟩,⟨(R (R u87 Z1176 87) u95 95),Z2647,(R Z4083 u109 109),(R (R u87 Z1176 87) u95 95)⟩,⟨(R Z1473 u157 157),Z2966,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1918 34),Z3328,(R u65 Z449 65)⟩,⟨Z795,(R (R Z2297 u47 47) u173 173),Z3989,Z795⟩,⟨(R u84 Z1227 84),(R Z2726 u181 181),(R (R Z4103 u103 103) u107 107),(R u84 Z1227 84)⟩,⟨Z1529,(R u63 Z3036 63),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1654 u95 95) u128 128),(R u63 Z3126 63),(R u65 Z32 65)⟩,⟨(R Z590 u140 140),Z2020,Z3904,(R Z590 u140 140)⟩,⟨(R u84 Z952 84),(R (R Z2456 u47 47) u176 176),Z4051,(R u84 Z952 84)⟩,⟨Z1369,(R u63 Z2820 63),(R Z4128 u109 109),Z1369⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1730 98),Z3221,(R u65 Z231 65)⟩,⟨(R Z669 u109 109),(R u98 Z2151 98),Z3925,(R Z669 u109 109)⟩,⟨Z1023,(R Z2619 u179 179),(R Z4069 u109 109),Z1023⟩,⟨Z1427,Z2912,Z4156,Z1427⟩⟩,⟨⟨Z388,(R u98 Z1828 98),(R (R u63 (R Z3247 u47 47) 63) u191 191),Z388⟩,⟨(R u111 (R u79 Z759 79) 111),Z2230,Z3946,(R u111 (R u79 Z759 79) 111)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2679,Z4087,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3003,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z498,(R u98 Z1938 98),Z3632,Z498⟩,⟨(R u79 Z805 79),Z2329,Z4034,(R u79 Z805 79)⟩,⟨Z1273,(R (R Z2750 u119 119) u125 125),(R Z4109 u103 103),Z1273⟩,⟨(R (R Z1547 u86 86) u90 90),Z3085,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1659,(R u63 Z3136 63),(R u65 Z125 65)⟩,⟨Z615,Z2056,(R Z3908 u109 109),Z615⟩,⟨Z963,Z2488,(R Z4055 u109 109),Z963⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2880 u184 184),(R Z4132 u109 109),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1736 98),(R (R Z3226 u125 125) u128 128),(R u65 Z239 65)⟩,⟨Z703,(R u98 Z2160 98),(R Z3929 u107 107),Z703⟩,⟨Z1069,Z2630,Z4075,Z1069⟩,⟨(R u84 Z1437 84),Z2947,Z4160,(R u84 Z1437 84)⟩⟩,⟨⟨Z404,(R u98 Z1839 98),(R u63 Z3268 63),Z404⟩,⟨(R (R u79 Z771 79) u95 95),Z2265,(R Z3951 u109 109),(R (R u79 Z771 79) u95 95)⟩,⟨(R u87 (R u84 Z1213 84) 87),(R u84 Z2691 84),Z4094,(R u87 (R u84 Z1213 84) 87)⟩,⟨Z1500,(R u63 Z3019 63),Z1500,Z1500⟩⟩,⟨⟨Z522,(R u98 Z1948 98),Z3756,Z522⟩,⟨(R u79 Z811 79),Z2333,(R Z4038 u103 103),(R u79 Z811 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2767,(R Z4113 u103 103),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u63 Z1557 63),(R Z3094 u188 188),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1618,(R (R Z3118 u123 123) u128 128),(R u1 Z14 1)⟩,⟨Z546,(R (R Z1982 u47 47) u167 167),Z3866,Z546⟩,⟨(R u18 (R u1 Z840 1) 18),Z2345,Z4044,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1305 18),(R (R Z2802 u86 86) u114 114),(R Z4119 u107 107),(R u18 Z1305 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 (R u65 Z1689 65) 98),Z3177,(R u65 Z130 65)⟩,⟨(R u79 Z645 79),Z2076,Z3915,(R u79 Z645 79)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2538 u81 81) u114 114),Z4062,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1395,Z2897,(R Z4138 u112 112),Z1395⟩⟩,⟨⟨Z300,(R (R Z1793 u103 103) u107 107),(R u63 Z3236 63),Z300⟩,⟨Z720,(R (R Z2195 u47 47) u171 171),Z3935,Z720⟩,⟨(R u87 Z1158 87),(R Z2644 u123 123),(R Z4080 u103 103),(R u87 Z1158 87)⟩,⟨(R Z1469 u157 157),(R (R Z2961 u123 123) u125 125),Z4165,(R Z1469 u157 157)⟩⟩,⟨⟨(R u65 Z443 65),Z1905,(R u63 Z3273 63),(R u65 Z443 65)⟩,⟨Z792,(R (R Z2274 u107 107) u112 112),Z3958,Z792⟩,⟨(R u87 Z1218 87),(R Z2721 u181 181),Z4100,(R u87 Z1218 87)⟩,⟨Z1515,(R u63 Z3030 63),Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1631 u160 160),(R (R Z3122 u123 123) u128 128),(R u65 Z27 65)⟩,⟨Z565,Z2013,Z3901,Z565⟩,⟨(R u87 (R u84 Z949 84) 87),(R (R Z2378 u109 109) u112 112),Z4048,(R u87 (R u84 Z949 84) 87)⟩,⟨(R Z1364 u155 155),(R u63 Z2811 63),(R Z4123 u107 107),(R Z1364 u155 155)⟩⟩,⟨⟨(R u84 Z184 84),(R u34 Z1714 34),(R Z3200 u190 190),(R u84 Z184 84)⟩,⟨Z652,(R u34 Z2132 34),Z3920,Z652⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u34 (R u18 Z2561 18) 34),Z4066,(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1413,(R Z2908 u119 119),Z4153,Z1413⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R u34 Z1812 34),(R u63 Z3241 63),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u111 (R u79 Z754 79) 111),Z2226,Z3939,(R u111 (R u79 Z754 79) 111)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2652,(R Z4084 u109 109),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1478,Z2990,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1932 98),Z3493,(R u65 Z452 65)⟩,⟨Z796,(R (R Z2299 u47 47) u173 173),(R Z3995 u107 107),Z796⟩,⟨Z1228,Z2733,(R (R Z4104 u103 103) u109 109),Z1228⟩,⟨Z1530,(R u63 Z3037 63),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1655 u95 95) u128 128),(R u63 Z3127 63),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z612,Z2021,Z3905,Z612⟩,⟨(R u87 Z960 87),(R (R Z2458 u47 47) u176 176),Z4052,(R u87 Z960 87)⟩,⟨Z1370,(R u63 Z2823 63),(R Z4129 u109 109),Z1370⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1731 98),Z3223,(R u65 Z232 65)⟩,⟨Z671,(R u98 Z2154 98),Z3926,Z671⟩,⟨(R u87 Z1063 87),(R Z2620 u179 179),(R Z4070 u112 112),(R u87 Z1063 87)⟩,⟨(R u84 Z1428 84),(R Z2933 u185 185),Z4157,(R u84 Z1428 84)⟩⟩,⟨⟨Z398,(R u98 Z1829 98),(R u63 Z3265 63),Z398⟩,⟨(R u111 (R u79 Z763 79) 111),Z2231,Z3948,(R u111 (R u79 Z763 79) 111)⟩,⟨Z1182,(R u84 Z2680 84),Z4091,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3015 u90 90) u114 114),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u98 Z1942 98),Z3633,(R (R Z509 u66 66) u90 90)⟩,⟨(R u79 Z806 79),Z2330,Z4035,(R u79 Z806 79)⟩,⟨Z1274,(R (R Z2752 u119 119) u125 125),(R Z4110 u103 103),Z1274⟩,⟨(R (R Z1548 u86 86) u90 90),Z3091,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 (R u1 Z1663 1) 34),(R u63 Z3137 63),(R u65 Z126 65)⟩,⟨Z616,(R (R Z2058 u103 103) u112 112),(R Z3909 u112 112),Z616⟩,⟨(R u84 (R u82 Z997 82) 84),Z2499,(R Z4056 u112 112),(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2881 u184 184),(R Z4133 u112 112),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z275,(R u98 Z1739 98),(R (R Z3227 u125 125) u128 128),Z275⟩,⟨Z713,(R u98 Z2161 98),(R Z3930 u109 109),Z713⟩,⟨(R (R Z1074 u81 81) u86 86),Z2636,Z4076,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u84 Z1438 84),Z2948,Z4161,(R u84 Z1438 84)⟩⟩,⟨⟨Z405,(R u98 Z1840 98),(R u63 Z3269 63),Z405⟩,⟨Z777,Z2269,(R Z3952 u112 112),Z777⟩,⟨(R u87 (R u84 Z1214 84) 87),(R u84 Z2693 84),Z4095,(R u87 (R u84 Z1214 84) 87)⟩,⟨Z1503,(R u63 Z3023 63),Z1503,Z1503⟩⟩,⟨⟨(R u79 Z539 79),(R u98 Z1949 98),Z3773,(R u79 Z539 79)⟩,⟨Z814,Z2337,(R Z4039 u107 107),Z814⟩,⟨(R (R Z1283 u81 81) u90 90),Z2781,(R (R Z4114 u107 107) u109 109),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u63 Z1560 63),(R Z3096 u188 188),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1628 u160 160),(R (R Z3119 u123 123) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z550 79),(R (R Z1983 u47 47) u167 167),Z3868,(R u79 Z550 79)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2374,Z4045,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1341,(R (R Z2804 u86 86) u114 114),(R Z4120 u107 107),Z1341⟩⟩,⟨⟨Z139,(R u98 (R u65 Z1692 65) 98),Z3184,Z139⟩,⟨(R u79 Z646 79),Z2077,Z3916,(R u79 Z646 79)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2539 u81 81) u114 114),Z4063,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1400,Z2904,(R Z4139 u112 112),Z1400⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1794 u103 103) u107 107),(R u63 Z3237 63),(R u87 Z329 87)⟩,⟨Z721,(R (R Z2196 u47 47) u171 171),Z3936,Z721⟩,⟨(R u87 Z1161 87),(R (R Z2645 u119 119) u123 123),(R Z4081 u107 107),(R u87 Z1161 87)⟩,⟨(R Z1470 u157 157),(R (R Z2964 u123 123) u125 125),Z4166,(R Z1470 u157 157)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1910 34),(R u63 Z3274 63),(R u65 Z446 65)⟩,⟨Z793,Z2282,Z3959,Z793⟩,⟨(R u84 Z1225 84),(R Z2722 u181 181),Z4101,(R u84 Z1225 84)⟩,⟨Z1516,(R u63 Z3031 63),Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1646,(R Z3123 u128 128),(R u65 Z28 65)⟩,⟨Z575,Z2016,Z3902,Z575⟩,⟨(R u87 (R u84 Z950 84) 87),(R (R Z2379 u109 109) u112 112),Z4049,(R u87 (R u84 Z950 84) 87)⟩,⟨(R Z1366 u155 155),(R u63 Z2814 63),(R (R Z4124 u109 109) u112 112),(R Z1366 u155 155)⟩⟩,⟨⟨Z185,(R u34 Z1715 34),(R Z3201 u190 190),Z185⟩,⟨(R u79 Z656 79),(R u98 Z2145 98),Z3923,(R u79 Z656 79)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2594,(R Z4067 u103 103),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u84 Z1425 84),(R (R Z2909 u119 119) u128 128),Z4154,(R u84 Z1425 84)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R u98 Z1826 98),(R u63 Z3243 63),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u79 Z755 79),Z2228,Z3944,(R u79 Z755 79)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R Z2670 u20 20),(R Z4085 u112 112),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1481,Z2992,Z1481,Z1481⟩⟩,⟨⟨Z455,(R u98 Z1936 98),Z3496,Z455⟩,⟨Z797,(R (R Z2300 u47 47) u173 173),(R Z3999 u112 112),Z797⟩,⟨Z1235,(R (R Z2747 u119 119) u125 125),(R (R Z4105 u103 103) u112 112),Z1235⟩,⟨Z1536,Z3071,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1656 u95 95) u128 128),(R u63 Z3128 63),(R u65 Z115 65)⟩,⟨Z613,Z2031,(R Z3906 u103 103),Z613⟩,⟨(R u87 Z961 87),(R (R Z2459 u47 47) u176 176),(R Z4053 u103 103),(R u87 Z961 87)⟩,⟨Z1375,Z2859,(R Z4130 u109 109),Z1375⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1732 98),(R (R Z3224 u125 125) u128 128),(R u65 Z233 65)⟩,⟨(R Z694 u142 142),(R u98 Z2157 98),Z3927,(R Z694 u142 142)⟩,⟨(R u87 Z1064 87),Z2623,Z4073,(R u87 Z1064 87)⟩,⟨(R u84 Z1429 84),(R Z2935 u185 185),Z4158,(R u84 Z1429 84)⟩⟩,⟨⟨Z400,(R u98 Z1836 98),(R u63 Z3266 63),Z400⟩,⟨(R u111 (R u79 Z765 79) 111),Z2233,(R Z3949 u103 103),(R u111 (R u79 Z765 79) 111)⟩,⟨Z1197,(R u84 Z2682 84),Z4092,Z1197⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3016 u90 90) u114 114),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z1943 98),Z3639,(R (R Z510 u66 66) u90 90)⟩,⟨(R u79 Z808 79),Z2331,Z4036,(R u79 Z808 79)⟩,⟨Z1277,Z2753,(R Z4111 u103 103),Z1277⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z3092 u188 188),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 (R u1 Z1666 1) 34),(R u63 Z3138 63),(R u65 Z127 65)⟩,⟨Z617,(R (R Z2059 u103 103) u112 112),Z3912,Z617⟩,⟨(R u84 (R u82 Z998 82) 84),Z2513,Z4059,(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2883 u184 184),(R Z4135 u112 112),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3232 63),(R (R Z294 u66 66) u86 86)⟩,⟨Z717,(R u98 Z2163 98),(R Z3931 u112 112),Z717⟩,⟨(R u18 Z1088 18),(R (R Z2641 u119 119) u123 123),Z4077,(R u18 Z1088 18)⟩,⟨Z1439,Z2958,Z4162,Z1439⟩⟩,⟨⟨(R u65 Z434 65),Z1852,(R u63 Z3270 63),(R u65 Z434 65)⟩,⟨Z789,(R (R Z2270 u107 107) u112 112),Z3955,Z789⟩,⟨(R u87 (R u84 Z1215 84) 87),(R Z2694 u114 114),Z4096,(R u87 (R u84 Z1215 84) 87)⟩,⟨Z1504,(R u63 Z3024 63),Z1504,Z1504⟩⟩,⟨⟨Z541,(R u98 Z1950 98),Z3794,Z541⟩,⟨Z815,Z2339,(R Z4040 u109 109),Z815⟩,⟨(R (R Z1285 u81 81) u90 90),Z2782,(R (R Z4115 u107 107) u112 112),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u63 Z1566 63),Z3111,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1629 u160 160),(R (R Z3120 u123 123) u128 128),(R u65 Z24 65)⟩,⟨(R u79 Z555 79),(R (R Z1984 u47 47) u167 167),Z3895,(R u79 Z555 79)⟩,⟨Z917,Z2375,Z4046,Z917⟩,⟨Z1347,(R (R Z2805 u86 86) u114 114),(R Z4121 u107 107),Z1347⟩⟩,⟨⟨Z172,(R u98 (R u65 Z1694 65) 98),(R Z3198 u190 190),Z172⟩,⟨(R u79 Z647 79),(R (R Z2111 u107 107) u109 109),Z3917,(R u79 Z647 79)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u34 (R u18 Z2551 18) 34),Z4064,(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1401,(R (R Z2906 u119 119) u128 128),(R Z4140 u112 112),Z1401⟩⟩,⟨⟨(R u87 Z332 87),Z1799,(R u63 Z3238 63),(R u87 Z332 87)⟩,⟨Z722,Z2223,Z3937,Z722⟩,⟨(R u87 Z1167 87),(R (R Z2646 u119 119) u123 123),(R Z4082 u107 107),(R u87 Z1167 87)⟩,⟨(R Z1471 u157 157),Z2965,Z4167,(R Z1471 u157 157)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1916 34),Z3317,(R u65 Z447 65)⟩,⟨Z794,Z2294,Z3960,Z794⟩,⟨(R u84 Z1226 84),(R Z2724 u181 181),Z4102,(R u84 Z1226 84)⟩,⟨Z1525,(R u63 Z3035 63),Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1653 u95 95),(R u63 Z3125 63),(R u65 Z30 65)⟩,⟨(R Z588 u140 140),Z2019,Z3903,(R Z588 u140 140)⟩,⟨(R u84 Z951 84),Z2446,Z4050,(R u84 Z951 84)⟩,⟨(R Z1367 u155 155),(R u63 Z2817 63),(R Z4127 u109 109),(R Z1367 u155 155)⟩⟩,⟨⟨(R Z189 u66 66),(R u34 (R Z1729 u2 2) 34),Z3220,(R Z189 u66 66)⟩,⟨(R u79 Z658 79),(R u98 Z2148 98),Z3924,(R u79 Z658 79)⟩,⟨(R u84 Z1021 84),(R Z2615 u179 179),(R Z4068 u107 107),(R u84 Z1021 84)⟩,⟨Z1426,(R (R Z2910 u119 119) u128 128),Z4155,Z1426⟩⟩,⟨⟨Z353,(R u98 Z1827 98),(R u63 Z3245 63),Z353⟩,⟨(R u111 (R u79 Z757 79) 111),Z2229,Z3945,(R u111 (R u79 Z757 79) 111)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2678,(R Z4086 u112 112),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z1490,Z2994,Z1490,Z1490⟩⟩,⟨⟨Z486,(R u98 Z1937 98),Z3602,Z486⟩,⟨(R u79 Z804 79),(R (R Z2302 u47 47) u173 173),Z4015,(R u79 Z804 79)⟩,⟨Z1248,(R (R Z2748 u119 119) u125 125),(R Z4108 u103 103),Z1248⟩,⟨Z1542,Z3081,Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1657 u95 95) u128 128),(R u63 Z3135 63),(R u65 Z117 65)⟩,⟨Z614,Z2053,(R Z3907 u107 107),Z614⟩,⟨(R u87 Z962 87),(R (R Z2460 u47 47) u176 176),(R Z4054 u107 107),(R u87 Z962 87)⟩,⟨Z1381,Z2869,(R Z4131 u109 109),Z1381⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1735 98),(R (R Z3225 u125 125) u128 128),(R u65 Z237 65)⟩,⟨(R Z695 u142 142),(R u98 Z2158 98),(R Z3928 u103 103),(R Z695 u142 142)⟩,⟨(R u87 Z1065 87),Z2624,Z4074,(R u87 Z1065 87)⟩,⟨Z1430,(R Z2938 u185 185),Z4159,Z1430⟩⟩,⟨⟨Z401,(R u98 Z1837 98),(R u63 Z3267 63),Z401⟩,⟨(R u111 (R u79 Z768 79) 111),Z2242,(R Z3950 u107 107),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1202,Z2690,Z4093,Z1202⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3017 u90 90) u114 114),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z512,(R u98 Z1944 98),Z3641,Z512⟩,⟨(R u79 Z809 79),Z2332,Z4037,(R u79 Z809 79)⟩,⟨Z1280,Z2755,(R Z4112 u103 103),Z1280⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z3093 u188 188),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1668 1) 34),(R u63 Z3139 63),(R u65 Z128 65)⟩,⟨Z618,Z2064,Z3913,Z618⟩,⟨(R u84 (R u82 Z999 82) 84),Z2525,Z4060,(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2884 u184 184),(R Z4136 u112 112),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1746,(R u63 Z3233 63),(R (R Z296 u66 66) u86 86)⟩,⟨Z718,(R (R Z2191 u47 47) u171 171),Z3932,Z718⟩,⟨(R u18 Z1094 18),(R (R Z2642 u119 119) u123 123),Z4078,(R u18 Z1094 18)⟩,⟨(R u84 Z1440 84),(R (R Z2959 u123 123) u125 125),Z4163,(R u84 Z1440 84)⟩⟩,⟨⟨(R u65 Z437 65),Z1866,(R u63 Z3271 63),(R u65 Z437 65)⟩,⟨Z790,(R (R Z2271 u107 107) u112 112),Z3956,Z790⟩,⟨(R u87 Z1216 87),Z2700,Z4098,(R u87 Z1216 87)⟩,⟨Z1510,(R u63 Z3025 63),Z1510,Z1510⟩⟩,⟨⟨(R u79 Z543 79),Z1961,Z3823,(R u79 Z543 79)⟩,⟨Z817,Z2341,(R Z4041 u112 112),Z817⟩,⟨(R (R Z1286 u81 81) u90 90),Z2787,(R Z4116 u107 107),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1606,Z3113,Z1606,Z1606⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
