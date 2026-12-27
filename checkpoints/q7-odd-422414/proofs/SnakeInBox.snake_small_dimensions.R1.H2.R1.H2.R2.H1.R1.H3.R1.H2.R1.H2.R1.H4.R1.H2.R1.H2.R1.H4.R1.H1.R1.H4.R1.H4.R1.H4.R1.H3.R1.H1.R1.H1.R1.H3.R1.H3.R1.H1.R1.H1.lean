import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 100067235512366) (lf 286739) (lf 286739)) (lf 3825541129) (lf 7315529805) (lf 68727597867061)) (node (node (lf 43433863667727) (lf 1015875) (lf 43433863667727) (lf 43433863667727)) (lf 62125695639569) (lf 8929188018558074372242) (lf 3178789)) (node (lf 100615985488007) (lf 31339772813337) (lf 999920077649821850) (lf 3539297)) (node (lf 10671562897) (lf 106115490054320) (lf 1071984270166769830) (lf 10201415704))) (node (node (node (lf 2617368583) (lf 123157516910646) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 1504246261309030414) (lf 136905574121656)) (node (node (lf 7600842271574581174410) (lf 136353804124246) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 132504104607913) (lf 48934106488855) (lf 3277107)) (node (lf 12416393365) (lf 136901614297257) (lf 1008927826794610844) (lf 3539313)) (node (lf 864778000343957648) (lf 1745101) (lf 136904835670185) (lf 10469810204))) (node (node (node (lf 110512261177481) (lf 15369453626) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 62127843434513) (lf 14020088509751603462204)) (node (node (lf 14161191059) (lf 16644874360) (lf 14161191059) (lf 14161191059)) (lf 8929043885775664726162) (lf 53332287348809) (lf 3506497)) (node (lf 10671579283) (lf 102816351084699) (lf 15101305049) (lf 85771570872336)) (node (lf 1417385) (lf 127008023044231) (lf 16040911055) (lf 15369224222))) (node (node (node (lf 13624500363) (lf 136352327729216) (lf 13624500363) (lf 13624500363)) (lf 131403384971407) (lf 132505178579089) (lf 3383707)) (node (node (lf 47830836387863) (lf 16644014200) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 136904298930389) (lf 3244369)) (node (lf 14832607389) (lf 106115557187741) (lf 57731273252903) (lf 9664544784)) (node (lf 127005875314855) (lf 15638012103) (lf 8892402629997261095088) (lf 13825761358)))) (node (node (node (node (lf 1335431) (lf 123156980039726) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 14027432139) (lf 136905641320629)) (node (node (lf 96216999387271) (lf 13825253454) (lf 96216999387271) (lf 96216999387271)) (lf 97318524526737) (lf 7852466261) (lf 3326245)) (node (lf 6715326495144419672198) (lf 31339772715033) (lf 122059885199514) (lf 3424615)) (node (lf 15100797073) (lf 1630403) (lf 66528037642313) (lf 10201563160))) (node (node (node (lf 10134610055) (lf 12214681654) (lf 10134610055) (lf 10134610055)) (lf 783720904639398026) (lf 8191291231262545068174) (lf 1024115)) (node (node (lf 10035389090457605750796) (lf 15033253984) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8855301943827363070096) (lf 1540278906820018198) (lf 3424567)) (node (lf 1269787) (lf 136902151184553) (lf 1827031) (lf 3252619)) (node (lf 1008911880117485712) (lf 47834058006599) (lf 7315742763) (lf 133051376877596))) (node (node (node (lf 1006739467) (lf 133053390143546) (lf 1006739467) (lf 1006739467)) (lf 26941189316623) (lf 62128917192721) (lf 3187075)) (node (node (lf 12013756563) (lf 133056342933606) (lf 12013756563) (lf 12013756563)) (lf 3557187605) (lf 48934106505241) (lf 3195205)) (node (lf 12550627475) (lf 103366643761306) (lf 106994141370980030466244642) (lf 95667175669776)) (node (lf 1876141) (lf 8486466154191170060422) (lf 1974385) (lf 133051511095326))) (node (node (node (lf 918828891648401546) (lf 14362001475) (lf 918828891648401546) (lf 918828891648401546)) (lf 1071953480082833550) (lf 132506252353681) (lf 3424537)) (node (lf 47832447049751) (lf 1396146674501730326) (lf 136903761928345) (lf 3359063)) (node (lf 157232243359766) (lf 106115557073053) (lf 1612345298024710182) (lf 9664692240)) (node (lf 127005338427527) (lf 15638143177) (lf 1990771) (lf 15435874339)))) (node (node (node (node (lf 1597579) (lf 136351119769646) (lf 1597579) (lf 1597579)) (lf 15637881001) (lf 14832771277) (lf 1693419988130267224)) (node (node (lf 113810124955787) (lf 131955220676686) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849705) (lf 14564368595) (lf 3162411)) (node (lf 7896026205551489900678) (lf 94300641436780481642561560) (lf 68725987057741) (lf 3309929)) (node (lf 15100780697) (lf 696393) (lf 136905372803303) (lf 95667980976156))) (node (node (node (lf 13355901063) (lf 12214829110) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 8781650092016033906830) (lf 942139)) (node (node (lf 1812111379) (lf 15033401440) (lf 1812111379) (lf 1812111379)) (lf 133602945179827) (lf 118211661586583) (lf 3178809)) (node (lf 32437673615371) (lf 9150449853405433594024) (lf 14967038111) (lf 3539321)) (node (lf 811043) (lf 98531217821732469624815622) (lf 68727060930637) (lf 95668115193886))) (node (node (node (lf 10403029131) (lf 113262583201856) (lf 10403029131) (lf 10403029131)) (lf 1360113478899384334) (lf 114912858316945) (lf 3285391)) (node (node (lf 46731190542357) (lf 16241279082) (lf 46731190542357) (lf 46731190542357)) (lf 7852204085) (lf 136903762043093) (lf 3342661)) (node (lf 33537051025429) (lf 35738221977629) (lf 860261) (lf 9664225296)) (node (lf 30239724216359) (lf 4899528713) (lf 1657386792527921232) (lf 12214255651))) (node (node (node (lf 17043571204103) (lf 15436636262) (lf 17043571204103) (lf 17043571204103)) (lf 35737416622121) (lf 12470512450370236071954) (lf 3326235)) (node (lf 100615985504407) (lf 101717107859607) (lf 9150593986187708924056) (lf 3539287)) (node (lf 14966579355) (lf 35738222010417) (lf 131407277777095) (lf 100065759117336)) (node (lf 8486322021408760414342) (lf 1663051) (lf 134706483585203) (lf 16107044899)))) (node (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 1695823) (lf 136905641238745)) (node (node (lf 113811198697607) (lf 123159664394326) (lf 113811198697607) (lf 113811198697607)) (lf 106114751766673) (lf 16443449557) (lf 3506479)) (node (lf 10330573028832560988180) (lf 106115288719529) (lf 15101305037) (lf 3375473)) (node (lf 12953264273) (lf 1745091) (lf 136904835915945) (lf 10469531676))) (node (node (node (lf 84122371432583) (lf 113262180548666) (lf 84122371432583) (lf 84122371432583)) (lf 12684992683) (lf 53331750412361) (lf 8389501021)) (node (node (lf 3422773267) (lf 16108003440) (lf 3422773267) (lf 3422773267)) (lf 133603213631667) (lf 999917328870719638) (lf 3375425)) (node (lf 102814874558603) (lf 3959775259) (lf 193520556802136) (lf 3391869)) (node (lf 1859747) (lf 127008023060679) (lf 130307430383788) (lf 13087522846))) (node (node (node (lf 11476787339) (lf 126456722931776) (lf 11476787339) (lf 11476787339)) (lf 131403519221931) (lf 132506252353743) (lf 3449251)) (node (node (lf 954862087519248530) (lf 136355548954736) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170901) (lf 123709622509721) (lf 3440975)) (node (lf 10478164998020038606860) (lf 68723839311901) (lf 1908965) (lf 123154966773776)) (node (lf 100617059377319) (lf 5973286921) (lf 132507192074449) (lf 12885426211))) (node (node (node (lf 25840603750411) (lf 16241279043) (lf 25840603750411) (lf 25840603750411)) (lf 35737416605713) (lf 16309215443) (lf 3440927)) (node (lf 118209782161559) (lf 101167352037526) (lf 14832787611) (lf 3440993)) (node (lf 10671595673) (lf 175926222979120) (lf 131407143297191) (lf 113259898847256)) (node (lf 2751782921) (lf 13893197963) (lf 134156727763122) (lf 16643981347))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105564793733166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046897705) (lf 5436448781) (lf 112434528969722038816768052)) (node (node (lf 81605370723237347941498886) (lf 1597564) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62126769446929) (lf 5973385299) (lf 3195173)) (node (lf 118208171532423) (lf 35737953558569) (lf 122060556353690) (lf 3309923)) (node (lf 12953313433) (lf 581699) (lf 1071983720075411622) (lf 131951596797976))) (node (node (node (lf 4764852231) (lf 12214640694) (lf 4764852231) (lf 4764852231)) (lf 96218878664843) (lf 1504245711217672206) (lf 136905573990584)) (node (node (lf 7600842271574581174406) (lf 14362312790) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 132504104607889) (lf 1540279456911474758) (lf 3309875)) (node (lf 14563877013) (lf 136901614297241) (lf 1843423) (lf 3277173)) (node (lf 1008893188419813520) (lf 1876173) (lf 9150666052579048063144) (lf 15369207836))) (node (node (node (lf 900812294652502150) (lf 126456320278586) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992653) (lf 62128917192781) (lf 1958111)) (node (node (lf 10403111059) (lf 1015909) (lf 10403111059) (lf 10403111059)) (lf 8929061900174174208146) (lf 66526963769431) (lf 3522881)) (node (lf 102815008776331) (lf 846779546229620890) (lf 15101272273) (lf 86871082516496)) (node (lf 1482921) (lf 8486466157489772093634) (lf 16040911023) (lf 126454441230366))) (node (node (node (lf 7453250302387237781643) (lf 12885917760) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 792729753094504590) (lf 132506252353737) (lf 3326217)) (node (lf 47832447000599) (lf 1499191) (lf 136903762026649) (lf 3162451)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 1612345848116297798) (lf 131951059927056)) (node (lf 127004935774343) (lf 13490512009) (lf 1085498367919390896) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 15369355310) (lf 1597575) (lf 1597575)) (lf 12416589993) (lf 14832738507) (lf 1103514964915290292)) (node (node (lf 113809185431687) (lf 15369617486) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849709) (lf 7852499029) (lf 3211559)) (node (lf 7895918115861830975622) (lf 66524279136281) (lf 1810525) (lf 3457383)) (node (lf 15101075615) (lf 1663171) (lf 108807456308923179341512744) (lf 86871887822876))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 837764100167843978) (lf 8781587041621250719886) (lf 1024107)) (node (node (lf 10035389090457605750792) (lf 131956428636256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1466419) (lf 119311441748119) (lf 3473719)) (node (lf 17044376608787) (lf 136902151184537) (lf 1827023) (lf 3375481)) (node (lf 319523) (lf 56630687948871) (lf 1941613) (lf 136349911810076))) (node (node (node (lf 1812062219) (lf 136351925076026) (lf 1812062219) (lf 1812062219)) (lf 11142049619144025096206) (lf 101553901283135817486237712) (lf 3195139)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 66526426882073) (lf 3227973)) (node (lf 12550627467) (lf 846779546229620890) (lf 1035953273856082082) (lf 100065222246416)) (node (lf 1876149) (lf 5436416071) (lf 62129722695729) (lf 136350046027806))) (node (node (node (lf 918828892453707914) (lf 15033983072) (lf 918828892453707914) (lf 918828892453707914)) (lf 1071952929991475342) (lf 8855378520966094717072) (lf 3490073)) (node (lf 87421443301523) (lf 1396146124410372118) (lf 8265118743802991411352) (lf 3424599)) (node (lf 157232243359758) (lf 851282596235411612) (lf 131407277777123) (lf 85772107743256)) (node (lf 127005875298439) (lf 14564270217) (lf 7852679251) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 11677958190) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 15906513101) (lf 1693419988130267192)) (node (node (lf 113811198697611) (lf 133054732320846) (lf 113811198697611) (lf 113811198697611)) (lf 106114751783057) (lf 14832804051) (lf 3359023)) (node (lf 7896026205551422750854) (lf 106115288719541) (lf 53332555702301) (lf 3342697)) (node (lf 12953297041) (lf 11953940565911115726914) (lf 132506789404873) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 105565599039546) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 1712209) (lf 876603)) (node (node (lf 3422724115) (lf 868453) (lf 3422724115) (lf 3422724115)) (lf 102816485367955) (lf 999917878962176198) (lf 3326265)) (node (lf 10404224881745549475850) (lf 9150449853405299277976) (lf 14966972575) (lf 3187075)) (node (lf 1368227) (lf 118211393167559) (lf 68727060930605) (lf 100066161770526))) (node (node (node (lf 11476770955) (lf 117660629778496) (lf 11476770955) (lf 11476770955)) (lf 1360112928808026126) (lf 123709085573321) (lf 3293443)) (node (node (lf 99516339658901) (lf 16643981418) (lf 99516339658901) (lf 99516339658901)) (lf 7852171285) (lf 119311441764505) (lf 3162439)) (node (lf 51129237069845) (lf 68723839311925) (lf 893029) (lf 13087408144)) (node (lf 30239724199943) (lf 7047094345) (lf 1657386792527921200) (lf 12215148598))) (node (node (node (lf 25840603766799) (lf 868419) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622097) (lf 14430150867) (lf 3391773)) (node (lf 118208171548823) (lf 100617327796375) (lf 14967087315) (lf 3318163)) (node (lf 10671546511) (lf 1441187618913452080) (lf 131407277777063) (lf 102264782405656)) (node (lf 1384489) (lf 13893214411) (lf 133605898215603) (lf 16107462768)))) (node (node (node (node (lf 1006706695) (lf 13087719478) (lf 1006706695) (lf 1006706695)) (lf 58827831894059) (lf 44535523106831) (lf 136905641238713)) (node (node (lf 113811198828687) (lf 14362165334) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607917) (lf 16443482325) (lf 3522863)) (node (lf 10330573028832560988168) (lf 106115288719513) (lf 15101304989) (lf 3457393)) (node (lf 15100747921) (lf 1679561) (lf 136905372803273) (lf 13087506460))) (node (node (node (lf 92918464454791) (lf 117660227125306) (lf 92918464454791) (lf 92918464454791)) (lf 11611234445) (lf 62127843434569) (lf 8389500989)) (node (node (lf 5570256915) (lf 16241279077) (lf 5570256915) (lf 5570256915)) (lf 133602945163411) (lf 1777753) (lf 3408193)) (node (lf 10537361547) (lf 103916399648939) (lf 193520556802128) (lf 3416479)) (node (lf 10773348927599370633250) (lf 127008023109831) (lf 16175194343) (lf 113260301500446))) (node (node (node (lf 13624270987) (lf 12885770304) (lf 13624270987) (lf 13624270987)) (lf 131403519221927) (lf 132505178595473) (lf 3482023)) (node (node (lf 1237015) (lf 16107143280) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 136903762043081) (lf 3457359)) (node (lf 12684861595) (lf 95509714816837451367415836) (lf 1941733) (lf 9664503824)) (node (lf 96218610196615) (lf 7047028745) (lf 132506789224625) (lf 12886237248))) (node (node (node (lf 43432789794827) (lf 16241942642) (lf 43432789794827) (lf 43432789794827)) (lf 62126769446957) (lf 14430134419) (lf 3473695)) (node (lf 100615985488019) (lf 100617260679318) (lf 14967005339) (lf 3473761)) (node (lf 10671595665) (lf 106115557171377) (lf 1071984270166999238) (lf 117657945423896)) (node (lf 7046766631) (lf 927853687049044106) (lf 133605831098546) (lf 16644333688))))) (node (node (node (node (node (lf 1138823) (lf 13087653934) (lf 1138823) (lf 1138823)) (lf 11879653543) (lf 7315628109) (lf 112434676543674628493180980)) (node (node (lf 96216999387275) (lf 117661569302606) (lf 96216999387275) (lf 96216999387275)) (lf 91882494582086001678942224) (lf 6241820755) (lf 3260709)) (node (lf 118209782210711) (lf 35737953558553) (lf 122060556288154) (lf 3342691)) (node (lf 15100797081) (lf 680003) (lf 1908841) (lf 133051108442136))) (node (node (node (lf 2617434119) (lf 15369420854) (lf 2617434119) (lf 2617434119)) (lf 102815948431499) (lf 131405532717255) (lf 1121530463204868280)) (node (node (lf 1187857) (lf 15369764960) (lf 1187857) (lf 1187857)) (lf 7084346957107568115856) (lf 1540279456911474710) (lf 3326259)) (node (lf 14563877001) (lf 136902151184565) (lf 15101321431) (lf 3309941)) (node (lf 1008911880251736216) (lf 1026937276964864194) (lf 8855486620552901755048) (lf 10469851164))) (node (node (node (lf 900812294652559497) (lf 12483117114) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906349229) (lf 53331750395921) (lf 1949918)) (node (node (lf 12013723795) (lf 1876092) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 53332287348761) (lf 3547567)) (node (lf 10671579275) (lf 103366643826858) (lf 1013431976714764496) (lf 9663963152)) (node (lf 1876137) (lf 7896134315035445444742) (lf 16040714415) (lf 10604068894))) (node (node (node (lf 86321394720907) (lf 13825065027) (lf 86321394720907) (lf 86321394720907)) (lf 1071953480082866342) (lf 123709085524113) (lf 3244303)) (node (lf 47830836371475) (lf 1396146674501828646) (lf 136904298930377) (lf 3277139)) (node (lf 1302559) (lf 103916399599773) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 100617059360903) (lf 14564335817) (lf 1085498367650955440) (lf 1876003)))) (node (node (node (node (lf 1204363) (lf 11677810734) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 15906480331) (lf 1117027413064843444)) (node (node (lf 113811198713999) (lf 126457662455886) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783081) (lf 6241820693) (lf 3309863)) (node (lf 7896026205551489900690) (lf 66524816023605) (lf 68725987057749) (lf 3539303)) (node (lf 10537345169) (lf 1728707) (lf 108807751456828358694338600) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 133053121708086) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 8781650092566125297806) (lf 1024059)) (node (node (lf 14027202705) (lf 133055940280416) (lf 14027202705) (lf 14027202705)) (lf 92487031319405306755432466) (lf 122610110881943) (lf 3506487)) (node (lf 17044376608779) (lf 136901614182553) (lf 1826975) (lf 3424633)) (node (lf 352291) (lf 47834057990151) (lf 68727060930667) (lf 10469998620))) (node (node (node (lf 2885804043) (lf 12483264570) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417126) (lf 123709085573325) (lf 3227907)) (node (node (lf 14161436819) (lf 15436054630) (lf 14161436819) (lf 14161436819)) (lf 4094107701) (lf 66526963769369) (lf 3260741)) (node (lf 6862900449933387776138) (lf 102816283967642) (lf 1089996469384528034) (lf 102264245534736)) (node (lf 1026919682631073954) (lf 5973286983) (lf 62129722499121) (lf 10604216350))) (node (node (node (lf 1171471) (lf 1876035) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 8855446076609772716176) (lf 3522841)) (node (lf 100615582834835) (lf 101717107957927) (lf 9150593986187843240088) (lf 3473751)) (node (lf 157232243326990) (lf 864795044384964764) (lf 128108608643271) (lf 86871619387416)) (node (lf 6715398561535624495238) (lf 15638012041) (lf 7852679219) (lf 868387)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 15906611405) (lf 1693419988130136120)) (node (node (lf 96217938911367) (lf 136353267253326) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607919) (lf 16443416787) (lf 3440943)) (node (lf 1253401) (lf 101717107974297) (lf 68725987057693) (lf 3309933)) (node (lf 15100780689) (lf 1646787) (lf 132506789404841) (lf 102265050841116))) (node (node (node (lf 7305658333200028598407) (lf 12482797626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009357) (lf 53331750412365) (lf 8389566557)) (node (node (lf 1812127763) (lf 1876074) (lf 1812127763) (lf 1812127763)) (lf 133603213615283) (lf 999917878962176150) (lf 3277117)) (node (lf 102815008792731) (lf 1531963) (lf 1843297) (lf 3219847)) (node (lf 1400995) (lf 127007486189767) (lf 110016382146554406048989228) (lf 102265185058846))) (node (node (node (lf 13624254603) (lf 123158187999296) (lf 13624254603) (lf 13624254603)) (lf 97318524510375) (lf 132505178595529) (lf 3326211)) (node (node (lf 117108525703317) (lf 1015914) (lf 117108525703317) (lf 117108525703317)) (lf 12416622771) (lf 123709622509769) (lf 3211591)) (node (lf 51131384569883) (lf 35738221912093) (lf 958565) (lf 113259361976336)) (node (lf 56628540203047) (lf 5436416009) (lf 1657386792527724592) (lf 12482723875))) (node (node (node (lf 43432789811215) (lf 1597546) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446959) (lf 133605092925651) (lf 3359007)) (node (lf 100615582834823) (lf 101167352135846) (lf 14967087259) (lf 3375457)) (node (lf 14966579351) (lf 175926223011896) (lf 131407143526599) (lf 105563317338136)) (node (lf 3288670247) (lf 113813212455051) (lf 134156727894226) (lf 16241279011)))) (node (node (node (node (lf 2617319431) (lf 113261912113206) (lf 2617319431) (lf 2617319431)) (lf 58827026554891) (lf 1504246261309063238) (lf 136905641107641)) (node (node (lf 6420178585566483398790) (lf 131955757547606) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030833297) (lf 9003002018649834406036) (lf 3211569)) (node (lf 12416393367) (lf 136902151184567) (lf 14832803997) (lf 3482023)) (node (lf 15101075609) (lf 1745097) (lf 136905372803241) (lf 113260167282716))) (node (node (node (lf 110510650499207) (lf 123157785346106) (lf 110510650499207) (lf 110510650499207)) (lf 15906218155) (lf 62128917192783) (lf 8389369917)) (node (node (lf 5570453523) (lf 16242221170) (lf 5570453523) (lf 5570453523)) (lf 133603213598867) (lf 53332287348821) (lf 3440961)) (node (lf 12550643867) (lf 103916399648923) (lf 193520556769360) (lf 3383707)) (node (lf 1417379) (lf 118211393151111) (lf 16175194319) (lf 117658348077086))) (node (node (node (lf 11476885643) (lf 131954281152576) (lf 11476885643) (lf 11476885643)) (lf 96218744414351) (lf 132506252353741) (lf 3514795)) (node (node (lf 17044108140563) (lf 136355683172466) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 119311441666201) (lf 3490127)) (node (lf 14832345243) (lf 106115557187765) (lf 2007269) (lf 15369109520)) (node (lf 127005338443943) (lf 14027399367) (lf 1085498367919587536) (lf 1597603))) (node (node (node (lf 25840603750407) (lf 16643981379) (lf 25840603750407) (lf 25840603750407)) (lf 35737416572945) (lf 133605092909203) (lf 3490079)) (node (lf 118208171532435) (lf 1515577) (lf 14161633435) (lf 3490145)) (node (lf 12953313437) (lf 12953559225) (lf 1071984270166999206) (lf 123155503644696)) (node (lf 3825606697) (lf 1679437) (lf 2007157) (lf 1015843))))) (node (node (node (node (node (lf 1204359) (lf 117659421818926) (lf 1204359) (lf 1204359)) (lf 12416524455) (lf 6241755149) (lf 136905641320661)) (node (node (lf 113809185431691) (lf 123159127523406) (lf 113809185431691) (lf 113809185431691)) (lf 106114751783085) (lf 6241853525) (lf 3309861)) (node (lf 118209782145159) (lf 66524816023607) (lf 120960373571738) (lf 3359079)) (node (lf 12953313425) (lf 811075) (lf 66528037642343) (lf 136349643374616))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 102816082649227) (lf 8781650092566125297862) (lf 136904768684216)) (node (node (lf 44533509398543) (lf 126458870415456) (lf 44533509398543) (lf 44533509398543)) (lf 8855234388183685070992) (lf 1540279456911376406) (lf 3359031)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 15101321423) (lf 3342709)) (node (lf 1008911880251736208) (lf 1630279) (lf 9150634525732254580904) (lf 131951865233436))) (node (node (node (lf 1138699) (lf 131953878499386) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 53331750363153) (lf 3162371)) (node (node (lf 14161207443) (lf 15435907174) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 66526426882121) (lf 3178821)) (node (lf 12550660251) (lf 103366643826842) (lf 1859683) (lf 10939924496)) (node (lf 1482925) (lf 8486430125394151096454) (lf 1080995317645164718) (lf 131951999451166))) (node (node (node (lf 95117487743115) (lf 13826023502) (lf 95117487743115) (lf 95117487743115)) (lf 1071953480082866318) (lf 132505178546321) (lf 3457297)) (node (lf 47830836371463) (lf 1396146674501828630) (lf 136904298930329) (lf 3342675)) (node (lf 17044242358287) (lf 106115557138589) (lf 1612345848116068390) (lf 136349106503696)) (node (lf 127005875364007) (lf 15638077641) (lf 1085497268139327664) (lf 1876131)))) (node (node (node (node (lf 1335435) (lf 131953073193006) (lf 1335435) (lf 1335435)) (lf 12416524425) (lf 13758980237) (lf 2039929)) (node (node (lf 96217938911371) (lf 13825294414) (lf 96217938911371) (lf 96217938911371)) (lf 97318524493969) (lf 7852433429) (lf 3326247)) (node (lf 7896026202252887867526) (lf 66524816023577) (lf 53332555767837) (lf 3211625)) (node (lf 12953297049) (lf 1859779) (lf 108807751488355205353373736) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 8781650092566125265038) (lf 942187)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816619602099) (lf 119311441649815) (lf 3522871)) (node (lf 32437673631771) (lf 7084382990303170461848) (lf 14967038159) (lf 3449251)) (node (lf 417827) (lf 98531217785703672605851654) (lf 62129722712109) (lf 10940039198))) (node (node (node (lf 2885902347) (lf 13087801408) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417102) (lf 132505178595533) (lf 3260675)) (node (node (lf 29139004497941) (lf 16107044970) (lf 29139004497941) (lf 29139004497941)) (lf 3825639445) (lf 123709622509781) (lf 3293509)) (node (lf 1286173) (lf 1548349) (lf 827491) (lf 105562780467216)) (node (lf 1368103) (lf 7047028807) (lf 62129454063665) (lf 11678277678))) (node (node (node (lf 17043571204107) (lf 1876163) (lf 17043571204107) (lf 17043571204107)) (lf 35737416622125) (lf 1728595) (lf 3244315)) (node (lf 87421443301511) (lf 101717107957911) (lf 9150593986187843141784) (lf 3490135)) (node (lf 10671579287) (lf 1581121) (lf 128108608643239) (lf 10939990040)) (node (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 134706483716275) (lf 1335402)))) (node (node (node (node (lf 873787397950750854) (lf 105565330604086) (lf 873787397950750854) (lf 873787397950750854)) (lf 1400875) (lf 14832738445) (lf 1693419987324829752)) (node (node (lf 113810124955783) (lf 13825441870) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849681) (lf 14832836821) (lf 3457327)) (node (lf 10330573011789929414664) (lf 136901614297269) (lf 15101305045) (lf 3285391)) (node (lf 15101075613) (lf 1679555) (lf 136904835915977) (lf 105563585773596))) (node (node (node (lf 9740205152083657170950) (lf 13087752250) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686315) (lf 62127843434573) (lf 8389566525)) (node (node (lf 5570224147) (lf 16107044965) (lf 5570224147) (lf 5570224147)) (lf 102816619585683) (lf 999917878962077846) (lf 3350935)) (node (lf 10537361555) (lf 4094124059) (lf 53332555800657) (lf 3375485)) (node (lf 1466531) (lf 113812943986823) (lf 132507057627309) (lf 105563719991326))) (node (node (node (lf 10403045515) (lf 15369502784) (lf 10403045515) (lf 10403045515)) (lf 97318524510351) (lf 114912858284177) (lf 3350935)) (node (node (lf 954862087250813074) (lf 133057014022256) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058227) (lf 136904298930391) (lf 3359055)) (node (lf 10478164998020038606868) (lf 68723839311917) (lf 1876195) (lf 117657408552976)) (node (lf 88859811084653856798556166) (lf 7047159881) (lf 1657386792259289136) (lf 12483584058))) (node (node (node (lf 43433863553039) (lf 16107724912) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688721) (lf 16309199059) (lf 3408159)) (node (lf 118207768879239) (lf 101167352135830) (lf 14832787659) (lf 3408225)) (node (lf 999886538786652302) (lf 175926223011888) (lf 131407143526567) (lf 13087473688)) (node (lf 3825541159) (lf 13758980235) (lf 134156727894194) (lf 16241680498)))) (node (node (node (node (lf 4764803079) (lf 117659958689846) (lf 4764803079) (lf 4764803079)) (lf 90068884532266470469812234) (lf 1504246261309063182) (lf 136905574121688)) (node (node (lf 7600770206283894702214) (lf 133055269191766) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 106114751733905) (lf 1761367) (lf 3227955)) (node (lf 14563877015) (lf 101717107875993) (lf 14832738461) (lf 3506545)) (node (lf 15101075601) (lf 1876169) (lf 132506789159081) (lf 117658213859356))) (node (node (node (lf 110511187370119) (lf 12483076154) (lf 110511187370119) (lf 110511187370119)) (lf 12685025453) (lf 53331750412305) (lf 68727329235005)) (node (node (lf 12013707411) (lf 16643981413) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 48934106603545) (lf 3473729)) (node (lf 102815008776339) (lf 103916399583387) (lf 15101321433) (lf 83572547584016)) (node (lf 1482915) (lf 127007486173319) (lf 16175194287) (lf 123155906297886))) (node (node (node (lf 13624369291) (lf 133053792796736) (lf 13624369291) (lf 13624369291)) (lf 131403384971431) (lf 123709085556881) (lf 3547567)) (node (node (lf 30238650343447) (lf 16241361010) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 136903762043033) (lf 3539279)) (node (lf 12684861581) (lf 106115557187757) (lf 1892455) (lf 126453501706256)) (node (lf 100616656707719) (lf 14564270279) (lf 1085498367919587504) (lf 13825064995))) (node (node (node (lf 43432789794823) (lf 16644595832) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446953) (lf 16309182611) (lf 3522847)) (node (lf 118209782145171) (lf 35737953558581) (lf 122060556353738) (lf 3514795)) (node (lf 15100797085) (lf 12953559217) (lf 1044962122311188646) (lf 15369175064)) (node (lf 7046832169) (lf 6241787981) (lf 68727597867123) (lf 1335420))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2022471c4790965 0x200a472c75904ee 0x1d3a473c2770506 0x239e473874904ea) (w 0xe92474c43d0839 0xf7421648eb87ca 0x1cc12748ed8862 0x1c1e39e870691df)) (q (w 0x1ae433ac73d0ce9 0x23ce397869491e3 0x1e0a47ac73d0d71 0x23de46c88ab099a) (w 0x1b0a47cc0c3068d 0x197436048fb8cbe 0xd1a47ec67d06f2 0x1cbc39648ff8252))) (q (q (w 0xe92481c6bd1203 0x1cf434944dd89ba 0x1cb439786f8920b 0x1854483c53d0e5b) (w 0x242e33a86f49213 0x243e29e890d82da 0x1bd2488c73d0e55 0x242c29e49138e7a)) (q (w 0x1b3c3798686922b 0x1c2a48bc3930376 0x24540b4470b8cb6 0x246e47a86929233) (w 0x5b2488c9110d4d 0x11e427f491d80da 0x248620488ea923f 0x115c1d24923885e)))) (q (q (q (w 0x1cb430a445188a2 0x198437a853c924b 0x19fa493c6e90866 0x75412649298cbe) (w 0x24b610b83489257 0xbe2497c2b905ed 0xd12498c0f503ca 0x9d41bc49338572)) (q (w 0x1a5c38e867a926b 0x24e6224853c926f 0x93a491c9230861 0x24ee3d887b50436) (w 0x24f60db82bd002d 0xb9249fc10502ed 0xb7c3064941860e 0x251649b816a9287))) (q (q (w 0xd3c47f494784a6 0x19ec1ba816b11ff 0x1a5c330865b0d72 0x37c0b646938d26) (w 0x196c34b82509293 0x25360b6867b1297 0x253e1bb88f102d9 0x254643183611099)) (q (w 0x1b044a9c6ff0df9 0x1b6a4abc53b12ab 0x1bfc36e49598e3a 0x196435446dd8d32) (w 0x256e485853a8cb3 0x1f5c09b813b002d 0x5a09bc13d106e 0x5a09dc7ff1106))))) (q (q (q (q (w 0x5a3edc84f0fb6 0x5a3f1c7e310d6 0xe923ebc8370fae 0xeec213483788a6) (w 0x20de28c8836909f 0xdda269c4d309b9 0x196c34b44dd92aa 0x252e4a586be8d2f)) (q (w 0x200e42885c51005 0x5324aec44d0749 0x5a4afc011002a 0xe3427f47e78fce) (w 0x1cf435349618716 0x240e481861492c7 0xba44b2c9630d71 0x25a632e86ac92cf))) (q (q (w 0x19e4375c72f0dd5 0x1ba24b6c4a712d7 0x25c6395896f8e7a 0x1c824b9c6590cf1) (w 0x1b0e36185d70cbe 0x25d633e896905d5 0x5a4bbc65f0de1 0x1a6a3e9c81b0fa6)) (q (w 0x88c133465f8cbe 0x207c261882e8d37 0x25bc37a481b9042 0x1ce639d873892f3) (w 0x73232ec65d0cf9 0x23d4374467d8412 0x215418388ae8dd3 0xa1c0e648f59042)))) (q (q (q (w 0x25ee46287ff1026 0x1a1415686510d41 0x25ec14688128ca3 0x25f6363839292f7) (w 0x1ffe46287ff0399 0x195e0dd86570d11 0xd12344c6d70841 0x25fe1af8381046e)) (q (w 0x189c2ae86090cf9 0x17da33ec1b30c46 0x260e2ab89818aba 0x26161a3805d0689) (w 0xbea4c3c14702ed 0x5da4c4c1b3036e 0x26360a1898b811e 0x263e1c4838d0971))) (q (q (w 0x1a2637a86610d11 0xe024c8c5c50c89 0xaac1a34993852a 0x265e2eb8782932b) (w 0x19124ccc94b06ed 0x1cf436b499b8a4e 0x236a39ec6f50daf 0x19124cec8cd0b22)) (q (w 0x256433d499f8b86 0x1abc4bb84a69343 0x1aa647986a892ef 0x272479c5c51335) (w 0x268e217842700b6 0x5b24d2c3890791 0xfe427f49a792da 0x1f2415c87b49353)))))) (q (q (q (q (q (w 0x26ae3e686290c5a 0x26b63d2835911a9 0x26be1c4838f0b05 0x5a4d8c8fd02d9) (w 0x5a3e7c7cf100a 0x5a402c98f1312 0x3623f0c8670fc2 0x15742fa42d985b2)) (q (w 0x89c13349898aae 0x7ba4dac0931367 0xa3413441ef8366 0xabc1a249b783b2) (w 0x157431049b986ba 0xadc17b49bb8ab2 0xfa42f240ed81da 0x196c38d49bd87ca))) (q (q (w 0x201c2618810937f 0xe741d0846c900f 0x27061df842e9023 0xcc24e1c27306f1) (w 0x16e24e2c1c1038e 0xb741a349c78ab6 0x88413349c985aa 0x1aa635482529397)) (q (w 0x1a044e6c7330c8d 0x8744e7c1bb0006 0xc1c42d421d8432 0x246c1bb49d191a6) (w 0x191c00149d3849e 0x1a9c17346478c92 0xc421746498cc2 0xba448886168cc3)))) (q (q (q (w 0x275611b822a9223 0xdd24ebc4930a41 0xd1c35c89d9869e 0xc14183878693b7) (w 0x277e0a3850293bb 0xe924f0c34f1259 0xc2c30a49e388aa 0x279e0ea856893cb)) (q (w 0x175a4f4c30706f1 0x1afa4f5c44904ee 0xb9a32dc71b0cb6 0x27b61ba871b92ca) (w 0x99a4f7c1490a05 0x99a4f8c239047e 0x125424049f3840a 0x27de0a3834c93eb))) (q (q (w 0x27e61c5838d0a11 0x1852371c7330dc5 0x145c41b49fb8bfa 0x27f64ec8346906f) (w 0x203e40782730ec5 0x203a4ffc24704ea 0xc2c430480f91ce 0x280e1d984b69403)) (q (w 0x11e42844a0589aa 0x28262d685d4940f 0x10c2384c72f0e11 0x213a505c5c10776) (w 0x14641d2484f8b82 0xbc01984b8941b 0x284624b83a4941f 0xe92509c40b0a05))))) (q (q (q (q (w 0x71c1544a1587e6 0x178c10685a68553 0x13541d24a178bba 0xef425c44cf899e) (w 0x286e27283a49433 0x283250ec1c10665 0x132c30a4a1f8a2e 0x288e155834c9443)) (q (w 0x187c31182110b49 0x2576229895c944b 0x10c2513c697049d 0x7ba514c5c50136) (w 0x5a515c2f7040e 0x1b1a3b7c7770ede 0x1b1e1c98003139a 0x18323bbc5c30a95))) (q (q (w 0x118c1d249cd85c2 0x28b615c82fa88c7 0xd22517c2b90699 0xb841b64a3186be) (w 0x152e2ab854a9467 0x28d60e280410749 0x14e251bc3df0789 0x1bfc38f44dd89ba)) (q (w 0x28e623c84b48e3f 0x140c51dc49b0be9 0x131429c4a3d88ee 0x187c1088622947f) (w 0xb9c4b283789483 0x2004039874a92cb 0x17b432881ba9487 0x105c05745ed8596)))) (q (q (q (w 0x25ac25246518822 0x284c2844a4582d2 0x32419e814c9427 0x29260708168948f) (w 0x1602525c2b90bf5 0xfea526c3e707ba 0x293e28184ff00be 0x2946173897302d9)) (q (w 0xdd2529c35906e9 0x10542dc49039206 0x16e60a38346882b 0x14f252ac5910bc9) (w 0x295e253897992f2 0x185c13685850bc9 0x286a52cc30f06f2 0x11742314a1b89c2))) (q (q (w 0x1774120841488c7 0xb841a24a5b8bca 0x24540b54a5d85b6 0x298603a843f14bf) (w 0x161c26689070c2d 0x14bc1dd84b8920f 0x17144f9826a94c7 0x17c02b842c93e7)) (q (w 0x1bf638f86fc94cb 0x1bba38fc2b90bed 0x299e173896992d2 0xb9a534c2ab05cd) (w 0x29b60b48a6b92e6 0x29be252896b02d9 0x5a2538c43d0ba1 0x29ce074896d92da))))))) (q (q (q (q (q (q (w 0x29d60ef831f05f1 0x5a2368c6d10725 0x142c29c4a778252 0x1a9e48986a694f3) (w 0x14ea489c2e70a72 0x3a40b64a7b8866 0x29fe0718a5694fb 0x43a377c6ff0ddd)) (q (w 0x23ec5294a81830a 0x47c0bb4a838e02 0x1abe36286ae950b 0x12d2543c0e913d9) (w 0x109a544c4b30062 0x14e2545c42d005a 0xec0574a839506 0x2a3e35782ea951b))) (q (q (w 0x2a4654483c70965 0xf22549c43d0a75 0x14e21e4c4271516 0x10f42ea4a8b8976) (w 0x2a5e26b8544952b 0xbd417b802f03dd 0x2a6e224853a9533 0x1c9254ec0e902d1)) (q (w 0xe4c30286cf0de6 0x1be437584a4953f 0x2a8e18c82f49543 0x189a552c0c705ed) (w 0x2a9e2cc857d040e 0x2aa630482b10bed 0xf12365c6cb0725 0x2aae2bd857d0066)))) (q (q (q (w 0x187a556c5910c3d 0x8242d24aaf892a 0x1b3e36783929563 0x17d42fd82db0c19) (w 0x15a40fd858e9567 0x135c54841fb8ac6 0x36c33f816c8ac7 0x1cf429d458f8d8a)) (q (w 0x19ec0b5467f883e 0x108436dc6db0e3a 0x1a2429e4ab580ea 0x2ade24b84fe8d13) (w 0x14ea55cc14b0a11 0x38452b4abb8a16 0x2afe07482e6957b 0xd1a24ec0d50939))) (q (q (w 0xeec2594ac186c2 0x2b162c885dc9587 0xde2563c07502d5 0xbc17a4ac9860a) (w 0xc743114acb85ee 0x2fe05f82d8959b 0xb0a16cc1b90a95 0x6cc0f642c3836e)) (q (w 0x152e2ae860a83db 0xf0a2a6c1b90a99 0xe241e243c38712 0xb060db82c0878b) (w 0x8a2115c1b50455 0xe342404229836a 0x7c60d981f08903 0xafa1e3c389078d))))) (q (q (q (q (w 0x15744a142bf836e 0x18362ae860c8c17 0x24821fdc38b07f5 0x15642d149218716) (w 0x16962ac85a48b47 0x281a2d3c5590b4d 0x14bc42749438a52 0x203e1b7880e909f)) (q (w 0x27524fac38d13e9 0x14cc51449d5836a 0x1dde0dc8776940f 0x2732514c389146d) (w 0x149454b49cd8936 0x162e2a8858a946f 0xec2302c5550c09 0x6b410f43b18706))) (q (q (w 0x16362a8858c843f 0xab2301c5550c05 0x154c2da42ad835e 0x11c61c284708b6b) (w 0xeba0ebc1ab03ad 0x6c42a443af8706 0x26d62e289b48a93 0x28624d4c52b1351)) (q (w 0x14945024a978a5e 0x29d607a8a74940b 0x8722aac5550bd9 0x131453f421d835a) (w 0x194e32980028bdb 0xa32ac6550005 0x1934001464b8c96 0xe32780028c9b)))) (q (q (q (w 0x6ea327c6810375 0x1a140dd46818d06 0x6ee34381ba8d07 0xe4a342c6c90725) (w 0x1cec33943938d9a 0x19a639786688ce7 0x19aa333c71d0ccd 0x1b14336466b8dfe)) (q (w 0x1a1e39986d28cdb 0x192a348c7330d21 0x1cd4340464b8e6a 0x1a1639a86848d03) (w 0x193234fc7290d3d 0x1ca4365464d8e52 0xe38b80028d8b 0xe4a341c7170d05))) (q (q (w 0x1bcc32943938e2e 0x1b2637986ce8ca7 0x19c2331c6b70cc5 0x1adc34746718d6e) (w 0x1a9635b86a48d1f 0x1952359c6b70d65 0x6cc00b46558d6e 0x6fe0df80168367)) (q (w 0x5a0dcc1b9002d 0x6dc00b41b5836a 0x6f60de8016836f 0x5a35bc7af002d) (w 0x1fdc00b46cb8fd6 0x1b3e3f980168d9b 0x5a369c78f002d 0x1fbc00b46f38ff6)))))) (q (q (q (q (q (w 0x5e3a380168dff 0x732004c0090399 0x4c0e6400f801e 0x7363ee81cc8027) (w 0xe1e2a783870a91 0xb622a4c86f0fcd 0x155c2a642d9871e 0x153e2ab87768a9b)) (q (w 0x6e238bc55d1399 0x21bc0e641b9871e 0x1ade3dc86b6839b 0x1b32365c8710d95) (w 0x21dc36746cd90f6 0x1b4e3cd86d28d9f 0x1bfa379c87f0de5 0x1d4c00b46ff90ea))) (q (q (w 0x15560d78554802f 0x9040e085a70bc9 0x18ac40945a7938e 0x240db471d901a) (w 0x1741144729801e 0xd1c11c82288e5f 0x32c39ac34d0e67 0x196c2ea473b801a)) (q (w 0x194c351465b86ee 0x18544b884a48d47 0x1d4e1f983c88e8f 0x1dde33c89010c2d) (w 0x28ea3c7c6af05cd 0x12542fd479b8926 0x16ec32247af8bee 0x179412089c68f73)))) (q (q (q (w 0x170432247dd8bba 0x1fae3038aac8fcf 0x1f3a3f7c0590451 0x1fce00780130012) (w 0x110436dc6db083d 0x3ec17b47f780ea 0x81417a47fb8576 0xae43998a2e901b)) (q (w 0x11e420484fe8e67 0x21be28c8523146e 0x12e2438c0e11489 0x13843f548778782) (w 0x1d1e071874689c3 0x129243dc2fd0701 0xac0d949cd81c6 0x1d1e18587469477))) (q (q (w 0x16d62da86c90e29 0x1c56340870f0b15 0x296253fc1470a09 0x19e433a89010d72) (w 0x16cc2d88916955b 0x16ce1f884fe8b63 0xde2567c1291539 0xb425c46c38d86)) (q (w 0x2b4e4a9853c95a3 0x202c3f94ad58d82 0xec601183b08fe7 0x177a405c0bb0ca9) (w 0x107256bc5e307ce 0x17921d8c41f0762 0xb443024ad98546 0x11c2168c6110c2e))))) (q (q (q (q (w 0x2de25184a7016e 0x21da56dc43d0a79 0x195c3894877820e 0xdd44aa85388e27) (w 0x2b7e1f8841e95bb 0x15f2570c63706e9 0xfea571c58307c2 0x2a8429c4ae580c2)) (q (w 0x2b9e03082289543 0x14e2574c2e10c19 0x2b8430a4aeb8a2a 0x2bbe4ad816895db) (w 0x29a2578c5290c89 0x4e41a44a698d5e 0x1cee066873a95e7 0x1f7257ac5230c89))) (q (q (w 0x2bde1cd85bb0b26 0xe9257cc2b905e9 0xe0257dc51f0a3a 0xcc0f64afd863a) (w 0xe9257fc57d0af6 0x13441d24b018b36 0xf7c5554b0389b6 0x138c1d24b058af6)) (q (w 0x10444754b0789d2 0x152c31148eb892e 0x2c2e19586269613 0x7ee364871103f5) (w 0x188a586c2b705f5 0xabc1a34b0f862e 0xb842a54b1186c6 0x2c5619086269627)))) (q (q (q (w 0x2c3a58bc4330bc5 0xa742f34b0f8c12 0x37c0b44b198b6e 0x2c7621e89189637) (w 0xe9258fc3fb0a0d 0xae41a34b218822 0x182415a85f89647 0x2c9e0a38348964b)) (q (w 0x2a62594c35f0701 0x140844b2b8572 0x17041dd857a965b 0x109c1ef83c8965f) (w 0x2cc624a83a48793 0x2cce2ce859103dd 0x187a4e6c4c51399 0xbf43124b3587ce))) (q (q (w 0x2ce61708346966f 0x14e259dc0590859 0x9fc32b472d8e5a 0xac0f6427b84f6) (w 0x2cfe23c85f4967b 0x17d25a0c40b1421 0x2d1623a8b438c0e 0x278a5a3c40d0bb9)) (q (w 0x166c3ee444f889e 0x278e2de83a508aa 0x1f72206c40d0b4d 0x103450b45a7968e) (w 0x285e2fe85f8881b 0x19125a3c2bd0699 0x130c29e4b498b7a 0x12dc0638ac29697)))))))) (q (q (q (q (q (q (q (w 0x298a5a6c3bb0a5e 0x189a5a7c0cb0186 0x19125a8c599065a 0x2d562e08b538a56) (w 0x112449c86fd0bad 0x2d662ff890296af 0x29425adc0e102d9 0xca43134b5d81be)) (q (w 0x2d8624c854a96bf 0x103c0344b638c42 0x2d9e2c285d696cb 0x2da601780c70365) (w 0x20c45b5c62b1051 0x2a0e28a8a8296db 0x2dbe1ac851509b9 0x20aa5b8c30f105d))) (q (q (w 0x12444914b738506 0x2dd654b83bd096e 0x10b25bbc9531271 0xc3c56e4b7987f2) (w 0xd8c0074add899a 0x9bc13881ba96f7 0xd2416b834c96fb 0x4c00787d296ff)) (q (w 0x17d25c0c009104a 0x9a25c1c4990922 0x59c52b4b858112 0x2e1e145826682cf) (w 0x3ae0a080eb02ed 0x2e264f981f104d5 0x9aa506c4971419 0x269a4eac26913aa)))) (q (q (q (w 0xad41a249a781c2 0x1cf639e841e9717 0x13b6276839d09dd 0xd1a277c8251701) (w 0x18242fb4b81857a 0x3241a24b8d856a 0xed41d24b8f8692 0x20f415c88ac9723)) (q (w 0x10ba5c9c62d0c52 0x12da5cac3bd0116 0x24425cbc4b316d2 0x15ec2c18585039e) (w 0x3f40a081769733 0x2e7616b836c9737 0x259c1bc4b9f847e 0x2e8606281b692cf))) (q (q (w 0x142428284931641 0xafa5d1c3dd1643 0x2e962fd85f505b6 0x12e425a83df078d) (w 0x2e9e23c85fa878f 0x11e42fa82db0bf5 0x2eae11789ce9753 0x11e45d482bf0bf5)) (q (w 0x2ebe2df8266975b 0x9aa5d8c1e705f1 0x281a5d9c1b50366 0x259a503c3890716) (w 0x8240f64967860a 0x1d625dac57b0b06 0x9d413988ab08b6 0x27062e089c0976f))))) (q (q (q (q (w 0x2ee63bd80fd0edd 0x10b25ddc3bb0b05 0xe925d1c4311746 0xeec5da4bbd8772) (w 0x2f0613b874c977f 0x93417582171445 0x2f0e4dd88c09447 0x11b2327c6910c9d)) (q (w 0x9d456446918822 0x246e48d824c9593 0xb925e2c29b1651 0xcba172c6b912c6) (w 0x188c52082dd06fa 0xac0168582978f 0x2f2e1a789d29793 0x2f360a080c702ed))) (q (q (w 0x2ae424084930a09 0x14006810e979f 0x2f4e249848097a3 0x120451982d90bed) (w 0x124c0bc81830b82 0x2ae45e88ba30a0a 0x8e4114800d07f2 0x2f560a38177069a)) (q (w 0x10ba5ebc1d5114d 0x16f422a87dd07c2 0x2f661ab89168fbb 0x26925edc3e11349) (w 0x18b446d4bdd87be 0x18b444b4bdf908e 0x2ad62208ab497c3 0x2f8e03b80810e85)))) (q (q (q (w 0x2f8c3dd80730ea9 0x2f961d5842097c7 0x20825f3c4410bad 0x1cf429e4bd797ae) (w 0x12925f4c43d0e7b 0x7544b34beb81d2 0x1ab25f7c27517db 0x1e72569c43d15a6)) (q (w 0x2fc641c87bb025e 0x211c3e3812f0f4d 0x2fd60748a5097e7 0x21425fbc43d083d) (w 0x17442e9843d04ea 0x3c00486cc97f3 0xa1c0044bfb917a 0xa1c3944bfd851a))) (q (q (w 0x8e41154bff851a 0x3c00487d69803 0x170c0f84c039082 0x9920f8c26704c6) (w 0x3c00481b50366 0x15c51d4c05839a 0x300a603c26704ca 0x7340da4c038026)) (q (w 0x2e3e5c78c069813 0xd22602c0131809 0x3c35b4b8f971e 0x1f0400987c10012) (w 0x3c00987da9817 0x182a606c8570012 0x271a607c5f70f5e 0x104e2ef85e50826)))))) (q (q (q (q (q (w 0xcc2396c72d0c29 0x304610382d505da 0x992571cae30789 0xfea609c20b040e) (w 0x30562848a130136 0x27c611089f10691 0x305e105820704c5 0x306621f84491121)) (q (w 0x179260dc54f0bed 0x170c1e34c1d88c6 0x142450983fa878f 0x308604a8176983f) (w 0x30962988c238206 0x6d423d8c151735 0x14c40a389f9184a 0x79417d4b9b844e))) (q (q (w 0xc941948008982b 0x309e21f853c984b 0x30a63b485ff0ec9 0x2072615c5bb05b1) (w 0x17e442f4c2d8756 0x1c49e8c0e985f 0x104a618c00d002a 0x2a240844c338b7e)) (q (w 0x7a41344c35896a 0x30e60ed8b84986f 0x76c61dc08904c5 0x11941d24c3d851e) (w 0xbc134445f88be 0x30fe32184658052 0x310617c82f51742 0x2ac2621c62b0f89)))) (q (q (q (w 0x3116310862307d2 0x12641ce8ab10c4d 0xd1a623cc450a96 0xb6c1708a5d00ba) (w 0x9a402c822a9893 0x82c10381c11826 0xf6400f80369827 0x10fc055853d0842)) (q (w 0x16442dd85de806f 0x313610585e69897 0x1512627c62f0f89 0x313c3e44c5188c6) (w 0x1ed431987c4989f 0x315623383a498a7 0x15f22b1c5250ac5 0x1b741284c578b32))) (q (q (w 0x1d1e26587468dbb 0x10a621486430855 0x2ca2215c5bd0bc9 0x17042d24c59863a) (w 0x201c4044c5b8b7a 0x202618e8626900f 0x229645284c31785 0x317626184cb0ef9)) (q (w 0x31743c384c5115d 0x2264266877a8f0f 0x17c406682c298bb 0x176c5d740cd85b6) (w 0x22822edc3e70b4a 0x22123c3c78718ba 0xbd25d7c779098a 0x96c1c04c5d85b6))))) (q (q (q (q (w 0xf84548425b8c8a 0x13143c04c5f8966 0xb642fd4c619152 0x3196297864498c7) (w 0xb0a633c05904c9 0x31a617c82f5018a 0x1f12633cc6704d1 0x1ec63d88be31276)) (q (w 0x24ee106820904d1 0x104a3eec39b0fb9 0x4c37f4c6b8b3a 0xc9445a8c25001e) (w 0xf843134c6d8652 0x24a40b64c6f8966 0x31ce1d58a5698e3 0x31d625d86270f0d))) (q (q (w 0x155c16c81dd1809 0x31e6285850298ef 0x283263dc05500d5 0xe8427544d589aa) (w 0xe3c2a64a0d8736 0x153e1c7854e8a9b 0x2c4a5b4c38d16d1 0x1545b24b138936)) (q (w 0x10562ad841480ab 0x238a558c5591561 0x16ec56248e38a52 0x24fe298893e958b) (w 0x2d02505c52f1415 0x14bc5614b418716 0x2c662308b189587 0x2e52075c52d01d5)))) (q (q (q (w 0x4c3944b658a5e 0x2e562968bcc8e53 0x30525ddc5c11775 0x190c1e34bcd820e) (w 0x305626d8c6e878f 0x2aca527c961149d 0x131455e4ab39312 0x2e262e28b88957b)) (q (w 0x2efa590c9f91641 0x26ec6224bbf8b82 0x31be0e08c6a988b 0x16c23a9c39b0ea5) (w 0x2c5ba45b18aa6 0x2e8e2958ba296eb 0x28a5eac52b17a9 0x442050c0a1000a))) (q (q (w 0x1ca2051c10d000e 0x17141e3410d839a 0xf1e29587528223 0x1832394c52f16e9) (w 0x2104601475386ba 0x1ebc30685f69083 0x2b460148ad096eb 0x300e00280070299)) (q (w 0x3012600cc0104c5 0x30143f94c7d9276 0x17942f18559048a 0x225c21f87688fe7) (w 0x1d0421f879c98ff 0x301418983809903 0x1b40e782689907 0x15642ad85de990b))))))) (q (q (q (q (q (q (w 0x225c1d588cc8bbf 0x322601482f8990f 0x2382645c1cd0365 0x1912646c8cd0b0e) (w 0x16c1334c8f8a5a 0x1c4e389858c9923 0x17da649c54d0af5 0xb843104c958aee)) (q (w 0x1d642208886992f 0x171404c86609933 0x188416d82f69937 0x327e15882f4993b) (w 0x3c650c0131765 0xa1c14681cd17fa 0x3c00986f29947 0x160a652c8c10012))) (q (q (w 0xfe45d14ae395c6 0x15342f98508994f 0x17ce06181088a9b 0x14121f6c3ed0085) (w 0xd746024ca98a46 0xa6c62c4cab86be 0x1cbe3978346995b 0x32be1ae81c71372)) (q (w 0xb62658c2b9181d 0x2be2659cb7503c2 0x231265acb2b040a 0x32de46088bd0bfe) (w 0x1bcc09d85ff17f5 0x32dc004800f0026 0x3c00981b8996f 0xd1265cc5570012)))) (q (q (q (w 0xabc0864cbb842e 0x32fe00981b2997b 0x2ca2660c1cd001e 0x9541c04cc3850e) (w 0x1ad2662c35d1372 0xa341c046b58d06 0x109a664c329198f 0x14221e4c3c90712)) (q (w 0x11e45444ccb8a56 0x4b40958654999b 0x33462918508999f 0x1ada669c13d0a09) (w 0xd2266ac0ed1262 0x282266bccbd06ca 0x335c1a64cd9937e 0xd8c157834299af))) (q (q (w 0x33760ec8cd699b7 0x32f266fc08904d5 0x1d0a670c299053e 0x30c1a64ce38326) (w 0xbda673c2f719cb 0x33a615c8af9005e 0xbc0ef8cbd05ed 0x33b616f85f699d7)) (q (w 0x12e44c783df1421 0xac6444a11896a 0xf9c1f286269913 0x135c273810a99df) (w 0xae4157854a99e3 0x336e09c8cda8a97 0x1d0a673c2b719cd 0x79c17a4cf384ee))))) (q (q (q (q (w 0xbe40f08cbc99eb 0x310c3e64cf785ee 0x2d8e5b1880899f3 0x5246034cfb8b3a) (w 0x33fe1d587ba99fb 0x189a545ca8b0c4d 0x1664680c62116c2 0x38c4884d038652)) (q (w 0x266a488c30b0996 0x2ce438f499b8b82 0x14a429583c49673 0x17403089429a0b) (w 0x127c0818bb89a0f 0x3c009876e9773 0x1dfe3bf80090efe 0x8041ec84bd122d))) (q (q (w 0x14f429d8407046a 0x2a4055837706f2 0x19d433386b90dea 0x2437f40a98cf6) (w 0x2ae45a8013001e 0x80618f81d905f1 0x8d600980090369 0xbdc16e8207039a)) (q (w 0x32e45ba43d985f6 0x1f82203c31d0632 0x222c009800f0012 0x2f865f088389a13) (w 0x210642086330155 0x2342424c62f1091 0x2112685c6330c62 0x1c72424cd0b1092)))) (q (q (q (w 0x37c3bd4d0d8b7e 0x38441d477b81d2 0x207a687c7730f6a 0x1dee3bd877101c2) (w 0x253240fc01317f5 0x7544654d1183aa 0x116c2154d13905e 0x284c50885028857)) (q (w 0x238a508c52908f2 0x317a68ac3e107d2 0x15b406281b707f2 0x1e6c66688e30bf2) (w 0x34541d28b410936 0x284c4fc8a111286 0x317e23c85290a06 0x243654980811219))) (q (q (w 0xba2211c0810845 0x1345d54d1581d2 0x22a268bc251049a 0x18bc4544d198c56) (w 0x9d41bb48ad915a 0x346668c88b09a37 0xbd268ec30506e9 0x16645af4d1f863a)) (q (w 0x348e040894c9a43 0x5b2692c52b110d 0x1cc4d84d278102 0x1a943934d2984e6) (w 0x15742ac861e8d4b 0x27fc473885c9a57 0xd14176826491cf 0xe341cc8ab293ff)))))) (q (q (q (q (q (w 0x8944994d2d871e 0xae42fc422586be 0xc1438d8ac89a5f 0x2b2606284b48e37) (w 0x2872698c54f0451 0x76c1344a1d838e 0x34d603987bc9a67 0x228a69bc50d0d91)) (q (w 0x87a69cc89b0c56 0x1434368404d809a 0x134128421f8a22 0x144469b404d849a) (w 0x7ac07a82f89a6f 0x34f651e83a49a77 0x34fe41d86331135 0x26fc2ea86390a75))) (q (q (w 0x350636089530d7e 0x27024f7c47f13dd 0x2a942fd4d438116 0x2144d94aa58576) (w 0x2b8e5e48ae29367 0x1e7a5e4c655043d 0x2040b54d458a2a 0x275604c89d49a8f)) (q (w 0x18825bcc08716f1 0x139c3114d498b22 0x315e0ee8c569a97 0x10ba3cfc12f0f3d) (w 0x353622c85e50ada 0xbaa6a7c28317cd 0x13842314d51839e 0x354e036826889c3)))) (q (q (q (w 0x188a226c44d078d 0x264a6aac609064a 0x34726abc2d705aa 0x356658d86750d72) (w 0x140a6adc4030d8d 0x166c60e4d5d8a46 0x357e2df8644983b 0x1a4647686910859)) (q (w 0x10aa476ca7b0bc5 0x754175442b8546 0x251e040894694f7 0x194a6b0c7230c09) (w 0x1ef26b1c07d00f2 0x24dc1274d658ef6 0x303e60782f69acf 0x178c2f285b71601))) (q (q (w 0x2c062308c548b6f 0x11945d045b78b6e 0x79c5d882f518ce 0x311416d8c4698ab) (w 0x31066338c409ad3 0x18126b5c1cf0acd 0x122630986170912 0x119e2c984670bc9)) (q (w 0x164e16b82dd05e9 0xbe2309c1d918d1 0x35b60b681cf01b6 0xc742c882951531) (w 0x9cc03b824e9adf 0x234c31588e09ae3 0x20c418383749ae7 0xc1c4154d7590c6))))) (q (q (q (q (w 0x23ec26e83750506 0x69a6bbc5390e02 0x31f42094d798a5a 0xd3c1b18d770bbe) (w 0xab263ec2670442 0x26544a046a38d46 0x1abc13481cf18fa 0x29f24cac5390e02)) (q (w 0x1edc4288c7d80ea 0x14e43808929132a 0x35de31a8902932b 0x18526bdc347069e) (w 0x1ae439583750c7e 0x35ec155894112c6 0x250613481cf060e 0x25046bdc62b10b5))) (q (q (w 0x14f43538d149283 0x218c63f87cd060e 0x9a40e789951282 0x4f46b9852b16da) (w 0x130c6b946a782f2 0x1a9e6bc86a71283 0x2fd433a82ab13b5 0x104a4cac30714fa)) (q (w 0x16143e383490442 0xdd430b8283069e 0x29f43db830706f2 0x23ec494890116d6) (w 0x1dda4edc7010df2 0x17941838a7d0b0a 0x3064428881d0f76 0x276c29e8433087e)))) (q (q (q (w 0x1f324edc06d0a56 0x276c4318831132a 0x14ac44a499580da 0x14f46bec43f13b7) (w 0x1f2c53e86750dea 0x4f44ca4d7f905e 0x6ea4cac06d1afe 0xddc17f830304f2)) (q (w 0x9f40544d8186ea 0x36041ab83530cae 0x1ae429d821f1a6e 0x2a653e86750dea) (w 0x218447087cb1afa 0x206c43e88bf0ff2 0x1b44ca84c30982 0x35e40bc849f0d4e))) (q (q (w 0xd4e13989e884fb 0x197c1bb89e1049d 0x10fc29e870111f6 0x9cc039852b103a) (w 0x1eea353c8170f66 0x254c53e853d087e 0x265635c86c10cea 0x214453e843f1229)) (q (w 0x2f8c4ca83530f6e 0x4f435343538a56 0x1cc6bf435386a6 0x2f621a9c3530f96) (w 0x253c22282ff0606 0x1a9e07480a91362 0x23843e5827300e6 0x21f445f87f910c2))))))))) (q (q (q (q (q (q (q (q (w 0x130c26084bd1036 0x127c13e871d06a6 0x2faa13ecd7902f2 0x1bc0388a9d1016) (w 0x21943ef87bb0da2 0x122c288843f088e 0x185429c853d0aa2 0x25bc48089530c2e)) (q (w 0x1af436089950cea 0x1be18383790d72 0x3a421f8075121d 0x14ac03787b710a2) (w 0x225a037c26d16d6 0x26c403a80718a56 0x20c43e6830701d2 0x1be136806f10c6))) (q (q (w 0x35fc405c07513b5 0x1a9a037c06f0f96 0x218447087cb1016 0x206c43e88bf0ff2) (w 0x1bc26184c1097a 0x5e424f827d04da 0x88465e406f9af2 0x8040f2854919ae)) (q (w 0x4a406d82f705f2 0x9f6076816b02da 0xbe410b81cf0495 0xd3c09480db0692) (w 0x24a41bb816b02da 0x1842125c8fb0cbe 0x1a9e2f285850c6a 0x19bc3f2886d0c99)))) (q (q (q (w 0x89c100813319ae 0x36c07380e5008e 0xcd40b5816d04fa 0x1f823f2c13d029e) (w 0x7640f28cd7044e 0x10fc44588671882 0x1f9433a86f50a7a 0x1f96295813d01da)) (q (w 0x14f421986a71831 0x92c38087310a72 0x14ac3f2871d04e6 0x1d466a46a79886) (w 0x99c0f282270fc2 0x1b45f1871d04d2 0x35ec076852b0d4e 0x202e139824a8d4f))) (q (q (w 0x14f43f287010e3a 0x14ac44a843f00ea 0x1a9e35388610f96 0x1f9600581e51881) (w 0x89c09c8cdd18cd 0x23143f2813b10cb 0x14f42958c7e90cf 0x9cc436c24b0e02)) (q (w 0x1f34433871d00e6 0x1a9e07686a710c6 0x3422433c22715e5 0xa2c148822719b6) (w 0x10fc29588910fc2 0x24c407689390a7a 0x1d429587e0932b 0x3b44338cd504fa))))) (q (q (q (q (w 0x2474135427d9262 0x814100822701b6 0xddc60687b70fb6 0x9f41a78363047e) (w 0x265438088fb1252 0x9f6498826d01da 0x9ac06d806d129d 0x335c1a782050402)) (q (w 0x806113813910ce 0xa96152823719ad 0x81457c86291125 0x4f4295888b054a) (w 0x92c380853d087e 0x247638e826d00e6 0xa9410289ab05e9 0x9f448e87c1027a))) (q (q (w 0x1cc43647c18d4e 0x1c7413687c10f9a 0x217a3e0c6a704fa 0x81457c885f8c52) (w 0x215c431813d054a 0x9f6353827d0f82 0x764113813919ad 0x21fc3f28c410de6)) (q (w 0x128431e894e8d4f 0x225421f853b0842 0x92c36f87010a56 0x1a9c38e827300e6) (w 0x128626187cb114a 0x3b449882010de5 0xe9c2c046a784da 0x10fc5f284211196)))) (q (q (q (w 0xa9444a820d040a 0x92c36f813d0a56 0x9b4353871d00e6 0x218447087cb0942) (w 0x3b413e84c3114a 0x12866bc817900de 0x18541ba863f0a71 0x240435c86f50c7f)) (q (w 0x18fa353c6790cea 0x258c4a986b90e56 0x321468a463f8d5a 0x180415647c194fa) (w 0xd3c3508b591206 0xaac05c83470006 0xb9c094804b0042 0x3a453e8a9d1a2a))) (q (q (w 0x1a9c31f852d0e86 0x1d4419a874b060e 0x130c3a787690e8a 0x1f9443280168c03) (w 0x24bc3b247458eba 0x24a40b6862901b6 0x18a43b247e58e02 0xd1a436caf910cb)) (q (w 0x33ac65e801716f6 0x21b41048cd7047a 0x10f43b185e30bca 0x1d743f2853d0866) (w 0x4f4295875517c6 0x1d163a187450e92 0x1d744988201002d 0x21b2100c26d01da)))))) (q (q (q (q (q (w 0x80409e82a5040a 0x1d743a181a70e8a 0x2192100c0ed0e9e 0x8040ba82f70572) (w 0x1da43b384c30c02 0x25cc68a44a18942 0x272433a8ace8e93 0x82c1bc83310d72)) (q (w 0x1d9a3f2c2fd04da 0x1be03786018c02 0x9a411080991811 0x21964da8b0d04ca) (w 0x32e45d98c311179 0xf661ec8b59039a 0xd341a7836504ba 0x219417681e5068e))) (q (q (w 0x2422432c2fd136a 0x88465b8d09087e 0xf62436c265145a 0xd3c1b2825d044e) (w 0xbb40f28347069a 0x4f417e886510da 0x2fec14588d687b3 0xd32432cb0d145a)) (q (w 0xbb40f28255026e 0x185449c85ff10ca 0x1af4360890112a6 0xbf419a826d06f2) (w 0x18d429c42ed87b2 0x1b0448089530c2a 0x1c7413983790d7a 0xbb60d382fd05da)))) (q (q (q (w 0x3014110836513fd 0x3c0d982fa87b3 0x32f40e680130012 0x236c5bb86c08bff) (w 0xf64136828b06f2 0x17921ecc8c505fa 0x161446d8433054a 0x185c49c853d0252)) (q (w 0x19d4480895302d6 0xde435c86bd0d82 0xf6438e827300e6 0xbb446287cd0bfe) (w 0xa960d382fd0986 0xbb6110813d19ad 0x335c1ecc23b02c5 0x19d40b5812910cb))) (q (q (w 0x9cc03983790d72 0x32941b282ed0e3a 0xbf415288c10f96 0xd9443242ed834e) (w 0x3034436c13d10cb 0xbb60d382ed10ae 0x32c421f8cb71211 0x329465c8d090986)) (q (w 0x10fc44a485785fa 0x21fe29c853b0986 0x48408e852d05d9 0x12840378315063e) (w 0x14b443681a685db 0xc54176875d0bfe 0x474090806f063e 0x5541ba406f8942))))) (q (q (q (q (w 0x254c35c8a9d0a72 0xbb635689630cba 0x2072250c6291059 0xc1c5b5486d8a56) (w 0x232e31587a4914b 0x2dac3e0826d16de 0x1e2c261863f0d4e 0x229626188a51506)) (q (w 0xd1c1a6823906d9 0x9b42f288da91af 0x185c1bc85850b9e 0x19d421989010d72) (w 0x173e0b489190cf2 0x29f4253841b0a79 0x1b0433a896f12a6 0x14ac6ba88970d72))) (q (q (w 0x173c0948347069e 0x3a417682e70556 0x20c43d687cd060e 0x35cc452c4c3114a) (w 0x24260378181031a 0x194a48ecd7b10c5 0x5ac07380e5025a 0x14ac40e808102da)) (q (w 0xc3438081bb1252 0x2a0c29c827104de 0x20643c9851516de 0x24be26188230fa2) (w 0x2656326866f0265 0x74c03c89b58172 0x5b40b487990f1a 0x18fc5418d1505ce)))) (q (q (q (w 0x24bc18380e90d4e 0xc1c541492f8986 0x130c49787b30f16 0x2df404089b093c3) (w 0x235c29582c5112e 0x4ac0e982ab0ca6 0x34541738129025a 0xc1c07482ed0b9e)) (q (w 0x20c43fe87ad0f9a 0x130c4f088811186 0x4ac6b141d3866a 0x2df44948a7d153a) (w 0x2a0c29c82ff0e02 0x276a567c51516de 0x180a4edca7d0102 0x1c9c20086410c52))) (q (q (w 0xbfc5be86570d92 0x14ec529826f0606 0x1ce435c86f506ee 0x12f44ed86770cea) (w 0x14541ac8acf0982 0x23843d5882f0f96 0x74c43e88bf0ff2 0x63448e89090e3a)) (q (w 0xd32301c06f0302 0xa2465e87278296 0x214135826703b2 0x1e8c3698909844e) (w 0x2be463386cc8f47 0x1b3404289f095e7 0x2c3646b82b917f6 0xb8416c871f0d99))))))) (q (q (q (q (q (q (w 0xabc1a68347044e 0xd041334b0d961a 0x5ac06d806d05ee 0x33525acc12902d2) (w 0x79c5868b590296 0x24a43148af303b2 0x2dbc29c826d0e02 0x24c407687a30a2a)) (q (w 0x2314484813a8f47 0x24c407684c30f46 0x242606d8a768f47 0x1ae417b834d0cea) (w 0x9b41448377197a 0x214135826703b2 0x1f2c3798359044e 0x1e8c46088e10f56))) (q (q (w 0x1ea23d1c0ed1262 0x29de15c88c18c52 0x24dc1294af391ae 0x36c10b893782da) (w 0xbd417b834d039e 0x1e740408a77161b 0x230253bc71d0a56 0x29dc0a586d319d2)) (q (w 0x29de3d180ed0f16 0x17e43fa88bb139d 0x1f4095846f070a 0x5b40b484a500f2) (w 0x235c1a380db05c2 0xae446849cf85ee 0x2ddc4e787c496ef 0x21e43298b7c939f)))) (q (q (q (w 0xbdc15c87f51176 0x1e403e80db01ca 0x1ada03cc16b02d2 0x1e43e4814b19d2) (w 0x18a431589cf0252 0x1c0437a892912de 0x14e4138826f061a 0x29dc28a8b6f1506)) (q (w 0x130c3d1871d01da 0x9c62378d2e80f3 0xc36122823d0691 0x237c3e4c62f11a9) (w 0x2c3443cc2b90feb 0x1c7429588970102 0x1e8e03c87cd0f46 0x52c09d8ce90fe9))) (q (q (w 0x1e607680790f46 0x35ca3d1c62911b9 0x1e60c6818100f2 0x30ba45dc14b0365) (w 0xb84252862908de 0xbdc46b834701b6 0xae442f49cf90c6 0xbdc48489ce94ef)) (q (w 0x25bc380892914ee 0x145426185390dea 0x242643088630f2e 0x63430180790f6e) (w 0x1f02301c06f0302 0x27843c987910fca 0x1e2c353863f066a 0x18fe17e84c31506))))) (q (q (q (q (w 0x2bb23c8ca8315e5 0x1c0437c88fb1202 0x10e45e449cf85fa 0x14f4295879d00f6) (w 0x39c07289cf0a72 0x1e44094816902d6 0x1e343c5863f062a 0x2a0c35387990f42)) (q (w 0x18fe48e84c305fa 0xaac353c9c911ad 0xbb42e782e70252 0x218c26182fd01d2) (w 0x21e446b42ed8f5a 0x358c4e588128f23 0x9b40ff806d0376 0xde40b5861706a2))) (q (q (w 0x23ec494890106ea 0x230c44087010df2 0x5aa3ccc22d0ffa 0x179403d85850eee) (w 0x1b4446d8655053a 0x14ac44b8439087a 0x14f428785130866 0x39c07287990a72)) (q (w 0x17fc3c881290b9e 0xbb4418831f062a 0x23143fe87ad0f9a 0x18fc44088c310c6) (w 0x201a176c2fd0986 0x20bc4ed87e50f82 0x173e43082fd093e 0x39420180490d8d)))) (q (q (q (w 0x5a40b5815901ce 0x1e8c15c88d70252 0x254c29d85cf062a 0x12f433a89630ce6) (w 0x1ae435d86c10982 0x294c28a83591506 0x218447087ab0f96 0xbb443e88bf0ff2)) (q (w 0x60430182fd023a 0x9a2024c06f031a 0x1cc4a6406f8132 0x100e478816a81cf) (w 0x20aa024c0491a31 0x1b9a2e7c4ef0b3a 0x2ec23881330ce2 0x1d2c21f886c8c07))) (q (q (w 0x1d2c14185ce8c7f 0xe0c1c284a88ce3 0x1b9e0d582ea8707 0xab43734777835e) (w 0x4cc337869f0c9a 0x129c02580bb0046 0x29f454e8beb0706 0xdd441480e905fe)) (q (w 0x1bd447d86af12de 0x4ce19a85390e02 0x19c42e78d4106ed 0x9a438e45cf8c7e) (w 0x9b403681cf0492 0x6bc05c86a28c7f 0x1c7449d80aa8cdf 0x1b8422580730ce3)))))) (q (q (q (q (q (w 0x16c420d84010d8a 0x254c320853b0aa6 0xddc35d86c10e72 0x19bc17581ab0c7e) (w 0x1b419a830305fe 0x26d2225c0230096 0x112c68a82e70356 0x25bc1c184a90046)) (q (w 0x12c30180e912c6 0x178c3b1444b866a 0x10cc05385cd0b56 0xddc29d864104da) (w 0x112c35c86f50e6e 0x17f42e78a7d153a 0x130425e86230c4e 0x18a431581330976))) (q (q (w 0x14ac03f87548267 0x29c17587510cde 0xdd429e863f05fe 0x23ec35786f506ee) (w 0x3a45f586f112de 0x14ac5f1407f8096 0x12ec31386710897 0x1b4025860300fe)) (q (w 0x4cc2868a7d153a 0x18ac4148629066a 0x46c0876080ff 0x34dc4be86e308e2) (w 0x14f4288850d0796 0xe0c29c8beb094e 0x16d2000c8b301d2 0x14ec11985cd0802)))) (q (q (q (w 0x9e43b041338c82 0x9e43bb865684f3 0x188c2fe8133043e 0x425d84c1097a) (w 0xdd40fe82ff1166 0x1ae437a838306ee 0x19d439c86590dd6 0x3a403f86770cf2)) (q (w 0xd9431586291052 0x53c1a3834f06c6 0x16ae2ce85e484f3 0x6314862b0001) (w 0x1d8446784490151 0x1304313859d1166 0x6ac31f80010976 0x1bd4175838306ee))) (q (q (w 0x19d432c86eb0d72 0x1fc074862b0cf2 0x615589bb021a 0x1d842258273129d) (w 0xd941a482210e3a 0x18ac0a780e90002 0x631582791052 0x15427184810a0d)) (q (w 0xb6c15981630c46 0x71c1b180d3056a 0x1d8c2958c1880ff 0x189c2c2859d0ba6) (w 0x14ec29c83710976 0x19644df86f505ce 0x2a633c867b0cea 0x1d4069c52b111d))))) (q (q (q (q (w 0x2a453e42b38ec2 0x29f2054c82901d2 0x1d8441482731ace 0x2a408682210e3a) (w 0x18ec1a482170566 0x1fc000834f0c7a 0xaac4dd849f0c56 0x26461b407f84f2)) (q (w 0x5e40c6807e84f3 0x5e4621813d0092 0x3a45358a9c80ff 0x1ae407486488b63) (w 0xd3c1b2837509de 0x4341d180688b6b 0xd240b1823b00a6 0x26d2034c2ab0b6a))) (q (q (w 0xe0c0108a9d0096 0x258c4b78a7d1a2a 0x6bc35c80e90cea 0xd942da837509de) (w 0x4f40348347069e 0xd221d1c14f066a 0x302c1b2813d07b2 0xc9c19681210746)) (q (w 0x5e4024807f05fa 0x1ad41ad407f831a 0x16146a7899c86b7 0x2f9429e84bb0c4e) (w 0x19d44df89590dea 0x31fc03a8a7d0cf6 0x1da4024852b112e 0x20c40bc87cd031a)))) (q (q (q (w 0xd941a343a380fe 0xcb409080690ffe 0x4f41d182fd064e 0x634024807f0f9a) (w 0xa2c65e406982f2 0x2d645d881d91ad2 0x1cc06d871d05f2 0x4a44dd816b02d2)) (q (w 0x219465e407f8572 0x47c09182f90412 0xc8c4dd86230c42 0x29d443280088243) (w 0xd2402981628247 0x203c225894e8747 0xbe406d82650e3a 0x32f4104820d0b3a))) (q (q (w 0xe8c1a783650676 0x3543138123036e 0x4842a58b610732 0x6340bc82b9055e) (w 0x35619180ed1376 0x189c104800f1811 0xd8c1b2811f01ea 0xd341a382f705ea)) (q (w 0x3b44dd813d01aa 0x35603480490646 0x189a090c1791355 0xd9408f8c0b0412) (w 0xd1c17b82f506c6 0x5e406a813d0242 0x1a602480690646 0x2fa06ac073129d)))))))) (q (q (q (q (q (q (q (w 0x2fe31181270c0e 0x21cc45987ed159d 0x12ec31587a51052 0x20a453d88c68243) (w 0x5a433c86590c56 0x36c01885830247 0x48431180bf0bde 0xe41558cdf0e3a)) (q (w 0x1c741448cfc8747 0xe8c01780bf0242 0xd044dd8129021a 0xe400580c90582) (w 0x2d4406d81228747 0x2df2091c2ab017e 0x1b244f6837705fe 0x18f43d0878d0f26))) (q (q (w 0x14e41e585150a1a 0x1bac35c86f5094e 0x291433c8675070a 0x20a21c2c1691232) (w 0xff4315838501d2 0x1c7409184bb160e 0x26ec09483a3187a 0x32416083410556)) (q (w 0x21d2091c0390016 0xb04091893d0c56 0x18a446841238192 0x48c15a83858c56) (w 0x5c403481a70296 0x145457741238092 0x2bc31584330f4a 0x48409380db0052)))) (q (q (q (w 0x301c01c80d90e3a 0x17e41c781b90c0e 0x5241c281290bf6 0x90c11f814b09f6) (w 0x2432090c34506da 0x223c41488cf01d2 0x88411b871d0b6e 0x18ec5fc87a68747)) (q (w 0x154c09943d986b2 0xf641bb81338c82 0x8342ce8c3f0e3a 0x12f431381270b0a) (w 0xe0c29c84bb0982 0x1bac4df86b90dea 0x19e433d86750e72 0x18ac0748a9d0cee))) (q (q (w 0x26ec1d180091052 0x279a093c62b0072 0x14543d243a38756 0xe3c315812707b3) (w 0x6e42fe860701b2 0x5241c285fb0bf2 0x48402e852b09f6 0x2c941c240d98252)) (q (w 0x12409180d909f6 0x3660b88069034e 0x2a4c25d899d0c4d 0xc405f41218a72) (w 0x17bc2be85830c32 0x12ec58e899c817f 0x233405f86230c42 0x73c66f871d03aa))))) (q (q (q (q (w 0x4a4155834105d6 0xeac0fd40398072 0x48421c8435097a 0x183c57785391526) (w 0x236a05fc8c31102 0x301c2db871d04ea 0xd3c1b68377047e 0x9d438e4123868a)) (q (w 0x1ffc2eb81278442 0xb642af8b51133a 0x26720fdc5850a6e 0x2464253843d0756) (w 0x1ffa0fdc62703f6 0x236c2c08b1903c6 0x129c21e83a7190e 0x12ec30c8b071232))) (q (q (w 0x181c05f812303f6 0xe42fd85f90a8e 0x196407489bb164a 0x26fc33c87090dd6) (w 0x19d437a86b90cf6 0x2c44b8129153a 0x13ec0a4813b0fea 0x364418852b0296)) (q (w 0x5c403481a70092 0xd1409387a68073 0x181c136834f0b6e 0xde41ba838f1972) (w 0x1ae42fd85f914a6 0x2a742d886750556 0x1ec6ad40bf9312 0x5ac0ac853b01ca)))) (q (q (q (w 0x19d4339895302d2 0x12f435c86bb0d82 0x2a0c52980190982 0x1f4c40e851506b2) (w 0x208c3e888190f26 0x13ec0a480bf00f7 0x2fe094852b0296 0x19d435c8a531181)) (q (w 0x52c0a4807b153a 0x1ee09480bf0a56 0x75446d8c4b1199 0x88411e871d04ea) (w 0xdd4136834f068a 0x196435c8d1506f2 0x16c433c86750556 0x1ec41887ff153a))) (q (q (w 0xe417e8327065a 0x1a40d381290092 0xe60b88cf902e2 0x188c23784bb1541) (w 0x2a3a03dc609164a 0x14e426e87010c7e 0x27c438e40bf8976 0x396036808101b3)) (q (w 0x48e33d8371144d 0x12f431185fd0265 0xddc29c84bb0982 0x1bac35c86f50706) (w 0x19dc33c86750e72 0x4ce040888e824f 0x56603689f10e3a 0x4341a4893b15cd)))))) (q (q (q (q (q (w 0x17c4283815906da 0x14ac4dd86230c4e 0x29f405f806d11ae 0x18ac4658359024e) (w 0x3a403d88d70556 0x145446540bf870a 0x1a401c80bf02b3 0x49c0b640bf8092)) (q (w 0x2fe05f8b6a83c7 0x258c35c8a531195 0x7ee15580e905ce 0xbf419388d716d6) (w 0xe40348049017e 0xdc6296878a817f 0x310a1c2c5a10c4d 0x2fc0348d790302))) (q (q (w 0xdc628a8370817f 0x10d6122823f1895 0x13be5fa80e500e1 0x204528812314f9) (w 0xa3c61c412381d2 0x88411387ff0276 0x237c15e81231026 0xd2446a82170c5e)) (q (w 0xa12091c2ab069e 0xbac0908a9303aa 0x19e433a86590dea 0x1a0453e894f0d3a) (w 0x1ff4461822d01ca 0x30e409d412181d2 0x235431788df057a 0x2a2a142c227051e)))) (q (q (q (w 0x236c33a859d0dea 0x1c74040890d14fa 0x1ffc1b68349050a 0x27b418182ff0242) (w 0x3a446b82ab0246 0x1ec3fa40a5814a 0x3a42958897014a 0x130421c8a5680f7)) (q (w 0x2df44a740a58752 0xa14090c71d0102 0x8b43ff836d0692 0x27b418182ff0376) (w 0x230c46b82ab0246 0x16c2091c0e90ffa 0xd1c0dd82ab0606 0x5561a7835502aa))) (q (q (w 0x333a142c2b50fe9 0x11fc0dc8a450032 0x237c5928b8d08de 0x220411388d50c5e) (w 0x188c25d81210ffa 0xa141a6834705c2 0x1b4409182c502aa 0x14ac44b80a50d92)) (q (w 0x220403d850f0a26 0x3a43d687fd1186 0x1ffc15584ee8243 0xbf4193832d11ae) (w 0x20c40b281a70242 0x1240348039017e 0xe429687cc8073 0x47c5874039817e))))) (q (q (q (q (w 0xc8c15c88d705ee 0xb8408f8622817f 0xc8c46b834705ee 0x1ea467486d28243) (w 0x5a428a81268247 0xbdc06d80f50d6e 0x52c091835916ee 0xc8c076812902e2)) (q (w 0x2342091c6290c56 0x18ac3148123017e 0x49e0a5813a8247 0xc8c07682f701ea) (w 0x55609188790246 0x48c0aa80bf0fe9 0xe602480690072 0x1d429d890b14f9))) (q (q (w 0x3946064049887e 0xe601c891c80d3 0x354205fc09904d5 0x9cc06a40e58cb2) (w 0xe601c8d1881ab 0x29f2072c0e50cf1 0x2ec252415580da 0x188c35884bb0c8e)) (q (w 0x328c16282db0622 0x6ac0fb802104d2 0xe0c036804b039e 0x29f454e82eb05ce) (w 0x183c155836f01d2 0x26742c041659376 0xea62618766850b 0x2d2a21cc87f0a72)))) (q (q (q (w 0x2d2a286c7ab1902 0x143428a88e118fe 0xa84635450d8872 0x1d5421e87628afb) (w 0x10fc3af45b59832 0x2c2c2da8591111a 0x173629d85390976 0x1bd417581d507b2)) (q (w 0x29f433c86750cb2 0xaac225882901d2 0x2c2c2ce810c8b9f 0x14e42da84bb1aae) (w 0x59441446498a76 0x1bd449486af12de 0xf6432441658e02 0x173c38e8cc302ca))) (q (q (w 0x183c5e181150c56 0x9dc4ce41658656 0xeb401b858103ae 0x73c0fb88cd074e) (w 0x1bd41758be50842 0x1a3c32c866712b2 0x19e433d86750cc6 0x2fd428785130da2)) (q (w 0x1d402480a514fa 0x1da444b8c7f01d2 0x220446187ad1062 0x454155852b02ca) (w 0x29741d58d08806f 0x16142ce82170ace 0x754585862304a6 0x14e42e685b50976))))))) (q (q (q (q (q (q (w 0x1c2434b86f50a76 0x29f433c867b0cea 0x25fc22588290656 0x16743f941658656) (w 0xa544c98b0b06ba 0x14e421985b50976 0x29f21d6c32b0a76 0x24a41ecc8290566)) (q (w 0x59438e83ad0e02 0x12444b41658c56 0x5960b288310ed2 0xb1411982810cad) (w 0x26743ff8a710bae 0x12ec5858d210b0a 0x1bd45f2853d119a 0x19ec33a89bf12b2))) (q (q (w 0x1d40528a7d0da2 0x31fc287851301d2 0x1eb44188769112e 0x56444088c30ffa) (w 0xdc4bf852b02ca 0xcac0c18199031e 0xf6201bc18319f2 0x31f444b41598c56)) (q (w 0x24a40ac88310ed2 0x33e4295850d0e02 0x60c0cc818f006e 0x32b42ce8cbc806f) (w 0x2ca411b8a3082b3 0x8ce624800e82cb 0x59406d8cf71191 0x1fc140c16d17ca)))) (q (q (q (w 0x1c0437a89290dae 0x10fc03a85150a76 0x18a444987a90eca 0x1fd415c852b1376) (w 0xc6c0cc818f0572 0x1b3203fc039006e 0x824119813b0c52 0x3d45858acd0cfa)) (q (w 0xbdc17a897f023e 0xc6c07689bb00fe 0x301203fc039006e 0x1c7466189b71946) (w 0xa02119c06d00e6 0x298449486d70252 0x10fc03a87010dea 0x1d9445e850d0986))) (q (q (w 0x18a429588dd1126 0x33dc64342818572 0x5b4210816501b6 0x298449486d70252) (w 0x225c63f87010dea 0x8cc261852b0a1a 0xa04462876911c2 0x89c6454233855e)) (q (w 0x1c741a689b7198a 0x5a40368be30252 0x1434380892902da 0xbdc06d897f05ea) (w 0xbdc07a852b0503 0x6640c7807f0466 0xdc18d80ed0306 0xe40c18cf90072))))) (q (q (q (q (w 0x112426188d88073 0x346203fc53b0a72 0x2e4c45840398072 0xf6653e8828875b) (w 0x93c34c862b0cba 0x88438e807304e6 0x16642c0444b842e 0x431d80a88acf)) (q (w 0xacc4dd82ab021a 0x12444940018c56 0x415a882d0a56 0x6285844b0c52) (w 0x4054c62b0ec1 0x1da402480708003 0x142c48e80011062 0x69c0b0815d0692))) (q (q (w 0xc1c48940018072 0x20c447080e90986 0x14ac43f404990c6 0x1c0449483d880e3) (w 0x12431582b300e2 0xe428582ab0002 0x1bfa000c0010c02 0xd2414782271a66)) (q (w 0x1b44f88b9d021a 0xaf4465835903c6 0x3a431589bb056a 0x1c6314862b11a2) (w 0x232c1ac813303c5 0x3a4315852b0a16 0x13d428580710e3a 0x18ac414862b10b6)))) (q (q (q (w 0x1c601c8001031a 0x1ee431807b1061 0x63427a850b00e2 0x1c72038c0390002) (w 0x247419a892f114a 0x1c40248d730267 0xe42858001031a 0xd1a000ccf90556)) (q (w 0x217a024c16102ba 0x1b4328826d09ba 0x14e4380892914fa 0x148403d84a10a16) (w 0x188c25d8497024a 0x13cc0d3850b164a 0x71c1a38a33069e 0x402484f511ae))) (q (q (w 0x1e8a038c0390a5a 0x74c38e407b8266 0x247403d88e1114a 0xd1c51985f900e2) (w 0x13cc27a88d7038e 0xe429680010092 0x71c51985f9189e 0x13cc27a88d7068e)) (q (w 0xe429680010092 0x8f42f1880e8003 0x29c3ae810d0442 0x14ec1bc843304da) (w 0x1ab44b189530d72 0xaac0748bf505ce 0x5840ae834916da 0x14b428581a7123a)))))) (q (q (q (q (q (w 0xcb419382fd0072 0x1a442840718002 0x2dac15581fb17ea 0x20c427787fe80d3) (w 0x63429584f500d2 0xbf401c82ab00e2 0x1a6000832d064e 0x1a402484f511ad)) (q (w 0x1a60008039064e 0x1c7429c80730751 0x1b4356826912a6 0x1c60748bf505ce) (w 0x23ec6198b7306f1 0x14e41a987010e3a 0x1c440b874b1036 0x14b4285849f031a))) (q (q (w 0xaac4e282fd0072 0xcc4108820b1822 0x1c6000806905aa 0x1c40d382ed1ae5) (w 0x1a4000811d0a5a 0x12427a86a680d3 0x1c40348cf880e3 0x601c852d0002)) (q (w 0x216a034c49b0a95 0x1d1431580731016 0x1c743fa85390e02 0x82465e82370442) (w 0x188425d811f05f2 0x183c1918bc30c46 0xadc15c852d0a16 0xd240c6800100d2)))) (q (q (q (w 0x1ee01c815d02c2 0x1bcc092c4c304f9 0x4ce4988867002e 0x92c380852b0871) (w 0x130c3b3807304e6 0x14b413e820083a7 0x21820f1c18d0002 0x142c0f184c303a6)) (q (w 0x5840c681330e3a 0x4ce01c852d0002 0x4cc3b4812511c1 0x4960c680010a5a) (w 0x2492099c2b90f45 0x130c15285391852 0xabc296850b0266 0x47417e8039031a))) (q (q (w 0x1ec15c8125063e 0x4ce6bd8001056e 0x218c3b482a511c1 0x49408e831f0266) (w 0xadc296818d00f6 0x217a03dc001055e 0xae43fa80010246 0x2422092c07b0002)) (q (w 0x69c000813380f2 0x74e092852d00f6 0xbb40f1c7a311c1 0x415c81d3023a) (w 0x494296807b034e 0x13d4090813280f7 0x1ec0248071034e 0x1ee00080390a5a))))) (q (q (w 0x1ec29689ab0001 0x69c09180788243 0x1edc090804900e2 0x14b4000807b0f9a) (w 0x33dc55840018072 0x47c274815905f2 0xc6c31186211376 0x12411989aa8093)) (w 0x5940cc852d00d2 0xc6c01c818f09ea 0x24c001006e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,589327166773852080903287480407),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(27,589326863435570012076504784983),(28,71939351412839133507428439),(36,589327166773829558507104116823),(38,747805852612901954708832616486),(42,111611974123661),(52,1103503417291497651),(55,8781582520977380917383),(63,106394622792065170369339409),(80,927837191354318991),(81,963870386419859607),(82,436896997912944662),(84,9664700432),(85,98967590600810),(91,103375628089503363965288518),(95,8781582520427289559175),(102,134704335896755),(105,14966145102),(106,2398346971400487747601),(108,8781492447334156582958),(114,1292624905967648790),(115,1771099121151404851217),(117,87421443268750),(118,842274297670213779),(134,1026919683100868776),(136,8818512056613516525702),(147,842258352268427388),(155,86322065752122),(157,80273610948732),(170,1288108114348269599),(178,869297544769151130),(179,240186967199489090452912824335),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,14905419600110310195234),(222,873793445264703622),(223,873797843311214726),(230,107214464712872),(235,10847144907794660253702),(241,16644980856),(246,819750800968704134),(247,1035923583082487942),(248,55012618834602977764950150),(270,2170465435547780508135207559380998),(271,123315045737123898500644930),(274,8965986917367544127627),(276,95669055742090),(277,102266125508746),(282,68915929865476964667949194),(301,8191223666821565898919),(312,1099011912292032595),(316,8781690624410935222407),(317,123616834470152191827386402),(320,12455228932927211103078814261611874056741521511275726233067551),(322,616566079173674013383478607974),(340,8855301946026721869968),(342,11289920815357093109778),(351,837769598330101906),(352,1089971177462849682),(353,1089973376486105234),(360,931043344219167655751412547668),(364,1884387),(370,1445686270402904102),(390,130304678666394),(429,2515266397298923014271456770277404),(440,8227950487142316875806),(449,188022327369750),(450,1121515067961442473),(451,194621209395299),(457,14794739153262386675778),(465,108202661326189092844003375),(470,123157584699488),(471,12027736546106405347334),(472,827042477460455760500823244872),(481,1035945575865450695),(482,963883583378350214),(483,71939572733229025648550082),(484,589328980125800619537413562570),(502,1049431082355728518),(509,113263389532298),(513,176473696845838),(515,73449364818067722708861100),(518,614091106047866530116069318856),(521,1085498367650693292),(522,15906611372),(529,12322780866295170981919),(532,936862535504150670),(533,1085495067438227601),(538,1121528813870096557),(550,71939572782771920084508866),(551,8892357580805304344770),(552,8412670175645416308881),(559,8412728724089973784721),(561,8892357587952331268290),(562,1071953480082710663),(563,8892402627246401388689),(568,1522279351851835410),(576,1089988771796639890),(580,931043344219167655751412285492),(590,73752592536779443454320793),(615,8412728726839155589314),(617,8412692696941886718105),(618,8412728729038313152706),(622,3579082729848245289008),(624,616567590700032066023480500418),(630,1117015867454570648),(646,106394622638975222121504855),(676,125903880405126),(677,1103498469489172659),(678,1022439174761242778),(679,16040878255),(682,4316799350066922192914),(689,616563661100750440629039333570),(691,9187550532425552830630),(702,9187564047072390119593),(709,13282160193960348811304),(710,13282196222757367775272),(711,238054401105934),(713,103916131229862),(721,1117024664621465768),(722,1080992019110232232),(723,1085498367650955467),(725,9187564047073396785321),(728,3209985700644520189978),(729,122060556353611),(730,1080977169931051089),(731,5050916750347700426093199841665169),(732,103366643826847),(749,70428415436174596618125454),(751,132507124932784),(758,3579060207452397428761),(761,6715326496793754263686),(767,68915671624575129729958038),(769,34457485285851971472023562),(770,13724936101522781667380),(773,136355885252793),(774,136355885252788),(777,73146875104243433854066857),(799,130845172359183),(803,14351864145614343323654),(805,14499438098204019736582),(806,14647012050793696149510),(807,11031603344631304355874),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,3449143),(813,4169450593402942357552),(814,3514655),(815,3547439),(816,71939277558301695017074823),(820,3449113),(821,3514649),(822,3547417),(823,282270278373146871828672757766),(825,3416349),(826,3383583),(830,9187573042176412975271),(831,3579082725451138416654),(832,14499591230488700059682),(833,14794739135668052885538),(834,14499591248083033849922),(835,3187015),(836,3579064711052628901902),(839,3350823),(840,4868367632043137990955483775762574),(841,91583030719768198914498574),(843,3481903),(845,8781442908839042203787),(850,3055923),(852,1400645325454360590),(855,3547447),(857,3350841),(859,711649014735487006),(865,4169432579004432842800),(867,2028448957264014187361744988487686),(868,14942313105852063088706),(869,1035908187906162790),(871,1080944184179867760),(872,15052993570294320398402),(875,3383631),(877,2951834876848101343246),(878,1508732266602610702),(884,2810177),(885,3449175),(887,3514711),(894,3023201),(895,80273610948714),(899,3383655),(900,3449191),(901,3481959),(905,2434149150677748454006948261855266),(906,2271889873848535090615370251567138),(907,136355885326525),(909,34154552728568326877552662),(910,1425454),(911,1099011914909311159),(915,102816283967627),(916,71939498950755776856178823),(918,4464634536726975152184),(919,6936818042713322913963),(921,8965959893570152513674),(922,842270998531358858),(924,3416445),(925,116011027513491),(926,3579064711052628934670),(931,4464634531228745654297),(932,10588822942266880737311),(937,9150688559029829476539),(951,684627416971264024),(957,963870386016215063),(959,810742502202212376),(963,1117015867252736089),(967,1950089428668399638),(973,133605831188693),(975,7895909072372517560347),(983,133605831123122),(984,747778050271052348067766730782),(988,16175128798),(996,1015923),(999,783706608773414958),(1001,819735405792378934),(1003,837749804301860922),(1005,864771402066083904),(1006,1085489569880154254),(1008,927821796849270862),(1009,1008886590141939808),(1011,15503966415),(1013,9187573055923462799573),(1015,95669055742095),(1019,4169319985712931749905),(1021,1094475876803010707),(1023,98967590600828),(1025,1076465869292830766),(1026,67103315912804819283296390),(1028,1121523865061171383),(1030,828762948696940713),(1031,1080959577744744497),(1032,1080987070167130256),(1037,9150593984536427307062),(1039,8929251051358054056050),(1051,8412728729037776216258),(1056,102266662387880),(1060,1982650),(1063,1040449725382910154),(1067,337594339399731106351790693531286527205393),(1079,1121529912979284173),(1080,3247018815222519644185),(1083,8523395679382683443335),(1085,106115489988665),(1110,16242180192),(1117,7158178965549248299142),(1120,133051376967708),(1131,7084391996402779259034),(1137,133605160050886),(1138,8264925050529462878257),(1139,8855301942176215605295),(1140,12322934001327489499206),(1141,1026942225639678146),(1142,106394364528717360876232796),(1143,11142049619144025038865),(1144,2629919),(1145,15101190319),(1146,9150593972441799458873),(1147,9150666047626010296409),(1148,846779546229465235),(1149,3547457),(1150,157784281120816),(1151,102816283074587),(1152,3449209),(1153,4464634531777360658488),(1154,3383599),(1155,36574175471427284195803161),(1157,2892063),(1158,34155733486838173420216342),(1159,3579064711049407283214),(1160,4464580488031405129753),(1162,157786428866640),(1163,2028448957264014187371642338213922),(1164,3579064711049407315990),(1165,1445681871819456550),(1166,1572928),(1167,1094496770007425226),(1168,1026940026280878283),(1169,4827778053430401524721642693476494),(1171,188580270710872),(1172,3547423),(1173,11142297321521979711530),(1174,103366643630123),(1177,1094478076094898346),(1178,1441214007528063023),(1179,1734183115005848895502),(1180,1585329197751664657),(1181,1071984816164249742),(1182,8965991420966902775942),(1183,968374535870169230),(1184,136345952133207),(1185,133605092835482),(1186,166578092195854),(1187,2914797255920890142746),(1188,1288059732078305294),(1189,1445681871819423758),(1190,1771099121151404851214),(1191,2398346971950243561486),(1192,851266649557827642),(1193,3514721),(1194,2892097),(1195,176478126571600),(1196,3481935),(1197,157786428899408),(1198,8412728724089973891266),(1199,878304192523108507),(1200,14899970243),(1201,3383607),(1202,2398328961401300058134),(1203,2398324453952576495638),(1204,2810167),(1205,2810143),(1206,3247018808625449877526),(1207,3383639),(1208,3088727),(1209,2547999),(1210,1292563332980850710),(1211,1400667868462891030),(1212,188572754444368),(1213,869293696008290350),(1214,14315123807345938333762),(1215,869297544769192109),(1216,133606032556210),(1217,16309330098),(1218,103366643826827),(1219,999901932284985486),(1220,16309330130),(1221,8191142586083341156491),(1222,8191196638075298168971),(1223,122060220686486),(1224,14899863727),(1225,1085473625686343855),(1226,163425615864559321056148537350),(1227,111230030526305587991805976),(1228,2398346971951317434382),(1229,15503990991),(1230,1121524408642306150),(1231,15503966383),(1232,2744607),(1233,4827763193918320733557128191672454),(1234,1035945575462789254),(1235,3247018808625449869326),(1236,120960373612683),(1237,100617327722526),(1238,85769021038653),(1239,130857387450534),(1240,2398328957551734079502),(1241,8781492448984833335435),(1243,8781519474430888452238),(1244,869297544702107818),(1245,16711983288),(1246,1085498366644265136),(1247,3481969),(1248,8523395675534191083655),(1249,1441187618644942865),(1251,15906472108),(1252,102816753819802),(1254,12618009843415447429145),(1256,1116998267818156087),(1257,2398346971951317467150),(1258,71938724056882700748931207),(1259,1008927826727501980),(1260,175934544551992),(1262,1116976274834137143),(1263,999920077649698975),(1265,75264524628591471295561922),(1266,13872496542762075086873),(1268,1441218405574565936),(1269,13577312602189237444625),(1270,2398346976349900914710),(1271,1094496770007195795),(1272,8781492448434943377550),(1273,932341341543014542),(1274,1103514963975757970),(1275,102816283967647),(1276,14899765402),(1277,1693488158186602552),(1278,11806758478171301486648),(1279,589316285113278448538756702378),(1280,9150449786876590481433),(1281,8191327264457946112150),(1282,1013428127551529110),(1283,113812541137055),(1284,13577366650333239574576),(1285,1040449725315760270),(1286,1008925627905581208),(1287,999917328870465671),(1288,1094500068206264470),(1289,122059885224090),(1290,8412670174545636294850),(1291,133604757094517),(1292,8191322758109539254407),(1293,9187505493132019597506),(1294,1116998273120706712),(1295,1026944424931295426),(1296,13872496542762007986201),(1297,6288294749438710112992674367979542),(1298,75264635363109006095352008),(1300,977398780709625990),(1301,69519986937908557633470598),(1302,1094477526070509718),(1303,1094477526070542490),(1304,869297544030929050),(1305,1103487474507022492),(1306,7822338328240803946633),(1307,1121520017039089872),(1308,1094496769738989718),(1309,873790146729861258),(1310,1094498969164882074),(1311,1585320401323089945),(1312,136905573990569),(1313,6715398548333900587023),(1314,3247018815222519644182),(1315,6973675491067398676618),(1316,1288077324264357913),(1317,1094498968359362743),(1318,1071983718934585510),(1319,999920077649854668),(1320,2066283061724846407694),(1321,1441220604597829661),(1322,9187564047074940551344),(1323,3579064714900986707990),(1324,7626978365444732941555844298317849),(1325,8892402627797969510608),(1326,134702725243050),(1327,3579064711049407315982),(1329,1040449725517127830),(1330,8781650092566124912779),(1331,1544765462205054998),(1332,1950157048700657686),(1333,1292563883072307222),(1334,2066283061724846440470),(1335,3247018815222519611406),(1337,3247018808627060531226),(1340,193528878342232),(1342,1288077325875011598),(1343,999920077112828063),(1344,68009973379528992255787142),(1346,8191331737267690741902),(1347,26296534923594534450774047),(1348,999917878962176135),(1350,62870636635062723996123271),(1352,569519521424225367597751271618),(1353,1585329197751697487),(1354,13577312604388260962352),(1355,968389382498336903),(1356,8486331036855090659496),(1357,1585329197751697425),(1358,1288077325875011610),(1359,2515308503280075497729613917339700),(1360,3579082729849721864214),(1361,869295345343209638),(1362,1094498966614499475),(1363,9187550532427432263849),(1364,1121529913046130869),(1365,589329584920792352575284904130),(1366,710650429112027053534472577049),(1367,1121523865061335251),(1368,1080992019110232231),(1369,1117026313418997970),(1370,4169319983513908494353),(1371,999918428583772362),(1372,999914579554689163),(1373,193528878342224),(1374,3579060207452397232153),(1375,11437373169657520209951),(1376,869297544366366874),(1377,1040450275608510671),(1378,1121528814205984976),(1379,1288072926217846801),(1380,8191327264458147258515),(1381,101167352135815),(1382,1121530462130938039),(1384,999917328870269063),(1385,1400681613029474383),(1386,176478126538832),(1387,1085498367919333552),(1388,8892402627796627103889),(1389,1585329197751664719),(1390,4464548965583463874585),(1391,1504313881341321230),(1392,1441220608087564344),(1393,71939609680763667063554191),(1394,113263389532331),(1396,136355885252797),(1397,1585335794821431325),(1399,3579082725447916797974),(1400,1949911),(1402,1949921),(1403,132506654998729),(1404,1094477526137757862),(1405,1026942224498704541),(1406,1121502422705299632),(1407,71939646596776408078729384),(1408,8892357580805304238225),(1409,9187505488733838868674),(1410,589329584920792354225089265858),(1411,9187505488733100589209),(1412,9187568538578664751284),(1413,1121523865061171353),(1414,463045192032744552131226492942),(1415,1121529912375042229),(1416,842273747780214938),(1417,134706416558269),(1418,1121523865061089449),(1419,1085498367919128657),(1420,1085495067303846033),(1421,1288059732078313497),(1423,8117513261617339646090),(1424,8412715211641354518682),(1425,1094478076094898330),(1426,1121529911972421813),(1427,103366643761311),(1429,73450729886136926427529384),(1430,6715326495144419672203),(1431,1044962122311327951),(1432,9039931532844889342146),(1433,9187564044322335940742),(1434,1121530462131069129),(1435,1121530463204868153),(1436,73450582312183786861117594),(1437,71939277558301698439864459),(1438,819750800968704143),(1439,134156727894231),(1440,1026942225639629000),(1441,1121529913046376658),(1442,1121529913046393045),(1443,1094477525197996179),(1444,16175055055),(1445,1585333595798167632),(1446,1040450275608486035),(1447,1040449725315375251),(1448,1121523315305160857),(1449,1949903),(1450,1892559),(1451,4169432588351825117201),(1453,1288077324264349710),(1454,2066283061724846432270),(1455,1121523865061171369),(1457,75264561540083570320007348),(1458,8781618567368733237383),(1459,1657452763560935472),(1460,116009685147786),(1462,1490998),(1463,4612122915974116933661),(1464,9150404751430072582169),(1466,1117026313418735794),(1468,8781650092566124830859),(1471,102816485294234),(1472,1094478076094660755),(1473,133605831155925),(1474,8781442908838572466311),(1475,8892402596458196713614),(1476,69520872399639044158505094),(1477,1094478076094881962),(1478,1121529913046163637),(1479,71938244450550581296488618),(1480,69823878752919380542677186),(1481,1008906933858443360),(1482,116009148244110),(1483,67103352950434546278785162),(1484,4827785482278861670450123736801302),(1485,968376735967305887),(1486,864795044317855900),(1487,864795044317896860),(1488,873796744135131270),(1489,71939498914724234011033742),(1490,8966135548799832473746),(1491,133605831139506),(1492,133605831139509),(1493,16616688737389691836617105506075492358),(1494,8966135551548611543186),(1495,7896134288640320413774),(1497,71938244391981243870298246),(1498,71939609680754869359984774),(1499,67707557569739948162424879),(1500,7932816107608877383704),(1501,1040455773166624934),(1502,69823878766432928203858114),(1503,69823804979453883109982342),(1504,6862837375892594237487),(1505,15369437304),(1506,1085473625619234989),(1507,9187577545776375971992),(1509,6973162020229423120398),(1510,968374537145409671),(1511,599230082293228958457462407307),(1512,963870386017198219),(1513,1089992620221554834),(1514,310373079679722290997981202948173256188046),(1515,8486511180284925698087),(1517,1049465171377447046),(1518,1035947225669755014),(1519,16107651184),(1520,13825949774),(1521,927828394320977935),(1522,12322888959833724805134),(1523,13577312602188029493265),(1524,4169401058206027431950),(1525,12617969311018801094687),(1526,31132238179530654429159446),(1527,34155954726156673856249878),(1528,7600896314770914394139),(1529,8855274911783164182555),(1530,3209985700644520189966),(1531,12322934001327489499150),(1534,8412584591307564245127),(1535,564559297937638673671957897362),(1536,57128607958316401283940490),(1537,837756402579759239),(1538,71939498793112749145948328),(1543,9150679559526484951190),(1545,1071958978312134825),(1546,9187478466036227449016),(1547,833262149740863630),(1549,9003105614084372316335),(1550,5050916750347700484649892280025264),(1551,999914579822854282),(1552,8191142586083341156487),(1553,8191322738864864575623),(1554,9187505475537685807239),(1555,1585320401054588945),(1557,16175194339),(1558,7600878270131204579382),(1562,549710667370013839713662861458),(1564,8781442908838773792903),(1565,6494042137350181625991),(1570,9187577558973266985127),(1571,616567288431679170616388649127),(1573,1121528814205984944),(1574,8892393620597372297385),(1576,596756016009306079611686912194),(1577,12483543070),(1578,71939609536631984769859759),(1579,9187550532427431927977),(1580,9187347846252058771629),(1581,1076488417939357864),(1582,1103483076057931942),(1583,1094502817858248858),(1584,1008889886528970839),(1585,133606099534002),(1586,15973671119),(1587,1071953480082833547),(1588,8929061902373466046630),(1590,1121502422503882858),(1591,1121528814339752105),(1592,238046347968526),(1593,31133418919791602235465750),(1594,8560298174177856389209),(1595,71939461899624601726845095),(1596,122059884806237),(1597,918845935957803149),(1599,927820696397815889),(1601,4827778044664619290737872855204008),(1603,1035941172315086919),(1604,101167351849095),(1606,1117019159747502185),(1607,1949855),(1608,8781564506578871468171),(1609,1090001967278514374),(1610,9003105614086855344295),(1611,1121523863249158325),(1612,8265069165717538734161),(1613,8191291231260732743815),(1614,9187523484988258820246),(1615,1094475876803190950),(1616,39549157744366023161490262293113553030),(1617,71939498851661743459262606),(1619,71939498914719833280069771),(1620,123709823729818),(1621,589328374592853540312551121064),(1622,9187564022332975931565),(1623,7121285486199667310766),(1624,9150679559526753444023),(1625,74962366757984531475931303),(1626,73450729886136926427553966),(1628,124806650757288),(1629,103366643826731),(1630,8412557571359201657000),(1631,564559297457987292910505246854),(1632,8412526040113757872262),(1633,869297544769167533),(1634,58337570707452373950128295),(1635,869298094524981417),(1636,1121502422705234089),(1637,115462614106266),(1638,1094496769738989703),(1639,123615100178952994481725446),(1640,123709152641178),(1641,999920077112828061),(1644,15680295474736128458800),(1648,68915893003520062491336849),(1649,869281600037437456),(1650,842270998262898835),(1651,842274297670353043),(1652,1094477526137757831),(1653,68915671629080378624761991),(1654,1094498966681591986),(1655,136903225057464),(1656,75263934283211826116313222),(1657,5829819707764255350814),(1658,1040432681274720431),(1660,1294366),(1661,616567288468406001388272124073),(1662,71938244446040934288015515),(1663,7600770183740147687454),(1664,1121529363692978356),(1665,9187568546823726858409),(1666,122608969900166),(1667,133605092581515),(1668,927840490828922958),(1669,1982523),(1670,16175194158),(1671,7896044219949998620695),(1672,31131869213123432016953358),(1673,9150620988537844391975),(1674,11437373169657520111647),(1675,3367548648892260790728930442054176270729756678),(1676,1835104),(1677,1441214007528095791),(1678,1441187618913443865),(1679,1121502422369714342),(1680,1121523315305357481),(1681,2914801762269296582678),(1682,123160268374094),(1683,1288072927291629590),(1684,2398328957001978265617),(1685,16711983320),(1686,16644989123),(1687,1099011913835569335),(1688,1076485117055426698),(1689,8781442908838773768327),(1690,7895918079570966880271),(1692,1753174),(1693,1040432681274515591),(1694,601707776203341080061535600794),(1695,14362820694),(1696,11843372707403870634032),(1697,8523395675534191108231),(1698,7895909093815544946774),(1699,1288072927291629594),(1700,1121530463808970936),(1701,1121530462734844057),(1702,4888650043762594331168414360797326),(1705,1071953480082833423),(1706,1121529912375124149),(1707,1085473625216540847),(1708,2398346975798534291481),(1710,123709823795354),(1711,16175055023),(1712,14757953769650516557876),(1714,7896026205551489368087),(1715,1292559484488859662),(1716,616567288431679170616388640935),(1717,1612380482799722566),(1718,10552366373101231136782),(1719,616566985941803192001534238888),(1720,11142189240628413808657),(1721,2031736),(1723,37783396393906147640705080),(1725,12885925952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0433e8b130c45 0xd1c08f80f519f2 0x59402482f705ea 0xc6c29584f501da) (w 0x40c78199006e 0x668c80390a5a 0xde18280e313d9 0x188424b83e909d5)) (q (w 0xa2413340398c46 0x38c38d40498442 0x1e6315878080e3 0x2fa4467407b8f12) (w 0x2dc43b84121911e 0x28043ba412393ba 0x38c3b6412593ba 0x2652099c49f0ef6))) (q (q (w 0x129c05d804b0046 0x25bc524816d094a 0x38438086f51252 0x74e0708d2682b3) (w 0x7ee0e6800f0469 0x19ba100c2fd0b61 0x18bc44942118596 0x1cbc1a24233911e)) (q (w 0x92e45e881e846b 0x9f6139807713a5 0xa063b383070e95 0xbd2152c2751529) (w 0x2400782b38366 0xbb60408b0c85ab 0x12941d585eb1191 0xcc62618611094e)))) (q (q (q (w 0x34e2000c6430001 0x1c02000c0010a52 0xd6446d43538b1e 0x255449a43a98f4e) (w 0x143c36843d99526 0x18bc44d44398a26 0x18b441e444b913e 0x13a631988288943)) (q (w 0x13be0ea86dd17c9 0x13d6316863311a9 0x20f22c7c8f114a5 0x2f42aa45cd89ea) (w 0x20cc319885a8aab 0x213431588448b9f 0x234a000c4f50002 0x14b43dd45eb8c66))) (q (q (w 0x18be2c886268c03 0x19261c783890af5 0x12ec29b8b670c4d 0x198e30487fe8ca3) (w 0x2a62333c63d1aed 0x24d41d44671997a 0x5243f0469d86ea 0x1484283469f8296)) (q (w 0xe341cc838b072e 0xb5608682d48733 0x32f2159c1b70565 0xbaa186c5e3061a) (w 0x152c31146a38d52 0x180629586008d4f 0x1852354c64315c5 0x18ac46746b18c6a))))) (q (q (q (q (w 0x185a35dc8db0d6b 0x15a2362c3070986 0xad41a345698756 0x223c2d688908d9b) (w 0x207418388948da7 0x1b8615582ea8dbb 0x1882371c6090c41 0x63c3d246e78bde)) (q (w 0x1cbe31487c88de7 0x1cbc468862b11bd 0xd341af81fa8e6f 0x17ac4254745868e) (w 0x1d9667987c68bd7 0x197c494825102d6 0x1e3617085f68eef 0x1e46319862b1099))) (q (q (w 0x233a274c4e91029 0x28223c9c8470436 0x4c16a47998e42 0x71c15342d5839a) (w 0x18b446a47a18386 0x1f323d1c791108a 0x2f0442347a99412 0x224413b87548f83)) (q (w 0x1f461f887f68f93 0x20ea3f2c5151525 0x348c35b479f8f3e 0x36c0e7869f0f9e) (w 0xbd45658347130a 0xa8c0d147cf85ee 0x1bd453c47f38702 0x74c21e89148feb)))) (q (q (q (w 0x10f40978a5e8ff3 0x1e0c3bc87730102 0x1e7c6a348078ed6 0xbdc47c87ce8f3f) (w 0x1f3e1c0826d19c2 0x202e3bc84cd1129 0x197c4948d6d04a1 0x20660c9873e902b)) (q (w 0x34fa40fc5291109 0x74c3e648238a52 0x20d40ac482d8f12 0x18b43da87730faa) (w 0x5663808929105a 0x3840c98be302d9 0x24a40ac86010ef2 0x1d9a0acc14f0e02))) (q (q (w 0x1ac463f48338326 0x74c33c89010326 0x10fc67188331032 0x56429c853d05fa) (w 0x14d4000831d1046 0x1ac6316883882b3 0x566295815917c1 0x206629a85290f0d)) (q (w 0x207c294879f0f79 0x14a46a288a28f3f 0x1e7e295879e9047 0x208c29c87011252) (w 0x1ed40e987729067 0x1c04494882d0c5a 0x1de45f88a488f6b 0x1ed4300852b1077)))))) (q (q (q (q (q (w 0x206441987011252 0x1daa41ec5350002 0x20b428a837103a6 0x1eaa423c5350002) (w 0x18b43ca47ab8a2a 0x212e3c888d50a2a 0x217e3ce8515112d 0x20f4425c84b0a71)) (q (w 0x14d4000881902b2 0x1cc0b64159863a 0x35bc16d82d490cb 0x2b3440489bb0536) (w 0x21b629487bc90cf 0x2d6c3bc4879902a 0x2f8c43c87b50c02 0x429587011252))) (q (q (w 0x1d5a300c26d0a6a 0x1ed640f843f0a52 0x18b621f862d0e99 0x14f463f81930d62) (w 0x64c29a80011032 0x219c294889c8d63 0x14f429d86510976 0x9b443c87b50e42)) (q (w 0x73c64f465197c6 0x384318894d1126 0xb5431687791072 0x14f42da8c7f0536) (w 0x14d4000826d1376 0x16142da89968c5b 0x12ec2628c7510ce 0x440a87210c5a)))) (q (q (q (w 0x18b624f826d0a6a 0x1d0c3dd84c5184d 0x1ac4328862d0eda 0x180429a800117c6) (w 0x14ac0ac83810326 0x236c28a87a68c03 0x201c42f87f90c5b 0x18c43c246518a72)) (q (w 0x12ec2628b0f0ee6 0x18c629a80010ca2 0x1eec3e383711525 0x18c43bf46b18f9a) (w 0x127c3288787098a 0x2f7a318c5350002 0x18c4411881f1526 0x20ea318c52b0d62))) (q (q (w 0x314c49488150102 0x14ac13685350002 0x18c438089290f3e 0x18043f981a30532) (w 0x14d400081590702 0x12ec404881882b3 0x16d2300c5350002 0x1ec2318c53d0a56)) (q (w 0x197c1238be3102a 0x18c4380852b0e9b 0xa7c150820d0c02 0x56418c838104da) (w 0x342421f875c82b3 0x180609e8b1105aa 0x14f425d88671031 0x592300c29b0c02))))) (q (q (q (q (w 0x68c30082a7027a 0x59629a82470002 0x217c3e7843d1171 0xa8c0c9853d0a72) (w 0x34ac3e742a38702 0x59415184bb1032 0x56429a82470002 0x131445141658702)) (q (w 0x14ac0b242a38f12 0x190c2ef830c82cb 0x215c3ae85fe854f 0xd1c17782a70536) (w 0x18c43da850d027a 0x14f4219831d0626 0xc363d588e0854f 0x161431a8ad911b5))) (q (q (w 0x240418686170c2a 0x217c21e88470cf2 0x10cc15381931046 0x190c40c853d0a72) (w 0xbf40ac85350002 0x5962958165063a 0x8cc0e980791059 0xae4294844b1356)) (q (w 0x38440f4079868e 0x5ac0b480810ef2 0x1e40948cf90467 0x1c0449485350002) (w 0x1e6295815902ca 0x197c127813d1259 0x440c853d0e02 0x14ac5f185b50a6a)))) (q (q (q (w 0x8340d18af916c6 0x9b414f82a1040a 0x1e40e183190702 0x1e60ac85350002) (w 0x124400680c3163d 0x13ac08580390742 0x2b343108597095a 0xb8417b8a991596)) (q (w 0x217c29c403985ae 0x2c5c3284159975e 0x432188330a7a 0x1f943c141658a6a) (w 0x208c54942a78ed6 0xa8c15384c5113a 0xe664af8398854f 0xe9428a86071181))) (q (q (w 0x10cc23083990a76 0xa8c15385e315ae 0x4321852902b2 0x59425d8acd0a6a) (w 0x14d400081a31376 0x1ac41b888ec82cb 0x59632181650f9a 0x74c3b5812f0ee5)) (q (w 0x1e7c62982331076 0x40b287011252 0x91411f83690a6a 0x26ec01c82d500f2) (w 0x1e429a82470002 0x213428a87948073 0x42c06385f91a16 0x20644198539093e))))))) (q (q (q (q (q (q (w 0x2b2c41e85350002 0xd9c16b82e105ee 0x2064425416580f2 0xda429a8001107a) (w 0xe40b283679082 0x22f201cc52b00f2 0x32e42ae871f0c52 0xd741af82d50ffe)) (q (w 0x92a01cc0790072 0x32e465881658c52 0xc741b3835f0ffe 0xe603c80390626) (w 0x190c125c2a10b55 0x18c4219824a86cf 0x482125c6430a7a 0x13ac1f889bd0f22))) (q (q (w 0x190c29a85290a0e 0x188424c80cd02c2 0xbdc10482051012 0x5b409480db05f2) (w 0xc6429a80010466 0x4860c98be306c2 0x4842be87650e99 0x190c12587011252)) (q (w 0x1e41b083190382 0x2eba090c0390326 0x2564294850715be 0x92e2da85350002) (w 0x5b43b684c510d9 0x36c066824b0cf6 0xbe417a816102b6 0x2b3440482090b3a)))) (q (q (q (w 0x14d400081210976 0x2f8c03c83610632 0x141a066c0390326 0x1bac252846f081a) (w 0x1ed406d816d0cf2 0x56c0c982f917c6 0x179410485950b3e 0xc640e286430542)) (q (w 0x14f421980790072 0x33440c85390a16 0x64c31885350002 0x14d400080cd1032) (w 0x73c19c8252819b 0x5ac06d8d0f05f2 0x1c0432f892902da 0xd8429a8001019a))) (q (q (w 0xc640c98be300f2 0xd8462985290072 0x2d8a066c52b00f2 0x70c102820d15f2) (w 0xd9c31641218632 0x14e429e843d0866 0x211c42f424b82b2 0x20b444b43399046)) (q (w 0x172c2b243679146 0x85c2a38641049a 0xd342fd888d0bfa 0x11bc0e781e1188a) (w 0x3842528af90572 0x1de444288911126 0x340c6b482f886e3 0xbb40b682b901b6))))) (q (q (q (q (w 0xd9c31483710102 0x8cc094857d0672 0x24a44b787070e72 0x1c0437a86f70cbe) (w 0xd3c00086430496 0xdac67c8319038a 0xe40e081c3019a 0x92e29480790a6a)) (q (w 0xa9c040835305f1 0x31d45d782090b3a 0xc6400085290496 0x14d401c80cd19f2) (w 0x36c198424b8a56 0x8242ca82f915f2 0xc643218ad90b0a 0x19e448086eb0c5a))) (q (q (w 0xc3419c84330a1a 0x14e429e843d1046 0x70c066836b02b2 0x14a403c80390382) (w 0x14d4000824b1032 0x227c0e9878482b3 0x18a444782ed0572 0x14a41b383190c56)) (q (w 0x1c0449482330252 0x3341b58cf902b2 0x1e401c81c10386 0x23da01cc5350002) (w 0x14e429d880b087a 0x14ac01c40798a6a 0x33636988968073 0xe648e852d0071)))) (q (q (q (w 0xbd417b81eb0215 0x2f0c08641599532 0x92e0c987a48467 0x269c46d87b9190d) (w 0xa9e44b80810ff2 0xbb65f185b5121d 0x5642bb8aa90025 0xae457c8b2b12fe)) (q (w 0x566322831d1376 0x42c00680c30e65 0xc3615c8ce905ee 0x19145958c2b1961) (w 0x1fe435d43318f72 0x1314153862b111e 0x91c1b780390662 0xce60148a2c854f))) (q (q (w 0x6e421981eb1382 0xd1c09481491232 0xb6465c835f044a 0x13141538caf16ea) (w 0x1e8c0ac82b901c2 0xdbc01c8115093e 0x231a153c737048e 0xc321a9c8430c66)) (q (w 0xc6424f8115048e 0xa9e39b87a3054e 0x2a441d286191631 0xd9e2ae8c15168a) (w 0x183438b83a1149d 0xda41cc81a306ce 0x1574086829b0702 0xac469f8b3f08f2)))))) (q (q (q (q (q (w 0x1ee416c85351532 0x5a4485807886cf 0xda627f81290a16 0x347c1b8c5770bf5) (w 0x11862b586e68897 0x12b6404857111c5 0x143617c85790971 0x186417984af0afd)) (q (w 0x112c2308b3f095a 0xdc417a42f388f2 0xda61b4850886e3 0xbb40c984970a41) (w 0x34f2176c5350976 0xbb447183b90aea 0xda41fb805f149e 0xbcc69683711742))) (q (q (w 0x21dc4c4850d01b6 0x19142e38d3f08f2 0xbb61b78039048e 0x293a225cb831565) (w 0x12b630583a10936 0x454153836705d9 0xbb6123836f0072 0xee402f8ab709e1)) (q (w 0x284425c84b5100a 0xb6415d82ef10ee 0x262425685f50bf2 0xbb418e8d3f08f2) (w 0x4541b780390a6a 0x11e469f42ed854e 0xdac0ad81610a06 0x7040e182a10702)))) (q (q (q (w 0xa9c69f415b8632 0x2f8c0c98bf085df 0x24a40b681690102 0x140c28580790e02) (w 0xda46968ba100be 0x14341b880db05e6 0x91c32285c710ee 0xdbc01c84790632)) (q (w 0xe4176815b05de 0x17e153811506de 0x15c0218299015d 0x300c0d188eb00a2) (w 0x13fc0ae8399029a 0x2852028c4791286 0x202402880798716 0xaec60a8b4518b6))) (q (q (w 0x11e44c48ba7021a 0x13fa028c6451752 0x2e0c3cd88e3084a 0xc74028414d88f2) (w 0x1f9c16c814d1566 0x14629a84790c8a 0xdac1c0829f0345 0x13fa0adc1c10386)) (q (w 0x1e423c894302ba 0x5345598c1502b6 0x262432287e705b2 0x34fc028831908f2) (w 0xdbc01c853500be 0x101a028c2a7022a 0x2a8a02fc313021a 0x101a03cc1c31966))))) (q (q (q (q (w 0xbcc54c414d8626 0x191415c831d02b2 0x22743c38ada82b3 0x19d408386f5110a) (w 0x4a406181690372 0x32e41af8225068e 0x36c0ac833116ea 0x56e15c8caf0a6a)) (q (w 0x32c40aec57705b1 0xae417b8a2d063a 0x2dd43f382d88347 0x19140d1815902b6) (w 0xc320acc2b9195e 0x78416c8a4b08f2 0xae40ac83191546 0xdbc01c824700a2))) (q (q (w 0x1ffa028c2a7022a 0x32745b1415982ca 0x32b4338415b863a 0x1cda153c31d1376) (w 0x10f4487405180a2 0xabc65742ed8102 0xbce2e3864485df 0x16941ce83e91611)) (q (w 0xc7454c82af16c6 0xc640e18cfa8663 0xda612385c686cf 0x32fa1ccc3bb096d) (w 0xee600781cd0012 0xbd454c82050701 0x282c1c58922840b 0x104a203c3bb0b82)))) (q (q (q (w 0x70415084258b2a 0x12d61b382a6895b 0x32c2028c05119f1 0x12bc51444f185b2) (w 0x6643b044af8062 0x15e62c888088a1b 0x15f63d082e115f9 0x16564dd8c4718d1)) (q (w 0x1e022cfc58713d5 0x2d5a2d5c7730c66 0x167c3e545cb84ee 0x146028807a8b3f) (w 0xbbc1b8800f16d1 0xbdc5e1864512fe 0xdc657c81e10572 0x1e8c028831b0e6e))) (q (q (w 0x177e123836f0072 0x82408f880900f1 0xae457c8b2b05ee 0x14418d85df048e) (w 0x1a428145ff8f46 0x47c07c862313ea 0xe0468f82f9067a 0xcc40e18121188e)) (q (w 0x91c4dd84b501da 0x1e8c18d836f0072 0x177c02885ff03c6 0xae403c8b2a80d3) (w 0xbbc2bb8b7481f3 0x78e15c8af90c8a 0x6cc5ba82251971 0x2be46968079195e)))))))) (q (q (q (q (q (q (q (w 0x183c07687370572 0x14418d8d3b048e 0x3e2076c7a300d2 0x3b4034860f048e) (w 0x1cdc3d180510636 0x1a64a2824e80a3 0x3b602780b51329 0x1bfa07ccc611135)) (q (w 0x17a18dc13b0c56 0xc6418e8d2d037a 0x271c2f3405f8a92 0x19f4275839b19de) (w 0x32b468f8cb50b3a 0x414078831d054e 0x30ac0d18b750f5e 0xae432287b905de))) (q (q (w 0xcc60488176854f 0x33321f6c21307d9 0x91c47344b58a52 0x177e0798bb88a93) (w 0x4ca2f3c55918bd 0x16ec233413385c6 0x2fe2e280be85c7 0x23e21e3c397078d)) (q (w 0xabc59c4467818a 0x18062e18c548bff 0x1132314c59d1add 0x14bc2034397872e) (w 0x11362a88712880f 0x3072316c54f18ed 0x16f46a64631873a 0x16de0e485b68c83)))) (q (q (q (w 0x311a328c31d16c5 0x26ec6b446719376 0x18c61ca86308d63 0x16da369c3131989) (w 0xa9c39b429d853a 0xe4123853500a2 0x171a2dbc7a306de 0x33bc15980610852)) (q (w 0x181c275839507be 0x183c33e8371188a 0xd7c1a68af919d2 0xace32282b9068e) (w 0xacc0f182d916e9 0x5cc0b7834706ba 0xae40c182f70ff6 0xd1c0b781a28567))) (q (q (w 0xae4159837d0c8a 0x1e8c2db873702df 0x14d4123836f0072 0x3ec0da403980a2) (w 0x4fc02f42b38202 0x894278834703d6 0xbdc0a6831d06be 0x41439b82b9145a)) (q (w 0xe602887a30072 0x8a2082c23d03f5 0xe4456413f846e 0x12821b8c18b046f) (w 0x22c4123837102de 0x1e8a1cac0390316 0x91c1ca8371054e 0x4f456043718316))))) (q (q (q (q (w 0xf7e01c8d18872b 0x1da2278ccff0f85 0x1a413b85b78152 0x24cc1a382170252) (w 0x1aec4cd835f17c6 0x1e461582d91972 0x1e8c17782b916ea 0x67c67c8645048e)) (q (w 0xdc61b8873707be 0x47c18682a702dd 0x2be417b897f0cfa 0x22c4250831d0572) (w 0xe41b88237048e 0x8de18e830c82df 0x1e8a153c95917c9 0x6740c58737046e))) (q (q (w 0x5be123837102de 0x1d8211bc38d0be9 0x86e10d879304ee 0x3c00981b31a3d) (w 0x4840e682330012 0xc744dd860f06ba 0x8343284013847e 0x11045f241218386)) (q (w 0xdc61c18868861b 0x1e020a6c35f0299 0x18021c1c89b0996 0x18060f385c3135e) (w 0x32c45ba86d315f1 0x191415c871d0a9e 0x22c426188a28dcf 0x5bc37387a28def)))) (q (q (q (w 0xbbc5ba416f8e6e 0x1b9e39b82b905b2 0x2be412f89b916e9 0x1cdc65886450572) (w 0x1cda373c6e705b2 0x1b9c3d147078572 0x2fcc56387628dcf 0x1c4e0c5819f0f8e)) (q (w 0x17a309c1c30c25 0x3fc5ba8cb9044a 0x1e417781e3020e 0x191415c85c30346) (w 0x5bc37387370f46 0x5be18c861280bf 0x295a0d1c80d1531 0x184e1d581e3887a))) (q (q (w 0x1732373c1970e25 0xd12389c71d0072 0x7ea12ac2f504aa 0x32f412a47398442) (w 0x57e0af80ae84ab 0x2dd457c825f14b9 0xae42a78c1b1962 0x28ac516474d9a5a)) (q (w 0x11fc631475d8572 0x18d426e42bb8576 0x281c5d944dd8c6e 0x1c9e11387268ecb) (w 0xd341a382171795 0xd1c15b81b48ed7 0x246c1bb47738692 0x11bc2858aa08eff)))))) (q (q (q (q (q (w 0x1bfa3c1c5090a0a 0x10c23c2c7d70c66 0x23c49f47918b8a 0x1e560308b3a8f27) (w 0x1dcc030800d179d 0x109a3b9c9f9164e 0x14543cb479f889e 0x32c2fd479790c6)) (q (w 0xf8c4d240cb8192 0x2c9c02c893e8f43 0x116c5bc47738ee6 0xfcc50d47a78b7a) (w 0x1ec66588ce88f57 0x9a4135820b0e71 0xcc60a283308e73 0x26e2e2809b0ec9))) (q (q (w 0x1a6e651869b001d 0x12ca3b2c3f709fd 0x169a1c4c38d0712 0x1772206c40d0ab2) (w 0x14122d3c5590ab6 0x1eaa2eec3f70296 0x6e45dd47ab8716 0x1ed61dd8b4d172e)) (q (w 0x174a3b2c765149d 0xfcc26747cf84ea 0x4cc6b2438b8716 0x1f5e5cd834c8267) (w 0x15123f2cbd102ed 0xe245de47e789ee 0x89c5c447f391c6 0x1fee1ee84b28ff3)))) (q (q (q (w 0x35a402c40907f5 0x49440b40c18182 0x201e03a876881af 0x2892405c30b1731) (w 0x15b42fa480d9a56 0x156457f456d8c3e 0x9a22acc557038a 0xa5c1714815852e)) (q (w 0x2066091837885c7 0x1d7e3af81d50e95 0x207e15a82210219 0x1092411cac91869) (w 0xd1a212c5bb0382 0x2e1240fc349103e 0x24f439a482d83d2 0xd3c10b834a9067))) (q (q (w 0x170c0ee85668697 0x20e62e18c568acf 0x6d241dc0df1a4d 0x19a435e483d844e) (w 0x231c48387809083 0x2c8c02e89329087 0x211e4788d1a80bb 0x3fc0da484b82d2)) (q (w 0x1c7207fc2fb179a 0x16745af48578e72 0x8de1c7823690bf 0x4ce3bd81330f65) (w 0x11641e485a70f55 0xf2629184d70b7a 0xb5c119835f057d 0xac411942bf8702))))) (q (q (q (q (w 0x1dee04089a685af 0x12a23d9c46f0951 0x2abc527486792d6 0x31442a283a10bb2) (w 0x148c4b085bd1a56 0x21a650f85448bb3 0x5b23abcd350ead 0xfcc427486d80ea)) (q (w 0x1d4141894e909f 0xc5c62e862290ef 0x21f6043842e90f3 0x189c311859b1661) (w 0x22364d08bf690ff 0x5b2449c5bf170d 0x227e039889d9ace 0x2296002800d0215))) (q (q (w 0x1b1e24680b10d8d 0x210649a88410231 0x13c01281f71755 0x5ac128824f016a) (w 0xb34494865f02da 0x9042dd8a54809f 0x14bc1cc40b5958a 0xe66101844c8483)) (q (w 0x23ec1bc804f06ed 0x4640588168809f 0x10f456a40b181ba 0x10e1f5804281bb) (w 0x122c1698443153d 0x14f429c858909ba 0x24044a986170c2a 0x24d442086bd0d82)))) (q (q (q (w 0x1a22169c275061e 0x1a9415643eb887a 0xf4c16844438c0a 0xd6468d42d18da2) (w 0x122e13b88ee889b 0x34bc2a782df0e71 0x25bc25244dd9496 0x2fc04981b68b13)) (q (w 0xade15b8ce4817f 0x18160a480c7183d 0x160a344c54f0c89 0x58428245838b86) (w 0x2106591836d0d4b 0x1f6a138c5fd04e1 0x7c207ec10301fa 0x7c65ce8b9f0382))) (q (q (w 0x190c036808110ad 0x22b64bb82e690af 0x22e63c4819b0ed1 0x3282232c46502ed) (w 0x7ea45ec00f0012 0x188c16e8a410472 0xcb419381fa917f 0x16442dd8648864f)) (q (w 0x35e09180d69183 0x15ea091c4c50f05 0x21421eecaab07ba 0x384252457b8dba) (w 0x23fc52446dd8996 0x232647d892906ea 0xe02465c319198d 0x95666188cb04aa))))))) (q (q (q (q (q (q (w 0x26dc0ec8c67013d 0x72c1ae82549197 0x116c2de85e284ab 0xd861b0834891a3) (w 0x1f9246cc2dd192d 0x2e3a3f2c2290fde 0x2376110835f050e 0x13aa371c3250dc5)) (q (w 0x16a424548df8002 0x19ec4df86970baa 0x1abc51148e784ee 0xfcc5c848ed8cbe) (w 0x23be228842d085e 0x1c52478c9531535 0xb645c641ff83fe 0x23de65d892a8e2b))) (q (q (w 0x23e60ce818b0265 0x71c615878d0469 0x73c526478d856a 0x14ec380865f04a2) (w 0x142c415882104ee 0x2c84282845508a6 0x21c02b88010e96 0x109c21988250126)) (q (w 0x14ac2e0843100da 0x293423f8a3a88a7 0x20064fc8b210a12 0x2742fc849b08a1) (w 0xe3c0dc81410192 0x156440084f9176a 0x14ac2e084270862 0x29343dc846c813b)))) (q (q (q (w 0x2c045802b106e 0x109c2088431013a 0x22e2e085590a56 0x1a6432e8a7d18a5) (w 0x94c10d87c0813b 0x73c1a6809d04a2 0x1c7469c8455149a 0x2ed44a18b210a9a)) (q (w 0x244043805708a6 0x1564045800500b2 0x1704218806d084e 0x130436840578a56) (w 0x1494322408b897a 0x1ae43958a58813b 0x10ec21b86d08283 0x11ec23c82c08437))) (q (q (w 0x109e262853c8583 0x10de222844712f9 0x269a21dca1f146d 0x11bc43844478996) (w 0x2da416c8a4a88a7 0x11561138af903ce 0x1052236c7170a05 0x9d4126447b848a)) (q (w 0x190c6558c82849b 0x9561898254897b 0xa1c110835f13fd 0x16922a6c6431986) (w 0xf94057455987d2 0x5a23e0c3a5146a 0x4a423783a710ce 0x1e4628284ff0f22))))) (q (q (q (q (w 0x307a201c40306ed 0x1cee00681490e76 0x1a2400c30516b9 0x1dac1a28129042e) (w 0xd3c423816a904b 0x9d43b588250252 0x20964b789cc8ed7 0xba2415c0df0e35)) (q (w 0x270a423c0df060a 0x23fe13980731296 0x241e074886714f9 0x242628289d70a11) (w 0xfb61f685db015d 0x176e26b8d4b0215 0xeb638e80390759 0x16941ce83e90d4d))) (q (q (w 0xabe15782b91a02 0x42a145c28b0219 0x148c353c0010a52 0x1e24643877a921f) (w 0x22c43e682a31146 0x1fdc44b477b8832 0x31ea3fbc8db0ed2 0x8ec114440f881e)) (q (w 0x14b44ef4913815e 0x21741d483769237 0x26fc35c85d30753 0x218a491c67b0cea) (w 0x188a492c8db04ea 0x268421145db8bb6 0x326445544239a4e 0x76416a492d8b6a)))) (q (q (q (w 0x204692425584aa 0x1a9c6738217126e 0x5d438e8cf90072 0x73c565897f04aa) (w 0x1c1c17b80db05ea 0x155c38f816482eb 0x23140e2897f0396 0x59638381750aba)) (q (w 0x15740e4871f02b1 0x59418c83130aae 0x7ec1bd834482b3 0xc64189854d097a) (w 0x5c40288d1882eb 0x56418c83130e8a 0x5d438e81650e0e 0x146383816502b2))) (q (q (w 0x1e8a0acc90b15d5 0x2f8c4a6416580a2 0x9d42d6885a82e3 0x5d62eb85d1124a) (w 0x95619081e115f1 0x24a449a81690f8d 0x138c19742d591f6 0xa7430387eb1a92)) (q (w 0xa760e081c70b76 0xdee0e484e10169 0xe62220c4410841 0x27240fd43d387a6) (w 0x18246a444bd840e 0x38c25344e1862e 0x246a2abc4c50a9b 0x18442045ad8a42)))))) (q (q (q (q (q (w 0x10c4204842e8fd7 0x23944a687be8863 0x5c43dd48419156 0x5c644387c90316) (w 0x2ac23e4c18b19e1 0x35543718d1f07d2 0x148c0b243e98562 0x32d409082ae8dc7)) (q (w 0x48618e8afd040a 0x3302102c3df0e39 0xbd40ec81e50da6 0x814157ccc30e0e) (w 0x14402f831d1376 0x26ec15742058f46 0x1e8c02f82af863a 0x17a1efc2050a46))) (q (q (w 0x812472c2050a46 0x1c1c68f490b95ea 0x1ac42b9815a925f 0x1c1c3d1415b863a) (w 0x170417786708d63 0x1ac417b80db02e2 0xf7c38e85351216 0x73c102819f063a)) (q (w 0x5c63d188e5125e 0x1f2445280c30e69 0x25fc17b867d09ae 0x24bc0b882b919d2) (w 0x239418e819d0316 0x30e3d1820507be 0x5c644b862b111d 0x229606183df8b7a)))) (q (q (q (w 0x2294322853f00a1 0x32b4497831d0cfa 0xbba452c7a30186 0xd9c660835d1326) (w 0x24bc6568ceb114a 0x30c3d1831d1376 0x148c02840c380be 0x30e37180c286cf)) (q (w 0x28ba1efc3df0c89 0x29941a646e38fd6 0xc451647958f2a 0xac19c40338066) (w 0xadc11c84668057 0x1fae26589028673 0x12f4452ccb91301 0x81c15c8a2f0472))) (q (q (w 0xe34525490b85ba 0x119c498c1b50372 0x34c452544679266 0x3415b80c70672) (w 0xbec4858b22927f 0x1d72485c2b905ee 0x242c065854f0aee 0xae4003893f05f6)) (q (w 0xbec0ae8644927f 0x13145b7415d8572 0x1cfc3b48741128b 0x33e239fc7590e9e) (w 0x15243ab873f00e6 0x216c3cc88628e7f 0x1cfc4cc877710ba 0x10cc228895d0a92))))) (q (q (q (q (w 0x13f40a385c70852 0x1ec430e8323096e 0x4a40e7834f06ca 0x292c1c687af1216) (w 0x7ac01580330e3a 0x17dc16f855d0012 0xae417d82f7040e 0x1f1c3d487c4896f)) (q (w 0x1cfc3bb80690e42 0x11444ae83230a92 0x51c21487b10866 0x1ebc094813d09fa) (w 0x17dc2ae8a4b071a 0x85c01580330572 0x12dc2e384791266 0x73c485864503d6))) (q (q (w 0xae417b8a4b05f6 0x30c45d84b78e3a 0x242c322893f07be 0x574525838d05f6) (w 0x171434f415d8572 0xbec485815d03ca 0x33a20aec6450572 0x1ae44ec869f05fa)) (q (w 0x21443dd81690cea 0xae41b288d70252 0x216a17dc0c3038e 0x26c433d885d19b2) (w 0x25143de45c782d2 0x1edc3c587bf0eda 0x26c43e645c78b8e 0x152439f85c710c6)))) (q (q (q (w 0x10a4219845112ba 0xcc015810709fa 0xae43d7812901b6 0x171e16c8a4b071a) (w 0xc8c2e3814b0379 0x292c65882fd071a 0x170438e82d91532 0x36c49f82fb0b8a)) (q (w 0xd9446b81c90382 0x51c06181c70572 0x30c0e3836511ae 0x32540f741bd8572) (w 0xb842c982371836 0x1b8c49841ef8386 0xdb409a8237945e 0xf7c0de893f0186))) (q (q (w 0x19140ae810103de 0x4e41b641358572 0x7bc1ef81bd0186 0x4e60ae82b90c8a) (w 0x1f842e2884b0e39 0x4e43ed86cf0d6e 0x24fc1ef80c30252 0xd3c0ae80db0c8a)) (q (w 0x24fc0618237026a 0x7bc1ef815d037a 0x1b7209cc2b90c8a 0x132c4b7890304e2) (w 0xc841b988950d72 0x1eec3bc888504ea 0x30c44888511a12 0x1294450423785fa))))))))) (q (q (q (q (q (q (q (q (w 0x9c616a89030de2 0x1edc3ba887110a5 0xc844ae878704e2 0x157427e80090852) (w 0x1ebc094846f0bfa 0xb643998a4b0bee 0x30c38e82370b82 0xcc00580050572)) (q (w 0x2667482fd0056 0x17f419087eb1129 0x200c6848779110a 0x2412385c51836) (w 0x3d408382fd05ba 0x4d409c800b19d2 0xae4061834f037a 0x57406d864507be))) (q (q (w 0xce190874c8013 0x306c44582df03f6 0x191415c82210b8a 0x119c674800b1266) (w 0x4d60ae800900ba 0x28741998d3119d9 0x170409e85c68273 0x33a417e810101ea)) (q (w 0x9d447e8a48837b 0x21443dd8779110a 0x8d40e481bd1122 0x40417e81350e3a) (w 0x119c67480f5020e 0x24591805d0252 0xae41ef864502ba 0x51c3eb40098186)))) (q (q (q (w 0x6f61728934826b 0x161404584050ba1 0xbf417f862704f6 0x16fc2f242378976) (w 0xb56261853884e3 0x5da172c70705e9 0x167413842fb812e 0xd96291899e84e3)) (q (w 0x19121b9c5bd0f3d 0xb7c09c8d2f09f6 0x70c1898317062a 0x1cdc499805d1646) (w 0xc4e22a82f685bf 0x1cdc499823505be 0x2c042f042df838e 0x1d841368275119e))) (q (q (w 0x141420a827d0efe 0x243a13ec875116a 0x2e8c447827d0a5a 0x28bc10b87ef00c2) (w 0x79c2b7814b0e3a 0xb6423f81b903de 0x33a417b81cf08ee 0x164c42d871f1a5e)) (q (w 0xd3c1ae82e105ba 0x22d439b81c705be 0x58453f41ef90ea 0xdb423c810b0a5a) (w 0xe0c252427d8e6e 0x25bc68382df9136 0xbf418f83750d72 0x9540f088d315f2))))) (q (q (q (q (w 0x36c11c80ab069e 0x216c39b833f1216 0x14b4353431588de 0x28ca1efcca90a0a) (w 0xb642fb83df02c2 0x7bc39b890b062a 0x18400680050472 0x141a18ac33f0e6a)) (q (w 0x292c16c82550e2e 0x18439b83151a5e 0x8e4055833f0e6a 0x15041ef425583de) (w 0x1e4454867d062b 0x95401c8aa30632 0x2ac002800d00c2 0xcfc11c890b0e6a))) (q (q (w 0x1e638e81ef0e6e 0x36c04080d302b9 0x1ae433a816902d6 0x216a069c73706ea) (w 0x33a417e80d3029a 0x5240a386ff0f8a 0x4a438e834f0296 0x1e639b8079145e)) (q (w 0xbdc15b814b0dfd 0x34e19f873719d2 0x305c131823f0155 0x52437f802b03ca) (w 0x1cdc19f80d30296 0xb7a069c07903de 0x17f44b78d2f08de 0xe0c1ba89030d72)))) (q (q (q (w 0xc7c07f885b11a6 0xbf425e83190642 0x88411384550156 0x34c4858a2f01b6) (w 0x22d439b834f00f2 0x137203cc1ef10ea 0xe0c3e2802b08a6 0x1e0415984671136)) (q (w 0xc7c51680ff11a6 0xc4c05581d90642 0x7bc43a88b50442 0x2c8c094893300ba) (w 0x1e92069c73700f2 0x235435c813d14a6 0x4a442d8a490cea 0x22a207fc78105fa))) (q (q (w 0xe418e805f0a46 0x41c07a889b01fe 0x21d415984670f8a 0x1cdc499805d1646) (w 0x85c4a380c281ff 0x204468888e83df 0x8fe1268253119e 0x24d444788d1119d)) (q (w 0x241434986b90102 0xbf447f8761047e 0x2c8c09481ef10b6 0x73c02e813f042e) (w 0x24cc11e80ff145a 0x1e4069871d046a 0x51c3e240d38e6e 0x1cdc03c8b2301a6)))))) (q (q (q (q (q (w 0x33a423382f681a7 0x1cdc03c805d01a6 0x34e02e846680f3 0x79c15b83390451) (w 0x2da452582d90372 0x13cc32240ff8e6e 0x15dc1708d2f07be 0x8e419f800d1972)) (q (w 0x3fc030873701a6 0x15740fd41ef83c2 0x7840f785f70bfe 0x34c11c833f15f2) (w 0x7be39b8ce905ee 0x1d4c45883150c4d 0x3fc00680d30072 0x1c7439b8ce915f2))) (q (q (w 0xdb40b083de846b 0x8d42ff8239001a 0x17dc3d78b2b0412 0x89c03081ef05b2) (w 0x34c19f8af901fe 0x18ac39b82f719d2 0x52c51741ef80f2 0x2be417b80ff03de)) (q (w 0x218a07fc73719d2 0x19d435c8375029a 0x33e445187891492 0xbf403c862b0e6e) (w 0x3d4080834f01fe 0xadc0948127020e 0x18ac39b8933145e 0xcc699412780f2)))) (q (q (q (w 0xac00282290ffe 0x2bc23481a48067 0x1c74694869d0ed2 0x9b4019823b0442) (w 0xac17e886306f2 0x17a0a6ccf90e6e 0x8a202fc31d06ce 0xc5c136813904d2)) (q (w 0x5341bc81c3038e 0x19d435c805f10c6 0x228c3c4813d1492 0xbf403c862b19f2) (w 0x49c07f82f101b6 0x41c39b802b000a 0x4a4080802701ea 0x82c452873881eb))) (q (q (w 0x156c082410184b2 0x8e40808032820b 0x3d459189c90e6a 0x18ac39b80050056) (w 0x49c07f82f100f2 0xce49f86448057 0x1ae207ac8a503f5 0x9f455c41018b12)) (q (w 0x3ec159852d00c2 0x41e39b80d30472 0x4e623f84790215 0x1c5c39a80610a0d) (w 0x1b409c8d2f09ba 0xdd435c867502da 0x34b4431810719f2 0x714190831f0632))))) (q (q (q (q (w 0xb7419f823901ea 0x49c01580d3069e 0x18ac39b80db05e2 0xae07f82fd00f2) (w 0x57425b85d90ef5 0x13ec30e83230c8a 0x17dc6078ba709f2 0x7ac38e82d91496)) (q (w 0x51c02f81b303ca 0x18ac441814b0292 0x242c51680ff00f2 0x2652015c7370056) (w 0x6c0a887d5106a 0x46c08c83370096 0x19b41ba816d0162 0x129437888fb1252))) (q (q (w 0x268a02fc0e1148a 0x148c000407990fa 0xae01587a281a7 0x25ec146862b0155) (w 0x14ac3d340f5848e 0x41e294891e81ff 0x1e32093c52d14fd 0xe7c31841398b7e)) (q (w 0x5462dd84ac829b 0x20b20aec52b0661 0x170413c41a58b86 0x7be460837a838f) (w 0x1902105c53305f5 0x26a43b242298a4e 0x8ee0068604846b 0x2a4211ec5a714b5)))) (q (q (q (w 0x1924582423f8712 0x9e629787b484ab 0x22f213ec64907b9 0xe3443f41cd839a) (w 0x7fe2a881fe856f 0x1e214ec8c10539 0x50c3b94079800a 0xbee0e287c085e3)) (q (w 0x1e42169c4cd05a5 0x2f542dc43138a56 0x8de29b8236862b 0xbc218ccd2b117d) (w 0x14a43f942f18a5a 0xc8e14688ca863f 0x100a198c4d90969 0xb6219bc07304e6))) (q (q (w 0x11e45d384b90782 0x5a469c80db0a52 0x12d219cc737153a 0x2bac454433f89be) (w 0x1d821b3c4bb09ce 0x9d4141871d034a 0xdee136862f0d76 0x1c741c4c0990625)) (q (w 0x223c1b986bb04ea 0x13e425483a70756 0x1ebc23784fb09fa 0xdec16c88c70bf6) (w 0xcfc69c80e906ce 0xdd417e830711a6 0x1bac35c86f506ee 0x1e0419c86790cea))))))) (q (q (q (q (q (q (w 0x1e9441483591ab2 0x1cdc45a885b11aa 0x2c09e81290056 0x1e8c0a581490636) (w 0xd9e1c4881286b3 0xe9c6438373124a 0x13ec27e84f90952 0xb642fd87af08de)) (q (w 0x1bac462800b0e6e 0x52418d83390cf2 0x3a409487a30296 0xac1ac862b1062) (w 0xa0c016828486f7 0x6942e1876904d2 0xa162af826d03d2 0x1da414e85bb0825))) (q (q (w 0x9d41398925133a 0xdec2af82850e3a 0x52418d802b04da 0x18ac43187a30296) (w 0x2702142c73706b2 0x20444b829d8a56 0x10cc2d4806900da 0x26fc31585d71246)) (q (w 0xf5c05b40698cf6 0x2de2c68391079e 0x2fac04583651161 0x75c17582ad017a) (w 0x248c03484011026 0x18bc35d80b70bae 0xcd439b85e90abe 0x52418d80190252)))) (q (q (q (w 0x1bac32c88810296 0x183c33d89bf0cf2 0x1a8432b82fd01d2 0x1c3c34586830dca) (w 0xddc1aa83510d02 0x230c3d1813d0f5a 0x1ae41bc83030ffa 0x1a631588630cea)) (q (w 0x321c1c488f70e39 0x11bc27e84f90952 0x1cdc16c88cd0bf6 0x19ec34b86790dd6) (w 0x52c0a4831b0672 0x20c407481290f46 0xf2c21c40b78056 0x25b445885391232))) (q (q (w 0x2dc03484bb09ce 0xd541a883030cae 0xa141bb8379069e 0x218c19f8d3901d2) (w 0x1ff409e87ad1102 0x19d437a86b91186 0xd6431588310672 0x52c0a4831b0056)) (q (w 0x1a639b81290f46 0xab425d80b30231 0x1a0c69c86a1096a 0x8c41a881f5050a) (w 0x211c06f82e706f2 0x1a43c483051a3a 0x218c19a87370bd2 0x230c3fe813d0f5a))))) (q (q (q (q (w 0x1ae433c86590cd2 0x18ac41883390cea 0x52418d802b06b2 0x1a609487a30296) (w 0x12d42fc84bb13f5 0x9d40eb40b788f2 0x12a4263856103fe 0xab424480bd17d6)) (q (w 0x1a0435087230d16 0x34542d881f50d06 0xd4405b8d3901d2 0xc1c1bc83750462) (w 0x1bac35c806911c2 0x19e433a89010cb2 0x20c43fe88c30672 0xd6431588630f5a))) (q (q (w 0xcd439b85e90056 0xc6c00c813d0252 0x1a63d1814b0292 0x1bdc265819d0f11) (w 0xeba05bc8e1093e 0x15840eb858b05da 0x1a1c23880bd05d6 0x25f434787110dca)) (q (w 0x121421c86c90726 0x2f61e785390a26 0x1e2405e819d1161 0x184430a82030616) (w 0x25b423785f90bfa 0x17a447080b7094a 0x240403480190e6e 0xdc433a86f50cb2)))) (q (q (q (w 0xc6c19c86790dd6 0x3a4094814b0292 0x1e8c09e87ad093e 0x16cc3fb40b79186) (w 0x189c50d8519033e 0xb642b58c2b1336 0xc6c00581290bf6 0x1914462814b0292)) (q (w 0x1e8c03487370a46 0x25742cc8c86817b 0x355431385450ffe 0x13e45f584a90976) (w 0x25fc05e846f08ee 0x19e437580e90016 0x52c0a4831b0672 0x1cdc46281290f46))) (q (q (w 0x2f62918069016e 0x122c46681ef11b5 0x67c38e876903aa 0xd7c1a282170442) (w 0x2f417e8c251a2a 0x1a5c33c86590e6e 0x52418d83390cf6 0x231409487a30296)) (q (w 0x245a05ec069016e 0x12140fc83d1019e 0x28fc08d81190a26 0xa8c1168557139a) (w 0xdc41958c250f12 0x230c3fe88c5093e 0x1aec25d8ada83eb 0x2d540a88d21112e)))))) (q (q (q (q (q (w 0x17ec59282d91972 0xd9a0fcc7370f46 0x16644668c8703aa 0x12ec6aa86270ffe) (w 0x13f427c8beb0952 0x7d44bf81f908de 0x196433480e91a2a 0x19d437a86790dd6)) (q (w 0x52c0a4831b0672 0x1e8c09e87ad0252 0x22c403480b70e6e 0x112447341f5817a) (w 0x6641c487690e3a 0x217c2cc86bb190e 0xa8c6aa86270ffe 0x13e45f584a90976))) (q (q (w 0x25fc0fc846f09fa 0x2f445881f505fa 0x1a439b88d5016e 0x19e437580e9093e) (w 0xc6c19c86750dea 0x4a43d1814b0292 0x1acc25f8310816f 0xe1c38187050d92)) (q (w 0x34541758565058e 0x223c1c4871d03aa 0x17ec1d584fd09f2 0xe9416c88c707fa) (w 0x168430381f30b32 0x189c31180ab0b0a 0x12a425d83cd1aaa 0xdbc00585e917d6)))) (q (q (q (w 0x1bac1b887090cb2 0x3a409483390cf2 0x183c45988b5093e 0x1f443b040bd8e6e) (w 0x286c28c819f09fe 0x12ec56d88a90a46 0x544690888f0d76 0x2c9416c8cb916aa)) (q (w 0x25fc05e846f0bf6 0xce433a86f50016 0x1e8c0a581490636 0x2dc31588b50252) (w 0x2baa05ec0690e6e 0x67c0f9c8a901f2 0x312c35d848b0ec2 0x41438e81d5118e))) (q (q (w 0xd1410b8221027e 0xcac6128d1506be 0x2f417e83250652 0x19e432c849f00d2) (w 0x19d437a867b0d2e 0x52c0a4831b0672 0x18ac3d288b50252 0x2f63d1813d016e)) (q (w 0x41625285550c29 0x130c0fac19d1151 0x11bc50b8a2083f3 0x127c39b82df0f02) (w 0x7e430a41ff91a6 0x2faa101c8d30bfa 0x80c2fc846f03f2 0x234c074873703fe))))) (q (q (q (q (w 0x7e60fc88d283ff 0x1e040fc8aeb03e9 0x2f446981ff0616 0x1bd405b862b0f4a) (w 0x19e433a89010dd6 0xc6c09e81290672 0x1e8c034814b0292 0xe842958ae4816f)) (q (w 0x1c5c3a985030a0e 0x1bda05ec347069a 0xd3c38b89031aba 0xc1c1a385fd11c2) (w 0x1cdc2fc80bd10c6 0x23840158b6d0f46 0x53c16288d6817b 0x12c01189950cde))) (q (q (w 0x19d454e8a7d0172 0xd3c1ba89ed0d72 0xcd44318307068e 0x6743fe888101d2) (w 0x7d436e878883eb 0x127c5f584a90dee 0xc1c4fe41f581d2 0x1e240fcc19d10c6)) (q (w 0x7fe24f86f70996 0x7d437888fb03f1 0x238424f80bd08de 0x1cdc2f487a3016e) (w 0x19ba0fcc02b16da 0x46c55f82cb0036 0x12c074830b0e8e 0x185401082108037)))) (q (q (q (w 0x860258d15157e 0x1f418d82271025 0xb42101c7a30032 0x80c32986550e4a) (w 0xd343d6812b0a1e 0x8418388631582 0x22c429c853d07fe 0x7fc00d878903f2)) (q (w 0x1cac54e8a7d0096 0x24a433686af0dea 0x7d4378896f11f6 0x238405e846f08fe) (w 0x1e8c19a87370bd2 0xac5b680b7093e 0x6e46187fd1102 0x191c21b81990ed1))) (q (q (w 0x2b043d6812b0a1e 0x8646187fd1102 0x225c05ec3f111d1 0x17143c18c870d76) (w 0x204c32185c30b7e 0x19bc17582490c7e 0x84431837705fe 0x1cdc2f485390a7a)) (q (w 0x12c44080e9066a 0xd1c1a78a9d14fa 0x1e8c0158b6d016e 0x18240c888d683eb) (w 0x7d44588d4b033a 0xac5b680b70f46 0x7d617e87370036 0x1da42e880a70ba5)))))))) (q (q (q (q (q (q (w 0x161435d819f0b5e 0x29e315862710be 0x1da41f9886d112d 0x286c28c819f1952) (w 0x18ac44188c5014e 0x10e41ea8116814f 0x22c451f853d02a6 0x333c32981bb014e)) (q (w 0xd743d687ff0256 0xc24180886312a2 0x1bd40fa8789060a 0x1bb44b789bf12b2) (w 0x22040748335094a 0x18ac00d88c30ffa 0x8e454e8a7d0096 0x2db405b834d068e))) (q (q (w 0x19b417e87a30056 0xff404540a78d5e 0x1ffc2d08ccf074a 0x2b041ae8b0b0f5a) (w 0x230c3fe88c51102 0xd341a382391106 0x45e24f82a30976 0x21b446b818d0ed1)) (q (w 0x171460d88970c12 0xbac124863f1026 0x218c1bb82ff0cde 0xcd42f482a3022e) (w 0x220c44080e9093e 0xd3c54e8a7d0096 0x10242a241bb868e 0x16841d28a1f1952)))) (q (q (q (w 0x189c31186090ffe 0x12ec0dd88b10a46 0x220c46286af014e 0x11dc237862b0036) (w 0xd341a382390e6e 0x1e8c0158b6d016e 0xfcc65440a785fa 0x16641d28a1f190e)) (q (w 0x188c30487ff0b42 0x6ee44188c50c4e 0x24941f983131025 0x16741d28afb190e) (w 0x220c46285a10b32 0x8e43ff88d70c4e 0x188a0fac34d068e 0x218c1bb81f50c12))) (q (q (w 0x12ec0dd88b1022e 0x29c3788beb0952 0x18ac00d80e905fa 0x11bc53e806d153a) (w 0x8e41a7873708ee 0x2db405b834d068e 0x1b42053c7a30056 0x1e241fe84bf0992)) (q (w 0x22c42d0819d074a 0x231425d81170c4e 0x1eb466788831186 0x1ff4440833512a2) (w 0x8e41ae87ff0652 0x45e431834d068e 0x75456d89390105 0x67446686bb1162))))) (q (q (q (q (w 0x14f2041c5990b3a 0x139c45885390042 0x4643c480830c4e 0x345455f866f0592) (w 0x25bc33686af0dea 0x199408b84a50de2 0x1ffc09583290c9a 0x218c4a8835d0f5a)) (q (w 0xcd42f480a706ea 0x6c3fe888101d2 0x2a7453e804b0c56 0xd3c39b847708de) (w 0x2dc1a683470472 0x863d1802b16da 0x20e4ca804b14f9 0x27b435c80b90cea))) (q (q (w 0x35640a780e906ea 0xca43c4886311ae 0x189c3ff82fd064e 0x2314440833511b2) (w 0xd3c25d801b0ffa 0x2dc1a683470472 0x29e3d1802b16da 0x1e8c39a81a50635)) (q (w 0x2e403086a48173 0x45e3d1834d068e 0x6640cf839b09d5 0x45c46b8d2105f6) (w 0xd1c11c88830ffe 0x1414249805300b2 0xd3405c80610a12 0x17045d141178f46)))) (q (q (q (w 0x218c3b58081112e 0x312c35d811706ba 0x18438e850508f6 0x127c05c822700b2) (w 0xd1c00d8883118a 0xac5b680b7069a 0x267c41941178f46 0x45c0ddc007001a)) (q (w 0x2db405b87371106 0x1cda08bc7a30056 0x9a20ddc7a30376 0x18b42b3831b005a) (w 0x1e8c11385c31072 0x9dc0a888da805b 0x1c7406a889f10c6 0x7d610b87ff005a))) (q (q (w 0x225c11381c7037d 0x1aec06a88771026 0x18241ae8d4910c6 0x1da40dd81f505ba) (w 0x220c0748737022e 0xd1c11c834f0036 0xac5b680b7069a 0x21dc44b40d58f46)) (q (w 0x218c3b483bf0d76 0xa3c2b382910636 0x45e3d18227051a 0x124c2e084510f29) (w 0x2042828509112e 0x227c44e80610ed2 0x2314074871d0e6a 0x2dc1a682171106)))))) (q (q (q (q (w 0x9b43d1802b16da 0xed42b340d581aa 0x3564cf80d48377 0x641bb80a70201) (w 0x95c651831b10c6 0x2314074822704b2 0x17ec23f846f069e 0x2e343ff820d04da)) (q (w 0x1cdc00d80d505b2 0x2dc1a683470472 0x6fe3d1802b16da 0x1dfc3b4829f10c5) (w 0x6fc38e81d5113e 0x85c1a780e904da 0xb645c687ff119a 0x8e439b801b01aa))) (q (q (w 0x2db405b834d068e 0x2ba0dfc7a30056 0x1da422884290f42 0x24dc0408073112e) (w 0x754002805300c2 0x127c38e87350fde 0x8e444188c501d2 0x1e8c1a68217068e)) (q (w 0x35416c8a3d119a 0x1cdc0158b6d016e 0x24a401041bf837e 0x26449d402191f6) (w 0x2fac64380a70b8a 0x6401086f10952 0x1ffc0df82270636 0x17ec5c6846f08fe)))) (w 0x235407480d505b2 0xd1c11c87370036 0xac5b680b7069a 0xa78f46)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15034212505),(1,14794586003383372562438),(4,1094496767792570446),(7,1026919682631073931),(9,9187347847351838892209),(11,657604719695413264),(13,1116990572444966943),(16,130874005300982276975484934),(21,1499314),(22,5050891974015571706046631856382098),(25,1094496767792570515),(27,3210026235790281293849),(28,106115153797167),(33,977373488317800582),(36,8781492448434943303822),(38,747805852612901954708832616486),(39,8782530966338704686193726175043598),(40,1008928925031030967),(42,111611974123661),(43,601708682713170795202264613038),(46,1094478076094898315),(47,460540294192295783837110362137),(52,105565062914079),(55,8781582520977380917383),(56,34155364430346315352104985),(60,589326561757607511420547874955),(61,1245208),(63,106394622792065170369339409),(65,389297484450790414671770269821277091020806),(69,123314123386405015691821122),(77,7637740263871517638790),(78,15973753047),(80,927837191354318991),(81,963870386419859607),(82,436896997912944662),(83,999896982133334047),(84,9664700432),(85,98967590600810),(88,86448526675474818955157523),(90,1121528813870252205),(91,801725951662022687),(92,69822033916353282051285130),(94,12323339334091253866566),(95,512565815771121345115649622159),(96,954879131560116373),(97,12953509966),(101,133605830647955),(102,131955220652110),(105,1826969),(107,1116998272919207993),(108,8781492447334156582958),(110,1445717609303179343),(114,1292624905967648790),(115,1771099121151404851217),(117,87421443268750),(118,163425616196627736531044589574),(122,869293696008708268),(124,1008923974476578905),(126,7932964730244871307328),(127,132505043869835),(128,1445703864736694294),(130,511841506800300719987525046715560516452374),(131,133605428486346),(134,1026919683100868776),(136,8818512056613516525702),(139,338959622502052829603261200181815295598614),(144,616566683599667826651366351022),(145,67102836166825372622725142),(146,1116998270905163831),(147,120959836577951),(153,963870386419859479),(154,968376736168665247),(155,86322065752122),(156,1094507216642728117),(157,80273610948732),(159,97318457401482),(160,1020135438933372122259253633049),(166,9187564047074537840816),(168,132506654875817),(170,1288108114348269599),(172,1292601819042349085),(173,5050919226832647649456245804687510),(174,113810125013131),(175,62871116281940435107168392),(178,123160269168823),(179,240186967199489090452912824335),(183,8929093428670369226921),(184,1687630),(186,111230030706454522499825711),(209,8486331036855090684078),(210,1040428282691068039),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,9187518994034223079593),(222,34154552733074675485499430),(230,71939498793112199188775054),(233,10551929466763308425241),(235,10847144907794660253702),(241,34155733468828175105048598),(246,819750800968704134),(247,9187573055923462873261),(248,3894690640248700110209203332825222),(249,106393737231286280783740957),(253,1026919682631098536),(256,6825687150680040792090),(258,15033966775),(261,932332544376094855),(269,123314603015258981840576578),(270,2170465435547780508135207559380998),(271,123315045737123898500644930),(274,8965986917367544127627),(276,72846304049984285953097870),(277,102266125508746),(281,6789212565475876470904),(282,122060556353675),(283,275393038378698599195454542533301889778968575915466786),(285,999912379524505747),(286,1085498367651061968),(287,69521425955105635693084872),(288,1040450275608486038),(293,106112603734044),(294,11142342363015744405542),(298,71939646596776410427867342),(301,8191223666821565898919),(312,9187564030578574876841),(316,69823436044572409723961478),(317,123616834470152191827386402),(318,71939646596776410226499790),(320,9150404794861318774800),(325,72846193157825370428661928),(334,1040445877024571527),(337,963853891463290969),(338,111225344855148633803726895),(339,15680196381248863199246),(340,8855301946026721869968),(343,1121502422638190767),(345,7158160953350030549130),(347,75264524628593670587252920),(349,133606099312787),(351,477900472467280142984973271160),(352,968389930576674995),(353,1089973376486105234),(361,20106885910746344471050343242298236950),(362,1585333595798208599),(363,73449032767664997121982584),(364,1884387),(367,103371053468128013053476886),(369,1085494517279613073),(370,102816686727334),(374,34155733468823774910734358),(375,869297544702107822),(376,73146948904730526164803718),(377,1080990369305968814),(390,100949475365900790123339790),(394,37887338828091099901530005820742557838),(396,1121530462130905259),(397,9799024774),(399,73450766964290252902662348),(401,4827723575302706230532393747480710),(403,9187505471138766872729),(408,1094498418938814599),(411,2398346971400487780369),(412,10552339325116261589018),(415,1121529912307687559),(421,842270997188419627),(425,15436562534),(429,2515266397298923014271456770277404),(432,869297543829495962),(434,15503990959),(436,1080995317645164591),(440,188030850195478),(441,596756015898580572025390678210),(449,963853891262038105),(450,1121515067961442473),(453,8412728726839155613899),(457,14794739153262386675778),(458,106115422896285),(459,8781686130709462900941),(460,297137347494716231541116469282),(465,108202661326189092844003375),(468,11806997176648268120112),(470,1008912431685460142),(471,12027736546106405347334),(472,827042477460455760500823244872),(476,1026919682631073959),(481,1035945575865450695),(482,963883583378350214),(483,8781686124661746294989),(484,9187564042676491460815),(489,297137347494756763937762803746),(492,34155733486838174628380719),(500,75264598469620856327168181),(501,4169401058206027399182),(502,317181384845330884921201120547695771091078),(509,113263389532298),(515,69823878775441777262977166),(518,74962293218733705947341000),(519,111611974221965),(521,1085498367650693292),(529,2914918868504595914774),(530,132506654736553),(531,1585320400987488281),(532,936862535504150670),(533,1085495067438227601),(536,8781650092016235233422),(538,1121528813870096557),(540,123314123386407213708361757),(541,75264044999736405299626178),(544,12322933991431280402446),(545,307044495029234019142147137554),(547,4464503917490280275982),(549,1117026313419038930),(550,11806479219254303776797),(551,8892357580805304344770),(552,8412670175645416308881),(559,8412728724089973784721),(560,75264598465117808737321139),(561,8892357587952331268290),(562,589326560576871754073241665671),(566,9150688564528528466074),(568,1522279351851835410),(573,15906611389),(576,1089988771796639890),(581,11142342353119804121105),(590,73752592536779443454320793),(592,123157785583712),(599,119310837670039),(602,133605160050823),(615,8412728726839155589314),(617,8412692696941886718105),(618,8412728729038313152706),(624,9187573055923462529205),(628,12483739702),(630,1117015867454570648),(631,255041945181199821217651351566),(632,8486430102296889712670),(634,59),(646,106113140604944),(676,1080969473349263407),(677,1103498469489172659),(678,12617969311017995788313),(679,16040878255),(683,12618009843414642122777),(684,1080992019110371496),(689,616563661100750440629039333570),(691,1121523314097250473),(692,13208332681419566997542),(694,75264635376620353927921863),(700,9187564043225643098295),(701,9150512907648506642489),(702,616568195125877223662843969680),(705,1040455772025512102),(711,1292601816894603293),(713,103916131229862),(714,616567288431679147526644490420),(719,7464540800160039567491540285898769),(721,1117024664621465768),(722,1080992019110232232),(723,132507124932816),(725,12483493912),(726,67707668263774571117928604),(728,3209985700644520189978),(730,1080977169931051089),(731,1179664),(732,103366643826847),(741,4169432588351825109009),(742,15033909344),(743,12886425664),(749,616567892340979451651708567686),(750,999920077314154635),(751,968361341193633816),(755,133606300901530),(757,16644522104),(758,3579060207452397428761),(761,6715326496793754263686),(768,1040432681274704047),(769,34457485285851971472023562),(773,136355885252793),(774,136355885252788),(777,34155954870290006558760982),(788,75264524651099022461124785),(805,14499438098204019736582),(807,11031603344631304355874),(808,9187568547373482696884),(809,14942159955973048975366),(811,15089887040847405711394),(812,3449143),(813,4169450593402942357552),(814,3514655),(815,3547439),(816,71939277558301695017074823),(817,9187582064218269352060),(819,4612231005115496538168),(820,3449113),(821,3514649),(822,3547417),(823,282270278373146871828672757766),(824,75264561576132708304060583),(825,3416349),(826,3383583),(830,9187573042176412975271),(831,3579082725451138416654),(834,14499591248083033849922),(836,15235530927),(840,4868367632043137990955483775762574),(843,3481903),(845,589328374592813001318297878667),(849,16624574905800796888285198),(852,69823805015486530030190735),(855,3547447),(856,1499315),(857,3350841),(858,16107151472),(861,1966192),(865,4169432579004432842800),(866,113643491624268673533354039),(867,16617236399593237087901235419493253126),(869,1035908187906162790),(870,1094478076094881946),(871,1080944184179867760),(873,7121285486199667286183),(875,3383631),(877,2951834876848101343246),(878,12618117929806504124441),(880,1396214294466838550),(883,86447051553017398089875535),(884,2810177),(885,3449175),(887,3514711),(889,106113140604956),(891,1008923972597653593),(894,3023201),(895,80273610948714),(899,12550856883),(900,3449191),(901,3481959),(905,1008912431886819502),(906,1121529913314599093),(907,136355885326525),(909,34154552728568326877552662),(910,1425454),(915,102816284008587),(916,71939498950755776856178823),(918,4464634536726975152184),(919,115),(922,842270998531358858),(923,242),(925,999912379524694163),(926,3579064711052628934670),(930,68915893003518413156712602),(932,10588822942266880737311),(937,9150688559029829476539),(942,73450729886136376067539078),(943,8486322008206566809616),(951,684627416971264024),(959,2398346971951317467174),(961,67102836166825372690341910),(962,102264380407942),(963,1117015867252736089),(967,1950089428668399638),(969,7932924206644854997131),(971,864776896872423488),(973,133605831188693),(977,186),(981,9187505493132019622091),(985,1540347076876484630),(988,16175128798),(996,75263934283231067569799302),(999,13577312604388730609711),(1001,819735405792378934),(1006,1085489569880154254),(1009,1008886590141939808),(1010,4503224825360030010990379807228056),(1011,8302034751047991951563),(1015,95669055742095),(1018,226514227175512),(1020,569514986882342018429739950214),(1021,8191327264458147504329),(1023,98967590600828),(1024,2398324455051618361358),(1026,114912791191690),(1027,648586521364127759),(1028,1121523865061171383),(1029,4827785482278861670450123669446678),(1030,9187577558973267247304),(1031,1080959577744744497),(1032,1080987070167130256),(1034,8892402596457726746766),(1036,11807033199947460124720),(1037,9150593984536427307062),(1039,73450656103665879947215002),(1041,549710667370013839715072196760),(1042,15237447501882203758617),(1045,34154552728568326877601817),(1049,73449401720558119835222150),(1051,8412728729037776216258),(1053,10551893424772149927961),(1054,7158178969948368552070),(1056,39881383564149585715570954143646531598),(1057,569498361717041313238466822200),(1060,1982650),(1063,1040449725382910157),(1067,4624941567414210309292962447876111),(1074,1288055334031769617),(1075,1292580927314640918),(1076,68917073752784910748811458),(1078,1288072926217814033),(1079,1121529912979284173),(1084,1121515066753458342),(1085,106115489988665),(1094,10588940058398791647246),(1097,1085463729074946190),(1102,1771099123350428106766),(1103,1771099123350428106769),(1110,26599578080273431238426646),(1116,123703379820560),(1124,1072112597870639041122626953241),(1131,7084391996402779259034),(1132,136904768463029),(1134,8781523983528879317165),(1135,8265145767050157392072),(1137,133605160050886),(1138,16644579511),(1139,86744597003439445391958033),(1140,12322934001327489499206),(1141,1026942225639678146),(1142,1072112596985051201050039861270),(1143,4827785482884210433865972676960398),(1144,1932106369059225617),(1145,15101190319),(1146,9150593972441799458873),(1148,1013427576856035351),(1149,3547457),(1152,3449209),(1154,3383599),(1155,3210102802481504575502),(1156,8265141256302898675866),(1157,1094477526070411414),(1158,34155733486838173420216342),(1160,4464580488031405129753),(1161,515036255499018370953050669192),(1162,157786428866640),(1164,3579064711049407315990),(1165,120960373448863),(1166,1572928),(1168,1026940026280878283),(1170,1080969472007086127),(1171,188580270710872),(1172,3547423),(1173,11142297321521979711530),(1174,1080987069696835665),(1175,1121502422638190758),(1178,1441214007528063023),(1179,1734183115005848895502),(1180,1585329197751664657),(1181,1071984816164249742),(1182,8965991420966902775942),(1183,1094506113641406611),(1184,136345952133207),(1185,133605092835482),(1188,1288059732078305294),(1190,1771099121151404851214),(1191,2398346971950243561486),(1192,851266649557827642),(1193,3514721),(1195,176478126571600),(1196,3481935),(1197,157786428899408),(1198,8412728724089973891266),(1201,3383607),(1202,2398328961401300058134),(1203,2398324453952576495638),(1204,2810167),(1205,2810143),(1206,3247018808625449877526),(1207,3383639),(1208,3088727),(1209,2547999),(1210,1292563332980850710),(1212,188572754444368),(1215,869297544769192109),(1217,16309330098),(1219,999901932284985486),(1221,8191142586083341156491),(1222,8191196638075298168971),(1223,122060220686486),(1224,14899863727),(1225,1085473625686343855),(1226,163425615864559321056148537350),(1228,2398346971951317434382),(1231,15503966383),(1234,1035945575462789254),(1235,3247018808625449869326),(1238,85769021038653),(1240,2398328957551734079502),(1241,8781492448984833335435),(1245,16711983288),(1247,3481969),(1254,12618009843415447429145),(1256,1116998267818156087),(1257,2398346971951317467150),(1258,71938724056882700748931207),(1265,75264524628591471295561922),(1266,13872496542762075086873),(1268,1441218405574565936),(1270,2398346976349900914710),(1271,1094496770007195795),(1272,8781492448434943377550),(1273,932341341543014542),(1275,102816283967647),(1276,14899765402),(1281,8191327264457946112150),(1282,1013428127551529110),(1284,13577366650333239574576),(1286,1008925627905581208),(1287,999917328870465671),(1288,1094500068206264470),(1289,122059885224090),(1292,8191322758109539254407),(1293,9187505493132019597506),(1295,1026944424931295426),(1296,13872496542762007986201),(1300,977398780709625990),(1304,869297544030929050),(1305,1103487474507022492),(1307,1121520017039089872),(1308,1094496769738989718),(1310,1094498969164882074),(1311,1585320401323089945),(1312,136905573990569),(1313,6715398548333900587023),(1315,6973675491067398676618),(1316,1288077324264357913),(1318,1071983718934585510),(1319,999920077649854668),(1320,2066283061724846407694),(1321,1441220604597829661),(1323,3579064714900986707990),(1326,134702725243050),(1329,1040449725517127830),(1331,1544765462205054998),(1332,1950157048700657686),(1333,1292563883072307222),(1334,2066283061724846440470),(1335,3247018815222519611406),(1337,3247018808627060531226),(1342,1288077325875011598),(1344,68009973379528992255787142),(1346,8191331737267690741902),(1347,26296534923594534450774047),(1348,999917878962176135),(1350,62870636635062723996123271),(1353,1585329197751697487),(1355,968389382498336903),(1356,8486331036855090659496),(1358,1288077325875011610),(1362,1094498966614499475),(1363,9187550532427432263849),(1366,710650429112027053534472577049),(1369,1117026313418997970),(1370,4169319983513908494353),(1372,999914579554689163),(1373,193528878342224),(1374,3579060207452397232153),(1375,11437373169657520209951),(1376,869297544366366874),(1377,1040450275608510671),(1382,1121530462130938039),(1384,999917328870269063),(1385,1400681613029474383),(1389,1585329197751664719),(1390,4464548965583463874585),(1392,1441220608087564344),(1396,136355885252797),(1397,1585335794821431325),(1399,3579082725447916797974),(1400,1949911),(1403,132506654998729),(1406,1121502422705299632),(1407,71939646596776408078729384),(1409,9187505488733838868674),(1411,9187505488733100589209),(1418,1121523865061089449),(1421,1288059732078313497),(1424,8412715211641354518682),(1426,1121529911972421813),(1427,103366643761311),(1430,6715326495144419672203),(1431,1044962122311327951),(1433,9187564044322335940742),(1434,1121530462131069129),(1435,1121530463204868153),(1438,819750800968704143),(1439,134156727894231),(1440,1026942225639629000),(1441,1121529913046376658),(1443,1094477525197996179),(1444,16175055055),(1445,1585333595798167632),(1447,1040449725315375251),(1448,1121523315305160857),(1449,1949903),(1450,1892559),(1451,4169432588351825117201),(1454,2066283061724846432270),(1458,8781618567368733237383),(1460,116009685147786),(1462,1490998),(1463,4612122915974116933661),(1466,1117026313418735794),(1471,102816485294234),(1472,1094478076094660755),(1477,1094478076094881962),(1478,1121529913046163637),(1481,1008906933858443360),(1482,116009148244110),(1484,4827785482278861670450123736801302),(1485,968376735967305887),(1486,864795044317855900),(1487,864795044317896860),(1488,873796744135131270),(1489,71939498914724234011033742),(1490,8966135548799832473746),(1491,133605831139506),(1492,133605831139509),(1494,8966135551548611543186),(1499,67707557569739948162424879),(1501,1040455773166624934),(1503,69823804979453883109982342),(1505,15369437304),(1506,1085473625619234989),(1507,9187577545776375971992),(1512,963870386017198219),(1513,1089992620221554834),(1515,8486511180284925698087),(1517,1049465171377447046),(1518,1035947225669755014),(1519,16107651184),(1520,13825949774),(1521,927828394320977935),(1523,13577312602188029493265),(1525,12617969311018801094687),(1526,31132238179530654429159446),(1527,34155954726156673856249878),(1530,3209985700644520189966),(1531,12322934001327489499150),(1534,8412584591307564245127),(1535,564559297937638673671957897362),(1536,57128607958316401283940490),(1538,71939498793112749145948328),(1545,1071958978312134825),(1546,9187478466036227449016),(1549,9003105614084372316335),(1551,999914579822854282),(1552,8191142586083341156487),(1553,8191322738864864575623),(1558,7600878270131204579382),(1562,549710667370013839713662861458),(1564,8781442908838773792903),(1565,6494042137350181625991),(1570,9187577558973266985127),(1574,8892393620597372297385),(1577,12483543070),(1580,9187347846252058771629),(1586,15973671119),(1590,1121502422503882858),(1591,1121528814339752105),(1592,238046347968526),(1593,31133418919791602235465750),(1596,122059884806237),(1599,927820696397815889),(1603,1035941172315086919),(1604,101167351849095),(1606,1117019159747502185),(1607,1949855),(1608,8781564506578871468171),(1609,1090001967278514374),(1612,8265069165717538734161),(1613,8191291231260732743815),(1619,71939498914719833280069771),(1620,123709823729818),(1621,589328374592853540312551121064),(1628,124806650757288),(1633,869297544769167533),(1636,1121502422705234089),(1637,115462614106266),(1640,123709152641178),(1641,999920077112828061),(1653,68915671629080378624761991),(1658,1040432681274720431),(1660,1294366),(1662,71938244446040934288015515),(1664,1121529363692978356),(1666,122608969900166),(1667,133605092581515),(1670,16175194158),(1672,31131869213123432016953358),(1673,9150620988537844391975),(1674,11437373169657520111647),(1675,3367548648892260790728930442054176270729756678),(1676,1835104),(1677,1441214007528095791),(1679,1121502422369714342),(1680,1121523315305357481),(1681,2914801762269296582678),(1683,1288072927291629590),(1684,2398328957001978265617),(1686,16644989123),(1687,1099011913835569335),(1689,8781442908838773768327),(1692,1753174),(1695,14362820694),(1696,11843372707403870634032),(1697,8523395675534191108231),(1701,1121530462734844057),(1705,1071953480082833423),(1707,1085473625216540847),(1710,123709823795354),(1711,16175055023),(1712,14757953769650516557876),(1717,1612380482799722566),(1720,11142189240628413808657),(1721,2031736),(1725,12885925952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ec2b386630631 0x12a45f583a7190e 0xb206ac23901d2 0x2c9416c8cb9022e) (w 0xb63d187370bf6 0x11bc01086f101a9 0x1c00c8735005a 0x23540748737000a)) (q (w 0xd1c11c834f0036 0xac5b680b7069a 0x86053852b0f46 0x1e2433c86eb1399) (w 0x89c38e80011a4e 0x1cdc237847f0636 0x148c45880e90f46 0x141a016c52b112e))) (q (q (w 0x18415186750fea 0x1c7439a80011a4e 0x148c45880e9093e 0x84016852b112e) (w 0x1e8c05b834d014e 0xfaa06ac02b16da 0x189c35d82a310ae 0x28a45268af716a2)) (q (w 0x7742b383a7078a 0xb6465c859901aa 0x8401685fb164a 0x148c29588b1112e) (w 0xd3411c80a70c86 0x2dc24f87a3068e 0x6c462802b16da 0x9cc44f401b8e6e)))) (q (q (q (w 0x253c1a5889c8043 0x7542e088c6805b 0x85c030877f1746 0xd1c1a68735069e) (w 0xb40368081111e 0x2db407480b70f46 0x18ac43a88b50056 0x104a016c2470036)) (q (w 0x16ec46980a78b22 0x7541ba88c7060e 0x20433a89370d72 0x8e407f888f1a4e) (w 0xd3439a834f042e 0x3a405b87a3068e 0x6c315802b16da 0x9d435d826d048e))) (q (q (w 0x6c315885b005a 0x22a42378cd0805b 0x19e43758aeb094a 0xe0a06ac6750dea) (w 0x234c26188a9033a 0x231c06a84bb1a42 0x127c0b6893703aa 0x1044d240d581d2)) (q (w 0x11dc22880af0852 0x223c5d18ccb0b82 0x3c14f80d50102 0x1402c805300c2) (w 0x1e941af835d042e 0x2b041a3834d0e6a 0x127c3d18737005a 0x22d40158b6d016e))))) (q (q (q (q (w 0x91c00d862b10ea 0x5441ae8744801f 0x75435d88c7068e 0x8449b848b10b6) (w 0x1a5c45a80b70f46 0x1d84039816d0cf6 0x3a400d862b001e 0xd32007c02b16da)) (q (w 0x2dc3d1800f042e 0x1c52007c02b16da 0x31bc2098c050b22 0xdd42df830711a6) (w 0x9b414186b90d76 0x1cdc0b6894f0cea 0x2a72010c7a3116a 0x27b435c866f0cea))) (q (q (w 0x234c3d2830714a6 0x17a41628b8d06c6 0x21cc07483350e6e 0x2d4a016c34f0c56) (w 0x1d444780418b8a 0x8e4074834f0042 0x3c38e834d068e 0x1e8c0158b6d016e)) (q (w 0x18ac42d801b0c56 0xc0c0eb40218036 0x194c4f682eb0d1a 0x2a74025812b0cde) (w 0xddc35c867512c6 0x2e400c826d129e 0x17e43d2847f0636 0x17a416282e106c6)))) (q (q (q (w 0x21cc3f680e9066a 0xd341138347069e 0x1e8c0158b6d016e 0x1d8442d800f0e3a) (w 0x157c00d862b0042 0x9ec10f40538e6e 0x1aec0528a9305fe 0x1bd421288a906ea)) (q (w 0x307c33a85230d72 0x11fc0b6894f111e 0x9a405c806d011a 0x14c0fd81dd051e) (w 0x22d407487370b86 0xd3c43988b30fda 0xd3411383470472 0x1e8c0158b6d016e))) (q (q (w 0x1d8442d800f0e3a 0x14e00d862b0042 0xdd41bb82370a75 0x25bc47d89bf0dea) (w 0x12a452b86f10dda 0x223c35d88a90756 0x16fc219845f16ea 0xec699815f0b8a)) (q (w 0x2db40e1828f11ae 0x22cc3f688b50056 0xd1c1a7887310ea 0x22423b846f10b6) (w 0x1cdc2fd847f0636 0xee3d1834d044e 0x234c54e83070b1d 0xb45c687a5025a)))))) (q (q (q (q (q (w 0x6401d80ab06c6 0x231c2fd847f0636 0x843b0805305b2 0x18ac074873710b6) (w 0x89c1a382390036 0xac5b680b7069a 0x86007871d0f46 0x18ac0cf819903e5)) (q (w 0xeac03a8906805b 0x171404c8d328077 0x25bc37a802c80a7 0xeac01d84a90ec2) (w 0x11fc18d8053111e 0xb6446385fb08de 0x89c074849f0e6e 0x22d40fd8ac10f4a))) (q (q (w 0xd7407a801b0c56 0x2dc1a683470472 0x1c743d1802b16da 0x234a016c021001e) (w 0x2bac25d84c31a42 0x19d437a83651152 0x774134806d02da 0x7ec07a802d0b86)) (q (w 0x84560835d0f4a 0x1c741a3834d0472 0x6c31588b5001e 0x2db43d180b701d2) (w 0x14a44cf400f8056 0x6e39b8ba705b2 0x1aec26b82ed1151 0x1ee4306888f01b6)))) (q (q (q (w 0x12ec24c84070972 0x297456884b50782 0x52c0a4813f0636 0x11e42fc89830a52) (w 0x1e8c39b8ba705b2 0x3c69c801b0e3a 0xd3403087348043 0x6c3d187371286)) (q (w 0x1d4c3058380805b 0x1bd457588a909ae 0xce425d84990cea 0x843d2831b096a) (w 0x4a40a5813d0292 0x17e45b687a3005a 0xac0078d3908f2 0x22a2010c8d50e6e))) (q (q (w 0x133c46981250e5a 0xc7c25d84d31606 0x284c281850b0936 0x14a45b6802100d2) (w 0x2e9c16c838f1306 0x34e423c85f90bfa 0x8639b802b001e 0x1ee445882ed0d75)) (q (w 0x1e244f288e109ae 0x36c07b8901112e 0x126425c8679080e 0x12d41e083390976) (w 0x52c0a4831b15a2 0x6c016871d0252 0xb642fe80210c56 0x11e45d389830bf2))))) (q (q (q (q (w 0x1cdc0078d390a52 0x3e0158b6d0f46 0x1cdc5cd8d070e69 0x3c67c8147069a) (w 0x9c10a401b8f46 0x5dc5ca81fb0636 0xb8430c861d0bf6 0x153c130825904be)) (q (w 0x8e429689f91836 0x89c39b89830b72 0x3c67c8147069a 0x4041ba40218f46) (w 0x1e240718863060a 0x1f940108c8e805b 0x16e411c852d0056 0x3c67c8147069a))) (q (q (w 0x3082010c01b0f46 0x89c18d803b81de 0x14e3d181470a5a 0x11fc02987ef1509) (w 0x27e40108b071426 0xd342dc82390a5a 0x1e8c0078cf9028e 0xc62010c7371306)) (q (w 0x840bc81831466 0x51c1a685b90472 0x863d1800f19f2 0xb641d281bb03f5) (w 0x284c5928c1f0936 0x27e448d85fb0bf2 0x1f9411387371306 0x8e4296802b0042)))) (q (q (q (w 0x51c1a6801b0b72 0x1663d1800f19f2 0x2d5a034c2a30059 0x3e44b385ed0ac2) (w 0x1e0442d8761118e 0x1a22046c0690c56 0x33e2052ccf90a5a 0xa0c04640ab991e)) (q (w 0x18ac2da885b0ec2 0x36c46b806902f6 0x16fc35d85c51a32 0x2942c18b8d0156) (w 0x2540bb8b690062 0x89c39b847f0636 0xd3c69c805908de 0xac01087e516da))) (q (q (w 0xd342dc82390a5a 0x3c67c81470036 0x3e463940698f46 0x295a046c88f118e) (w 0x23431582a3190e 0x16fc03481870b6a 0x36c68c80ab0b8a 0x5dc5b480310b06)) (q (w 0x11fc18d80a5012a 0x14b43f28059044e 0xac00d8d390042 0x51c1a685b90472) (w 0x1cdc3d1800f19f2 0x62c0bf88d680b3 0x1f940528b8d00b2 0x8e429687370042))))))) (q (q (q (q (q (q (w 0x33e40a3834d0b72 0xac00d87a3001e 0xb426588e08043 0x1ba416f402d8f12) (w 0x216c46980e306ea 0x494016862b0f02 0x246c38b85f8805b 0x33e43d185b90e6e)) (q (w 0xb202cc021001e 0x2db439a818b00a6 0x16e41a78147069a 0x34e43d1800f19f2) (w 0x11bc010802b0036 0x1a639b805908fe 0x1a411381850fc9 0x16e411c852d0056))) (q (q (w 0x3c67c8147069a 0x1e0a034c01b0f46 0x1fbc030817701b6 0x16e411c852d0e6a) (w 0x3c67c8147069a 0x846b984c30f46 0x1a468c801b1a72 0xd7407a846480d3)) (q (w 0x306c18d802d012a 0x2ba4034822700a6 0x164237847f08ee 0x8e400d8d390042) (w 0x16e44fc834d069e 0x3c67c852d028e 0xac39b87a316da 0x123c0598442801f)))) (q (q (q (w 0x279408c82e70596 0x19b426580e30616 0x25bc39586f10d5e 0x22cc319883e8037) (w 0xae3578abe8043 0x17a016c4c30e59 0x22340b640538996 0x17e1368d5280b3)) (q (w 0xbd2034c5c518c9 0x183c5e182330772 0x1f32046c8e5063a 0x106417940a5900e) (w 0x56c32240ab8186 0x4a417b890b0a46 0x5b40b582e501b6 0x1d4472831d0dce))) (q (q (w 0x1f1c061819f0ec6 0x89468040b38316 0xbbc00b8573011a 0x1064291873b0c8a) (w 0x79c0f581e10186 0x67c472831d05ca 0x25fc04640178f46 0x202424c857d0a96)) (q (w 0xb940f381e10c42 0x2ca05bc8e5063a 0x241432e871917ce 0x5c0e782510d32) (w 0x1c745f180b70b0a 0xc743d182e503ce 0x10640c5819f11ca 0xd7404640178186))))) (q (q (q (q (w 0x2ce4728c5915fa 0x784059826d002d 0x239418e87a305ca 0x23941578120802f) (w 0x1f2205bc0170f46 0x2c5417b853f0066 0x33ac38386710412 0xdfc1af835d0166)) (q (w 0x1e8c1728017016e 0x239418e860f1786 0x19c415d87e2802f 0x239418e81c303be) (w 0x2e4c54c4033802e 0x22c4472831d0066 0xce00b871d0072 0xcc05bcb931a3d))) (q (q (w 0x1c7401c88b111ca 0x2dc4724033802e 0x5c38e80391162 0x2e600b83ac816f) (w 0x348c13680b30941 0xbdc06d80fb0f7e 0x7840f587e30172 0x22c401980b7039e)) (q (w 0xc74061871d0072 0x1882019c01711ca 0x5bc16d88790ab2 0x5944cf831d0b2a) (w 0x24bc68f8033002e 0x300457e40b991ca 0x183c5e18c8917fa 0x2e41f4892f063a)))) (q (q (q (w 0xcc00b8165133e 0xbe4062878511ca 0x239418e8d1f125e 0x239418e8aa48173) (w 0xfa40468cc30f0a 0x7940ec88e5063a 0x5944cf82d90172 0x96a06ac033002e)) (q (w 0x3543388c4505c2 0xcc00b8165133e 0xce472831d0172 0x19c442080db0eb9) (w 0x1c742be803917c6 0x1400b80c30832 0xb9462281cf0066 0x2e6472831d0f46))) (q (q (w 0x330c0ec86d30119 0xc743d182e50172 0xdfc05940b991ca 0x89c38381d90686) (w 0x50c472831d05ca 0x14405c82f30066 0x5c06184190f46 0x5c02880aa8173)) (q (w 0x76414980b28157 0x239418e82e50156 0x41c27540ab8172 0x2bc1f288eb1242) (w 0x19c1f688090086 0x1a6c046860704be 0x31140ec82e10b2a 0x1400b860f1786)))))) (q (q (q (q (q (w 0xcc04280ab0022 0xc74149819915fa 0xdaa021c0b911ca 0x10c2c982630446) (w 0xa4c0428afd0326 0x2ac05c803311ca 0x10e00b80ab0e26 0x5c05b8165133d)) (q (w 0x56c17b40678086 0x30c69180db0c8a 0x1c7402881cf063a 0x174136801703ce) (w 0x19c0f080b30026 0x1e8c01988e50086 0x17400282f080a3 0x19c0f080b30026))) (q (q (w 0x1e8c01988e50086 0x4c02887be8027 0x19c0f3871d0072 0x2392009c0170086) (w 0x61c3b44017855e 0xce04080770f9a 0x324a01cc435014d 0x16ec2bc84e1095e)) (q (w 0x106417b81a30c52 0x234472831d0186 0x10e009829b0542 0x183c14d82a105ad) (w 0x14600988e5063a 0x150c23186071599 0xb0c04682450bc6 0x8143078bc31aae)))) (q (q (q (w 0xa5400b89930b7e 0x5e472831d0026 0x10ec2b1845d056d 0x5c17b87c90216) (w 0xc8c04f8011001a 0x67c0a686010316 0x30c20c85bf052a 0x674009860f1786)) (q (w 0x239418e8c89040a 0x4c14a8042802f 0x14438388488087 0x5c44940438086) (w 0x10c57e82390026 0x16ec01c405191ca 0xdac49f85e48073 0x236432885430f92))) (q (q (w 0x8140cb80131012 0xbd4017804315fa 0x239418e86b105ee 0x176c006822a80bb) (w 0x16fc00b82e104ce 0x167459980b3011a 0x8140c5801300ba 0xbd4017804315fa)) (q (w 0x239418e86b105ee 0x7040288a98802f 0x2bf43588039002e 0x239418e80130086) (w 0x5e303856c8027 0x1c7201cc9751a4d 0xaf42fd40438092 0xb1c337405188fa))))) (q (q (q (q (w 0x326202ec2eb05d2 0x23c2033c41f17ee 0xddc32d86c10c72 0x21b43ac408d8506) (w 0x29e148828a813f 0x9aa055c30713d9 0x171438e40b3817e 0x174c21e80cc816f)) (q (w 0x2f4c28440b98bae 0x171464740bf8a0a 0xbac4b484a88187 0x209c07487c2819b) (w 0x3ee0ed871c81ab 0x35aa080c29104e1 0x30b406a410b8b0a 0x13c425284a317d6))) (q (q (w 0xf2443440d58946 0x20a44f488d2822f 0xaac007412190b6 0x5062658140825b) (w 0x10e20a1cd4106f1 0x52629d853d0982 0x53639b82b5001d 0x10fc03a82a70cf5)) (q (w 0xf54363415190da 0x57e485873682b7 0x596294847915a1 0x2e2a0b7c35d0d99) (w 0x30e449e417786ba 0x3c39b814d0772 0x1264d9804904d2 0x13a004c0090e6d)))) (q (q (q (w 0x244a0cbc27300e6 0x1124046413f827e 0x68e31588b4811b 0x1cda0ddc0290cc1) (w 0x16f45a941bf88f2 0x75e4f9871c838f 0xfe1db803f07dd 0x1cdc00782b90f45)) (q (w 0x1404987f883b7 0x12541fa83728127 0x444dd84b3056e 0x23c38e41df8a5e) (w 0x50e182814283c3 0x2a220e1c1c30551 0x23ec57041e58896 0x7ae01685390e02))) (q (q (w 0x1ca206ec0dd1269 0x2eec5df8b3d005e 0x134423a823e83e7 0x8fa0fac529073a) (w 0x5c25941f98ff6 0x5e2948b03074a 0x20843be8911115d 0xc2c1558b5c83ff)) (q (w 0x2c6c1858a6a8407 0x130c253420581be 0x142c33f42118756 0x856284850307e2) (w 0xfc437a8abb09fd 0x4a40b586db0cea 0x940764215842a 0x26644a7833713a6)))))))) (q (q (q (q (q (q (q (w 0x1c0429d85150c7a 0x960398273032e 0x1532076c5bf1029 0x164413e41978996) (w 0xac405340b5816a 0xbb210fccf50c02 0x1dd442a8223898a 0x20c0b442258f6e)) (q (w 0x8ae68387368107 0x147c28e8b03063d 0x8c65d38736845b 0x8ce3a580751039) (w 0x1fe3b3807f115d 0x229c455858703fd 0x295a0ffc8af17ae 0x210211bc3ab087e))) (q (q (w 0x2f5c3ac80e900e6 0x7f412842399042 0x19e432c81d11a2a 0x1ea0e8c67b0d2e) (w 0x9dc68841fd81be 0x91603988db119a 0x9262de84590859 0x151c128c5fb0e6d)) (q (w 0x135c11f425788de 0x1d4186423f8a4a 0x99e5a3873684b7 0x9c659f82c108d9) (w 0x3a13ecb810e6d 0x24f439b42838676 0x34003800f050b 0x9542cb88de800f)))) (q (q (q (w 0x403d428b8c86 0x1ab437789cd051b 0xa2c31182fd157e 0xaac2fa846f08ee) (w 0x14b467c85231a32 0x14ac5b685291a72 0xa2e00787a30572 0xafa112c22510a1)) (q (w 0x172c11287550532 0x1ec262882b05da 0x457f85850c36 0xaac30786430e3a) (w 0x2db467c80e91a32 0x1e8c0a6800f021a 0x39453e42258aba 0x396074806d0d52))) (q (q (w 0x27c40f4814b0635 0x7a6110864304d6 0x2d435d822501ca 0xaac3218aa7021a) (w 0x148c2948d39057a 0x14ac5b6852d19f2 0x3c3d182b9029a 0x95205ac28b0aba)) (q (w 0x14ac14580b50c32 0x7a205ac5290c86 0x3962968cf902aa 0x1f7c44b85110d8d) (w 0x14f402583d51112 0x46c524883b147e 0x1ec00c8b5d0232 0x39438e800103da))))) (q (q (q (q (w 0xe9c2c082071972 0x1bbc4a98371094e 0x2afc356866b0cba 0x33e468c8b6d01d2) (w 0x3c155814d0c86 0x14ac291852d1a72 0xaf4294862105fa 0x2d42f787a30572)) (q (w 0x2e20f4c4bb001e 0x99433d826d137e 0x14ac321822101ca 0x2e635d85231a32) (w 0x2e438e82ed02e1 0x34645b686bb01d2 0x16642c88cb919f2 0x12ec0f485850ade))) (q (q (w 0xae469c82bd029a 0x3c05a85290f46 0x2e629585230a5a 0x1234072c1530c05) (w 0x5a45f585390096 0x254c2628b5d0232 0x1ec335865d0dde 0x3a455f80010d5a)) (q (w 0xbf467c8d1916da 0x14b429180b90c46 0x34e419a82ab0bd2 0x17bc29487a30572) (w 0x55205ac00f016a 0x1c7438082691252 0x3a432182ed15b6 0x54e262828c8173)))) (q (q (q (w 0x167410486bb0172 0x33e42918d19041a 0x2e629581710a5a 0x321c0f4c62b118d) (w 0x1c720f6c1710756 0x10f435d8d270202 0x1bc44948a570866 0x2e43134101894e)) (q (w 0x12ec262807b065a 0x3a42918d190202 0x5c42968cf916da 0x34e405a852b03da) (w 0x14a400787a30572 0x148c0a98d188173 0x432080c5291a72 0x169c036871d13e2))) (q (q (w 0x24a435d8a7d1a4e 0x1bc4219843d0252 0x4042538a5714e6 0x3a42918d190c86) (w 0x5c42968cf916da 0x2d4295814d03da 0x3c3d182b91a72 0x73205ac0b90a52)) (q (w 0x2e6321828f0512 0x6b40d781ab0d45 0x10fc4ad886c8203 0x6be158873682a7) (w 0x1cda103c2b50e6d 0x17e439b420d8bea 0x95623b8736844b 0x1cda132c5e90901)))))) (q (q (q (q (q (w 0x17c439b426988fe 0xa3630387368517 0x1cda148c67d0e6d 0x28f439b42939286) (w 0xa6e55987368533 0x1cda14fc86f0e6d 0x238c39b42a78f36 0xab65d687368553)) (q (w 0x1cda157cba90e6d 0x306c39b42b1971a 0xade5ba8736856b 0x1cda15cc4b50e6d) (w 0x34b439b42bb967e 0xafe6978736857b 0x1cda161cba50e6d 0x284439b42c58bce))) (q (q (w 0xb2e4f787368593 0x1cda168c4610e6d 0x41c39b40cb8196 0xb5e40f8736820f) (w 0x1cda16dc31f0e6d 0x15c39b42dd9066 0x4e609c873680af 0x1cda0f7c1ef0e6d)) (q (w 0x2d0c39b42df867e 0x2fe2f480be85c3 0x1cda028c0510e6d 0x5dc39b416f82de) (w 0x5e00b873682ef 0x1cda177c3310e6d 0x79439b42f19472 0x7d60fa873683cb)))) (q (q (q (w 0x1cda0b2c1650e6d 0x8b439b421f843e 0x9c61388736845b 0x1d3a05ac0b50e6d) (w 0x51c61142818502 0x20f41a442f38a62 0x9c415b427d84fa 0xaf413e899f05b2)) (q (w 0x4c179853102de 0x6dc1fb85ac84e3 0x4d44fc8293037e 0x7d402882f30a62) (w 0x62c0be899f05b2 0x51c03482710a62 0x9c60df8c1e826b 0x9c215ec015000d))) (q (q (w 0xbcc29882bd0136 0x5840f842bd828e 0x4d417981bf1236 0xd241a68793011e) (w 0x4d60a382bd044e 0xaf62ea83d30ba5 0xbce0c2818b01ad 0xbd60e984c51229)) (q (w 0xb2217bc27309dd 0xab411880cb018a 0x26340c18bd0818b 0x68e0d187fe855b) (w 0x68a17cc52d130d 0x68e0e581c9038a 0x2e840da834d0f09 0x31c1c680290122))))) (q (q (q (q (w 0x21c2288428836b 0x293412a83a4838b 0xe3429581bb0862 0x7260d180290b82) (w 0xdda0e2c1a30389 0x9544ae41cb901e 0x1d8217dc1a3071a 0x1da2180c7c510ca)) (q (w 0xc3603983098c56 0x2db431582450ed1 0x23540128760848b 0x216c43988b30fda) (w 0xcd467c8239048a 0x2382012c71d0f46 0x95422843138dee 0xd240e08b9c8633))) (q (q (w 0x188c01f87a30b46 0x3c12a828b074a 0x2ba01fc1a3071a 0xfcc01f41c18486) (w 0x14214813f09fa 0xc642e085c50b7a 0x66408f811d031a 0xc401380a3071a)) (q (w 0x2d4c06381130052 0xc22013c1a303b6 0xa622487610892 0x231c0ea827701cd) (w 0x91401fc8290ec2 0x1c7467c80e78d76 0x1124184803e8227 0x9611c80250d76)))) (q (q (q (w 0x17142de80db0225 0x9c0ed8b530b82 0x1d7c02e4027837e 0x290c039807d0ea2) (w 0xcd402380930e3a 0x16f422781ba807f 0x2e8400740478346 0x24e3f3842880bb)) (q (w 0x14bc1c6847312ba 0x31c54041138346 0x12c40b98112827f 0x2182089c0270956) (w 0x18cc3ba88170036 0x152409088190c56 0x994378818b11f6 0x12443d584a50312))) (q (q (w 0x1c742de80930976 0x3bc64d81bb0852 0x34e409f80970062 0x31c23780db0226) (w 0x68c17d80270a66 0xe34653401b83b6 0x5ec02a40938346 0x6c68c4055881e)) (q (w 0x6ec49384a48227 0x34e44e6807a8243 0x12c4154413f88de 0x1ab4377813f0956) (w 0x36c00782ab05ce 0xfe43e9413f8226 0x76c01380c70206 0x43c262812082e7))))))) (q (q (q (q (q (q (w 0x4fc3b881731a72 0x14cc063846f01b6 0x16f408981db004e 0x43c12a80468243) (w 0x9c29980c7071a 0xc143b7413f83b6 0x12c431181df0fa6 0x35c09f81030956)) (q (w 0x9c063812105fa 0xfe407e412183b6 0x6ea09fc121004e 0x43c26289cd124e) (w 0x1dd440b813f1a72 0x14cc063846f0242 0x16f408981db004e 0x1b2c5f7871c8243))) (q (q (w 0x9e42ef809b0fa6 0xe3406d86cf01fa 0x9c08181db018e 0x26e09083f90956) (w 0x43c018802f0391 0x3f604d80c703b6 0x23344318bed0f11 0x50c42d413f9062)) (q (w 0x1ad431588290f02 0x9542288549027e 0x50e0d18433071a 0x6a4060828302c5) (w 0x2b40e180551022 0x2754135806f13e2 0x36c21781430e3a 0x13dc089801b0a66)))) (q (q (q (w 0xc40138097005e 0x48407e80c7021e 0x76c04d8bd109fa 0xaac38d885a805f) (w 0x1aec5b6862b00f6 0x249409f4055801e 0x171438e806f80aa 0x48407e80db005e)) (q (w 0x4b4173402f83b6 0x13144bc89cc812f 0x1aec5b6807b0052 0x9540238d391a32) (w 0x11bc1c6810f030e 0x76c00d8533018e 0xa60df8027005e 0xe3407783f900b9))) (q (q (w 0x1e12014c0270052 0xbe01380c701de 0x16aa023c0c70f09 0x40c69c85cd0246) (w 0x6c06d802f008e 0xbe01480270a66 0x187c3c3878303fd 0x10a459088eb07ce)) (q (w 0xa2c69c803101de 0xbc39a81bf05ba 0x14cc282801b01b6 0x171438e85bd004e) (w 0xe340148ba30b82 0x1c02017c1a303b6 0x130c689807f11da 0x141428587831036))))) (q (q (q (q (w 0x6f442a40319a72 0x20845eb88f51156 0xa2c2a486230062 0x60408f811d0556) (w 0x36c08783150306 0x9c299801b018e 0x17042e2871d0b7a 0x76c1c680291746)) (q (w 0x6fc0d1802f000a 0x6e01381b50f46 0x9c014c1470f45 0x68c1d2401b8036) (w 0xbe0d184d2804f 0x118a018c1a312b9 0x68c50d40478346 0x26e0d189e280bb))) (q (q (w 0x23aa056c1a31605 0x68c58340c18346 0x3f60d18b20818f 0x432087c1a31745) (w 0x68c5ff410d8346 0x47e0d18bfc8227 0x20da090c1a308bd 0x68c22741238346)) (q (w 0x58e0d18b408287 0xb220b9c1a31955 0x68c0fd41878346 0x6d60d184068353) (w 0xe2a0e1c1a306e5 0x68c16b41c98346 0x7ee0d182da83bf 0xc9a0ffc1a3143d)))) (q (q (q (w 0x68c0e642438346 0x9160d18450839b 0x29a08bc1a3022d 0x68c47740a78346) (w 0x7ce0d181f284cb 0x12200bc1a3002d 0x68c11640498346 0x2e60d180b8845b)) (q (w 0x31210fc1a3043d 0x68c26a40c58346 0x4640ad811a8347 0x18ac440415b87fe) (w 0x2b0c00d824084d7 0x21ca13bc0ad0483 0x14a46af426b84d6 0xa0e05a864484f3))) (q (q (w 0x5b2164c707001d 0x23ec494837900be 0xb5e2908a4e80bf 0x2d92144c2891875) (w 0x82a16dc5bd08b6 0x24ec2c041038206 0x29f4253806d074e 0x1c0437a892912de)) (q (w 0x77607481dd0c86 0x25a17dc0070f45 0x52c3d140978cb2 0x3241e081b70613) (w 0x3c0df81870972 0x1eca18ac529131e 0x15a43f4431981b6 0x9420d8c1ab0362)))))) (q (q (q (q (q (w 0x324007426984d2 0x876135821c8193 0xe4a001c26b0005 0x9ac342431d84d6) (w 0xc8e135864a863f 0x2652192c26b1a2d 0x9ac337432784d6 0x13e135804e865b)) (q (w 0x22a169c26b05a5 0x9ac10d408b84d6 0x52613581488437 0x56a041c26b0105) (w 0x29a4112415b84d6 0xbc2112c5fd0e02 0x4c47c426b8a52 0xab600982ac85e3))) (q (q (w 0x19a059c5c50165 0x14a413840678832 0x5d62e4817484e3 0x142208bc52b022d) (w 0x7fa198c15d0036 0x219c54e4337940a 0x24c280433981d2 0x145c28240938d22)) (q (w 0x33219fc3f90a56 0x3a415580730ebe 0x33e45b6800f120e 0x6c0ae83371a72) (w 0x1704284850508de 0xc4214842d074e 0x76c1fc852b067e 0xcfe00880410e3a)))) (q (q (q (w 0x76c2e0802519f1 0x24a012c0410e3a 0x33e2049c3f90a56 0x24c5b6802501d2) (w 0x34e2012c33f03b6 0xcc41fc80250526 0x43a012c3f90a56 0x441fc80250b7a)) (q (w 0x2f740608428804b 0x1c7411c87be8127 0x20341f0861e8473 0xb54219807f0852) (w 0x3a43e5407f8a76 0x12a430f881b0986 0x34e41d38bdb0946 0x1d0c2cf87c28663))) (q (q (w 0xfc53e433f8f8e 0x3a43d1803f953a 0x2db41f3861f067e 0x26fc198842901fa) (w 0x1bec49486af12de 0xa2c03f87010dea 0x34e40498239001e 0x1c74002872f037e)) (q (w 0x142c23785bd0082 0x4408785c10a0a 0x142400d815d03b6 0xfa03fc3f90a56) (w 0x1e8c5b689290d5e 0x4cc25486f119f2 0x67469c80bf074e 0x1fc09183370852))))) (q (q (q (q (w 0x1704237801b02ba 0x14ac08785090a0a 0x440ed83f9001a 0x15409f4025804a) (w 0x634057813304da 0x1ba01fc0650326 0x14840cd819f0266 0x10407f871d007e)) (q (w 0x6c0ae850503b6 0x26941f1839b048a 0x43c2e08293000a 0x14ac2848255038a) (w 0x9600883f9004a 0xfe07380e916d9 0x2db202ac3f90525 0x1be1d38065920e))) (q (q (w 0x1b4008803f0386 0x15469c8025010e 0x1424282849308de 0x1c740ed83f90a56) (w 0x1bc02b403f8082 0x940368041007e 0x11bc02a81db1a72 0xfe429585090a0a)) (q (w 0xc24012809119f2 0x25bc20d84a6804b 0x2384556814102da 0xfe46d843301c2) (w 0x1e2407082f505da 0x228c321871d0002 0x17a02ac8b10626 0x321c380805783ce)))) (q (q (q (w 0x4c4318abd084e 0x10f401f406f81c2 0x190c3c4830f00de 0x218c47088971146) (w 0x218c02a80d30026 0x2d418988970026 0x14b43e685231162 0x1cc201fc5290a56)) (q (w 0x2e64362856f00be 0x6942f28d050b0a 0x10cc63f829705c6 0x3a4189852b0c86) (w 0x14b43e685291146 0x20c418385231162 0x15605a88e1007e 0x17e29e80970df1))) (q (q (w 0x2384458830700aa 0x3a429180b50626 0x14b43e6803f1062 0x17a02ac5291146) (w 0x17e451883101d2 0xe02037c19918fd 0x4bc17e884d02e6 0x14f448c805f03ba)) (q (w 0x190c0c787ad00de 0x228c41880e91162 0x554076406f852a 0x244439881cf1252) (w 0x31fc2f285850c2e 0x1e24185805f0866 0x154431829500de 0x14b43e688a30c86))))))))) (q (q (q (q (q (q (q (q (w 0xc4c47088b10a56 0x20c42918529016a 0x25c33c4055807e 0x2043c489490616) (w 0x1be074871d0002 0x1e2453e81990149 0xc1c185892910c6 0x10f456d805f0e02)) (q (w 0x228c037805511b6 0x22c429588970f9a 0x14a405a831311c2 0x14b4291803f1062) (w 0x3b408585e480ab 0x29f438e806d052e 0x24a438588db1a4e 0x1bb43b48433087a))) (q (q (w 0x8440a88a570de2 0x3a402a88cd190e 0x2384189803f1062 0x1f3444b88b1016a) (w 0x14b429585231146 0x140a01fc6430a52 0x1440624055837e 0x1be03b873c80bf)) (q (w 0x213203fc6190419 0x8da043c3350592 0x1e2407188a30546 0x1dc17b40919146) (w 0x4ec41e80628127 0x49c01d8909082e 0x1e8c0758883028e 0xfc29a841d07e2)))) (q (q (q (w 0x24c38e81790756 0x10fc048818310c6 0xc6448d40639146 0x1bd429d850b05f2) (w 0x1b6436b87a30dd6 0x228c1d5843f00c6 0x25417d813a80c7 0x24c38e8063011e)) (q (w 0x10fc441818310c6 0x542031c0911146 0x228c03187cd01d2 0x18c043883080c7) (w 0x96c3a740638f46 0x21e42c885d0f6e 0x2c4253801f0105 0x19ac32e86ef0236))) (q (q (w 0x7e06f8abf0d5a 0x204041c43d0429 0x2464b88614811f 0x2ab2049c4c31229) (w 0x6dc15b40af8866 0x98c38e40bf8372 0x6e00d84b281a7 0x1432073c1cf04c5)) (q (w 0x223c0408215087e 0x357c0df871d1692 0x3ae29481830f8a 0xa14076c0f7152d) (w 0x223a07ec1bf004a 0x3c0df80fd011e 0x1432047c52910ea 0x223c21e821500ea))))) (q (q (q (q (w 0x21d400781bf01fa 0x233c29481830f8a 0x4c16c80c501d6 0x170c0898c9081d7) (w 0x2e8438e883d1572 0x534047800701ee 0x1f1443a800f062a 0x1e8c3dc88cf0306)) (q (w 0x23e0df80eb0a52 0xc4416782cd02ad 0x3a42d882eb03ee 0x19e432c86770ce6) (w 0x111428640eb953a 0x3fe28a86f281fb 0x2352085c991111d 0x1acc04540ff81fe))) (q (q (w 0x4a457780eb01fa 0x3c155828b0a06 0x22cc000818f0f4a 0x3a408a836f0a6a) (w 0x60c3e280131052 0x234c195862301fe 0x12ec047889b0986 0x223c0a9850c81fb)) (q (w 0x11bc281810f8a56 0x25bc54e84a50252 0x14e438086f51252 0x23c44d80e901fa) (w 0x60c3e280131052 0x3a408740fd81fe 0x4c414808f1136 0x43e07f81830f8a)))) (q (q (q (w 0x231a085c3ab0215 0x129c087810b133e 0x3fc29c86f512de 0x1f14009882901d2) (w 0x42e047889b0306 0xebc0ea86e1001d 0xe44085871d1a4e 0xc36a86e508e2)) (q (w 0x12c01180bb0646 0x29f454e84a5094e 0x1bd449486af12de 0x3a43f685390e02) (w 0x4c414808f1136 0x3fc39781830f8a 0x284c09480ea8007 0x22c155828b0d66))) (q (q (w 0x1e9429083fd001e 0x14d44598001031e 0x454009882906de 0x126c07f81830f8a) (w 0x130c469832b0c46 0xc25d808f1136 0x4d4084400381fa 0x9ac15c80c500be)) (q (w 0x12ec00986450a9e 0x8e001853501f2 0x262c5e881350f45 0x22e0018013028a) (w 0x14045810904d5 0x36001800d0026 0x233c0f6843d1579 0x1e044478d5f133e)))))) (q (q (q (q (q (w 0x34047c89b0006 0x36012808b0f8a 0xaac4678ad305cd 0x234c185800f1abe) (w 0x4c41480030f02 0x2ee06d83148117 0x233c21e88430116 0x234c276830b04f2)) (q (w 0x1e0400988290a6a 0x9444780230006 0x5142f9408b801a 0x6fc57882930222) (w 0x21d405683f7000a 0x22c00680030026 0xab40478cf8801b 0x36012800d0f46))) (q (q (w 0x231c4678613111d 0x19144cf8d5f0b8a 0x1e0444d80e30046 0x8e00988290006) (w 0x283c08f834104c5 0x6fc034827102ca 0x3c3d18285040e 0x3600688750046)) (q (w 0x8e29c82250059 0x1cac16a863513c9 0xb9c356896312a6 0xc2c44d80e311aa) (w 0x4c41480030f02 0x14d407c800f0556 0x1a600685290006 0x3403480b511a5)))) (q (q (q (w 0x226c1608a18801b 0x1a641480db01c6 0x1d8446a8aeb0495 0x254c2de88cf1272) (w 0xa1403482eb0d5a 0x1e8c0a68875004a 0x75400187810c86 0x20a4006871d118e)) (q (w 0xaac00982830b82 0xae407c4069801e 0x9414280690976 0x14d443a800f0f46) (w 0xdf431340698006 0x51c11582c50692 0xb0415c8c350dfe 0x3c00984bb01f2))) (q (q (w 0x21d4003814d016a 0x31b431340078f46 0x284c1628a31015a 0x2d443a814b0456) (w 0x534009800f0582 0x56446a408b8f46 0x4f43e287a51076 0x20a40458271028e)) (q (w 0x3438e87810026 0x1c3d18069111e 0x74a045c5350006 0x23e3e287a502b2) (w 0xc3c08147027a 0x1e3a062c00d0e3a 0x273431186f105fa 0xfec237828b141a))))) (q (q (q (q (w 0x38c1558535183e 0xbe41b0808e81d7 0x3ac02d8bd100c2 0x38c46a80c50f06) (w 0x1e8c003808b1136 0x20a429a800f016a 0x1c7400187810026 0x1e034888f001a)) (q (w 0x2b400b839d03f5 0xc2c0968a6c80d3 0x64c180408b81be 0x14e400e815a811f) (w 0x1bd408d82e90a7a 0x19e433a86690cb2 0x4c404784cd0616 0x1c7445987ed0116))) (q (q (w 0x1e9400388d3001a 0x4c41487c501be 0xc9a00ec0030f02 0x1f4335865d0162) (w 0xb9c5ae86ad0096 0x21141ca82ab040a 0x1fb43e280df003a 0x20a4185800d0e3a)) (q (w 0x1c46984cd0026 0x5f43d280030f02 0x51c161400d8f4a 0x61c0df82d90196) (w 0x37c44d87c5062a 0x4c41480db01c6 0x358200ec0030f02 0x33c1ed83ff063a)))) (q (q (q (w 0x2bac4f2861701a2 0x46408d853d0a72 0x258c33589530e56 0x1cbc15582e70d5a) (w 0x22e266830b001e 0x1c469800d003a 0x4c41480030f02 0x2d43c340039166)) (q (w 0x237438e400d8a52 0x23e110871c803b 0xe8c17582ab04ad 0x148c00640b183aa) (w 0x17f423782be801b 0x1bc439886dd1442 0x31618787071192 0x34fa067c2c90bd5))) (q (q (w 0xb2068c5290592 0xc3c3338add0c6e 0x87c6098332805b 0x1c1c0d780130c86) (w 0x74c05782f481d7 0x3432180eb0e3a 0x1c0402b871c815f 0x2bc5ef8adb05a6)) (q (w 0x84187800d0c86 0x15e070800f0e0e 0x83410885fd0121 0x11bc02b82d906a6) (w 0x314c5f080e100a6 0x34187800f0e0e 0x34448e852d0a56 0x14e009872f019e))))))) (q (q (q (q (q (q (w 0x14b43df80c50b99 0x215445785291132 0x2092029c01300a6 0x14e401186f508de) (w 0xaac53385568047 0x24602984e880af 0x34e42f5802d007d 0x7a01fc00d0a52)) (q (w 0xc15586330faa 0x314c00780210116 0x17ac01f830b0b9e 0x4cc69c800d0122) (w 0x7e02985290a5a 0x2db2010c0b90091 0x123c072403f80a6 0x1cac08c89cd13ca))) (q (q (w 0x1ab44b1866b0dde 0x81452882e70096 0xc2c011800f0556 0x34e4397800d1ae6) (w 0x14c294852d0266 0x33e401f801f066a 0xc2c04b400d8a5a 0x17340a68020803f)) (q (w 0x29f4693806d0e3a 0x190c00f8679013e 0x1efc295888710d6 0x3441088af0a5a) (w 0x14c69c852d0266 0x2d403d85230a52 0x7e12a82e0801b 0x94a003c0071151)))) (q (q (q (w 0x2a72010c1ad0356 0x32011c0e912ea 0x24c43640018002 0x1d2453e400d887e) (w 0x62918000807f 0x1912024c1b31775 0x43dc40538002 0x24e000899e8123)) (q (w 0x27e0d5824d0fe1 0x24640dc84330375 0x12ec2e08129169e 0x2be00080db0482) (w 0x145c28c81a303f5 0x2d40e48106816b 0x39c38e40b98482 0x18e0318768818b))) (q (q (w 0xfaa067c0011abd 0x346261843d02ce 0x41288235036d 0x20e000808281c3) (w 0x922044c0890e39 0x1f7400085bd081a 0x9a072c00108b2 0x13a073c02f1406)) (q (w 0xde2010c65f0042 0x1c72027c30304fe 0x136c0fd40cf819e 0x382075c39b073a) (w 0x246428584bb0572 0x86a07cc1bf15de 0x165c01340fd84f6 0x6fc14f806881ff))))) (q (q (q (q (w 0x1260dc804880d3 0x6d4380806d18e1 0x15428584970a72 0x90425d8025015e) (w 0x40df8a6301b6 0xe00188a8815f 0xbac17482c70659 0x12e02581d500fa)) (q (w 0xbc00d800101cd 0x6e00080270766 0x1abc0b4804b02d9 0x1044083402f9252) (w 0x109a073c84f07e6 0x15d415441098866 0x43e071808a8217 0x1512088c0010971))) (q (q (w 0x421741198002 0x48e00085088237 0x140a097c00109fd 0x450941318002) (w 0x4fe00082988277 0x30d20a0c0011571 0x460f41458002 0x52e0008c14828f)) (q (w 0x350a0a8c00118f1 0x416541538002 0x55e000878282ab 0x17720acc0010469) (w 0x44c6415b8002 0x59e000882282bb 0x8ea0b9c00119a5 0x439d418d8002)))) (q (q (q (w 0x2600080088327 0x10c203cc00100f1 0x401d41a38002 0x69600082648077) (w 0x7920d5c00103f1 0x415641af8002 0x6d600082d68367 0x4c2000c00100a9)) (q (w 0x166c11e40558252 0x11641e481170232 0x76438e41178b7a 0x26604c871c8263) (w 0x1c7204ac0950e39 0x98438e41bb844e 0x71612e871c8387 0x1c72042c0850e39))) (q (q (w 0x97c38e41c9851e 0x76612c871c83a7 0x1c720eec2870e39 0x44c38e41e58a9e) (w 0x47e08f871c8227 0x1c720f3c2b50e39 0x91c05041f79992 0x7e667e871c8143)) (q (w 0x1c720aec15d0e39 0x77c38e40938126 0x7ee123873483bf 0x1c7210ac24705b9) (w 0x7c438e41cd839a 0x106020871c83e3 0x1c720c9c2470325 0x91c03c421b8e4e)))))) (q (q (q (q (q (w 0xee01d871c80f3 0x1c7207ac0f50e39 0x2cc38e40c38186 0x29e053871c8167) (w 0x7ca10fcc390e39 0x20f438e41f3848e 0x72e12381ca8443 0x1c72112c27d0e39)) (q (w 0x4d438e422791e6 0x6ce0d9871c826b 0x48a11ac2890e39 0x137c120423788de) (w 0x138c12a849c8473 0x17040d2828d0a3a 0x50c1e3809a834b 0x6fc041409b8b7a))) (q (q (w 0x6fc0d58a368287 0x18c46641ab89ae 0x81e10387a280c7 0x1e8a11dc2850f45) (w 0xd043d1413d827a 0x91619e87a2847b 0x1e8a123c3450f45 0xd1c3d142498692)) (q (w 0x94e1a687a28497 0x1e8a047c08f0f45 0xcec3d141bb8376 0x4de27a813684af) (w 0x1e8a12cc4f512a1 0x5043d1425b84ce 0x97615887a28283 0x1e8a12fcb270f45)))) (q (q (q (w 0x3643d142619462 0x13627a804c81b3 0x1e8a0fcc1f90f45 0x13d41ad415582aa) (w 0x10e02187a284c7 0x1e8a132cbc50f45 0x5743d1415b82b6 0x77e0ef87a282bb)) (q (w 0x1e8a133c8d70f45 0x8543d141fb83f6 0x5ce0b987a2842b 0x1e8a13cc91b0f45) (w 0x49c3d1418d831a 0x64e0c987a2824f 0x1e8a09cc1390f45 0x13d4082401d803a))) (q (q (w 0x2600487a2820b 0x1e8a10dc21b0f45 0x57c3d1427b85ca 0x5360a687a282bf) (w 0x1e8a028c0510f45 0x5dc3d1416f82de 0x9f65bf87a282ef 0x1e8a13fc9f70f45)) (q (w 0x8943d142218442 0x4d609a87a2844b 0x1e8a0d9c1b30f45 0x13d4025428585f2) (w 0xbe27a802e8097 0x5ce1f8850b02e5 0x73605b81d70399 0x8ec13441d781b2))))) (q (q (q (q (w 0xc1c43142698442 0x4f40d342878c56 0x8c411e8270834f 0x7260e4821e8513) (w 0x7b426180d114e5 0x34640b88cf91ae6 0xa2469c8b6d0d76 0x34616c81bb0082)) (q (w 0x51c25d828b1481 0x10f4074823d14ae 0x5c467c800f03da 0x6a45b686bb1a32) (w 0xa2469c80d104ba 0xb6404781bb0082 0xabc0d780be81a3 0x69a05fc1bf00be))) (q (q (w 0x73406c8043003a 0xbec0a6831b0132 0x7606880b7004a 0x562021c06d0189) (w 0x6fc05f860d054e 0x6d205fc2af0576 0x924000813b02c2 0x10f407c40c5837e)) (q (w 0x34640b88cf901be 0xc2411d82df00f6 0x2fc00f80c50252 0x1aec5b6805f0462) (w 0x17e00e80d105b2 0x3a453e804305d5 0x962021c6af1252 0x9b45cf83771af6)))) (q (q (q (w 0x18ac03140d9869e 0x3e668c80030332 0xaac47d80d90085 0x12a41f8823681b3) (w 0x36436f86f111d2 0x4ba06cc0e90492 0x11bc2858959017a 0x2a7419c8aef0cf6)) (q (w 0x1ec07c80d90252 0x7b421e80e9157a 0x34640b88cf9001e 0x17c69c8b6d0d76) (w 0x760ed80d1003a 0x17e190813104f5 0x24a45b68a7d19f1 0x33c00e40bd8de2))) (q (q (w 0x22c40318896803b 0x6dc04c81d681a3 0x2dc12d827d04a6 0x95c57481e681b3) (w 0x4c611e800e81f3 0x9ea0acc245001d 0x23c0e281a9062e 0x30c00e405f80be)) (q (w 0x2b6c06786ba8187 0x11bc251896f0dea 0x25040b8829b03da 0xb6409a8d39027e) (w 0x3464061801d0052 0x2f440bc81f0827f 0x8840ae81b303c2 0x3c17d823b044a)))))))) (q (q (q (q (q (q (w 0x69e00e8029026a 0x1ec35d84c503c5 0x33c06d81ed02e2 0x69c04a803b050a) (w 0xa409a8d390186 0xa1201dcd19003a 0x17e0dd805f0566 0xec02f86b104fd)) (q (w 0x46a00ec01d027e 0xc60188027076e 0xee28b82551ab9 0x9a41cb80990061) (w 0x9406c82d9013a 0xc600e803b016e 0xec0df82d90535 0x6ec134405f803a))) (q (q (w 0x7b40668b6c8133 0x34c0ce81cf0266 0x17c69c80310226 0x96c23782ab04fa) (w 0x7416c809904a6 0x1aac4ac80868187 0x4cc17381710156 0x2db40c8819501ae)) (q (w 0x17c69c80c303e2 0xaac6b9834f0062 0x26412980531a1a 0x30e00e822505b2) (w 0x1b467c81ed00c9 0x17c69c846f0186 0x894574820d0062 0x19616c801d0076)))) (q (q (q (w 0x462061c257001d 0x29206ccca9100a 0x2db448380750152 0x72467c817103da) (w 0x11bc00782070352 0x194002808f028e 0x4fe018805f1a72 0x33e45b6802b0de1)) (q (w 0x83c01a83a70952 0xe04051813305fa 0xa02015cd39033a 0x2afc09281958336) (w 0x12a403a86f10d5e 0x7b45b680e9120e 0xaac0158cf902e2 0x7640e981df0496))) (q (q (w 0xec09f80f90386 0x11bc02f8d39003a 0xc40328005028e 0x33e40f684468057) (w 0x674069807b00da 0x98408f810d01f6 0x94c13e8d731a72 0x3a4055891c80eb)) (q (w 0xd3c03a8cf916da 0x35cc12982490556 0x17c69c80650056 0x4c4015c01d0062) (w 0x33e40118b6c80bf 0x91c15580b3039e 0x32404e8d3902b2 0x2dc0158129003a))))) (q (q (q (q (w 0x2a74119402380be 0x8045b6406582d6 0xaac523838119f2 0xc2409e8129056e) (w 0x17c05f8d3902ee 0x3d203ac2d90056 0x17c0bb807503ba 0x2ad40ca807a80eb)) (q (w 0x2db40f682050b62 0x34e46b981710d76 0x2ae14389d0813b 0x56412382ab0139) (w 0x2fc02f80750252 0x74015802305b2 0x81c053402399f2 0x343402f800f03f2))) (q (q (w 0x7da011c02b0046 0x5bc04781a90186 0x36c0c382f08057 0x6fc0a5823e80bf) (w 0x51c02d80d280eb 0x12ec23782910246 0x7b437884a70952 0xaac67c8b6d0086)) (q (w 0x5bc130810d0652 0x17c03a8d3904a6 0x9840868329044e 0x94c089825302de) (w 0x8c0b7802b04b6 0x135c135402b803a 0xae202fc0db0266 0x21ec536409d89ae)))) (q (q (q (w 0x2db415582450226 0x9740948cf9001e 0xac02981e50196 0x74011819d00be) (w 0x29e10985a48057 0x12ec26b80d51a71 0x1d408e81668167 0x135c0df81870462)) (q (w 0x11ac1458b34816f 0x32a406c84090436 0x30e11380cf1aba 0x6ec02d81f10449) (w 0xa2c0918147000a 0x7fc13383e70c3e 0x89c09080c30a36 0x14c0f2801f04ba))) (q (q (w 0x6a40358a8c80b7 0x23c0dd809903b2 0xf40e0406b83ca 0x9240f8836d173e) (w 0x8ea01ec26700d6 0x99c01e80850112 0x90c1c281a8807b 0x11bc066406b811e)) (q (w 0x34c00281cf028e 0x9245cf82ab03e2 0x120c17f80fc800b 0x2fd4210894f0eb6) (w 0x110425384a90362 0x1bc4386806d010e 0x3a402180050dbe 0x5c435d8b6d03da)))))) (q (q (q (q (w 0x9245cf834f0556 0xf40d0806b19f2 0x146c28c81ff04ce 0x33c015805b0232) (w 0x79405b8d3904ba 0x74011822700a6 0x18840538034800b 0x2afc17582fd039e)) (q (w 0x2db418d82ab0516 0x1abc0368cf9001e 0x11bc05986f1017a 0x28c09d815b02aa) (w 0x1740ff83c300be 0x34e400284e509ce 0x79411380cf016e 0x1600e802300a6))) (q (q (w 0x10840528ab50151 0x5c435d81ed12b2 0x48467c80650cf6 0x6ac08c8d390866) (w 0x43411a85b68057 0x189c17585a1039e 0x2ad433c82fd0cb2 0x7b40748a9d14da)) (q (w 0x9740b886bb16da 0x34e411e82ab03fe 0x13e4128823b013a 0x89c00f81290056) (w 0xc2402981e5019e 0x33e400e8023000a 0x34e40f6896c8057 0x135c273805f19f2)))) (q (w 0x14094802b0976 0x16011801d044e 0x1ec0cb80e314cd 0xaac6b98b6d03da) (w 0x740c282f3001e 0xa401881351a72 0x23800a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14765711514),(1,15033966698),(2,1035934579138215982),(3,136904231624810),(4,1499214),(6,36573585103549432558960657),(7,178),(9,1581239),(11,75264155635162102235726018),(13,7933054828629255012505),(14,126458871169070),(15,16711958741),(16,130869909614858717284786190),(17,1117019164445687854),(18,1695883),(19,116561924391106),(20,1302683),(22,37783396411920547626623001),(23,130870426294833415283007510),(25,869262903105413135),(27,3210026235790281293849),(28,23878314304442856693293078),(29,15101239450),(31,3209985700643714883598),(32,1695790),(35,1085491219483205826),(36,69823399115048315239088262),(37,6287829258592844106737360927113231),(38,91284894117780385517895718),(39,1441214007528054825),(40,15168364691),(41,238),(42,14765670427),(43,443211853725340544760767782934),(44,34155733428288628411514894),(49,8486466123399810523215),(50,86445796980738657184112666),(51,100953570727747032017616910),(52,1121523315909517506),(55,29319698112943136233086993),(56,34155364430346315352104985),(58,9187514500331140137144),(60,71938761044959084189671471),(61,1245208),(63,1121524415488270546),(65,7748141471047520346126),(69,36573695829036676816248854),(70,4612194978515957284881),(72,1974503),(73,1892398),(74,87420772081710),(75,231450956193814),(77,75264524637599770397499586),(79,11142914320168420458531),(80,927828394321764399),(81,963870386419859607),(85,1116998268824789047),(86,1121515618656944322),(87,8523418197380618264607),(88,7261870192064704909931283600498710),(90,1040455223813529794),(91,5050889512039948021936218633912474),(92,1040455223410811074),(93,15503908887),(95,1117016966831816886),(96,121510599205058),(98,8265109735503822143642),(99,1121515617918664857),(100,1269907),(104,8486511197884494512252),(107,1116998272919207993),(110,34155733468823776118898735),(112,8338919228696480071814),(114,9150670554529072275598),(115,127008023109837),(117,136904701567177),(118,968389382498361479),(127,9187528014428355788994),(128,247723820377620494),(129,968387730009702535),(130,62480652685583583982843168605641965590),(131,14765711562),(132,1585381974309789721),(133,1076487319770038487),(134,98968060395688),(135,36573695829054270747156505),(136,118211594469526),(139,9187564042676491378882),(140,123709823844560),(141,1071971074416623758),(147,14765605023),(150,51),(151,14765670602),(153,963870386419859479),(154,14429708334),(155,10537361542),(156,16175194293),(157,14094540954),(158,1286299),(160,14094516363),(161,7932608911784615862286),(162,65289927304997658451706002),(163,115462546604170),(164,123323420558933362234490909),(166,181),(168,14094123101),(169,1040445877024596103),(170,1802387),(171,7453178213453494149142),(174,87421241876526),(175,12282183830),(177,121510599155912),(178,14429577351),(184,1687630),(185,10536853579),(186,13577668391508072071215),(195,14429667478),(198,13825663123),(201,13825630255),(209,1071970524526592142),(210,616563962668027952899999015054),(213,9187514500331475755214),(218,8265096223605428682908),(220,124804368777350),(222,34154552733074675485499430),(223,1761491),(227,1974479),(229,11806997150253881720879),(232,86743637538542289527496718),(237,183),(239,103365368561710),(244,15436062822),(245,309521583406471141107037642808),(246,126457662332999),(247,1121528813870391469),(249,589329282504820464735093063727),(250,1121522765482598606),(253,97866870767663),(254,83566574952471),(257,6604479344181581651982),(261,932332544376094855),(264,103367622153040725921095702),(266,873782999367335983),(270,264949393471234821048244518918),(273,279803768539710875921316782102),(276,72846304049984285953097870),(277,14429806731),(278,9187519001731744153757),(280,15168364722),(284,1121523315238363289),(285,106664641511558),(288,127008090284239),(290,12685041819),(294,11142342363015744405542),(303,12617859231),(305,307039355139001662269479469084),(306,132504104665261),(307,864790096448290970),(309,14497276054),(312,118211325673610),(315,9187518998432672481474),(316,14765670559),(321,2040046),(322,10671538318),(325,16443400371),(326,16712114389),(329,14430060698),(334,1040445877024571527),(335,136904298913997),(337,963853891463290969),(338,111225344855148633803726895),(340,14497276102),(349,16376414423),(350,61146921975065661993044060364001869858),(352,968389930576674995),(354,15638126746),(360,9187555036027126481075),(364,1884387),(365,1085485721588998279),(367,136903627317383),(374,34155733468823774910734358),(375,123709487784071),(381,1589395),(384,10552249258074939187222),(388,1269899),(390,648577173367808015),(393,1117015867252506713),(394,15503909014),(397,9799024774),(399,1769969634775760968),(402,411077715827796721407849408258558233034758),(436,1080995317645164591),(460,297137347494716231541116469282),(468,11806997176648268120112),(472,827042477460455760500823244872),(492,34155733486838174628380719),(529,2914918868504595914774),(531,1585320400987488281),(532,936862535504150670),(533,1085495067438227601),(550,11806479219254303776797),(573,15906611389),(676,1080969473349263407),(701,9150512907648506642489),(731,1179664),(807,11031603344631304355874),(811,15089887040847405711394),(812,3449143),(813,4169450593402942357552),(814,3514655),(815,3547439),(819,4612231005115496538168),(826,3383583),(843,3481903),(855,3547447),(861,1966192),(865,4169432579004432842800),(875,3383631),(885,3449175),(887,3514711),(894,3023201),(900,3449191),(907,136355885326525),(909,34154552728568326877552662),(919,115),(926,3579064711052628934670),(951,684627416971264024),(963,1117015867252736089),(971,864776896872423488),(999,13577312604388730609711),(1024,2398324455051618361358),(1029,4827785482278861670450123669446678),(1036,11807033199947460124720),(1102,1771099123350428106766),(1110,26599578080273431238426646),(1116,123703379820560),(1139,86744597003439445391958033),(1149,3547457),(1152,3449209),(1158,34155733486838173420216342),(1160,4464580488031405129753),(1166,1572928),(1173,11142297321521979711530),(1174,1080987069696835665),(1178,1441214007528063023),(1190,1771099121151404851214),(1191,2398346971950243561486),(1193,3514721),(1195,176478126571600),(1201,3383607),(1202,2398328961401300058134),(1205,2810143),(1209,2547999),(1228,2398346971951317434382),(1235,3247018808625449869326),(1238,85769021038653),(1240,2398328957551734079502),(1247,3481969),(1270,2398346976349900914710),(1284,13577366650333239574576),(1311,1585320401323089945),(1312,136905573990569),(1320,2066283061724846407694),(1329,1040449725517127830),(1335,3247018815222519611406),(1342,1288077325875011598),(1347,26296534923594534450774047),(1358,1288077325875011610),(1375,11437373169657520209951),(1389,1585329197751664719),(1430,6715326495144419672203),(1431,1044962122311327951),(1435,1121530463204868153),(1445,1585333595798167632),(1448,1121523315305160857),(1450,1892559),(1454,2066283061724846432270),(1462,1490998),(1463,4612122915974116933661),(1499,67707557569739948162424879),(1501,1040455773166624934),(1507,9187577545776375971992),(1512,963870386017198219),(1530,3209985700644520189966),(1574,8892393620597372297385),(1599,927820696397815889),(1606,1117019159747502185),(1660,1294366),(1673,9150620988537844391975),(1676,1835104),(1677,1441214007528095791),(1680,1121523315305357481),(1683,1288072927291629590),(1684,2398328957001978265617),(1692,1753174),(1701,1121530462734844057),(1720,11142189240628413808657),(1721,2031736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574537 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xa140ae80950edd 0x72015c0db01c6 0x77a018c005030a 0x129425d8a41178e) (w 0xa2c04a828501b6 0x34e40a3823b08de 0x2f440ae403d826a 0xc1448e4043826a)) (q (w 0x1bc401586af05ce 0xaac01e8b6d00f6 0x10c0c582fb001e 0x1409a8d390062) (w 0xa4020801d0046 0x1604981db000a 0xea200ec307007d 0x19d44df86b90bae))) (q (q (w 0x193c02640238cf6 0x116c08d402b845e 0x12a2018c06d0b7a 0xac68d403d8162) (w 0xae13a804f049a 0x1060d6809f0fb1 0x2eec597820903e5 0x25ac10840438b82)) (q (w 0x1f3c45b404d9a4e 0x97a02dc5510aa6 0x346c127834f042e 0x1ba02ec8fb0cbe) (w 0xc4c44b876918fe 0xf61d5803c80bf 0x1c6a02fc05f1161 0x634596406b825a)))) (q (q (q (w 0x2002037c18704e2 0x2db4007807b0556 0x247400281710102 0x21e182807a810b) (w 0x2160ed808519f1 0x49a044c02902bd 0x2cdc1ec408f8a16 0x9c2858163051a)) (q (w 0x3ac00082c50276 0x1401481bf0526 0x21448e8d190d76 0x58412f409382e2) (w 0x9c409d8061036a 0xa40df82930002 0x24c1b4828280c3 0x38c0354093800a))) (q (q (w 0x2663be8821012b 0x26fc4148a091061 0x109c06e86fb060a 0x1ec21e8275098a) (w 0x247435d8d1902e2 0x24e0498d39000a 0x1b541d883f1024d 0x101424383d7063e)) (q (w 0xa9456d86c30a16 0x9d424f843d07b2 0x1b044a986b90dae 0x24d435f89bf00b6) (w 0x27e05d806a813b 0x296002877d1042 0x2743bc809f1039 0x2474042855f014a))))) (q (q (q (q (w 0x1aec04980d7000a 0x2741b48052813b 0x25440e409d800a 0x1aec04c80dd0ef2) (w 0x35c04e8d390f0e 0x24e48e80050126 0x25604881f500c1 0x38c00781ed00ad)) (q (w 0x34e45b6807b060a 0x24c048891d012a 0x9c202bcd19010a 0x256014825f0456) (w 0x9e2049c0910125 0xb0415d80950e2e 0xb6404cc00f029a 0x24e02b80850126))) (q (q (w 0xfc43d6817b00bd 0x38c46181570116 0x34646b9807b005a 0x247401480050f0e) (w 0x21404980571a72 0x20bc016883080bf 0x247402f87711042 0x24c02b87871a72)) (q (w 0x1ec1558070805b 0x1a469c800f0d76 0x14c002891d06d2 0x31341974057805a) (w 0x1d404a82c508f6 0x4e404880290356 0x1a5c6b8405f80a6 0x18ac35582170ed2)))) (q (q (q (w 0xd3c4d682e704be 0x5c403d803701c6 0x17c69c8087006f 0x11c09c82670556) (w 0x1401d891d00ae 0x5fc0c480530052 0xee5b6802d010a 0xda023c0b50001)) (q (w 0xec06b891d025a 0x2140c4817f1a72 0x14e5b6802d000a 0x1aec0c380db00d5) (w 0x2474029807b16da 0x14e0428029000a 0x3c5b682ab006d 0xb6405f8d390312))) (q (q (w 0x35c029809102fe 0xb448e80850076 0x2152016c1db000a 0x12201bc7b7015e) (w 0x1e408d815502ca 0x14f429c84330a16 0x24d405286c112a6 0x10c2e086bb006e)) (q (w 0x90425d83bb000a 0xb420c800901ae 0xb6c11d800e806f 0x10c69480af0eb2) (w 0x9400284190012 0xee0df8a6301b6 0x10e01680e704ed 0x1ec002806b0d75)))))) (q (q (q (q (q (w 0x189c14680fe8093 0x1245b640538c46 0x247420c800900af 0x106400480430266) (w 0x41a021c091005a 0x5941f984290182 0x51411d80ad077a 0x240df80510462)) (q (w 0x247202fc0250832 0xb6402f813300ae 0x10c01684190012 0xda021c02d038e) (w 0x10c06b80b90076 0x247401684190012 0x10cc5a58bb6806f 0x202c136829d0452))) (q (q (w 0x20041df881900da 0xaac11d86bd0df2 0x1ec00784cb012e 0x2400280491ae6) (w 0x4cc5b685c10832 0x35c01280371a72 0xb420c80090086 0x2fa01bccf9123a)) (q (w 0x10c01b803b85b2 0x15e01684190012 0x240437584cb0209 0x19e40e88d1304de) (w 0x29f45fa803f1362 0x254c084811a80d7 0x39435683a71a32 0xaac0368abf115a)))) (q (q (q (w 0x3c03585bd0996 0x140248d7300f6 0x4cc5b684190012 0x247406b80571a72) (w 0x10640048043006e 0x1aea01bccf9005a 0x36c5b6807b0e36 0x8540fd820b0556)) (q (w 0x10640048029004a 0xdc48e81c7000a 0x40c11d4009805a 0xb60078029004a) (w 0x1201bc0810105 0x50c68c403d807a 0x20414185bb0d76 0x88c68c4043800a))) (q (q (w 0x140218d390d76 0x10e06f82830b76 0x15c4022803501c1 0x189c145839b0a32) (w 0xb44690862300a6 0xd6004819f0506 0xe9c237807f0afd 0xd425d89a714de)) (q (w 0x73c168819f0142 0xaac5ae82eb05fa 0x34e4051800f05f6 0x19e432c804300d2) (w 0x4c00280811a4e 0x5c406f80090506 0x4c67c8b6d00f6 0xa8408640358012))))) (q (q (q (q (w 0x91430e82650702 0x6fc11882bb028a 0xa0c09c801300de 0x24141836900a2) (w 0x2332021c2d9000a 0x34e401e804583d2 0x196437587090086 0x140fe8d270cf2)) (q (w 0x4c5b68171006a 0x1ea01accf90012 0x2046b9800f0406 0x4c01a8b6d000a) (w 0xd667c81710012 0x1540b4404396aa 0x28fc32e846f0a16 0x1bc438086ad094a))) (q (q (w 0x23340ea802f05d6 0x1c68c862b0546 0x1ec67c80df000a 0x17c69c800f0556) (w 0xd4021872f05b2 0xc3418040078012 0xbac356865d02da 0x1c0cf804503aa)) (q (w 0x3c03d80df0556 0x24021800519f2 0x1e004801316da 0x2401dc0130075) (w 0x1da2024c0070086 0x236c03985850856 0x18ac5fa8911191a 0xc155830b03aa)))) (q (q (q (w 0x35cc007807b008a 0x2400280491a72 0x1260038043006a 0x1b42c380e50d75) (w 0xc2c0ea803f1222 0x34e46b9807b008a 0x2400280490076 0x33e40038043006a)) (q (w 0x1e004801316da 0x3ac0df813b002d 0xfc4019873c802f 0x1aec0718157087a) (w 0x1ec45882a3112e 0xa431580171a72 0x142e080910006 0x5e0048283000e))) (q (q (w 0xb6400f802d00c1 0x28fc23781508067 0x1ab43778953094a 0x11407181d505d6) (w 0x34e403d88b10546 0xa4155862b0066 0x1400b800f0006 0x1eb200bc009000e)) (q (w 0x34646b988c30116 0x5f418a80db00f6 0xc3158017000e 0x43c3d640338012) (w 0x1ec4588d731186 0xd6001862b1a72 0xb404c803305b1 0x5f40098017006a))))))) (q (q (q (q (q (q (w 0x1c0c58009000e 0x4c5b640078012 0x2432003c0070012 0x225a004c8510f2e) (w 0xbb413a879d16de 0x199c0f540098012 0x8bc1cc40178986 0xce0258a9c805b)) (q (w 0x1cbc002867512c6 0x255c226403581d2 0x1974019403b8a2a 0x1434a86990cb2) (w 0xf2019c0e90e5e 0x1c343788d2712e6 0x1cbc00280e9005e 0xfe1838d12807b))) (q (q (w 0x609e822d0001 0x36c07481871a71 0xde01b80048087 0x8e40df86bb02e2) (w 0xbfc0164049800e 0x2fd44a7889d0046 0x20421e8d270202 0x3a400481710982)) (q (w 0x1aec13a800f0556 0x10cc0a987608013 0x1e944d6803b011a 0x1c8415e402391aa) (w 0xbfc11785a9005b 0x2fd44a7889d0042 0x52201dc27501d2 0xbfc2d789530cae)))) (q (q (q (w 0x27b432d86c10606 0x5d2025c0e906ee 0x195c2c281490dfa 0x259417e83030c4a) (w 0xa34025835106aa 0x10cc22b80c7004e 0x1cc14e81a30ed2 0x1ff43d6803b00da)) (q (w 0xefc011862b1186 0x242e080250476 0x3c35d82ab04ea 0x142af860f000e) (w 0x34640248d3901d2 0x5cc02c40098122 0x1da2011c081121a 0xec0368073034a))) (q (q (w 0x1c46a88c30ffa 0x1aec002855f0c1e 0xb2013c00f0556 0x253c01083570c76) (w 0x6943b0402184ea 0x22cc010806d00e6 0x5c4013862b0fda 0x9d44b282ff0046)) (q (w 0x1c00786bb0556 0x3464002855f0c1e 0x469c813d0086 0x1482000c0910012) (w 0xc6c07081410816 0x7c00382df037e 0x4ac131400985f6 0xc9410c862b153a))))) (q (q (q (q (w 0x24ac015865d1a36 0x1ab402d86b90082 0x1c8403e80350066 0x3a4017894d05d6) (w 0xc0c17f80091a72 0xaac0ea8275037a 0x1cbc00780450d76 0x86000800505b2)) (q (w 0xfc400d842302e1 0xaa4149813b074e 0x1400384df037e 0x98a011c2d9003e) (w 0xac68d82190c56 0x16c35c80411256 0xc0c17f80350066 0x9d40de894d0e42))) (q (q (w 0x1aec15581d5005e 0x14397800f008a 0x10c0118d39004f 0x4010814f027a) (w 0x9411580c48043 0x8c400481370476 0xb6400f800705be 0x11401e81708047)) (q (w 0x840118d390136 0x247400082d9003e 0x15ea000ccf916da 0xdc4b2823b004a) (w 0x6fc13a80db01ee 0x1c00286bb062a 0x24740078d190556 0xaac13a89648043)))) (q (q (q (w 0x35cc00786bb060e 0x8469c80e90047 0x45b68005123a 0x2ac6b940218122) (w 0xe401f8a508057 0xe9c018402d8102 0x22b45fa88970ed2 0xaac02680171a52)) (q (w 0x11401580230986 0x3a46b9800f1a32 0x34e45b68005123a 0x401082d9017e) (w 0x462000c1db19f2 0xa2c28c812f0812 0x259417e8d4b00a6 0x43407481ef0a92))) (q (q (w 0x1a45a8819b1a72 0xaac003800509ce 0xbbc184831a8043 0x8e17d8007008e) (w 0x64445c862b1359 0x34e40748a871a52 0x14010802b0046 0x5340008007022a)) (q (w 0x24745b6800f0556 0xc6c18480b68043 0x1c14f82df0036 0x6e16c801f05f6) (w 0xd4409580190439 0x5a418081cb009e 0x9c2a4831b1256 0x1a5c32e86b90d76)))))) (q (q (q (q (q (w 0x258c08b802500b6 0x5c439086ab0d5a 0x3a401e802f05d6 0x1cbc0cd801b1a72) (w 0xaac17d8001000e 0x1140ea891d001e 0x660028b6d0042 0xb403680e502e1)) (q (w 0x34e435d80e9003a 0x35cc01580bf037a 0xb6402281d50032 0x145b6891d0042) (w 0x33e400782ab0002 0xfc4047400183b6 0x1b7c38080670a76 0x112403b827500ba))) (q (q (w 0x66077820a801f 0x6e01480250636 0x60468c800f0b6d 0x247435d801b02e2) (w 0xbec0008007000a 0x6410a400f8122 0x6040034019804a 0xa400c401b8002)) (q (w 0x9aa00cc007000a 0x400380f309be 0x26b41398998803b 0x2db42db81d500ee) (w 0x247402281710c56 0x3c00e80d1000a 0x400381790036 0x18c00b8d38803b)))) (q (q (q (w 0x247404c8b6d0056 0xb646b981711a32 0x6c0078001003a 0x1c0c280010032) (w 0x3c4044400f8002 0x60038001001e 0x3e07b83c10221 0x5e0008199000d)) (q (w 0xa0c26f810b0011 0x660008007031e 0x1aec2db88e700c9 0x4009800519f2) (w 0x469c892d0006 0x10c4738d268037 0x5c435d8b6d0b6e 0x4009800519f2))) (q (q (w 0x6400d8129003b 0x24400b892d0006 0xc2400e40198002 0x6fc05f800f0372) (w 0x64c0018013000e 0x24400b892d000a 0x32007c0190002 0x2db46b985b701d2)) (q (w 0x34e467c81711a32 0x6400780010026 0x3a4026400d802e 0x5c468c8b6d1ae6) (w 0x4c0028cf9008a 0x18ac068400f8002 0x5c003818f0012 0x4001800d05b2))))) (q (q (q (w 0x2fc0078d388013 0x4c00682d90012 0x400381830002 0x8c406481b88013) (w 0x3b4002823b042a 0x360128007037e 0x1cc22488e714f9 0x16dc67c86bb16da)) (q (w 0x5c00980051a32 0x3469c80010006 0x71c00440038012 0x400381830006) (w 0x60038001033a 0x4400040038016 0xc6c00a8000800b 0x50006))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h55 h59 h61 h80 h95 h109 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4017,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u18 Z984 18),(R u34 Z1917 34),Z2978⟩,⟨⟨Z320,(R Z4101 u126 126),Z320,Z320⟩,Z1201,Z2114,Z3488⟩,⟨Z555,Z1397,(R u109 Z2324 109),Z3764⟩,⟨(R u80 Z808 80),(R (R Z1654 u95 95) u128 128),(R Z2645 u123 123),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4041,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,(R (R Z1983 u47 47) u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z350,Z4122,Z350,Z350⟩,Z1226,Z2179,Z3559⟩,⟨(R u80 Z603 80),Z1429,(R Z2381 u126 126),Z3832⟩,⟨(R u80 Z824 80),(R u98 Z1739 98),Z2693,Z3953⟩⟩,⟨⟨⟨Z186,Z4058,Z186,Z186⟩,(R u82 Z1115 82),Z2021,(R Z3203 u64 64)⟩,⟨⟨(R u65 Z441 65),Z4150,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1285,Z2228,Z3618⟩,⟨(R u109 Z657 109),Z1490,(R u80 Z2474 80),Z3896⟩,⟨(R u82 Z906 82),Z1792,(R u127 Z2849 127),Z3974⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4077,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1171,Z2053,Z3341⟩,⟨⟨Z519,(R Z4167 u126 126),Z519,Z519⟩,(R u82 Z1332 82),Z2261,Z3691⟩,⟨(R u80 Z713 80),Z1529,Z2604,(R Z3913 u117 117)⟩,⟨Z952,(R u98 Z1828 98),Z2908,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),(R u98 Z1932 98),Z2995⟩,⟨⟨Z332,Z4106,Z332,Z332⟩,Z1211,(R u34 Z2131 34),Z3496⟩,⟨Z559,Z1402,(R (R u109 Z2328 109) u125 125),Z3787⟩,⟨(R u80 Z812 80),(R u98 (R u65 Z1689 65) 98),Z2664,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4045 u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1072 u117 117),Z2006,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R Z377 u16 16),(R Z4136 u117 117),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1234,(R (R Z2196 u47 47) u59 59),Z3575⟩,⟨Z618,Z1438,(R u127 (R u109 Z2420 109) 127),Z3854⟩,⟨(R u80 Z829 80),Z1751,(R u61 Z2709 61),Z3958⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4062,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1135,Z2031,Z3318⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1296 18),Z2232,Z3633⟩,⟨(R u109 Z663 109),(R (R Z1497 u95 95) u125 125),Z2513,Z3900⟩,⟨(R u82 Z912 82),Z1796,Z2859,Z3978⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4081,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1180 u95 95),Z2057,Z3434⟩,⟨Z531,(R (R Z1366 u31 31) u59 59),Z2269,Z3716⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1540,(R (R Z2620 u55 55) u59 59),(R Z3917 u126 126)⟩,⟨Z962,(R u98 Z1839 98),Z2912,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1011 82),(R u98 Z1942 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z341,Z4110,Z341,Z341⟩,Z1215,(R u98 Z2145 98),Z3517⟩,⟨Z563,Z1420,Z2343,Z3799⟩,⟨(R u80 Z816 80),(R u34 Z1720 34),Z2678,Z3943⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4049 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),Z2010,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u1 Z411 1),(R Z4140 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1265,Z2211,Z3581⟩,⟨Z632,Z1442,(R u127 Z2427 127),Z3864⟩,⟨(R u18 (R u1 Z840 1) 18),Z1770,Z2767,Z3963⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4067,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1154 u31 31) u55 55),Z2041,Z3324⟩,⟨⟨Z472,(R Z4159 u117 117),Z472,Z472⟩,(R u18 Z1303 18),Z2252,Z3641⟩,⟨Z677,Z1512,(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨Z922,(R u34 Z1803 34),(R (R Z2880 u55 55) u64 64),Z3983⟩⟩,⟨⟨⟨Z305,Z4092,Z305,Z305⟩,Z1187,(R Z2089 u45 45),Z3449⟩,⟨Z544,Z1375,Z2275,Z3724⟩,⟨(R u80 Z754 80),Z1617,Z2626,Z3923⟩,⟨Z967,Z1852,Z2948,Z4009⟩⟩⟩,⟨⟨⟨⟨Z88,Z4036,Z88,Z88⟩,Z1027,Z1958,Z3111⟩,⟨⟨Z345,Z4115,Z345,Z345⟩,Z1222,(R u98 Z2157 98),Z3542⟩,⟨(R Z588 u16 16),Z1425,(R u109 Z2357 109),Z3826⟩,⟨(R u80 Z820 80),(R u98 Z1732 98),Z2682,Z3947⟩⟩,⟨⟨⟨Z172,Z4053,Z172,Z172⟩,(R u82 Z1107 82),Z2016,(R u61 Z3185 61)⟩,⟨⟨(R u1 Z423 1),Z4146,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1274,(R Z2222 u123 123),Z3614⟩,⟨Z652,(R u61 Z1467 61),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3874⟩,⟨(R u82 (R u65 Z866 65) 82),Z1780,(R (R Z2804 u117 117) u126 126),Z3968⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4073,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1159,Z2045,Z3333⟩,⟨⟨(R Z510 u66 66),Z4163,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1322 82),Z2256,Z3683⟩,⟨(R Z695 u16 16),Z1516,(R u98 (R u82 Z2583 82) 98),Z3909⟩,⟨Z948,(R u34 Z1814 34),Z2891,Z3987⟩⟩,⟨⟨⟨Z314,Z4097,Z314,Z314⟩,Z1196,(R u109 Z2102 109),Z3463⟩,⟨Z548,(R (R Z1392 u95 95) u123 123),(R u109 Z2309 109),Z3760⟩,⟨(R u80 Z804 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2639,Z3928⟩,⟨(R u18 Z973 18),(R u109 Z1893 109),(R (R Z2961 u123 123) u125 125),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4019,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z985 18),(R u34 Z1918 34),Z2989⟩,⟨⟨Z323,(R Z4102 u126 126),Z323,Z323⟩,Z1202,(R u34 Z2119 34),Z3489⟩,⟨Z556,Z1399,(R (R u109 Z2325 109) u125 125),Z3773⟩,⟨(R u80 Z809 80),(R u34 (R u1 Z1663 1) 34),(R Z2646 u123 123),Z3936⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4042,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1052,(R (R Z1984 u47 47) u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z351,(R Z4123 u126 126),Z351,Z351⟩,Z1228,(R (R Z2191 u47 47) u59 59),Z3560⟩,⟨(R u80 Z604 80),Z1430,(R u127 (R u109 Z2411 109) 127),Z3847⟩,⟨(R u80 Z825 80),(R u98 Z1740 98),Z2695,Z3954⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4059,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1119 82),Z2025,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z443 65),(R Z4151 u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1286,Z2229,Z3619⟩,⟨Z658,(R Z1494 u95 95),(R u80 Z2479 80),Z3897⟩,⟨(R u82 Z907 82),Z1793,(R u127 Z2850 127),Z3975⟩⟩,⟨⟨⟨Z244,(R Z4078 u126 126),Z244,Z244⟩,(R Z1176 u95 95),Z2054,Z3359⟩,⟨Z522,Z1341,Z2265,Z3697⟩,⟨Z722,Z1532,(R (R Z2615 u55 55) u59 59),Z3914⟩,⟨Z953,(R u98 Z1829 98),(R Z2909 u128 128),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1007 82),(R u98 Z1936 98),(R Z3016 u126 126)⟩,⟨⟨Z333,Z4107,Z333,Z333⟩,Z1212,(R u34 Z2134 34),Z3500⟩,⟨Z560,Z1404,Z2329,Z3789⟩,⟨(R u80 Z813 80),(R u98 (R u65 Z1692 65) 98),Z2670,Z3940⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1074 u117 117),Z2007,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R Z378 u16 16),Z4137,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1235,Z2200,Z3577⟩,⟨Z619,Z1439,(R u127 (R u109 Z2422 109) 127),Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,Z2753,Z3959⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4063,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1150 u31 31),Z2034,Z3319⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),Z2233,Z3635⟩,⟨(R u109 Z664 109),(R Z1498 u125 125),(R Z2537 u117 117),Z3901⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),Z2872,Z3979⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4086,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1181 u95 95),Z2060,Z3437⟩,⟨Z539,(R (R Z1367 u31 31) u59 59),Z2271,Z3719⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z1551 u126 126),Z2621,Z3918⟩,⟨Z963,(R u98 Z1840 98),(R u61 Z2918 61),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4033 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1012 82),(R u98 Z1943 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z342,Z4111,Z342,Z342⟩,Z1216,(R u98 Z2148 98),Z3536⟩,⟨Z564,Z1421,Z2344,Z3800⟩,⟨(R u80 Z817 80),(R u34 (R Z1729 u2 2) 34),Z2679,Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z2011,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u1 Z414 1),(R Z4143 u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1267,(R Z2217 u123 123),Z3587⟩,⟨(R Z643 u45 45),Z1446,(R u127 Z2428 127),Z3866⟩,⟨(R u82 (R u65 Z859 65) 82),Z1777,Z2768,Z3964⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4068,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1155 u31 31) u55 55),Z2042,Z3325⟩,⟨⟨Z497,(R Z4160 u117 117),Z497,Z497⟩,(R u18 Z1308 18),Z2253,Z3642⟩,⟨Z678,Z1513,(R u34 (R u18 Z2560 18) 34),Z3905⟩,⟨Z934,(R u34 Z1811 34),(R (R Z2881 u55 55) u64 64),Z3984⟩⟩,⟨⟨⟨Z308,(R Z4093 u117 117),Z308,Z308⟩,Z1190,(R u109 Z2091 109),Z3452⟩,⟨Z545,Z1381,(R u109 Z2303 109),Z3756⟩,⟨(R u80 Z755 80),(R (R Z1628 u31 31) u64 64),Z2627,Z3924⟩,⟨Z970,(R u109 Z1880 109),Z2958,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4037,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1038,Z1965,Z3112⟩,⟨⟨Z346,(R Z4119 u117 117),Z346,Z346⟩,Z1223,(R u98 Z2160 98),Z3543⟩,⟨(R Z590 u16 16),Z1426,(R u109 Z2359 109),Z3829⟩,⟨(R u80 Z821 80),(R u98 Z1735 98),Z2690,Z3948⟩⟩,⟨⟨⟨Z173,Z4054,Z173,Z173⟩,(R u82 Z1108 82),Z2017,(R u61 Z3186 61)⟩,⟨⟨(R u1 Z424 1),Z4147,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1277,Z2223,Z3615⟩,⟨(R u109 Z653 109),Z1478,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3875⟩,⟨(R u18 (R Z900 u2 2) 18),Z1789,(R u127 Z2837 127),Z3969⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4074 u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1162,Z2047,Z3335⟩,⟨⟨Z512,(R Z4164 u126 126),Z512,Z512⟩,(R u82 Z1323 82),Z2257,Z3684⟩,⟨(R u80 Z700 80),Z1525,(R u98 (R u82 Z2586 82) 98),Z3910⟩,⟨Z949,(R u34 Z1815 34),Z2904,Z3988⟩⟩,⟨⟨⟨Z315,Z4098,Z315,Z315⟩,Z1197,(R u109 Z2103 109),Z3464⟩,⟨Z550,(R (R Z1393 u95 95) u123 123),(R u109 Z2315 109),Z3761⟩,⟨(R u80 Z805 80),Z1643,(R Z2641 u123 123),Z3929⟩,⟨(R u18 Z974 18),(R Z1901 u117 117),(R (R Z2964 u123 123) u125 125),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4021,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z997 82),(R u34 Z1922 34),Z2990⟩,⟨⟨Z329,Z4103,Z329,Z329⟩,Z1205,(R u34 Z2122 34),Z3493⟩,⟨Z557,Z1400,(R (R u109 Z2326 109) u125 125),Z3774⟩,⟨(R u80 Z810 80),(R u34 (R u1 Z1668 1) 34),Z2647,Z3937⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1057,Z1996,(R Z3121 u123 123)⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,Z1229,(R (R Z2193 u47 47) u59 59),Z3561⟩,⟨(R u80 Z609 80),Z1433,(R u127 Z2414 127),Z3848⟩,⟨(R u80 Z826 80),(R u98 (R Z1745 u66 66) 98),Z2696,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4060 u117 117),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1120 82),Z2026,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4152 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2230,Z3620⟩,⟨(R u109 Z659 109),(R (R Z1495 u95 95) u125 125),(R Z2482 u128 128),Z3898⟩,⟨(R u82 Z909 82),Z1794,(R u127 Z2852 127),(R Z3976 u117 117)⟩⟩,⟨⟨⟨Z275,Z4079,Z275,Z275⟩,(R Z1177 u95 95),Z2055,Z3385⟩,⟨Z525,(R (R Z1363 u31 31) u59 59),Z2266,Z3703⟩,⟨Z724,Z1534,(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨Z960,(R u98 Z1836 98),(R Z2910 u128 128),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4029 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),(R u98 Z1937 98),(R Z3017 u126 126)⟩,⟨⟨Z336,Z4108,Z336,Z336⟩,Z1213,(R u34 Z2135 34),Z3505⟩,⟨Z561,Z1407,Z2341,Z3792⟩,⟨(R u80 Z814 80),(R u98 (R u65 Z1694 65) 98),Z2671,Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z2008,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u80 Z399 80),Z4138,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1260,Z2203,Z3578⟩,⟨Z620,Z1440,(R u127 (R u109 Z2424 109) 127),Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),Z1764,Z2755,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4064 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1151 u31 31) u55 55),Z2039,Z3321⟩,⟨⟨(R u65 Z452 65),(R Z4157 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1299 18),Z2242,Z3637⟩,⟨Z665,(R (R Z1499 u95 95) u125 125),(R Z2539 u117 117),Z3902⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1801 34),Z2875,(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z300,Z4088,Z300,Z300⟩,Z1182,Z2063,Z3439⟩,⟨Z541,Z1369,Z2272,Z3721⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R Z1552 u126 126),Z2623,Z3919⟩,⟨Z964,(R u98 Z1841 98),(R u61 Z2919 61),(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1021,(R u98 Z1948 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z343,Z4112,Z343,Z343⟩,Z1217,(R u98 Z2151 98),Z3539⟩,⟨Z565,Z1423,Z2345,Z3816⟩,⟨(R u80 Z818 80),(R u98 Z1730 98),Z2680,Z3945⟩⟩,⟨⟨⟨Z139,Z4051,Z139,Z139⟩,(R u18 Z1093 18),Z2013,(R u61 Z3183 61)⟩,⟨⟨(R u1 Z417 1),(R Z4144 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1268,(R Z2219 u123 123),Z3602⟩,⟨Z647,Z1447,Z2435,Z3868⟩,⟨(R u82 (R u65 Z862 65) 82),Z1778,Z2776,Z3965⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4070,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1156,Z2043,Z3327⟩,⟨⟨Z498,(R (R Z4161 u117 117) u126 126),Z498,Z498⟩,(R u82 Z1316 82),Z2254,Z3644⟩,⟨Z681,Z1514,(R u34 (R u18 Z2561 18) 34),Z3906⟩,⟨Z935,(R u34 Z1812 34),(R (R Z2883 u55 55) u64 64),Z3985⟩⟩,⟨⟨⟨Z309,(R Z4094 u117 117),Z309,Z309⟩,Z1191,Z2093,Z3460⟩,⟨Z546,(R (R Z1389 u95 95) u123 123),(R u109 Z2306 109),Z3758⟩,⟨(R u80 Z757 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2632,Z3925⟩,⟨(R u18 Z971 18),Z1882,(R (R Z2959 u123 123) u125 125),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4038,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1039,(R (R Z1979 u47 47) u55 55),Z3113⟩,⟨⟨Z347,Z4120,Z347,Z347⟩,Z1224,Z2166,Z3546⟩,⟨(R u80 Z597 80),Z1427,(R u109 Z2362 109),Z3830⟩,⟨(R u80 Z822 80),(R u98 Z1736 98),Z2691,Z3949⟩⟩,⟨⟨⟨Z174,Z4056,Z174,Z174⟩,(R u82 Z1109 82),Z2019,(R u61 Z3187 61)⟩,⟨⟨(R u1 Z426 1),Z4148,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1280,Z2224,Z3616⟩,⟨(R u109 Z654 109),Z1479,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3881⟩,⟨(R u82 Z902 82),Z1790,(R u127 Z2840 127),Z3970⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4075,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1167,Z2051,Z3337⟩,⟨⟨Z513,Z4165,Z513,Z513⟩,(R u82 Z1325 82),Z2258,Z3686⟩,⟨(R u80 Z701 80),Z1527,(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨Z950,(R u98 Z1826 98),(R Z2906 u128 128),Z3992⟩⟩,⟨⟨⟨Z317,Z4099,Z317,Z317⟩,Z1199,Z2106,Z3465⟩,⟨Z551,Z1394,(R u109 Z2320 109),Z3762⟩,⟨(R u80 Z806 80),(R u80 Z1644 80),(R Z2642 u123 123),Z3931⟩,⟨(R u18 Z981 18),Z1905,Z2965,(R Z4015 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z998 82),(R u34 Z1923 34),Z2994⟩,⟨⟨Z330,Z4105,Z330,Z330⟩,Z1210,(R u34 Z2128 34),Z3495⟩,⟨Z558,Z1401,(R (R u109 Z2327 109) u125 125),Z3784⟩,⟨(R u80 Z811 80),(R u34 (R u1 Z1669 1) 34),Z2652,Z3938⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1063,Z2005,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z363,Z4135,Z363,Z363⟩,Z1231,(R (R Z2195 u47 47) u59 59),Z3572⟩,⟨Z615,Z1436,(R u127 Z2416 127),Z3849⟩,⟨(R u80 Z827 80),Z1746,Z2697,Z3957⟩⟩,⟨⟨⟨Z194,Z4061,Z194,Z194⟩,Z1129,Z2029,Z3317⟩,⟨⟨(R u65 Z447 65),(R Z4153 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),Z2231,Z3632⟩,⟨(R u109 Z660 109),(R (R Z1496 u95 95) u125 125),Z2488,Z3899⟩,⟨(R u82 Z910 82),Z1795,(R Z2855 u117 117),Z3977⟩⟩,⟨⟨⟨Z276,Z4080,Z276,Z276⟩,(R Z1179 u95 95),Z2056,Z3395⟩,⟨Z530,(R (R Z1364 u31 31) u59 59),Z2268,Z3706⟩,⟨Z735,Z1538,(R (R Z2619 u55 55) u59 59),Z3916⟩,⟨Z961,(R u98 Z1837 98),(R Z2911 u128 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1010 82),(R u98 Z1938 98),Z3071⟩,⟨⟨Z340,(R Z4109 u117 117),Z340,Z340⟩,Z1214,(R u34 Z2137 34),Z3506⟩,⟨Z562,Z1413,Z2342,Z3794⟩,⟨(R u80 Z815 80),(R u98 (R u65 Z1695 65) 98),Z2673,Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z2009,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,Z1262,Z2205,Z3579⟩,⟨Z621,Z1441,(R u127 Z2425 127),Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),Z1769,Z2757,Z3962⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4066,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1153 u31 31) u55 55),Z2040,Z3323⟩,⟨⟨Z471,(R Z4158 u117 117),Z471,Z471⟩,(R u18 Z1302 18),Z2250,Z3639⟩,⟨Z671,Z1500,(R u34 (R u18 Z2551 18) 34),Z3903⟩,⟨Z917,(R u34 Z1802 34),Z2878,Z3982⟩⟩,⟨⟨⟨Z302,Z4090,Z302,Z302⟩,Z1184,Z2064,Z3445⟩,⟨Z543,Z1370,Z2274,Z3722⟩,⟨(R u80 Z751 80),Z1606,Z2624,Z3921⟩,⟨Z966,Z1850,Z2947,(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4035,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1023,(R u98 Z1949 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z344,(R Z4113 u126 126),Z344,Z344⟩,Z1218,(R u98 Z2154 98),Z3540⟩,⟨(R Z587 u16 16),Z1424,(R u109 Z2356 109),Z3823⟩,⟨(R u80 Z819 80),(R u98 Z1731 98),Z2681,Z3946⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4052,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1103 82),Z2014,(R u61 Z3184 61)⟩,⟨⟨(R u1 Z421 1),Z4145,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1273,(R Z2221 u123 123),Z3613⟩,⟨(R u109 Z651 109),(R u61 Z1457 61),Z2446,Z3873⟩,⟨(R u82 (R u65 Z864 65) 82),Z1779,Z2795,Z3966⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4072,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1158,Z2044,Z3328⟩,⟨⟨(R Z509 u66 66),Z4162,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1319 82),Z2255,Z3680⟩,⟨(R Z694 u16 16),Z1515,(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨Z940,(R u34 Z1813 34),(R (R Z2884 u55 55) u64 64),Z3986⟩⟩,⟨⟨⟨Z310,Z4096,Z310,Z310⟩,Z1192,(R u109 Z2096 109),Z3462⟩,⟨Z547,(R (R Z1390 u95 95) u123 123),(R u109 Z2307 109),Z3759⟩,⟨(R Z776 u95 95),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2633,Z3927⟩,⟨(R u18 Z972 18),(R u109 Z1887 109),(R (R Z2960 u123 123) u125 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4039,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1048,(R (R Z1982 u47 47) u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z348,Z4121,Z348,Z348⟩,Z1225,Z2170,Z3557⟩,⟨(R u80 Z598 80),Z1428,(R u109 Z2364 109),Z3831⟩,⟨(R u80 Z823 80),(R u98 Z1737 98),Z2692,Z3950⟩⟩,⟨⟨⟨Z176,Z4057,Z176,Z176⟩,(R u82 Z1113 82),Z2020,Z3196⟩,⟨⟨(R u65 Z440 65),Z4149,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,Z2227,Z3617⟩,⟨Z656,Z1481,(R u80 Z2468 80),Z3895⟩,⟨(R u82 Z903 82),Z1791,(R u127 Z2841 127),Z3972⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4076,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1168,Z2052,Z3339⟩,⟨⟨Z518,(R Z4166 u126 126),Z518,Z518⟩,(R u82 Z1329 82),Z2259,Z3688⟩,⟨(R u80 Z711 80),Z1528,Z2594,Z3912⟩,⟨Z951,(R u98 Z1827 98),(R Z2907 u128 128),Z3993⟩⟩,⟨⟨⟨Z318,Z4100,Z318,Z318⟩,Z1200,(R u109 Z2109 109),Z3467⟩,⟨Z554,Z1395,(R (R u109 Z2323 109) u125 125),Z3763⟩,⟨(R u80 Z807 80),(R u80 Z1646 80),(R Z2644 u123 123),Z3933⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),Z2966,(R Z4016 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
