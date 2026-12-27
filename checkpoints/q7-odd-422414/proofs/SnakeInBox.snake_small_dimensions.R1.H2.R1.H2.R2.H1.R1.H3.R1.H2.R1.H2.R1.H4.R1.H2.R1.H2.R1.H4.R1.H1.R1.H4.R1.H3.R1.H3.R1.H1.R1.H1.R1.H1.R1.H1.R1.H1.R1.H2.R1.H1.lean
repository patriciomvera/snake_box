import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138552290541646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 66524816023607) (lf 6510338127) (lf 3359035)) (node (lf 14698127507) (lf 139101174472861) (lf 13355992207901063725098) (lf 3285391)) (node (lf 15637749927) (lf 120410416455883) (lf 134156727763122) (lf 113259898847256)) (node (lf 106114751783057) (lf 14564368595) (lf 114852675792889672658419772) (lf 126455514972206))) (node (node (node (lf 92919001391241) (lf 136354072559706) (lf 92919001391241) (lf 92919001391241)) (lf 136902151184565) (lf 827491) (lf 3293509)) (node (lf 4362313745) (lf 4362543153) (lf 139104127639757) (lf 3342709)) (node (lf 129205167038635) (lf 15906480269) (lf 139104664576213) (lf 10469531676)) (node (lf 63225878470707) (lf 1777753) (lf 1007679) (lf 131953610063926))) (node (node (node (lf 14027202705) (lf 131957099724906) (lf 14027202705) (lf 14027202705)) (lf 94905178124558541550665770) (lf 15504007367) (lf 3244381)) (node (lf 10773348927599370633250) (lf 11953940565911115726914) (lf 1892527) (lf 3539325)) (node (lf 15906250925) (lf 62127843434569) (lf 66528440393817) (lf 12482723875)) (node (lf 4094107701) (lf 51133398278219) (lf 3293443) (lf 138550948364346))) (node (node (lf 954862087519248530) (lf 33539064438813) (lf 136905372803303) (lf 3457383)) (node (lf 100616656707719) (lf 1646665) (lf 1085497268139327664) (lf 14362476560)) (node (lf 1433767) (lf 120410953392339) (lf 136904768684216) (lf 15704809578)) (node (lf 65424633258023) (lf 68725987057741) (lf 3211559) (lf 786499)))) (node (node (node (node (lf 10872832134) (lf 15436791910) (lf 10872832134) (lf 10872832134)) (lf 66524816023593) (lf 6510321745) (lf 3506491)) (node (lf 119859250954386) (lf 9298010295745849426076) (lf 15772442795) (lf 3457393)) (node (lf 12416524425) (lf 128656686547147) (lf 68727597867123) (lf 126454038577176)) (node (lf 132503030833297) (lf 14832836821) (lf 139104664395965) (lf 136351119769646))) (node (node (node (lf 5033517067) (lf 15704342624) (lf 5033517067) (lf 5033517067)) (lf 136902151184537) (lf 1892455) (lf 3408207)) (node (lf 6509764625) (lf 106115490054320) (lf 139104396091565) (lf 3424633)) (node (lf 1417261) (lf 12322848423588720623686) (lf 1135043461982863540) (lf 10469769244)) (node (lf 133603213615283) (lf 66526963769369) (lf 8658067577) (lf 105565599039546))) (node (node (node (lf 5570224147) (lf 133057014022256) (lf 5570224147) (lf 5570224147)) (lf 103916399648939) (lf 1044962122311188646) (lf 3440993)) (node (lf 1417385) (lf 14228750536) (lf 62129722695761) (lf 3441023)) (node (lf 1433647) (lf 62128917192781) (lf 66528306077753) (lf 548899)) (node (lf 12416622771) (lf 12765696389844703002698) (lf 3482023) (lf 119859653066816))) (node (node (lf 5972893719) (lf 106115557187765) (lf 136905372803241) (lf 3211625)) (node (lf 127005338427527) (lf 14564270279) (lf 64329148424243) (lf 128652524994576)) (node (lf 35737416622121) (lf 133605361377491) (lf 8389615707) (lf 16643981347)) (node (lf 93696104730988573316399126) (lf 121510733455517) (lf 3408175) (lf 16107044931)))) (node (node (node (node (lf 1122439) (lf 16644751480) (lf 1122439) (lf 1122439)) (lf 136901614297269) (lf 63229100089443) (lf 3408193)) (node (lf 12684861581) (lf 4362592303) (lf 62129722712141) (lf 3359091)) (node (lf 32438747504683) (lf 7315628109) (lf 68727329415221) (lf 136349643374616)) (node (lf 132504104607889) (lf 14832803989) (lf 139104597278908) (lf 12214362166))) (node (node (node (lf 1433745) (lf 16912449632) (lf 1433745) (lf 1433745)) (lf 9150418326558640242840) (lf 13208400238713586335814) (lf 3162451)) (node (lf 319523) (lf 106115490054320) (lf 1974507) (lf 3187075)) (node (lf 4094042157) (lf 14027448519) (lf 8121147507) (lf 131951865233436)) (node (lf 133603213598867) (lf 136903762043081) (lf 8658034801) (lf 119859250413626))) (node (node (node (lf 14161191059) (lf 138554706460786) (lf 14161191059) (lf 14161191059)) (lf 103366643826858) (lf 62129454243881) (lf 3539297)) (node (lf 1368103) (lf 12027628456416746422278) (lf 13577380161132188991568) (lf 83572547584016)) (node (lf 1360121175547961386) (lf 132505178579089) (lf 113643749955258445145505848) (lf 1753251)) (node (lf 12416622741) (lf 1810525) (lf 3391763) (lf 128655746220096))) (node (node (lf 118757524668552) (lf 139100906021045) (lf 1117024664621220008) (lf 3391851)) (node (lf 1384489) (lf 15638143177) (lf 111830139851395719213236274) (lf 138548129792016)) (node (lf 62126769446959) (lf 981902380739747986) (lf 8255332411) (lf 102266258800686)) (node (lf 12349530278) (lf 139103053717661) (lf 3522863) (lf 14362984526)))) (node (node (node (node (lf 1630343) (lf 126458467762266) (lf 1630343) (lf 1630343)) (lf 101717107875993) (lf 133606435250403) (lf 3178821)) (node (lf 990895282651824268) (lf 1581121) (lf 110016824868412175078228012) (lf 3506547)) (node (lf 58827831894059) (lf 14832771277) (lf 112434676543674628493180980) (lf 95667980976156)) (node (lf 32439284441139) (lf 14497276114) (lf 1056887) (lf 12214599734))) (node (node (node (lf 1695919) (lf 131956831289446) (lf 1695919) (lf 1695919)) (lf 67624059232307) (lf 15638257891) (lf 3440987)) (node (lf 1368227) (lf 811075) (lf 1925351) (lf 3416479)) (node (lf 12684992683) (lf 1712209) (lf 7986896951) (lf 11677319203)) (node (lf 8929061900174174208146) (lf 136903761928345) (lf 8657969217) (lf 128655343566906))) (node (node (lf 86321931657363) (lf 35738222026781) (lf 66528037642281) (lf 3342691)) (node (lf 30239724199943) (lf 127008023109831) (lf 16175177961) (lf 100065222246416)) (node (lf 11879702695) (lf 63228026200147) (lf 136904835801273) (lf 1335392)) (node (lf 1499191) (lf 53332555816989) (lf 3227941) (lf 138551351017536))) (node (node (lf 1286291) (lf 106115557138589) (lf 67627280850987) (lf 3539307)) (node (lf 7046832169) (lf 50033081294923) (lf 134706483585203) (lf 100065759117336)) (node (lf 62126769446929) (lf 5973385299) (lf 2072701) (lf 14362722350)) (node (lf 31339772813337) (lf 1135028616763703452) (lf 3424567) (lf 128656685744206))))) (node (node (node (node (node (lf 1204359) (lf 14631485530) (lf 1204359) (lf 1204359)) (lf 66524279136297) (lf 6376087631) (lf 3391803)) (node (lf 1532051) (lf 139100905971869) (lf 13355992207350703931434) (lf 3375473)) (node (lf 12416589993) (lf 129207314784459) (lf 1099011914909499570) (lf 14362542104)) (node (lf 132504104607919) (lf 14832804051) (lf 114852675792889672658288700) (lf 128654538260526))) (node (node (node (lf 110511187435657) (lf 138553095848026) (lf 110511187435657) (lf 110511187435657)) (lf 136901614280857) (lf 860261) (lf 3342661)) (node (lf 6509797393) (lf 96718788228421268288241712) (lf 139104127639725) (lf 3252619)) (node (lf 129205167055019) (lf 8707854109071898132620) (lf 139104664576181) (lf 113260167282716)) (node (lf 102816619602099) (lf 66526963769429) (lf 974911) (lf 133053121708086))) (node (node (node (lf 114910844559497) (lf 133056611369066) (lf 114910844559497) (lf 114910844559497)) (lf 11585104751533025091634) (lf 15504007335) (lf 3318163)) (node (lf 1384611) (lf 1679561) (lf 1695919) (lf 3359103)) (node (lf 12684992653) (lf 62128917192783) (lf 66528440295513) (lf 12483584058)) (node (lf 7852204085) (lf 104576584825608357357961290) (lf 3326211) (lf 12885450816))) (node (node (lf 30238247673875) (lf 68723570860077) (lf 136904835915977) (lf 3506535)) (node (lf 127005875314855) (lf 7047028807) (lf 1990771) (lf 119856431841296)) (node (lf 1450033) (lf 133605092925651) (lf 1121530463204868280) (lf 16107462768)) (node (lf 93696104730989123407855654) (lf 68725987057693) (lf 3162411) (lf 827459)))) (node (node (node (node (lf 1105927) (lf 15705227370) (lf 1105927) (lf 1105927)) (lf 66524816023577) (lf 6510288977) (lf 3522875)) (node (lf 1286173) (lf 9298023808193998979228) (lf 1062978719843958954) (lf 3482023)) (node (lf 15637881001) (lf 1679437) (lf 66528306159701) (lf 128653061865496)) (node (lf 106114751733905) (lf 16443449557) (lf 139104127525053) (lf 138550143057966))) (node (node (node (lf 112711552868493) (lf 16107044960) (lf 112711552868493) (lf 112711552868493)) (lf 136901614182553) (lf 65427989127267) (lf 3440975)) (node (lf 6510092313) (lf 12953551032) (lf 132507057627309) (lf 3449251)) (node (lf 3288703019) (lf 1504253957957607498) (lf 1117027414004367540) (lf 10469810204)) (node (lf 102816619585683) (lf 66526426767385) (lf 8658067569) (lf 12482797626))) (node (node (node (lf 5570453523) (lf 136355548954736) (lf 5570453523) (lf 5570453523)) (lf 12685107379) (lf 1908841) (lf 3473761)) (node (lf 1482921) (lf 1630279) (lf 62129722695729) (lf 3473791)) (node (lf 26941189349415) (lf 62128917192777) (lf 113643749955258445950943320) (lf 1335363)) (node (lf 12685058227) (lf 121510733439179) (lf 3514795) (lf 12885688384))) (node (node (lf 119309428007061) (lf 106115557187757) (lf 136904835670185) (lf 3309929)) (node (lf 127005875298439) (lf 15638012103) (lf 65428660183123) (lf 131951059927056)) (node (lf 26941189333009) (lf 120410953375891) (lf 8389615675) (lf 16644333688)) (node (lf 101167352135846) (lf 139103053766861) (lf 3440943) (lf 16241279043)))) (node (node (node (node (lf 11208302727) (lf 16913186940) (lf 11208302727) (lf 11208302727)) (lf 106115288719529) (lf 106993846205060452603936802) (lf 3473729)) (node (lf 14832607389) (lf 4228341815) (lf 68727060930637) (lf 3391859)) (node (lf 58827026571307) (lf 14027432139) (lf 68727597867093) (lf 138548666662936)) (node (lf 8855301943827497320616) (lf 16443416725) (lf 139104060407996) (lf 113261912113206))) (node (node (node (lf 1695889) (lf 16241279077) (lf 1695889) (lf 1695889)) (lf 9150449853405299277976) (lf 13208400238713586335782) (lf 3293523)) (node (lf 352291) (lf 581699) (lf 1974503) (lf 3219847)) (node (lf 7315267629) (lf 13893198023) (lf 8121147495) (lf 133051376877596)) (node (lf 6863008549520194945170) (lf 119311441666201) (lf 8658034785) (lf 12483035194))) (node (node (node (lf 1466515) (lf 138555109113976) (lf 1466515) (lf 1466515)) (lf 1548349) (lf 66527500755017) (lf 3162467)) (node (lf 30239724216359) (lf 118211393167559) (lf 13577380161132188991536) (lf 85771570872336)) (node (lf 1360121175547961382) (lf 132505178546321) (lf 136905641238745) (lf 14630469667)) (node (lf 16443187381) (lf 53332555817045) (lf 3162391) (lf 131954281152576))) (node (node (lf 118759605084308) (lf 103916399599773) (lf 1925227) (lf 3441003)) (node (lf 3288670247) (lf 14564270217) (lf 111830139851395168316571698) (lf 85772107743256)) (node (lf 62125695688721) (lf 1089988771796639890) (lf 8255266907) (lf 105564793733166)) (node (lf 12282380454) (lf 139103053652125) (lf 3326257) (lf 119860592590926)))) (node (node (node (node (lf 13356032135) (lf 128657491050586) (lf 13356032135) (lf 13356032135)) (lf 136901614297257) (lf 128658297348258) (lf 3195205)) (node (lf 1946361873) (lf 35738222010417) (lf 110016824881924623227781164) (lf 3539315)) (node (lf 58827831861259) (lf 15906513101) (lf 112434676557187076642734132) (lf 100066027552796)) (node (lf 63225610018867) (lf 118761685926086) (lf 1056831) (lf 12214640694))) (node (node (node (lf 113261375783046) (lf 133056342933606) (lf 113261375783046) (lf 113261375783046)) (lf 67624059232299) (lf 128108608643271) (lf 3473755)) (node (lf 1400995) (lf 696387) (lf 1925327) (lf 3441021)) (node (lf 15906218155) (lf 53331750412365) (lf 7986798647) (lf 11678277678)) (node (lf 1482805) (lf 1117012018962530504) (lf 8657838145) (lf 131953878499386))) (node (node (lf 99516339658901) (lf 68723839311931) (lf 108807456308923179341512744) (lf 3359079)) (node (lf 56628540203047) (lf 118211393151111) (lf 16175177905) (lf 102264245534736)) (node (lf 11879702695) (lf 63228026183699) (lf 136905574121688) (lf 1335397)) (node (lf 31339772796967) (lf 68725718605853) (lf 3260709) (lf 13825065027))) (node (node (lf 1532061) (lf 139101174472885) (lf 59930564976683) (lf 3244397)) (node (lf 7046897705) (lf 58829174317131) (lf 133605898215603) (lf 102264782405656)) (node (lf 91880723694654925561987088) (lf 7852433491) (lf 68727329366109) (lf 119858445107246)) (node (lf 66524279136309) (lf 1135028616763637916) (lf 3473719) (lf 131955220676686))))) (node (node (node (node (node (lf 1335431) (lf 1753184) (lf 1335431) (lf 1335431)) (lf 66524279136281) (lf 53332555800657) (lf 3440955)) (node (lf 1794195) (lf 139100905906333) (lf 15906726115) (lf 3408241)) (node (lf 11879653513) (lf 129207314800843) (lf 133605831098546) (lf 119856968712216)) (node (lf 106114751766673) (lf 16443416787) (lf 114852675792889672121417788) (lf 131953073193006))) (node (node (node (lf 900812294115631238) (lf 827488) (lf 900812294115631238) (lf 900812294115631238)) (lf 106115288604825) (lf 893029) (lf 3211591)) (node (lf 6510092317) (lf 106115557171377) (lf 130307900154029) (lf 3375481)) (node (lf 837765199746654370) (lf 1695823) (lf 139104933028053) (lf 14362574876)) (node (lf 100617462112403) (lf 66526426865689) (lf 778303) (lf 136351656640566))) (node (node (node (lf 936845489248239752) (lf 136355146301546) (lf 936845489248239752) (lf 936845489248239752)) (lf 11585104751533025091626) (lf 127008828350631) (lf 3375457)) (node (lf 1417379) (lf 1745097) (lf 1080992568866095278) (lf 3383707)) (node (lf 15906349229) (lf 53331750412305) (lf 66528440295481) (lf 12885426211)) (node (lf 7852236853) (lf 12765696389844770185298) (lf 3350935) (lf 113262583201856))) (node (node (lf 30238247673863) (lf 68723570860061) (lf 136904835915945) (lf 3539303)) (node (lf 100617059360903) (lf 7047159881) (lf 65428794531939) (lf 9664462864)) (node (lf 35737416622125) (lf 118211795902611) (lf 8389615731) (lf 16241279011)) (node (lf 93696104730989123407855638) (lf 105181121517887267174711324) (lf 3326251) (lf 15435874371)))) (node (node (node (node (lf 4764917767) (lf 16107880560) (lf 4764917767) (lf 4764917767)) (lf 106115288719541) (lf 106390194929471084095537232) (lf 3350935)) (node (lf 12684861589) (lf 4362592315) (lf 1941613) (lf 3506545)) (node (lf 15637749897) (lf 6241755211) (lf 66528306159669) (lf 131951596797976)) (node (lf 132504104607913) (lf 14564368533) (lf 139104597410012) (lf 102266795671606))) (node (node (node (lf 112711552966797) (lf 16241279072) (lf 112711552966797) (lf 112711552966797)) (lf 7084382990303170461848) (lf 57731273482311) (lf 3457359)) (node (lf 6510092305) (lf 12953551024) (lf 139104127393965) (lf 3473785)) (node (lf 4094009387) (lf 1504253957957607494) (lf 1135041812513849524) (lf 126454307012636)) (node (lf 133603213631667) (lf 136903762043093) (lf 8658067553) (lf 113262180548666))) (node (node (node (lf 10109185075051545919507) (lf 138554572243056) (lf 10109185075051545919507) (lf 10109185075051545919507)) (lf 12685107371) (lf 66528037642343) (lf 3490145)) (node (lf 1482925) (lf 56630151028807) (lf 62129722499121) (lf 3506559)) (node (lf 34637770743847) (lf 62128917192721) (lf 113643749955258445950943288) (lf 13825761358)) (node (lf 16443154611) (lf 14832853203) (lf 3547567) (lf 12885729344))) (node (node (lf 119309428007049) (lf 106115557187741) (lf 1080992019110232232) (lf 3342697)) (node (lf 6715398561535624495238) (lf 13490512009) (lf 111830139851395719213367378) (lf 133050571571216)) (node (lf 62125695688745) (lf 133605092909203) (lf 8255332459) (lf 16912769148)) (node (lf 101167352135846) (lf 121510733389981) (lf 3457327) (lf 16643981379)))) (node (node (node (node (lf 13355786375) (lf 14630518874) (lf 13355786375) (lf 13355786375)) (lf 106115288719513) (lf 106994141352965631956762658) (lf 3522881)) (node (lf 121506572181645) (lf 4228341807) (lf 68727060930605) (lf 3424627)) (node (lf 58827831877675) (lf 14832738507) (lf 68727597867061) (lf 10469269532)) (node (lf 8855234388183685070992) (lf 118761685926086) (lf 1139544861982818492) (lf 14362787894))) (node (node (node (lf 1433735) (lf 16643981413) (lf 1433735) (lf 1433735)) (lf 1531963) (lf 13208400238713586106406) (lf 3359067)) (node (lf 417827) (lf 614467) (lf 1974479) (lf 3375485)) (node (lf 7315365933) (lf 1695947) (lf 8121147447) (lf 136349911810076)) (node (lf 8929061901273753084066) (lf 136903762043033) (lf 8658034753) (lf 12483076154))) (node (node (lf 1728659) (lf 35738222026805) (lf 66527500754985) (lf 3260771)) (node (lf 56628003282983) (lf 127008023060679) (lf 13577380161132188794928) (lf 10939924496)) (node (lf 1360121175480811558) (lf 941365585509941392) (lf 136905641238713) (lf 14631067738)) (node (lf 12685058197) (lf 53332555817037) (lf 3178789) (lf 133053792796736))) (node (node (lf 118759605084296) (lf 139100906021037) (lf 59930565173323) (lf 3457387)) (node (lf 7046766631) (lf 15638012041) (lf 134706483716307) (lf 10939990040)) (node (lf 62126769446953) (lf 1089990970819895442) (lf 8255266875) (lf 11677491246)) (node (lf 1515577) (lf 1135028616763703500) (lf 3359031) (lf 13825212494)))) (node (node (node (node (lf 84122371432583) (lf 131956025983066) (lf 84122371432583) (lf 84122371432583)) (lf 136901614297241) (lf 133056343859362) (lf 3227973)) (node (lf 4362313753) (lf 4362575929) (lf 139104396091627) (lf 3277173)) (node (lf 90067113590792198824411146) (lf 15906611405) (lf 139104933028083) (lf 102265050841116)) (node (lf 63225878454323) (lf 14497276102) (lf 1007735) (lf 126456051843126))) (node (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 67623924949035) (lf 15638257863) (lf 3490139)) (node (lf 1466531) (lf 696393) (lf 1925295) (lf 3473789)) (node (lf 12685025453) (lf 62127843434573) (lf 2039929) (lf 12214255651)) (node (lf 4094074931) (lf 1117012018828214424) (lf 3162371) (lf 133053390143546))) (node (node (lf 117108525703317) (lf 33539064504349) (lf 108807751456828358694338600) (lf 3408231)) (node (lf 88858040197222780681601030) (lf 127008023044231) (lf 16175145169) (lf 105562780467216)) (node (lf 1450159) (lf 12470512453668838203458) (lf 136905574121656) (lf 15436374118)) (node (lf 65424767508531) (lf 68725987057749) (lf 3309861) (lf 1753155))) (node (node (lf 1794205) (lf 106115557073053) (lf 13355992207901063921738) (lf 3309933)) (node (lf 11879653543) (lf 58829979639883) (lf 134156727894226) (lf 105563317338136)) (node (lf 106114751783085) (lf 7852466261) (lf 68727329366077) (lf 11677728814)) (node (lf 35737953558569) (lf 1135028616360984732) (lf 3506487) (lf 133054732320846))))) (node (node (node (node (node (lf 1335443) (lf 1753189) (lf 1335443) (lf 1335443)) (lf 66524816023605) (lf 6510321753) (lf 3473723)) (node (lf 1794235) (lf 7084401006900703232156) (lf 130307900334251) (lf 3441009)) (node (lf 15637815465) (lf 119860593524939) (lf 2007157) (lf 10201333784)) (node (lf 132504104607917) (lf 14295916693) (lf 139104664527037) (lf 133052584837166))) (node (node (node (lf 900812294652502150) (lf 15435874400) (lf 900812294652502150) (lf 900812294652502150)) (lf 136902151184553) (lf 958565) (lf 3359055)) (node (lf 4362280977) (lf 106115490054320) (lf 139104396091597) (lf 3408249)) (node (lf 1053937981860438178) (lf 44535523139655) (lf 139104933028021) (lf 119857237147676)) (node (lf 133602945179827) (lf 66526963769417) (lf 14093889000144529768510) (lf 138550679928886))) (node (node (node (lf 1204243) (lf 138554169589866) (lf 1204243) (lf 1204243)) (lf 11585104751532957909034) (lf 15503777959) (lf 3408225)) (node (lf 1482915) (lf 1745101) (lf 1974385) (lf 3408255)) (node (lf 15906218125) (lf 62127843434513) (lf 66528306077785) (lf 12886237248)) (node (lf 7852171285) (lf 12765696389844770185290) (lf 3449251) (lf 14362869824))) (node (node (lf 1252013892092182534) (lf 68723839311917) (lf 136905372803273) (lf 3178857)) (node (lf 127005875364007) (lf 14027399367) (lf 64329148555347) (lf 126453501706256)) (node (lf 62125695688749) (lf 133605361361107) (lf 8389615723) (lf 16241680498)) (node (lf 93696104730989123407757334) (lf 139103053766869) (lf 3359023) (lf 15704342595)))) (node (node (node (node (lf 4765048839) (lf 16242098290) (lf 4765048839) (lf 4765048839)) (lf 101717107974297) (lf 1859683) (lf 3375425)) (node (lf 14832345237) (lf 4362592311) (lf 68727060930667) (lf 3539313)) (node (lf 1400875) (lf 7315497035) (lf 68727329415253) (lf 133051108442136)) (node (lf 132503030800529) (lf 16443482325) (lf 139104597409980) (lf 105565330604086))) (node (node (node (lf 1187975) (lf 16643981408) (lf 1187975) (lf 1187975)) (lf 9150449853405433594024) (lf 57731273482279) (lf 3490127)) (node (lf 1335331) (lf 12953518256) (lf 1080994218401956012) (lf 3506553)) (node (lf 7315234859) (lf 1504253957890457670) (lf 1135043461982617780) (lf 128653330300956)) (node (lf 133602945163411) (lf 119311441764505) (lf 8658067521) (lf 14362820666))) (node (node (node (lf 1220755) (lf 136355683172466) (lf 1220755) (lf 1220755)) (lf 12550824107) (lf 62129454243913) (lf 3514795)) (node (lf 98967590600866) (lf 56630151012359) (lf 62129454063665) (lf 3539327)) (node (lf 11142112670088899674150) (lf 114912858316945) (lf 113643749955258445950812216) (lf 1753123)) (node (lf 12685090997) (lf 120960977617098) (lf 3383707) (lf 126456722931776))) (node (node (lf 101165338624136) (lf 139101174472891) (lf 1117020816129196200) (lf 3359083)) (node (lf 8486285992611741450374) (lf 14564335817) (lf 111830139851395719213367346) (lf 136349106503696)) (node (lf 35737416622097) (lf 1089990970954121427) (lf 8255332443) (lf 100067235512366)) (node (lf 12349530290) (lf 139103053766813) (lf 3506479) (lf 16912449603)))) (node (node (node (node (lf 1368199) (lf 14630559834) (lf 1368199) (lf 1368199)) (lf 136902151184567) (lf 106994141370980030466244642) (lf 3547567)) (node (lf 121508719730837) (lf 4228309039) (lf 110016382146554406048989228) (lf 3473779)) (node (lf 32438747488267) (lf 15906480331) (lf 112434528969722038816768052) (lf 10940022812)) (node (lf 1466419) (lf 118761685926086) (lf 1056891) (lf 119858981978166))) (node (node (node (lf 1695879) (lf 128658296356966) (lf 1695879) (lf 1695879)) (lf 33539064487979) (lf 13208400238163494748198) (lf 3391835)) (node (lf 811043) (lf 680003) (lf 1974447) (lf 3391869)) (node (lf 11879686315) (lf 1695943) (lf 7986896999) (lf 138548935098396)) (node (lf 8929043885775664726162) (lf 136903762026649) (lf 8657969249) (lf 126456320278586))) (node (node (lf 14161436819) (lf 35738222026797) (lf 66528037642313) (lf 3309923)) (node (lf 56628540153895) (lf 118210990497927) (lf 13577380161131920359472) (lf 95667175669776)) (node (lf 97318524510375) (lf 1728595) (lf 136905641107641) (lf 786467)) (node (lf 16443220149) (lf 68725987057755) (lf 3195173) (lf 136352327729216))) (node (node (lf 972878684850651272) (lf 139100906021021) (lf 59930565173291) (lf 3506539)) (node (lf 3825606697) (lf 1663051) (lf 134706483716275) (lf 95667712540696)) (node (lf 62125695639569) (lf 1744981) (lf 8255135803) (lf 113261375242286)) (node (lf 35737953558581) (lf 995415378645057692) (lf 3408183) (lf 126457662455886)))) (node (node (node (node (lf 92919001325703) (lf 133055537627226) (lf 92919001325703) (lf 92919001325703)) (lf 106115288703129) (lf 133056612294818) (lf 3260741)) (node (lf 6509797401) (lf 4362575921) (lf 132507057873101) (lf 3309941)) (node (lf 102816082665643) (lf 14832738445) (lf 136905641320629) (lf 105563585773596)) (node (lf 32439284424723) (lf 14430126278) (lf 1007711) (lf 128655075131446))) (node (node (node (lf 11879456905) (lf 138553901154406) (lf 11879456905) (lf 11879456905)) (lf 11584834534455804051498) (lf 15638257831) (lf 3539291)) (node (lf 1859747) (lf 696397) (lf 1892559) (lf 3506557)) (node (lf 11879686285) (lf 53331750412361) (lf 66528440393833) (lf 12215148598)) (node (lf 7852171315) (lf 1794139) (lf 3187075) (lf 136351925076026))) (node (node (lf 954862087250813074) (lf 68723570860085) (lf 108807751488355205353373736) (lf 3424615)) (node (lf 100617059377319) (lf 1035941177416278150) (lf 16175145137) (lf 113259361976336)) (node (lf 11745452199) (lf 12470512450370236071954) (lf 136905573990584) (lf 15704342563)) (node (lf 65424767508519) (lf 53332555767837) (lf 3326245) (lf 14630469699))) (node (node (lf 12550643859) (lf 139101174472877) (lf 13355992207901063921706) (lf 3342701)) (node (lf 12416524455) (lf 58829174300683) (lf 134156727894194) (lf 10201096216)) (node (lf 106114751783081) (lf 7852499029) (lf 114852675792889672658419804) (lf 11677769774)) (node (lf 35737953558553) (lf 6510338139) (lf 3522871) (lf 136353267253326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df242ac3690729 0x126242bc6e502e6 0x5e43b94859884a 0x5c436e485b82e6) (w 0xca242dc85b0dae 0x10c242ec3430802 0xe6242fc2b30572 0x218e0f7886189f2)) (q (w 0x219605880b70865 0x10c2433c2ef0591 0x1b1432d48698a66 0x21b635585ea90d7) (w 0x21be413844d105d 0x1c32438c3a90e11 0x21ce425882b0752 0x209a30ac5cd0c29))) (q (q (w 0x1aa2438c83d10e2 0x1aac34348758d56 0xecc16448778d52 0x179e36285e690f3) (w 0x21ee148828f0edd 0x21f635486ab0c91 0x21fe22685330a95 0x22062e786c30b4d)) (q (w 0x220e2e386a90a9d 0x1b0a442c6c50c89 0x21ac35248878d8a 0x14cc226887f0862) (w 0x180636286009113 0x1982445c0ad0dcd 0x223e21b888d8b92 0x169c443c8870d49)))) (q (q (q (w 0x14cc449c87f1123 0xc1618283ce912b 0x1c2a44bc0ab0e05 0x1b1434148998156) (w 0x1ba244ec6c31137 0x1a8c33d489f815a 0x228e24c85d91143 0xb0424c88a10c39)) (q (w 0x228606d814e8933 0x1cc2452c5e70d05 0x169a453c81d07b2 0x96439848a98d9a) (w 0x15cc2ba87b09157 0xa34147878c915b 0x22c62998808915f 0x2042459c3ff1005))) (q (q (w 0x22cc40248b19162 0x204429a87949167 0x14cc29a879c916b 0x1e9429d883c916f) (w 0x4640a848b7916e 0xa4414687709173 0x2f40d880089177 0x22fe10081e2917b)) (q (w 0x14ba460c25b0545 0xbbc1ce48c383a6 0x226c32d48c585ce 0x154443b84d28cb7) (w 0x14cc2d4848f089a 0x111e223839c90ef 0x163a463c1c90365 0x1402464c1390276))))) (q (q (q (q (w 0x87c06748cb8a3a 0x233e233855a919b 0x1e4a468c7510011 0x22469c76f0072) (w 0x1db400448d58e7e 0x23661d9807091af 0x18b246dc64f0c99 0x2376365862d8d16)) (q (w 0x18ba46fc18d055d 0x17be2f7862f8c9e 0x1842470c5c70bf1 0x18d2471c6b70d72) (w 0xa0404c48e58d8a 0x1ec42b487c091cf 0x172e2e5860891d3 0x18f2475c6b90c05))) (q (q (w 0x16ec3d945cb8b96 0x16bc41848ed8f52 0x20542dd87c891df 0x1d563aa800891e3) (w 0x22479c8e50d69 0x1d6400448f58e8e 0x23e63a1800891ef 0x4f414448fb80f2)) (q (w 0x23fe15582af11fb 0x177c16085c50c45 0x1b2636485a69203 0x164c481c1410559) (w 0x894466490584fe 0x21e61d78878919b 0x54c483c5c90bd9 0x242e20088049213)))) (q (q (q (w 0x17d2486c0850011 0x65c12145f58d8a 0x135c2e6868e921f 0x1ffc29a87929223) (w 0x245634586ca9227 0x1ba2f6c5a70bda 0x17342f84917842a 0x246e0be82ac9233)) (q (w 0x804408491d84fe 0xb2248fc7c70f2a 0x1ae435b492187d6 0x24961da855e9247) (w 0x20ba493c101019d 0x24a63cc87cb0402 0x1de4134817f019d 0x24ae09e87af0ea2))) (q (q (w 0x9ac137876d1199 0x24be0be80ce925b 0x2332498c76d0f16 0x24ce3c6873f04d6) (w 0x233414b817d0ee1 0x160a49ac7430f1a 0x5fc3c549378aca 0x1d4406749319262)) (q (w 0x24e630c82c08ea3 0x233405d80bd04a1 0x1db63b680ce919b 0x33c49dc27f0559) (w 0x8943a189350f82 0xa5c4984743843e 0x17142ef493d8f4e 0x20c47a45c58182)))))) (q (q (q (q (q (w 0x157a49fc7a90bbf 0x5fc49749418a3a 0x158428f8926925f 0xaaa493c0b90abe) (w 0xdac1cc494384de 0x2e405e81f2928b 0x21c0418754928f 0x252e14b87729293)) (q (w 0x25363eb85310fa9 0x253e3c785350fad 0x25463cc8535105d 0x17da451c8a30181) (w 0x7a4121895391d6 0x255e28e84fe92ab 0x19144acc6c50c4d 0x18da4aec32d12b7))) (q (q (w 0x16a43eb46378d72 0x14742ad495f8b5e 0x16c42dc87d692c3 0x16b42d4882e92c7) (w 0x16c42db882e92cb 0x1f2c2d987d692cf 0x16ec2da882e92d3 0x16cc3d2496992d2)) (q (w 0x24bc49d496b8f32 0x1d64418877d019e 0x17e643685f88eb3 0x9fc436c1870559) (w 0x2e405e81ec9277 0xe4404b806092db 0x72c0f6409783aa 0x56e4b6892f02b6)))) (q (q (q (w 0x22b43dc85771035 0x1edc12c872c915b 0x25b62268434925f 0x224b7c73b0011) (w 0x23c0304947928e 0x224b8c04f0722 0x16cc41e474d8e9a 0xd941cc4973904e)) (q (w 0x2e40774975875e 0x25de29b880e81df 0x259c41585b31095 0x9a40d1825092cf) (w 0x17262e4868892f3 0x1ca441883db1029 0x19be362866e92f7 0x25f613281190489))) (q (q (w 0x25fe06480cd0461 0x1a424c0c6ab0d29 0x33411746918d8a 0xdc00446c58192) (w 0x1e5c06d88189307 0x1b8c05687c8930b 0x43c0cb8250930f 0x262e0e782889313)) (q (w 0x1aea4c6c6a50aa1 0x171e35485830b8e 0x78a354c9230d4d 0x68408c81550bf2) (w 0x100c40a45f98b4a 0x1ac42de498f8fea 0x264606080010baa 0x1b8a4c9c50b0a9d))))) (q (q (q (q (w 0x26560438949005e 0x1a924cbc6b90d25 0x552348c4ef0d22 0xfc03749998232) (w 0x1824cec2af1337 0xbcc012438d871a 0x26860548702933f 0x268e068819703d5)) (q (w 0x16f62df85bd0001 0x1a122dfc8830d75 0x142427848839246 0x269e04288f6934b) (w 0x180c4d4c6b90bd1 0x7fc10087108c07 0x1efc08c87889357 0x1dbc1008772935b))) (q (q (w 0x26c60528722935f 0x10043fe49b38f8a 0x10043c949b5905a 0x100441849b78f32) (w 0x10043f949b99002 0x91a4c7c98f07fe 0x26ee2d2859f0342 0x182a4dec0db02a9)) (q (w 0x36c21b45cd8b9a 0x107605f841c8c17 0x1ad24dfc25b0f89 0x226c31349c18c02) (w 0x226e4a981e28c4f 0x13ca4a9c49d0b19 0xf9c49049c38342 0x1fc24e2c3cf1243)))) (q (q (q (w 0x16944de490b9216 0x271e1c5852a937b 0x16422fcc0db0bf1 0x26a434949c9839a) (w 0x272e34586748d27 0x16324e6c4830c0e 0x14aa4e7c59303ae 0x27462c9858d03ae)) (q (w 0x12024e9c1a10485 0x1ae433849d58232 0x1d324ecc5f713af 0x163a4edc8f70802) (w 0xaa24eec48d0a0e 0x12342c949df8426 0x1a54355867293c3 0x1a56276847d0ce7))) (q (q (w 0x5424f1c5cd0481 0x2a437048a5914a 0x19c64d4867093cb 0x1cfe39f8983136d) (w 0xdc47b83ff0ea9 0x36c0f14983931e 0x279e1c785929353 0x27a641384010fed)) (q (w 0x1ac431849bd937a 0x141c2a746318c32 0xdc01c896e93d7 0x27be137859093db) (w 0x27c63c2816f0dd5 0x27c24f9c14902e2 0x123c2c249f190b6 0x27de29784fe93eb))))))) (q (q (q (q (q (q (w 0x13524fcc2050fad 0x1aac32f49fb891e 0x3bc07f81ee8cbf 0x27f600d839e8d57) (w 0x23d24ffc3890591 0xe72500c7c5006e 0xba41cc4a038036 0x1f1a503c2df140b)) (q (w 0x4f41434a09873e 0x283606482329417 0x283e24584b90839 0xe7c200836b1401) (w 0x1f2a508c7c70f96 0x284650887c907fe 0x7ca509c3830591 0xb6c4864a1580a6))) (q (q (w 0x1f141ff87c90e8e 0x1f1c50887cb0802 0x24362fa86828e8f 0x112c508c5070ab5) (w 0x157c085846c942f 0x41c2b04a198ab6 0x17c648885f09437 0x14c488c6ab03e5)) (q (w 0x1bd637a8008943b 0xe5250fc163055d 0x73c1564a218706 0x1a1c26b4a23855e) (w 0x173c35a8584944b 0x6cc0e582aa8b9f 0x12f420d4a27918e 0x67c4c84a298982)))) (q (q (q (w 0x75c2974a2b8332 0x30c00445898b12 0x28b60ae82ac8187 0xab415581030461) (w 0x28c613e8098945f 0x1572519c1ad03e5 0x26ea51ac1f50896 0x24040604a378c06)) (q (w 0x28e609e82aa9203 0x12e44044a3b855e 0x163251fc80b147b 0x41c0ca4a418716) (w 0x290e157855d1476 0x20a2522c51d0b19 0x1f62523c7f90802 0xfea524c5ad0b76))) (q (q (w 0x1a321fcc3f9058e 0xda41cc43fb8c9e 0x293643c839c9497 0x156a527c38f09f9) (w 0x157a528c46b0762 0xe7a529c55b0216 0x16443c54a05940a 0x295e0d6850494ab)) (q (w 0x20aa0d2c1a503dd 0x221c2a74a598b76 0x14c428488878b4e 0x297631b86c694b7) (w 0xf5c52fc5a70786 0x1632530c3ff0b5a 0xc241e74a63828a 0x73427c852a8613))))) (q (q (q (q (w 0x21ec2dc85a694cb 0xf0c2e7863494cf 0xcac4ad840c8b9f 0x11f24adc3430c6b) (w 0x9a534c567091e 0x56084801505da 0xf0c33a868b0c75 0x9a33ac2fd0906)) (q (w 0xe7a535c0450022 0xf5c1e34a6d85b2 0xfec3264a6f8ad2 0x29c60ba84d287f7) (w 0x1342539c1ad09fd 0x29c253ac44f0696 0xda43bd4a7188b2 0x141c0cb850094ef))) (q (q (w 0x1dcc11380ce94f3 0x29f61a184d094f7 0x1e1253fc18b055d 0xa041554a818686) (w 0x2a1636385a69507 0xf643c582770e31 0xf5c52a8a8787ae 0x2a2610c81f094ab)) (q (w 0xf4452a40e181c2 0x2a2e13682aa94ab 0x2a3635b86b90d8d 0x2a462bf8a8f8b4e) (w 0x1bda311c6230581 0x24543304a9380e6 0x1e1422688690b4e 0x238e47185848cc3)))) (q (q (q (w 0x13f248ac0ab0ee5 0x103254ac38b090a 0x10c2361c6c3110a 0x11341a184d10cb6) (w 0x169c54685848cb7 0x2a362e686ce910b 0x17fa54bc5a7048e 0x79436785ff8c2e)) (q (w 0x2a541cc46178b4e 0x2a6601786d6952b 0x90a54aca950ef1 0xfec2064a9b84ca) (w 0x7d415743fb89a2 0x2a7e08582ae953b 0x103422583a10ac1 0x12ec3bb834309a2))) (q (q (w 0x14ec5338773044e 0xb7c1ca4aa18ede 0x2a961d083989547 0x12ec3bb8343081a) (w 0x1adc35c86470ef2 0x16ac27e85070afe 0x86c2b04aa78f16 0x12342428aa69553)) (q (w 0xffc2b4849f0f0a 0xb24250878b07ae 0x299c53d4aa7952a 0x193c2ae86cd0392) (w 0x10341fd864d0896 0x1e1439d8a190742 0x19363c0876f0a76 0x15741d0844b07f5)))))) (q (q (q (q (q (w 0x1df2366ca190436 0xf3c3bd4a67954e 0xb2418e831714ce 0x13e43264a67952a) (w 0x2a82326c7850b6e 0x1ae436386470d0a 0x147c2bf80cf0d6e 0x1a162db873b0a0e)) (q (w 0x1a14242864d09fd 0x123425d87770686 0x19363c2878114ce 0x13e40d386cd019d) (w 0xe8420646858b6e 0x1ae40f689270c8e 0x15fc06786b70436 0x1a1427f85070a3e))) (q (q (w 0x121425d87770686 0x16dc533848d0e76 0x15a41eb864d0f0a 0xffc25084a50f16) (w 0xb241b18778894b 0x129653384a50c9b 0x1a24345863b0789 0x12ec3bb834309a2)) (q (w 0xf5c2b485b707fe 0xd5c24684a10f16 0x12943c4844d14ce 0x19343c087850efa) (w 0x127c32644a594ce 0x1de224fca67094a 0x299c24f877b06d2 0x129644e85a6893f)))) (q (q (q (w 0xb0432986b10c31 0x193622688688c33 0x127a342c21303d9 0x69c27f449f8972) (w 0x187416046898a3e 0x1344441857e8c3b 0x15062a185410d17 0xe7a35bc21703e1)) (q (w 0x1cec00486c78032 0xc16f839e8d9b 0x2452366c4bb0d9a 0x41c157489d842e) (w 0xfcc04f8718924f 0x1bda533c51d0b1a 0x155c0f74a7b813e 0x2a86080846c952b))) (q (q (w 0x1b343bc4aa783e2 0x188631082c08d9b 0x14ba555c40f09f9 0x2ab627e8505039a) (w 0xe7a512c1331449 0x6416f4aaf8596 0x126609984989563 0x141c206887d0a95)) (q (w 0x21f62c9858f07a2 0x22361c6c30b4d 0x1c6436b8079005e 0x1cee39d80a5015a) (w 0x18c41604ab38ee6 0x2ad605287728c63 0x18f255bc3ad0731 0x2a342d3463d8c9e))))) (q (q (q (q (w 0x9fc55a87188c9f 0x224e4498784951b 0x19863c085330cc1 0x224e3c085331125) (w 0x1dc255ac3990ef1 0xf9c2c64ab98526 0x193e32782429577 0x2af63c0864d0f09)) (q (w 0x21e455fc0ab0ded 0x2b0e2c6878a9583 0x902562c3d107ae 0x29741e24ac7832e) (w 0x42c1544a5d8b4e 0x2b2e16c83949593 0x1b32566c9c10b05 0x23742d346cd8972))) (q (q (w 0x2b3e165832c91bb 0x106a568c2170abd 0x2f40dc441b817e 0x3b605c80ec8373) (w 0x6da20fc0bf083d 0x2ec09241b7817a 0x49e05d8126824b 0x6ca0dac0bd0369)) (q (w 0x2f446341b3817a 0x27c614c89f0918f 0x1622514c0bf1451 0x16e452c4589871e) (w 0x21fe2d8887e94b3 0x146222dc42308b5 0x108c22e4519884e 0x117e211845e88bb)))) (q (q (q (w 0x145a28dc4270a35 0x2c406e4517884e 0x376212849a8163 0xd7224bc425092d) (w 0xadc1af435d856e 0x476059811c86bf 0x1052168c2b305a1 0x2dc2094415816e)) (q (w 0x105e05b84168827 0x29ba24dc2151265 0xa34460493387fe 0x22262d888889183) (w 0x233245fc28f117d 0x85449a492d925a 0x264e2988992926b 0x25f2513c0bd144d))) (q (q (w 0x16dc4ad497d8ad6 0x29862b48a6092b7 0x25523a1c2150e85 0x14ec2fc49558526) (w 0x173e2b485ce8bf3 0xfea32dc5b70cb5 0x16cc43e43fb8b6e 0x17062e0800090fb)) (q (w 0x132000c5c30001 0x1754060404d8ba2 0x17462eb80c08b87 0x3022eac5d90181) (w 0x177406045d78bb6 0x176630d82c08183 0x169a160c61f0581 0x1b2c2d345db8d9e)))))))) (q (q (q (q (q (q (q (w 0x13635c804c8b4f 0x174a2eec6b10ca5 0x1ac42f145d38d62 0x174635985d08bc7) (w 0x17522ecc6b30bb1 0x1a8c30e45d58d46 0x187634086548c37 0xb022ebc6810bad)) (q (w 0x190c31942c18d02 0x170632185c08c3f 0x1792310c6430c41 0x18342f945e58c1a) (w 0x630680008be7 0x2205cc0b90011 0x2fc00440c7818e 0x2be0578008817f))) (q (q (w 0x2205dc0bb0011 0x31400440bd817a 0x18363a58008818b 0x22319c75b0011) (w 0x1d9c00446438eba 0x19563b180088ca7 0x22340c7170011 0x1d8400446a38ed6)) (q (w 0x2636a80088d63 0x33a002c005019d 0xae420a4007800e 0x104e15c8412819f) (w 0x33a20ac2b9082d 0x108420940cf8842 0x105621084148827 0x230220bc38514c9)))) (q (q (q (w 0x14d445f46b38b5e 0x1b2e13788cc8d73 0x25f20adc2a502b5 0x10044ad46cf852a) (w 0x196e299865a8dab 0xdc22a0c5b10a81 0x1c5e02b80bd05ba 0x1dba3a5c6370c51)) (q (w 0x1d6e1498773042e 0x13fa3aec41b09f9 0x1405e476180ae 0x13f43b083708ec7) (w 0x1d9e2aa82a88ec3 0x14123b5c383149d 0x169a45fc4ff070a 0x1e0c3c28a691396))) (q (q (w 0x23360a284ae9183 0x23cc1e3495b8b22 0x9941ed858512fb 0x299613e82ac949f) (w 0x2aaa537c6371509 0x103c23e4aab86ae 0x141256ac66f15a7 0x432c4ad7881e)) (q (w 0x2b6e441858095b3 0x25ba56ec4bf0eed 0x61c56fc007000a 0xaac1568225043e) (w 0x2b8e1ab850095c3 0xd5c56b4ae5832e 0x123c4424ad7832e 0x7ba442c7830f0a))))) (q (q (q (q (w 0x123c5274ae7835e 0x2ba64eb847c949f 0x7b2575c26f0b25 0x290c0ca84f901fa) (w 0x28ee10b82af1476 0xe7a576c36d073d 0x12cc3c24aef85ba 0x2bce12982ac95e3)) (q (w 0x1ad42c14af582c6 0x2be625c878295ef 0x1a6634c863d0789 0x18a257dc1f50555) (w 0xbf42e74ae995d2 0x89c56f4afd891e 0x58c54e4aff8442 0x2c06316832e953b))) (q (q (w 0x1d6e3b888bb0eb5 0x160c54d84e90789 0x1344313832889d3 0x2c1649682aa9607) (w 0x2a4a583c2770b21 0x2a4e3b981f50416 0x153a584c1f50551 0x188433545c78b8e)) (q (w 0x125c310867c8cd7 0x25bc00e80709617 0x2a7e0838a9e803b 0x2c3624a84931201) (w 0x1524157816309ad 0x4f40ca454983ea 0x1542587c2af0556 0x152c34186a50a92)))) (q (q (q (w 0x94c15545498d4a 0x2c4e042896e9623 0x2c560c3826b0559 0x134258bc4a509a1) (w 0x256c2c64b19891e 0x14942c6495b8a4a 0x13a61ed84e89637 0x65250bca1709ad)) (q (w 0x14245614b1d8426 0x260431c4ac38a0e 0x2c8610a82aa963f 0x2c8e04c804f00bd) (w 0x2b142c8849f1199 0x2336164852107a2 0x1e0c592c2fd078d 0x1de41b186cd164f))) (q (q (w 0x2334206864511ca 0x1e141a187870592 0x22a4317832a9653 0x1c5c0f94b2b8686) (w 0xe64223c447073a 0x1e1459585350ede 0xbf43c48893058e 0x2be43bd8b290ef6)) (q (w 0x1ddc3c488930ef2 0x1e0c17e832a8e2f 0x236c2068ac50942 0x1e141a188a90c5e) (w 0x2cbe165839c965b 0xd0c562848d1606 0xe52598c2fd0f0a 0xf0c1658b3386ae)))))) (q (q (q (q (q (w 0x25644728b3590ba 0x2cc42068645166f 0x2be43c2834305fa 0x14cc3bc853f0f02) (w 0x2ca438b8507165a 0x1c5e3bd87770f12 0x120c23e812f01b9 0xa0443189ae825f)) (q (w 0x7d42538ac50b26 0x2ca61ec871907a2 0x2b1427e848d15a5 0x2ca4164852106c6) (w 0x2ca61ab839895a7 0x275c5698b318786 0xbf454288870c6e 0x2afe55f877295a7))) (q (q (w 0x1e02318c63106bd 0x2cee2998b398966 0x1e0a569c78715a6 0x1e245698b3d8962) (w 0x1d76259875c95a7 0x254c25382c906c6 0xf0a4a9c3d1158a 0x1e0c59fc35705fa)) (q (w 0x2a1425886370732 0x12cc3c085331683 0x141c3c4877712a6 0x1ddc38b877915a6) (w 0x1c5e3c3878b0ef6 0x254e1e88a870b25 0x163413780971525 0x1134283887d0aa2)))) (q (q (q (w 0xdb425c878110fe 0x103432488750ef2 0x127c3c487850686 0x127c4a984b10d9a) (w 0x15dc2b987710f06 0x1dec3bb87170b3a 0x297a04bc7870f16 0xd0c195471785fa)) (q (w 0x94c095824490fb 0x29542c880c10ee2 0x1ce43bf85070a1a 0x13b252ac3d10ade) (w 0xbf42098a550782 0x115c310865710fa 0x134426a844d08b2 0xf4c1ea87750efe))) (q (q (w 0x26042ed85cd0686 0x1a0c454862f0d92 0xf062b785311102 0xe4c44382811525) (w 0x2b144e88ac30b26 0x138c1e0848d0727 0xf442b787890a62 0x2ce252ac3d90e32)) (q (w 0x15bc246847d0822 0x138c1c94a5f85fa 0xf442b787890a62 0x1e0a1c9c3d90e32) (w 0x275c1c9849d14be 0x15bc3c48531150a 0x1ddc3be8a550f0a 0x295646d840c8727))))) (q (q (q (q (w 0x116a361c3430d85 0x139c443854b01f6 0x14c436488750822 0x186c334867b025e) (w 0xbf438b83590bb2 0x14c42b78a8513ae 0x103419f833b167a 0x1dd43bf88a911b6)) (q (w 0x14c42b786c30f0a 0x1ddc3be83930f12 0x1dec3be80970f16 0x2a1431b8b24812f) (w 0xf1a097c56f01f7 0x2ca4276433b8ade 0xbe431086570826 0x151c226812f0676))) (q (q (w 0xe9c3ba877f09a2 0x18dc36489810746 0x14c44408683150a 0xb22097c3430ade) (w 0xf121acc3f107e6 0x116e1cc839386ae 0x116a273cb290e2d 0x2a1e542845b8c6e)) (q (w 0x2b4e2988a938ade 0x9ec157822515bd 0x1dcc156827f1687 0x113426b873b02c6) (w 0x101c5694b458686 0x2b4e3c487790ef6 0x1dbc1cc8363088d 0x2a1c29985350f02)))) (q (q (q (w 0x2ac41ce44478ef6 0x15cc3c184b91563 0x1e243bc877b088e 0x25c2038ad30f0e) (w 0x15bc45440978efa 0xd5c1cf44478a62 0x2174569c3c30596 0x1e0425c878305fa)) (q (w 0x256436185330ef2 0xd0c206864511ca 0x1e143be83a1168f 0x171433f4b498f12) (w 0x70c07b88a29697 0xfec2a884d70266 0x1e04451c87f089a 0xe04164830b0972))) (q (q (w 0x16742b987830d9a 0x19242e488751692 0x1ce43bf840d0c96 0x1e141a183a10f12) (w 0xf043be4b498efa 0x2d363bb87850f12 0x1234562838b13a1 0xf443be84e3169a)) (q (w 0x2d3e5958784969b 0x195c43e80cf15d1 0x25641954ae98c42 0x115c2688b518d06) (w 0xbf45a7853315d2 0x123424f87830ae6 0xd0c3c487750efe 0x2be25a7c7870f0a))))))) (q (q (q (q (q (q (w 0x15dc5958b5385fa 0x1dbc0718a889657 0x224c56f8b2b0a6a 0x141c29182850aee) (w 0x254c56285930ee2 0x233416383bd169e 0xf6438c8b4d0f0e 0x2d241e883d507a6)) (q (w 0x1ddc3c4877d0f0a 0x297a466c3a10f16 0x12743c18a8513ae 0x29061c48a4094bf) (w 0x2a1431b84b1164d 0x2cf2544c7891676 0x23343bb8a890ae6 0x297a544c77b012e))) (q (q (w 0x274252fc56f0a62 0x1e242718a5f1482 0x1dcc560877894bf 0xb2429085910502) (w 0x2b063c58787094e 0x3040f78115158d 0x81c2a584530c42 0x173443a81f5135e)) (q (w 0x14cc2ed86c9110e 0x1dcc07887810f06 0x15dc56f84b30962 0x148c12982850502) (w 0x2b142c987710a0e 0x297c3c38ac112a6 0xf541e983d90e32 0xe844668a8907a2)))) (q (q (q (w 0x1ce43ba877f012e 0x1dec3bb87890efa 0xa0448a40978f16 0x81e1408ab2822b) (w 0x116426b80f70a99 0x1534226841288a7 0x3040de81c109de 0x124c310865708a6)) (q (w 0xe8c2bf8937092a 0x21d449185c9074e 0x2a142d386c31302 0xd0c29885090d92) (w 0x245625c8780919b 0x23344d7c48f0afd 0x2a1449183d70a12 0xc9404b4a5f8a62))) (q (q (w 0x1e2452f8a89877e 0x2b063bf87750e72 0x13b2097c3a1025d 0x1e0420982d51666) (w 0x4cc26b844d0a8e 0x188433d865710b2 0x14c43ba877f0c36 0x2cd2563c3a105c2)) (q (w 0xe841a18ac705f2 0x2b1e3c487790746 0x18bc56382fd0675 0x297c36489810c7a) (w 0x2b043bf87750e72 0x1b0c3bc812f088e 0x1e2429885a70b92 0xcee14082ac825f))))) (q (q (q (q (w 0x138c4e8848d0781 0x4bc1e88ac1058a 0x1ce43c48a5f0f16 0xe72097c77f0eea) (w 0x2b843b943c185aa 0x12c43c24a5f8e76 0x125a563c7831583 0x2c9456344978cf6)) (q (w 0x1e24223863d025e 0x2b1e0c882ac8cf7 0x1dcc36b87190502 0x2c9e05580a9013e) (w 0x81c52f4b2b8dee 0x1c643c58b2b0f16 0x1e1433d83d707b2 0x113448a412f825e))) (q (q (w 0x17243c184d10cf7 0x297e1a185a709ce 0x12e459ecb450f01 0x139c2e48783168b) (w 0xea437b83a10b4e 0x1e243bc87850f16 0x1e041e08a889693 0x1de41d08b490a66)) (q (w 0x7ec2a64a898f12 0x3cc05880c10a2a 0x1134167843309ae 0x1ce43bf87810cc2) (w 0x172436488750cbe 0x105425c87850b4e 0x176431085e10cae 0x1e0c52f84950926)))) (q (q (q (w 0xe843ba877f09ce 0x4bc3bc83a3074e 0x2a243c283430f12 0x1e042478af88163) (w 0x2a2405885330a82 0x2c63c283430f12 0x894273c21f15bd 0x2c41d08b408a83)) (q (w 0x239449945e18ef2 0x178252fc57f0d6a 0x2c605887891676 0x1e222f0c2fd0da9) (w 0xf1a058c0b1168e 0x1e0a544ca850c6e 0x2c45604b4781f6 0x10645564b47968e))) (q (q (w 0x2d36289857e9693 0x2c43c28b3b168d 0x2d1e20380b18f12 0xd0c3c08b530655) (w 0x70c28c4b4f8f0a 0x113443f8b558aa2 0xb84160869d169e 0x22a443a862f012e)) (q (w 0x1dd43bf87850d92 0xf541df8789064a 0x4bc05883d707a6 0xd8c27e4b4f968e) (w 0x2d662598b4e96af 0x152a5abc52116ad 0x8c03a4b5596aa 0x82c37b8b5b8766)))))) (q (q (q (q (q (w 0xac25aec1f50ee6 0x10241944b5f8502 0xb0434e8b55085a 0x11f45ab82c905c2) (w 0x129c3c1841b05fa 0x1dd43bf848d093a 0x1e2c1e983d50f0e 0x275c364887507ae)) (q (w 0x1e04454862f150a 0x25c5ae86d68583 0x221c3b98789015a 0x164c56282810a0e) (w 0xc945a78b590582 0x1c641e883bf0f12 0x2c41eb878b07b2 0xb063bc8b47025e))) (q (q (w 0x2be2216c7891676 0x1dd43bf878115d2 0x2be629184fe95d3 0x2d4c5744b47834e) (w 0x25c246878105c2 0xf5409783bf064a 0x14cc05883d707a6 0x10b43c287890582)) (q (w 0x25c1038592812f 0xf5c1ec878b0e32 0xc2204bc0b107a2 0x2c64e882c70962) (w 0x1b5c0c88b4315c1 0x1bdc05280a30ee6 0xe144e8412f964e 0x2b7a058c0b10b1a)))) (q (q (q (w 0xabc103c27b0316 0x1dcc36b89050556 0x2b7a160c0a50146 0x19041f2442d8506) (w 0x21e41cc43e58c36 0xf3c1b5896e8c37 0x2b8603e87188c83 0x2d0e3bd8ae987c6)) (q (w 0x4bc1f24b4f812e 0x13b423e850b05f6 0xb8425987810822 0xc241ab83610592) (w 0x127425484a70f06 0x1dd43bf80b1091a 0x1de41e88789064a 0x2a144eb86c91302))) (q (q (w 0x25c3bd8b4f0f16 0x2d7c3b94b5989c6 0xa8626a81630542 0xb0438c83e50622) (w 0x221c2a581f508ae 0x21d41e887750efe 0x1e2c2d385c90d92 0x1dcc2a086f696bb)) (q (w 0x2d7e052809f0582 0x2d7c1f2830d0655 0x12340a284d108ae 0x2d742838ac30b22) (w 0x18bc1e887750efe 0xd0c3c585a70b92 0x123415043e59152 0x264c4e8871903ea))))) (q (q (q (q (w 0xd0c1f2837707be 0x1e242718b590f0a 0x1724364887507a2 0x25c5a7878b0b4e) (w 0xdde55783288543 0xda41e782f70812 0x22a431782a10f0e 0x25c3bd877907a2)) (q (w 0xda45778b128543 0x14cc29887810f0e 0x1dec3bc87890542 0xc4424c42a1812e) (w 0xf7e22684d109ae 0xc36188830d08f9 0xac2150c4070541 0x171433642b18322))) (q (q (w 0x94c15887728623 0x221c2c181f5053a 0x106a158ca851246 0x13f41f2c4b30962) (w 0x14243c383690813 0xc22158c2b10a0e 0x248224cc0b1094e 0x13b41ab849916b6)) (q (w 0x7d425887830822 0x1b244c08789110e 0x12cc3c08b270dee 0x23400e466d89c6) (w 0xdac09788790e32 0x12642c884a9094e 0x138c59386f70162 0x1dcc13f858e803b)))) (q (q (q (w 0x1c6409780a50952 0x141c258801d07de 0xb04570401d8cda 0x24841d983988163) (w 0x1bdc44381f50162 0xe52058c369164e 0x141c204412f85aa 0x743c383690162)) (q (w 0xd1436b82b10f16 0x1e1445488db081a 0xa843c483250d86 0x7604b877b0ef2) (w 0x2c65a482c50d99 0x123c268853f0afd 0x172449180b10f06 0xd0c206864b0c8e))) (q (q (w 0xa842bc8b3b0f0a 0x1e1c1b485330f02 0x1de43c4801d0a62 0xdda058c0970ef6) (w 0xe7a158c3cf05ee 0x2564158892105aa 0x1e141a1840d0c8a 0xda4058878b0966)) (q (w 0x14cc29887810f0e 0x1dec3c48779003a 0x2ab200ec2a1012e 0x4e409240b18ed6) (w 0xac659784308273 0x2a941ab84ed0a8e 0x12cc3c084110742 0x1e0c364865f1302))))))))) (q (q (q (q (q (q (q (q (w 0x743bc87870962 0x1de41d08a4b0f12 0xb0600e80970ef6 0x11cc4668b450f15) (w 0x1bdc39c87750efe 0x17243c4801d0752 0xb043c282a10b4e 0x14244d7436b8f0e)) (q (w 0x248417b86408813 0xb2c16e82d510ba 0x1dec3bc83a1073a 0x22a4317801d012e) (w 0xdac3c184090f16 0x1e1454289230f0e 0x2cf43c482a10582 0xdac3c184090f16))) (q (q (w 0x741d486f70f0e 0x172454289230f12 0xb043c282a10b4e 0x1dec3bc83a11496) (w 0x1e1a150c01d012e 0x1de415085311496 0x25c3bd801d0742 0x21c3b8401d8f12)) (q (w 0x743c38571012f 0xb0616e839c8543 0xe7a1b5c2d70739 0x15d43c186cd05d2) (w 0xa841b48a4b012e 0x2d5204bc779003a 0x19fc3508859057e 0x4cc07b81c30b8a)))) (q (q (q (w 0x21d426b887f0aa2 0xfec32586490b92 0x2d52099c44d081a 0x1884343869f10ea) (w 0x4cc1ea83d307be 0xbe430c41c3889a 0x113432d8b03082a 0x2a940e142a18686)) (q (w 0x12c43c087850686 0x1dfc36684b905c2 0x1e0c3bd87390eea 0x1dfc4a98132857f) (w 0x15cc2b7859d0e72 0x15a43c585770ee2 0x197c51241338686 0xb2c1508abd10b2))) (q (q (w 0x195c33e8415073a 0xe841d383a30c42 0x1e04185844d0266 0x1dfc25c849f0592) (w 0x1e141a183630eea 0x16743bc82bf0962 0x15a42b987830f12 0x25c3bd856f0f0e)) (q (w 0xe841ce4133803a 0xa8416b896e8543 0xb8425c87810386 0x12c43c283430266) (w 0x1dd43bf82bf06da 0x1de42ce87890e72 0x1e0c2b4856f0f0e 0x7404b877b0ae6))))) (q (q (q (q (w 0x25e02a8372803b 0x1402099c05303dd 0x132c2a641c3921e 0xafe09b81268543) (w 0x2c3410481750545 0x16142c185150a26 0x82624984d082eb 0xb9c1ce433d867a)) (q (w 0x25e04b830886e7 0x7b21efc5711101 0x743be4409835a 0xfb41f482c8803b) (w 0x12660c882ae87d3 0x1f438c80a31531 0x2a436b453f9626 0x1dec29f877c8c33))) (q (q (w 0x1906253858c8a7f 0x7cc0f881c90371 0x1de2336c0eb0cb7 0x24143b9467d873a) (w 0x2bc2343cb5f014a 0x8a437b48598686 0xe72466c5610ee6 0xeb4164490f959e)) (q (w 0xedc16449938762 0x8a415743b78772 0xe2418c8866935f 0x2746114856090cf) (w 0x474288819d09dd 0x1ce43bf85e50b8a 0xf74287857e833b 0x4ac228819d0c46)))) (q (q (q (w 0x29d423f84d109aa 0xd0c24782ff05f6 0x1dd43bf87851182 0x220435a86830822) (w 0x2a144eb86c91302 0x164a095c7830a6e 0x8442ae419d8502 0x9d42c942fb8a4e)) (q (w 0x9c42c842ff8946 0x934245450f8a4e 0x179618184a10b26 0x23061288053036d) (w 0x2452512c3b10ef1 0x178c08e4a998a6e 0x2604276411d8b86 0x2a4c3c345e38d92))) (q (q (w 0x1e1c54c853f07ae 0x2a663bc878b0efa 0x157a557c1ab03e5 0xa142c94abd8422) (w 0x294c2164ac38946 0x1194554442d8b22 0x8ac1138abe959f 0x1234268844b0ac2)) (q (w 0x1d2581c4b10f0a 0x1bdc36b822b0042 0xa043b980ab015a 0x1e141a18b030b26) (w 0x10b42938adf0962 0xf441ec87191586 0x1a0c54c801d0efa 0x14fc2b785371102)))))) (q (q (q (q (q (w 0x10b625c87810f0e 0x2a4e3c38a930a7d 0x11b454cc2eb0739 0x10b454987789607) (w 0x12e43c087870a6e 0x2a4e5298b02885b 0x2c0e454863d1265 0x1e0c17e87870ade)) (q (w 0x19bc5344b138a7e 0x1a2c34184e51677 0x1e141a1848f09a2 0x2c4c29b878108c2) (w 0x1e1c2b7801d0896 0x14fc1eb878305fa 0x1c5c1ab8ab489cb 0xf5c3c187870ade))) (q (q (w 0x10b43be878b0a7e 0x2ad610b8abe8d17 0x2cf63b78b13843a 0x7434585390ac2) (w 0x1df43c584e50f0e 0xa1456f468b885a 0xb2c33e4b458506 0x118433ec78510ba)) (q (w 0x18bc3be82fd003a 0x15bc21687831152 0x25a7c7870a7e 0x1dc41e4811b06b6) (w 0xf541e989530c46 0x120c39c87750efe 0x46e2b7847d091a 0x1de408d8b330e2d)))) (q (q (q (w 0x10c416582cf059a 0x275c5a787810822 0x1b24542863d0cbe 0xbf43c3856f1152) (w 0x1df429f842d0f06 0xf221adc44b0d16 0x2394337847d09d6 0x15bc24684d10d06)) (q (w 0xd0c3c3878305fa 0x1c645a285930f0a 0x118422583d107b2 0x1e1c29b878108ca) (w 0x18a431b8b3087a7 0x1e141a183d30656 0x14dc3bc878108c2 0xbf43c3856f06b6))) (q (q (w 0x1df429f842d0f06 0x19f21adc01d0d16 0x68459e43d38966 0x156c2b0850709de) (w 0x11f424689530ee2 0x275c1e987810822 0x1b24542862f1302 0xbf43c3856f1152)) (q (w 0x1df429f842d0f06 0xf4e1ad801d0d16 0xf0416484ad0b25 0x149c5678b4515be) (w 0x1de43c0876f0a4a 0xf4c29b85390ab6 0x1e1c1e883d90e32 0x74345877d0a7e))))) (q (q (q (q (w 0x2cd457843d386b6 0x22a4317863d0ef2 0x1e0c17e87870ade 0xf4c3be853f085a) (w 0xf5429c8b3c87ab 0x743be87870ac2 0x14dc544435b86b6 0x15bc1e9835b0f02)) (q (w 0x10b43c182fd0f0e 0x2b4c194435b8a7e 0x1034322895911ca 0x1de41eb83d38ade) (w 0x21645a983a10f0e 0x1de21eac53f06b6 0x16421e9c34307a6 0xf441ec8719168a))) (q (q (w 0x1184232878507a6 0x1e2c1d0853f0aa6 0x743c3877d07aa 0x38c0f8442d86b6) (w 0x1644256855715be 0xf6438c81150b26 0xed437b899307a2 0xf4c57842fb85f6)) (q (w 0x14e43b783a105f6 0x1e2c29f842d0ef2 0xd6c3c3877d07aa 0xbee29f8b53003a) (w 0x2a0a1e9c3431581 0x1c6459687730aae 0x1e1436183d90156 0x264c1da86f70966)))) (q (q (q (w 0x1e1c29f856f0ef2 0xf543c5835b0742 0xbee3be82fb003a 0xe841eb86c31581) (w 0x14fc2b7877d06b6 0x1e1c17d87810a6e 0x1b0c593878487ab 0x128437b8ac5085b)) (q (w 0x1df41d08993076a 0x1e0429b853f0ade 0x1e2c2a9878705f6 0x13ae00e835b07aa) (w 0xb3c166811b0859 0xbf4208878b0862 0x112c275878309ca 0x1b2432f863d0efa))) (q (q (w 0xed437b8a8513ae 0x15bc29b88a90ef2 0x14fc1d082fb0f02 0x13961ad801d0f0e) (w 0xf443b9819d0e31 0xf4c20680ab013e 0x1df41ea878b0942 0x1bdc4c988810c8a)) (q (w 0x15bc29b8779076a 0x14fc1d082fb0f02 0x6761ad801d0f0e 0x1dcc36b819109c1) (w 0x2ac1e9c0a90672 0x1df41eb812b081a 0xed437b88810c8a 0xd6c00e83a10ef2))))))) (q (q (q (q (q (q (w 0x104423e848d09ca 0x14dc2b78a8513ae 0xbf417d87810f0e 0x4ae29f819d0f06) (w 0xed437b842d0ef9 0x1e042b785370ef2 0x1e1c29f83a105f6 0x74095878b06b6)) (q (w 0xb3c166811a86b7 0xd6c197841105fa 0x1e0c17e812b0f16 0x18bc31e89d7033a) (w 0x1e0429b88a9150a 0x14fc2b7877d05f6 0x12c4553411b8f0e 0x12e43c0853b0ede))) (q (q (w 0x13fa095c2f10ab2 0x23941e2419d952a 0x10341adc64505f7 0x167425887850686) (w 0xec436683570742 0x29dc1eb801d0ef2 0x46c3bc83b10d9a 0xbac1cd43d5803a)) (q (w 0x147c55e439b8d9a 0x139610b82ae885b 0x135c0b1873b0ee6 0xd5c1e2863b0b92) (w 0x12c43c283430736 0x1e2c1eb83d50b3a 0x1e0429d876f0896 0x13ae3bc801d0972)))) (q (q (q (w 0x2c4c3b7853b1229 0xf5400e84eb0ac2 0xda41cd44eb8f16 0x292c3bc453f8ef2) (w 0xf54275877b0cfb 0xf5608d877d0f16 0x1de43b783b51569 0x12e42ae87810a76)) (q (w 0xfda095c51d0256 0xe6c50c83630586 0x163c25c84b1050a 0x10b456f84a3148a) (w 0x4ac529855b077e 0x1de43b7851d0efa 0x4ae25c87810a76 0x127c216c9211489))) (q (q (w 0x289429f855a893f 0x1474095877b093e 0x4ae00e811b07aa 0x1e0431a84611501) (w 0xd0c24783fa87ab 0xb453586d6893f 0x2a6c2068719068a 0x18fc31b85cd0c8e)) (q (w 0x69c1e1877115be 0x13fc1ab8197035a 0x1dbc26f84dd09fa 0xf54214853b0836) (w 0x167408d8993076a 0x11a42a982f105fa 0xf5c225849f0f0a 0x1de400e87830742))))) (q (q (q (q (w 0x1e0442c863487ab 0x10ac59d864489bb 0x13ae1a1849f081a 0x103432288e5078d) (w 0x14fe1eb82fd0b3a 0x18d600e889d0ab9 0x626255818909c1 0x1384246897d0afd)) (q (w 0x1b5c0c48adf031e 0x167429f8339068a 0xbf41eb84eb0f0a 0x13ae0d681ee8957) (w 0x18d4283851f0955 0x14ec3b789930236 0x741da86f709ba 0x1e0c17e83a107ae))) (q (q (w 0x1df43c5877907aa 0x2c9c26243d58256 0x1c62255c3250852 0xf441ec8591022a) (w 0xed437b84ab09ba 0x14741d0878305fa 0xf543bc811b003a 0x157a08ac12b0efa)) (q (w 0x1a0a1eac01d1626 0xd0c24784d1166e 0x218a255c3d705fa 0x14ec3b783d50aaa) (w 0x12ac3c284610f02 0x1e0c2ce801d0236 0x123c52f43d58896 0x12ae1eb82fd0b3a)))) (q (q (q (w 0x141c2558b390f09 0x1e0c3c583d50ab6 0x14ec59e44ab803a 0xf5400e85610956) (w 0x163a1eac7790f16 0x2a3456f44ab891a 0x1daa26ec1cf168a 0x1344164868315aa)) (q (w 0x16442c7848d063a 0x14ec3c0846309ba 0x16741a18b130ede 0x112c529855f05fa) (w 0x7408d851d0ab6 0x1dbc10e8b2a8a7f 0x1e1423087810a76 0x157c2ad87830a7e))) (q (q (w 0x7408d83d50a3a 0x456095877d022a 0x13f43c284610835 0x1e0c2258553093e) (w 0xaf422e43d58742 0x1a7433484290a2e 0x13f42eb85d10836 0x3e428381c50262)) (q (w 0x248c26a857f0b0a 0x103432586470b92 0x138c1a1848f093e 0x19144ac8376893f) (w 0xdde08d8369081a 0x14fe18e8317079d 0x1b5c0c7818915bd 0x63e19c834509c2)))))) (q (q (q (q (q (w 0x248c123847b0afd 0xddc32886470b9a 0x6b43b8818f081a 0x14ec282876f032e) (w 0x147c25987810836 0x127c3c2875d0a0e 0x14f439c877f07aa 0x14fc1d087830b3a)) (q (w 0x46c1b4801d1326 0xdde1f58a44831f 0x264c29f818f0f16 0x1de408d801d06d2) (w 0x4543bd812b0efa 0x63e09f80988257 0x1dec3be8ae90f15 0x264a24fc12b022a))) (q (q (w 0x1de429fc3690a7e 0x4ac1e8849f148a 0x46c08a877b003a 0x4ac33e811a8257) (w 0x2c0a08ac1150ef6 0x1e14258878305fa 0x1df42b483d70d86 0x1e12095c3a1022a)) (q (w 0xf5420680ab07a6 0x22043228ae90d86 0x1b3437b87830ace 0xda41d883b50a7e) (w 0xe8408a877d003a 0x4ae08d812b0ef6 0x14021e9c3431631 0x1de21eac51f0352)))) (q (q (q (w 0x1bda095c78b0256 0x264c1da84a114ce 0x46c095801d0efa 0x12cc596449f8ef2) (w 0x7428e83a10efa 0x1e0c2b9811b0256 0x13122aac115093e 0xd5c38b8ac5094e)) (q (w 0x264c2aa841b09fa 0x147408a877d064a 0x15cc08d812b003a 0x127e3bc849f0f06) (w 0xdde4c9853f06ed 0x4ac24f877b0ef2 0x24ca095c01d0236 0xe6a24fc78305fa))) (q (q (w 0x88c55f439b8256 0xe6a29fcadf15fe 0x1e141e987830726 0x1a0c3bc877d07ae) (w 0x454454863d1102 0x2d04225878b0ad2 0x1de43be83d70256 0xe6e08a878b0ad2)) (q (w 0x15a4454863d0725 0x15563be83d7022a 0x18c402580490c2d 0x1b3417083c506f2) (w 0x1e0c589876f0aaa 0x1dfc361848f0926 0x22a431e84e30eea 0x141c2bf856103ea))))) (q (q (q (q (w 0x46c095839b0ab6 0x1ad43be83d7003a 0x4543c585691102 0x1e14258849e8097) (w 0x454454863d0096 0x12e3be878b0ad2 0x12c3bd812b1495 0x12aa025c7790236)) (q (w 0xb8634184d109ba 0x29142c7827707ed 0x128c29f43798a3a 0x286416182c506f2) (w 0x15dc3c187710972 0x294c3be877b0ae6 0x19f4263851d0abe 0x1df41a182e11102))) (q (q (w 0x112c2af8a53022a 0x46c095851d0ab6 0x163a08ac01d0096 0x14fc26e82e18952) (w 0xb242538a4486f3 0xd9e1b389210737 0x1df408a83790f09 0x12c28e855f14a6)) (q (w 0x7600e811b0256 0x1bda025c26b0551 0x99427441158c32 0x4ae083846c8237) (w 0x1b5a1bcc09f15c1 0x127e05484938066 0x1ddc3bc83b50dee 0xc12255c77d003a)))) (q (q (q (w 0x127c3bb43058702 0x12fc3c044dd803a 0x2862274c7870a6e 0x233229fc2c50a4a) (w 0x10c422584dd0e76 0x1e04208839d0596 0x197c25d84bf0f06 0x15bc00e87770d92)) (q (w 0x274455944dd8f0e 0x12ac27484dc8aab 0x137600e87770efa 0x146a274c44b0aa9) (w 0x6fe27684f3037e 0x1de22aac4a30b1d 0xb641ce44dd89ba 0x14dc3bc82d98f02))) (q (q (w 0x2b722e8c01d0eee 0x256c1644631803a 0xac615887788c6b 0x197c1bc86f709d2) (w 0x1e0c2b684110d92 0x174400e87770976 0xb221bcc7870ef6 0x1e02274c9211636)) (q (w 0x1df426e863106f2 0x12ec3bb43798956 0xe2418244ab803a 0x13762848936860b) (w 0x1764007862505a1 0xd2c1a4850b0866 0x1e143308893089a 0x1e0400e87750efe)))))))) (q (q (q (q (q (q (q (w 0x12d429886c90cbe 0x104400e8777081a 0x14c43c088810c8a 0xac2285c56d0f12) (w 0x197c2088785089a 0x15b429887810d92 0x142c25a83a10f0e 0x1e1c3c4801d0eee)) (q (w 0x1df425586310f06 0x9ec56f42b186f2 0xaac0c2820686f3 0x7d436b8207855e) (w 0x10342a88773069a 0xde613f83788a17 0x10ca2e8c2c507ed 0x81a06bc45501ae))) (q (q (w 0x1a7c28b42078a82 0x147c56f44558c42 0x157c155813d020e 0xed411482af13a2) (w 0x127c39d86f70ee6 0x1e2400e87770ef2 0xb6c01080ee8a83 0x8741ce81f100ea)) (q (w 0x19a624f86f7076a 0x150615885410ef9 0x134c09880f702f5 0x1e0c442848f053a) (w 0xd2c31184bb0be6 0x10342a8834d0692 0x144c32286830d4a 0x1dfc2b488931102)))) (q (q (q (w 0x14cc00e87770eea 0x5ee3c28781089a 0x159c27e85071125 0xda425d87830836) (w 0x743bb817b0ef6 0x1df415885410f16 0x142a0bdc7790c62 0x220439d86450d4a)) (q (w 0x1ddc25d87830ae6 0x1e042268533003a 0x614496450b8f0a 0x17ce13782ab055a) (w 0xd3437b87730dae 0x236c206849f0e76 0x21fc2ba86af0ee2 0x106c27e85071126))) (q (q (w 0x1dec1b484bb0f06 0x1e1400e87770a16 0x18c43bc87810af2 0xac43be854102f6) (w 0x142e0fa81e282f7 0x11560e2837d08a9 0xe622a0c36d0731 0x1cec33487731476)) (q (w 0x161422a857e8cd3 0x1dbc334877888ab 0x1e043c483a10a76 0x114409885d68cd3) (w 0x145c26884d50d3a 0x11541be81c50692 0x1a0c35a8a750afe 0x159c2478881110a))))) (q (q (q (q (w 0x1e0433484ab0f06 0x1dd43bf878b0c62 0x1df400e87770e72 0x5ec3c282b109c6) (w 0x1de43188a9286fb 0xac41be851d0ab6 0xdf63c4817b0742 0xb4216cc53305b1)) (q (w 0x11d43308433001e 0x18941cc83570786 0x1dfc26884910bb2 0x1e143c0844d0eea) (w 0x22a431e88810d06 0x1ddc16c86c90cbe 0x12ac3c1840b003a 0xe843bc83a70746))) (q (q (w 0x292c3bd85730c62 0xdf43bc84ab0f06 0xac43be817b0742 0x5ee0e581b2801f) (w 0x743bb84b5001d 0xac618a8a12801f 0x156a168c18509cd 0x188434f42d988c6)) (q (w 0x102e0cb84fe86fb 0xdd2012c03f0049 0x15453644758702 0x3b607e80ec8923) (w 0x1532255c2c7095d 0x2044f644e7838a 0xf5c1f1877b0e32 0x3c00e87770f16)))) (q (q (q (w 0xb4437b40818efa 0xab4112819485a3 0x1dcc48282810556 0x1b5c05480ad0dee) (w 0x1bdc48282068a2f 0x145c39d849f0ee6 0x20425a86870e32 0x1ddc3be800f07a2)) (q (w 0xdb41ca400f803a 0x2062e58244803b 0xaa2103c5270abd 0x1d9c2c7449f8b0e) (w 0x11a426c84df06f2 0x2b7c293855c8a2f 0x161e0c3818d15fe 0x12a457f849f0ab9))) (q (q (w 0x219c2ad449f8b0e 0x155c15745d98b1a 0x16cc3c485bb0ee6 0xb241b987788c4b) (w 0x89c1bc85930632 0x176429286250ac2 0x145c2c3849f09c2 0x1dcc3c487850f16)) (q (w 0x16ec2d985b70b5a 0x148c2c843738efa 0x127e291858e86f3 0x91228bc62f0ced) (w 0xdcc00745878b9a 0xdce0a0858e801f 0x7b22ecc1d30b1d 0x1dc4149876f087e)))))) (q (q (q (q (q (w 0x11b456f82690396 0xabc1558107027a 0xaa2312c55905e2 0x1894007463182c6) (w 0xbc454f84708c4b 0x75c2ae46258c4a 0x19a60f8876e8cc3 0x1c6413687710526)) (q (w 0x3f40c586d70146 0x1984157813d15be 0x18943be800f0556 0xab40c286188c4b) (w 0x2bfc114826b0dee 0x3c31286198eb6 0xf5c5a146258efa 0x1a3446d840d0cfb))) (q (q (w 0x1e041a1844d09ae 0x166c25d84b90eee 0x3c15781630742 0xa4c07e86688d0f) (w 0x9b413c877115be 0x1e02334c13d001e 0x1354226834315ba 0x161435e85c909a6)) (q (w 0x123c334871907c6 0xabc0b186870f06 0x94c00785a10b36 0x196420a88688cd3) (w 0xaaa343c5c5059a 0x1e143c4877d0cd2 0xa4c03d87708cd3 0x262345c20d0ede)))) (q (q (q (w 0x103437b83d100d6 0x4fc36b834d0152 0x1a2e3458adf030a 0xab408183a10b36) (w 0x19ec2a8468d801e 0x166c346864910ea 0x7d41d0800f0b46 0x13541a18adc8cf7)) (q (w 0x123c2cd864b0b92 0x1a2c346c8770f02 0xe842cd867b0f06 0xab4081816303ea) (w 0x124c3bb467b801e 0x1a2e1a1834d0927 0x1ab42e4869f89ae 0x3c2d1859b0aa2))) (q (q (w 0x1b5a366c1f50742 0x1c64051809f05a2 0xb4615681030cf6 0x2b7c14982130edd) (w 0x73c136827d0ee2 0x14242df89368cf7 0x10322dfc5a30b36 0x248c46d8585099a)) (q (w 0x154436686a70d5e 0x3c2d185a10b36 0x13361f181f50742 0x236c345c68b0819) (w 0x1e0c24785850d7e 0x133422687810972 0x94c33d871907c6 0x3c2d0859b05a2))))) (q (q (q (q (w 0x132c2a842d18742 0xb4433444cb8b0a 0x1e2c3c286250f12 0x144c58642d18efa) (w 0x166c34f44cd8a2a 0x166c22c855101ee 0x115c26b44598b46 0x1332289c59b0696)) (q (w 0x157c3c4851308b2 0x21d42c185850a0e 0x191c32485c91246 0x1ce43ba877f0c96) (w 0xabc0b185a10b36 0x1a2c00782ab04a6 0x2b7a22cc00f0b36 0x4f42af81d71436))) (q (q (w 0x2c3a289c2ab055e 0x189603a8105007e 0x144c3c483a90dee 0x1e14157867d08b2) (w 0x1166168877d0f16 0x2bfc11481850229 0x12e43468782822b 0x21d42a8844d0f02)) (q (w 0x3c2d1859b0c92 0x4543c4868b0a27 0x3c2cd82ad02c6 0x9ac57f411583ea) (w 0x21d426546698eb6 0x191c32485131246 0x3c2d185a10b36 0x28c1a184928997)))) (q (q (q (w 0x19a43c484cb081a 0x454129867b0e32 0x19f40fa800f0b36 0xe1c03041158f0a) (w 0x64008839700e2 0x1dc4041807b12de 0x87c10a876f0526 0x1e243bc83a90dee)) (q (w 0x116400781150c32 0x456168877d0f16 0x2352168c5730f3d 0x21c3cb438780f2) (w 0x11662b585690f1a 0x1612249c95d0819 0x159c4fa44cb84ca 0x5940b485c28a27))) (q (q (w 0xf7e29b83de8c33 0x3b2334c00711a9 0x29b2076c01702b2 0x14334467b86da) (w 0x13f2345c2250cfb 0x1e3a346c38b0702 0xe041b8469f814a 0x1b3604188d48d5f)) (q (w 0xaba1bec37d16a9 0x9e43344739844a 0x87c155466984fa 0x29923adc2790e77) (w 0x9e4155475d830a 0x9f413c867c8ecf 0x43417a8a6a8eff 0x147c27f42f5808a))))))) (q (q (q (q (q (w 0x151c2bf47838352 0x218e00c839c90b3 0x63426d85d90cf9 0x2c5413782ad0556) (w 0x21a609382508bb3 0xaac0c6867d0392 0x221658a84b1055a 0x1e8c43a89eb09fd)) (q (w 0xf6c1e385bf0c72 0x1684043879705fa 0x1e7c25a87930b46 0x1e9c25884b30836) (w 0x9b438d82530bb2 0x19f40c682af03ea 0x16fe58a888504d2 0x171e2d185a10b8d))) (q (q (w 0x16fe442824b0b7d 0x173c2eccaab14d1 0x1e7425f879305fa 0x19bc43a8551089a) (w 0x123c28986b50d76 0x13322e7c5a50b46 0x248c2c284950d0e 0x154435286a710d6)) (q (w 0x12ec3ce8793089a 0x3c42e7879f0972 0x126c2df82310f42 0xa4414a878f0f1a) (w 0x1e6c39e87910292 0x14542d285a30b42 0x73c3d285090f46 0x1e7c2e787a0892b)))) (q (q (q (w 0x12543b784bd096e 0x12563d285090f46 0x16fe13582690cf9 0x1a2a2e7c05304a1) (w 0xed43834639843e 0x144a343c1ff1252 0x1a2e13286cf1382 0x54a353c1a109dd)) (q (w 0x46445245f18be2 0xc4c1aa488593f6 0x276c042898e8627 0x227601a80391127) (w 0x6ca452c4750739 0x233628284fd039a 0xe7a48ac2e905bd 0xda42824933940e))) (q (q (w 0x13f40e68504926f 0x6cc282495386d2 0x7c24a9c36912a6 0x2ac382495b81ce) (w 0x25f6226882092bb 0x20a24e8c119029d 0xcdc1cf49db8232 0x22cc4c7898300aa)) (q (w 0x1b9405087289167 0x1a1e34387989307 0x1eca053c0a70dc9 0x103c241498f93b6) (w 0x22cc01b89a693b7 0x226e44d824293d7 0x1b924fac1f3136d 0x224c394802f0142))))) (q (q (q (q (w 0x281e45989eb00fa 0x27d2509c4b9104d 0x73c4f481b90bf2 0xab415784b303ea) (w 0x1df40b188571056 0x21c3d98085113a 0xda44da8017005e 0x1f2c4498019073e)) (q (w 0x17e648588b3140e 0x91c4dd819713e9 0x17e40a885e911d6 0x1df42cf85a50232) (w 0x5c04387b3113a 0x641cf8369136a 0x17e648588b31126 0x7cc0f8820d0371))) (q (q (w 0x169451b815093eb 0x65408182aa944b 0x26e448282ad0962 0x26e644e825304ca) (w 0x215c51bc0db02a5 0x12c425c882b13d2 0x241c44e877d0b4a 0x6844dc82430c0e)) (q (w 0x17e441489f5136e 0xe7c1e68369136a 0x1ca401780170032 0x1f404288930f66) (w 0x167c2d2890b010e 0x27ac50387cb1166 0x36c48486068bf3 0x1fec4f4824302e6)))) (w 0x169425884b91372 0x1b7c44e87770b3e 0x2cfc5f90802 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(2,98967590600839),(3,98967590600851),(4,80274013601808),(7,95663820357678),(10,109413823348873),(14,1094493471136858259),(18,900817243528568966),(37,869297544769175725),(38,15384953880132477681683),(64,12802589860397855498282),(75,599233709292125307270466224332),(83,79171280183321),(87,9798991907),(88,9298276039463033086162),(92,11208376454),(93,11476811910),(94,12013682822),(95,15234908294),(96,14905419600110310195234),(97,11342594182),(98,11611029638),(99,12147900550),(103,194621209362531),(107,108203325499056536303362089),(110,13429788193594314162220),(112,100616656593031),(118,12215263399),(119,1035923583082487942),(125,2596450522304259152304606664056894),(138,9298239983174732726318),(141,4237612590691432268234321509566406882228658205),(142,2028384577127457100133599765872650),(146,102266259734699),(147,128654538801323),(149,1080992019110232241),(151,1040450275608510665),(153,12349530259),(156,103916332499115),(173,869298644213702831),(186,2329632686237818421138839405581404890183520599456237453346),(189,851282596369686674),(196,8892375593004521857169),(199,8117414166480538542228),(206,9187573047676185796786),(210,101167352160403),(217,837769598330101906),(218,1089973376620331187),(219,1089971177462849682),(220,1089973376486105234),(223,61816606602597945616106508825641254994),(225,777500098112278747835267514427),(259,1139547609419415733),(260,111225898334040836526440525),(336,7626502960197445134178155145658417),(344,121510196502728),(351,128654740144299),(352,127008090284167),(360,1053942376617959478),(364,1121530463137759433),(368,1139544862318100653),(378,8597119583838369095820),(381,15237560095721850101842),(383,1139539913106481325),(386,1058466323519676623),(388,8634067138824709456076),(390,13355992207350704087117),(392,13318999609771288756258),(393,941365585442832528),(413,139101174366365),(414,111225898334040836526432333),(428,139103053611165),(429,13023950806876703907922),(430,1522279352254496851),(431,1522279351851835410),(435,76473745663681217957617864),(437,118761685852295),(441,1139544858761240749),(443,9335174031209609765079),(444,1139544311153000629),(446,34346715893769085497495991580828807711499473190978),(451,100066095317046),(454,977380085656101010),(457,12766097225604903174235),(461,76473745663681218024734920),(475,136903761952921),(480,127008090284233),(489,911162559152462534475478999119),(490,1121529911972421813),(495,124826313759663920238805051),(498,1974499),(500,121510733349021),(508,138553297944732),(509,279807093712985205293582057552),(516,1094477526137757862),(517,134156727894067),(521,194620672491619),(522,194621209395299),(523,136355885244595),(525,15705358563),(526,16242229475),(527,16242262243),(534,9335174031210750632136),(547,129359785610246974478180414),(553,7627097173532032990508998829146153),(554,34712091304463106888794960173574668351694030045250),(556,100063947743286),(557,126038486656605930392354907),(558,13282196222757367775272),(559,13282196226605859799080),(570,1089990971155439762),(584,127008023109779),(585,316941969976585270538657194054),(586,1520418176281561380180233706760173719962493938988426395702),(587,14610325769466728251436),(588,132504104665233),(589,7121294494496553648182),(591,1139544312226742453),(594,13614273654228081426494),(597,1080994218402029740),(613,940873120095352194018654511133),(614,20771641895413477735266988153133924386),(622,114852675792889122835365948),(626,136902151168176),(627,930969599633477182630171967541),(628,9335174027361318961352),(629,133603213639863),(645,93698576846899878155403302),(647,1139547609687875765),(649,114852675792884724251983932),(651,2974031),(652,13724936101522781667380),(653,13724936103172250435636),(671,9335174029561080512725),(672,133605160050835),(676,8356830640249743242673235310608464),(682,1139544861915447469),(707,15975429841075898376234),(708,136355885326525),(719,39050535016384339303505847539372277789),(723,15643415502336132104254),(734,14351864145614343323654),(735,7121294495598012334134),(736,14942159955973048975366),(737,14315123789751604543522),(738,15089887040847405711394),(739,2596457950851521261681154554560568),(740,3481969),(741,2842939),(742,3547451),(743,103366643761299),(744,995415378108162204),(745,3186967),(746,14647165183078376472610),(747,14794739135668052885538),(748,896342341883292443312474710090),(749,15938563407515484930110),(750,3187043),(751,105565666721856),(752,34156102444244795526938703),(753,2596450522304591288276824347000894),(754,76473229078274415552733371),(755,3383599),(758,11179303436498420613182),(759,2744623),(760,316946806048744553038219698214),(761,9334921798839721664636),(762,3383607),(764,786527),(767,3547447),(768,3383611),(769,2580783),(773,108203214751035348977377327),(774,9798991939),(778,3547457),(779,2596450522303779392823708514402326),(780,117269494144196338226946082),(781,118211594518681),(782,3285347),(783,3318099),(784,14942313105852063088706),(785,15052993570294320398402),(786,72543519039613488040624281),(787,3023183),(790,3481935),(791,3514703),(792,106115490054193),(793,9798991973),(794,76473745650166570851860680),(795,3416411),(796,7121276478450052571190),(798,3514715),(800,1139544862318362829),(801,126453636186214),(806,13208413754460270772294),(807,316949526648410570413318823986),(809,133050705952882),(810,131951194325104),(813,1089973376687325330),(815,3449191),(816,1121523863249158325),(820,58337644485413221585436726),(821,13318999627365622546498),(822,8929264565456209068167),(823,3383659),(824,2973999),(825,3039595),(826,2474718920436061845925864246206506),(829,1094501717474140307),(830,819754099772031030),(832,85771705958428),(834,869295345343209638),(835,65592158678836518291251257),(836,1121529913046130869),(837,316950433158366403935867363357),(838,133605831155925),(840,113945760035721320269103154),(841,3039535),(842,2474746160557867147875230319001674),(844,13688033593530247766098),(847,864791190523265053),(849,136349240836216),(851,916112505662633731795905372215),(852,3121529),(853,8486326530506415726726),(855,981904030141407378),(856,128652659441770),(857,11806479192865622130736),(859,136902151168166),(860,11437526296992653131814),(865,21270122678718304475098231927588118590),(866,1116998273120780461),(867,14430126215),(868,15495841549746455691326),(869,9334921798841869369497),(870,102816552108086),(871,11585118287070851620893),(874,4169401060405654708298),(890,83572682702872),(907,21270122678716490975679337792155541566),(924,106114684625049),(925,106115490029721),(927,100065356800054),(929,58337533818451329657856058),(931,12885680192),(933,2842959),(934,113259496652878),(936,117659825176744),(938,119856566419546),(940,7121253952752112631854),(941,106115020071065),(942,106114483200145),(944,9003105606939157643476),(945,810746350761476242),(947,106115221594269),(949,133605831188693),(950,1135006073687965820),(959,7121294492848293650486),(961,1121529913046163637),(1066,1094495120471548102),(1067,783705507583754289),(1068,7707632599821125231956412091564121),(1069,864786795631353905),(1070,12322934001327489499206),(1071,1612353544764842051),(1072,1103515513865822387),(1073,14497276039),(1074,1612353544764842019),(1075,14832836817),(1076,8633923006042299809964),(1077,3383655),(1078,132504104698029),(1079,1117019159009239136),(1080,1117019161626460249),(1081,1117024659184681049),(1082,3449209),(1083,309521583996834513706558095408),(1084,119311441690777),(1085,100067235602495),(1086,12322934001328496173130),(1087,13872496542763753201752),(1088,15237587132714521968702),(1089,3121521),(1090,2596457948433337527001079985078319),(1091,2596450523211359444465491267534904),(1092,36574286196931022469922886),(1093,1035907085978312769),(1094,3481959),(1095,15680263944040574664742),(1096,13909421559407434252350),(1097,13825523807),(1098,2596450523211285643983345752408126),(1099,117657945514049),(1100,1053925882802741313),(1101,2474746144235339220525206236184614),(1102,1433695),(1103,1053921484756230209),(1104,91277699689437103546294314),(1105,154695908960432862143943825675308298506783249548063589571645505570),(1106,8929206034605851328658),(1107,8855419025868775497821),(1108,15790989454925808517182),(1109,8855139778499468304443),(1110,128657491705979),(1111,102266795728959),(1112,136354878636151),(1113,1785951),(1114,136353804632183),(1115,136354878374007),(1116,11142315339769518096431),(1117,102266258858047),(1118,133603213598854),(1119,133605831123122),(1120,8929070911221921120426),(1121,1135043461982617785),(1122,14430118089),(1123,837771247731761298),(1124,139104596893867),(1125,1139547611231568050),(1126,8966135548799832473746),(1127,1121530463808848073),(1128,14362493062),(1129,100060793061422),(1130,100065357119542),(1131,138548264091772),(1132,968384431072116872),(1133,3514721),(1134,12359895057215831916606),(1135,132504104665257),(1136,3449143),(1137,97021019953573891794501692),(1138,3383643),(1139,9335043399328464011404),(1140,1135026965348048954),(1141,3416379),(1142,105565599572026),(1143,138547122929729),(1144,119859653386330),(1145,3121499),(1146,105562915258432),(1147,9798991968),(1148,102264380375098),(1149,102265118572602),(1150,9298010295745849467036),(1151,9298028310144627409052),(1152,2028448957264014187371642338213922),(1153,130305081442477),(1154,139102986444973),(1155,3481903),(1158,3023159),(1159,12323397936961301381199),(1160,1035928531555958918),(1161,1117005969500332110),(1162,1035947225132884102),(1163,869295343665315976),(1164,3547439),(1165,106115489980589),(1166,139101174358189),(1167,1117010368218447929),(1168,139103053766856),(1169,3416445),(1170,1121530462063755417),(1171,128106058154153),(1172,1116998272918749241),(1173,7896075762191498166318),(1174,7121285487298574753916),(1175,8486340029205837258813),(1176,9298028306845622304814),(1177,1035946125889749126),(1178,58337533818464525743546426),(1179,1094498968963571890),(1180,14315123807345938333762),(1181,139104395731117),(1182,76169447898688190000627775),(1183,105562109378618),(1184,1139547611231617208),(1185,139101174456504),(1186,120411020517523),(1187,12282118278),(1188,12550455386),(1189,864786790262235191),(1190,1117025761380720704),(1191,1116998272918937664),(1192,136351656632416),(1193,73450582456316567458594962),(1194,302093035111186450099126714390),(1195,1139547611231699122),(1196,3383631),(1197,127005942538415),(1198,981868288160776257),(1199,136352327803005),(1200,1139547611231748312),(1201,136352327802993),(1202,16644055165),(1203,16644964481),(1204,16644571265),(1205,136351656714294),(1206,108203325499062034197168166),(1207,95667310608430),(1208,14832533653),(1209,136354877939814),(1210,118211795427475),(1211,133055269232743),(1212,869297544702107818),(1213,1135026963334561885),(1214,9150566907408158613594),(1215,1116994424628682904),(1216,3449203),(1217,85771571429441),(1218,8486484158686758821927),(1219,981890281547505754),(1220,103366642786347),(1221,9298010295746184970396),(1222,124524082331790107717861432),(1223,1053944573828915243),(1224,2028404384168011861222355525255174),(1225,136903762043084),(1226,12550094864),(1227,3416435),(1228,11142315339769518088230),(1229,828759648484098193),(1230,869295893421129873),(1231,977373487780929670),(1232,117657945514001),(1233,101167351095335),(1234,916113412504594915006008148018),(1235,14697939040),(1236,767558491468922935149192429615),(1237,1116976274834137143),(1238,9150422825756194070571),(1239,136902151110809),(1240,927827291655487553),(1241,927847086824366158),(1242,133054732320863),(1245,11585073244477508214826),(1246,91282385810972162816073770),(1247,7600923318221502128187),(1248,3121467),(1249,916112505662629218849355423799),(1250,1139531116342493384),(1251,1117027414004408500),(1252,1139531664621740211),(1253,3481963),(1254,11621998264422006079530),(1255,139104060407989),(1256,91277847263391892245962790),(1257,94905178363250421380112439),(1258,109412288167125514036142127),(1259,3416427),(1260,2974007),(1261,13356465093558519021610),(1262,139100838338669),(1263,869298094457880745),(1264,139102986403949),(1265,130870721258093759498174506),(1266,117657408643097),(1267,1139545411738575036),(1270,13892730926),(1271,1139544860908855483),(1272,1080959577744744497),(1273,1080943079768596527),(1274,8929093428670369153170),(1275,76171477315281166437613746),(1276,9150449786876590481433),(1277,111225898334040836727767088),(1278,118211594215559),(1279,121510599164104),(1280,105562914799680),(1281,118761685573767),(1282,14430126281),(1284,115462010044480),(1285,7084401006900703273116),(1286,9150449853405299318936),(1287,1090000867967975594),(1288,136904768684149),(1289,15771418720),(1290,12282282131),(1291,911199132515880857915724791856),(1292,9187577558973267247304),(1293,1121515066820534441),(1294,1035928531287302278),(1295,12953518129),(1296,995414279334830278),(1297,12953493680),(1298,34760122461037211393843242),(1299,869296994879168658),(1300,1859759),(1301,16616688732438838669006218255830958086),(1302,12953551023),(1303,9150454358654328406168),(1304,8117436682278578323596),(1305,133603213631654),(1306,136905573081145),(1307,11142297325370740178991),(1308,106115221561517),(1310,15772336230),(1311,14362165350),(1312,139104060383445),(1313,75264635363088662177104016),(1314,1139547611231781084),(1315,128656685744223),(1316,138551351058529),(1317,133605361385687),(1318,118211191816345),(1319,21270183535850636113327426892030500893),(1320,1121530462063894697),(1321,136905573990569),(1322,129662016957052695708631120),(1323,1094498968359362743),(1324,16107184193),(1325,2596457951153937287611640585895992),(1326,316949526648410586908073803838),(1328,37783285731457754301284414),(1329,1139544860908822701),(1330,106114684657821),(1332,13356005721448725102666),(1333,62871522110316104501043340),(1334,127008023134415),(1335,12802616914984861155390),(1336,111225898316026438285271081),(1337,1099011914909311159),(1340,133604756594739),(1341,783709904556113949),(1342,111225898279994892219064399),(1343,106115221495953),(1345,139101174431901),(1346,15348267597156779278398),(1347,4381532827295781289789370873372734),(1348,316949526648410586908073738302),(1349,106115422945437),(1351,14056995511997110665278),(1352,2596457951153826611658494940250174),(1353,75264635363110655497011415),(1355,316949526648410570413251641386),(1356,128107601912009),(1358,12952477745),(1360,1080992019110232231),(1361,69521204589670402503540870),(1362,14430126169),(1364,1121523865061089449),(1366,9298276039463033012434),(1367,102816619479187),(1368,1035946675981107400),(1371,136903627808978),(1372,837765192430837806),(1373,1139544861982810325),(1377,1139539913106366621),(1379,132504104698001),(1380,1049444828667314345),(1381,1040450275608510671),(1382,95207631224151948569313340),(1384,1121530462130938039),(1387,133597307232307),(1388,13097485548602093813766),(1389,111528129788949442427977788),(1391,810743601982406702),(1393,134156727500883),(1394,134156726722611),(1395,133603012305043),(1397,1139540462862344379),(1398,133605092802707),(1399,127008023134343),(1401,12953452605),(1402,12952510513),(1403,124524082349806706055938108),(1404,1139544311555596466),(1405,12953550905),(1406,21270183513565901537836806884918157372),(1407,9187347845151943131182),(1408,1914081523981172806),(1410,7121289991997713752188),(1411,1139544860908806301),(1412,106115489988665),(1413,2271899778577775247328590166507564),(1414,20771479616325677961960456857401491490),(1415,8855306451275415355536),(1416,12953518141),(1418,132504104689837),(1419,2596450522304480576290483232964670),(1422,594269556353898501132059508880),(1423,3039579),(1424,106115490046105),(1425,66498742345067553988214924),(1426,104576584884156252092588111),(1428,14497275987),(1431,14497275975),(1435,562182363670296690680491524056165521154122),(1439,856718282523955312747640217679),(1443,1139544311555612853),(1444,76171477315286115515269330),(1445,13466573562360965169186),(1446,940873120095352201166554103893),(1448,1661879944915574858),(1451,1139544311555875029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fec48384b31379 0x28944dd81730c0e 0x6842cf8a470232 0xda44fa89b50e7e) (w 0x6436f839f079a 0x1eb4391802f002e 0x22743f887771126 0x1f404385f90802)) (q (w 0x194a2cfc8b3010a 0x1cfc08c8173144a 0x251c358865512a6 0x2447c88d1017e) (w 0xcc01b84bb096a 0x21c042859f13da 0x2b4004459f9166 0x21401b80330bf2))) (q (q (w 0x1cfe2cf87471166 0x26c2449c0ab0e01 0x167c3a3873f00fa 0x167e2fc84011166) (w 0x1a022fcc0a90011 0xb54164473f814a 0x3fc0dc81ee8e8f 0x227632d80ef0196)) (q (w 0x16442c7831d07ed 0x242627f824b1167 0x134a485c1730db5 0x157c225850715b6) (w 0x24640a749b18ac2 0x26de0d081e2936b 0x108615c84211321 0x2a624dcc4111399)))) (q (q (q (w 0x17d40f149bb85e2 0x6448a49bd8c1e 0x196a48ac39f0732 0x21fa44ec89d002e) (w 0x268c12049cd8a0e 0x268e48c85cd029e 0x209a354c6a90b01 0x97c12049e981b6)) (q (w 0x16024f5c2930332 0x147453949f5891e 0x122c12481b2940f 0x16342c783150396) (w 0x92c2c842498942 0x1d842ae88c7079a 0x924164899305e2 0x147427f84fd00ae))) (q (q (w 0x9d42c742498d1a 0x231c0e487630946 0x15c124855f14a6 0x92628e84ff09fa) (w 0x1bf4512c09f0e3d 0xd0c36f4a3b8f96 0x291e52484d7069a 0x1e3a52fc34709ad)) (q (w 0x1e624a5c87b1296 0xd1c37249e993d2 0xf5c2b483c494cf 0x36c40c8827107e) (w 0x1a0c48c88e502a6 0x299c26b4a758d1e 0xf5c1e24a67948e 0x1e5c3cc87a708b2))))) (q (q (q (q (w 0x29d63418a7511ca 0x291e5238a670fe9 0x291c37580ad1055 0x28ec4f88a5914ea) (w 0x2f44a5807b005e 0xd5c1248761076a 0x15c06581b30d1a 0x252c00784ff09fa)) (q (w 0xaa425d844b010e 0x15c06581b30496 0x1564236810709fe 0x167c27e82f1097a) (w 0x26a64d4800e93e3 0x252c51dc2970229 0x21c4634a479352 0x13f402b89f10aba))) (q (q (w 0x2a44ca4a5989fe 0x1ec39b4a678e0a 0x103453383d707b2 0x1b22533c5b70686) (w 0xa5c2d68a758ad2 0x299c3c2884d103a 0xa5c2d58a7494ef 0x20ac3be8831102a)) (q (w 0x16dc14b86c894eb 0x1fec40087770ad2 0x236c53a8a770fe6 0x14ec52385fd11c2) (w 0xd6c53345fd8742 0x1e9c1adc3d70ad2 0x1e4c3cb87a10f32 0xd6c41f4a47918e)))) (q (q (q (w 0x1fdc40c88271072 0x12ec25e8a470bfa 0x167c52c8761076a 0x27c42ae81f5118e) (w 0x15c1ab81970492 0x1a341d084ff09fa 0x40c2ae435b8972 0xd6e258835a8bfb)) (q (w 0x13424f8c5b91099 0x17c04c4a478b56 0x12c425c8a9294b3 0x1f12533c35b0ab6) (w 0x1344269834302e2 0x29de2db8a7c94eb 0xb1453380870ec1 0x231c25884b91432))) (q (q (w 0x13f402b835b0abe 0x278c2ed435b89fe 0x299e002865293c7 0x29f60bf817d0009) (w 0x1434083db078d 0x24b413685a50b42 0x2a06112821f055a 0x1952546c00511f1)) (q (w 0x12dc2c286b1091e 0x1434083db097a 0x239435a85a10b36 0xa5c56f82531502) (w 0x1c546826d125a 0x89410a867d0526 0x1d52496c2ad043e 0x2a344968005010e)))))) (q (q (q (q (q (w 0x85433e8293000e 0x23e2496c225043e 0x1e5a540c8d50526 0x2a02549c7b10526) (w 0x2a560428a81806a 0xa5c55c4a99842a 0x126c14a876e9537 0xcaa54fc2151536)) (q (w 0x16942d083c70e96 0x2aae1cf8794954f 0x1e7c3d082fd149d 0x1e9c46984bd096e) (w 0x16842cd849b0e36 0x52413f827d0b4a 0xab41358a9f042a 0xbf41a38aa691a7))) (q (q (w 0x12f425b87b90f76 0x1c743d686db07b6 0xc446982930e86 0x2a7c54c8a930072) (w 0xab410a826b04fa 0x234e01a86b08e87 0x143a682fd1291 0x2a3425e84c311a6)) (q (w 0xa5c1498adf000e 0x8543a1867d125a 0x1a023a1c225043e 0x2b7a469c0090146) (w 0x24b62df826b052e 0x1dba527c0071519 0xa4c14a863902fa 0x2f41284a99842a)))) (q (q (q (w 0xa9404180350176 0x2a7e3a18a99126a 0x1ec38c80a30ef9 0x2ace56f81850dae) (w 0x1e7c24584fb1555 0x1e9a555c2f705fa 0x2ad61e883db0b26 0xa5c55380191555)) (q (w 0x2ad401b8793068e 0x1e5c38d8251036e 0x20c043807b0d9a 0x2c540c287a10db2) (w 0xa5c31c81370282 0x2a6449a8a9f1566 0x87c10a8743054a 0x28c38e4743844a))) (q (q (w 0xe0c1ba49358db6 0x2d444fd4a99879a 0x14aa54fc34705fa 0x1532553c58f071e) (w 0x1aa42a646918d22 0x1aa62d185a10b36 0x2aae002800711e9 0x166c54f4ab3823e)) (q (w 0x11343544a9f8b4a 0x22fc46146a9891e 0xd447a4ab589fe 0x2af601a85de9573) (w 0x1a6255fc3990f8d 0x1f2438f84f107b6 0x28cc043807b0faa 0x1a662d285a30b42))))) (q (q (q (q (w 0x2b0601b803901dd 0x2b1638f80a30db9 0x1dcc2ef82950f51 0x24fa567c0e701d6) (w 0x252c3c780e90526 0x5c2ef40e9959e 0x641ab8a08959f 0x7cc0cb85df0d32)) (q (w 0x1f5c51987d50a12 0x1ea44a58acf043a 0x1a663a18773052a 0x282621489150f8d) (w 0x7cc50480e90f9d 0x15449f82930f1e 0xe401a8ab900a6 0x252a074c7430d32))) (q (q (w 0x73c1284699897a 0x128c55382fe927f 0x9440d682ff84ea 0x1ea4555812104ea) (w 0xa54107821d0432 0x1f6425e87731296 0x2302504c74301d2 0xe0c1b84aa784ea)) (q (w 0x279e4f3852a959f 0x2afa569c8c90276 0x2afa20bc417138e 0x2a6425683f70712) (w 0x2aac20b85910b1e 0x1f640db821d0432 0x12ba20bc74301d2 0x163c093831d096e)))) (q (q (q (w 0x49a256c8c90b22 0x164c09d84af096e 0x232625682c7071e 0x8741158ab31295) (w 0x94425688c90a56 0x21c041807b082e 0x28243a180e90fb2 0x74c2568250882f)) (q (w 0x3a43ec84170392 0x252a20bca090e86 0x9d45558219157a 0x3a43ec8417039e) (w 0x5c51940e98e86 0x177c01a894b082f 0x2852074c74301d2 0x1dcc01a88f502c2))) (q (q (w 0x12b6149878f052a 0x3a63a180e90f52 0x1b323a1c1c9127d 0xa3443d878d006a) (w 0x14a243dc0e9051e 0xd343fd452993ce 0xf6439b48c9868a 0x20c47b493f87ae)) (q (w 0x1eba504c7b313cf 0xe443d80e7122a 0x1540f980e9051a 0x31443d808300a6) (w 0x2bbc48a4ab3806a 0xbc05086d6957b 0x1ec38c808312de 0x2acc07482911176))))))) (q (q (q (q (q (q (w 0x1c01a89469177 0x22ec56f820f0432 0x86410780e90522 0x5c0f940e990f6) (w 0x93e041824f0176 0x282245dc3690111 0x2b02559c77d052a 0x29ec38c4a6d94da)) (q (w 0x1bec04f871c8e33 0x2acc38c829514f7 0x245407380e900f2 0x14c0f980ff14da) (w 0x13fa536c94700aa 0xea43794ab39452 0x26ec2374abf8e6a 0x1b5c054877c9583))) (q (q (w 0x2a43d946d78dee 0xa5437d86db15ab 0xd401780e90dae 0xa4c3c746d794da) (w 0x19f2536c8af0f52 0x1c6a546ca8d0526 0xc436c83870136 0x1dbc07486f9006a)) (q (w 0x2b7614986d7052a 0x2b862e28659019d 0x1bea574c2fd0651 0x2b5656e80e915aa) (w 0x2a6c56a80310db5 0x1b5e36b8add0f1a 0x2b5601a80310011 0x18ea56ec6d70106)))) (q (q (q (w 0x2bbe1e182cb1602 0x12578c0e503e5 0x2352580c221044e 0x2c0e01a8ab9051e) (w 0x2b7403d809b0d01 0x20c01a80e90dea 0x5c4a34add8dae 0x2b744a586d70106)) (q (w 0x2c6601789469627 0xdc00c88a51579 0x2c6e0438947114b 0x252c5898aaf1466) (w 0x2bfa557c6d715ba 0x88410b867d052e 0x11242624aff844e 0xdd412884fb06b6))) (q (q (w 0xe741c085570ab2 0xdc0768019073e 0x25ba1adc0870106 0x4dc1ad86cd052e) (w 0x85c58a8083055a 0x1b5c56e8aff04d6 0xa5c3cb435b955e 0xa5c46a4aff8ef6)) (q (w 0x122420d496f92de 0x28cc1288ab501d6 0xf8c4114b13835a 0x1bb249fc93f0e4e) (w 0x163a593c6f10a12 0x8c40ca81d309b6 0xe041ba8a3312fe 0x5c043839f073a))))) (q (q (q (q (w 0x40c041802f0032 0x2cb64a3896e9657 0x3a413782ad1656 0x20c1ad8aaf15ba) (w 0x2c4c23a4b2b8dae 0x1d0c517839f073a 0x20c1ad8aaf01d2 0x1b5c04380191656)) (q (w 0x65425881269627 0x2c4c1568103026e 0x2c4e0178aaf15ba 0x1e9c1ed84950b8d) (w 0x45414b871b0f4a 0x230c1ba84ff07ca 0x7cc1d0838115fe 0x16942cd839f073a))) (q (q (w 0x2c4c125825303ea 0x6400b808700f6 0x20c1ad8aaf15ba 0x2cb21adcb2b0dae) (w 0x1b5c56e835b0106 0x1e8414b878486b7 0x1e5414b8778892b 0x1b5e28e858e8b8f)) (q (w 0x24b2557c35b0b8d 0x2452496c94b04d2 0x171e1ab85c70972 0x1334521ca430f49) (w 0x1ad426a85830a0e 0xf1431d88e50b92 0x16942d0859b0b8e 0x1e7c3cd873d0f22)))) (q (q (q (w 0x252c1578163153e 0x1e4c24a86d9068e 0xb3425c879c8b8f 0x141c22b8a428e7b) (w 0x248c341858309ae 0x1cf4196862912b2 0x2a7c1a3879f0b8e 0x1c6c36c879307b6)) (q (w 0x58c2d285a10b36 0x28ec24a894b055e 0x24f457f85a5006e 0x6340c5894b055e) (w 0x25bc03d8aaf055e 0x9bc12980870106 0x24b4078894b04d2 0x1d41c6806e892b))) (q (q (w 0x1254155438d803e 0x1b4224ac94b155e 0x9a415545c78146 0x1e6e01a84948e7b) (w 0x48c496c31d095d 0x74c3a185910b1e 0x25be082806e927b 0x1ac454f894311ad)) (q (w 0x58c0c18655097a 0x2b543a68949055e 0x125401c887b1606 0x20c37a487b8106) (w 0x19f243dc79b10f6 0x2b8a51dcaab051e 0x26c56a4a438a0e 0x125403d879b0d02)))))) (q (q (q (q (q (w 0xa3c3e4449590f6 0x24fc4bd428f8f2e 0x125604184948f37 0x164243dc227055d) (w 0xaaa496c58f125a 0xa8a49ec269127a 0x24841fb493f937a 0x25ee1c783590632)) (q (w 0x157c4dec2f11541 0x2a842b04aaf8aba 0x2abc296838b058a 0x2a8616383548a5b) (w 0x5c456ec44d09a5 0x2c0e011807095c7 0x164a589c26f0551 0xf124bdc58f12f6))) (q (q (w 0x12cc2374b2b8aee 0x9c42c7446f89c2 0x12742c74b2d8a4e 0x2cce0c182ac9663) (w 0xb7a1a9c3530591 0x2cd61ba839d0006 0x2c5e2d5848f162d 0x1aba59cc2830b21)) (q (w 0xbc423846af9326 0x11fa59dc5590216 0x2ad40f74b3d8232 0x2d0e2b585a69683) (w 0x259441885b310a5 0x292447787ca968b 0x104444785a691df 0xa54544488f8ada)))) (q (q (q (w 0x7c40ac82ae9493 0x56e0ad82aa82b3 0x1c0a544c0b903e1 0xaba5a7c8050752) (w 0x2d4e0bf8b518426 0x13425aacb4f1021 0x106c2824b598d06 0x5f413f82a896b7)) (q (w 0x2c0400386b096bb 0x23425afc2270442 0x278426a4b618106 0x2204361868307a2) (w 0x61c33e49e18686 0x62c33e4b63831a 0x15454c4b65830a 0x18e610a86389533))) (q (q (w 0x62255dc5211575 0x16ac4fd418986a2 0x1d8e003876293f7 0x13724f5c56b13d5) (w 0x16ac28944dd8b52 0x2a360038a8c8a27 0x45206bc53501ad 0xa6434341158b3e)) (q (w 0x108605b84208d0f 0x2cf217fc0cd05fd 0x16c45714b3d8aea 0x19b6001866c95c7) (w 0x1a2a1e9c5b707a5 0x33449e468b8b56 0xe36065838c927b 0x296a44ac5b11129))))) (q (q (q (q (w 0x100c33a4a5b8b52 0x1b0e2db86c28ceb 0x114a38bc5730e2d 0x109458644538b62) (w 0x133621284cc961b 0x292253ac5b714e9 0x15bc08d4a498aee 0x15262d885488237)) (q (w 0x268a4d8c5ab1361 0x10044f049a3852a 0xcf62d5833c93c3 0x179243ec40110f9) (w 0xc1c645e587d6 0x296e2b28a5a871b 0x1c5a361c4010d85 0x159c58b47178806))) (q (q (w 0x223e29b888e962f 0x2782442c5ab1109 0x25fc02549e18b6e 0x27de45f89f696cf) (w 0xabc155817f0cd1 0x28c37c871b01d2 0x1b6401a8a6d0152 0x8d414a876f0062)) (q (w 0x3a614987990526 0x2b7a149c6590829 0x3ba334c213041a 0x7ba5b4c1b90006) (w 0xd6c3bc4b6b8396 0x2dbe16f839c96db 0x39e0f880e7155d 0x2f2256c28d0959)))) (q (q (q (w 0x3a450a81f3006a 0x2dce0d2800696e3 0x2dd641f844d10a5 0x171a0b0c16116e1) (w 0x2db415745c7813e 0x12b614a8161095a 0xaaa188c31108b9 0x3f40f846698cd2)) (q (w 0x2dde22184fe96e3 0xaaa5bccb6b0511 0x12b25bdc20d16d6 0x2b7a5bec0e916e2) (w 0x1dcc5bd8b7d1472 0xa5407484ad051a 0x2e2074c29516da 0x1fd2072c1f101ca))) (q (q (w 0xaaa146c6e5068e 0x1134427429584f6 0x5fc3a844ad9076 0x1c321477382fa) (w 0x28e60bf817d14fa 0x1a8a5b6c7cf041a 0x85c5bdc005000e 0x2df6081817d041a)) (q (w 0x204a5bfc2fd0791 0x120a5c0c80f0a12 0xd6c0f74b8385fa 0x2e1e10682aa970b) (w 0xe62074c16101d1 0x23cc2c14161870a 0x33409389789713 0x2e1e1348b869717)))))))) (q (q (q (q (q (q (q (w 0x2ad24efc18d13bd 0x14a41704b8d835a 0x142453342e18952 0x1400386a311ae) (w 0x1400380be971f 0x68e0d187629723 0x12a5c9c0070171 0xf6c410404b82fa)) (q (w 0x5fc1574b958e6a 0x25e40ab82a8972f 0x130420d415784d2 0x2e66226854c92f3) (w 0x27ea5cdc36909f9 0x942441c5131106 0x4dc1564b9d835a 0x2e8610b82aa973f))) (q (q (w 0x163a5d1c1d309fd 0x166c3484ba58a52 0x27fa348c5a30b42 0x2e9e1cc839f05d2) (w 0x9ac0908b9d05fd 0x2ea617483bc85ff 0xdc25d5c25304a1 0x12ac2954bad879a)) (q (w 0x157a255c92d174a 0x7c25d7c5250712 0x5045d24bb1802e 0x2a3c26e4bb38956) (w 0x160a5dac5a90aca 0x1ad4521c3c51486 0x15a445488810c7a 0x2ee62988bb4976f)))) (q (q (q (w 0x2bde2b4888115ed 0x7925ddc2270ab9 0x8845c841e58342 0x2e425ddc55d1776) (w 0x1bea5dec2110436 0x157a5dfc0e9092a 0x1c37a422d845a 0x1542804bc1800a)) (q (w 0x298e53185909787 0x2f1600380050d61 0x2f1e00380050175 0x85c1098b9113ed) (w 0x1c002874c9793 0x3c07487709797 0x2cf433984ee979b 0x684339c5710822))) (q (q (w 0x13bc349814e979f 0x2f4648c88b88d27 0x2f4e303890702a9 0x2f1406d81190482) (w 0x12cc2588adf0c86 0x6842b880e9096e 0x299c1378a4f04a6 0x145c8876312ae)) (q (w 0xaac13d827f000e 0x2f540f6867c97ab 0x1d8c00380050172 0x2f56155827b04fe) (w 0x20525ebc51d0ab9 0x9125ecc7f505fa 0xa5c3c64bdb8aea 0x63443d4bdd81d2))))) (q (q (q (q (w 0x78a5eacbd517bf 0x104406d8b3d13b2 0x27660d082970a72 0x19aa5f0c26f04a1) (w 0x3e422f830f06f6 0x120c27984ef05c6 0x27640a78433086e 0x241c2b684110232)) (q (w 0x265c2fd89cb111a 0x36c0d081e30bee 0x2d7a171c2970a76 0x2f8452782e30962) (w 0x1834321895714ce 0x131c05e80bb0c66 0x85c33e81f50a7a 0x2f5411082271722))) (q (q (w 0x18ce137858e88bf 0x89c110800508bd 0x89c110800717aa 0x2b7a22fc4b317aa) (w 0x89c110845f096e 0x1ee222fc93b17aa 0x20ea335c5710ada 0x1447b49d98a76)) (q (w 0x144694bd5800e 0x3a44db4be3800e 0x1c0028642936f 0x299e0038a6697cb) (w 0x17be0a885ef0655 0x1cba4dac9b50bb5 0x176a5f3c6e90146 0xbc442a4bd197a2)))) (q (q (q (w 0x16ac5a142eb85d6 0x2c240f14b4381d2 0x94c11d86c911c2 0x193e074864e9613) (w 0x2e725f4c1a915f1 0xe2c4614beb8242 0x2fbe10b81ec97db 0x2fc6477852712d1)) (q (w 0x17fc2a6842f136d 0x3a444085db0d4a 0x1c941f7859097e7 0x203a5fac8131006) (w 0x216c3e94bf78a72 0x27c415149f393e6 0x16bc47149f18d66 0x40c0c948e38d66))) (q (q (w 0x16e42da884a8327 0x2fee2478b3c97f3 0x122c2f284bd0249 0x3a424a87ac824b) (w 0x2ff60d685008bcb 0x2ffe5148489024d 0x2832600c1850559 0x2041e34a0d819a)) (q (w 0x22442a640818aee 0xf7431048918aca 0x8261a4820887bb 0xf721a4c5070815) (w 0x145457043dd87c2 0x216420643e18a12 0x171242cc3dd0817 0x1a9a570c20303f6)))))) (q (q (q (q (q (w 0x204c2b5880f1702 0x2fdc20c88088d4f 0x272c23f4c038a76 0x301e5708622980b) (w 0xd2c31083dd1699 0x1ad434184d10412 0x133c22b88588413 0x125a104c6b50412)) (q (w 0x30145a1434b8baa 0x176a1eec56b091e 0x5e452f44578b0e 0x28403c872482f3) (w 0xc401a86e111a2 0x133e28389f4892f 0xdc224bc4970f8d 0xf1a1b8c505117e))) (q (q (w 0x290a23dc58508f6 0x1d422c3c9230c6e 0x133c40545d584fa 0x12dc25e8ab3101a) (w 0x9f41128750899f 0x21663ad82ad055e 0xab4511887b0ba9 0x21643ad87729487)) (q (w 0x175613c85d48eb7 0x2d0a267ca8f099d 0x8842af47738b92 0x16ac32748598a3e) (w 0x297e2cf84b7101a 0x20242d5853b099d 0x167c25b84c1101a 0x1ebc2b5879501d2)))) (q (q (q (w 0x125c0ae82ad04a6 0x2fdc0d08a5e899f 0xab412984cf101e 0x1ebc2b5879502ba) (w 0x7243a844cf892e 0xab4155817f02fa 0x72c02981b294bf 0x133c24b8a5f169b)) (q (w 0x202c2ba85da899f 0x164c28e849d116a 0x267a52fc0e90b22 0x754039806f0026) (w 0x18dc1c94013839e 0x146e1bd851a980b 0x274e074857113a5 0x1642604c5751015))) (q (q (w 0x28c3924c0b8a3a 0x1b843ad89a0981b 0x6043708805181a 0x27c38149a1892e) (w 0xa043a887250e72 0x2684511880504fe 0xab42678813092e 0x203a24bc9a1092e)) (q (w 0x88415544cf8ae2 0x303613f87509343 0x202c40784a30dad 0x902607c5750ae2) (w 0x30460a781e183c2 0x3042609c4b31019 0x1e44684c1181d2 0x1c94370802f182b))))) (q (q (q (q (w 0x105260bc0a5015a 0x340aa84370232 0x18642ee85d300ce 0x79c4db8199033e) (w 0x19e07480db03c6 0x14ec2ed8919146d 0x18660cf864e8ba7 0x304260cc1711825)) (q (w 0x2012608c5e70c02 0x203260bc7c7182e 0x30760b88c1b8962 0x80e10180d303c5) (w 0x28f260fc4bb0fe1 0x2bec4db4c218a76 0x5ae0b586e09847 0x28aa612c4150865))) (q (q (w 0x44408b80d901a6 0x30866108794984f 0x59c24782090181 0x12e440584b3101a) (w 0x15ac3a788070fba 0x202440285ad0b3e 0x5440aa80db01a6 0x1032104c9eb01d2)) (q (w 0x220410443a7874e 0x2a1447588a911b6 0x167c2b585db1232 0x82607488050b5a) (w 0x27ae2d683d7176d 0x2c017816b1455 0x201c3ee808511a2 0x54c4f588030e9e)))) (q (q (q (w 0x1f743278197184e 0x176c48c874f100e 0x20142d6859f0ad6 0x2e088811701d2) (w 0x58c0a980db1479 0x1e540058253055a 0x15ac60b85db1232 0x204c40285ad0b3e)) (q (w 0x1ebc08c880b01d2 0xaaa005c4970ef2 0x2c104416b8a16 0x1ebc24b87790f2a) (w 0x82645a88111026 0x7d42ee8bf30825 0x94c12f82ab0b86 0x2a5c4e981190222))) (q (q (w 0x265c2ff86a70406 0x68454285db11d6 0x22d4104880f1702 0x3a43a788071022) (w 0x15ac24b87790f2a 0x16b42cf8c170f5e 0x542104c813100a 0x142e3928a4302c6)) (q (w 0x2a14475824504ca 0x3a42b585db1232 0x16b42cf87af0016 0x305c1048813100a) (w 0x2792005c4970ef2 0x89c3818751030a 0xab415582210452 0x144c60946a784a6))))))) (q (q (q (q (q (q (w 0xf8c28549eb9012 0x1ad4610880b13d6 0x9143038601120e 0x14ec3bc856b01d2) (w 0x12e4405450b8f2a 0x142c521c11913d7 0x1e5429d88090ef2 0x125c3d7800b0d4e)) (q (w 0x8244028c171026 0x3a408c89e28017 0x167c2b5864e8a17 0x6845fb88050b5a) (w 0x82400586a7101e 0x204c3ca87af100a 0x5b4266400b982e 0x1a9e074889a8413))) (q (q (w 0x28ac000829301ad 0x58c0a940d7833e 0x2ac03382a2833f 0x24642ff865f0527) (w 0x3a42ed86c90c2a 0x19a44dc53b0b76 0x21ac033c14f0156 0x3a430785e70bea)) (q (w 0x1d3c40280db0a76 0x307415149e3900e 0x8f435c4a2b8b76 0x28ac30789e30bea) (w 0x247c44d85751016 0x3a43a788071022 0x36c3e388050b3e 0x3a4149489b8f2a)))) (q (q (q (w 0x142a149c53b0b76 0x9244ab880b032e 0x112c219840f13c7 0x197c06d851d0aba) (w 0x3a43ca853b0d92 0x202c60e815297e7 0x2fcc40781a10a16 0x17fc32f829303ea)) (q (w 0x176c36486151232 0x167c074874f100e 0x36c29d88050b76 0x7d45eb42938f2a) (w 0x183c2198a2b0896 0x53c2f585e70cbe 0x2014074823d183a 0x103c3ca80db0a76))) (q (q (w 0x203c2ba880b0492 0x1f1c44d82930ae2 0x1ebc24b87790016 0xedc250842c9457) (w 0x7fc4a087030772 0x28ac60e893f03ea 0x15c44058803101e 0x226c14985750aee)) (q (w 0x1ebc074853b01b6 0x2c24b87790f2a 0x7fe40287c70b76 0x176c48c8a4302a9) (w 0x125c3bc87af01d2 0xa4e40285bb0b3e 0x1854151814b0489 0x3a454285db11d6))))) (q (q (q (q (w 0x20142dd859f0f5e 0xa8a1dcc4970ef2 0xee4149414b8296 0x15d44f542939012) (w 0x1ebc45a891f0526 0xa4e0ff88090f8e 0x46444dcc19029d 0x278c07484191016)) (q (w 0x24fe07485db1232 0x3a4608860f0545 0x278e40581191832 0x65c0ee89571806) (w 0x1e54601824883bb 0x181c483889a9457 0x28ac40581190482 0x1e54074893f03ba))) (q (q (w 0x142c4f541dd9012 0x1e541dc81db1137 0x20142dd880903ba 0x125c3bc800b0b3e) (w 0x77c4f143b98f5e 0x1ebc0ee83b91456 0x2c24b87790f2a 0x202440285bb0b3e)) (q (w 0x13bc28d84f283bb 0xee6350841303bf 0x146e2e185c50bba 0x78a0fbc1fd03ee) (w 0x90408881f70296 0x23ac4cb86150bfe 0x6842858a850bb6 0x201c0ee880f17ee)))) (q (q (q (w 0x1e543d780e90e9e 0x2c2bc84970ef2 0x14f440285bb0b3e 0x77620c82488297) (w 0x15d42b8880b101e 0x7fc40482930296 0x52e3e3800b0f5e 0x197c35c823700cd)) (q (w 0x176c36489190bfe 0x19e2dd80e901b6 0x1ae411b829f029d 0x5c445c41ff81d2) (w 0x120c23f830f01ba 0x3a411b84b91016 0x95c40385c50cfe 0x2a5a149c2550e9e))) (q (q (w 0x142e405829f8232 0x177406782930972 0x17fc0ff80d30b86 0x2a142ed89d71232) (w 0x95c2dd80e909c6 0x247c033880904aa 0x1f1c0a58811116a 0x2c2bc859f100a)) (q (w 0x1ebc3ca84970ef2 0x2a5a0ffc8070e9e 0x13cc02485c1022e 0xa4e0748a85132e) (w 0xa4c14fc29f0825 0x36406085c30bba 0x185c2ff89b70406 0x7fc40781a10bb6)))))) (q (q (q (q (q (w 0x1d3c40387dd00ce 0x125c3bc879501d2 0x95c40285bb0b3e 0x1f1c3d7814b04aa) (w 0x19e48f88b51022 0x36c571890d0d71 0x123424e880d147a 0x202c40183ef0b26)) (q (w 0x19c2ba85770472 0x125c3bc87951022 0x96439282530016 0x19e3e387af0296) (w 0x7fe2ad83b7112d 0x1d8420784330896 0x302c1f883f307de 0x36c29d88050a3a))) (q (q (w 0x203c14e89b6876f 0x1b242ff865f076e 0x3a429d80db0bb6 0x94c40285bb0b3e) (w 0x7fa14ec2590e4a 0x302c1ac83f308c6 0x7fe40488050a3a 0x78c14d89d103ed)) (q (w 0x7de0d0825701d2 0x1774350829f03bd 0x7dc06985c30b8a 0x176c4cb89190bfe) (w 0x203c5fb81a1150a 0x1d3c403829d03fe 0x16ec2cf857901d2 0x95412b8253100a)))) (q (q (q (w 0x77e29e82590e4a 0x15c45fa851d101d 0x96403381df0aee 0x1ebc3e3814b04a6) (w 0x15e424b87790f2a 0x1ce43a840678016 0x9120a5c27b04fe 0x113460d41df81d2)) (q (w 0x7fe006843503ef 0x91620a81f70865 0x7fc0f38ae10cb2 0x77c08b811101ae) (w 0x1d3c40387dd1016 0x2f6a06bc0db01d2 0x264212ac0e90232 0x45c08881fb03fe))) (q (q (w 0x90410181e303d2 0x3a43a788070fba 0x68406b41e981b6 0x197c12a880b03d2) (w 0x1b2430c88eb0bfe 0x35e0748a850bb6 0x27aa0f4c27b1819 0x3a454288eb04aa)) (q (w 0x35e2d980d71012 0x13ba0fdc4d31019 0x195c06084130a1a 0x7fe4e9880e8183) (w 0x1de43ca80d70f5d 0x204445a859f092e 0x3a40aa40d7900a 0x3456c425781b6))))) (q (q (q (q (w 0x362198435082a 0xe8c30e869d0a31 0x10cc2a68551082a 0x21d432f829b8b66) (w 0xa742f58256853b 0x66406d88110af2 0x202c1678c1e853b 0x234214fc7af0aea)) (q (w 0xaac04281e9071a 0x81438181f51506 0x202c0fb823d053a 0x15d42b885771006) (w 0x2c4028067116a 0x20443d784970ef2 0x52c156423d8f2a 0x52e074814f02c6))) (q (q (w 0x3402381b309fd 0x103c407874f0fba 0x1de43ca80db0866 0x1342e0400d892e) (w 0x52c08b800d053e 0x71c32b861f06ba 0x141c5aa83a30376 0x15342a8829b082a)) (q (w 0x22343528433086a 0x17ec2fb85f5120e 0x3a43a787dd03c6 0x20142d988b50af2) (w 0x1de43ca80db0aee 0x202c2b881f7092e 0x19c40887af0aea 0x3606b823d0016)))) (q (q (q (w 0x95c2f488eb047d 0x67c157404d81d2 0x105421986651232 0x1340888ae10cb2) (w 0x7dc11e800d03ea 0x3a43a7880701b6 0x19c24b87790f2a 0x15d440588b51022)) (q (w 0x363d780d70ae2 0x343d78575147d 0x128c20d400d81ae 0x1d440cb86d712ae) (w 0x88411381e303d2 0x36c2148bf303ea 0x1e5429d85db0bfe 0x2a1447581ff01d2))) (q (q (w 0x16dc3ca80e90a76 0x2eea026c45f101a 0x9fc0f480d788ca 0x67e48c81548297) (w 0x123459e81bb8cf2 0x255c207814b0dae 0x46428e880901d2 0x123436b41c79016)) (q (w 0x1474207814b167a 0xb1c3b586348297 0x24842c841ff858a 0x2f5c13d8463047b) (w 0x15c3b088c70366 0x272c0a584fd03fe 0x3a40cb82410c0e 0x202c08c851d08be))))))))) (q (q (q (q (q (q (q (q (w 0x1de43d7800b03ba 0x78454241ff892e 0x52c33c89d70b9a 0x4640ff8957038e) (w 0x1e5407481dd1016 0x202422f880d0b6e 0x167c4028067009a 0x1ebc24b87790016)) (q (w 0x68444d41c7801a 0x20240e3880f17ee 0x167c3ca87af009a 0x20342db84970ef2) (w 0x19c005800d08be 0x303c3a8404d900a 0x71e110822703d2 0x29dc16483050fe1))) (q (q (w 0x21ac24684a10d06 0x112c1788433085a 0x36c0e3894117ae 0x9240ee840f1012) (w 0x15c44058803101e 0x1342ce85750aee 0x1ebc006845f101a 0x2c24b87790f2a)) (q (w 0x53a006c067100a 0x13607481310222 0x3a40f0c23702a9 0x11cc12241ff81b6) (w 0x1964285823f89c6 0x1340ff81e315c2 0x1b2448c85ff0cbe 0x201c40885b30bb6)))) (q (q (q (w 0x20142cf80e90e9e 0x1d420ffc0db0a76 0x112c5eb8221044e 0x924251840f0866) (w 0x6ca122c7950a76 0x255c27e80cd00ae 0x91420d8257895e 0xc742db86c90cbe)) (q (w 0x147436b8c0b101a 0x1ebc07481ff08be 0x19c402859f0016 0x14ec214800d04a6) (w 0x125c3bc879501b6 0x9160748a9683ff 0x16cc2ed85ff1845 0xa7612980e91022))) (q (q (w 0x91451b81631611 0x20342db85db1232 0x203c0d0829d08be 0x3a429d80db03fe) (w 0x125c3bc87950f5e 0x19c402859f0016 0x24640f041ff801a 0x3a440885b30bb6)) (q (w 0x167c402800d116a 0x5ac3d784970ef2 0x3412980670f2a 0x16cc45a85db0bfe) (w 0x3a42cf88051022 0x4c445c416b8f5e 0x141c15041e181d2 0xc3c2c780dd1172))))) (q (q (q (q (w 0x33c59e8483091a 0x170c2e285dd0cfe 0x76c25c880b03c2 0x1d3c4038199046e) (w 0x2024129857901d2 0x16420edc4e301a6 0x7d458841e18a42 0x76c5218244853b)) (q (w 0x246454289d71012 0x3a436488750bb6 0x3a42d98a9683b7 0x171214fc80f0342) (w 0x104c27886590a1a 0x265c06082930092 0x185a149c0e9150a 0x3042e0829315f6))) (q (q (w 0xa7c08c81170222 0x34c0ed880f0342 0x2a144cb816b01b2 0x1f7440888b50b66) (w 0x1ebc074874f100e 0x2c24b87790f2a 0x94c03388050b3e 0x202a0b5c1ff001a)) (q (w 0x203c0ee89570296 0x76e3ca81970342 0x202c18e814b04ad 0x77428e86d71816) (w 0x94c24b87790f5e 0x19c005845f001a 0x52e0ff880902d6 0x54a12bc6590771)))) (q (q (q (w 0x46412b85c501ee 0x1340f181c1048a 0x2a144cb874f100e 0x3a42ed85ff1232) (w 0x76c54b40f78b6e 0x20240748a8513ae 0x70402481e484af 0x13c420986590002)) (q (w 0x44428d81c509de 0x34c12b8119022e 0x52c40780f701b2 0x275c4cb85ff03b6) (w 0x201c3ee8a850bb6 0x1e543d780e90e9e 0x2024006859f0af2 0x125c3bc81ff0a7a))) (q (q (w 0x5ac22f880d0b6e 0x640280670016 0x302c18e8903095d 0x2fdc51580498dae) (w 0x1e540b5845f0002 0x3412980670016 0x1a0c52f81fa8003 0x1c942f3891907de)) (q (w 0x4c409a8261009a 0x139c14d404d84a6 0x17ec2fa888d0d4a 0x67c33240d383c6) (w 0x34c5708659047e 0x201c06d81f7009a 0x15e43ca80e90e9e 0x1de451e880f1016)))))) (q (q (q (q (q (w 0x20142cf800b092e 0x8ec11c859d0b2e 0x200c2ba880b001a 0x1ebc00085710aee) (w 0x2f5c1788920809b 0x20440e38c0b1282 0x15c4401880f009a 0x3412980010aee)) (q (w 0x600587af00ce 0xd4a005c27b0365 0x464120400d86a2 0x19e0d381ee809b) (w 0x14b2069c41107b9 0x163a07bcaaf039a 0x203a098c1d3039e 0xbc409541358a62))) (q (q (w 0xd62095c94117ae 0x25045eb8c0b05e2 0x5ae20c8b468297 0x67e2e4834309ad) (w 0x22e206ecb4b01b9 0x71e48c81c581d2 0x76e0e581cf03d9 0x27520f6c2cd0861)) (q (w 0x134a0fbc57705fa 0x180c5ed41fb8856 0x7aa0ffc1191172 0x4e0e580cb0026) (w 0x84c2ea8c010ea1 0x8e60008c17041a 0xaac157818b0ba9 0x7ba11ccc170472)))) (q (q (q (w 0x7a4600423b842e 0x305c10682130ea2 0x62c0f4423f8002 0x305c11f82ab055e) (w 0x159c2b4881a83d3 0x95e2b2881e847f 0xa4e42983d71041 0x95a14dc5690b0d)) (q (w 0x159442142578ad2 0x11ac2b0429f8ace 0xd0c37542a18592 0x2142167c8c90dbe) (w 0x95e12b88230ade 0x2bda182c5ab1055 0x27e437e435187ae 0x88c2af43539356))) (q (q (w 0x14743b0435d8a4e 0x15bc2b98842876f 0xf7625284d68773 0x1b8a209c5731051) (w 0x1f9a232c6f107ae 0x125e15b87df0e2e 0x129640285bb0f8d 0x208a257c1970c9d)) (q (w 0x108c2a544e78ad6 0x4643e844f1884e 0x1c6c29a87348a17 0x206c2b6881e8a33) (w 0x1c00443b98772 0x15ac3dd451b800a 0x15c43fe4521909a 0x161e02d806e8a97))))) (q (q (q (q (w 0x2112273c57709cd 0x9d45f545d5935a 0x128c14286d68bd7 0x19e10780668bef) (w 0x17ee29c81a10c9d 0x1b4a301c0a50e4d 0x204230cc0a5015a 0xcfc1d34135826a)) (q (w 0xe9e4c486b8867f 0x8fc4118573108d 0xe241c88070847f 0x21042b9881c8723) (w 0x21342b4881c8c3b 0x1fe424787fa8c6b 0x19f41008b7a8cb3 0x202429d87948cff))) (q (q (w 0x1400386808d43 0x1d864bb88088e9f 0x1e5600280070ca9 0x1d8a150c53f0541) (w 0x147c2ae47f984ea 0x201e479857e9007 0x194a407c137178d 0x19f400280070a72)) (q (w 0x14e429b879c912f 0x226c4ec87a29137 0x293c2ba8bc49137 0x1ef42ba88429173) (w 0x6343b1466b8cd6 0x211a255c26f0956 0x117c422456d8ada 0x1efa464c8471082)))) (q (q (q (w 0x23463db87bb1732 0x2e42481c18716f5 0x2dea486c27f04f6 0x87c11286390a6a) (w 0x208429a8796923f 0x9fc13d88b8927f 0x33413d892c92ef 0x21142b988209313)) (q (w 0x20dc2b988189323 0x27460eb84fe9357 0x1f024e9c56b0f71 0x21324eac5750ace) (w 0x21024ecc5b70b5a 0x214a4f1c7bb0232 0x1cea4f5c7a70a6a 0xa34442473b84f6))) (q (q (w 0x32c066819493f3 0x28de10a82ae9457 0x2f32485c90b0f75 0x17ea51ec49517ba) (w 0x139c47445fb8ae2 0x15c42b5885089cf 0x28fe2b287bc91d3 0x1b8a521c8e90f82)) (q (w 0x15a440c4a5f8ad2 0x297e52f86f0952f 0x1d4256cc6b50a25 0x3002570c26904d6) (w 0x61c1544ae384d6 0x1c3405587d295ef 0x15bc2bb87bc95f7 0x1ec42b8881e9613))))))) (q (q (q (q (q (q (w 0x15dc37d4b099612 0x14d44254b118e0a 0x14ec3844b3d8f42 0x15dc3c647098df2) (w 0x143aa4b4b8f2e 0x15cc5924b99800e 0x2eee5e38be0964b 0x27943814bdb8346)) (q (w 0x1bcc05486d293cb 0x27c3a745c78b8e 0x9fc60046d39782 0x2fd605486da97e7) (w 0x300e38983a910a5 0x30360c281910f29 0x237a607c18b10f5 0x1b3c40548df8426))) (q (q (w 0x304640987af0e4a 0x304e380809f0e45 0x2a438283d70e25 0xd0c4064c1988ca) (w 0x304430488db081a 0x18263cd88b10972 0x3046386809f0e61 0x161260dc0e90f5d)) (q (w 0xb3a60ec8010cb2 0x274a60fc185030e 0x23a451f49d393aa 0x28fe3b1895691d3) (w 0x2142610c26b17d5 0x211a14fc29f0ada 0xc222b6c9d513a6 0x274e46182c7071e)))) (q (q (q (w 0x275610687631791 0x140a611c445073d 0x14cc3df4c298716 0xbcc1ce4c2b8f6e) (w 0x2f2200ac027002a 0x110c20d4027841a 0x7bc5198217171a 0x14cc41d42f3835a)) (q (w 0x14dc4274bc98a62 0x34e29b80d2985b 0x30be3fe83450dd9 0x20244748b811129) (w 0x204c4088b55101a 0x213452d88489013 0x1ff452d880091d3 0x1f0408c88469703))) (q (q (w 0x1754069884a9863 0x214c427883d108a 0x3ac4a340d38f7e 0x30b441e4c338cb6) (w 0x2e043ff4bc99792 0x23a6474884a9703 0x2bda616cb810686 0x30243d74af784fe)) (q (w 0x1384462897a9813 0x244261ac4a9030e 0x30d2488c763000a 0xf945a3891104fe) (w 0x2b06259845f1582 0x26325c9c0051725 0x10fc0f8498d9102 0x2d5c1de4c3597ae))))) (q (q (q (q (w 0xe641cf82e90882 0xdce1b9892c85d3 0xe7a2aac27f0aa9 0x26325d4c3991752) (w 0x9ec4e44c37889a 0x14a42aa41b98372 0x14aa294c27f0946 0x13aa0b0c9c702c2)) (q (w 0x12245a38bc70426 0x9bc5ce84c51842 0x7c407e81a28a57 0x24424e3cb1303de) (w 0x15ec5ac49118426 0x113444a86c31102 0x2e322bdc3430a66 0x2e724e4cbeb0836))) (q (q (w 0x2fba589c26f173e 0x1d8c00280070172 0x2e7e0a0819496b3 0xf725f5c1d71741) (w 0x7ba1eec533089a 0x2da40f84c398ec6 0x14244fa4b6983de 0x30ee13e886c93eb)) (q (w 0x2a42267c4cf0f5d 0x15943b64a91891e 0x63461c4c3d94ce 0x1d9c15582af04fa) (w 0x7c45d880ee9873 0x30e661c85c6987f 0x20725facbf50df5 0x2dc41574c418a26)))) (q (q (q (w 0x52461c8c43961e 0x31165d88a889873 0x2b9c6224c4780f2 0x29ee0748a7a95cf) (w 0x2a2654480eb03e1 0x2de2624c5091129 0x2ed2625c2af030a 0x1a0435180e907c6)) (q (w 0x2ed632988f911ae 0x30e46238c4b0555 0x1a041328bb49873 0x304a5dac8f911ae) (w 0x23f2625cc110d86 0x311c15582af0026 0xbc099894691fb 0x1bd247ecc3911fa))) (q (q (w 0x23f410a85f98bf2 0x8544f24c3980f2 0x63c1564c4d91fa 0xfd4002818f84fa) (w 0xd8c1de805f0586 0x834626839d0d8e 0x1e41098217042a 0x23f461c801900fa)) (q (w 0x2ea42228c28877b 0x14cc4224c29873e 0x112627d84489873 0x23f410a83bd0b8d) (w 0xec2488946877b 0xc0778a14989b 0x84c06289d481df 0x313e017807913ab)))))) (q (q (q (q (q (w 0x3146017808513a9 0x139c62586091825 0xcc53d8b550f36 0x12cc1de8c4f18a2) (w 0x182647e8217042a 0xdb42a08c291429 0x8543048b19035e 0x18261de88fd042e)) (q (w 0x1824077802f13a9 0xef40a488fd0426 0x1134074898c877b 0x190c35188f90caa) (w 0x235c0748a5a8c13 0x1e432986a311f2 0x19b46268b550b8e 0x85c10a81f50292))) (q (q (w 0x2272614c3bd11fa 0x5246148c4f81de 0x30a61de88fd0426 0x84c0a484b3189d) (w 0x2c62628c3bd11fa 0xcc6254c5380f2 0x29ec52180850f36 0x2d546148c5118a6)) (q (w 0x23f410b8135042a 0xbc09a8bb5077a 0x85c1de8c2918a6 0x30b42494bb591fa) (w 0xe6416583a11702 0x313c02a8491073e 0x2ed458c80850f36 0x30a46288c5314f6)))) (q (q (q (w 0x85410b8213077a 0xef60a488fd03ea 0x27ca248c4b105e5 0x8a448f44938292) (w 0x247e0c58c0c91fb 0x91a121c0e90485 0x3a4120424781d2 0x26de29c89b68483)) (q (w 0x5e24f9c40315d1 0x9bc4bb41798b72 0x14a6066852892ef 0xf7a33ac5730ce9) (w 0x14e40f243df81d2 0x80e29a820283cb 0x7fa56ec5b115b9 0x16cc19f41ff81d2))) (q (q (w 0x1362ba804c867f 0xc42265c56b0995 0x33417043118846 0x476059811c85c3) (w 0x2c2a211c0e91109 0x2dc1f04885884a 0xf8629b8bce816f 0x238a29bc5370ce5)) (q (w 0x3a404046738ad6 0x238e07489f08103 0xd2a4f8c1b11785 0x73c009434b884a) (w 0x2d605a8c268027 0x3722e9c2970ba5 0x16b41a840dd884a 0x115e074845686a3))))) (q (q (q (q (w 0x26a208dc0e90235 0x3a44fc49a98a76 0x70e07481c293f3 0x102a23dc56708f5) (w 0x13c41be440b8b66 0x30629880c086fb 0x13f20bac5b902e9 0x169451e4ae98832)) (q (w 0x79607481e48b4b 0xcfa101c2970405 0x100c592433f8802 0x136074804c8803) (w 0x19ca05bc427016d 0x8340ab440384b6 0xd461ff835082af 0x1d42092c4a10249))) (q (q (w 0xd1419543ff841a 0x19ce1628aa0884f 0xabc134818d0ea1 0x1b4a51ecb150556) (w 0x84c106863900f6 0xef458a81d9147a 0x2a860418b1a947b 0x12461de8491147a)) (q (w 0x134c1a6848f0dd1 0xe345874a3d89ae 0x5242e3808311a6 0x12461de84911516) (w 0x1244585c02f16c1 0x1ec2e34491877a 0x2c6e1de8491042a 0x20c340809f0de9)))) (q (q (q (w 0xef458d807b005e 0xef2248c491042a 0x2752248c4911542 0x9ac4e480eb0106) (w 0x28cc0f78027042e 0xef424889c9835a 0x49c2558250877b 0x9bc5c58ba50282)) (q (w 0x4ee09d8bc68923 0xbfc255c7631775 0x2e842488213041a 0x52413782ab055a) (w 0x28ac5d94491877a 0xe843128b5493ab 0x25c40dc4625855e 0x171c48b81eb009e))) (q (q (w 0x2a0c0c580fd020a 0x6e6155827b055e 0x293c5e280e917a1 0x9ec13f81630372) (w 0x4d41de82ab055e 0xab2515c4910cd6 0x7a42e3828113aa 0xef40a48a2b042a)) (q (w 0x3440f549d58922 0x193c48c819702a6 0x299c07485710bb6 0x9ec0b181b9149e) (w 0x124415582af04a6 0xef44ea8529026a 0x2f2c25f86088373 0x58c0ca89e1005e)))))))) (q (q (q (q (q (q (q (w 0x1b4c1408079055a 0x299c5aa80e90ae2 0x83410a8795149e 0x14a40dc81f50426) (w 0x12441de814913aa 0x46422b41b9826a 0x6345278bc503d7 0x2bdc157825304f6)) (q (w 0x24ec3a849d58556 0x19ac4ea8213041a 0xef409a81b90962 0x2dcc54441358922) (w 0x9fc0f880fd16d2 0x85c5d082af04f6 0xef40a48491026a 0x1b6c21387ac826b))) (q (q (w 0x20340b981c48373 0x109e3d786e11016 0x9bc5ce82bf0559 0x2d5410a86248923) (w 0x202e0c58b508c4b 0x182214ac20d0529 0x22c426280ef006e 0x109a304c8ad03ea)) (q (w 0xb3c20686511232 0x1f41e88609097e 0xa041568195120a 0x310c10982150b8e) (w 0xef409a84910c4a 0x136c15644278292 0x24ec46f87508c13 0x7a41de8295084e)))) (q (q (q (w 0xef409a81490922 0x21d42a78810884f 0xf44283840d0c92 0xab40ca8ac30aaa) (w 0x84c10a85c70502 0x22c41678c4303ea 0x12c431284b90976 0x7a40a483bd084e)) (q (w 0x12e425d84b10a56 0xef409a8149084e 0xabc61a812a884f 0x4d4213821708be) (w 0x24444e34135877a 0xb8217fc2ff084f 0x12cc21380c91582 0x109e258826f1716))) (q (q (w 0xab40a08b191639 0x9bc5d280830556 0x84c0994625852a 0x1a488cc4f113a) (w 0x30cc6268bf31016 0xa5431289110cda 0x124425c82fe8c4b 0x4cc62242ff852a)) (q (w 0x163c5cf82ac8923 0x7cc04484f90502 0x251c363801706d2 0x271e24882131632) (w 0x271c1b682e901dd 0x854109862505fe 0x1c61942ff8922 0x12441098295189e))))) (q (q (q (q (w 0xbfc2138ac11276 0x85c17fc4910426 0x5241de81350922 0x109e2478828826b) (w 0x1b8a312cb13024d 0x10ca4eac6db0aee 0x2204208847f029a 0x2b74341886b0cde)) (q (w 0x2f520a6c565091e 0x28ae46f8b15170e 0x1c72544c1351009 0x2f2550c7b107b6) (w 0x2dd22e7c2510b9e 0x1d42561c98d14b6 0x6145bd4af78426 0x202c15582ad041a))) (q (q (w 0x9ac1348b7a9627 0x2c7613c8b7a9637 0x72c11d4b258eba 0x4ec0d18be096a3) (w 0x4ee5d28bb30946 0x108a5b0c48f15b9 0x2ddc0ed4423868e 0x26320ebc1a703ae)) (q (w 0x76e4588b4f10de 0x2e74156813717b5 0x209a5a7c29504de 0x20c4416882b1892) (w 0x263456184ac96e7 0x3a449a87b2895b 0x9a41358ade9587 0x29ec3d94adf979a)))) (q (q (q (w 0x1b4c5ea4a7b81d2 0x5fc155820d16eb 0x2b860bf8ae102fa 0xabc135821316e9) (w 0x2b865708a23055a 0x854157892b0555 0x24ae11a811515c2 0x12f43ca88771789)) (q (w 0x5f45b68b551262 0x8340818b7d02c6 0xaac1568b2103ea 0xa64260892b04da) (w 0xffa495ca89022a 0x2dca1ffc17d02fe 0x2b0e5218ac30b8e 0x60456185c7105d))) (q (q (w 0x4c1444ac396aa 0x130456182150556 0x2022009c18102fa 0xabc10a84c114f6) (w 0x3a444a40138026 0x1e545bd8b8f1472 0xffc1558279149e 0x5fc0098a4316aa)) (q (w 0x4c3ad84c102fa 0xabc13e8af687ff 0x4c1ff8a23055a 0x4e54481151256) (w 0x2f142478adb15b9 0x94c0b18a39097a 0x9a40bf8795187a 0x12b447443ff827a)))))) (q (q (q (q (q (w 0x12dc56f86688eb7 0x12dc5e6466991be 0x4c3348b151013 0x55c20440139512) (w 0x12f42b6415793ee 0x4c4e48c1a8813 0x28e42268a3c91d3 0x6040be827917aa)) (q (w 0xabc155816302fe 0x28f601885c69257 0xabc41781f503b5 0x21bc24784d302c6) (w 0x22c444086831052 0x2db4532875083b7 0x7d41068213186e 0x220434182991256))) (q (q (w 0x2c92495cb551162 0x2a43778b131016 0x76c51e892b0e22 0x2b9a0edca89179a) (w 0x214c41f8c3703ea 0x102445884bd03b6 0x4c54489c9179a 0x1e520edcb5511d2)) (q (w 0x604405875d1446 0x20ac0548c110dd6 0x27245e681db0e1a 0x2c720edca890026) (w 0xabc155817f02fa 0x5f413c87948813 0x22c615782ab02fe 0x562474c27d1235)))) (q (q (q (w 0x2f3426081db042a 0x5660098a891392 0x76e0d68b8d03dd 0x202448dc4b10836) (w 0x12cc00981591512 0x21bc0a6401382b2 0x209c41788311052 0x4d45e4882d1056)) (q (w 0x20c44fa8828829b 0x56614f882d1056 0x20c4284886f1121 0x2f24416882b105e) (w 0x7d4009835b053f 0x202608a81350922 0x6b420d8b8b13ed 0x308401384ea9123))) (q (q (w 0x9e40481ad1122 0x2e141ad81ab01c9 0x2c6c5c783fe81cb 0xabc134817f1262) (w 0x9c0a4804b0556 0x2f541d488768357 0x24c45e287951782 0x58c0be8b6d16fa)) (q (w 0x8340fa81490532 0x9b45ba43ff8426 0x84c10682ad04d6 0x6ae01381ab07fe) (w 0x28e45e28b610f29 0xffe0be817f02c6 0x6ac5c681ad02ad 0x55e01384bd0836))))) (q (q (q (q (w 0x9c02580df0345 0x55c10a81ef03e2 0x7c407e8b68804f 0xabc1558b6b02af) (w 0x1e543b983fe8347 0x5fc0a48a4f1262 0x56c0d141ab82fa 0x130c3ff415b804e)) (q (w 0x56e0ad82ae8347 0x9c0d5814d1799 0x56c0b1820d1792 0x5345be80d2829b) (w 0x4720a6c15b004e 0x11fc56e80f30052 0x19bc2e4843308fa 0x1a9435681bd10d6))) (q (q (w 0x1aa409488d10d22 0x1424226848f0822 0x1ed43dc87b7149e 0x3a43e087bd0f76) (w 0xa7a014cbc90ada 0x1d6c284870f0752 0x2f2444086a50a9a 0x300c14f411d8ada)) (q (w 0x1d6c10a844d023a 0x84c40481490052 0x7d4013856d041a 0x21c44398bc902b6) (w 0x20240a480290eb6 0x7d45e480270ada 0x56c1098215041a 0xdfc28889008053)))) (q (q (q (w 0x9942658581061a 0x4745328734823b 0x1fb43b48451089e 0x4a4208848f106a) (w 0x2d0c4e583df0d6a 0x10c419381a2823b 0x272c23e811d162e 0x2d0c2478411111a)) (q (w 0x21140698b7b01d2 0x214c425883d0f7e 0x84c0a68029109e 0x15b45e4815b041a) (w 0x2e6c5504029804e 0x34e2c085850a0e 0x206408ec5071735 0x99426583db0b02))) (q (q (w 0x56e08c89a2829b 0x109c41841bd979a 0xc36440868315ba 0xc343db8bd1106d) (w 0x6ac5e6835b026a 0x834013856d0026 0x1b3a0d5c49102c6 0xc360a686c10b9a)) (q (w 0x28e45e68135104d 0x83401381ab0a66 0x9f406941ab8922 0x106c00982ad04a6) (w 0x123c0d580290ada 0x1244109820d149e 0xea43d940d3804e 0x34c35d88750aa2))))))) (q (q (q (q (w 0x8540fa80270df6 0x2f52069c44d0922 0x144c3cd840504fa 0x141c5cd82ad04a6) (w 0x2c5c35286b50a9a 0x34c0748881186e 0x9c2b6841b0026 0x84c10681f50052)) (q (w 0x34e22681ab0922 0x3a461b83a91051 0x15b406987b90e16 0x124410a81f5004e) (w 0x30dc601883081a7 0x15b406987c101d2 0x124410a81f5004e 0xc9e13e8be481a7))) (q (q (w 0x1ad40a6872d055a 0x20dc074848f1102 0x4c069883f0f6e 0xa4013856d0836) (w 0x6ac2488213041a 0xda426189d281a7 0x130c3fb437f9736 0xdfc40c83db0802)) (q (w 0xc3435a878111ca 0x2f9413e872d029a 0x1edc41b848f055a 0x6ac0698533107e) (w 0x9c2b6841b0026 0x1244109820d0052 0xf6c23d845681a7 0x1b3c3c2837f103a)))) (q (q (w 0x1734420884d04ca 0x18dc44086b50bb6 0x2f320a6c0e9150a 0xab40b1817d038a) (w 0x24640a6873104fa 0x1e5429980e90bb6 0x34c42088390f76 0x4c248820d0426)) (q (w 0xa4013856d0836 0x160408e8b9481a7 0x47639a82650996 0x102412981630379) (w 0x3a42ed82ab055e 0x14d8f7e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362820790),(2,98967590600839),(3,98967590600851),(4,80274013601808),(5,76471679385120343556776082),(6,132505379938449),(7,95663820357678),(9,76171477184658633355427934),(10,7932933209995349139590),(14,1094493471136858259),(18,900817243528568966),(19,5111781310923742043900258867478622),(20,41875712504042078808148152644327702622),(36,76473745663680669208289468),(37,869297544769167533),(38,11585037196439035723823),(51,133602945179801),(64,28413151371721600211050538),(75,599233709292125307270466224332),(83,79171280183321),(87,9798991907),(88,9298276039463033086162),(90,247607957310063223079140941863),(91,37783396502000237560561704),(92,11208376454),(93,11476811910),(94,12013682822),(95,15234908294),(96,4505254168279410255556399132841752717999538210),(97,11342594182),(98,11611029638),(99,12147900550),(103,194621209362531),(105,41875712499088505114536618323830841438),(107,75264635322574957832405161),(110,307042983687456028022492430370),(112,100616656593031),(114,968376736504209471),(115,9187577558970179969199),(116,516155),(118,12215263399),(119,1035928531287474323),(123,623997044361407791257462661287),(125,2596450522304259152304606664056894),(138,1135039060446134318),(141,63145348290971402350547985950191345693),(142,4237479188208688696746156778990701180774875195),(146,76473229078273864857370796),(147,128654538801323),(149,76473745663680668939780273),(151,1040450275608510665),(152,139104060121269),(153,12349530259),(154,7121267441558950232111),(156,103916332499115),(157,344406966300796451057163960318324695769256),(165,9335174031207529119901),(166,2765555133513343552544098183161897408543940702),(171,599232499111769452597506089134),(172,7707939644316302170511639971627068),(173,8782738975628488048351741995253807),(176,1117027414004392116),(181,9335147005214604058805),(186,284378989985809742634159955213967892797199856072884258),(188,13577312602188029632529),(189,851282596369686674),(196,1085495067303846033),(199,990898032504709268),(201,8855301948225745174700),(206,9187573047676185796786),(207,128453091209501158465462320),(209,136351186878542),(210,101167352160403),(217,837769598330101906),(218,1089973376620331187),(219,1089971177462849682),(220,827006212785181544134029688890),(221,1634840752750411814),(223,61816606602597945616106508825641254994),(225,94909679945346526835343419),(226,1360145915297792047),(227,1950117466483327023),(235,1094501715729113269),(237,9298276039463032807607),(238,9335174031210683621558),(239,1414197357230645290),(240,1139544311153205436),(242,11437499272096421175318),(244,139102583734417),(245,316949526648469134800660684847),(246,108203214755541699263062089),(251,109411771653779054783848495),(253,911162558931101606140653101104),(255,481918149437292591),(257,11437526291494759424041),(259,1139547609419415733),(260,20771641895413477735140884063891873826),(278,616567892008974100318041473176),(284,117660227707025),(285,136902151168178),(286,1139544860841803964),(287,138554170359931),(288,11585104750433446281258),(289,1414197357230645298),(290,38690127764698555757248554),(291,1414197357163462698),(292,9335174031210683580598),(295,12550856875),(298,1414189110893436975),(299,138554707230843),(326,927820695659610193),(327,981890284097585215),(329,9298276025712023183453),(330,139101174423733),(333,8458366497383761163935109322858556),(334,12952510521),(335,41875712504042078660114779560372322360),(336,626472924366146531820909822121),(344,121510196502728),(351,128654740144299),(352,127008090284167),(359,1080977169931051089),(360,1053942376617959478),(364,1121530463137759433),(368,9335169527061702738093),(369,163354646046384696539016463816118745096239),(372,76473708770187572711932056),(373,1094502817254269129),(377,9298253516514879037623),(378,8597119583838369095820),(381,15237560095721850101842),(383,9335169512215074496686),(386,131950053400672),(388,8634067138824709456076),(392,297137347494716228791800496162),(393,941365585442832528),(403,69520355922332926327627878),(413,139101174366365),(414,13577366650333038239821),(415,12987052816778924777545),(420,133605830336563),(421,277331515939561726010775109666),(424,37783285817029446360088636),(425,1116998270905163831),(428,139103053611165),(429,14429921343),(430,1139547609419391129),(431,1522279351851835410),(435,76473745663681217957617864),(437,118761685852295),(440,8966135553199758000274),(441,9335151511563211866289),(443,9335174031209609765079),(444,1139544311153000629),(446,4192714342501109069518553659715096171256545346),(447,5111781311830584131200202462142639),(451,100066095317046),(454,828755250638954631),(456,121510330310792),(457,12766097225604903174235),(461,76473745663681218024734920),(467,767579650770084912868771586086),(475,76473745663672971553325268),(476,133056612221051),(478,76169447903163196956721199),(480,127008090284233),(489,111225787599529900205940815),(490,1121529911972421813),(494,2596450523211174918477958479331376),(496,287236849716500806075570118703),(498,1974499),(500,121510733349021),(508,138553297944732),(509,279807093712985205293582057552),(512,1558304301117038671),(513,37782916774043986778587184),(516,9150454356454835200120),(517,517287686287244295162772619581169108484176),(521,128651115626587),(522,194621209395299),(523,133603213631623),(525,15705358563),(526,16242229475),(527,16242262243),(528,29922832695026112912244742),(529,309519165923708230582187450385),(531,1053911039865626720),(534,9335174031210750632136),(547,129359785610246974478180414),(548,73450803871286449283686566),(553,931042135182654066981213962281),(554,34712091304463106888794960173574668351694030045250),(555,38690127764698555824431146),(556,100063947743286),(557,126038486656605930392354907),(558,13282196222757367775272),(559,139104932995265),(562,9298140877039728304144),(567,74962293209714411527602344),(570,1089990971155439762),(584,1507511),(585,1080969473349263407),(586,12550848575),(587,579421829565624924151323582526),(588,132504104665233),(589,7121294494496553648182),(591,1139544312226742453),(594,14362869889),(597,9334921798841533825192),(598,23021416409797887839775358719599301358034753142840),(599,54104153343741557247279163),(613,114852675792881974466011165),(614,2535600817311215543840439949131810),(615,133055269781627),(622,14020088512500852293692),(626,136902151168176),(627,138553096355963),(628,9335174027361318961352),(629,133603213639863),(632,13872528070710259392600),(645,8633940952812857188395),(647,1139547609687875765),(649,14020088508102268911676),(651,2974031),(652,1116992773615968284),(653,810742502202146832),(656,1135039059975954544),(660,9335169527061300125869),(661,5132051341127000919071551087108270),(662,623997044361407791257462669479),(667,287236849716500806075570077743),(671,9335174029561080512725),(672,133605160050835),(676,1020120927506593305097686155344),(677,1089984367776350267),(682,1139544861915488429),(694,138554170097787),(701,174245343525708219894727645031777610358846),(707,828761847775830152),(708,136355885326525),(719,95),(722,12215238719),(723,15643415502336132104254),(734,14351864145614343323654),(735,7121294495598012334134),(736,14942159955973048975366),(737,14315123789751604543522),(738,15089887040847405711394),(739,85772108693601),(740,3481969),(741,2842939),(742,3547451),(743,103366643761286),(744,995415378108162204),(745,38690127697144561078239279),(746,9150639005139001606187),(747,14794739135668052885538),(748,896342341883292443312474710090),(749,15938563407515484930110),(750,3187043),(751,105565666721856),(752,34156102444244795526938703),(753,2596450522304591288276824347000894),(754,113261912113215),(755,3383599),(757,9335147005211651268781),(758,11179303436498420613182),(759,232756908816962648371146121258),(760,316946806048744553038219698214),(761,9334921798839721664636),(762,3383607),(763,9335174031210683146397),(764,684627417373917281),(765,4722884448507866341431),(766,1121530463204548777),(767,3547447),(768,3383611),(769,981870487184031809),(772,132507057529020),(773,108203214751035348977377327),(774,9798991939),(778,3547457),(779,2596450522303779392823708514402326),(780,85771571437633),(781,118211594518681),(782,1080992568060108912),(783,3318099),(784,14942313105852063088706),(785,15052993570294320398402),(786,626471110755889531862092464299),(787,3023183),(790,3481935),(791,3514703),(792,106115490054193),(793,1139544861982597307),(794,1135039062123438192),(795,3416411),(796,869296444452053046),(798,3514715),(800,1139544862318362829),(801,126453636186214),(806,13208413754460270772294),(807,38690127764698555824431154),(809,133050705952882),(810,131951194325104),(812,8855491110951476633678),(813,1089973376687325330),(815,3449191),(816,1121523863249158325),(820,8892199938872943820846),(821,133056611958907),(822,1089998115900416135),(823,3383659),(824,2973999),(825,117112015798416),(826,32342381650910976496230442),(829,1094501717474140307),(830,819754099772031030),(831,74960116241692341310070841),(832,85771705958428),(834,869295345343209638),(835,8006855301971831169081),(836,1121529913046130869),(837,37783101309053561691562013),(838,133605831155925),(841,166077403523400067532851748251877536776230),(842,2474746160557867147875230319001674),(844,129205502656575),(847,864791190523265053),(848,126458199982199),(849,136349240836216),(851,302093035111186450649218170918),(853,8486326530506415726726),(855,9187460452737296728210),(856,128652659441770),(857,11806479192865622130736),(859,136902151168166),(860,11437526296992653131814),(865,302093037066712479041694851134),(866,1116998273120780461),(867,14430126215),(868,15495841549746455691326),(869,9334921798841869369497),(870,102816552108086),(871,11585118287070851620893),(873,6641602578040793268321),(874,4169401060405654708298),(875,1139547611231781052),(890,83572682702872),(900,1035927980054863896),(907,316948317316753594907674402878),(908,783712107270774830),(924,106114684625049),(925,139101174407321),(926,106115422945461),(927,702641815212007489),(929,102816753819818),(931,1040449725651321031),(933,2842959),(934,113259496652878),(935,810742502202245148),(936,117659825176744),(938,119856566419546),(940,7121253952752112631854),(942,106114483200145),(944,133056343752823),(945,98968060395688),(947,106115221594269),(949,133605831188693),(950,1135006073687965820),(959,7121294492848293650486),(961,1121529913046163637),(970,1080962878159519856),(973,138553096110173),(1020,9334903784443024400552),(1025,1121529913448792245),(1027,104879037781068981967093852),(1029,106115154387089),(1031,98967926169768),(1066,1094495120471548102),(1067,783705507583754289),(1068,1121529912375124149),(1069,864786795631353905),(1070,12322934001327489499206),(1071,1612353544764842051),(1072,1103515513865822387),(1073,14497276039),(1074,1612353544764842019),(1075,14832836817),(1076,8633923006042299809964),(1077,3383655),(1078,132504104698029),(1079,1117019159009239136),(1081,1117024659184681049),(1082,3449209),(1084,119311441690777),(1085,136902151110825),(1086,1504264404458922058),(1087,13872496542763753201752),(1088,15237587132714521968702),(1089,37783101309053563100954672),(1090,277331515939597768003812868140),(1091,2596450523211359444465491267534904),(1092,36574286196931022469922886),(1093,1035907085978312769),(1094,3481959),(1095,316947410622438425180156444710),(1097,927825092632232001),(1098,302093943871829718097587798078),(1099,8929043885775195013239),(1100,1053925882802741313),(1101,133056343490679),(1102,8929260061856581927058),(1103,1053921484756230209),(1104,91277699689437103546294314),(1105,154695908960432862143943825675308298506783249548063589571645505570),(1106,1089990971020689543),(1107,8855419025868775497821),(1108,15790989454925808517182),(1109,8855139778499468304443),(1110,128657491705979),(1111,102266795728959),(1112,8855306451275482374256),(1113,9335151499467107565724),(1114,136353804632183),(1115,136354878374007),(1116,8633913994994351669371),(1117,8966086009753686999186),(1118,133603213598854),(1119,133605831123122),(1120,8929070911221921120426),(1121,1135043461982617785),(1122,14430118089),(1123,837771247731761298),(1124,8633945489401927565418),(1125,1139547611231568050),(1126,8966135548799832473746),(1127,1121530463808848073),(1129,702641815883399265),(1130,100065357119542),(1131,138548264091772),(1132,968384431072116872),(1133,3514721),(1134,12359895057215831916606),(1135,132504104657065),(1136,3449143),(1137,792357796324009019919118565424),(1138,3383643),(1139,9335043399328464011404),(1140,106114617548957),(1141,3416379),(1142,105565599572026),(1143,16913006721),(1144,119859653386330),(1145,3121499),(1146,105562915258432),(1147,9798991968),(1148,102264380375098),(1149,102265118572602),(1150,869296444452053111),(1151,9298028310144627409052),(1153,74962293016044232844312696),(1154,139102986444973),(1155,3481903),(1156,626471413319534464678237790364),(1157,8855274904080005603375),(1158,1139535513248047272),(1159,12323397936961301381199),(1160,8929260065705074024622),(1161,1117005969500332110),(1162,126458267320526),(1163,869295343665315976),(1164,3547439),(1165,76171477315289413982838967),(1166,139101174358189),(1167,869293696008462448),(1168,139103053766856),(1169,3416445),(1170,1121530462063755417),(1171,128106058154153),(1172,1116998272918749241),(1174,9335151511563211866284),(1175,8486340029205837258813),(1177,1035946125889749126),(1178,837755302262349882),(1179,1094498968963571890),(1180,14315123807345938333762),(1181,139104395731117),(1182,9335133471323024957615),(1183,1117012566570098778),(1184,1139547611231617208),(1185,139101174456504),(1186,120411020517523),(1187,12282118278),(1188,12550455386),(1189,105565331505215),(1190,1117025761380720704),(1191,1116998272918937664),(1192,136351656632416),(1193,73450582456316567458594962),(1194,302093035111186450099126714390),(1195,1139547611231699122),(1196,3383631),(1197,127005942538415),(1198,981868288160776257),(1199,136352327803005),(1200,1139547611231748312),(1201,136352327802993),(1202,16644055165),(1203,16644964481),(1204,16644571265),(1205,136351656714294),(1206,108203325499062034197168166),(1207,828759649557880980),(1208,14832533653),(1209,136354877939814),(1210,118211795427475),(1211,9335106449725394845819),(1212,15705333935),(1213,1139540462124204220),(1214,9150566907408158613594),(1215,1116994424628682904),(1216,3449203),(1217,85771571429441),(1218,8486484158686758821927),(1219,981890281547505754),(1220,9335151511563211907253),(1221,9298010295746184970396),(1222,2596450523211359390422295739088952),(1223,1053944573828915243),(1224,1117021365079072888),(1225,136903762043084),(1226,12550094864),(1227,3416435),(1228,11142315339769518088230),(1229,828759648484098193),(1230,869295893421129873),(1231,977373487780929670),(1232,136902151209141),(1234,916113412504594915006008148018),(1235,14697939040),(1236,767575416430541658444316205106),(1237,1053968771272630374),(1238,9150422825756194070571),(1239,136902151110809),(1240,5050854837021437157634275610689584),(1241,927847086824366158),(1242,2596450522303779392819309930954790),(1243,11437499272096421175334),(1244,95207409818178820571217962),(1245,15638126793),(1246,1080992019110371495),(1247,7600923318221502128187),(1248,3121467),(1249,916112505662629218849355423799),(1250,1139531116342493384),(1251,5132051341126447458198696085536914),(1253,3481963),(1254,13873054991866326212696),(1255,139104060407989),(1256,1094498966950027442),(1258,981886983012835344),(1259,3416427),(1260,138554572284001),(1261,13356465093558519021610),(1262,139100838338669),(1263,1085473625686335657),(1264,42040648761796488061335077206675144752),(1265,8855491099955487432747),(1266,117657945899105),(1267,12550455392),(1268,1035927976296177703),(1269,1135043457754038391),(1270,13892730926),(1271,1139544860908855483),(1272,134156727574675),(1273,12322906976431257542726),(1275,9298276039463032750258),(1276,4178532942866659605908065427521583),(1277,13577366650333239574576),(1278,118211594215559),(1279,121510599164104),(1280,105562914799680),(1281,118761685573767),(1282,14430126281),(1283,9335174031210079281335),(1284,8993374266),(1285,7084401006900703273116),(1286,1116998273120706712),(1287,1090000867967975594),(1288,136904768684149),(1289,15771418720),(1290,12282282131),(1291,911199132515880857915724791856),(1292,9187577558973267247304),(1293,1121515066820534441),(1294,1035928531287302278),(1295,12953518129),(1296,995414279334830278),(1297,12953493680),(1298,864776896872185881),(1299,869296994879168658),(1300,1859759),(1301,1085473625619226720),(1302,12953551023),(1303,9150454358654328406168),(1304,8117436682278578323596),(1305,133603213631654),(1306,136905573081145),(1307,106115154444441),(1309,7084369478404239851583),(1311,76473745663672969002844328),(1312,139104060383445),(1313,138554706968699),(1314,1139547611231781084),(1315,13577366650333306880080),(1316,316948316837138248990689026095),(1317,133605361385687),(1318,118211191816345),(1319,837768498281513018),(1320,1121530462063894697),(1321,136905573990569),(1322,129662016957052695708631120),(1323,1094498968359362743),(1324,544757697290793402271456706700),(1325,37783396492988639521259576),(1326,316949526648410586908073803838),(1327,1135026962529476624),(1328,37783285731457754301284414),(1329,139104597278893),(1331,1089970077414260850),(1332,13356005721448725102666),(1333,62871522110316104501043340),(1334,105565600006207),(1335,12802616914984861155390),(1336,111225898316026438285271081),(1337,1099011914909311159),(1338,911186135677808726171221499951),(1339,13577312604388730871887),(1340,133604756594739),(1342,869293696008708231),(1343,106115221495953),(1344,837769597994287167),(1345,139101174431901),(1346,15348267597156779278398),(1347,4381532827295781289789370873372734),(1348,7896075758889675243567),(1349,106115422945437),(1350,6863008549519725232191),(1351,14056995511997110665278),(1352,21270183535852147602728915695626321982),(1353,981886985562701887),(1354,986390585190768703),(1355,1035947769452257382),(1356,16242155731),(1357,102266258841655),(1358,12952477745),(1359,309519165923762284773838815249),(1361,69521204589670402503540870),(1362,14430126169),(1363,76473487157030168680571050),(1364,1121523865061089449),(1365,864790096045736000),(1366,9298276039463033012434),(1367,9187577558973266985127),(1368,1035946675981107400),(1369,134156727500975),(1370,9298276039463032791218),(1371,136903627808978),(1372,105564861513792),(1373,1139544312226996437),(1374,118211594535047),(1375,9150287705671201398812),(1376,626471111014243031384363221160),(1378,864776900026572864),(1379,132504104698001),(1380,1049444828667314345),(1381,1040450275608510671),(1382,95207631224151948569313340),(1383,995415378779332754),(1384,1121530462130938039),(1385,76473708765660331235451051),(1386,11745247248),(1387,133597307232307),(1388,15200680128819680215100),(1393,106115422855313),(1394,134156726722611),(1396,1099011915513651410),(1397,1139540462862344379),(1398,133605092802707),(1399,492737011341481862656076406858),(1400,100617260753031),(1401,12953452605),(1402,12952510513),(1404,1139544311555596466),(1405,1080969473886650465),(1406,21270183513565901537836806884918157372),(1407,981884786002575423),(1408,1121502422503882887),(1409,972888030699487377),(1410,7121289991997713752188),(1411,1139544860908806301),(1412,133055538217083),(1413,14362828945),(1414,2535581007851665260734022372622370),(1415,8855306451275415355536),(1416,981886983549706264),(1418,132504104689837),(1419,309520677302469803284835729470),(1420,12282118289),(1423,3039579),(1424,106115490046105),(1425,66498742345067553988214924),(1427,9298248963432396005392),(1428,14497275987),(1429,12765570287955625001019),(1430,1139547610761617589),(1431,14497275975),(1432,1139544862318485692),(1433,132504104698031),(1434,4908912642396202648349303235002568),(1435,562182363670296690680491524056165521154122),(1436,1139544860908757149),(1437,131957033476281),(1438,1117024661198004336),(1439,856718282523955312747640217679),(1440,9298276039463032774834),(1441,15643401989337891192891),(1442,16913465473),(1443,1139544311555612853),(1444,76171477315286115515269330),(1445,981886985562972214),(1446,103916332564659),(1447,9335146982121907085480),(1448,1121502422772408501),(1449,106115154436265),(1451,1139544311555875029),(1452,9187347844052834156712),(1453,1094503367748239538),(1454,1139516820946280621),(1455,9187532497135450030186),(1457,8892199938323725557814),(1458,7121262966551994310710),(1459,74960522101592658407694488),(1463,8486475169637231820934),(1464,101167352127657),(1468,76169300342752198259998876),(1469,1116991675178483832),(1470,7121276479000144109688),(1471,104576584884156252025405519),(1473,109412288162616967747461162),(1475,106115422937269),(1476,104879037781068981966962748),(1480,124806650757288),(1481,98967590600871),(1482,9150566931049000927325),(1483,106115221545129),(1484,981883686357368922),(1485,1099011914909573335),(1486,1094478076094898346),(1487,8855504605810728960144),(1488,136902151209143),(1489,1094498966681591986),(1491,121510464995532),(1492,1117010919316668568),(1493,102816283967549),(1494,995413179621859474),(1495,1139547609755197624),(1496,12349530247),(1497,626472622208523650349258932401),(1499,40378910957826702979563899946699046972),(1500,37783396492988639789695036),(1502,1121521114201645228),(1503,100065759191064),(1504,810742502202212376),(1506,1053941280395296874),(1508,136355684073591),(1509,927840490828922958),(1510,102266259095598),(1513,1418667970636628006),(1514,98967590600800),(1515,1139547611231748280),(1516,981897975645864011),(1517,76471679376111494900318376),(1518,102266795712559),(1519,136905372475561),(1520,1139516821147631786),(1521,6641602578040793202785),(1522,1035926881885814886),(1523,1053928084376207457),(1524,1139544311555645621),(1525,1121531010343166133),(1526,1135043461982658745),(1527,1121502422369714342),(1528,134703060787329),(1529,139101174341777),(1530,837753103239094330),(1531,133055269232695),(1532,136355549028417),(1533,109412398870107956040917039),(1534,1099011913835569335),(1535,15235121323),(1536,106115489964177),(1538,15385534884071659503707),(1539,20106601885204116591857456178595725346),(1540,128657223270523),(1541,1139547611231649980),(1543,136902151053457),(1544,1080949682677350497),(1545,927827295346630734),(1546,14362583174),(1547,1753280),(1548,9298140881440928964701),(1550,63143441561285572801942744025963020348),(1551,7600927850414807457873),(1553,1040456322922463399),(1554,886472062417313241543805296678),(1557,1117019163908300858),(1559,8929151952371149709393),(1560,9298212957725321977899),(1563,21270122686147456458421375718314721336),(1564,1117021358435156071),(1565,132504104575133),(1567,1035929081647317160),(1568,940906973449409311594649436220),(1571,12349530269),(1573,39881018436209064370942578692989845566),(1574,8523364136590689566854),(1575,8929260061856581927080),(1577,12282208401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17545fd842f1369 0x58c0be84d3179a 0x84c5bd827d055a 0x1ad408e814d041a) (w 0x2d0c44085c91396 0x1efc074856d0026 0x214c4258845091e 0x2f342158bfa829b)) (q (w 0x123c0b18b7d09a6 0x1efc36788528357 0x10040d141bd8e6a 0x1e241bf8b951042) (w 0x17344728491037a 0x4c08e86c10d6a 0x211424787bf0ada 0x2fea08ec8531096))) (q (q (w 0x56c33c868f03f6 0x10241298163179a 0x123c3df82ab055e 0x6aa0adc8531096) (w 0x17a42f389d70d06 0x58c5be8bcd038a 0x84c5bd827d055a 0x53408e815b041a)) (q (w 0x212c41e87bf108a 0x15b401480d310a6 0x2de2014c0270836 0x9c15582af027a) (w 0x135c10484d081a7 0x113442f88650a9a 0x53625e8bcc823b 0xa401384bd189d)))) (q (q (q (w 0x30920adc0d30426 0x18842e2865701aa 0xcf42a685150c46 0xe942e4888d0d4a) (w 0x4a45a188810756 0x1f843ab8533186e 0x2f54383886f0fea 0x3562b58827104a)) (q (w 0x23941218ae51655 0xd8c1cc41a38c02 0x35606a87b28357 0x85410681f508e6) (w 0xd6c25d84e30426 0x2f3409a801301a6 0x9c014815b097a 0x12f45e681351056))) (q (q (w 0x4d441880270052 0xa401384bd179a 0x9f40be82a881a7 0x9e425e815682b7) (w 0xa406982ab055e 0x1d7452741bd804e 0x23a45e041fb97ea 0x7ec07484ad0752)) (q (w 0x290c5e48135179a 0x1ecc074829e83f7 0x7d401380d303f6 0x6f41098215041a) (w 0x22c413c8156837b 0x7ee01382ab055e 0x84c3ca88e91221 0x34c0de81fb041a))))) (q (q (q (q (w 0x35441540d3804e 0x83410a821306b6 0x138c239849103ea 0x2f3409a80130976) (w 0x9c01480d3097a 0x12f45e681351062 0x20ba069c029004e 0x12f45e680d5826a)) (q (w 0x9e013802901a6 0x9942988a8f02b1 0x20c4394882d0f66 0x5cc21140299486) (w 0x56625c82f281a7 0xe7a0dec369079d 0x11d416041fb8882 0x2c640438c4d157a))) (q (q (w 0x9c14fc4bf0106 0x2bcc22b42a98026 0x12441ad802885e7 0xaa45e681350026) (w 0xa22014c0270972 0xaac157813d03ae 0xc45d86c683af 0x11145f685028553)) (q (w 0x28542a081af073e 0xaa6154894706da 0x4c014815903ae 0xa601384c1004e) (w 0xa7a0ebc75d17a9 0x566013801302b2 0xa43368079128d 0x7ca0acc02702b2)))) (q (q (q (w 0x3ac16e8b3b0892 0x1e44a386c70582 0x27e4414429f8922 0x4bc164430d8f66) (w 0x4c14f8158825f 0x9a009c029004e 0x1e22009c0130982 0xaa2009c01301aa)) (q (w 0x4a014c491053e 0x20c2009c0270982 0x28aa013c78b026a 0x4c58a8669026a) (w 0x566106876681ab 0x4c25980d51221 0x14cc13281ea81ab 0x9c41387291052))) (q (q (w 0x2f3409a856d0f66 0x354009891b0962 0x246c5e68135105e 0xbca0f5c01301aa) (w 0x176c08c81c702c6 0x2f145f2853301d2 0x30ec0ac8a4f16f6 0x2f342b688df03d6)) (q (w 0x4c06a84b11236 0x4c25b80130966 0xaac109813a8027 0x4c13782ad170e) (w 0x14ac25d862481ab 0x4c13780d5173a 0xb8414a8bda81ab 0x277c5a7826f13be)))))) (q (q (q (q (q (w 0x356009826f01aa 0x9bc1568b871765 0x4ee00980d5097a 0x57c08f868517b5) (w 0x6b45ce841b15f2 0x35425b813b097a 0x244406ac01304de 0x2e443b184fe823f)) (q (w 0x3bc4e3413b8aaa 0x2a2408f84910426 0x3be06a8013179a 0x47e527857114cd) (w 0x5663d985711059 0x57e42485710f75 0xa5448e8b530ea1 0x20a20f5c0ef0026))) (q (q (w 0x2f2a14fc7b30aea 0x22042a483430986 0x1e540748533089a 0x1d6445c8be516f6) (w 0xa5448e8b53149e 0x12f40a480d50af2 0x25b2154c01301de 0xe740f882cb01a2)) (q (w 0x2d1c42442e1842a 0x34406f888f0f2a 0xe745ae81f10596 0x1eec43980e9042a) (w 0xe8420d88391082 0x1b2432f82e085e7 0xea407485331782 0x22e45278be516f6)))) (q (q (q (w 0xa5448e8b530eb2 0x15e415483a105e6 0x7ac25e814901aa 0x2f52077c01301de) (w 0x4c46f82951276 0x3545e6813501de 0x2d3a06ac0ef096e 0xab41558bb30426)) (q (w 0x2a22077c29504de 0x12e40778bcd05fe 0x354260801301aa 0x124206ac0d50966) (w 0xe2c5d441eb86b6 0x15040d785010553 0x2a436e42e186da 0x2ae40568ad485e7))) (q (q (w 0x1ea405586fa86ff 0x6b43558a32874b 0xf7e06a8c168757 0x24521ffca1d128d) (w 0xffc01c837f00aa 0x1a021efc3df01aa 0x2941ffc08300f6 0x10262a587ac880b)) (q (w 0x1d52179c2f30df9 0x1242211c8f90aee 0x2144a3442b83ea 0x11460428680885f) (w 0x1f2223dc4bd0771 0x1f12256c7a90aee 0x14463e887c916fe 0x1456039899f00dd))))) (q (q (q (q (w 0x15263dd85771039 0x1a8a2a5c0830d45 0xe045b7455180f2 0xe064998375058a) (w 0x29322c0c4b10fa1 0x15d447c45c58596 0x15428245e78d62 0x15ac400462180a6)) (q (w 0x2b405586d08c47 0x101620285de8c4b 0x1f443e284111705 0x2b12336c7d50f92) (w 0xc45246198c32 0x6bc1b685048d0b 0x107c57680be8d1f 0x1a4658c8c4c883f))) (q (q (w 0x2152318c63109a5 0x20c32a46a98e8e 0x1ab657a89fa8d57 0xabc156897f1315) (w 0x1b0612d88828d77 0x1c72367c4c11799 0x1e7a3a3c6fb013a 0xd4c3c7475b8a6a)) (q (w 0x1c6c34587a086a7 0x2132345c7a70f3e 0x206a3b3c5b10b52 0x16ac42547739882) (w 0x14cc3fb47818b52 0x22643e847858ffe 0x1f3a3c5c8290f13 0xb7a404c78f0a76)))) (q (q (q (w 0x2b43e2483590c6 0x263241ec7f50dbe 0x1f5c37e87cb0752 0xd4e2cf894f06a6) (w 0x1f6242ac53b0e2d 0x2196418885f815a 0x2054438c95d0f91 0x2b428986ea90e7)) (q (w 0x9e44d0487784b6 0x1504431874c9123 0x135457a8512914b 0x22c624786830d6a) (w 0x22e629d84b30f6d 0xbf42cf82650101 0x234631e84009177 0x167c2d580e901f5))) (q (q (w 0x1c2405588089203 0x1f2412d87729013 0xd0c52a86be9223 0x1afe2cf881d1222) (w 0x1d744488c0f1795 0x246e38080a90dbe 0x2112356c6ad0ee5 0x303c5e2475b8eb6)) (q (w 0x1c2c05486e90eba 0x239420047739122 0x1b6c01788fa9257 0x2eda498c7a9015a) (w 0x12be2cf80e9095e 0xfd24aec1191175 0xf0a4b6c2c3058a 0x464026848315ae))))))) (q (q (q (q (q (q (w 0x19bc472860105fa 0x218c01d46018b3e 0x227e44f882892ff 0x167c17e81190101) (w 0xe742598834933f 0xd5c42a49a392da 0x18940538706938f 0x189617e8080814f)) (q (w 0x552432c8650de1 0x167c06d853b0bda 0x27262998a6e8bdb 0x1b62058c40f0161) (w 0x19a24e9c77f158e 0x288a334c59f077a 0x14ec3738be50322 0x2f7c61d866913a6))) (q (q (w 0x30ec4488bd493a7 0xc55149f597be 0x13844d782f493f3 0xc7c18e83190322) (w 0x28ae29d879685eb 0x231a51cc4691551 0x1404568855f13f2 0x30724fcc383071e)) (q (w 0x1f4251ec7c504b6 0x18dc257840104b6 0x29562cf80e9150a 0x24063e989010fa1) (w 0x299629a80290f25 0xa2537c59f15f9 0x29544df4a7b846a 0xd242c149bf895e)))) (q (q (q (w 0x14cc3e743498486 0x2ca438b4a558fae 0x211419f81749513 0x1094414875f1082) (w 0x96c54487810b0a 0x236c51e84971202 0x2a1445486151246 0x8d427380e90bb6)) (q (w 0x1e12212c59f0f02 0x125e11a87ff14ca 0xe544ac82cb13e5 0x29bc28983570d6a) (w 0x254459e875b0686 0x29ec41a475f8f02 0x96c1e8875f073a 0xf44212896d092e))) (q (q (w 0x14cc53d87ce906b 0x109441a87d7129e 0x150c1e9442587a2 0x1ad435e88810b92) (w 0x2444410881b0d7e 0x109440a87f3103a 0x8d427380e907a2 0x10962cf89a30f02)) (q (w 0x3ea2a1c265095d 0x20d62cf80e90f02 0x20a44208343121d 0x1e04454862f106a) (w 0x139c452859f01d2 0xef43674835846a 0x1e043fa87851226 0x1da418849018b3e))))) (q (q (q (q (w 0x27ec17280f90816 0x1a0c35a840d09a2 0x10a4247892b0c8a 0x1d6c12f82630686) (w 0x1d7c4a888b7167a 0x24042cf878101aa 0x8d427383d1106a 0x2c5a3afc4251346)) (q (w 0xd0c3618a910a8e 0x1b3c40c45478b3e 0x151c49f8533077a 0x2074410881b102a) (w 0xf44212875f0fe6 0x1e0411a84e701d2 0x114a212c59f1346 0x29dc1d18b0d0afa))) (q (q (w 0x11341a186c3067e 0x1f0c3e987cf0f96 0x96c12f87450f8a 0x236c34186a5095e) (w 0x167c07488a91102 0x1b9c2a08b1888a7 0x14cc41387cf015a 0x8d42738453116e)) (q (w 0x96c25744538f02 0x167c43183de8afb 0x1f5c2be88b70ebf 0xf4425c8453105e) (w 0x268c3c0823509ce 0xdb40d94453884a 0x3a43c08a868afb 0x139c4d183d10b3e)))) (q (q (q (w 0x35445b4769846a 0x1e0422984b90ed2 0x114e2cf84251346 0x12e440c82cd0659) (w 0x248c31781750682 0x176c54288a90c2a 0x205c3ef80e907a2 0x167c12d87f30ea6)) (q (w 0x14cc25c881882eb 0x1e0411a84e702ea 0x15320bac821103a 0x133458685830382) (w 0x177420a843301e6 0xcfc26b83a31272 0x20541a1857b14ee 0x1a0c352865f067a))) (q (q (w 0x2204364892311b6 0x138c1e88a851152 0x11cc11a84e701d2 0x1fcc3a988170fbe) (w 0x109425c8819089a 0x20844d1881d0f02 0x2064299859f08a6 0x109422988210972)) (q (w 0x144c30086b481e7 0x21044f186248383 0x1af2166c59f046a 0x123c2c18829033e) (w 0x15844d885070896 0x5c447181f50abe 0x100c0fa89b0833f 0x19643fd87c502e2)))))) (q (q (q (q (q (w 0xe7421d84fe867b 0x156c43b8b19118e 0x1ad42c185070abe 0x150441588410c02) (w 0x167c11a84c1179a 0x160c1a18a168683 0x180449185c91052 0x67c30786110c26)) (q (w 0x13045e6834102e2 0x1f420cfc59f046a 0xcf40cf87d30382 0x167c11a84c1179a) (w 0xb961728310833f 0x27ec20684d102da 0x24ac1a186450d06 0x1f4c3e887cb091e))) (q (q (w 0x97c13187450f8a 0x13045e6819f04b6 0x167c214853d046a 0xf4c07c82e482db) (w 0x191434189fb081a 0x1f443e5892b0686 0x98c3a287c50fa6 0x3e62cf825b04be)) (q (w 0x12e411a84e702d9 0x5b607989a307a2 0x67e3fb853b0f25 0x97e41b853b0f3d) (w 0x98e24788070801 0x5b64b6816d1561 0x1002172c21d03dd 0x1f4a188c51311e6)))) (q (q (q (w 0x268c0b685ab0b5e 0x2d7c247879482db 0xcf611384c511d2 0x156c513843909fd) (w 0x98c32a434195a2 0xd0428382c10d62 0x139c1e884b9114a 0xbea201c541046a)) (q (w 0xbee2cf835707a2 0x89c19e880f0915 0x15fc12982ab055a 0xc7417d86b50b06) (w 0x141c1fa84f50562 0x100c50c89f90732 0xf441fc896d1122 0x5b44d1823509ce))) (q (q (w 0x10f400e40f381e6 0x13f200ec55b0682 0x15f20b6c55b0876 0x157c27e84ff0442) (w 0x14ec3d042b195a2 0x286c43d42fb9072 0x14ec36c433d844e 0x3cc2d683048683)) (q (w 0x5b41ca40f39346 0x1504160875482db 0x3ce4b68ab101e6 0x235a201c59f166d) (w 0x3ce07985410582 0x2ac220ac76710a5 0x28f2079c0f312da 0xf442598497151e))))) (q (q (q (q (w 0x23bc11a84e701d2 0x26fa212c59f0972 0x10ce11a88ef09ce 0x1d6c1a181710d81) (w 0x10cc59e8951129e 0x8d42608029179a 0xf4421284b30b3e 0x12cc35f44258972)) (q (w 0xf4421287f3102a 0x12e447780f30742 0x10f644987c4884b 0x109c41544538fea) (w 0x2ac361870c884f 0x2a144918585084e 0x70441444278b3e 0x2b6457d41c19056))) (q (q (w 0x3e40e087890c02 0x125e35f881481f3 0xc4641583111051 0x114c24b80f90d9d) (w 0x109429e83b50966 0x139c1e884290972 0x23bc07983a1046a 0x96c28540f98b3e)) (q (w 0x65c1a48bcd048e 0x2d042e686b5006a 0x22dc31f88e5128e 0x106c11a89bf078a) (w 0x14cc41c44258b3e 0x8d42738424892f 0x248c1a4442591de 0x96c2998a8511d6)))) (q (q (q (w 0x109441087c91032 0x106c556835706da 0x23bc11a84e701d2 0xf4425743498b3e) (w 0x1f1412d878511de 0x209c29984ae884b 0x1e458c888a899b 0x134625788b70a66)) (q (w 0x13d63e9857b0f9d 0xe8407484cd09a2 0x1f2a266c59f11de 0x3a4266825b09ea) (w 0x13362cf88ef0742 0x124442d81f511c5 0x1e458c8615097a 0x96c20688b70ca2))) (q (q (w 0x1f5c41783430d86 0x167c47780e91096 0xe841e884b1099a 0x12c40ba4425884a) (w 0xf441a484250f92 0xe241fc823509ce 0x1320bac0f901e6 0xd5c0cb83c30b96)) (q (w 0x160c28384fd09fe 0x96c17e86010d6a 0x1362cf87cb1052 0x13412d899f1131) (w 0x2c6436e43498836 0x14ec3c7868f0152 0xd2437e87cf0866 0x23bc25b8bcd009a)))))))) (q (q (q (q (q (q (q (w 0x8d4273841b08a6 0x96c188404d8b3e 0x1a3c58c43118f96 0x109c1a4c0a71012) (w 0xe8407483d104b6 0x1f4a212c41b076a 0x1094213c7d10bc2 0x114c477804d0622)) (q (w 0xe840ba83b501f2 0xf4411a84e701e6 0x3cc0ba83b510e6 0x7d42488686809b) (w 0x14ec62987988623 0xc44471860f1102 0x29c25e8bcd02e2 0x209c12d84b11056))) (q (q (w 0xed411a80e90f96 0x2022188c59f11de 0x12c457d86c318a6 0x3a41e880a7084b) (w 0x1b72219c3b50742 0x10cc37e80a9084a 0x114c1fc80e90622 0xf4427383a1076a)) (q (w 0x3cc07c8175009a 0x254407d404d846a 0xc3207cc59f01aa 0xaac0b1822703ae) (w 0x8d40e08253055a 0x5d64fa882b0fea 0x2f540e0c17f10f5 0x22440ba8bcd11d2)))) (q (q (q (w 0x1fd411a80e901f2 0x254207cc59f1052 0x3e20bac59f01aa 0x27d441540f987a2) (w 0x205407c85ab12ca 0x3e61fc823509ce 0x1d345428c050d8d 0x1b1a0ebc59f1226)) (q (w 0x10041e286b106ae 0x12cc45b430d8b3e 0x10341a18b3d0623 0x239431b8645150a) (w 0x167c06a81d7061a 0x1b8c1a2840c83af 0x1d54454802f11b6 0x1e40eb87f3127e))) (q (q (w 0xf440ebc59f01aa 0xfe41d084e701d2 0x13407980f90b5a 0x17b433e430d846a) (w 0x19a45f28bc50232 0x2f7c25b8c3b179a 0x167c11a80e90966 0x10ce6078a6a884b)) (q (w 0x10341678453923e 0x167c45486c311b6 0x2a422986ea899b 0x7da229c8910e1a) (w 0x19bc3b984d1891e 0x16b41a1840d0c8a 0x24ac12f44f58b3e 0x191427a8bcd0982))))) (q (q (q (q (w 0x8d42298343081a 0x311a229c59f0b5a 0x133422984f5842e 0xf44448891b084a) (w 0x16b418f831901d2 0x25b41fc83a109ce 0x8d407c838907ea 0x248c3564453876a)) (q (w 0x103432586470b92 0x2244212881d0686 0x16b411a84e707a2 0x114c3f9859f1036) (w 0xfe41d080f9061a 0x245207cc04d01e6 0x18dc186c59f0726 0x3a440a8393950a))) (q (q (w 0x35445b823509ce 0x2072229c59f168a 0xc3420687f30686 0x2a14454863711b6) (w 0x114c186c59f0962 0x3a45a280d5116e 0x167c1d0823509ce 0x53c11b89a888a7)) (q (w 0xab4155816303ea 0x24642ff84af04a6 0x1e6429d80db0bb6 0x8d45e6881501d2) (w 0x20ac2d584f50b3e 0x139c41389f5097a 0x3e425c8453046a 0x1341e880f307f2)))) (q (q (q (w 0x89c60f8bca846f 0x94c20682ab055a 0x67c45484af11b6 0x167c2d683a101d2) (w 0x303c3ae8be4833f 0x10ca257c6e71122 0x12bc29d86d916ca 0x67c26687090152)) (q (w 0x22441da83a101d2 0x67e2cf85ad026a 0x20643cb853b0999 0x2f3409a819f0fe6) (w 0x3a425e88910962 0x16b41da83a1046a 0x8dc273831f0b3e 0xfd418c84b908a6))) (q (q (w 0x3cc1c483f912da 0x8d402680f907a2 0x3e61128b96809b 0x20620cfc2fd14d1) (w 0xd5c38b42379456 0x20fc20d8533155a 0x1b0a219c84710a6 0x12cc426802913d6)) (q (w 0x200411a84e701d2 0x200407484331062 0x2132014c8ef1046 0x14cc219c6c30962) (w 0x214c01484b9107e 0x8d427380e907a2 0xe2441888010742 0x1c4a014c04d01e6)))))) (q (q (q (q (q (w 0x1f6401483b50156 0xa6079804d1062 0x8d427380e903ad 0x75c4f5843283af) (w 0x3a41e88b4501aa 0x20041d0823509ce 0x3cc026883107f2 0x21320ebc59f0052)) (q (w 0xf4444884250daa 0x211c17e823509ce 0x1bc2212c8011046 0x10ce4ec82f50152) (w 0xed438983a1084a 0x9c29d87a6884b 0x224425e84b1099a 0xf442cf88011062))) (q (q (w 0xc7c43383a101d2 0x20fc38988310866 0x75c1da84250972 0x25b441883f50052) (w 0x3cc1c4804d07f2 0x2caa013c23509ce 0x2a1431b80298b3e 0x163a026c59f01d2)) (q (w 0x1cd2079c4e11416 0x75e49782590a66 0x1f4a212cc39106d 0x2932219c96317f2) (w 0x29428c445385ae 0x13d64a8894f099b 0x142e39380a51029 0x150404445138f92)))) (q (q (q (w 0x1e1452e4519846a 0x157e58c80a68a9b 0x1e2c38b88b714aa 0x15ee4b483d110e6) (w 0xf122e5cb1912fd 0x17b2300c59f07a2 0x206c40c87970232 0x22dc54286370c02)) (q (w 0x12cc1cc83570b96 0x22b407484b7179a 0x167c2a08969046a 0x17b64d987f48b97) (w 0x2f6408c82590101 0x184e2cf88290e52 0xb042a084c10d21 0xb5452688928c4b))) (q (q (w 0xfcc3fa87c506b2 0xb54526878a8cb3 0xfcc1e8871706b2 0x18b4597885c8cd3) (w 0x254417e83c30c76 0x19a43128b3d0eb6 0x4bc1ab896907a2 0x3a432c83f307e2)) (q (w 0x2934438412f8b3e 0x4bc40a835905aa 0xfcc2e58235115a 0x1532097c0270a32) (w 0x167c4b480e907a2 0x2a1431b86008a9b 0x25c446c45cb8b3e 0x22dc558806705da))))) (q (q (q (q (w 0x15342bd839d0b96 0x15044b488ad01d2 0x8d4097839906ae 0x293416b875480cf) (w 0xfcc033887306b2 0x19e01385410a32 0x4be29984b3104d 0x75a24bc4971095)) (q (w 0xb0c2e841d7846a 0x1b140c980448a9b 0x2caa04ac075012a 0x3a441788271392) (w 0x174a0c9c59f0aee 0x2c645e6879902e2 0x167c11a8541097a 0x20ac43781790dca))) (q (q (w 0x14cc44086830962 0x20bc3e584b9104e 0x15dc03380e90fea 0x12c421941798b3e) (w 0x15ec0bc88148af7 0x180c3e4417980ce 0x17460b882a28b97 0xb5c04780710de9)) (q (w 0x1504055839d05da 0x9c0bc851906b2 0xd4c2e284348c03 0x1f4c3c7844d01b6) (w 0x2f3430087cf0fae 0x1b2432f83f3097a 0x15ec2bb875f116e 0x146425882350972)))) (q (q (q (w 0x3a4013806702f2 0x25403843538b3e 0x8c25e875f118a 0x12e41a98871130e) (w 0x5e428c84b106b2 0x19e03380270af6 0x156c28c89bb06b1 0x19e01380670a3a)) (q (w 0x2562db85bb0fa5 0x5e605382f30f95 0x222179c53b0f31 0x12cc20d84fd06da) (w 0x2fc27f4353846a 0xe0c459827b0366 0x35411a82c10732 0x10d62cf854112ce))) (q (q (w 0x2d5c27f800b1165 0x8d42a084350836 0xd4c2cf896701aa 0x19d2005c02700ce) (w 0x15f427e43538232 0x10d6260841b1566 0x163c2bdc2810c11 0x2c01380670502)) (q (w 0x17161b982ac8afb 0x19c2be800b0502 0x16cc3ff400b804e 0x2b24270457d8fea) (w 0x16cc5bd460188de 0x23c038460397aa 0xfcc5178a4d05da 0x16cc414460986b2))))))) (q (q (q (q (q (q (w 0x8d45e681190baa 0x16cc40a46258b3e 0x182403346599042 0x9c28c85230b12) (w 0x61c27046698016 0x12dc4ef8ac08ceb 0x162433480d512ce 0x167c01380670016)) (q (w 0x4c42428af88017 0xa045418609144e 0x2c28c839906da 0x146611a802700ce) (w 0x146406a84b112cd 0x2e2cf80670016 0x118c21d8a210591 0x155436b841b063a))) (q (q (w 0xac41108b91121a 0x14744a0855b14a6 0x9c11a80670016 0x19e30987ca8017) (w 0x1341ab84b31229 0x1361e8857712d2 0x13d41f2868f0111 0x1362898235009a)) (q (w 0x2f3427e811913b5 0x275c25b83570a0e 0x3a45428717110e 0x2f643fa8577046a) (w 0x82c097859f1052 0x20bc3e588790e0e 0xfcc00583a107a2 0x4be013804d12d2)))) (q (q (q (w 0xac638b8357174d 0xf4443c878b087a 0x10ee1f9896901d2 0xf9452a88790691) (w 0x4bc21d83f30966 0x4be026800b004e 0xd2640a887910e1 0x1341f984b1025e)) (q (w 0x1fd2026c00b004e 0x2a1431b88290802 0x167c2bb80e907a2 0x2f342608826825f) (w 0xf4441780670a66 0x10ee097859f046a 0x14663e980a50e61 0x2452309c9b30d86))) (q (q (w 0x13042cf8425167e 0xb3c206864511ca 0x167c21983a10062 0x3a42bb86131366) (w 0x29439744258742 0x22ac3e946698fa2 0x46417e86d50102 0x10945e686690b3e)) (q (w 0xe841e8843b1366 0x2c11a804d0866 0x29e432744258b3e 0x9641ab8533112a) (w 0x1ca44158193104e 0x10cc074882f0f96 0x1cd221dc59f0aee 0x29415184d70a8a))))) (q (q (q (q (w 0x172425e8bcd02e2 0x1034328864b0c2a 0x125c3c281d70686 0x12e421d861314aa) (w 0x3a41e88577084a 0x8d402684330742 0x75e289859f0016 0x1fd407483d10561)) (q (w 0xa342f742b19052 0x4642cf87f51632 0x209c2608bcd02e2 0xac44a8853305c2) (w 0x8d4074882917b2 0x30da158c59f105e 0xac425c88270a66 0x20ac43c87070416))) (q (q (w 0xe84074882f0f96 0xfcc02684330016 0x167c2bb802703ae 0x2bec361843c8417) (w 0x2cf2158c3a110f2 0x10963ad89130bc2 0xb8421e855f084d 0x21e41d083d1084a)) (q (w 0x2c07483d10562 0x9c0eb83f3009a 0x157a212c20b0aee 0x12e445b8a5505c2) (w 0x82c21282b110f2 0x2c07483d10aee 0x9c0eb83f3009a 0x9c0eb83f30692)))) (q (q (q (w 0x5d4097404d8016 0x2f540c3846e825f 0x148c0fb80dd01e2 0x97431d88b31396) (w 0x204200825304c2 0x18945ec830b063a 0x20a42a683f70e52 0x4bc43387570fea)) (q (w 0x8d41e884b7179a 0x13400583890af2 0x5d62cf84c7004e 0x2a0c2bd8131145d) (w 0x12a433a41d78502 0x277c5a38bd483ef 0xa0425981d70836 0xb2443382f103ee))) (q (q (w 0xe240ba83f310f2 0x5d6013804d0016 0x1340ba8967025d 0xdf420781ec825f) (w 0xdec352865f09fa 0x225444086c90a0e 0x21bc18583570a66 0x12e41fb8193104e)) (q (w 0x15e407484e307a2 0x20bc2bb83890742 0x12c441589670fc2 0x9c005812f0fea) (w 0x123431841758b3e 0x141c0fa86830b1e 0x14cc44a8c371102 0xa0425c882710de)))))) (q (q (q (q (q (w 0x12c44b3882b02ea 0xe84074812f105e 0x15dc013804d0016 0x22dc1c9412f8b3e) (w 0x3a41e880d502eb 0x167c02684b30aee 0x148c0c689028327 0x20412988b30c02)) (q (w 0x18942be884505fa 0xf4425b81930b66 0xc642a68027009a 0x2c1c483f7063a) (w 0x18820c9c59f025e 0x7b6044836d03f6 0x3a406a8175046a 0x64c2cf89670aee))) (q (q (w 0x75a0bac04d07a2 0x5d40c9c4b705fe 0xfcc43c804d004e 0x7de0058175004e) (w 0xab4517852306e5 0x7dc4b380d50502 0x2c0ba83f310f2 0x5d62cf8027009a)) (q (w 0x259c06a88b70619 0xf4425c84b10b3e 0x13400583a101d2 0x4be0ba812f0aee) (w 0x4c40e4848509fd 0xa045418a2f0a46 0x7de1b6891482eb 0x1b0c40e84b30112)))) (q (q (q (w 0x3a41e880d5127e 0x20542d9804d0742 0x1fcc11a88ad1042 0x7ee2cf800b025e) (w 0x24fc36181931039 0x208440a85b301aa 0x7ec1f988790b3e 0x8d407483d1115a)) (q (w 0x2c3f9804d0742 0x228a0c9c12f004e 0xfdc40c830b0a66 0x1d4c40b85790972) (w 0x21d432585c908e6 0x1fcc1a1840d0c92 0x167c40a85b307a2 0x21fc4ee83fa83f7))) (q (q (w 0xa0425c8819089a 0x1034324887503f6 0x64c258881d0686 0x1fcc41088150b66) (w 0x9c1e8804d025e 0x167c00583890742 0x65c4bc8956809b 0x4642e68bcd0486)) (q (w 0x2f6420080810c7e 0x8d445687f51052 0x12dc61f40818b3e 0x3cc0d9855908d2) (w 0x255c27e81cb06da 0x22cc11a84b30836 0xc7418c80270a3a 0x2c026838907ee))))) (q (q (q (q (w 0x19442e681de81e7 0xd0c57d412f8232 0x167c04a840d1366 0x22b409786688327) (w 0xd5c595412f846a 0x2f34260841b09fa 0x64c32288e5025e 0x8d41da83a101e6)) (q (w 0xe2445982530102 0x9c005804d0a3a 0x1912079c59f07a2 0x167c11a88ad0346) (w 0x10341a18c10825f 0x1fea0fdc59f1826 0x4bc0fd85b7059a 0x10d410b80e6825f))) (q (q (w 0x7ee28e845f1312 0x3cc22f812f179a 0xe8411a83d10102 0xe244598253076a) (w 0x2c02680270a3a 0x27c39340818b3e 0x20541da80f38e0a 0xd64005804d0102)) (q (w 0x2c02683b1004e 0x1ca404e87ca8103 0x82e1da8707025f 0x19142cf85770345) (w 0xe8410584b10326 0x64e12983b50a3a 0x2f54113812b055d 0x68e28e855508be)))) (q (q (q (w 0x68c2e38c0f0da5 0x14740c9855504f6 0x3cc40a4193876a 0xf4425c88b30326) (w 0xed4013851d0712 0xd64040800b009a 0x9c005804d0762 0x214c2da87d88017)) (q (w 0x141c2ec402792be 0x2a14548871713ae 0x280c1d5404d85fa 0x167c02640819466) (w 0x3ce3c08414809b 0x64e37380db0db1 0xe641ce835715dd 0x28ca0d1c3a10b3e))) (q (q (w 0x1fc05d420b81d6 0x24c43d9425d973a 0xfe4158c00b04c3 0x209c42a8798859b) (w 0x1ec16642e19052 0x65c4d442ff87f2 0xe6428288e10d0e 0xb8429d83570d92)) (q (w 0x106c3e588270f32 0x1ec3d8430d8b3e 0xd6c6238bdc8693 0x1dac55683570e2e) (w 0x16a4259841b1856 0x1ee43e08bcd0f7e 0x12dc00583d10f5a 0xfe403d859f07f2))))))))) (q (q (q (q (q (q (q (q (w 0x6e445c88dc86fb 0xef417a878d17ba 0xbf43d983f50b5a 0x1eb43dc87c1179a) (w 0x209a17ac59f047e 0x16b440042f385e6 0x1ec17a43938fea 0x12dc259841b0ed6)) (q (w 0xbfc1fc837d0016 0xbd61fc800b0692 0x67c2bf8a71016d 0x23942e489cb0d6a) (w 0x29bc1e182670c76 0x2de2cf848f05fa 0x1a0c35a840b07a5 0x123c33b866f11b6))) (q (q (w 0x67a133c59f0686 0xd5c3d982670162 0x1ea43dd87bf016e 0xf443d687b90f82) (w 0xbd403d80270852 0x9e00583f9047e 0x942058c3431081 0x1fe45e807f0176)) (q (w 0x2c205bc8bd04a1 0x167c197832d05fa 0xe941da84028163 0x5c41a189fb0d06) (w 0x1eec3d98bcd05fa 0x1eb43dc87c10f52 0x67e1e8807b0b3e 0x67a133c1ad0339)))) (q (q (q (w 0xfe400580270982 0x151a013c2f5047e 0x9c1a4419f927e 0x132013c3f90016) (w 0x2f343c68bdd0a6a 0x1ee43e087bb0f7e 0xef42cf80f30f5a 0x167c07987b3179a)) (q (w 0x9c1fc84c100f6 0xf44005823f05ea 0xef457f819e85ff 0x208440a84c10ef6) (w 0x1fcc411881b103a 0x8fc1e880f305fe 0x67e2cf802705ea 0x1a0c3ae89590371))) (q (q (w 0x58c08189fb149e 0xd0c44882ad0556 0x242a0dcc59f0f5a 0x9f44418a4f181e) (w 0x45444881b904a6 0x1ecc17e83430982 0x1eb43dc87c10f76 0x67c1a483d100f6)) (q (w 0xbd41fc800b004e 0x17241e987b2804f 0xbf422683c30c76 0x1f043dd87bf0f6e) (w 0x167c1e887ad0f72 0xbd4556835700f6 0x1dac00583f9047e 0x2c1a480270836))))) (q (q (q (q (w 0x5fc527411587f2 0x2a6c448815b055e 0x1e3429d804d06b6 0x2d4c527404d8b56) (w 0x1a241de8bcd02b6 0x1ecc130804d042e 0x1f043dd87b70b56 0x106c1e887ad0f72)) (q (w 0x454005807b0b3e 0xfe411f82f5004e 0x2bc4049825c809b 0x29f4156419f835a) (w 0x115203fc26d00fe 0x1b0c58b8923089e 0xa3c3cb853b150a 0x123c2d588170fbe))) (q (q (w 0xc2c0cf859f0686 0xf4403f83f5102a 0x1dac11f83f909c6 0x206c41187f30a7a) (w 0x1e0c40c82f5103a 0x454005804d0f62 0x9c26280270836 0x13625e802785ea)) (q (w 0xe6203fc3a50f65 0x301a08ac3830712 0xf7408e83a302ce 0x12c43dd83430d86) (w 0xcfc08a83f50616 0x236c34186a50cbe 0x2f7445488810d92 0x1edc61583bd0f1a)))) (q (q (q (w 0x2f3416684b90f66 0x139c3df85a9009a 0x1eb43da87ab0f82 0x9c00583d10e82) (w 0x1ec1fc404d8b3e 0xe8422d404d809a 0x1eec54d86c3150a 0x1ecc29d85ad0962)) (q (w 0x1f0427387b70f1a 0x12e400583d10f5a 0x4762cf8027097a 0x59e4ec83051061) (w 0x4761fc807b0239 0xe3c1ea8a530459 0x24c5ce419f8706 0xfe404082670912))) (q (q (w 0x13425c811d097a 0x206166804d804e 0x1ecc2d683bd0299 0x204026859f0f82) (w 0x9e013800b023a 0xfe2026c18d0559 0x9e013800b0692 0x2063d480a50f65)) (q (w 0x20438e83f30c35 0x14d438b807f06ae 0x1ee43c683d10f7e 0x1fe4768a6d0f5a) (w 0x106c3db89c709f9 0x29438e40818f72 0xb62049c7a90f66 0x24c1f983591326)))))) (q (q (q (q (q (w 0x23b403f851d0102 0x1ec401383d114da 0x1fe005878d0f5a 0x47646680031265) (w 0xdb438b8a811535 0x7b420d811d06ae 0x1eb43d887b907a2 0x1efc2d9878d0a6a)) (q (w 0x1eea0a6c00b0f66 0xe8443c86c303ae 0x1ee438b83570732 0x1efc2d9878d0a6a) (w 0x6e41ad8a828373 0x1ecc1e8814d07e6 0x2c3d687b1115a 0x1b520a6c02700fe))) (q (q (w 0x2a6c040801d0742 0x1ee417e83d103f6 0x16dc28e87ad0f62 0x2c013845f0f76) (w 0x1ecc3c6807f029a 0x2c049401d8016 0x112040c2b100ff 0x9ec52782af0212)) (q (w 0x58c48582ad17e6 0x6e648c8152829b 0x1eec1a1814d0be1 0x12c406d87bb089a) (w 0x2f3454d8319063e 0x1eb408a84bd07ee 0x1edc3d987bf0b66 0x167c00580270972)))) (q (q (q (w 0x204005878d003a 0x87c1d98608829b 0xa041ac8a8302ea 0x9c040814d003a) (w 0x250411183a4829b 0x17dc4c98a511722 0x1ecc04983f306b2 0x1bea0bac2490a3a)) (q (w 0x1c7450c83b5013e 0x1ecc22f851d0a9a 0x52c110813a83af 0x75c1ac828114a2) (w 0x53428e81dd02ea 0x76013800b003a 0x3ea04ec09d0e15 0x3ee2cf83d10ae6))) (q (q (w 0x3ec39780a51051 0x294417414d92d2 0x53428541758e6a 0xd5c55286c2829b) (w 0x1f2c3e987170ae6 0xf440a687c90fa2 0x12cc2f684f512d2 0x75e34f8798829b)) (q (w 0x7b641485730619 0xf440f680fb0cd1 0x17b428988b712d2 0x30da0f6c14d096e) (w 0xb842b98357154a 0x20bc41389291056 0x167c45b89691052 0x25a41e880fb0cd2))))) (q (q (q (q (w 0x7b42f68513116e 0x3ee00e8495029a 0x53639880a51055 0x284372802f1411) (w 0x36c38d41ed8e52 0x1cd4396844d0be2 0x5c40f680a50686 0x12c400785ed029a)) (q (w 0x3ec25c800b097a 0x177a0f6c59f12d2 0x1f2c05186dd005e 0x1a6400e81ed0e3e) (w 0x1ec00e40fb81f6 0x9bc51640fb81f6 0x7b6013801d01f6 0x9bc496837316cd))) (q (q (w 0x8b6168879683f7 0x9bc0fd8523145d 0x11245f041fb8966 0x4dc23882dd0d8e) (w 0x3b43658225018a 0x7ec04182ad0556 0x7407d826f0966 0x61c25540ed804e)) (q (w 0xc6418e8601031a 0x4542628be907ee 0x3b4013826f0836 0x153400e80fb03da) (w 0x2f8427b863281db 0x29720f6c489090a 0x9bc517425d8b3e 0x9bc2bc8b0504c3)))) (q (q (q (w 0xc7418a848b0242 0x7b45f48b5707ee 0x9c07d801d01da 0x1b2c09b80b681db) (w 0x7ec5458453055a 0x2de137835907e6 0x2dc20d8be904c1 0x7401380fb01da)) (q (w 0x1b2c09b85ce816f 0x9bc5458453055a 0x7b45f48a2e83f7 0xfcc1ac81fb016e) (w 0x7407d826f01da 0x40c09540b7804e 0x3ee1c4819e81db 0x67e5c8802f0185))) (q (q (w 0x7b62e380a70f95 0x9c44f88909033e 0x3ec28e88b304ea 0x3ee01380b7003a) (w 0x4544ab87f91165 0x2dc28e801d0836 0x2e4451f419f804e 0xe0c459827503f7)) (q (w 0x294c111819f02da 0x7407d83b51282 0x3ee01380b70a3a 0x4340b6c04503d9) (w 0x5b20cfc31f0632 0x3b40cf8bd70212 0xfdc18f83190962 0x9d45c88a53076a))))))) (q (q (q (q (q (q (w 0x12e408a88b304e2 0x147407d8249003a 0x171207dc0b7004e 0x250452982210276) (w 0x9bc319831d1326 0x147400e80fb08be 0x156a00ec027016e 0xfcc28e89931376)) (q (w 0x9c05b801d06b2 0xdac1e083de803b 0x167c3df87a90b6a 0x2dc1d983a4816f) (w 0x2c03f83590f66 0x2e7203fc01d004e 0x29cc2c480b7849e 0x82c4a340fb87ca))) (q (q (w 0x251a08ac01d00fe 0x6b408a84c515e2 0x3ee00e807f01f6 0x1a3c20f84411265) (w 0x7407d800306da 0x28cc00b83aa81f7 0x1fc07d84b9097a 0x16cc3d9407f803a)) (q (w 0x167c3df80d501f7 0x456005801d00fe 0x1fc07788df169d 0x3be00e8115004e) (w 0x48c25884b90a55 0x45407781ad17c2 0x1fe00e802700fe 0xdb4503820b017d)))) (q (q (q (w 0x7ba077c51d17fa 0x3bc20d85eb177a 0x2f32077ca07035a 0x1ecc2db813501ce) (w 0x20410b845f0f76 0x7403f851d01de 0x762cf800b004e 0x213a013c08f11b1)) (q (w 0x1e9203fc5350a72 0x20603f87a30a62 0x23e12189c109b9 0xf12073c59f078d) (w 0x167c1e140ef8b3e 0x48e2cf840c822b 0xcaa09dc59f0791 0x167c196416d8b3e))) (q (q (w 0x7b62cf8328833f 0x296a105c59f065d 0x167c30b42238b3e 0x99e2cf888084c3) (w 0x176a147c59f110d 0x167c36442b18b3e 0xb462cf8a84859b 0x169a16cc59f1151)) (q (w 0x167c12242e18b3e 0x46e2cf811a848b 0x3a17ac59f088d 0x167c524400f8b3e) (w 0xc162cf888e85ff 0x17ba186c59f0bc5 0x167c5e643198b3e 0xcae2cf8bb88653))))) (q (q (q (q (w 0xa6a196c59f0c9d 0x167c4da429b8b3e 0xd262cf85d2865f 0x17ea1b5c59f08ad) (w 0x167c09a437d8b3e 0xe3e2cf8c36826b 0x3521d1c59f1319 0x167c00940d58b3e)) (q (w 0xef62cf85108027 0xb621e0c59f07b9 0x233c1cd43c38c7a 0x9943db43c58a3a) (w 0xfc4d743c78e5a 0x8a41da8075161e 0xe6402a8652807f 0xed40ec889b0582))) (q (q (w 0x67a1e4c07f17ee 0x2ac41643d38596 0x303c3ae889687ab 0x27c37687331122) (w 0xf543ea882d0152 0xf2438781d900fe 0x7345ae8a6680ff 0x7c44ad81ef01ee)) (q (w 0x20b42cc8135001e 0x1fc3d182170b46 0x4d4260800e81ef 0x1f542d1882d0b32) (w 0x15720e6c07f0f46 0x1d841d8846d01ee 0x1f5410b84c7039a 0x3da0e6c07f0f46)))) (q (q (q (w 0x4d400781f101be 0x85c2d1882d0b32 0x2b44263807f0f46 0x3de03f87a30faa) (w 0x3c07b81c10399 0x1e8c2cc87d5026a 0x3de2d1882d00fe 0x1e8c2cc80d50fa9)) (q (w 0x3de07b81c180fe 0x21240c184e50381 0x1f5409a800f01ee 0x1fc3d185a30b32) (w 0x26ec236407f905a 0x706017865281ef 0x1ccc37681cd80f2 0xf5605280ad0793))) (q (q (w 0x48a03fc82d00fe 0x299a1eec2d911b6 0xf721efc225043e 0x21441d085ad07ae) (w 0xf7603f8a8300ea 0x71441d84b91085 0xac40b989190692 0x213c61d85b31092)) (q (w 0x85411483df0f46 0x3a43c38c2f07ba 0x1bb401a80370022 0x194c3de881f1612) (w 0x1e403d807d039a 0x82444241c580fe 0xdec19f84cb02a6 0x1ad417c82fd016a)))))) (q (q (q (q (q (w 0xcb41a888db1232 0x97417f87a306d6 0x99416c82b104ce 0x21445a2884f01aa) (w 0x4a40c28bf3135e 0x1fc3b287eb1066 0x4a61ec80e90f0e 0x1cc42483a10d85)) (q (w 0xf6409483df0932 0x1ef440f8b0901d2 0x1ff4041804f010a 0x1bb401880330382) (w 0x1fc0e287330146 0xf22094c3d50faa 0x4a438780a9013e 0x70649182d08253))) (q (q (w 0x912094c1291059 0xf4c1cb41c58232 0x4561eb8114839b 0x1f2a104c74b02d9) (w 0x5b210ac6fd0152 0x7ac24a42f98c4e 0xcfe07487a90f8e 0x1121bdc1cf0b21)) (q (w 0x1a521cbc13d0286 0xc1a1e4c5990b2e 0x16ec5ea4315862a 0x16e43e543d39556) (w 0x1e3a04ac0951056 0x1f3c3e887d505c6 0x1e621eac7cd0f86 0x209c414882d05c6)))) (q (q (q (w 0xf52171c8250fc2 0x252171c2e30b76 0x9d41e943d5896a 0xf764778b2d0b1e) (w 0x16ec3e743df88d2 0x16ec3e843f5904e 0x1d0c46043f79052 0x1e642dd878e87f7)) (q (w 0x20b42dd87d48807 0x86c10883d28817 0x264c252440d85c6 0x19da20fc4a7082b) (w 0x16ec3e2866d11a2 0x264c00583f300ce 0x25a41ea88ef0b2e 0xfdc08c83d111e2))) (q (q (w 0x1f142dd87f48017 0xec4252406787aa 0x86c463442592d2 0x13f40e4805707a6) (w 0x86e4b488ef12ae 0x14f42ae81f5081a 0x12c425984c712d2 0x25425b800f07ca)) (q (w 0xf72206c8ed0b36 0x10321eec9690bfa 0x13642064427827a 0x23bc490858d14c6) (w 0x2c320440d812a 0x23bc20684a51326 0x12c425983f512d2 0x166c04a84b7001e))))) (q (q (q (q (w 0x7bc201440d91da 0x102c1f08537032e 0x1034283851d0aae 0xfd44b488ef11da) (w 0x3c25883f70966 0x10942cd8095096e 0x11f40dc8678881b 0x10442cd859705fa)) (q (w 0x10cc04388f08867 0x58c25883f700ce 0x3c25983f501b6 0x10ce2cd8095096e) (w 0x100a21ac1b90d35 0x164a219c1ef0866 0xbf447889210496 0x13bc34b89cb08fa))) (q (q (w 0x10442708433032e 0x155c164840b094e 0x141c292851d0aa6 0x25a447785990b2e) (w 0xfdc25983f500ce 0x103421280950962 0x137c26d83dc884b 0xf7c27043dd812a)) (q (w 0x107c1efc09512d2 0x23bc206842507ba 0x1292206c09512d2 0xb241f588ed0016) (w 0x154c178858d07be 0x12cc1fa896909c2 0x25425b800f0962 0x10342468a410b36)))) (q (q (q (w 0x109c2c7400b91de 0x25426f88ef07ba 0x36c0d0869287bb 0xf7e2cd85990b2e) (w 0x4641ef81570805 0x58c2cd800f11da 0x55e1fa840b0822 0x13bc34d891902a1)) (q (w 0x166c2cc8597032e 0xec44e2441f82c6 0xbdc4788357094a 0x265c2418b8309da) (w 0x36c0a785e913ae 0x165c20f81ef0806 0x12dc00780670b32 0x155c28381630b36))) (q (q (w 0xf7428e840b0822 0x23bc206848d0016 0xfdc25983f512d2 0x10520a7c0950962) (w 0x13bc0cd80dd0616 0x131c2bc85990b2e 0x2cc1fa840b0822 0x100c2cd800f0226)) (q (w 0x43c55383d301e2 0x14742ab8157029e 0x12dc25883f70a0e 0xf7429380950966) (w 0x25a4206848d0016 0x100c06d843511de 0x58c2cd800f07ea 0x25425984b70016)))))))) (q (q (q (q (q (w 0x54c06881f0829f 0x65c277869b1232 0x102c208814f03de 0xf74283851d0aae) (w 0x1034246800b02c6 0x12dc1fa83f7001e 0x16642cb84b30962 0x2544b488ef0b36)) (q (w 0x341d684a48017 0x53e005809512d2 0x1734043825511d9 0x141c20884ed0d36) (w 0x16341fb835704a6 0x165c25883cf12f6 0xd5418d83130b32 0xf54339839b0816))) (q (q (w 0x55e4b488ef012a 0x12c40ef811907ed 0x23b404a859704a6 0x5b428b848284ab) (w 0xfdc20882fd0232 0x2542cb88ed0962 0x1244201431380ce 0x2cc08980dd0336)) (q (w 0x265c241847d09de 0xbf40b6862913ae 0x3c425883f70822 0x16341e985070aae) (w 0x164c189827104ea 0x12cc1fa815711e2 0xe6c185831b0816 0x165c0a7867306aa)))) (q (q (q (w 0xf5447785790b32 0x19c04a84c712d2 0x2c17788670672 0x2c25b800e8017) (w 0x106a005c59b012a 0x2c1cc40dd8872 0x9c61ab814f894a 0x164c20589b904a9)) (q (w 0xb1c2538119078a 0x12cc18483f707ea 0x2c1ea85970962 0x23b447783cf05ee) (w 0x166c04384b7001e 0xb8c042889c85df 0x12dc2b0800f03ea 0x131c2cd84b30962))) (q (q (w 0x248423389610a7a 0x23b4477800b05de 0x2fc4098856285c7 0x252177c00b11de) (w 0xb8e043896905c6 0xc2e4b4800b0ab5 0xfd420183e1001d 0x12cc51c88ed096e)) (q (w 0x141c29383d3010e 0x166c4b0840b0616 0x12a424689690016 0xc2e477849d07ee) (w 0x119c16483610949 0x25a404a84a70616 0x952185c2e311de 0x3c276869b0b9a))))) (q (q (q (q (w 0xf4c13a84b70822 0x164c205850707ee 0xfd432084b1139e 0x1184274892106ce) (w 0x16642cb846708d2 0x95647789690b36 0x138425b8157001d 0x164c259813d07ea)) (q (w 0x166c16183eb0312 0xe7404b415791de 0x4f427084b105ce 0x2c4b083d50b26) (w 0x23bc0ab84e9058a 0x2c4b08a9912d2 0x2a6204bc8ef12d2 0x25a4477800b12c2))) (q (q (w 0x164c03e828682af 0x954177809702ae 0x25413882e30616 0x25e04388ef12d2) (w 0x1634292805506e9 0x23bc4b4800b12c2 0xdba0abc09702ae 0x16342928189966a)) (q (w 0x2c1ea88ef148a 0x55c2308467012e 0xeda12ac969012a 0xe0c0c4801d07ca) (w 0x55c233846104aa 0x25400583d511de 0x25020abc09712d2 0x25a400588ef0436)))) (q (q (w 0x86e31e813a8313 0x102c208847d0cee 0x14941c1850f0312 0xb241e983f50836) (w 0x165c233846908c2 0xbf44b4809511de 0x28441e4418987ee 0x258420582fd0822)) (w 0x2e47789690016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362820790),(2,98967590600839),(3,98967590600851),(4,80274013601808),(5,4705994436014115785614826794532943),(6,132505379938449),(7,11677450286),(9,1135043458492719232),(10,7932933209995349139590),(14,1094496220117393614),(18,900817243528568966),(19,8154429265010962407560),(20,1558296054712647739),(31,75264487676546081145290905),(36,76473745663680669208289468),(37,869297544769167533),(38,132504104698025),(51,12885958734),(63,16241320050),(64,136355683680375),(71,309521886523473345291030585394),(73,105565599793210),(74,16107700353),(75,14698414209),(78,1053925882802479133),(83,10201727041),(87,9798991907),(88,100954161428872561898938438),(90,247607957310063223079140941863),(91,133603280773303),(92,11208376454),(93,11476811910),(94,12013682822),(95,15234908294),(96,4505254168279410255556399132841752717999538210),(97,11342594182),(98,11611029638),(99,12147900550),(103,194621209362531),(105,37783101309046414865981457),(106,136352395354240),(107,75264635322574957832405161),(110,15705383139),(112,100616656593031),(114,968376736504209471),(115,1558312547454246986),(116,516155),(118,76473745663680668939722921),(119,1558312547454246994),(121,138555110064257),(123,1080992019110355112),(124,106114617516185),(125,102263239417914),(138,104576695632176337960714314),(141,7708172398800220013494626989596701),(142,601708380666219365477668831414),(143,8929061900173704495227),(145,12987084341976316444752),(146,76473229078273864857370796),(147,128654538801323),(148,1982578),(149,76473745663680668939780273),(151,105563586035737),(152,139104060121269),(153,12349530259),(154,869295341987176495),(156,103916332499115),(157,1558312547387064394),(165,9335174031207529119901),(166,131951865233473),(167,14094434433),(171,129756533620865),(172,133053390217312),(173,869295894897729693),(175,1090003063702249584),(176,1117027414004392116),(179,16913399937),(181,9335147005214604058805),(182,183623811194954),(186,136349911810113),(188,12886147216),(189,851282596369686674),(196,318543013483469201417833453029082712916047),(199,990898032504709268),(201,8486322008206566809616),(206,9187573047676185796786),(207,183623811194950),(209,64984264224221502741536842),(210,101167352160403),(213,133605160050901),(217,837769598330101906),(218,1089973376620331187),(219,1089971177462849682),(220,1950092726733496358),(221,1634840752750411814),(222,1094495670428688586),(223,61816606602597945616106508825641254994),(224,1715941834960584766),(225,94909679945346526835343419),(226,38690127764705702582829103),(227,1950117466483327023),(230,12323397936969086009423),(235,105565330522141),(237,9298276039463032807607),(238,9335174031210683621558),(239,1414197357230645290),(240,1139544311153205436),(242,11437499272096421175318),(244,139102583734417),(245,14429904959),(246,1504246261309063238),(251,1094501167718318227),(253,9335174031206992150696),(255,481918149437292591),(257,11437526291494759424041),(259,1139547609419415733),(260,190770636775498),(261,183623744045126),(266,105563317338129),(269,1932111316458815562),(273,4612231017210124419128),(278,1053962171786944566),(283,1035947773277429850),(284,117660227707025),(285,136902151168178),(286,1139544860841803964),(287,138554170359931),(288,11585104750433446281258),(289,1414197357230645298),(290,4722915986899330285610),(291,1414197357163462698),(292,9335174031210683580598),(295,12550856875),(299,138554707230843),(302,38690127764697458393366590),(303,1053968768856678506),(304,316949526648266451926372466710),(305,2596457951153752811170851329892431),(307,1860057023036440638),(312,12885958739),(326,927820695659610193),(327,316949526759199150935326048312),(329,9298276025712023183453),(330,139101174423733),(333,1032515441575166157706788298812),(334,12952510521),(335,128655343706208),(336,626472924366146531820909822121),(340,9150688561780085112984),(344,1945625415956480062),(351,128654740144299),(352,127008090284167),(358,1891582220428034110),(359,1080977169931051089),(360,1873567821918552126),(364,1927611017446998078),(368,1909596618937516094),(370,136901480038553),(372,76473708770187572711932056),(373,1094502817254269129),(377,126456051982432),(378,15790989454375851352126),(380,202865264681034),(381,1080990366620901488),(383,38689980073650727508467759),(386,38689869460746876463071270),(388,8634067138824709456076),(390,316949526648509678744729436222),(392,136355616571511),(394,121510666289355),(396,24181431311156690110767146),(403,69520355922332926327627878),(404,12483674158),(405,4612231017210392854588),(406,4722915986899397468210),(407,316949526648266447527789019174),(413,139101174366365),(414,136903694753961),(415,12885426239),(416,819734305005428752),(420,4722915978652724625455),(421,277331515939561726010775109666),(424,37783285817029446360088636),(425,264948790484262719457119920175),(428,139103053611165),(429,14429921343),(430,1139547609419391129),(431,1522279351851835410),(437,4722915986899397468202),(440,8966135553199758000274),(441,9335151511563211866289),(443,9335174031209609765079),(444,1139544311153000629),(445,1139544860908789941),(446,576523978249035831),(447,105564861513825),(448,73148498570861901555843206),(451,100066095317046),(454,828755250638954631),(455,2596450523211359430959640187748408),(456,121510330310792),(457,138552290582606),(459,936852637952909448),(461,76473745663681218024734920),(465,316949526759199144338256281656),(466,864793393237860410),(467,767579650770084912868771586086),(469,8966153550553756844166),(476,133056612221051),(478,856725237389638869258821320768),(480,316949526759176625789826744368),(481,1562819447629987902),(483,8486340029207381065789),(495,21436154476303134535663187721095340074),(498,1974499),(500,121510733349021),(506,126456723152998),(507,128655746408554),(508,138553297944732),(509,8929070911222122463402),(511,12550455324),(512,1558304301117038671),(514,105565666721889),(516,1089984372004577358),(521,128651115626587),(523,133603213631623),(525,15705358563),(526,16242229475),(528,29922832695026112912244742),(529,981886983147143291),(533,1499193),(534,9335174031210750632136),(535,14698340486),(552,120406993322012),(553,968386083560824967),(556,100063947743286),(558,13282196222757367775272),(559,139104932995265),(562,9298140877039728304144),(570,1089990971155439762),(573,133055538126971),(585,1080969473349263407),(586,12550848575),(588,132504104665233),(589,7121294494496553648182),(591,1139544312226742453),(597,9334921798841533825192),(598,981890284366291008),(599,9187514482735060926480),(614,9150404801462012747841),(615,133055269781627),(616,896306371543924372040243961903),(626,136902151168176),(627,138553096355963),(628,9335174027361318961352),(629,133603213639863),(632,13872528070710259392600),(650,6789158507985086054534),(651,2974031),(652,1080969474155085921),(653,810742502202146832),(656,1135039059975954544),(660,9335169527061300125869),(662,623997044361407791257462669479),(671,9335174029561080512725),(672,133605160050835),(673,4928942484120846370356042750451741),(676,1080983769819603056),(677,136351992299640),(678,121510666248348),(680,136349979033720),(682,1139544861915488429),(694,138554170097787),(702,136353267327054),(704,132504036917312),(707,828761847775830152),(722,12215238719),(734,14351864145614343323654),(735,7121294495598012334134),(736,14942159955973048975366),(737,14315123789751604543522),(739,85772108693601),(740,3481969),(741,981890282352812122),(742,3547451),(744,792320314938127972792055300143),(746,9150639005139001606187),(747,14794739135668052885538),(750,3187043),(754,113261912113215),(755,1053944577185071227),(757,9335147005211651268781),(758,113262583840846),(760,316946806048744553038219698214),(761,9334921798839721664636),(762,3383607),(764,684627417373917281),(767,3547447),(769,1116991675178483841),(773,108203214751035348977377327),(774,9798991939),(778,3547457),(780,105563586429025),(782,1080992568060108912),(783,3318099),(784,16309305491),(785,1135020364050055227),(786,9150638998538911440939),(790,3481935),(791,3514703),(793,1139544861982597307),(794,1135039062123438192),(795,3416411),(796,869296444452053046),(798,3514715),(800,1139544862318362829),(801,126453636186214),(806,13208413754460270772294),(810,131951194325104),(812,136354072633434),(813,1089973376687325330),(815,3449191),(816,1121523863249158325),(820,1053947876390813793),(821,133056611958907),(824,2973999),(829,1094501717474140307),(831,74960116241692341310070841),(832,85771705958428),(834,133055538454663),(837,5111761502067953694277419265343535),(838,133605831155925),(848,126458199982199),(849,136349240836216),(851,302093035111186450649218170918),(852,73450766923757856256327884),(853,131953945788528),(855,9187460452737296728210),(856,128652659441770),(857,11806479192865622130736),(859,136902151168166),(860,11437526296992653131814),(861,623996740321928747607938793624),(865,302093037066712479041694851134),(867,14430126215),(870,102816552108086),(873,6641602578040793268321),(874,4169401060405654708298),(875,1139547611231781052),(890,83572682702872),(900,1035927980054863896),(907,316948317316753594907674402878),(908,783712107270774830),(924,106114684625049),(925,139101174407321),(926,106115422945461),(927,702641815212007489),(929,102816753819818),(931,837755302798958650),(934,113259496652878),(935,810742502202245148),(936,117659825176744),(938,119856566419546),(940,7121253952752112631854),(942,106114483200145),(945,98968060395688),(950,1135006073687965820),(959,7121294492848293650486),(970,1080962878159519856),(973,138553096110173),(1025,1121529913448792245),(1028,8486367065100608528481),(1029,106115154387089),(1031,98967926169768),(1054,113262583742542),(1067,783705507583754289),(1068,1121529912375124149),(1069,864786795631353905),(1070,12322934001327489499206),(1071,1135012667535925265),(1072,1103515513865822387),(1073,14497276039),(1074,138551351181436),(1075,14832836817),(1076,8633923006042299809964),(1077,3383655),(1078,132504104698029),(1084,119311441690777),(1085,136902151110825),(1086,1504264404458922058),(1092,36574286196931022469922886),(1094,3481959),(1096,136902151151773),(1097,927825092632232001),(1103,128652524994625),(1104,91277699689437103546294314),(1107,8855419025868775497821),(1110,128657491705979),(1111,102266795728959),(1112,1020120927764879247327212830800),(1113,9335151499467107565724),(1114,136353804632183),(1115,136354878374007),(1117,309517351981630540618521722909),(1119,133605831123122),(1120,8929070911221921120426),(1121,1135043461982617785),(1124,8633945489401927565418),(1125,1139547611231568050),(1128,1932103070188789839),(1129,702641815883399265),(1130,100065357119542),(1131,138548264091772),(1133,3514721),(1135,132504104657065),(1136,3449143),(1138,3383643),(1139,9335043399328464011404),(1141,3416379),(1143,16913006721),(1144,119859653386330),(1146,105562915258432),(1147,9798991968),(1148,102264380375098),(1149,102265118572602),(1150,869296444452053111),(1151,9298028310144627409052),(1154,139102986444973),(1155,3481903),(1162,126458267320526),(1163,869295343665315976),(1164,3547439),(1166,139101174358189),(1168,139103053766856),(1169,3416445),(1170,1121530462063755417),(1171,128106058154153),(1174,9335151511563211866284),(1177,1035946125889749126),(1178,837755302262349882),(1179,1094498968963571890),(1181,139104395731117),(1182,9335133471323024957615),(1183,1117012566570098778),(1184,1139547611231617208),(1185,139101174456504),(1186,120411020517523),(1187,12282118278),(1188,12550455386),(1189,105565331505215),(1190,1117025761380720704),(1192,136351656632416),(1193,73450582456316567458594962),(1194,302093035111186450099126714390),(1195,1139547611231699122),(1196,3383631),(1198,309517351981630540618521763869),(1200,1139547611231748312),(1203,16644964481),(1205,136351656714294),(1206,138553297944777),(1207,828759649557880980),(1208,14832533653),(1209,136354877939814),(1210,118211795427475),(1211,9335106449725394845819),(1214,9150566907408158613594),(1216,3449203),(1217,85771571429441),(1218,8486484158686758821927),(1219,981890281547505754),(1220,9335151511563211907253),(1221,9298010295746184970396),(1223,1053944573828915243),(1224,1117021365079072888),(1225,136903762043084),(1226,12550094864),(1228,11142315339769518088230),(1229,828759648484098193),(1230,869295893421129873),(1232,136902151209141),(1234,916113412504594915006008148018),(1235,14697939040),(1237,1053968771272630374),(1238,9150422825756194070571),(1239,136902151110809),(1243,11437499272096421175334),(1246,1080992019110371495),(1249,916112505662629218849355423799),(1253,3481963),(1254,13873054991866326212696),(1256,1094498966950027442),(1257,41875732783972778553736966913439571984),(1258,981886983012835344),(1259,3416427),(1264,42040648761796488061335077206675144752),(1265,8855491099955487432747),(1266,117657945899105),(1267,12550455392),(1268,1035927976296177703),(1269,1135043457754038391),(1270,13892730926),(1271,1139544860908855483),(1275,9298276039463032750258),(1277,13577366650333239574576),(1278,118211594215559),(1279,121510599164104),(1280,105562914799680),(1282,14430126281),(1284,8993374266),(1286,1116998273120706712),(1287,1090000867967975594),(1289,15771418720),(1290,12282282131),(1292,9187577558973267247304),(1294,1035928531287302278),(1295,12953518129),(1297,12953493680),(1298,864776896872185881),(1299,869296994879168658),(1300,1859759),(1302,12953551023),(1303,9150454358654328406168),(1304,8117436682278578323596),(1305,133603213631654),(1306,136905573081145),(1307,106115154444441),(1309,7084369478404239851583),(1313,138554706968699),(1314,1139547611231781084),(1315,13577366650333306880080),(1317,133605361385687),(1318,118211191816345),(1319,837768498281513018),(1321,136905573990569),(1323,1094498968359362743),(1324,544757697290793402271456706700),(1327,1135026962529476624),(1328,37783285731457754301284414),(1332,13356005721448725102666),(1338,911186135677808726171221499951),(1339,13577312604388730871887),(1343,106115221495953),(1345,139101174431901),(1350,6863008549519725232191),(1353,981886985562701887),(1354,986390585190768703),(1355,1035947769452257382),(1356,16242155731),(1357,102266258841655),(1358,12952477745),(1359,309519165923762284773838815249),(1367,9187577558973266985127),(1370,9298276039463032791218),(1371,136903627808978),(1373,1139544312226996437),(1375,9150287705671201398812),(1379,132504104698001),(1381,1040450275608510671),(1382,95207631224151948569313340),(1383,995415378779332754),(1385,76473708765660331235451051),(1393,106115422855313),(1396,1099011915513651410),(1397,1139540462862344379),(1402,12952510513),(1408,1121502422503882887),(1409,972888030699487377),(1411,1139544860908806301),(1412,133055538217083),(1413,14362828945),(1415,8855306451275415355536),(1416,981886983549706264),(1418,132504104689837),(1423,3039579),(1424,106115490046105),(1425,66498742345067553988214924),(1427,9298248963432396005392),(1428,14497275987),(1432,1139544862318485692),(1433,132504104698031),(1436,1139544860908757149),(1438,1117024661198004336),(1442,16913465473),(1444,76171477315286115515269330),(1445,981886985562972214),(1446,103916332564659),(1448,1121502422772408501),(1451,1139544311555875029),(1452,9187347844052834156712),(1453,1094503367748239538),(1454,1139516820946280621),(1457,8892199938323725557814),(1458,7121262966551994310710),(1464,101167352127657),(1469,1116991675178483832),(1473,109412288162616967747461162),(1476,104879037781068981966962748),(1480,124806650757288),(1481,98967590600871),(1484,981883686357368922),(1485,1099011914909573335),(1486,1094478076094898346),(1487,8855504605810728960144),(1488,136902151209143),(1489,1094498966681591986),(1491,121510464995532),(1493,102816283967549),(1494,995413179621859474),(1495,1139547609755197624),(1496,12349530247),(1503,100065759191064),(1506,1053941280395296874),(1509,927840490828922958),(1513,1418667970636628006),(1514,98967590600800),(1515,1139547611231748280),(1516,981897975645864011),(1519,136905372475561),(1520,1139516821147631786),(1521,6641602578040793202785),(1522,1035926881885814886),(1523,1053928084376207457),(1525,1121531010343166133),(1527,1121502422369714342),(1529,139101174341777),(1535,15235121323),(1536,106115489964177),(1540,128657223270523),(1541,1139547611231649980),(1543,136902151053457),(1544,1080949682677350497),(1545,927827295346630734),(1546,14362583174),(1547,1753280),(1548,9298140881440928964701),(1553,1040456322922463399),(1560,9298212957725321977899),(1565,132504104575133),(1573,39881018436209064370942578692989845566),(1577,12282208401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62400584b307e9 0x12a4253849d07ee 0x2544778157091a 0x53c04b88f104e2) (w 0x260c3e5400b80ce 0x252c00740678c32 0x25e001865a812b 0x20fa0a7c0ab0fe9)) (q (w 0x17241704157952e 0x9561ed85428313 0x2138c3db0535 0x4a14dcc17146e) (w 0xabc10b88110b52 0x40f481911026 0x27c4024013982e 0xb8e39282250e06))) (q (q (w 0xa6a009cb0b0025 0x27c00787030302 0x1ebc0748001026a 0x204c2d582390e4a) (w 0x2014009880d03d2 0x27c03d87248027 0xaac10f8703100a 0xb8a09ac01304d2)) (q (w 0x62c15682af04da 0x4c57181350ea2 0x30543924013982e 0x4c40286e10146) (w 0x245c0468b20826b 0x4d403d80110002 0x28c4f287c70e4a 0x4c3708805015a)))) (q (q (q (w 0x155c0e9822e8003 0x4d60e786608027 0xb820f4c2211005 0x2b4c1fd42399396) (w 0xa6e1ec80e684db 0xb8e06685271259 0x4c43a1849d024d 0x14143108bac824f)) (q (w 0xf944e8886885cf 0xbbe0d480cd0962 0x1e320e0c1c10b09 0x1f22185c0e9092a) (w 0x203a189c7d50ade 0xc6e15682ab0206 0xd56074857104cd 0x7021b0c09f0df1))) (q (q (w 0x3520e0c25b0ad6 0x8e42414367842e 0x14e40d082448473 0x1b4410286ee848b) (w 0xae423e87e686df 0xbc423643b7856a 0xbe617c84d4878b 0x1c9a1e4c07d1611)) (q (w 0x28605083cf80f6 0x9bc2cb836707f5 0x2c221b3c2571612 0xd9a1e9c2571286) (w 0x9bc1e981c90636 0x6521b3c2571612 0xc6c01e8103024e 0x4a42b78995055a))))) (q (q (q (q (w 0x2f84090826f08f6 0xaac1dc8b0904ae 0xd9c12b8b0904de 0x2c240508994807b) (w 0x4a42b7803d0626 0x2864c084ee807b 0xb64090c291067d 0xa3441541278016)) (q (w 0x1c643be4195859e 0xa462bb881484af 0x20c43fa895d0e51 0x1e6c3d988151052) (w 0x175431280fa8627 0x15f422f839281f7 0x76426185e486cf 0xe4c24a87708727))) (q (q (w 0xe4e07481d9052e 0x3a43b8808313d9 0x92c47c43d38eee 0x4cc0748bb11742) (w 0x35410b81ef042e 0xf4c18581210b36 0xe4c18543d38726 0xf5626183d28727)) (q (w 0xf543d680e50fe1 0xe4e07483d30726 0x1d8a1e9c51d06e5 0xabc07e83d5827a) (w 0x7bc0f88ba10396 0x2c3a1eec0d5042e 0xf5207ec2af01fa 0x2e84157880b0396)))) (q (q (q (w 0x16c45bd43d5842e 0x202c14a8bf30f2a 0xf5411d40f381e6 0x3f2079c3dd01e6) (w 0x7c410980f301be 0x259c1ee40fd8426 0x3f40798b0e8427 0x2622079c213042e)) (q (w 0x85c5ae8bcb0a4e 0x3f407984bd0986 0x26f45f740fd8426 0x69e0d3885903d2) (w 0x3f61ee80fd02cd 0x2d1406a4213896a 0x24ec14a86028477 0xf5606a845f11be))) (q (q (w 0x237c49d82951795 0x1ffa1eec21301fa 0x2f2a1f0c0d50b52 0x2e841578b51030e) (w 0x20041f0821711be 0x3f610980fd07ba 0x72109c183055d 0x12a42c982e7079a)) (q (w 0x6b445f8a5704ea 0x27dc10e889285cf 0x12dc17781ef05ce 0x3f425a87c50fea) (w 0x1f1210ec1ad07ca 0x53e25a80fd029e 0x53c380821903dd 0x12d4177821d1796)))))) (q (q (q (q (q (w 0x28ca0a7c1ad096e 0x110c1d5421d8036 0xc0f986211452 0x21c3f942e7835a) (w 0x1844400872304e2 0x2e4415185eb04e6 0x2e743a1817104a6 0x12ec24487fb0f8a)) (q (w 0x28a4221800f0836 0x53c07e800b0726 0x7cc0f780ff03ea 0x21c1b840fd835a) (w 0x9d40ed8557073a 0x74c002821d05ce 0x7cc0f780ff09fe 0xb9c05c80b7035a))) (q (q (w 0x2e60d680fd03e6 0x28341198bff1745 0x53e18b859281fb 0x76e16285250479) (w 0x8ce33580870771 0x834108820f01f9 0x7bc1198b9d0196 0x3f40e784ea81fb)) (q (w 0x86404e40fd8466 0x1f445e2872f03de 0x8fc137827504ee 0x8cc05b80fd010e) (w 0x2de2758232813b 0x2e6207ec087047d 0x93c5ce874304ea 0x28cc07f80fd010e)))) (q (q (q (w 0x8cc04e8573016e 0x40421f83c4813b 0x2fbc4a08bd708be 0x106a05bc0d5042e) (w 0x305c49b83691846 0x15b445680b703e6 0x27604e85970466 0x2de36d85750dd1)) (q (w 0x1cba07fc02f0bcd 0x3fa080c71d0aea 0x28c05b88ad010a 0x2dc03e8100816f) (w 0x21c05bc29f115a 0x172c2b9866881ff 0x7be20988148203 0x83605b807b0201))) (q (q (w 0x3fc10cc1ef01fe 0xc6c0c1893c81ff 0x9bc5f082ad057e 0x2dc07e80b701fe) (w 0x3fe28e84fc81fb 0x2a11ec4b705dd 0x83c0d2424f86ce 0x9c614b88a0834b)) (q (w 0x2692139c5770535 0x15cc5c142778a62 0xb9e1ed88ba8537 0xe4a177c2c308a5) (w 0xc0c0924317953e 0xd9e299838e824b 0x287200ac1090029 0x15c404741098006))))) (q (q (q (q (w 0x70607481c0811f 0x98a1b8c5b10781 0x15a412a42638ae6 0xe3e2d588b084ab) (w 0x274a136c27504d9 0x159413b42758b32 0xd9e2d8836684ef 0x98a0e0c5af0381)) (q (w 0x33413642638b56 0x9d622f827484db 0xe4e112821f0009 0x20c4a485730d61) (w 0x1f9c2ba87aa8773 0x89c4bb80488783 0xc22024c23308be 0xb7405f4309897e))) (q (q (w 0xf161b4839f010a 0xda40de814f0611 0x6ee0dd8480829f 0x3544b383d50475) (w 0x2740d688ac81ab 0x8ee13d8378813b 0x2dc2073c20901cd 0x352104c0d5042e)) (q (w 0x139406a430996b2 0xc2413f8ba086f3 0xde406a8209052a 0xa5635b80d48413) (w 0xc240ad804b11fd 0x82406a8217034e 0x3cc260829501be 0x12c5f5852c8097)))) (q (q (q (w 0x130410b8aaf0412 0x12e079829501aa 0x1ecc40a82550e51 0x15ac3d940df9062) (w 0x2d445d040f39062 0xde40c3818d0612 0x1e9a025c04b01aa 0x81414740d58ad2)) (q (w 0xd04373415b8a6a 0xdb40d88504834f 0x29140a287628363 0x28ba104c9571816) (w 0xe2c29742178502 0x1e3429d87b6852b 0x302c0a28a448613 0x5b443e828c8683))) (q (q (w 0x11f428b816c851b 0x36c06a898486f3 0x148c59c40d582ae 0x36c25f89aa8717) (w 0x27bc5838100879b 0xf407e823f09f2 0x4061cc81ef115a 0x168426283cd001d)) (q (w 0xf407e81ad045a 0x13ec56543cd915a 0x218431943d58836 0xf408080fd063a) (w 0xe5218ec8ad047e 0xb241b982d309f2 0x834137831d055a 0x2d5c0f788ad096a))))))) (q (q (q (q (q (q (w 0x3f4080801d07aa 0x28ba080c03d047e 0x1d8c28e82ab044a 0x83448289ef04de) (w 0x3f40d681a9047e 0x1d8a106c8ad007a 0x241415582ad0206 0x83600e820c85a7)) (q (w 0xf3218ec1ef007a 0xc7425f84c3096a 0xdcc4e68990863b 0x17d435282ad0092) (w 0x16742d081f503c6 0x6b41168197047e 0x1874456803d01fa 0x22b413789ab0556))) (q (q (w 0x12fc1064049847e 0x7bc01e82190092 0x12618e81010742 0xf402484b50419) (w 0x21447a404983de 0x47c11382868203 0x264c26741ef839e 0x164c09c8a0e841b)) (q (w 0xfac09cc3030942 0x8cc01e84bd041a 0x12f409c420d9486 0x8cc01e8a4307d6) (w 0x4a41aa83a48273 0x10240af8a770d06 0x2cc424681590976 0x73c09882210896)))) (q (q (q (w 0x165c1ae82070ab6 0x149c10682330b3a 0x249c14341599486 0x76c25181ef023e) (w 0x8cc01e82c909d2 0x5641e481391486 0x11ac07b800082bf 0x31207bc15f08c6)) (q (w 0x83426782d7128a 0xf4251813909d2 0x56408f8a430466 0x47c1ce84ce823f) (w 0x15c43ea411f841a 0x15c43a341398f52 0x89c09c83c90252 0x3dc2b0811f0456))) (q (q (w 0x3de11984b1041a 0x258425883b11811 0x15b208fc46701ee 0x47e08f81398962) (w 0x4e449084b11159 0x1144ea411f823e 0xb24086831f0146 0xe244338bd7021b)) (q (w 0x2e4450c80ed044e 0x12c13d81dd0492 0x1c9c40a88ad023e 0x3dc490851d06b2) (w 0x11b40b581dc81db 0xa1a09cc0cb026a 0x22b409c835901da 0x3b607b811f1242))))) (q (q (q (q (w 0x5662aa80a50959 0x15dc40a872701da 0x14744908359115a 0x14740ac40ed81ee) (w 0x4320acc8ad01ee 0x2f5c0958baf10ce 0x12c1138a5303ba 0x1ecc0ac8287149e)) (q (w 0x47c09c80ed0e3a 0x14744908359115a 0x2ba429f40ed81ee 0x3b445983890706) (w 0x47c49088ad06b2 0x922076c0f70a3a 0x3dc4568211090a 0x3b2086ca5303f6))) (q (q (w 0xbac000412b8a9a 0x57e07b896102b3 0x57c0b5c3b10001 0x4ae095815f81da) (w 0x128c28e810d0295 0x1b5c09583ef115a 0x436076816b01ee 0x1532095c16b01d9)) (q (w 0x294c0fd828502be 0x3dc28e81310256 0x436086858b01da 0x2f5c095c2f11281) (w 0x3b607b80ed021a 0x436389856b0df5 0x3b4273815901ed 0x1f4c1a187c48263)))) (q (q (q (w 0x56631187ac8297 0x4c60b581310ac1 0x57e07684bb0ad9 0x23fa0b5c0a50fb1) (w 0x172426b844b03d2 0x76e07b85970c96 0x48c1d0885911fd 0x5ac157816303b6)) (q (w 0x14841a180f70b2e 0xf441f4856b0e6e 0x3cc08f813109ce 0x47e076815f02b2) (w 0x23fc042802f018d 0x29405187a90db6 0x3cc08f83e90e3a 0x47e09880ed09ce))) (q (q (w 0x1f64086c2290219 0x3cc08f80a5013e 0x15ac27383e90e6e 0x1f4273413181da) (w 0x4c416282c307fa 0x4343d4413181da 0x1c72086c0a5013e 0x4c4273810d00fa)) (q (w 0x3b608f80ed01e6 0x40de83031325 0x15b427380ed01ee 0x3cc525800081e7) (w 0x232a079c0f709ce 0x2086c05500a6 0x128428e8a531326 0x3dc0798a45016e)))))) (q (q (q (q (q (w 0x4ac09c411f81da 0x47c0fd81cf026a 0x291460580b7093a 0x3dc07680f30682) (w 0x21e44c982a8816f 0x24dc20d8a4b0606 0x6f40e18243032e 0x141c0e140ed86d2)) (q (w 0xda407683d10b06 0x248c47585990ad6 0xdb433d8b5a81db 0xf0c20040f3835e) (w 0x47e17e816c81ef 0x1c2095c48f148d 0x294a098c07503a2 0x4641b541398a3a))) (q (q (w 0x57e025821682b3 0x12b43e983670f9d 0x6be0e9837a82d7 0x70e41780ad0ddd) (w 0x7ea0e8c2210e79 0x302c4a08139039e 0x73e20c86208273 0x76e1b183af0731)) (q (w 0x7761b1868d0731 0x28920f0c3f103c1 0x29437e41e98156 0x4ba0f7c6f30e0e) (w 0x77a097c1ef03d2 0x1b1c08041e9959a 0x2912080c7c706d2 0x11343eb86af0942)))) (q (q (q (w 0x124c06d83470be2 0x1f642c0878f0fa6 0x11cc2568569082e 0x280425c87cf0016) (w 0xd400787c90006 0x7401786dd067e 0x641ce80370202 0x12c4249420d8d8e)) (q (w 0x12e43e7800b0692 0xbc01a833f001e 0xed410a420d841a 0xcfc258816b0fae) (w 0x28cc0f881f50742 0x12e41ce820d0f1e 0x1b7408080170032 0x1b1a080c7c7005e))) (q (q (w 0xd0409c416b86d2 0xcb405a836a8273 0x6260c484d6841b 0x161a04ec09d0079) (w 0x51c2ca420f841e 0x1eca0a3c2850132 0x15a438942118522 0x12ec35842158e0a)) (q (w 0x232210bc8f90aea 0x86600585b30b5a 0xf14042808712a5 0x429c807f116e) (w 0x12e445b422b83b2 0x764188422d83b2 0x1f5c03d84cc847f 0xd0c1bc848d15d6))))) (q (q (q (q (w 0x16743ff801d05fa 0x24fc29c807f0002 0x14d411688450456 0x152a124c1d912a2) (w 0x92629a8249006e 0xa1601b867b0d45 0x1cd44d680350aa1 0x18dc4eb82730536)) (q (w 0x9243df887d0c52 0xa143ff82fd12a2 0x8b44228001116e 0x764115893f0a6a) (w 0x1a8a124c53900fe 0x92420785350c42 0xc62143c53900fe 0xd1c0b982f908ee))) (q (q (w 0x130401786ef001e 0x168c2cc8249050e 0x22dc14287ff05fa 0x2114000853900fe) (w 0x8ac49f8535045a 0x12cc59e424983b2 0x9260ec88b70492 0x134420781b10f7d)) (q (w 0x82c31489d714d2 0x1a8c1b6839f0596 0x168c018802f001e 0x22dc14287ff05fa) (w 0x2114000853900fe 0x27ac115893f045a 0x8fc42581d90492 0xd7c09d42878a6a)))) (q (q (q (w 0x117435182bd008e 0x187c333812b006a 0x177431b8683001e 0x25640bb81730cae) (w 0x47c17c80cf0c52 0xa1c377834706f2 0x27ac11f884b091e 0xa143ff82fd0492)) (q (w 0x8ac49f822d108a 0x16742d18599116e 0x764000853b0a6a 0x1b52067c53900fe) (w 0x42ce83d70346 0x27ec2608856823f 0x65429d88271052 0x25643418325098e))) (q (q (w 0xc94263819502da 0x14ec509412b823e 0xbe208fc12b023e 0x2914260848d10ae) (w 0x14ec2cc8831104e 0xefc00e84c7032a 0x4192853900fe 0x2024260885a8257)) (q (w 0x302c246828105f2 0x1b542e38c19148a 0x6542cc83a1076a 0x14e403f801d098e) (w 0x5de0ec8001064a 0x5dc1cc83570275 0x18dc2ce811f0256 0x131c0ca816d0c52)))))))) (q (q (q (q (q (q (q (w 0x40678325077e 0x1c241da8398823f 0x76445b8001013e 0xfa41d883988257) (w 0x4ac413416d86d2 0x3b432341778a76 0x5dc39640ed878e 0x12cc45b853b02da)) (q (w 0x1fc0ec800106d2 0x12d400e416d8a72 0x14e403f800102da 0x2a413a880882db) (w 0xda411b82e70e5a 0xed438484b50fee 0x1fc1d6839b107e 0x41d8816d0a72))) (q (q (w 0x3c08c853b116e 0x12c412f85a3096e 0xf9408e84b303b2 0x8d429c807f0002) (w 0x5b625a81d90966 0x2a440484af0e59 0x12cc0b6882682ef 0x218c321416d8a76)) (q (w 0x1fc000853b0a82 0x5b6259816d0a72 0x48a0d1c3ad0355 0x6f41e883ed01da) (w 0x264c1bb8303107e 0x1fdc1a185990742 0x106c0b682fb0a76 0x8d445b8369023a)))) (q (q (q (w 0x764000853900fe 0x19144ac81ec81db 0x40768a4a823b 0x14ec413853900fe) (w 0xfa4095872c81db 0xec44c98301037a 0xda445b80ed1496 0x14e403f81d90002)) (q (w 0xa2076c53b104e 0x1cb41e383db1712 0xa611a859d0b32 0x1ad40d5c8e501dd) (w 0x16643e7825b0b06 0x8dc1eb853b0b3a 0x2962115c1d901da 0xaac5f28229027e))) (q (q (w 0x8aa116c2ad067a 0xcf4193422b8a0e 0x68c2a0822b045a 0x3b400e8139107e) (w 0x147c29d88270002 0x76445b853900fe 0x4aa115c0011652 0x8ac396802906ae)) (q (w 0x20fc11b88270a0e 0x4076801d0272 0x76445b853900fe 0x8a449240298a76) (w 0x27c05287090f9e 0x22dc000853b0e5a 0xdb4116422b83b2 0x294c5f2839904fa))))) (q (q (q (q (w 0x190a0d1c1a310b2 0x2b42a086e7005e 0xa411581a30f9e 0x4076801d104e) (w 0x76445b853900fe 0x27c0bb40298a76 0xed4384853b104e 0x3b60ec8001116e)) (q (w 0xb6c32140298052 0x1fc0008541073a 0x3b429d80290a72 0xb60168a308053) (w 0x1fe24a80e50001 0x1fc45781eb0001 0x7ac3bc407f867e 0x1fe03f8121012a))) (q (q (w 0x169204aca9b0615 0x3b603f80e58096 0xd6c0004121897a 0x68e157807e82ef) (w 0x58c0c083170db5 0x1ee4076807f0346 0x1eea090c0e90242 0x1fc07681210426)) (q (w 0x1254076c17701d2 0x1fd2090c07f0096 0x98207bc82901ee 0x54c05a820d053a) (w 0x2d6158891902a2 0x94c0fa820d03cd 0x2d40b182ad055e 0xcaa05ac2b10bfe)))) (q (q (q (w 0x12c4385417784ca 0x47608e81228347 0x79e01780790de9 0x5960b281690695) (w 0x29c14c81e703dd 0x5a649b8128814f 0x16dc388845f0e19 0x21437a41eb8b66)) (q (w 0x1c1c03e85c7005e 0x16b40f5871283df 0x83601786f483d7 0x5b417f82fd0345) (w 0x7320d1c04b0df2 0xb64625862f0742 0x73425c812a839b 0xd0c07382fd0e16))) (q (q (w 0x1bdc38081a30e1a 0x2c44018803300aa 0xf6410680830df6 0x12c5df86f90de6) (w 0x1c1c05386fd03d6 0x1e62073c1ef0e0a 0x1c1a095c7a10b6e 0x16dc4c741a383d6)) (q (w 0xca407d845f13c6 0x20a42db821881f7 0x1ecc2d68c30839b 0x4640a4800b01f6) (w 0x16b43b640fb839a 0x2f7c0e881eb97aa 0x8360058b1508be 0xab43a181030955)))))) (q (q (q (q (q (w 0x8345a2826f0556 0x2302109c00b162a 0x9bc17182ad07a6 0x3ec109816712ce) (w 0x3ee087800b0096 0x84e41385ad107d 0x2c135826903d5 0x68e0d1800a8433)) (q (w 0x12c3cc85ad0f4d 0x7243b1422b8016 0x2c0c681870556 0x6d2116c167031b) (w 0xafc46042379342 0xf4c005804b05c6 0x12c4b383d3046e 0x8b40c681490016))) (q (q (w 0x8b6156800a831b 0x12d4127418d831a 0x1ecc2d987be846f 0x84e2598212847f) (w 0x93e3d985ad0f81 0x3fc20d80d71721 0x5ec0da80570a3a 0x259c0b3826f04fe)) (q (w 0x15e0e5800b0096 0x2c025826f1699 0x2c0258b4c81af 0x15c06b8b45041a) (w 0x2f7c5a24057831a 0x2a744db40d78016 0x181448388e104e2 0x165c0d082410c0e)))) (q (q (q (w 0x2f4a0c6c0db0016 0x36c2cb81df0b36 0x35c10c824f036b 0x84c07d822b04a6) (w 0x2c4d08b448397 0x21b40f541df8396 0x77c0e5800b01ae 0x72e55a812881af)) (q (w 0x180a0efc5050251 0x7ae005827f04f6 0x25aa026c04d0015 0x25cc005804b036a) (w 0x9bc11f82530966 0x35c22f80fb009a 0x24dc000404d8016 0x11fa0dac2fd0cb2))) (q (q (w 0x36c20881550ce2 0x4a20aac59b0b2e 0x36c0aa81bb036a 0x166c2cb841b12e6) (w 0x73411b805701f6 0x2c22f804b12d6 0x8fa0aac4b301ae 0x163c283886907be)) (q (w 0x52425989730822 0x12c4b581cd00ae 0x127c09480fb02c6 0x55424681870c06) (w 0x2c22f804d03d6 0x7ac156415581ae 0x1340aa800b08be 0xafc5f0404d81ae))))) (q (q (q (q (w 0x1eec2db87b281af 0x5540d0824682ab 0x259c09583d30252 0x23ac026804b0b2e) (w 0x166c0b181510bd2 0x15c11680d701f6 0x4a206bc00b0292 0x35c0b3414987a6)) (q (w 0x1340b340d7809a 0x241c50f8150830f 0x3745eb41518c0e 0x16dc5ea40dd92ae) (w 0x54412041b58f2a 0x89c06e81290342 0x165c0958155036a 0x15c07d804b0b36))) (q (q (w 0x9fc1378253009a 0x2c06b818704f6 0x6d2026c04d12ce 0x2c43d82ad04fe) (w 0x16dc41c405782ce 0x12c402640d7904e 0x3ee11081b481bb 0x164417884a113fd)) (q (w 0x9ec293855d0b1e 0x15a0a8c00b0442 0x3ea0c3c0dd019a 0xabc07dc00b044e) (w 0x61e00580dd030e 0x6d20ddc01d1489 0x7361038561020e 0x128c25080fb1326)))) (q (q (q (w 0x7ae06e8167009a 0x73607d81cd02cd 0x7e430284210141 0x44408b806500c6) (w 0x6344aa86a70486 0x94c13781550342 0x36c0b385990b2e 0x2c02580dd0256)) (q (w 0x41c2ae85070556 0xed40da81a301e2 0x59c07d81cd02a2 0x28600580dd009a) (w 0x4dc2c98315141d 0x6ec09480a104fe 0x12e406b818703d6 0x1340b3800b0976))) (q (q (w 0x264c15040a181ba 0x494216841c81af 0x6d406b82c30942 0x2c13f827b01f6) (w 0x13425c80dd02ce 0xf2c1cc40d78142 0xec40e68137141e 0x7ac2c986d71242)) (q (w 0x59c05080d7045a 0x136000804d01ba 0x13602680dd12cd 0x1340078b3312cd) (w 0x3a050c00b0b36 0x2c2cd804d123a 0x35c07d82aa81af 0x28600580a108be))))))) (q (q (q (q (q (q (w 0x3c0c1817f0369 0x9ec13f859b009a 0x259a06bc00b0142 0x166c026800f096e) (w 0x117c06b805681bb 0x2c050827b01ba 0x13400784b702ce 0x5d43eb400b8b36)) (q (w 0x15e0fb8128809b 0x1f02050c0a70df9 0x35e0748a9301da 0x62206ec00b0ba1) (w 0x4f459140ed8016 0x27c3cc40f1827e 0x41e38d80fb8df2 0x1e9c3cc83e30d85))) (q (q (w 0x4963c987a10e36 0x4a2095c3690251 0x148c09441378352 0x55627f812882a3) (w 0x4a20b3c5010251 0x106409441758a06 0x62600582a2830f 0xdd20c6c4e3036d)) (q (w 0x147409441a389c6 0x6d6005854e8353 0x4a20dbc3630251 0x13e409441cd86da) (w 0x7de005858483d7 0x48a0fcc00b09a5 0x6b409441238016 0x81e271894c835b)))) (q (q (q (w 0x4a2106c00b04c1 0x2d2409442139466 0x89e5ab81288433 0xa3a115c00b04cd) (w 0x2c158422d8016 0x8fe00582cc846f 0xb62120c00b05a1 0x2c17042438016)) (q (w 0x93e0058716848f 0x46a12fcabb0251 0x2c17a411b8016 0x99e1bb812884c3) (w 0x4a20cec19d0251 0x138c32d426992a6 0x9d62718a9884d7 0xc32142c00b0609))) (q (q (w 0x255c094428f8016 0xa662718b268523 0x4a214dc9f70251 0x1b5c09442a19736) (w 0xaa6005832c8547 0xcba158c4e3141d 0x2c27842bd8016 0xb160058348857f)) (q (w 0x582166c00b06f9 0x138c294416189c6 0xb662718a4285a3 0x4a216dc00b0745) (w 0xeac09442e185d2 0xb9e271868485c7 0x4a2174c4e30701 0x138c04042eb8c42))))) (q (q (q (q (w 0x7600e81288103 0x4a20dec1bd0251 0x2c12e42f18d52 0xbd62a0812884bb) (w 0x956094800b04a9 0x25a17cc00b0be1 0x138c460409789c6 0x3fe07f812885f7)) (q (w 0x9b2122c00b0489 0x2c11c426d89c6 0x8f611e81288473 0x4a205cc0b90251) (w 0x138c23a414f829e 0xf6271803c85ff 0x4a2119c4e30465 0x4a206fc00b01be))) (q (q (w 0x434094421d843a 0x7ee0fd8128821b 0x4a211dc23b0251 0x82409443018716) (w 0x71600581c48413 0xf220adc00b02b5 0x3cc094430389c6 0x6c60d8812881e7)) (q (w 0x5620f0c1e10251 0x73c09441598016 0x3de00580f6839f 0x4a20f4c00b03d1) (w 0x4e409441018202 0x7760ee81288273 0x4a2182ca4b0251 0x2c05a41db83b6)))) (q (q (q (w 0x5ae0b58128816b 0x4a2005c00b0239 0x46c06f411d8376 0x18dc47587b30116) (w 0x15a409082411246 0x90a045c831102a 0x37e09083db11a2 0x9bc025831b05f5)) (q (w 0x9bc599893c8253 0x14e406f88d70252 0x252402586cd07fe 0x1d3425e86b10772) (w 0x37e04180350986 0x235c28383db04c5 0x2ec05e8be102aa 0x1d3406f84b70d56))) (q (q (w 0x252405f86b10986 0xd425e808307fe 0x18dc067824081bf 0xd5c145813b0352) (w 0x5543668a3b04a2 0x1ec06f894703be 0x25243a682fd0772 0x2fc26184bd0d62)) (q (w 0x30c06380bd0176 0x4a60418035018a 0x4a404384c305d1 0x4a626080350106) (w 0x1baa0ddc9cb048d 0x2ac05342518152 0xa2e01788f684c7 0x2352186c1a10389)))))) (q (q (q (q (q (w 0x1b64188c079005e 0xc563cc854d0152 0xc5403e809f0e35 0xc561d987990df2) (w 0x1e9418bc3b506c1 0x1e343cc82650656 0x1f404387a70e36 0x1e7a18cc3d11242)) (q (w 0x18f43d084010962 0x1e9404082610d86 0xf443c98799062e 0xc6401e87970742) (w 0xb9c1c342618e36 0xe64185831904c2 0x9d41cc831504ea 0xf8c0bb42618002))) (q (q (w 0xc5604288d482ef 0x1c6a18bc6d9005e 0x2a404f86d90622 0xc6e37c87990633) (w 0xabc155827b16c9 0x1e6218ecbf30c72 0x28c3cc431f814a 0xc74196c6d9064f)) (q (w 0xcbe18d831f0f1e 0x1e741d982c1070d 0x1e841a683710002 0x2d2c3d2893b02c6) (w 0x1ec1148639055a 0x2b43c78a830502 0xd641f7831b0616 0xcfe197871b0f32)))) (q (q (q (w 0xd640008023004d 0xcbc38d833f0db2 0xc743c740238636 0x9e188871b063e) (w 0x74c2c84107820e 0xa0454182ad16ca 0x1e3c055879883a7 0x9c37c802303a6)) (q (w 0x241431c4027820e 0x2a43cc41078df2 0x9c36c8023020e 0x2b43cc40239506) (w 0x1b6401181078f1e 0xc9c38d4023804e 0x8e01386d90046 0x16fc3c6811b04a9))) (q (q (w 0x1b6431c82ab14fe 0x1e6404f86f90146 0x90c31e822b0d6a 0x1e9c2b482370b9a) (w 0x9ca013c30b0046 0x5143c6832305ee 0x9c0158c0115c6 0x1b6418582430c7a)) (q (w 0x1e9c2b487990146 0xe6445a411b8046 0xe5c47f89af00da 0x8c06681851802) (w 0x28c36c809f0df2 0x18e44ce41d38e36 0x20c02a804f03a6 0x27c37c802f11aa))))) (q (q (q (q (w 0x1c6c3cc80a30db2 0xbc18a87970236 0x1c6c3cc80a30db2 0xc4345876e8237) (w 0xab445b849b0972 0xf8c02089af055e 0x28c36c80230f4e 0x10638d809f0df2)) (q (w 0x1e9424d817704a9 0xc2c4d782af055a 0xc543cb80230f4e 0x1be405186d9005e) (w 0xaaa0bbc799013e 0x10c31c807703aa 0xe840bb818516ca 0xd3c0068041024a))) (q (q (w 0xc543cb85690236 0x28c37c86d9005e 0xc2c1638799013e 0x3638d80230f4e) (w 0x1c6a020c6450245 0x614013404382ee 0xc543cb871b0086 0xfc3504027805e)) (q (w 0x1e3434584b9116e 0x18e43b782ab0b7e 0x6440c2818b0302 0xbd404440438046) (w 0x20445a85bf10f2 0x10c4d78739055a 0x1e6418a83e3004e 0x1c6c01187a7005e)))) (q (q (q (w 0xcb438d80fb001a 0x28c18b400d8e36 0x34011879907f2 0x1b4022400d8e36) (w 0x340eb4027855e 0x10e188800d8e36 0xaac3bf896f0e71 0x63c31c4077801a)) (q (w 0x1b64083800d00ee 0x41c36c40778086 0xdc1c340818086 0xeea08dc00d01f7) (w 0xe441148261003a 0x444b6806f00e2 0x1e408d88d500fa 0x3401180770102))) (q (q (w 0x1e74160800080ef 0x1e943d0819506e2 0x8a4035816316c6 0x10c18582ab055a) (w 0x23402c88d500b6 0x8c3d3845900ee 0x10c36c8107001a 0x1382006c00d01f6)) (q (w 0xc6437c4043891a 0x48a006c799001a 0x70c3eb40598672 0x84405689d480ef) (w 0x12d400e4081895a 0x1e401788f481f7 0x46e1f98ba6820f 0xfbc1f880790346))))))))) (q (q (q (q (q (q (q (q (w 0x1e414541258002 0x606092812e82ef 0x15340c5c02f08a1 0x312a0c7c09f024a) (w 0x2d41298069158e 0x68401882570552 0x20c38e803301d2 0x27c390872b0a72)) (q (w 0x12c011802f0d02 0x63c490803d013e 0x63e0c0812507a2 0x24ca0e1c02f134d) (w 0x3a407b81d38972 0x23dc01980551412 0x70c40a803d005e 0x14e41e8818f0002))) (q (q (w 0x3de0c0804b0046 0x49407b80e70001 0x1c1c04d872881ef 0x49407b85c70dca) (w 0x4963638a0881ef 0x1d64168830d1051 0x894114821f17aa 0x6062b885390af2)) (q (w 0x9ec5ea897112dd 0x60415582af04fe 0x3dc0008275024a 0x24d2092c04b0046) (w 0xaac129826f059a 0x19c092804b0046 0x6840e28be68303 0x9b41948233126a)))) (q (q (q (w 0x87c5f1891d05a2 0x4940c082250452 0x19c02580230a72 0x15e42f9402381ee) (w 0x6061758268824b 0x261c23283d710bd 0xd41bf88f6831f 0x22e045872883af)) (q (w 0x3b212ac3390081 0x4d4608844b0686 0x288c15581630322 0x28c37840ed8442) (w 0x8864c0823e826b 0x23d212bc73f11e9 0x98600488f7015a 0x62200fc01f00dd))) (q (q (w 0x23e20c4c2370c2a 0x10ac06e4269810a 0x9b430a823684db 0x2e1a1800a84db) (w 0x12fc014c0290611 0xaa60d1801c8517 0xaac1f281c90395 0x72e25989e88393)) (q (w 0x60c0078119057a 0x3a414f882902c6 0x1ecc025879902da 0x3c02581ca8307) (w 0x3c414899901d2 0x5b407482371232 0x1ecc25b804b0f32 0x2145ec41cb853e))))) (q (q (q (q (w 0xd4018828d11ee 0x20a414f82430c5e 0xe43fa87b301d2 0xe606f81cb1056) (w 0xe402584c105e5 0xca408c82388073 0x11cc1e082b9056a 0x1bfa06fc7ab01d2)) (q (w 0x270a146c7e10156 0xaf615b82b90ae2 0x45615b82b50229 0x198c31782b50415) (w 0xae43ba80db086e 0x12cc3f2853b0566 0xb0425a87da8583 0xacc30542c1896e))) (q (q (w 0x7f40c442d18572 0x163c34e82530bae 0x1d243f1853d037e 0xa3c28381710576) (w 0x8fc4c084f30336 0xae414b82c10fd2 0x66e3f782b70a72 0x1fb41008bab0311)) (q (w 0x94c1d341898336 0x24642ff80dd04e2 0x36c32686650c2a 0x5c414b82b90566) (w 0x66e10082c10fd2 0x36c16881b90cc9 0x5c414b84b90fca 0xb043f487750f86)))) (q (q (q (w 0x6a451a81e28373 0x11e43f7819703f2 0x91c1388a6901fa 0x24642ff89d70d06) (w 0x1974435888d0fda 0x36c168819b0cca 0x5c414b82b9056a 0x66e3f382c10fd2)) (q (w 0x1f9c2b980870fbd 0x7e642e87e0837f 0x6fc0fec2470c5a 0x66c3f284bf0fb6) (w 0x1fa414b82b50566 0x12340c4419b8582 0x13cc23e8a69032e 0x43c08989811396))) (q (q (w 0x8cc11c823f048e 0xad40dc87e70336 0x5c414b82b70572 0xb043f487750f86) (w 0xad415981f88227 0xfac13382f082e3 0x12342c6811d04be 0x5c431489d708fa)) (q (w 0x1f6c15c82b50352 0x62631781f8823b 0x4743f78a690cee 0x12fc25c87db0fce) (w 0x14d43f287ed0fba 0x44c2ce853b0a72 0x1fa415c82b50566 0x14ec16841138582)))))) (q (q (q (q (q (w 0x29a43f384b90fca 0x18a431589d70cbe 0xb043f482b9056a 0x29a42b381ba8337) (w 0x12ec3f287e70a76 0xa5c15c82b5097e 0x1f6a0dcc2c10fd2 0xacc0cd81b903f2)) (q (w 0x6e616087e9056a 0x6ee15a82b303f9 0xf441d0800b0fc1 0x53c1f383eb05e2) (w 0x1f9425c82330092 0xad415981bb05a2 0x5c4315865f052e 0x1f9a005c2c10fd2))) (q (q (w 0x1f943f684b9023a 0x167429d85390a6a 0xb043f483250016 0x22241d083048017) (w 0xa8407f85070fda 0x223412380490256 0x14ec06d82d1050a 0x12ec3f2841b0fce)) (q (w 0x9bc00587db097e 0xacc0dc87ef0002 0xb043f482970572 0x91c316820a8017) (w 0x1dd4005811281ff 0x1fbc0cd81f88017 0xacc25c87e7023a 0x14d43f68325056a)))) (q (q (q (w 0x2c2ce80290a72 0x7643ba82c10fd2 0x1f7c2bb80fe8227 0x198a07fc2b50566) (w 0x1f94168811d8312 0xacc07f8181030e 0x1dd414b81d9056a 0x1f9c3d582c10fd2)) (q (w 0x3fe005811301be 0x3fc15e85710441 0x1eac3ba82970226 0x1f6a07fc7dd0016) (w 0x1f9c07f81138976 0x764145800b01be 0x2e07f87db0016 0x12f41db40df8986))) (q (q (w 0x272c21881ed0992 0x8fc123865f0c5a 0x2c15c82b50566 0x1f9407480df0fb6) (w 0x1932074c2c10fd2 0x2dc3f680ff823a 0xad415987ab01d2 0xb043f487e50572)) (q (w 0x2a06fc0df0fb6 0x1c8206fc0df0252 0x37c3ee40e9814a 0x1f9206fc00b0982) (w 0x2c06f853b0982 0xe7c00c842e8017 0x1f7400587910256 0xad410d812681bf))))) (q (q (q (q (w 0x37c3ef804b056e 0x2c3c884b70eea 0x4e43208992823b 0x14cc3f680fb0352) (w 0x12cc3f280df023a 0x6741ce40fb8fba 0x1eac0d682e3043a 0xf943f387db06a6)) (q (w 0x12dc3ba84b1096a 0x2c3c882b70572 0x1f7c1eb87dd0966 0x14cc120411d81be) (w 0x4743f641398fca 0x48408a86370272 0x37c3ef80fb0fde 0x27207dc7e10966))) (q (q (w 0x37c00587910962 0xb94146409d81f6 0x1e440d6804b0f86 0x110c10940fb8016) (w 0x4540d8860c822b 0x2c3c8821301d6 0x3ac07f87e481d7 0x1fb415c82b50566)) (q (w 0x1f7404e87e901f6 0x27600587910172 0x1f7408980f30c19 0x1f6c0058791006e) (w 0xadc2bb813a8173 0x2e410586290c6e 0x37c3ef82b50566 0xe7204ec09d0f56)))) (q (q (q (w 0x18344fe801b05fe 0x1f403d807904d6 0x1f740058791013a 0x1e4402587c301d2) (w 0xf2005c7e10016 0x24a00dc2d9010e 0x89c164409d8ae2 0x2ea05cc4a1090e)) (q (w 0x21e41778399039a 0x12240d840df8586 0xbc12840e9807a 0xf406f870d1056) (w 0x164a06fc0e90176 0x18d405c801d049a 0x2e625d80df007a 0x37e03c802f0d45))) (q (q (w 0x4d439b40e98dde 0x1cdc04f883081d7 0x3cc03d84e681e7 0x14c16e80bc81e7) (w 0x12407e812b073e 0x7340ee821881f7 0x254404540fd830e 0x3fe09480e48117)) (q (w 0xabc13d817f1519 0x44e5ae804b0556 0x39407f804b1529 0xd6c08980d681cb) (w 0x1254072804b012a 0x1fe03f80010096 0x1f4c04ac07b0299 0x21c05c863517c2))))))) (q (q (q (q (q (q (w 0x35e25d861c8173 0x92c04a82d30fa5 0x2e409b801d0c6a 0x25601e861d01ae) (w 0x1f4a05ccc111055 0x58c02240d7829a 0x87c3ca40458672 0xed417a40e5844a)) (q (w 0x146207fc0cf0a72 0x44e03c882b0096 0x1e404288a71055 0x28c01986ea822b) (w 0x47603c882b0e62 0x90c165862f0161 0x207402b839f039e 0x1fec042854900aa))) (q (q (w 0x50407240b180fe 0x210415582ad0562 0x43c139840105ee 0xb34122863d04a6) (w 0x3fc058807f0486 0x15243dd881d101a 0x1cc404280030d56 0x45408987a100f2)) (q (w 0x35c08e87fb1056 0x1e405c40b180f2 0x2542a440b18162 0x2e61f988e6812b) (w 0x78a06bc07f02a5 0x1fc53040e580fe 0x44e03f8222821f 0x8aa08ac07f0419)))) (q (q (q (w 0x1fc116411d80fe 0x4ae03f86c28243 0x8fa09ac07f046d 0x1fc121413780fe) (w 0x53603f824e8273 0x16f20a7c00b0b81 0x1fc00741538016 0x5c603f89e0801f)) (q (w 0xd420bfc07f0655 0x1fc16d418780fe 0x66e03f8c4a8313 0xbe20cec07f04b9) (w 0x1fc0ad41a980fe 0x2c03f80b482b7 0x2d603f80dc8017 0x3b206ec07f04d9))) (q (q (w 0x764014407f80fe 0x3b61548ace8053 0x289a0d6c04b145d 0x33407841b18096) (w 0x3c629c830c819b 0x235a0dcc04b0d75 0x17402882c905ae 0x3ae075883080a3)) (q (w 0xa8c0a484a303f5 0x40c140889108be 0x4ac42541039506 0x208442985690932) (w 0x2a4102836f0526 0x42c02141bb83ea 0x288c129823103ee 0x170a021c2af055a))))) (q (q (q (q (w 0x644021410b82a6 0x48c19c83450da2 0x4e408e88db0d6a 0x1c4429a812b0e1a) (w 0xf5c10a80a1001a 0x146a021c7130e0a 0x57a050c27d04f2 0xf9414d41538602)) (q (w 0x12c03c827902f6 0x171c0c881b882f7 0x5ec0e481ac8323 0x36c072417b8322) (w 0x2afc39681970376 0x1ec11e829b1826 0x12cc094841b001e 0x17fc04f84b102f6))) (q (q (w 0x12c00680cf026a 0x2afc3cd819a82f7 0x1d3409586548323 0x1e409182cf005e) (w 0x235c1eb8754832f 0x66e03c8465005e 0x66c0cb83a901d1 0x27c054817b0322)) (q (w 0x34067811d0c8a 0xbc34040e98096 0x5ee042807d0b8e 0x3cc2738569079d) (w 0x3a604f817b01d2 0x1a040e682e11229 0x3a404f85c7005e 0x59c03e80ec81e7)))) (q (q (q (w 0x6c40f08151035e 0x2a0c03d828102be 0x3a607480f300f2 0x3dc54181af02bd) (w 0xa641d4815a81e7 0x14240ad41518dde 0xbc06f88d70752 0x1e4079801b02a2)) (q (w 0x3a4054804b001a 0x4b408b810a81bf 0xc400782cd048a 0x26dc032806301ea) (w 0x3dc4f7871d03ca 0x1cdc2ff85070a1a 0x44c09a81210312 0x1cd40c58205007a))) (q (q (w 0x171c55f87150e56 0x33c04f80e901be 0x171a01ec04b001a 0x22031c03d0066) (w 0x1e40198065806e 0xf601e80630152 0x684166829d0229 0x1e403240638a72)) (q (w 0x19605480330b8e 0x1c7457181d10da5 0x1ec52740df981e 0x27c06f88910eba) (w 0x1ac206fc03d181e 0x23941c740e98972 0x66c35883430802 0x7ec25c879511ae)))))) (q (q (q (q (q (w 0x8d429c802902da 0x3ce03c87551122 0x94c0348ac7032d 0xd5c0ef82cd00c6) (w 0x1914025800d033a 0x58c0b84063823a 0x117c1408795055a 0x3cc03184070336)) (q (w 0x2f2c5c8807d0eaa 0x224403c875d0ec6 0x194054804b001a 0x8d405b8c0f005e) (w 0xe5a031c03d01be 0x2c00a806900b2 0xabc3cd8031001e 0x1d3c600818517e6))) (q (q (w 0x3408e807f0c8a 0x2dc607802f0096 0x304c01e80df046a 0x27c0c5872b00ca) (w 0x1e6c36a400b80c6 0x1a0417a83a1021a 0x12e4398872f05fa 0x2c29c802902da)) (q (w 0x18c609818b0e4e 0x3401780df046a 0x19401e809f0096 0x47c25986ea8017) (w 0x12e437186e905fa 0x5602581a700fa 0x16661d8bdf0a35 0xab406681b7156d)))) (q (q (q (w 0x18e44880a10a36 0x40c2328a5f0255 0x18c19e887b0742 0x16437586df003a) (w 0xb9c2fc40599122 0x5403c805900c7 0x2c2e380650dbe 0x12c00680a9007a)) (q (w 0x2e00585c700fa 0x171a00ac3570339 0x7bc031403d81ce 0x2c01e81e700f2) (w 0x18e43185f880b3 0x2c01e81e700f2 0x1a601b85f880cb 0x306409181ab0c89))) (q (q (w 0x24405c8705042a 0x1b1c58083570556 0x264c02f802d0bf2 0x224403283a1075a) (w 0xd140f78059003a 0x1b4403c80690e02 0x17e005803d03ce 0x54c02183a100c5)) (q (w 0x1a4380801d00be 0xf403c81e700b2 0x2e025800b03de 0xf603c803711ed) (w 0x60c0a4801d02a5 0xb1441384b905ce 0xf414082ad02c6 0x10e01a800f0422))))) (q (q (q (q (w 0x20a40e580d31055 0x12c441540598f66 0x12e441382c510ae 0x3c021883100b2) (w 0x1f410888f7006a 0x1e4025800d00f6 0xf43fa81770dca 0xbc4f3403d8016)) (q (w 0xe625e80388087 0x12e4189810d05c1 0x20a202cc05500ae 0x3c02c80f103a6) (w 0x23dc019803100aa 0x70c02187b30422 0x1ca404d86e5005e 0x1c1c025800d007a))) (q (q (w 0x141c0aa400b8016 0x1661ab81de807b 0x1202fc4070241 0xa9a00fc393003e) (w 0x18e112806f020a 0xa7c3d981c70269 0x7341cf40659052 0x2601b83370012)) (q (w 0x1a601d816b0039 0x23dc05183f30d01 0x241cf8a4d039a 0x1fe0058037066e) (w 0x1a40438a290301 0x1fe025807f003a 0xe40ae833b17c5 0x2a0c030403981f2)))) (q (q (q (w 0x246001801f0726 0x190c32a81730589 0x106c0de82eb0092 0x12ec25f83350012) (w 0x3c048803b096a 0x1fc482823b0072 0x2c025800d03b6 0xb1457a82cc8013)) (q (w 0x2f8432188f9042e 0x12c05d818d097e 0x8944b74039801e 0x1fe02780070e72) (w 0xe3201cc0370071 0xec1c980051506 0x165201cc07f0072 0xfc1568161173e))) (q (q (w 0xe4064827f1276 0x9d408d80228073 0x1cec025800d0072 0x28b2004c0090016) (w 0x234c4d340238502 0xd403f80230112 0x1cec0048129123a 0xb1432140098016)) (q (w 0x1ac415684b902c6 0x15c416681c504a6 0x6d2011c5390342 0x67435281f5080e) (w 0x2dec5ea811d1506 0x2241ab85070492 0xa4406184231732 0x8c0b481df02aa)))))))) (q (q (q (q (q (q (w 0x1fc05f88f90366 0xbc0928bf3001e 0x3439d80090062 0x672004c00b0096) (w 0xfa011c0bf00b2 0x33c32180398966 0x15a41eb80230a76 0x30c47b81691732)) (q (w 0x1fc05f88d7017a 0xc4a01fc031005e 0x4741d0802704aa 0x15c07e84e70f36) (w 0x26bc04280ff05ea 0x2b8c0a1875d018a 0xbc01f8c01030a 0xfe018800f0066))) (q (q (w 0x1e6c0ce81231029 0x654587806b005a 0x47432280c90742 0x30ec58a808880b3) (w 0x15a44be81a88123 0x12e4075815701aa 0x12404a802d02e6 0x2c3c02c806b14be)) (q (w 0x12c0648091032a 0x64526816b0006 0x3c01b803f00d2 0x33c3638357006a) (w 0xaaa016c863076a 0x7c1c98061011a 0x7e0ed8003005a 0xb6155808d0a29)))) (q (q (q (w 0x230c47e801502e9 0x15a41eb802d0452 0x23dc0b48b9917c6 0x2fc46b80bd0186) (w 0x7c01f81db00fe 0x12c006800b0012 0xed414a8166802b 0x3140e6805305ea)) (q (w 0x12c006801f002a 0x9200ac00b0012 0x1cc03783b30022 0x32c51182ab03aa) (w 0x5400fc00b043e 0x13c1448062802b 0x324061808300f2 0x190c01c854a804b))) (q (q (w 0x3c1ed82c502fe 0x1a0414481291292 0xe646b82530036 0xe4016808d1335) (w 0x4f403f8163004a 0xc8a012c2ab055e 0x102016c3330662 0x9c19c808b023a)) (q (w 0xe843cd804b0076 0x50c01689150982 0x6c29c82a5028a 0x89400380830452) (w 0x3400a801f004a 0xb241cf83990096 0x1541fc8a0512ea 0x214004800b00f2))))) (q (q (q (q (w 0x5f4016803a804f 0xab46008141027e 0xe7c16483f9004e 0x1c02a8975140a) (w 0x94112808500f2 0x340048015003e 0x222003c00b0096 0x23da013c0bb05f6)) (q (w 0x684132808f07c6 0x1a04013808704d2 0x3bc58f8276804f 0xe61d08112805b) (w 0xf5c01683570732 0x1d5447c81a111ee 0x6c013807d00f6 0x8a435188d703ea))) (q (q (w 0x2400a801f004a 0x2c003804b001a 0x1d540c388f68037 0x1f44c540278a12) (w 0x6c1298027010e 0x1c46b86a3018a 0x2400580250452 0x12c00680150a72)) (q (w 0xe44314007803e 0x994166401b83ea 0x23fc00d87bf0e6a 0x1cdc03e82e68037) (w 0x5437888310146 0x96003802f0012 0x1f447f82290035 0x1c01282e7010e)))) (q (q (q (w 0x2c0048015003e 0x1b9a003c04b001a 0x48c16783450966 0x3bc29988e50c8a) (w 0xd5c4c3818f033a 0x20ac06e87988013 0x209c2588533058a 0x5bc0ff88290972)) (q (w 0x1ecc37287cb04b6 0xed403b88650012 0x20f443186c70742 0x20401a800f006e) (w 0xbc033807b00fa 0x284c0324009800e 0x2e0068951058a 0x1ac00281eb028d))) (q (q (w 0x2c0f880e103e6 0x1a443186c7076a 0x1b940b78067002e 0xb9c00387cb001e) (w 0xef2005c0070102 0x12e40c940158202 0xbf400a80ad113e 0xb9c36383570276)) (q (w 0x49c31e898701ae 0x1c41e81351232 0x5410081208037 0x19041d083570a0e) (w 0x1a44318a4d0d8e 0x3c093863d0032 0x33c00d849305ce 0x1c040800f00ee)))))) (q (q (q (q (q (w 0xed44314015801a 0x6dc07681468033 0x218c035800503d6 0x3840f986c7012e) (w 0x24005801503e2 0x1c033807d00f6 0x5c01780350006 0x1652001c019006e)) (q (w 0x1bc00980990642 0x16c107828306b2 0xecc43c80670012 0x1c00180cb0262) (w 0x3ea001c011005e 0xbc0bc40058972 0x269a001c003000e 0x1c042807d04ae))) (q (q (w 0x16040a540098006 0xb2c06c819f0d72 0x10a4060839f029e 0x13415f89330406) (w 0x1c00183a1076a 0x4e4317811d0d4a 0x4dc4c081350bfe 0x2cc0888117001e)) (q (w 0x3fc12281a101e2 0x240448055008e 0x11406b400b801e 0x4d43178919033e) (w 0x29439a40118272 0xac0088531040e 0x38c03682cb1726 0x4cc084839f01a2)))) (q (q (q (w 0x2c00681a5142a 0x17b4018800f0126 0xcc1cc8879076a 0x19c004808900aa) (w 0x77a005c007025e 0x19a2008ca15088a 0x4e4317820b05fa 0xb2c008800d01fe)) (q (w 0x2c02b81cf073e 0x4bc03380330bda 0x172c044805500a6 0x562005c009000e) (w 0x73c008882912a2 0x1540298057073e 0x20a425880b08023 0x14c4006815901ba))) (q (q (w 0xed44178011059a 0x1ca412c80330732 0x22402a800b0f96 0xc400780930012) (w 0x2e003812f00ce 0x3c40ed401182ee 0x75c35880a7001e 0x41c03c88fb0156)) (q (w 0x314c0068003000e 0x29d2009c0110016 0x47422586550d06 0x1234174855b0966) (w 0x2ec063848b045e 0x841b28385017e 0x1cc00785390732 0x76c1d7805d00e2))))) (w 0x3400180070062 0x56163830718a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,214),(1,1761415),(2,127008022421618),(3,1761473),(4,1794263),(5,118209983512698),(6,1490998),(7,1425454),(8,968376184197824608),(9,8634044617526426607738),(10,39050494473854099624075457738895736929),(14,995415378846400626),(17,440750784722288227616501235803),(20,126456320417847),(30,124256760275058),(33,12550545504),(36,128657491943547),(40,5111699598115477812909324188688508),(43,1035946125620830322),(47,36876702141800561754480696),(51,12886179984),(78,864793393506508915),(87,9798991907),(90,11806425149670160793647),(94,12013682822),(95,15234908294),(97,11342594182),(98,11611029638),(99,12147900550),(114,11437512781245968695334),(116,127003392000106),(120,4501523526770110160943),(131,105563653546048),(135,4612217496515839148106),(142,27716960374),(154,28992028790),(166,4353913537139225280591),(178,2271899778576889718031463504797730),(187,10537279584),(209,981901281160478835),(224,4612217502563220070459),(244,37783433390979285177032746),(260,76473745587108476802629746),(304,105562915340422),(305,10201342017),(323,136349173604407),(328,1139547610090455154),(372,69521278376644494291419251),(385,102265118482547),(514,105565666721889),(529,981886983147143291),(767,3547447),(801,126453636186214),(831,74960116241692341310070841),(849,136349240836216),(856,128652659441770),(857,11806479192865622130736),(934,113259496652878),(938,119856566419546),(1084,119311441690777),(1131,138548264091772),(1146,105562915258432),(1148,102264380375098),(1149,102265118572602),(1282,14430126281),(1318,118211191816345),(1409,972888030699487377),(1577,12282208401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x5400bc263020d 0x2c00480070026 0x5a008c0330022 0x8a009c00b000e) (w 0xa1c351867f00be 0x4643584015801a 0xf5c12d81e90972 0xa441ce88d705be)) (q (w 0x1c47a8015076a 0xc40078003017e 0x1d541618c53007a 0x31405e80c7017e) (w 0x5600180790186 0x5417480f101d1 0x23e4629800d0012 0x3c019800300f2))) (q (q (w 0x4e00580130062 0x68c00aca050591 0xc3c0b240178012 0x43c359814d016a) (w 0x1441eb825b0382 0x17fc07282090332 0x36c08e81350c1e 0x190c01481f5045e)) (q (w 0xbb41ab80751606 0x31c061887905aa 0x5c52680150592 0x1d341318031001e) (w 0x1d5447a80bf015e 0x24001800700f2 0x23ec0198c53001a 0x4c00580110006)))) (q (q (w 0x7403c8016801b 0x240198013001a 0x2c0bb80110016 0xc03c8260801b) (w 0x2e005800d000e 0x12425d80570845 0x2c00180050012 0x14181809c800b)) (q (w 0x10a002c00b000e 0xc0038067080a 0x4002807b000a 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h43 h75 h79 h95 h97 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u55 := (R u119 Z2806 119)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4113,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1401,(R u63 Z2390 63),Z3589⟩,⟨(R u77 Z651 77),Z1542,(R Z2724 u55 55),Z3823⟩,⟨(R u82 Z1000 82),Z1880,(R (R Z2961 u123 123) u125 125),Z3928⟩,⟨Z1216,(R u98 Z2145 98),Z3199,Z4028⟩⟩,⟨⟨⟨Z184,Z4131,Z184,Z184⟩,Z1433,(R u34 (R u18 Z2551 18) 34),Z3639⟩,⟨(R u16 Z791 16),(R u16 Z1623 16),Z2787,Z3849⟩,⟨Z1058,(R u98 Z1950 98),Z2997,Z3947⟩,⟨Z1248,Z2223,(R u63 Z3240 63),Z4046⟩⟩,⟨⟨⟨(R u71 Z389 71),Z4158,(R u71 Z389 71),(R u71 Z389 71)⟩,Z1469,(R u119 Z2632 119),Z3745⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2850 119) 127),Z3879⟩,⟨(R u82 Z1115 82),Z2017,Z3074,Z3985⟩,⟨(R u18 Z1299 18),Z2281,Z3325,Z4064⟩⟩,⟨⟨(R Z510 u66 66),Z1508,Z2678,Z3789⟩,⟨Z951,Z1799,(R Z2911 u128 128),(R Z3907 u43 43)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z2091,(R (R Z3122 u123 123) u128 128),Z4008⟩,⟨Z1356,Z2343,Z3500,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R Z4118 u43 43),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,Z1412,(R u16 Z2450 16),Z3595⟩,⟨(R u77 (R Z669 u69 69) 77),Z1551,(R u119 Z2739 119),Z3829⟩,⟨(R u82 Z1010 82),(R (R Z1901 u69 69) u97 97),Z2966,Z3934⟩,⟨Z1224,(R u98 Z2154 98),Z3222,Z4032⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4136 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1439,Z2594,Z3682⟩,⟨(R u16 Z795 16),(R (R Z1654 u95 95) u128 128),Z2794,Z3860⟩,⟨Z1076,(R Z1979 u55 55),(R Z3013 u114 114),(R Z3952 u112 112)⟩,⟨Z1268,Z2242,(R u63 Z3265 63),Z4050⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4162,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1478,(R Z2644 u123 123),Z3760⟩,⟨(R u82 Z906 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2871,Z3883⟩,⟨Z1129,Z2025,Z3086,Z3989⟩,⟨(R u82 Z1316 82),(R Z2302 u13 13),Z3335,Z4069⟩⟩,⟨⟨(R u16 Z572 16),Z1527,Z2691,Z3794⟩,⟨Z962,(R u98 Z1827 98),Z2922,Z3913⟩,⟨Z1187,Z2102,(R u63 Z3127 63),Z4013⟩,⟨Z1367,Z2362,Z3538,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4122 u43 43),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1424,Z2499,Z3615⟩,⟨(R u77 Z705 77),(R u63 Z1562 63),Z2756,Z3833⟩,⟨Z1025,(R u34 Z1922 34),Z2972,Z3938⟩,⟨Z1228,(R u98 Z2161 98),(R (R Z3226 u125 125) u128 128),Z4036⟩⟩,⟨⟨⟨(R u79 (R u71 Z334 71) 79),(R Z4140 u112 112),(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,Z1444,(R Z2615 u55 55),Z3697⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1658 u80 80) u128 128),(R u127 (R u119 Z2834 119) 127),Z3866⟩,⟨(R u18 Z1087 18),(R u71 Z1991 71),(R u63 Z3019 63),Z3957⟩,⟨Z1280,Z2257,(R u63 Z3269 63),Z4055⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4166,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1495 u95 95) u125 125),Z2654,Z3764⟩,⟨Z917,(R Z1768 u43 43),(R Z2880 u55 55),Z3895⟩,⟨(R (R Z1153 u7 7) u55 55),Z2053,Z3096,(R Z3996 u43 43)⟩,⟨(R u82 Z1328 82),Z2329,Z3403,Z4074⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),Z1533,(R Z2699 u114 114),Z3803⟩,⟨Z970,(R u98 Z1839 98),Z2935,Z3917⟩,⟨Z1191,(R Z2112 u97 97),(R u63 Z3137 63),Z4018⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z2374,Z3543,(R Z4103 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4127,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1428,Z2525,Z3632⟩,⟨(R Z723 u80 80),Z1606,Z2778,Z3840⟩,⟨Z1038,(R u98 Z1942 98),Z2990,Z3943⟩,⟨Z1236,(R (R (R Z2219 u75 75) u111 111) u123 123),(R u63 Z3233 63),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u79 (R u71 Z346 71) 79),Z4154,(R u79 (R u71 Z346 71) 79),(R u79 (R u71 Z346 71) 79)⟩,Z1454,(R u119 Z2621 119),Z3737⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2843 119) 127),Z3875⟩,⟨(R u82 Z1107 82),Z2011,(R u63 Z3031 63),Z3981⟩,⟨Z1286,Z2269,(R u63 Z3273 63),Z4060⟩⟩,⟨⟨Z486,Z1503,Z2665,Z3774⟩,⟨Z934,Z1789,(R u119 Z2886 119),Z3901⟩,⟨(R u71 Z1161 71),Z2070,Z3117,(R Z4000 u112 112)⟩,⟨Z1341,Z2333,Z3491,Z4078⟩⟩,⟨⟨(R u79 (R u77 Z645 77) 79),Z1538,Z2709,Z3809⟩,⟨(R u18 Z983 18),Z1854,Z2948,Z3923⟩,⟨Z1202,(R u34 Z2119 34),Z3177,(R Z4023 u43 43)⟩,⟨Z1397,(R Z2378 u112 112),Z3575,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4114 u43 43),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1403,(R u63 Z2396 63),Z3591⟩,⟨(R u79 (R u77 Z656 77) 79),Z1545,(R Z2726 u55 55),Z3826⟩,⟨(R u82 Z1007 82),Z1886,(R Z2962 u123 123),(R Z3929 u43 43)⟩,⟨Z1217,(R u98 Z2148 98),Z3200,Z4029⟩⟩,⟨⟨⟨Z185,Z4132,Z185,Z185⟩,Z1436,(R u34 (R u18 Z2557 18) 34),Z3641⟩,⟨(R u16 Z792 16),Z1628,Z2788,Z3854⟩,⟨Z1064,Z1955,Z2998,Z3949⟩,⟨Z1262,Z2235,(R u63 Z3243 63),Z4047⟩⟩,⟨⟨⟨Z398,Z4159,Z398,Z398⟩,(R Z1470 u13 13),(R u119 Z2633 119),Z3756⟩,⟨(R u82 Z901 82),(R u98 Z1735 98),(R u127 (R u119 Z2852 119) 127),Z3880⟩,⟨(R u82 Z1119 82),Z2019,Z3079,Z3986⟩,⟨(R u18 Z1303 18),Z2297,Z3327,Z4065⟩⟩,⟨⟨Z515,Z1509,Z2681,Z3791⟩,⟨Z952,(R u34 Z1802 34),Z2912,Z3908⟩,⟨Z1182,Z2093,(R Z3123 u128 128),Z4010⟩,⟨Z1363,Z2345,Z3517,Z4087⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4119 u43 43),Z88,Z88⟩,Z1413,(R u16 Z2453 16),Z3596⟩,⟨Z671,Z1552,(R Z2751 u125 125),Z3830⟩,⟨(R u82 Z1011 82),Z1905,Z2968,Z3935⟩,⟨Z1225,(R u98 Z2157 98),Z3223,Z4033⟩⟩,⟨⟨⟨Z289,(R Z4137 u112 112),Z289,Z289⟩,Z1440,Z2596,Z3683⟩,⟨(R u16 Z796 16),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2795,Z3861⟩,⟨(R u18 Z1077 18),(R (R Z1982 u7 7) u55 55),(R Z3015 u114 114),Z3953⟩,⟨Z1273,Z2243,(R u63 Z3266 63),Z4051⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4163,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u77 Z1479 77),Z2647,Z3761⟩,⟨(R u82 Z907 82),Z1746,Z2872,Z3884⟩,⟨Z1130,Z2028,Z3092,Z3991⟩,⟨(R u82 Z1319 82),Z2307,Z3337,(R Z4070 u112 112)⟩⟩,⟨⟨Z607,Z1528,Z2693,Z3799⟩,⟨Z963,(R u98 Z1828 98),Z2926,Z3914⟩,⟨Z1188,Z2103,(R u63 Z3128 63),Z4014⟩,⟨(R (R Z1388 u75 75) u95 95),Z2363,Z3539,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4123 u43 43),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1425,Z2511,Z3617⟩,⟨(R u77 Z707 77),(R u63 Z1566 63),Z2767,Z3835⟩,⟨Z1027,(R u98 Z1932 98),Z2977,Z3939⟩,⟨Z1230,(R u98 Z2163 98),(R (R Z3227 u125 125) u128 128),Z4038⟩⟩,⟨⟨⟨(R u79 (R u71 Z335 71) 79),Z4147,(R u79 (R u71 Z335 71) 79),(R u79 (R u71 Z335 71) 79)⟩,Z1446,(R Z2616 u55 55),Z3704⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2837 119) 127),Z3868⟩,⟨(R u18 Z1089 18),(R u71 Z1997 71),(R u63 Z3023 63),Z3958⟩,⟨Z1282,Z2258,(R u63 Z3270 63),(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u77 (R u65 Z449 65) 77),Z4167,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,Z1500,Z2655,Z3765⟩,⟨Z922,Z1777,(R Z2881 u55 55),Z3896⟩,⟨(R (R Z1154 u7 7) u55 55),Z2056,Z3111,Z3997⟩,⟨(R u82 Z1329 82),Z2330,Z3422,Z4075⟩⟩,⟨⟨(R (R Z614 u75 75) u80 80),Z1534,Z2700,Z3805⟩,⟨(R u18 Z971 18),(R u98 Z1840 98),Z2938,Z3918⟩,⟨Z1192,(R Z2114 u97 97),(R u63 Z3138 63),Z4019⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z2375,Z3551,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1429,(R (R Z2537 u97 97) u114 114),Z3633⟩,⟨(R u16 Z788 16),Z1617,Z2779,Z3841⟩,⟨Z1043,(R u98 Z1943 98),Z2991,Z3944⟩,⟨Z1239,(R (R Z2220 u75 75) u123 123),(R u63 Z3236 63),Z4042⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),Z4155,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,Z1456,Z2623,Z3738⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1716 34),(R u127 (R u119 Z2846 119) 127),Z3876⟩,⟨(R u82 Z1109 82),Z2013,(R u63 Z3036 63),Z3982⟩,⟨Z1288,(R Z2270 u112 112),(R u63 Z3274 63),Z4061⟩⟩,⟨⟨Z497,Z1504,Z2670,Z3784⟩,⟨Z935,Z1790,(R u119 Z2889 119),Z3902⟩,⟨(R u119 Z1162 119),Z2083,(R (R Z3118 u123 123) u128 128),Z4003⟩,⟨Z1343,Z2339,Z3493,Z4079⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),Z1539,Z2710,Z3813⟩,⟨(R u18 Z985 18),Z1855,Z2958,Z3924⟩,⟨Z1203,(R u34 Z2125 34),Z3194,Z4024⟩,⟨Z1398,(R Z2379 u112 112),Z3577,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4115 u43 43) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1404,Z2446,Z3593⟩,⟨(R u79 (R u77 Z657 77) 79),Z1546,(R u119 Z2727 119),Z3827⟩,⟨(R u82 Z1008 82),Z1892,(R (R Z2964 u123 123) u125 125),Z3930⟩,⟨Z1222,(R u98 Z2151 98),Z3201,Z4030⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4133 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1437,(R u34 (R u18 Z2560 18) 34),Z3644⟩,⟨(R u16 Z793 16),Z1643,Z2789,Z3858⟩,⟨(R Z1070 u69 69),Z1958,Z3003,(R Z3950 u43 43)⟩,⟨Z1264,Z2239,(R u63 Z3246 63),Z4048⟩⟩,⟨⟨⟨(R Z405 u80 80),Z4160,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1471 u13 13),Z2636,Z3758⟩,⟨(R u82 Z902 82),(R u98 Z1736 98),(R u119 Z2855 119),Z3881⟩,⟨(R u82 Z1120 82),Z2020,Z3080,Z3987⟩,⟨(R u18 Z1306 18),(R Z2299 u13 13),Z3328,Z4067⟩⟩,⟨⟨Z520,Z1510,Z2682,Z3792⟩,⟨Z960,(R u34 Z1813 34),Z2914,(R Z3909 u112 112)⟩,⟨Z1184,Z2094,(R u63 Z3125 63),Z4011⟩,⟨Z1364,Z2354,Z3525,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4120 u43 43),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1421,Z2456,Z3613⟩,⟨(R u77 Z703 77),(R u63 Z1557 63),Z2753,Z3831⟩,⟨(R u82 Z1012 82),(R u34 Z1910 34),Z2969,Z3936⟩,⟨Z1226,(R u98 Z2158 98),(R (R Z3224 u125 125) u128 128),Z4034⟩⟩,⟨⟨⟨Z293,(R Z4138 u112 112),Z293,Z293⟩,Z1441,Z2597,Z3684⟩,⟨(R u16 Z797 16),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2799,Z3862⟩,⟨(R u18 Z1081 18),(R (R Z1983 u7 7) u55 55),(R Z3016 u114 114),Z3955⟩,⟨Z1274,Z2252,(R u63 Z3267 63),Z4053⟩⟩,⟨⟨⟨(R Z429 u13 13),Z4164,(R Z429 u13 13),(R Z429 u13 13)⟩,(R u77 Z1481 77),Z2652,Z3762⟩,⟨(R u82 Z910 82),Z1752,Z2875,Z3885⟩,⟨Z1140,Z2031,Z3093,Z3994⟩,⟨(R u82 Z1323 82),(R u77 Z2309 77),Z3339,Z4071⟩⟩,⟨⟨Z611,Z1529,(R Z2696 u114 114),Z3800⟩,⟨Z964,(R u98 Z1829 98),Z2933,Z3915⟩,⟨Z1189,Z2106,(R u63 Z3135 63),Z4016⟩,⟨(R (R Z1389 u95 95) u123 123),Z2364,Z3540,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4124 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1426,Z2512,Z3619⟩,⟨Z715,(R u63 Z1568 63),Z2768,Z3837⟩,⟨Z1032,(R u98 Z1936 98),Z2978,Z3941⟩,⟨Z1231,(R (R Z2217 u111 111) u123 123),(R Z3229 u128 128),(R Z4039 u43 43)⟩⟩,⟨⟨⟨(R u79 (R u71 Z343 71) 79),Z4149,(R u79 (R u71 Z343 71) 79),(R u79 (R u71 Z343 71) 79)⟩,Z1447,(R Z2619 u55 55),Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2840 119) 127),Z3873⟩,⟨(R u18 Z1094 18),(R u119 (R u71 Z2000 71) 119),(R u63 Z3025 63),Z3959⟩,⟨Z1283,Z2259,(R u63 Z3271 63),Z4057⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z1501,Z2656,Z3771⟩,⟨Z924,Z1780,(R Z2883 u55 55),Z3899⟩,⟨(R (R Z1155 u7 7) u55 55),(R Z2059 u112 112),Z3112,Z3998⟩,⟨(R u82 Z1331 82),Z2331,Z3488,Z4076⟩⟩,⟨⟨(R (R Z616 u75 75) u80 80),Z1535,Z2706,Z3806⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),Z2946,Z3921⟩,⟨Z1200,(R Z2115 u97 97),(R u63 Z3139 63),Z4020⟩,⟨Z1394,(R Z2376 u112 112),Z3572,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z172,Z4129,Z172,Z172⟩,Z1430,(R (R Z2538 u97 97) u114 114),Z3635⟩,⟨(R u16 Z789 16),(R u16 Z1618 16),Z2781,Z3847⟩,⟨Z1044,(R u98 Z1948 98),Z2992,Z3945⟩,⟨Z1242,(R (R (R Z2221 u75 75) u111 111) u123 123),(R u63 Z3237 63),Z4044⟩⟩,⟨⟨⟨Z353,Z4156,Z353,Z353⟩,Z1465,(R u119 Z2626 119),Z3739⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1720 34),(R u127 (R u119 Z2847 119) 127),Z3877⟩,⟨(R u82 Z1113 82),Z2014,Z3071,Z3983⟩,⟨(R u18 Z1293 18),(R Z2275 u112 112),Z3317,Z4062⟩⟩,⟨⟨Z498,Z1506,Z2671,Z3786⟩,⟨Z938,Z1792,(R u119 Z2891 119),Z3903⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z2085 u43 43),(R (R Z3119 u123 123) u128 128),Z4006⟩,⟨Z1345,Z2341,Z3495,(R Z4081 u43 43)⟩⟩,⟨⟨(R u79 (R u77 Z648 77) 79),Z1540,(R Z2721 u55 55),Z3816⟩,⟨(R u82 Z997 82),Z1866,(R (R Z2959 u123 123) u125 125),Z3925⟩,⟨Z1210,(R u34 Z2131 34),Z3195,(R Z4025 u112 112)⟩,⟨Z1399,(R Z2381 u112 112),Z3578,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z4116 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1407,(R u16 Z2448 16),Z3594⟩,⟨(R u79 (R u77 Z660 77) 79),Z1547,Z2733,Z3828⟩,⟨(R u82 Z1009 82),(R (R Z1900 u69 69) u97 97),Z2965,(R Z3931 u112 112)⟩,⟨Z1223,(R u98 Z2152 98),Z3221,Z4031⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4135 u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1438,(R u34 (R u18 Z2561 18) 34),Z3680⟩,⟨(R u16 Z794 16),(R (R Z1653 u80 80) u95 95),Z2793,Z3859⟩,⟨(R Z1072 u69 69),Z1959,Z3004,Z3951⟩,⟨Z1265,Z2240,(R u63 (R Z3247 u55 55) 63),Z4049⟩⟩,⟨⟨⟨Z406,Z4161,Z406,Z406⟩,(R Z1473 u13 13),(R u119 Z2639 119),Z3759⟩,⟨(R u82 Z903 82),(R u98 Z1739 98),Z2859,Z3882⟩,⟨(R u82 Z1121 82),Z2021,Z3085,Z3988⟩,⟨(R u18 Z1308 18),(R Z2300 u13 13),Z3333,(R Z4068 u43 43)⟩⟩,⟨⟨(R (R Z534 u15 15) u43 43),Z1515,Z2690,Z3793⟩,⟨Z961,(R u98 Z1826 98),Z2920,Z3912⟩,⟨Z1186,Z2096,(R u63 Z3126 63),Z4012⟩,⟨Z1366,Z2361,Z3536,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4121 u43 43),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1423,Z2488,Z3614⟩,⟨(R u77 Z704 77),(R u63 Z1560 63),Z2755,Z3832⟩,⟨Z1023,(R u34 Z1911 34),Z2971,Z3937⟩,⟨Z1227,(R u98 Z2160 98),(R (R Z3225 u125 125) u128 128),Z4035⟩⟩,⟨⟨⟨(R u79 (R u71 Z331 71) 79),(R Z4139 u112 112),(R u79 (R u71 Z331 71) 79),(R u79 (R u71 Z331 71) 79)⟩,Z1442,Z2598,Z3686⟩,⟨Z830,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2802 u114 114),Z3863⟩,⟨(R u18 Z1083 18),(R (R Z1984 u7 7) u55 55),(R Z3017 u114 114),Z3956⟩,⟨Z1277,Z2253,(R u63 Z3268 63),(R Z4054 u43 43)⟩⟩,⟨⟨⟨(R u77 (R u65 Z437 65) 77),Z4165,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,(R u77 Z1490 77),Z2653,Z3763⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1765,Z2878,Z3886⟩,⟨(R Z1151 u55 55),Z2041,Z3094,(R Z3995 u43 43)⟩,⟨(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3341,Z4073⟩⟩,⟨⟨(R (R Z612 u75 75) u80 80),Z1530,(R Z2697 u114 114),Z3801⟩,⟨Z966,(R u98 Z1836 98),Z2934,Z3916⟩,⟨Z1190,(R Z2111 u97 97),(R u63 Z3136 63),Z4017⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2365,Z3542,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4125,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1427,Z2513,Z3620⟩,⟨Z716,(R u63 Z1571 63),Z2776,Z3839⟩,⟨Z1037,(R u98 Z1937 98),Z2989,Z3942⟩,⟨Z1235,(R (R Z2218 u75 75) u111 111),(R u63 Z3232 63),Z4040⟩⟩,⟨⟨⟨(R u79 (R u71 Z344 71) 79),Z4153,(R u79 (R u71 Z344 71) 79),(R u79 (R u71 Z344 71) 79)⟩,Z1452,(R Z2620 u55 55),Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2841 119) 127),Z3874⟩,⟨(R u82 Z1103 82),(R u119 (R u71 Z2003 71) 119),(R u63 Z3029 63),Z3960⟩,⟨Z1285,Z2265,(R u63 Z3272 63),Z4059⟩⟩,⟨⟨(R u65 Z452 65),Z1502,Z2664,Z3773⟩,⟨Z926,Z1781,(R Z2884 u55 55),Z3900⟩,⟨Z1156,Z2064,Z3113,(R Z3999 u112 112)⟩,⟨(R u82 Z1332 82),Z2332,Z3489,Z4077⟩⟩,⟨⟨(R Z617 u80 80),Z1536,Z2707,Z3808⟩,⟨(R u18 Z981 18),Z1852,Z2947,Z3922⟩,⟨Z1201,Z2117,(R u63 Z3140 63),Z4022⟩,⟨Z1395,(R Z2377 u112 112),Z3574,Z4108⟩⟩⟩,⟨⟨⟨⟨Z175,Z4130,Z175,Z175⟩,Z1432,(R (R Z2539 u97 97) u114 114),Z3637⟩,⟨(R u16 Z790 16),(R u16 Z1620 16),Z2782,Z3848⟩,⟨Z1051,(R u98 Z1949 98),Z2995,Z3946⟩,⟨Z1247,(R (R (R Z2222 u75 75) u111 111) u123 123),(R u63 Z3239 63),Z4045⟩⟩,⟨⟨⟨(R u71 Z385 71),Z4157,(R u71 Z385 71),(R u71 Z385 71)⟩,(R Z1468 u13 13),(R u119 Z2627 119),Z3741⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1723 34),(R u127 (R u119 Z2849 119) 127),Z3878⟩,⟨(R u82 Z1114 82),Z2016,Z3073,Z3984⟩,⟨(R u18 Z1297 18),Z2276,Z3318,Z4063⟩⟩,⟨⟨(R Z509 u66 66),Z1507,Z2673,Z3787⟩,⟨Z948,(R Z1795 u97 97),(R u119 Z2892 119),Z3906⟩,⟨(R u119 Z1168 119),(R Z2088 u43 43),(R (R Z3120 u123 123) u128 128),Z4007⟩,⟨Z1350,Z2342,Z3496,Z4083⟩⟩,⟨⟨(R u77 Z650 77),Z1541,(R Z2722 u55 55),Z3817⟩,⟨(R u82 Z998 82),Z1868,(R (R Z2960 u123 123) u125 125),Z3926⟩,⟨Z1213,(R u34 Z2134 34),Z3198,Z4026⟩,⟨Z1400,(R u63 Z2385 63),Z3579,Z4112⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
