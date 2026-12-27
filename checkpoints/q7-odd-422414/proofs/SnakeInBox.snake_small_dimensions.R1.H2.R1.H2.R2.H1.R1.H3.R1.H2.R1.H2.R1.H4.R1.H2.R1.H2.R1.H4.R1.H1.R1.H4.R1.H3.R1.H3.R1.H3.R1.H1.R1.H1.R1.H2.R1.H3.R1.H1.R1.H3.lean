import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2469397 : Store4 := (node (node (node (node (node (lf 155655) (lf 11745444006) (lf 119311441748119) (lf 3506491)) (node (lf 11745222791) (lf 66524816023577) (lf 139103053766869) (lf 95667175669776)) (node (lf 14563877015) (lf 139100905971869) (lf 876647) (lf 102266795671606)) (node (lf 352291) (lf 15906611405) (lf 139104664527069) (lf 352291))) (node (node (lf 4764917767) (lf 102816619602099) (lf 66526426882073) (lf 3211591)) (node (lf 14161207443) (lf 136901614182553) (lf 193520556802136) (lf 123155503644696)) (node (lf 87421711769747) (lf 630857) (lf 203417436569650) (lf 117660629778496)) (node (lf 1026919682631073954) (lf 12396716465226405969936) (lf 3326211) (lf 1026919682631073954))) (node (node (lf 2885804043) (lf 16443187381) (lf 136904298930329) (lf 3318163)) (node (lf 47830836387863) (lf 138001260044443) (lf 6913024071) (lf 138548935098396)) (node (lf 8043618172539877081226) (lf 5973352521) (lf 16577650871) (lf 123159932829786)) (node (lf 3825541159) (lf 5839151123) (lf 3522841) (lf 3825541159))) (node (node (lf 918828891648401546) (lf 100617327796375) (lf 1126020317460381850) (lf 3252619)) (node (lf 100615985488019) (lf 68723570745373) (lf 59930565173323) (lf 14631067738)) (node (lf 12953313437) (lf 58829979607051) (lf 1121531563521802424) (lf 16643981413)) (node (lf 102816082665643) (lf 14564368595) (lf 3162407) (lf 102816082665643)))) (node (node (node (lf 1335431) (lf 35737416622097) (lf 135804116164759) (lf 3375425)) (node (lf 14026940559) (lf 136901614297269) (lf 139103053766813) (lf 9664544784)) (node (lf 17044376608787) (lf 9298023808193998979228) (lf 7584161873) (lf 123157516910646)) (node (lf 1400995) (lf 14027382927) (lf 1139548161054703836) (lf 1400995))) (node (node (lf 11208351879) (lf 819754100241744018) (lf 136903762043093) (lf 3342667)) (node (lf 7748434236364146507923) (lf 1531963) (lf 123709823844560) (lf 136349643374616)) (node (lf 102814874558603) (lf 1876169) (lf 8389599349) (lf 12885737536)) (node (lf 56628540203047) (lf 15101206729) (lf 3514795) (lf 56628540203047))) (node (node (lf 5033517067) (lf 9002857885867424759956) (lf 1558296054712647754) (lf 3490145)) (node (lf 30238650327047) (lf 1126003273486385306) (lf 66527500755017) (lf 105563719991326)) (node (lf 10478164998020038606860) (lf 7047028745) (lf 1693419988130267192) (lf 138553095848026)) (node (lf 7046897705) (lf 118211795902611) (lf 3522845) (lf 7046897705))) (node (node (lf 25840603766799) (lf 1107986675685277862) (lf 68725987057755) (lf 3449251)) (node (lf 118208171532423) (lf 106115557187741) (lf 7181262891) (lf 1335398)) (node (lf 15101075615) (lf 14698504331) (lf 16980598971) (lf 16912449638)) (node (lf 783720904639398026) (lf 14832836821) (lf 3277107) (lf 783720904639398026)))) (node (node (node (lf 89070240874630) (lf 35737416572945) (lf 1108004270019068054) (lf 3522881)) (node (lf 3422724115) (lf 136901614297257) (lf 123709890863261) (lf 10200834072)) (node (lf 50029725442067) (lf 175926223011888) (lf 132506990739664) (lf 105565599039546)) (node (lf 1417379) (lf 13960298638) (lf 1139544861982818492) (lf 1417379))) (node (node (lf 13356032135) (lf 4094107701) (lf 136903762043081) (lf 3408215)) (node (lf 86321931657363) (lf 1414163272302936090) (lf 860261) (lf 102265050841116)) (node (lf 120407194820755) (lf 1630279) (lf 139104933028021) (lf 138551351017536)) (node (lf 96218610196615) (lf 15101206673) (lf 3244303) (lf 96218610196615))) (node (node (lf 11476787339) (lf 1396146674501828630) (lf 121510733439179) (lf 3359079)) (node (lf 87421443301523) (lf 35738222026805) (lf 136905372803273) (lf 10604036126)) (node (lf 1302559) (lf 15638012103) (lf 136905775554745) (lf 131956428636256)) (node (lf 15637749927) (lf 119860996235410) (lf 3490079) (lf 15637749927))) (node (node (lf 96216999387271) (lf 1515577) (lf 53332555767837) (lf 3219847)) (node (lf 7895918115861830975622) (lf 103916399599773) (lf 139104396091565) (lf 16644333688)) (node (lf 12953264273) (lf 7315529805) (lf 1711436585663037532) (lf 136355548954736)) (node (lf 12684992683) (lf 14832803989) (lf 3506487) (lf 12684992683)))) (node (node (node (lf 1543626759) (lf 3691421747) (lf 53332287348821) (lf 3227973)) (node (lf 10403094675) (lf 136901614280857) (lf 8265136760400524181660) (lf 105563317338136)) (node (lf 50029859659795) (lf 581699) (lf 16175136976) (lf 12483084346)) (node (lf 1876137) (lf 53331750395921) (lf 3187075) (lf 1876137))) (node (node (lf 900812294115631238) (lf 12685058227) (lf 123709622493337) (lf 3359067)) (node (lf 117108525703317) (lf 103916399583387) (lf 2007269) (lf 10469818396)) (node (lf 120409073868947) (lf 14430036103) (lf 1117027413064843444) (lf 123159664394326)) (node (lf 819747502366670982) (lf 1728595) (lf 3277079) (lf 819747502366670982))) (node (node (lf 13624500363) (lf 101717107957911) (lf 1126020867820241098) (lf 3359091)) (node (lf 118208171548823) (lf 68723570860061) (lf 1117020815994978472) (lf 11678277678)) (node (lf 10671579279) (lf 14027399305) (lf 136905641238713) (lf 1876070)) (node (lf 1400875) (lf 7852433491) (lf 3227941) (lf 1400875))) (node (node (lf 10671480971) (lf 66524816023607) (lf 123709890978005) (lf 3441021)) (node (lf 10330573028832560988180) (lf 139101174472885) (lf 1135037413527748780) (lf 15369355310)) (node (lf 1008911880251736208) (lf 14832738507) (lf 14020088509751603462204) (lf 1008911880251736208)) (node (lf 1433647) (lf 1540279456911474758) (lf 3326265) (lf 1433647))))) (node (node (node (node (lf 9518817198302440800262) (lf 11745443982) (lf 135804250415303) (lf 3522875)) (node (lf 11745353871) (lf 94300641436780481642561560) (lf 121510733455517) (lf 105562780467216)) (node (lf 14564139161) (lf 139100905906333) (lf 876591) (lf 105565330604086)) (node (lf 417827) (lf 15906480269) (lf 139104664527037) (lf 417827))) (node (node (lf 4765048839) (lf 100617462112403) (lf 66526963769417) (lf 3293511)) (node (lf 12013756563) (lf 7084382990303170461848) (lf 193520556802128) (lf 10201374744)) (node (lf 87421711769739) (lf 11953940565911115726914) (lf 203417436438578) (lf 119859653066816)) (node (lf 1368103) (lf 15101206733) (lf 3350935) (lf 1368103))) (node (node (lf 5033287691) (lf 12685058197) (lf 136903761928345) (lf 3375457)) (node (lf 47832447000599) (lf 846779546229620890) (lf 6913024039) (lf 10603487262)) (node (lf 1286173) (lf 7047094345) (lf 136356019486902) (lf 14630568026)) (node (lf 7046766631) (lf 6107586579) (lf 3391773) (lf 7046766631))) (node (node (lf 1171471) (lf 135801968418983) (lf 1810525) (lf 3375481)) (node (lf 118208171532435) (lf 95509714816837451367415836) (lf 59930564976683) (lf 15033172003)) (node (lf 15100797085) (lf 12175328511995280900106) (lf 1121531562716496056) (lf 868454)) (node (lf 96218878664843) (lf 14832804051) (lf 3309863) (lf 96218878664843)))) (node (node (node (lf 1204363) (lf 62126769446959) (lf 135804116066455) (lf 3408193)) (node (lf 1204243) (lf 106115288719529) (lf 139103322218709) (lf 131951059927056)) (node (lf 17044376608779) (lf 1581121) (lf 7584161841) (lf 12214648886)) (node (lf 1466531) (lf 13624729743) (lf 1139548161054703804) (lf 1466531))) (node (node (lf 13355835527) (lf 837768498751226002) (lf 119311441764505) (lf 3244369)) (node (lf 1220629) (lf 33539064487979) (lf 7181492323) (lf 86871887822876)) (node (lf 120407060603019) (lf 1745101) (lf 8121131093) (lf 12885770304)) (node (lf 56628540137479) (lf 16174948553) (lf 3547567) (lf 56628540137479))) (node (node (lf 11476770955) (lf 1499191) (lf 1558296054712647706) (lf 3514795)) (node (lf 47830836371463) (lf 9224218816401005428890) (lf 66527500754985) (lf 117658348077086)) (node (lf 10478164998020038557708) (lf 99135754527527676485877768) (lf 1693419988130136120) (lf 15369764960)) (node (lf 7046766601) (lf 120410819158163) (lf 3359007) (lf 7046766601))) (node (node (lf 9961448974183116652550) (lf 1107986675685277846) (lf 53332555816989) (lf 3506553)) (node (lf 118209782210711) (lf 139101174472891) (lf 1941613) (lf 868387)) (node (lf 12953297049) (lf 119860459298954) (lf 16846119099) (lf 16107044970)) (node (lf 837764100167843978) (lf 16443449557) (lf 3359031) (lf 837764100167843978)))) (node (node (node (lf 1105927) (lf 62126769446929) (lf 1108004270018969750) (lf 3547567)) (node (lf 1812127763) (lf 136901614297241) (lf 139103322218653) (lf 10939990040)) (node (lf 50029725442059) (lf 175926222979120) (lf 16175169768) (lf 117660227125306)) (node (lf 1482915) (lf 13960265870) (lf 2056439) (lf 1482915))) (node (node (lf 40134926016521) (lf 3825639445) (lf 119311441666201) (lf 3424599)) (node (lf 117108257235091) (lf 1414162721943142426) (lf 958565) (lf 105563585773596)) (node (lf 102815008776331) (lf 12027736542807803314182) (lf 136905641074869) (lf 14362001475)) (node (lf 100616656707719) (lf 16174948497) (lf 3178773) (lf 100616656707719))) (node (node (lf 13624270987) (lf 1396146674501730326) (lf 121510733439131) (lf 3211625)) (node (lf 100615582834835) (lf 35738222026797) (lf 136905372803241) (lf 10604068894)) (node (lf 157232243359766) (lf 13490512009) (lf 136905775456473) (lf 136354475212896)) (node (lf 15637881001) (lf 119861130453138) (lf 3522847) (lf 15637881001))) (node (node (lf 9731956871) (lf 35737953558581) (lf 68725987057741) (lf 3375485)) (node (lf 7896026202252887867526) (lf 139100906021037) (lf 132507057627309) (lf 16912769148)) (node (lf 15101075609) (lf 5436448781) (lf 1711436585663037500) (lf 15101075609)) (node (lf 15906218155) (lf 16443416725) (lf 3522871) (lf 15906218155)))) (node (node (node (lf 2617368583) (lf 3959873587) (lf 53332287348809) (lf 3260741)) (node (lf 14161191059) (lf 106115288604825) (lf 9298167940976408625308) (lf 10201096216)) (node (lf 32437673615371) (lf 614467) (lf 7852417075) (lf 12483117114)) (node (lf 1482925) (lf 62128917192777) (lf 3227907) (lf 1482925))) (node (node (lf 1138699) (lf 12148170901) (lf 136903762026649) (lf 3391835)) (node (lf 117110136348821) (lf 138001394393259) (lf 7047274595) (lf 10469851164)) (node (lf 120409073868939) (lf 117661167575174) (lf 1135041811574325428) (lf 14362132566)) (node (lf 819750800901554310) (lf 5839167571) (lf 3375385) (lf 819750800901554310))) (node (node (lf 15944059559947) (lf 135802102669491) (lf 990912328639266970) (lf 3391859)) (node (lf 100615582834823) (lf 35738221977629) (lf 7315742819) (lf 12483584058)) (node (lf 10671546511) (lf 15638143177) (lf 136904835801273) (lf 868453)) (node (lf 58827831877675) (lf 7852499029) (lf 3260709) (lf 58827831877675))) (node (node (lf 11745222795) (lf 66524279136297) (lf 123709890977997) (lf 3539325)) (node (lf 10330573028832560988168) (lf 106115557073053) (lf 925803) (lf 11677777966)) (node (lf 1008911880251703440) (lf 15906480331) (lf 139105067245757) (lf 1008911880251703440)) (node (lf 26941189316623) (lf 1540279456911474710) (lf 3359035) (lf 26941189316623))))) (node (node (node (node (lf 1138823) (lf 11745411214) (lf 119311441649815) (lf 3277117)) (node (lf 6420178585566483398790) (lf 106115288719541) (lf 139103053766861) (lf 123154966773776)) (node (lf 7969822186296669536392) (lf 7084401006900703232156) (lf 843823) (lf 117659958689846)) (node (lf 811043) (lf 14027415751) (lf 139104664395965) (lf 811043))) (node (node (lf 11208302727) (lf 102816485367955) (lf 66526963769369) (lf 3342663)) (node (lf 14161240211) (lf 9150418326558640242840) (lf 193520556769360) (lf 10201382936)) (node (lf 102814874558611) (lf 1679561) (lf 203416228479026) (lf 123158187999296)) (node (lf 30239724216359) (lf 16174948557) (lf 3416479) (lf 30239724216359))) (node (node (lf 2885902347) (lf 16443220149) (lf 8265118743802991411352) (lf 3408225)) (node (lf 30238650327059) (lf 1126003273486450858) (lf 13208337187768711561254) (lf 100066161770526)) (node (lf 10478164980977407000588) (lf 5436416009) (lf 2039929) (lf 14630600794)) (node (lf 3825606697) (lf 102157552558725185994768402) (lf 3440925) (lf 3825606697))) (node (node (lf 17043571204107) (lf 135801968320663) (lf 53332555817045) (lf 3408249)) (node (lf 118209782145171) (lf 106115557187765) (lf 7181459531) (lf 15033720928)) (node (lf 12953313433) (lf 14698520779) (lf 1121530463204868280) (lf 16107044966)) (node (lf 102816082649227) (lf 16443416787) (lf 3244331) (lf 102816082649227)))) (node (node (node (lf 1335435) (lf 62125695688721) (lf 1108004270019068102) (lf 3440961)) (node (lf 1543675923) (lf 106115288719513) (lf 123709890928797) (lf 85772107743256)) (node (lf 32437673631771) (lf 35738222010417) (lf 7583965233) (lf 12214681654)) (node (lf 10773348927599370633250) (lf 13960298694) (lf 1139548161054572732) (lf 10773348927599370633250))) (node (node (lf 11208417415) (lf 1482805) (lf 123709622509769) (lf 3162451)) (node (lf 10182981059645284720658) (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 10940022812)) (node (lf 120409073885339) (lf 1876181) (lf 8121131061) (lf 131954281152576)) (node (lf 88859811084653856798556166) (lf 14027399313) (lf 3383707) (lf 88859811084653856798556166))) (node (node (lf 13624254603) (lf 31339772698647) (lf 1558296054712582170) (lf 3539297)) (node (lf 47832447049751) (lf 1126002723126591642) (lf 66527500509225) (lf 119857371365406)) (node (lf 14832607389) (lf 14027399367) (lf 1693419987324829752) (lf 15033221216)) (node (lf 12416524455) (lf 120410953375891) (lf 3408159) (lf 12416524455))) (node (node (lf 96216999387275) (lf 1107986675685179542) (lf 68725718605853) (lf 3539321)) (node (lf 118209782145159) (lf 103916399665309) (lf 68726792478765) (lf 1335402)) (node (lf 12953297041) (lf 5436448843) (lf 138555311210682) (lf 16643981418)) (node (lf 3288703019) (lf 14564368533) (lf 3408183) (lf 3288703019)))) (node (node (node (lf 1006706695) (lf 91882494582086001678942224) (lf 1108003719927611542) (lf 3178821)) (node (lf 5570256915) (lf 106115288703129) (lf 139103053717661) (lf 100065759117336)) (node (lf 50031738724379) (lf 12953559225) (lf 132506990739664) (lf 119859250413626)) (node (lf 1417385) (lf 13557612686) (lf 2048246) (lf 1417385))) (node (node (lf 9740205152083120300038) (lf 7852204085) (lf 136903762043033) (lf 3490135)) (node (lf 99516339626131) (lf 103916399648939) (lf 1908965) (lf 119857237147676)) (node (lf 120407194820747) (lf 14430052551) (lf 139104664330421) (lf 835651)) (node (lf 100617059360903) (lf 132506252353741) (lf 3277077) (lf 100617059360903))) (node (node (lf 11476885643) (lf 1396146124410372118) (lf 138003542139083) (lf 3309929)) (node (lf 118207768879251) (lf 35738222026781) (lf 132506789159081) (lf 131951999451166)) (node (lf 157232243359758) (lf 14564335817) (lf 136905775456441) (lf 138553498501216)) (node (lf 15637749897) (lf 1744981) (lf 3178789) (lf 15637749897))) (node (node (lf 11745239183) (lf 35737953558569) (lf 53332555702301) (lf 3391869)) (node (lf 7896026205551422750854) (lf 139100906021021) (lf 1135039063399366828) (lf 105564793733166)) (node (lf 864778000343957648) (lf 7315496973) (lf 1711436585662906428) (lf 864778000343957648)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 3178809) (lf 15906349229)))) (node (node (node (lf 4764852231) (lf 3691405331) (lf 66526963769431) (lf 3293509)) (node (lf 10403111059) (lf 136902151184553) (lf 1843297) (lf 117657945423896)) (node (lf 50029859659787) (lf 680003) (lf 6644457523) (lf 136351925076026)) (node (lf 1876141) (lf 53331750363153) (lf 3260675) (lf 1876141))) (node (node (lf 1006739467) (lf 16443154611) (lf 136904298930377) (lf 3440987)) (node (lf 1237015) (lf 102816351084699) (lf 7047274567) (lf 131951865233436)) (node (lf 8043492070650799079562) (lf 1646665) (lf 16712130775) (lf 14362165334)) (node (lf 1384489) (lf 6107603027) (lf 3424537) (lf 1384489))) (node (node (lf 24740957921293) (lf 101717107859607) (lf 1126020867820241050) (lf 3424627)) (node (lf 118207768879239) (lf 68723839311925) (lf 7315742795) (lf 12886237248)) (node (lf 87421510402190) (lf 15638012041) (lf 1121531563521933528) (lf 1876074)) (node (lf 58827831861259) (lf 6241820693) (lf 3309861) (lf 58827831861259))) (node (node (lf 96217938911367) (lf 66524279136281) (lf 139103322218715) (lf 3383707)) (node (lf 10330573028832560971784) (lf 139101174472877) (lf 925799) (lf 11677810734)) (node (lf 1008911880117485712) (lf 14832771277) (lf 139105067180253) (lf 1008911880117485712)) (node (lf 3288719399) (lf 1540279456911376406) (lf 3391803) (lf 3288719399))))) (node (node (node (node (lf 1204359) (lf 96218677297294) (lf 118211661586583) (lf 3350935)) (node (lf 44533509398543) (lf 101717107974297) (lf 121510733389981) (lf 9664512016)) (node (lf 1269787) (lf 9298010295745849426076) (lf 1974385) (lf 119858981978166)) (node (lf 1368227) (lf 14027415695) (lf 139104127525053) (lf 1368227))) (node (node (lf 10134610055) (lf 102816619585683) (lf 123709622509781) (lf 3424585)) (node (lf 14161436819) (lf 9150449853405299277976) (lf 15101272273) (lf 10201415704)) (node (lf 120407060603027) (lf 1745097) (lf 2007157) (lf 15369502784)) (node (lf 56628540153895) (lf 14027432081) (lf 3449251) (lf 56628540153895))) (node (node (lf 5033385995) (lf 16443154581) (lf 1794139) (lf 3440993)) (node (lf 47830836371475) (lf 1126003273486450842) (lf 1908841) (lf 102265185058846)) (node (lf 10478164998020038606868) (lf 7047159881) (lf 1693419988130267224) (lf 131956025983066)) (node (lf 7046832169) (lf 120410953392339) (lf 3490077) (lf 7046832169))) (node (node (lf 17043571204103) (lf 828762948696850582) (lf 53332555817037) (lf 3424633)) (node (lf 100615985488007) (lf 106115557187757) (lf 7181459499) (lf 835619)) (node (lf 12953313425) (lf 13758980235) (lf 16980599003) (lf 16643981414)) (node (lf 837765199746654370) (lf 14295916693) (lf 3211569) (lf 837765199746654370)))) (node (node (node (lf 1335443) (lf 35737416605713) (lf 972895731106496662) (lf 3506497)) (node (lf 1812111379) (lf 136902151184567) (lf 139103322218701) (lf 86871619387416)) (node (lf 50029859676187) (lf 175926223011896) (lf 132507057856721) (lf 136351656640566)) (node (lf 1384611) (lf 114362766901390) (lf 1139548160517701820) (lf 1384611))) (node (node (lf 13355901063) (lf 7852171315) (lf 136904298930391) (lf 3359063)) (node (lf 10182981059645553156114) (lf 1414163272303001626) (lf 827491) (lf 100066027552796)) (node (lf 102815008776339) (lf 125358554317000) (lf 139104933028053) (lf 136352327729216)) (node (lf 100617059377319) (lf 16175079633) (lf 3211529) (lf 100617059377319))) (node (node (lf 10403045515) (lf 1396146674501828646) (lf 1558295504352788506) (lf 3162467)) (node (lf 84022336846697872777953286) (lf 1548349) (lf 108807456308923179341512744) (lf 123155906297886)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 136905775554777) (lf 15033253984)) (node (lf 11342766217) (lf 117661972979858) (lf 3440927) (lf 11342766217))) (node (node (lf 9731956875) (lf 1107986125593821334) (lf 68725987057749) (lf 3187075)) (node (lf 6715326495144419672198) (lf 139100906021045) (lf 139104396091597) (lf 16107462768)) (node (lf 15101075613) (lf 6241787981) (lf 2072701) (lf 16912449642)) (node (lf 4094042157) (lf 16443482325) (lf 3424567) (lf 4094042157)))) (node (node (node (lf 2617319431) (lf 1466419) (lf 1777753) (lf 3195205)) (node (lf 10134659219) (lf 136902151184565) (lf 139103053652125) (lf 102264782405656)) (node (lf 32437673615379) (lf 12953551032) (lf 16175169744) (lf 123157785346106)) (node (lf 1482921) (lf 1712209) (lf 3162371) (lf 1482921))) (node (node (lf 900803498022609030) (lf 12416622771) (lf 136904298930389) (lf 3539287)) (node (lf 117110136283283) (lf 138001394393267) (lf 1941733) (lf 123155772080156)) (node (lf 120409073901723) (lf 13490512007) (lf 1135043461982748852) (lf 868419)) (node (lf 783718705347707014) (lf 132506252353737) (lf 3326229) (lf 783718705347707014))) (node (node (lf 13624369291) (lf 101717107957927) (lf 138003407790235) (lf 3285391)) (node (lf 87421443301511) (lf 68723839311931) (lf 1080992018976014504) (lf 136350046027806)) (node (lf 157232243326990) (lf 15638077641) (lf 136905641238745) (lf 835685)) (node (lf 1044936279962468488) (lf 6241820755) (lf 3195173) (lf 1044936279962468488))) (node (node (lf 96217938911371) (lf 35737953558553) (lf 68725987057693) (lf 3416479)) (node (lf 1253401) (lf 106115557138589) (lf 1080994217999302828) (lf 123156980039726)) (node (lf 1008893188419813520) (lf 14027432139) (lf 1711436585126035516) (lf 1008893188419813520)) (node (lf 15906218125) (lf 1761367) (lf 3309881) (lf 15906218125)))) (node (node (node (lf 2617434119) (lf 92484965266054652776169490) (lf 53332287348761) (lf 3342661)) (node (lf 12013723795) (lf 136902151184537) (lf 1585320401323098192) (lf 119856968712216)) (node (lf 50031738740763) (lf 811075) (lf 203417436569682) (lf 138550948364346)) (node (lf 1876149) (lf 62128917192721) (lf 3293443) (lf 1876149))) (node (node (lf 1812062219) (lf 12685090997) (lf 123709622395033) (lf 3490139)) (node (lf 30238650343447) (lf 138001260109995) (lf 7047274535) (lf 136349911810076)) (node (lf 8043618171440365453450) (lf 5436416071) (lf 16712130743) (lf 136353804124246)) (node (lf 3288670247) (lf 6107619411) (lf 3490073) (lf 3288670247))) (node (node (lf 42333143965709) (lf 135802102669479) (lf 1126020867820175514) (lf 3506547)) (node (lf 118209782161559) (lf 68723839311901) (lf 7315742763) (lf 14362632278)) (node (lf 10671595673) (lf 1663051) (lf 1121531563521933496) (lf 16108003440)) (node (lf 90068884478223274941366282) (lf 7852433429) (lf 3326245) (lf 90068884478223274941366282))) (node (node (lf 10671480967) (lf 66524816023593) (lf 123709890977949) (lf 83572547584016)) (node (lf 12416393367) (lf 139101174472861) (lf 925743) (lf 131953073193006)) (node (lf 319523) (lf 15906513101) (lf 139105067180221) (lf 319523)) (node (lf 96218744414351) (lf 1540278906820018198) (lf 3440955) (lf 96218744414351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x83610682130de9 0x834340820b0d05 0x84e1aa832e841b 0x1a061ca834d0721) (w 0x1a0e3b284ff0df5 0x1a0c27e85050dfd 0x194633e86508d07 0x182437ac67d0b95)) (q (w 0x1dd621286a48ee7 0x54a3b9c7730621 0x16ac3084777823e 0x1d9c3ba874c8c23) (w 0xc4c2d4860e8eeb 0x19a433347798ba2 0xcba3bec60d0ef7 0x19a4323477f8866))) (q (q (w 0x12943c1c6670f03 0x1bd432147858a96 0x17ee33e85fa8f0f 0x1e2e15887898c86) (w 0x1e361c983770425 0xe9e1d383ad065d 0x1dda2e9c5ab0ba5 0xcc41c9478f819a)) (q (w 0x13ec28087648f23 0x1d9608f815489f7 0x5723c6c78d0729 0x9e4127479381d6) (w 0x1e5e1a884d88f2b 0x1e6628c837f0a25 0x1e6e1a683550825 0x1e761a683a5065d)))) (q (q (q (w 0x18223cfc0bf02ad 0x1e8e15687a18bf6 0x16523d2c2d7061e 0xba438f47a78a82) (w 0xa540d047318e62 0xbfc17a87108f53 0x19dc32247118e62 0x1b7c00847318cea)) (q (w 0x1eae2d686728dbf 0x183c324c64b0c91 0x17ba3d7c4a30f5b 0x1eac2e545ef8b4e) (w 0x1ec63c384a28b97 0x1ece33a86770c15 0x190c31cc67d0c71 0x17f633b85fc8f6b))) (q (q (w 0x1b8400847b78b9a 0x1ee63d783108dc3 0x42379c6f30021 0x1b9400846dd8dba) (w 0x1b6e36d80108dcb 0x1eee23d83a9065d 0x1ef6247848b065d 0x117a3d4c29b0f51)) (q (w 0x1efe2b3848506ca 0xc423bfc42b0efd 0xe8c19747c18f5a 0x1f1633e85ea8f87) (w 0x9aa3e3c77d0a95 0x16a42f847c98a82 0x12dc25c85888f97 0x1f3e33486328f9b))))) (q (q (q (q (w 0x1f4e1fe87d18b9e 0x173a317c67d0c5d 0x121419747d58bde 0x1f6610d82548faf) (w 0x19d23edc62f0c85 0x16a42e847dd8cee 0x174621a85608b53 0xc8a3efc0830405)) (q (w 0x62c16247e18c2a 0x12e42c547e38312 0x1f8c3d487e5896e 0x168c2ef47a98ad2) (w 0x1ec10345a3831a 0x15a42ca45df83ca 0x1f9e17383168fc7 0x10423f4c13702b9))) (q (q (w 0x62c13747eb879a 0x1dc0ae47ed830e 0x5723f8c1330fdf 0x17f42f647f38106) (w 0x1fde12a82af0feb 0x16523fcc21b055d 0x19dc31d47fb8ace 0x112a318c6310ffb)) (q (w 0x13bc28b47ff877e 0x200e1b484589003 0x1ec402c33b0725 0xb5c16a86c0900f) (w 0x1c6416a86b89013 0x2036281871a9017 0x203e35d82df0edd 0xebc28b81f30401)))) (q (q (q (w 0x204e3bc81569023 0x4236cc6d90021 0x1d023f6c5410fda 0x80a40ac6b7021e) (w 0x206603d881783ca 0x14523cec79d0a31 0x104228ac3a509e6 0x2076215881b8792)) (q (w 0x13620dbc187036d 0x207e28b851306ae 0x208628084fd0ed5 0x1ae2411c1af0409) (w 0x209638c86d1021a 0x209e17282210589 0x20a625a84b90abd 0x20ae069822704d5))) (q (q (w 0x20b61aa835b0a31 0x1bde37b85030e9d 0x1adc3aa846d0e81 0x199c294854a8eab) (w 0x66c15245a78b4e 0x19a432e4667832a 0x20be1bb836a8cbb 0x13e233ec67d0cb1)) (q (w 0x74c28c851306fe 0x14a42ba48318332 0x16962d286751067 0xc3a41ac30f0c16) (w 0x103a3d9c5750f66 0x11841b2838b0efe 0x20de2c983cd01aa 0x19622f6c6770bd9)))))) (q (q (q (q (q (w 0x15323d5c5750f56 0xe5c1c948398cc6 0x20f625b84f89077 0x164c11b823f058d) (w 0x21060f08202907f 0x86c18787a1055d 0x211633785969087 0x211e0c680030baa)) (q (w 0x152a295c52b0a95 0x19dc32d4849884a 0x16b432c85208cb7 0x16642cb80028cb3) (w 0x16661a6833a8b2f 0xe42425c02f0725 0x9422ccc3950b32 0x16b42f5884d8436))) (q (q (w 0x16b616b830f0c12 0x1aa22f5c2cf061d 0xc5a427c27704f2 0x6540cb8307860e) (w 0x214e1d5832e90a3 0x21222d5c5ab0c05 0x9e4189460384fa 0x68c0ec82069093)) (q (w 0x149c167858c90ab 0x1fd63fa824e90af 0x2166384853f0ea5 0x11643ebc4810fad) (w 0x21761f5853890b7 0x80a42fc13908b9 0xf941e7486183e2 0x2196145831690c7)))) (q (q (q (w 0x163a433c3ab0725 0x19bc316486987de 0x1eee23c87ba8c5b 0x1532435c3af0951) (w 0x1632436c519098e 0xd440eb486f85d6 0x824345487186a6 0x82e0fc820b0dfe)) (q (w 0x572345c27d0e5d 0xcba37fc07f005a 0xfa4197447b88f6 0xdf43cd84110e5f) (w 0x21d6041839090e7 0xcba43bc3350719 0x105243cc427085a 0x10f4197487b8672))) (q (q (w 0x21fe1a7832e90fb 0xcba2f6c5ed0c75 0x90429d488187c6 0x11ea441c55d0ac6) (w 0x15ac2ca447988f2 0x148e3d5852288f7 0x135a3d5c3e307a1 0x22162ae856103a6)) (q (w 0xe523e1c3a90f85 0xebc1c648878106 0x222e0e681b69113 0x1852349c6930021) (w 0x18561918003108a 0xcba0c7c18f0021 0x21c419d43b7876e 0x1f063e084a0908b))))) (q (q (q (q (w 0x21c62ae81d30ac1 0x1172446c7870941 0x54a447c46106f2 0x88c13548918182) (w 0x225633b85cc9127 0xb5c15787b702a9 0x112c2f68250912f 0x16222f6c3bf0436)) (q (w 0x1f540ab489983ea 0xb7c187489b84a2 0x1f1e3e3830e913b 0xb1a27cc38109f1) (w 0x1f6c252489f826e 0x225431d47db87fa 0x10fc21c832e8c77 0x10fe26385188873))) (q (q (w 0x21f244ac28110d9 0xed41db4437886e 0xede3c384a4876b 0x1f4a3c3c10d02a5) (w 0x1f4e44880c1083e 0x21f602b804f0721 0x228622587b50941 0xd8c2d086070c51)) (q (w 0x1f2c31a43638006 0x1f2e3ea82508c53 0x1e0425048a382a6 0x1f440ab46338c66) (w 0xedc0a9478187f6 0x187e30f8322876f 0x1572452c06302ad 0x192c31a48a78a1e)))) (q (q (q (w 0x1934308889c8c6b 0x17ce30985f2913b 0x22a6206802f0821 0x22ae1c8802b0719) (w 0x19d633b86750aed 0x22b61c688ab0675 0x6da457c42f0951 0x22c6134826b005a)) (q (w 0x54a459c7b50945 0xdfc25448b5819a 0x229c25448b78702 0x22ee050826a9173) (w 0x135a30cc6190645 0x47c22644d783a2 0x187630e8322917b 0x118231fc64b0c7d))) (q (q (w 0x33412848bf8276 0x227644e84a09183 0xc5a461c77d061d 0xba416348c5859e) (w 0x23261cb84a4918f 0x8aa465c28f0ac1 0x61c0dd422b8316 0x14e625c85388377)) (q (w 0x8a229dc4b90a75 0x6240f342298316 0x7ae0c481ea83cf 0x6e20f4c18903d1) (w 0x12d43cb41b9830e 0x14de25c85368f2f 0x13d227bc4b709ed 0x12d426c44f5896e))))))) (q (q (q (q (q (q (w 0x217625c885c89b3 0x133a0efc18103bd 0x60c10f44cf8962 0x87e18e83c48307) (w 0xcca0d6c17f0359 0x61425643338632 0xf1606a881c830b 0xa18dc31b06c5)) (q (w 0x168400143638b3e 0x166e2cd8002895b 0x632001c59d0005 0x175c0c6459d8baa) (w 0x16862ec818c8b3f 0x6322eac5db0319 0x185c191418d8bba 0xc8e30d83228baf))) (q (q (w 0x170a1a5c6270695 0x19a42de45c38cee 0xd2e334834a8b7b 0x171a2dfc64b0b7d) (w 0x184c2e045c78c96 0x172630985c88b83 0x17822ecc66f0c9d 0x19c42cf45db8cde)) (q (w 0x175e33885d68b3f 0x16822cdc6610b35 0x198430c45a18cc2 0xe32b80028bbb) (w 0xc8a2eac6570ba9 0x190431143238cae 0xd8e32083628bc3 0x16da309c6410c39)))) (q (q (q (w 0x181c2fc45b78c0e 0x12b630384ac8bf3 0x420c3c1870021 0x62400841938326) (w 0x62e0c580108313 0x420c8c1910021 0x1bbc00846078dd2 0x186635680108c2f)) (q (w 0x4230dc6f10021 0x240d040118dda 0x3600681a08013 0x612007c00f0341) (w 0x1e5a0c2c4af063e 0xbac3d441a183a2 0x12be0028806863f 0x20f40ca84d90a31))) (q (q (w 0x62a311c5170c3b 0xc3a313c00d0012 0xe0428b464185aa 0x193e02a81e88c97) (w 0x15e232bc88b04dd 0x1f74158844d09c6 0x552271c5fd0ffa 0xd9445645798c76)) (q (w 0x19a63bd854c8cc3 0xdaa337c10f1169 0x19c61c9838d00a6 0x19de2c681f509ed) (w 0x7a22e5c5cb0aed 0x1df42a646ad80a2 0x2436c46e98626 0x4fa376c00d001e))))) (q (q (q (q (w 0x18c0aa46ef800e 0x1df613888c48de3 0x1bb237ec5010df9 0x1e5e37c8297053a) (w 0x1bea3d4c63b0895 0x13842b846fb8dfa 0x13863ee84490a3e 0x1bf602980051009)) (q (w 0x201e456880586d6 0xfea40ec2f50b19 0xa40c3488b8186 0xc3c42b854a919b) (w 0x18dc31786110cc6 0x167c32984ce90af 0x1e4603187908ca7 0x2252467c0390209))) (q (q (w 0x1622468c5cf0ef6 0x14bc2c446778cee 0x9c4293856091a7 0x91429c48d58aea) (w 0x18f632e863c91af 0x19762c488d70b1d 0x133a376c6f90dd9 0x125c19741c98392)) (q (w 0xa041874495892a 0x103405083d0892f 0x15e422646f98826 0x61429048d7821e) (w 0x145c1ab851291b3 0x151c0e4854a91b7 0x1cc639884a08393 0x1eb425048dd8aea)))) (q (q (q (w 0x178c0d647ad861e 0xb2411c822891bf 0x1ec40a948e1859a 0x117c05283ce91c7) (w 0x239e051826a91cb 0x120e2438483065d 0x77e2d085e503bd 0x1622243c28f062d)) (q (w 0x8dc11545a189de 0xcba2f2c26f04da 0x10a419748e989a2 0x10ec19748eb8862) (w 0xdf410944438886 0x1344441421387d2 0x239422c4883864e 0x23b616b830e91cb))) (q (q (w 0x1632477c2d70621 0x23ce29888f185de 0xb1416480a30451 0x23de29e859491eb) (w 0x14ea47cc22704dd 0x7d42c648fb848a 0x23fe05f815291fb 0x1582480c37d065d)) (q (w 0x13c42c549038526 0xe341a788ac920b 0x24261098588920f 0xcca485c36511c9) (w 0x12b418d86250642 0x112c01080470126 0x11e1fd83f90892 0x179a024c0490565)))))) (q (q (q (q (q (w 0x2212049c2150b3e 0xcba10ac3270a5e 0x1bc36c432187ca 0x107c445407380e6) (w 0x179e195890a8b3f 0x159c3eb88d3065d 0x222e04f82c68db3 0xfec1fc80210665)) (q (w 0x11e1df80468667 0x234e19383350df1 0xc4a485c0510721 0x1f22285c54d0a16) (w 0x151a486c521042e 0x10fe33c877b087e 0x126233cc7830941 0x3340ab4783864e))) (q (q (w 0x214e1d28852921f 0xeac488c4d10a31 0xeac43b4913865e 0x245619a867090ef) (w 0x187628b837b0c39 0x190c3178639008d 0x15e422540478942 0x60e2f481828af3)) (q (w 0x116a2f4c5d31149 0x20ea48bc4150716 0x18d432f483b8662 0xcac277865c8cbf) (w 0x24661bf832e8cbb 0xfe248dc3bf07f5 0x14a43e3491d877e 0x24861bd8516923f)))) (q (q (q (w 0xc943304923871a 0xc941a786708cc3 0x249e29e88d2924b 0x226a3dac7b5093d) (w 0xe042884929817e 0x30c2f6492b865e 0x24be1d18436925b 0x1442498c29d0ac5)) (q (w 0x169432249338aae 0x14ea49ac4a10b4b 0x165249bc55f07d6 0x11dc46e49398a7e) (w 0x12842d3864691bb 0x24ee08a844a8b4f 0x61a49ec53f0ac5 0x104a49fc02d0142))) (q (q (w 0x11a402349418672 0x25160f282c89287 0x228244ec4771139 0xa043874947877e) (w 0x104c1f0878c8e1f 0x1eb23c6c87b0672 0x12b23d6c4250502 0x15d243dc1170236)) (q (w 0xb741878235846a 0x46408e83629293 0x1244246832e8233 0x1404385448d8952) (w 0x140438644918e1a 0x25360f582009297 0x80a4a7c37b071d 0xb5c419495180b2))))) (q (q (q (q (w 0x4c4068815c92a7 0x255e03d839492ab 0x15ca4acc0550405 0x15ac42f44df89be) (w 0x117c052845890bf 0x257616b891e92b7 0x164c1f483e108b9 0x2586041839292bf)) (q (w 0xfe24b1c02f0675 0x572318c44f0c62 0x21fa4b2c07700ae 0x21fe1c8839306f2) (w 0xd44456853d09b1 0xbc20580f292cf 0x25a60e881b88817 0x25ae16480a30589))) (q (q (w 0x25b6321862f1235 0x43c0aa496f893e 0x216e2b3885a92e3 0x25ce2b387d708b9) (w 0x104a11ec23d0451 0x207a4bac40d127e 0x15ac45f4977832a 0xc2611c8308917f)) (q (w 0x24024bcc09f0315 0x2406230845f07c6 0x80c0dc819503d5 0x80c02a897b840a) (w 0x20be417839292fb 0x61c103497f910e 0x7340dc49818312 0xe424c1c083040a)))) (q (q (q (w 0x132c423495192a2 0x261610d824e908f 0xaba32bc6570f91 0xd3448047f58fea) (w 0x9aa1a6c3950722 0x6dc0cb81cd0456 0xd4420949878bca 0x161447d498986b6)) (q (w 0xc943cd891491f7 0x117c1f183ce9317 0x3ca4c7c8bf131b 0x11824c8c0050016) (w 0x39c4bc498d931a 0x219a4c9c26d04d2 0xd441c94337866e 0xcea433c3ab0a32))) (q (q (w 0xde41b549958756 0x26661a8833a932f 0xcea4cdc2390455 0x1344288499d869e) (w 0x268606683fa933f 0x226a4d1c4770941 0x15ac16649a5819a 0x61c10049a7826e)) (q (w 0x26a600680090312 0x80c100804f1199 0x26ae0f28188919b 0x26a24d6c96b1199) (w 0x26b416449a9801e 0x1eaa4d7c1e1135b 0x3c36e445388a6 0x1eae3938009001a)))))))) (q (q (q (q (q (q (q (w 0x144c28c837f1079 0x19e633c854a9363 0x26ce0148083036d 0x8024dac0a708c1) (w 0x21a429c49b7839a 0x26e6278897690d3 0x26ee0f088610591 0x1b0229bc8690a6d)) (q (w 0x1ffa360c46908d6 0x262426c47ff8ffa 0x26261da851890d3 0x1ac24dec3890829) (w 0x5724dfc71708d6 0x9ba4e0c0e900fa 0x1d224e1c541036a 0x1b0636086b508ee))) (q (q (w 0x81a319c6331235 0x13da3a4c5950582 0x27162c6858b0702 0x8124e3c2ef0589) (w 0x1b043aa49c9839a 0x104445480ee8eab 0x9c016820481df 0x1ef43eb84989397)) (q (w 0x27361f7849506fa 0x135a4e7c5010da1 0x27462af856106b6 0xfac19384d70ac5) (w 0x7aa1f5c9d10a76 0x6544db820500a2 0xbac18b44d7839a 0x162c4e6858e936f)))) (q (q (q (w 0x14c4177858a939b 0x273c36949d38ad2 0x27562698518939f 0x12a24ebc29d136d) (w 0xa4449e43b5876a 0x1ef445c859093b3 0xb5408a88429173 0x276e28785889087)) (q (w 0x19c24eec28f0fcd 0x277e456833b06f2 0x278624a83030b21 0x25d24f1c28f04d1) (w 0x24f24f2c0050062 0x108435049e7851e 0x107c3a949e9883a 0x1a72354c9e90d52))) (q (q (w 0x1aa439f8739084a 0x1ce63f686de8d53 0x1cfe3a7841f0d4d 0x8023a9c2fd062d) (w 0x27c11549e980a2 0x25424f5c26d04d2 0x27a4102495180f6 0x27ac15b826893d3)) (q (w 0x197c29249ed8b26 0x81232fc3bf1236 0x38c4c049ef83a2 0xc941b5868093e3) (w 0x27d626989b093e7 0x164c0ae81ff0599 0x27de070822704d6 0x25e240bc077102d))))) (q (q (q (q (w 0x27e616382c903ca 0x27ee231845d0ea9 0x1ee229ac535065d 0xcac22247b985aa) (w 0x27f64c8836b064a 0x114a47dc3ef11f5 0x12dc27c4453814a 0x1ce03a807289f3)) (q (w 0x6e2479c56911e5 0x3c31349ff8062 0x267e1d5899e8c4f 0x26e2465c53f1195) (w 0x3b44e149b9833a 0xca619488829387 0x852441c3551249 0x150432b4215865a))) (q (q (w 0x249600289828caf 0x274243fc3e910fd 0x6744f049839052 0x27860ca89f493a3) (w 0x21fa493c431124d 0x6744bb487f8426 0x25fe041897e92ef 0x1aa27bc1f309ed)) (q (w 0x251a035c59b0b62 0x1bba2cdc46b022a 0x199c18b45b1800a 0x27d601889688ddf) (w 0x280614282f9062d 0x7cc0f54a039352 0x2812503c059140b 0xc5a504c20113d2)))) (q (q (q (w 0x28364d48a0b850a 0x283e14582851351 0x221a508c3251079 0x23724cac875132a) (w 0x1c0db4a138a52 0x12dc28941b78456 0x6bc40f422b896a 0x284650884d8942b)) (q (w 0xcea4c1c53f1305 0x28664bf8a1793e6 0x266a50dc0590b31 0x27e1368269013e) (w 0x23624cdc0551199 0x61a46cc59d0bb2 0x260250ec993036a 0x157a50fc0e101ce))) (q (q (w 0x2044254a21848a 0x289600789809447 0x1fcc473c0e111cd 0x289e0418a1d143e) (w 0x1042514c2b504cd 0xebc0bb4a2b87ca 0x6841c94a2d8766 0xb944d44a2f840a)) (q (w 0x24dc4f34a3185ce 0x209c32782c693cf 0x1f22413c2e50336 0x14dc4824a3381be) (w 0xb840c6453789e2 0x28d6110862685c3 0x28de006800f030d 0x181251cc3e50a75)))))) (q (q (q (q (q (w 0x26d416345d58baa 0x42425646058272 0x4b422f49b58216 0x8841614a3b8ad6) (w 0x4941614a3d85da 0x9aa520c2e9147f 0x290e01681b3146a 0x1cba2c5c5690b15)) (q (w 0x1cbe2088415069e 0x2916014802704d9 0x1f22508ca111361 0x28b428c4a4781ca) (w 0x279e26989e69493 0x812525c1391199 0x20c5174a4d8106 0x293e2b3858c945f))) (q (q (w 0x4244cc5671132 0x1d74007800d0012 0x294e0f0896a94a3 0x295600780090311) (w 0x1d8a52bc5030021 0x1bec52cc5050a06 0x297608686b494b7 0x1c6252fc1550eca)) (q (w 0xb12530c71b0a02 0x8043764a638ad2 0x61c0c48a510a06 0x3c006800914cb) (w 0x29a62808a5094cf 0x299617c82fd14c9 0xbf417c822b0011 0x8ac0064a6b862e)))) (q (q (q (w 0xc5c17e82f914ca 0x8ac0074a6594d6 0xc5c17c82fd14ca 0x6ec041897a85f3) (w 0x1c0bb803703ae 0x129c22183b30016 0x160c2778565105a 0xbac29f85130a32)) (q (w 0xc5c269819905fe 0x160c289403785f2 0xc5c26980370abe 0x110c2b2403785f2) (w 0x14641d285130b06 0xc5c0cc82ff02ee 0xe520ebc2f909a6 0x4fc03f815d0816))) (q (q (w 0x1e42cc497b831e 0x5724bdc97b000a 0xdac02b838713fa 0x30c3fb497b92f6) (w 0x1c34353821b0352 0x203428187630e7a 0x7ac08388cd0df6 0xf844bd880308ba)) (q (w 0x159449c853d088a 0x160c2c3857f0abe 0x14641d283ab0a26 0xbfc17e82eb059e) (w 0x134c0eb8165006e 0x292201bc2f9062e 0xdc0b3817105fe 0xde18b82f909a6))))) (q (q (q (q (w 0x15920b3c11f14b9 0x144c28c8583094e 0xc5c17c84d3006e 0x8042818796806f) (w 0x2452881870312 0x12dc278800d001e 0x75e01b829d052e 0xbe601b85550a26)) (q (w 0x22e2222c315006d 0x12d42ac84d10ab6 0xbe401b84450a26 0x15742978988888b) (w 0x12dc277843705f2 0xc5445c44a7888a 0x10dc253855909a2 0xdc22284b709de))) (q (q (w 0xbac531444585f2 0x157e175858a894f 0x242c1c5050eb1 0xdc14e829714ae) (w 0x1e5c2c1800c8f2f 0x1e5e01b8297053a 0xa743cb8583001d 0x26a22c1c037052e)) (q (w 0xa5c2c186ed0456 0x5da2c1c037053a 0x274410280890106 0x27a2376c0070372) (w 0x1cea0c8c1910372 0xf8c0c888a9125a 0x118c35c8499022a 0x1a944e887430e16)))) (q (q (q (w 0x18d42cf86b68933 0x21342f685f1022a 0x8022cfc0c3077e 0x1cf22f6c1a303b2) (w 0x192424f47978a02 0x21343a085f1083e 0x127e3cb80c30b3e 0x45420f87b50895)) (q (w 0x1abc3828709077e 0x149224fc49f0e0e 0x12ac08a844b0c7a 0x1a3434e83bf0436) (w 0x127c34f86950d4e 0x274419783e31152 0x236c0ce84990322 0x145c1be8463072e))) (q (q (w 0x30c20f896e8323 0x127e44088a88933 0x127c0dc89e90db5 0x1c0438a84990e26) (w 0x1bb40c887170d2e 0x159c37d846306fa 0xe5c482855f0b22 0x236c28b85590ab6)) (q (w 0xa7c14782710a26 0x111417c8037053a 0x75c2c182fd033a 0x33405f869c806f) (w 0xde52c80368323 0x1864372846b0dc1 0x75e006800f0012 0x3400780090dc9))))))) (q (q (q (q (q (q (w 0x1a9c28086a485f3 0x12662c989e4888b 0xa424fc1eb0405 0x28240dc84ab800a) (w 0x12dc52d8a0f09ae 0x45408f86aa8ab3 0x160e08786b08abf 0x1a5c36380c10e25)) (q (w 0x1a5406087048b3f 0x13c42ac41918322 0x144a2acc5690a26 0x1d2c17c463d8afe) (w 0x3c004860685f3 0xc5a346c759001a 0x14622acc5590c7a 0x334129463d8766))) (q (q (w 0x35406e81888d2f 0x12e425a855c81ab 0x1cb234ec59301bb 0x27da105c20b041a) (w 0x205c4c98a1d11ce 0x3f605780fc841b 0x184a357c1b10409 0x7d44d646ed88de)) (q (w 0x11cc237861e8e03 0x1bb623986ec8e0b 0x6b2383c225058d 0x176c0d6401f803e) (w 0x1fde03d82028f6b 0x812406c0810409 0x552440c081036a 0xda41c848a990f6)))) (q (q (q (w 0x46c2cb48b980de 0x24b6220856091cf 0x1e521d1c3a30cc1 0x3242cb496f8346) (w 0x641a0861492f7 0xdcc01e83df011a 0x54c25084a30aea 0x19cc0a4814702aa)) (q (w 0x17ec2e385a90c92 0x43423b82af0c02 0x8dc18b403d85b2 0xd6428c42378472) (w 0x236c3eb42d986ba 0xd6601489688683 0x24ea1b9c7970e75 0x139c290479788d6))) (q (q (w 0x264e26985129277 0x279615084d30ac9 0x22524fec4d11311 0x41c3fc4a0f872e) (w 0x18242fd87f8943b 0xe0419743118622 0x93a1c0c517105a 0x239a0d2c27b034a)) (q (w 0x3144bd427b822e 0x15d6234857491cf 0x214a0c2c5d90309 0x64436545d98a5e) (w 0xe061f483808d97 0x14624bdc4170951 0x159c4724a49875e 0x297616b87b291cb))))) (q (q (q (q (w 0x145c28c84f311d1 0x17a62f4820491d3 0x1b7a4a6c9e91299 0x6bc4f54a6381a6) (w 0x8e411f826894cb 0x29b62b6859494d7 0x1d8a537c4d5065d 0x29ce27d8a719042)) (q (w 0x26c253ac279061d 0x14040084a7783c2 0x2041034a798c0e 0x1b6036820294f7) (w 0x29f63b385010ed9 0x1bea406c80d0df5 0x68c0fd8a7f840a 0x233437d41fb80c6))) (q (q (w 0x12941ce87049503 0x2a1610883129507 0x1bec357c0810d5d 0x2a2628186fa950f) (w 0x2a2e06687cb1169 0xb8a3ffc7ff0b99 0x107425042e38baa 0x2a361ae80388bab)) (q (w 0x1a56427870f0d29 0x1a2e427868b0d31 0xfdc0c880c30d1d 0x1a660068a548d1f) (w 0x162e25c84b70b15 0x2232387c00b03d1 0x4f2427c66f08d6 0x1ffa09ec00f001a)))) (q (q (q (w 0xbbc17c47ff821e 0x135428c488d85e6 0x2a3e0c3826894ab 0x2a4635e810f0e8d) (w 0x189e31386990599 0x2a4e23a84710c3d 0x12ce25984b10a8d 0x22c254ac0bd11c5)) (q (w 0x7444f54a97946a 0x2a3e0c58a8e9533 0x26c254dc39710d9 0x1d1254ec51303ea) (w 0x145a54fc76f08d2 0x86c3fa4aa18766 0x1c4638886b28feb 0x113a359c46b0d65))) (q (q (w 0x14da551c11d06c2 0x4340aa4aa585fa 0x2aa618f89b6954f 0x1ec623587b112e1) (w 0x1d42555c3a50a2d 0x1a64253475189fe 0x145a253c58b146a 0x107c3524aad945a)) (q (w 0x2a960cd8aa4955f 0x1f4648d87d10eed 0x1da437387351285 0x2a7c31949438e86) (w 0x2ace17d83169563 0x2a5a55ac12b08b5 0x2a5e147882913ba 0x279a413c221104d)))))) (q (q (q (q (q (w 0x61a4f3c28b032e 0x26fc38a41879006 0x217451585389007 0x26fe2c9858890bb) (w 0x27aa449c0d31125 0xfae29f882907d6 0x6de45881b713d5 0x1ad63c387770d69)) (q (w 0x2a3a183c195060d 0x1cfc39e49eb86d2 0x28ae03c815c8e7f 0x82a4f1c53f13c5) (w 0x92c347420b83f2 0x2a9601b8aa48d1f 0x279a302c56b0c09 0x8ac40f49e7806e))) (q (q (w 0x14de0cd8536903f 0x27f24fbc12f13ed 0x8ac3ce49fd864e 0x23a60ce88e88f3b) (w 0xe024f3c53f13cd 0x284c37943818456 0x62230cc6190c36 0x1cca509c0e701c2)) (q (w 0x1a62399c319123a 0x197429a4ab783e6 0x67c2b387d70b1a 0x65c1458a989573) (w 0x138254cc54110d2 0x1e1a270c7fd0cb6 0x96c16247878182 0x89c520425b8b26)))) (q (q (q (w 0x1ae408a87429483 0x186c20e86189577 0x62a30cc6e50dbe 0x107438b461b844e) (w 0xc0c146df8e26 0x95c0ac82c28307 0x26a40f982010406 0xc5c142881f0456)) (q (w 0x1b9637d815990ca 0x8ac4d480751081 0x1bec0bb8317050a 0x29cc4328a590dca) (w 0x1c4e14683168dcb 0x95c52088cd0585 0x26a40f982010dca 0xc5c142881f0456))) (q (q (w 0x29cc38988650df6 0x14043b446e594b2 0x1d40bb47698ede 0x1a6c43d8a829083) (w 0x1a8433f86a30d22 0x15c42cf80c10196 0x1f74324815702aa 0x19b4332866b0ba6)) (q (w 0x1da41b985290a96 0x21040b68a7d139e 0x80410180631366 0x8ac4d484eb03e6) (w 0xc5c1388285103e 0x1aa443286e50df6 0x15c652c8a730e26 0x208c100815b1451))))) (q (q (q (q (w 0xc541158a31035e 0x27ec2e5876882b7 0x2f407880a102ae 0xae428b826709d6) (w 0x22403889cf056a 0x208c4f6820100c6 0x8ac0bb8a31035e 0x29cc52c86fb02b6)) (q (w 0xb941748315059e 0x34c30c40718ae2 0x27a415a82671396 0x8ac51881af0402) (w 0xba418a82cf0df6 0x15c45398a5900e2 0x56e508881e80e3 0x167e428881f03ea))) (q (q (w 0x29cc2b8831500e2 0x26a40d7894c8b97 0x172c17b82fb0c33 0x296403886fb0456) (w 0xe2038ca730ae2 0x68428c403985b2 0x13c1b58a2d1112 0x95c2b584f30586)) (q (w 0x8041018595142a 0x282c4d481e104b6 0x5cc0b78865062e 0x187212bc22b02d2) (w 0x272c4228889145a 0x80426a82b504ce 0xb9c51881af1362 0x5cc0b78257062a)))) (q (q (q (w 0xed212dc22b02d2 0xc9c416888908aa 0x28b428c86230342 0x16542b682c38456) (w 0x204450a825f09e6 0x219418b8a0b1352 0x96c115817302de 0x1c452c81690df6)) (q (w 0xc542cf425f94e6 0x5bc37d825b04be 0x1c652c8a7300e2 0x1a9435c87870da1) (w 0xc5a0b7c73b0e32 0x7444a6425b8b3e 0xb664d8815b04bf 0xed635c85010d75))) (q (q (w 0x11563a185010e89 0x204100825d0e71 0x76415845719032 0x65c53242b18406) (w 0x172e08682ae8b3f 0x15ac279891509b1 0x1654556851902b6 0xa2c183467f945a)) (q (w 0x28c40ac4307832e 0x566115820d0516 0xa3438982b70f91 0x1d4411420d81be) (w 0x5dc2a081590cfe 0x296c0ac8595041a 0x56653980710a82 0x28c415b81af04d1))))))))) (q (q (q (q (q (q (q (q (w 0x29042b8420d862a 0x207c0ac8ab70406 0x219418b82571416 0x296c2ca822b041a) (w 0x1c41fb854114e6 0x80c02a8a0482b3 0x83607587f30106 0x5dc54c80890a31)) (q (w 0x7cc146825d0406 0x83416c825b1412 0x296c0ac8307103e 0xb0a044ca7300e2) (w 0x15b416c8a0909e6 0x207c10685410b2a 0x296c0448173060e 0x2260ac807114e6))) (q (q (w 0x1e6c19783c71379 0x80c12e8a990a32 0x2acc0f984f31412 0x8ac2b682d912ee) (w 0x56404485410b2a 0x1c65398a5b00e2 0x15a429b8827094d 0x1c434182eb10ca)) (q (w 0x21944dc8a0c8113 0xbac2c5808914e6 0x59c366408980e2 0x280430c41598abe) (w 0x29cc52d89b90456 0x291a038c0710112 0x78434c4089844e 0x95e0d789e8841b)))) (q (q (q (w 0x96e2e784bd0cd1 0x99a145c0e50fd5 0xa3611380e113ee 0xade11380e50cad) (w 0x15d2161c0df0e71 0x179216cc4690e62 0xcba183c26f014e 0x62218ac3350f7e)) (q (w 0x129e16482c7044e 0x1042279c0df14c5 0x10741b985378a82 0x13cc349455f882e) (w 0xb0c34944f3813a 0xe4c32188c88587 0x18c422783310c72 0x162e2cc835f0ae3))) (q (q (w 0x191c308877b0a15 0x1424374450b8c9a 0x142628584a50a1a 0x63c0c980f7054d) (w 0xfdc2a082c3151e 0xa9e3598722831f 0x129a285c48908b9 0x1fca286c56905ea)) (q (w 0x16ac15840e181c2 0x224412d87d28563 0x64021884684b7 0x1d943bb844d0a9a) (w 0xb442e986390ef6 0x1934321864705a6 0xa0408f84a10f5a 0x113c28e84c48c63))))) (q (q (q (q (w 0x7641af83310566 0xe5c10183910726 0x192418984a503f6 0x18442d586390ca2) (w 0x153433686630cd6 0x170407e444f80c6 0x12943c2864d0a5a 0x12b403280350742)) (q (w 0x187c31585af0b6a 0x13242ee85d70646 0x1ddc00c844f0996 0x119c140811f0eca) (w 0xcba01ac63108ca 0x15041e2877f11a6 0x1de03b879281fb 0xe8639485010e55))) (q (q (w 0x255a1e2c46b0769 0x2474224833106be 0x1284321862f0c72 0x206452d444f877e) (w 0x132602c890a898b 0x1ae215bc2b7031d 0x250c023850d08d6 0x1b9c39a873b083a)) (q (w 0x1bec15b85050a06 0x1d8a023c4c500e2 0x138448e851f0982 0x190c322862f0cfa) (w 0x11a429483bf0942 0xdca15bc3730ed2 0xade15b84cb883a 0x16e414686c30005)))) (q (q (q (w 0x125c18780cf04e2 0x8453c84a7059e 0x2474089810f0222 0x184431788a10e66) (w 0x19343218633077e 0x92c2508373076a 0xadc1d08569078a 0x14340388047098a)) (q (w 0xe26584c5056e 0x33e3b484690b4d 0x104420983c90f39 0x3942a080cf082e) (w 0x21a43f1808904e2 0x63c07288f9035e 0x1c402380030a82 0xe22a84c514e6))) (q (q (w 0x11e369815f0d4d 0x1404368815f0d49 0x12941cb8895008e 0x174c32186630eee) (w 0x107448d86370c5e 0x1ec18d8570808f 0x1b4c06580c7023e 0xee01d85010dd6)) (q (w 0x1b4408f807b0b15 0x11c05e87ef0076 0xefc2358467076a 0x107453083a1089e) (w 0x9fc542403b86e6 0xedc3bd8a0e808f 0x4463bb811f0b9e 0x1a92089c6d30d4e)))))) (q (q (q (q (q (w 0x44c28086d10222 0x4461d080bd01be 0x44e3b78a9f12a5 0x1044318877f0d4d) (w 0x47c45083b90786 0x1cdc3ae875b0dd6 0x53c025820284ff 0x11ac1da80bb0602)) (q (w 0x3413f828d88c6 0x19143ee81131372 0xe5c1d28853094a 0x1ec280875d12a2) (w 0x11a429484e28227 0x1dfc0bd43b785ae 0x127445083b90822 0x341468759023e))) (q (q (w 0x19141db87691372 0xecc1d28853094a 0x1d643b18951072e 0x6bc4e7811f0226) (w 0x2c08885e500f6 0x29cc01d80770a82 0xe840018a6114b6 0xa1c467407780e2)) (q (w 0x78c26486990766 0xf441f381af0406 0x1ec4c5855f0bca 0x1d74353811181be) (w 0x105c2a0800b0a02 0x4443ba4113884a 0x1dc20b81130eb2 0x1274038803b0a82)))) (q (q (q (w 0x29cc52d80030016 0x1de400832e8077 0x4463ba85010d4d 0x44e29482d705b1) (w 0x19c2146c3a10ed2 0x247419882d99246 0x1f3c32184a5072e 0x18c3b285cf0dea)) (q (w 0x1b4c1dbc11f0b16 0x29cc52d850101c2 0xec53c8a61083a 0xf0e0018373077e) (w 0xf0c07083b70da1 0xec5308a79077e 0xdcc20e8a7314b6 0x44c37943b78006))) (q (q (w 0x2432089c6dd0db6 0x151c2a584bb04e2 0x190c323867d0ef6 0x1c7c23485290942) (w 0x394038828d0e32 0xcac1d28076851b 0xf161c482028787 0xf2401a841511a2)) (q (w 0x3f4197846b0d4e 0x262c36983c304fe 0x1d6c3ae873701c2 0x22c28385010dd6) (w 0x1c42a083a101ca 0x1a3426b859e806b 0x10441f680a90446 0x262c1e1832f0792))))) (q (q (q (q (w 0x7ac53080350eb2 0x29cc001828d1372 0xec0c780e50a82 0xd61db807114b6) (w 0xe84234852914b9 0x3f613880710ed2 0xa1c13fca690d19 0x298407e89b90222)) (q (w 0x29c1838a47035e 0x39401a84250abe 0x1c41db8541031e 0x296c01d8003093a) (w 0xa0412d400394e6 0xee0d78200806b 0x129a001c00308a9 0x1c41d040fd928a))) (q (q (w 0x2c1b4898e84b7 0x6bc0ad428d8ad6 0xb3413881e104ce 0x29e411380a1123e) (w 0xb3c539825b08ba 0x96e001856b01fa 0xb3c12d84631269 0x1da4001856b01fa)) (q (w 0x96e0018a5b051a 0x9fa133c5010d19 0x24d43b443079376 0xb341108306876f) (w 0x63c12b81e500a6 0x118c22e845f079a 0x296c07e82cf076e 0x96c001856b00e2)))) (q (q (q (w 0x118c294852284b7 0x14c230845f0772 0xb3410b8221060e 0x8862b5825703ca) (w 0x1da2145c5410515 0xdcc145818f0442 0x1c452d80fd059e 0x107420b80030ad6)) (q (w 0x161c1a0422184b6 0xcbc4298a5484b7 0x96e115825a860f 0x29e41e58307001d) (w 0x96c22e865d0f9a 0xbbc3fd8541051a 0x88452d89b901fa 0x88653980030ad6))) (q (q (w 0x14641ae835b0209 0xf2c04d832f10a6 0xda4008828d8142 0x14043ae86a706ca) (w 0xda41468a78860f 0xc1c3ac86a506ca 0x9c4140845d08be 0xb5c1db891f08c6)) (q (w 0xa361d0876914c2 0x16641c883c710a5 0xd0605388ba860f 0x1d74183c07b060d) (w 0x1d64183435b8a02 0x116c1a08a8f06b6 0x7d40a743078b26 0x29440fbc97703ee))))))) (q (q (q (q (q (q (w 0x1a9c4f580b11126 0x3a1a0c5930a02 0x27ac058889303ee 0xc1c1a087590d4a) (w 0x9c414083b50b3e 0xedc48f846308ee 0x164c1d08a6105ae 0xc1108a5b051a)) (q (w 0x7de3b4807114e6 0x21a420983c70f39 0x95c08880df0abe 0xdcc2a0828b031e) (w 0x7dc20b841d084a 0x29cc24e807114b6 0x22a431241f78006 0xa361c9833300c6))) (q (q (w 0xc6437387190da2 0xfec1fc80210662 0x1d40bc43078772 0x29441c983010683) (w 0x16341e5803b10a6 0xda42938a7903d6 0x1f3428084c10a3e 0xc0619883b90ace)) (q (w 0xcbc429833d0519 0x1b441b48a790796 0x843f983010dce 0xfe405e83190662) (w 0x174c317867d07f6 0x15041b9864d0c86 0xee43e6845f0ff6 0x86530856708ba)))) (q (q (q (w 0x15041b9830107f1 0x412146c3b90ff6 0x412180c34f06a6 0xe4c03a882d0072) (w 0xa0435383198602 0x19f441c434f84e2 0x215c1fc828d097a 0x38401d832f069e)) (q (w 0x7ac05083cb0136 0xdcc280836914f2 0x1f3422f87fb0a82 0xe842b3845d0772) (w 0x1dec1ed81c8851b 0x17842e785d70caa 0xee419983070c42 0x1a920e4c7570e6a))) (q (q (w 0x215c13882810632 0xec197833d0392 0x2841e5809b01c2 0xa341b48a7903d6) (w 0x1284252839706de 0x141c24e83a10042 0x1fec2a08373083a 0x159c3e6845f08ba)) (q (w 0x159c11080710cba 0x29cc52d81f71372 0x1fcc4e740218006 0x9240558147021a) (w 0x6bc13182651352 0x1f5c46d85811412 0xb5418782710456 0xe8453083b504b6))))) (q (q (q (q (w 0x172430884890ff6 0x8423184a10c9a 0x1fec2a08373083a 0x8840fb8a5b1372) (w 0xe0018a7300e2 0xed2010c8530719 0x1da41d081c985be 0x1da20fbc6c1076e)) (q (w 0x4a40fb41c98392 0x11520fbc00300e2 0x33c22a4221856e 0x8840c7808904e2) (w 0x266a044c07103ee 0x296c001818f8016 0x884279853683ef 0x107420b800303ee))) (q (q (w 0xb0a0fbc089084a 0x7dc05283d3031e 0xc044841d084a 0x11a4227408994b6) (w 0x296c1b984550ed2 0x7de044856d0f4e 0x1074110c7a706e5 0x7de044856d03ee)) (q (w 0x291a089c1130dc1 0x115406782b704e2 0xc03881130146 0x157a044c1f70112) (w 0xdcc16184f3014a 0x7dc044841d084a 0x4ec53c40898006 0x296454040cf8272)))) (q (q (q (w 0x7de005811380aa 0xed4294880911b9 0x49c3b48a610742 0x7de06781f714f2) (w 0x296437d806d02f1 0x127402a81350256 0xdcc1458a7900e2 0x2240fb8417083a)) (q (w 0x25c2036c00300e2 0x113c1b9408980c6 0x165437d846b0a82 0x4a422a8a59076a) (w 0x1b40018a790ad2 0x22841df83728257 0xed42ca846b0a82 0x4ac092856908aa))) (q (q (w 0x4ae0368003020e 0x107403685690441 0x33e00180cf0256 0x33c0018113027d) (w 0x4ac0918a788257 0x44c0a0412b8006 0x44e06780030256 0x2964095c2030df5)) (q (w 0x26e4041849e827f 0x274051800b0cae 0x29842cd83b48283 0x4840a0837308aa) (w 0x2942af806d14e6 0x33c0018113013a 0x5064cc85188243 0x1d944e741f785b2)))))) (q (q (q (q (q (w 0xe5c252864d0ba6 0xefc2c5806303ee 0x41c1b9845514c2 0x33c09080a50abe) (w 0x29cc0018113013a 0x6841e285188243 0x1bec4dc826f03d6 0x4842a0841514b2)) (q (w 0x2c051809d014a 0x1b40018a730226 0x13c2cc40a3819e 0x1bc44e740a580ae) (w 0x128432685d30406 0x486180833a8227 0xa1c09083410725 0x140401a86a68243))) (q (q (w 0x1a94468816e806b 0xdcc24e8121006a 0x1f340078099013a 0xe84093811308c6) (w 0xec2b3810700e2 0x1bec03689b903d6 0x273c53980cf14b2 0xc0528a790262)) (q (w 0xe1c10140358146 0x44c231895b006a 0x29453c81eb0262 0x41c52c86fb1372) (w 0x159c0678a730006 0x1fea001c06d0146 0x1b400180358a82 0xd41b940038146)))) (q (q (q (w 0x1b40518003083a 0xd62b3850a8007 0x22e2036c00314f9 0xd9421b40998766) (w 0x33e2b3865c8147 0x2602089c1351455 0x14c1c941218106 0x2c09d898e82df)) (q (w 0x109c216807683ef 0x98e25a85188443 0x217a110c3af0441 0xd9443c428b879a) (w 0x7de1b481f6851b 0xe3a15bc68f0d95 0x141b542c388a2 0xc1e16f88348603))) (q (q (w 0x1c0a18cc75f065d 0x282428b43338d16 0xac0138412867b 0xd0608f844a8057) (w 0x192a1a7c7770c76 0x134c4ec435386fa 0xe3e1498a3286b7 0x22f21dbc0dd1109)) (q (w 0xc943c143c59166 0xf6e08788fe87a3 0x4a409281891199 0xc3c16789ac8253) (w 0x270c072818887f3 0x2012137c54104de 0xebc28b88ad06f6 0x24dc2698930882b))))) (q (q (q (q (w 0xdc0cb84d3053a 0x64415b86c4884f 0x241c13180a28323 0x1c2a051c42f075e) (w 0xade39d86d1134a 0x2a5c4588239036d 0x8e623c84a8836f 0x21aa014c0290371)) (q (w 0x10b64fe80a308f2 0x1c2c38c821b056d 0xa7414b89a8856f 0x8041ac8202853b) (w 0x54c3bb858286b3 0x4f609e86268897 0x15a4175829711e9 0x1f94106444f936e))) (q (q (w 0xbac4eb844f052e 0x88c523420d936e 0xa5e072881a8447 0xc82227c0ed1281) (w 0xc862b1856109a2 0x3c2228c227147d 0x185223cc0050016 0x185204ac3d7012a)) (q (w 0x62a047c3dd011e 0xe520c5ca7b00f6 0xbc422843d7905e 0x11463a4815c87bb) (w 0x2a2a24bc03107ad 0x1c4224fc21b021a 0x1632253c11f021e 0x14fc48144b5847e)))) (q (q (q (w 0x340048a248977 0x1403d8a1a897b 0x286a260c1e703d6 0x13160f486ad000a) (w 0x15942c9850f1399 0x134440344cb8ac2 0x138628b851909de 0x19c2271c2070df5)) (q (w 0xc0448344f386a2 0xc0633888eb133a 0x140e2c885570f31 0x1972199c6950665) (w 0x26fc2ae450b891e 0x14764e489a88a1b 0x15742b285930969 0x147e2878a510a62))) (q (q (w 0x229a291c69d0f99 0x14b62c8858d0b26 0x14de2b2859313b5 0x13c44ea853114cd) (w 0x151e13185110aba 0x134c13184f114cd 0x296a2afc5170a8e 0x134c0dc87e3067a)) (q (w 0x157c29885610512 0xd6452d45638a8e 0x158414485470ae3 0x66c3f181eb0a62) (w 0x1f5c52745478abe 0x158c00285468abf 0x158e37e89968a8f 0x16062a3853d09c1)))))))) (q (q (q (q (q (q (q (w 0x29e22c1c08314b5 0x160c09f458b801e 0x166e4cf86d88b07 0x8fc0f585710ac9) (w 0x293c131800911e6 0x169e278852f13aa 0x90c0c983cb07e9 0x293c4ea85a70b16)) (q (w 0xcbc3eb83690a5e 0x166c278853f115a 0x98c2a3853d0cc2 0xc6a0c9c5811222) (w 0x19402f808d0a02 0x5240a388bd0032 0x205438b844b12e2 0x1d3435b86cf0d0a))) (q (q (w 0x128c371888d0e82 0x1bd431c85c30c92 0xc3c304860b0c1e 0x1d3a02fc2cf0742) (w 0x128c046c74d0a02 0xe820a4c60f0c92 0x1b6402f4243861e 0xe941d5839701ba)) (q (w 0x17e0c983b3075e 0x33439184a711c5 0x1c9438187210db2 0x3762b787270d92) (w 0x1c5c36c81670ff1 0x223436788590e96 0x183c2fd86490946 0x14f406e830f0c12)))) (q (q (q (w 0xe5c2a2805f0a7e 0x64c1d783a50756 0x99c28f405f859e 0xc3a06ec4f10b0e) (w 0xc0c3d582f90f5e 0x374167839700be 0x9fa02fc193075e 0x1b6409e41678606)) (q (w 0xeac18285690456 0x14fc2b8413d874a 0x214c289852f0ac2 0x59c09e819d03e2) (w 0x64c02f827101ba 0x1c5c32086b680bf 0xb541da40dd8e4a 0x9c453082430742))) (q (q (w 0x14bc2b484cb0292 0x6742788853139a 0x9fc1d783ab072e 0x1254297852c827b) (w 0x1f920a4c3ab10a6 0x17c09e81490d3a 0x135c52d405f8326 0x11543ff8372827b)) (q (w 0x8140318157076a 0x157c09e88f5098a 0x6544e783ab0292 0xa840c881cd0b26) (w 0x21c429e84d30aca 0xd6c0cc88530a5e 0x81437a88a4827b 0x296418786fb0c12))))) (q (q (q (q (w 0x4f416782678742 0x9c40e682a10322 0x14bc43885650a7a 0x134c1ad89cf10a6) (w 0x17e0c9805f0332 0x1c5209ec4c10ae1 0x14f409e41998896 0x15842b2853f027b)) (q (w 0x66c298823f05de 0x66635a819885f3 0x6644e9883f114d 0x174c29888e3020e) (w 0xc161cb84a30c9a 0x2f40c8853d10e5 0xc6c182808c8637 0x132c1f182990512))) (q (q (w 0xbe40a4855f0a5a 0x67c29889cf10a6 0x64c1d783ab00be 0x52625c85d880bf) (w 0x99a14cc5370ac1 0x9c416782a3039a 0x182412142a3847e 0x75c17981990dea)) (q (w 0xb3c15182a102ce 0x14320ccc23f04e2 0x75c27881f10ae2 0x6420b3c16708c6) (w 0x59c43882a10a7a 0x59e4e7823f0332 0x734150819104cd 0x9c452c86fb1352)))) (q (q (q (w 0x226445389cf0a7a 0xebc1d281670b36 0x14b414c823f059e 0xa9a0b3c4630292) (w 0x218206ec0dd061e 0x297c52c86fb00c6 0x11ac36641918dea 0x64435586cf0333)) (q (w 0xc0c40180dd0c12 0x1b642c4856904fe 0x59c29f835b114e 0xb3c1d783a50756) (w 0x14b414c823f04e2 0x118c29184630292 0x159202fc19300be 0x8fc1778561027a))) (q (q (w 0x264c49c822b14ce 0x160a06ec5870b0a 0x264206ec0dd03e2 0x140528a2b01fe) (w 0x7344ff83d6827b 0x1f5c2658205027a 0x1654041853d0292 0x131209ec3ab1272)) (q (w 0x273448288a70a7a 0x3742c1813d0292 0x14b206ec22b0756 0x13c428e413d8292) (w 0x8fc2ca85510b12 0x296c04181490532 0x37611580dd027a 0x25a44fa800507ad)))))) (q (q (q (q (q (w 0x20c0a4855d040a 0x159c2c98a590df6 0x27440be413d81ba 0xebc1d98a5b1352) (w 0x229c1ad869d0756 0x164c2b082930512 0x17c0a4813d01ba 0xb9418b40dd8326)) (q (w 0x52623484a0827b 0x28820b3c77902a9 0xb9c4d64191847e 0x7ec129419383c2) (w 0x80c014820083af 0x71e0e386528053 0x8fe28987011361 0x20c4bf81a10409))) (q (q (w 0xb1c32782c48487 0x15dc26e844c84cf 0x8fe53b823e84ff 0x26a214ac295062d) (w 0x13ca14cc2f105da 0x100c16c42a1864a 0xa9e2b188ac8547 0xb9e20c841b0c3d)) (q (w 0x21aa178c6631129 0x25b425242f990f2 0xe743f04305883e 0x2a44226431b8732) (w 0x1ff4231847d0e8e 0x24dc49e435b8b9a 0x394076861687eb 0x7d42c384f881cb)))) (q (q (q (w 0x112e29f807081db 0x17f43ee84df0559 0x4f6142813c894f 0xff4142c6291099) (w 0x131604189588973 0x1e4c10181e50981 0x20c1448a27098a 0x25a410244c18336)) (q (w 0x132e0418005098b 0x7aa262c0830989 0x258451189f508a2 0x115c1b544518106) (w 0x8144fa86ff072a 0x132c2628451074a 0x130410185950106 0xc3a228c19b0106))) (q (q (w 0x6fc0e2824f0556 0xc3e04e888a8557 0xfd21c0c2130701 0x24b407843f58a7e) (w 0xafc10344c5885e 0x98452c86fb0b2a 0x186c29f8259148a 0x1f0c497821484b3)) (q (w 0x9642ef8a5a842b 0x13142b0425984c2 0x1316202833a84c3 0x268a265c4fd0eb1) (w 0x30c1fe44d3883a 0x78414e831689af 0x13ce1018a3109bf 0x2672106c5690419))))) (q (q (q (q (w 0x6bc51a4405880a 0x1436136826b0fce 0x260c2bd824507d5 0x1c41478317013e) (w 0xe4a04fc44b0b2a 0x121a1bbc39506ee 0x112c038828f036e 0x112c2138070836f)) (q (w 0x6de04f81b707d7 0xabc1a0851b0ae9 0x17342fe87fd0fba 0xd062348765023e) (w 0x280a243c28f00e1 0x1d41c9451d8ea6 0x4042628a2d02ee 0x9ac26884c11196))) (q (q (w 0x64412282f7036a 0x121c18b8a6b046e 0x412080c0710896 0x116c1f988cd013a) (w 0x15b451c853b11f6 0xe941c384431196 0x20428b8aad0072 0x21840fa87df00ea)) (q (w 0x4044d48ab303e2 0x147422580710b2a 0xfac24383170456 0x8ac0cb86188073) (w 0x14fc2168a6c813b 0x7d404e851d02b6 0xc5c01c83af0a2e 0x27c0db822b090e)))) (q (q (q (w 0x27609e8a368073 0x96413481af036a 0xa3c41487e70a1a 0x1a0c01c80710a7e) (w 0x40612c826c813f 0x4f6147853f13c6 0x277452189e70139 0x14fc1478829027a)) (q (w 0xe6038809f0072 0x2622038c4850bcd 0x404134409d94de 0x1fc0ae409f8a7e) (w 0xc9c1e3897280ff 0x4f629e85d08203 0x4dc03e80e702b9 0x6cc148809e80fb))) (q (q (w 0x64647580dc82bb 0x113a0cbc4b7156d 0x15a443741b38a82 0x6de01b80dc836b) (w 0x224a122c56b113d 0x12140674269850e 0x9ae2a08296819f 0x1c2136c3570541)) (q (w 0x8ac1c040718ace 0x4061968100850f 0x77a147c7e51399 0x12c40e341818302) (w 0x77e0418a18838f 0x25214bc4ef0a05 0xbc2024095863a 0xe2a280028543))))))) (q (q (q (q (q (q (w 0x2920fbc56b03ed 0x1dcc0aa40a5800a 0x20f2034c0690412 0x1f7c37d41f583ea) (w 0xc7642b83fa8413 0xe42196c41d0cf1 0x1a7a1abc6811232 0x23f42c443818182)) (q (w 0x101613c88ec87d7 0xb820c5c18b040d 0xebc26442e18462 0x112e3c584a2885b) (w 0x113e38580cd0da1 0x6a60d181a909c5 0xfa61f482131255 0xab402281ed0301))) (q (q (w 0x5bc43b4045855e 0x5d20b7c33510a6 0x28c11c4175871e 0x1ef4265831883db) (w 0x292211cc48f0916 0xebc13187bd06a2 0x235c368426394e6 0x19c218cc7430d72)) (q (w 0x98c23e848f075e 0x1b541ad8970871f 0xc6427e86bd0e8e 0x258423e849308c6) (w 0x18c1c6835f0d06 0x98c11c83a90726 0x21243b64239871e 0x54a131c72b0e1a)))) (q (q (q (w 0x1df43fc43198f52 0x17bc2e685fd109a 0x13c4539435b8b9e 0x8e417985690b1e) (w 0x90612084b4871f 0xea63848a8b0d9d 0x28aa242c345011d 0x20437d448790fa)) (q (w 0x123e0ea8a8c8917 0x296a249c88114b5 0x14a419644b1840a 0xdf41bc88aa896b) (w 0xdf6013884a86f3 0x27a2260c85305b1 0x7ac4d8800512d2 0xc5c4f0802903e2))) (q (q (w 0x73c00181b88a07 0xbec00741cf804a 0x2abc3a642f785ee 0x14360f8835885f7) (w 0x14760ca81e10051 0x26a228fc0391362 0xa561158a31052a 0xe4291c1e106b1)) (q (w 0x1d3a296c56f0a3e 0x11341cb84dd0946 0xed4275810f0a2e 0x1ff43ee86430aee) (w 0x15bc3aa85cd0dea 0x25c41da444d888e 0x18c16789cf089a 0xa540e989ef062e))))) (q (q (q (q (w 0x147c0b2816b0a5a 0x199c0ad444d8ade 0x5dc174831703a6 0x15bc226851f0072) (w 0xba440b824285d3 0x90e2b784470a3e 0x278451884df0051 0x15bc11580390486)) (q (w 0x8ac14e815a8487 0x148c2b7851f03a6 0xba62b7851f0072 0xc5c518807513dd) (w 0x15bc28f824305d2 0x19c13d42438456 0x1f2a174c15702a6 0x111e05f88ff04fa))) (q (q (w 0x135a226c27d04a5 0x65412f44218842 0xe5402c83d684bf 0x8144fa839289af) (w 0x20ec25244dd8a32 0x1bd43e7864307fa 0xc6c25244df8b9e 0x183c3e0864908de)) (q (w 0x165218dc8ef05ae 0x1bbc4d8446f8a86 0x5ba28fc039153a 0x23544764523864e) (w 0x119c3f0452d85ae 0x15a4237446588ca 0x83601c820d0a6f 0x8342b48aa50d05)))) (q (q (q (w 0xdc17589c48a8f 0x1c3c11e45518ad2 0x154429888f504ce 0x83417585690072) (w 0x83601c85370a8e 0x145a11ec7c50b75 0xc94277828f851e 0x11f623e845c8a63)) (q (w 0x54a29bc3af0721 0xeac16c435b86b6 0x13021d5c4d906a2 0xd4626c832706a2) (w 0x9fa260c9b114e5 0xaba13fc7fd0fba 0x112157c11f05ae 0x1160e2821b04e6))) (q (q (w 0x7161b484831569 0x4dc002833912fd 0x65441845479382 0x1fcc40c89f08aa3) (w 0x4822aec5470106 0x157409785470266 0xc1e13c83068a8f 0x1932091c1230fdd)) (q (w 0x14d2158c4a10562 0x67c2c7858d09de 0x2d605a814e833f 0x19d205dc0bb029d) (w 0x25c41d085cd05be 0x1da41da89cf0486 0x22bc0cb80b50eaa 0xe0c27c84eb13aa)))))) (q (q (q (q (q (w 0xaec160818900c6 0x22ac19d84550106 0x15ac0f48391064a 0x841d284c903d6) (w 0x20f425b832b06f6 0x9fc38640b583e6 0x25c418382df0b9a 0x273c1d0846d021e)) (q (w 0x55a13fc769076a 0xe8424880bf11a2 0x10442228417139e 0x53c04d80970162) (w 0x29f40e9831704fe 0x9bc22a80b506a2 0xc9427c85930676 0x12dc19580210706))) (q (q (w 0x22ac0c481ff00c6 0xafc15d856b0582 0xe444d8808303d6 0xe9426481e906f6) (w 0x112a04bc1f3107a 0x298408a82d508d6 0x26e1d0808d076a 0x109405ac23d01f1)) (q (w 0x1c343a786a704a6 0x2d412941e98eda 0x140438586a50eea 0x104419980bd03d2) (w 0x2ac1f683e70172 0x164c05d814f0c32 0x2d404d8454816b 0x27a40d185990322)))) (q (q (q (w 0xd5c1cb850f0ab2 0x12c02884c9085a 0x79c503800500aa 0x15fc2be84ef03d6) (w 0x12dc04b85690ace 0x7aa025c1f303b2 0x13d41bf85690992 0x12e0f9804b09ee)) (q (w 0x164202ac5691299 0x24cc2c840978426 0x27d44a7883c8137 0x8141d9863d1542) (w 0x84c0db40b580ea 0x6743eb84d10a22 0x155c0db40bb89e2 0x2ec1f581e78a26))) (q (q (w 0x2ee4dc856709e2 0x26a0f4c99f0929 0x1644297819d10a6 0x7a418181b709e2) (w 0x26e4dc84f1033a 0xa940b983d1051d 0x6540cd858f0ea6 0x7a617e803709e2)) (q (w 0x14e419783530b21 0x13c446d819d0336 0x1c7424f86be8427 0x251c366423d8dae) (w 0x5641d48a8b083a 0x1b1a13fc24b0436 0x1c5438b86df109e 0x1aaa147c3730d62))))) (q (q (q (q (w 0x9fc1d48a8b0332 0x8f4147821b02b2 0x84a0acc24b06e6 0x2174208859107c6) (w 0x40c0b280ff02b2 0x1d4c13882a502e6 0xbf40f485930ad2 0x6540cd824b006e)) (q (w 0x3fe04d80bb09e2 0x1aec39588430e35 0x7c414b41038e8a 0x6dc0148443050e) (w 0x9dc3538a590df6 0x6740ca872b0206 0x15a407f809b0176 0x25a04dc24b1372))) (q (q (w 0x67428681b70aae 0x144c28b824b1372 0x25e04d8a8909e2 0x79c28b8909036d) (w 0x25c278819d12ee 0x9e44618548812f 0x94400f824e8137 0x110c4298800803f)) (q (w 0x1d9c35281b70876 0x2ee3ac827904ee 0x135c0c784c50fdd 0x20c3ef8a270ff6) (w 0x2aaa07fc82d1102 0x304182410389de 0x1d0c1808373072e 0x1d64475853f0ff6)))) (q (q (q (w 0x14fc07f86d10206 0x3fc21b874c81ff 0xa043b380dd0206 0x1c2c138830b0eb2) (w 0x13c428940bb8176 0xa44144855b0d1a 0x1d3422186a501fe 0x3fe3ac8103086e)) (q (w 0x1d0c30885eb0abd 0x1d6425283050c9a 0xadc3c884b882b3 0x154c47984510e32) (w 0xe5c4ea85190d1a 0x1c2c04b80c302b2 0x14bc3a680bb01fe 0x244c21b86a50e76))) (q (q (w 0xa1c416844311d6 0x105c54487590206 0xdc3948763036e 0xb3c12240bb94e6) (w 0x8ac265875e81ff 0x5ce440800282b3 0x1ca0ccc36907a5 0x2841ca806f14ae)) (q (w 0x8020cec4010366 0x28403d893f0312 0x8434184010366 0xe40bd41e782b2) (w 0xa04130877083d3 0x2224396881304e2 0x2f427f81e9088a 0x28437d80df0072)))))))))) (q (q (w 0x67420484010366 0x79c1f28063139e 0x22240bd41e792ae 0x255c37d81e70416) (w 0x79e0ce80df0072 0x24fc0c482010109 0x6cc05081e7010b 0x6761ca819d0802)) (q (w 0x7e434183af02f5 0x37e06f83930072 0xc840f3c06d0119 0x81c12e8a73075e) (w 0x37c37d898100b2 0x10240ce839306ee 0x56405084010366 0x1bf))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,100614307520609),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80273610948714),(15,767611684168065468537604784168),(16,1085492868750590150),(20,100067303571624),(21,1108004270018519175),(26,1139531116342124698),(27,139104932995265),(28,1581239),(29,100617059385513),(30,2535548817783202240660741470543901),(34,52174349017583590204059190791487496238),(35,1441218405574451217),(36,11584893080700599877643),(37,16846266539),(42,1139548706179481766),(47,9335174030109896605854),(52,2398346971400487780369),(53,163421989087055435124835434502),(54,136351723864161),(56,139102919508173),(57,80274080784430),(59,9335137994165783757000),(62,8080516178032161185927),(63,87421510402183),(66,522458454719879568840146894982),(68,1288108114616508445),(70,1835104),(71,16617236399593237087901235419493253126),(73,2271877479334687806636249575604240),(74,2028471242300489109506482273075206),(75,139104395567159),(76,132505849176203),(77,4464634540573453680695),(78,8892357587952331227305),(79,1121499123901980838),(81,1121528813467689177),(82,14362566795),(90,9298244480727113891985),(93,16980582502),(103,1139547061341610189),(106,968367938397724810),(110,1139547611097399488),(111,532377995035433088687933620366),(112,824254949747802259),(114,8855405529915917942896),(118,15906611389),(119,609131789255712092908820824210),(126,75564800543959785588080774),(127,986391134678016061),(128,1139531116678127770),(129,16980517069),(136,1117015863091470360),(137,120407194779787),(140,122407096840658888262115334),(144,788217355763269766),(145,788217356501565579),(148,842269348123074694),(149,11409670190),(158,1121530462063755417),(159,1392782),(160,1085485171900735622),(164,1585335794821455960),(172,229),(173,1135043461713854632),(174,1121499123834757255),(179,2398328957551734112270),(183,8892357582454773063819),(185,100617058984033),(186,616559126411297644121320292496),(192,262473513392659557448776220682),(193,1338782651207984607975840436797446),(194,213862125977699),(195,75565981279710533945278598),(196,94018043199622),(197,806240551976616082),(198,14905419600110310195234),(199,11745321099),(200,76473745654666871608803520),(201,1126006022265495725),(203,130304208887976),(204,963886332358312075),(206,64987548240121412233445527),(207,76473782548150619974631605),(208,136355079839911),(210,11437526291494759424041),(212,765690008891220007),(214,10847144907794660253702),(217,118761685704839),(218,1139544860908855483),(219,139104932995288),(220,100066833784966),(221,100067236438150),(226,8412701701392093651083),(227,277330306866150144393750085666),(228,138548934615101),(231,91818415824993),(235,11437233557518913028111),(239,8043744282675560661126),(243,136354475729030),(245,102266125508746),(246,75264524628598618926481608),(250,138554371571901),(251,120410886070411),(253,3288653839),(260,11409809454),(262,139102583791803),(266,76473745677191467688009937),(271,12470404365078758055954),(272,9335137994166656245975),(273,968375087236817043),(276,100067639189650),(282,14020088496554242416693),(283,12953493683),(284,16980386013),(287,9298285045563178573999),(288,1139548159443673269),(289,72846045642423973819949147),(299,100617059377291),(300,1121499123834839191),(301,1139543211708735677),(303,128105588318377),(305,11807033205447031865392),(307,9224218816401005461676),(308,1107986125795041427),(309,972895731307700371),(310,15638151369),(311,64986515114354248252702858),(317,117570471193471488694116358),(322,1544767111539646486),(323,16175046873),(325,990912328974688403),(326,8412728727938801524939),(330,72844901917263208792785049),(332,8412566580757211185309),(334,9187505475537685831852),(336,14564253847),(337,9113777059784046600400),(339,995415378779308232),(341,792375319292005981896594251817),(343,94905288935630121780789279),(344,433321934195562145398305284122),(353,8154447284910452949134),(364,132505782583494),(368,1000293334364073784938147889181),(369,2515266397298923014271456770277404),(371,123314123386405015691821122),(372,963203791195364248658964037649),(376,124528251687765581851271193),(379,8412584596254762442899),(380,8892357587952868188364),(381,1008889886260535383),(384,9187505489283728933068),(386,3579078225699868450838),(387,4612231004564197138461),(388,9298023808193931870364),(391,1126003273486229651),(392,2398346977999168339994),(394,76472970792329436978536602),(396,3394610782210705539094),(397,64470093344386203849763575853694189585),(398,42041906513829067936818363807138512918),(399,9334921798841869369497),(401,14794739153262386675778),(404,9298280544712934490313),(406,4464634536726975143992),(411,132504641192071),(414,1085481871889260710),(416,37782510941168016761806862),(421,127243279833567804797796360),(422,9224398977979896774798),(423,3394610782212584628246),(425,16175046861),(428,128105319882922),(429,7120708955068552134678),(433,14942159955973048975366),(441,1753174),(443,13758939278),(444,14832738439),(446,13959880839),(448,8043465012764586795031),(455,139103321940141),(464,1572928),(465,123709756719309),(467,125358554357905),(469,1117025214377181352),(474,1277980),(475,9187586568372216332488),(481,1139543212178383048),(482,29319845736435871566487583),(491,119860056146058),(493,10551947467966604615705),(494,6899906537418346700947),(500,8892375604000712237256),(506,9298280537012527620276),(508,96723289783476537747054648),(514,11806479223652350386231),(517,9113587888804125139090),(522,1085491219885899976),(528,12618117929805699014681),(531,1121531563320287401),(534,132506252042379),(539,1121521666642092236),(540,1026944424662892697),(543,14057504466034205032536),(545,1121521666105114777),(546,1245208),(547,4464359791307088150553),(550,11437526291493953937430),(551,819742000445841431),(553,14832787611),(554,1785946),(562,117269494288334069109948482),(567,137455598223542),(572,963857191877664907),(573,16510574779),(574,9335178524913632428186),(577,1026942225773822109),(578,136128400686889749762659555718424179056646),(579,114359880827019),(581,9597673518),(582,8412728726288929980573),(583,128102769434758),(584,1490998),(585,1499271),(586,1139536064882999453),(587,981876537518276743),(588,1130522268155568263),(595,126035128903319903525101618),(597,837765749502435463),(598,15089733908562725388294),(599,963884682889781387),(600,1360014),(601,206716307021912),(602,4612231007314788409400),(604,26599578080275080573018134),(605,1121530462130856089),(606,8412526041763293757582),(608,16913334444),(615,13282160193960348811304),(617,12987070844371909402653),(619,119860056383630),(620,136355079848104),(622,1085481871620825230),(623,10589070662788589477910),(624,9335174030110031003856),(625,93469629595694),(633,75264044855605821846126734),(636,138554371711148),(637,1966187),(641,623997044324302609738301358255),(644,4464621025927824416824),(645,9335178537559492665549),(650,132506722082989),(654,102816552444077),(655,9298276038363923882136),(657,1085492868951908491),(661,1693419986251063352),(662,7708108006277486446417067316355131),(664,1139548160853123260),(667,132506252296334),(669,138554908508340),(675,118210050777247),(680,138554639851689),(700,3394610782210705539086),(715,14351864145614343323654),(716,117661301325958),(718,14315123789751604543522),(719,9076635854963142418601),(720,9335178535360469369037),(721,15089887040847405711394),(722,1589839396059447356),(724,3514655),(726,4611978784842518552598),(728,981886983818403975),(731,3350805),(734,3449113),(735,3514649),(736,3547417),(737,3416349),(739,3514653),(740,3547421),(741,11584825526706189361181),(745,3547423),(746,1585333595798208599),(749,3186983),(756,1950154857059180566),(758,11744403495),(759,3449143),(761,3547447),(764,3350841),(765,3383611),(766,3416379),(769,13872496542762679066649),(770,986399381686542483),(771,80273610948710),(776,3547457),(777,14942313105852063088706),(781,842273747645841542),(782,9298276038362313351368),(783,15052993570294320398402),(785,9298276038362313359560),(790,3187027),(791,3383639),(793,3579082731499056455702),(794,3514711),(796,3383643),(799,3514715),(800,1441187618846343197),(804,3514721),(812,227056936566834),(813,3416435),(815,3615971714397513334806),(816,120410886242509),(823,10551947485560401289245),(827,9335178535360402260172),(828,4464634536726975152184),(830,3383667),(832,13557637262),(833,1966254),(838,98967590600806),(843,11437373169657520111647),(844,1026919682631098536),(855,11745435783),(886,122408351372412926619615298),(890,3383583),(891,15033811040),(892,9076779987745552105670),(893,1425454),(895,91819892490375),(898,123315045737123898500644930),(899,9224218816401206624403),(919,74357350617011035043365014),(927,1008923974476578905),(932,9076640353613826449550),(936,131956428505135),(946,1288079525166702606),(948,2064508),(957,3449209),(959,1026940026482163865),(960,3247018815222519611406),(962,4464634536726706651192),(964,2892091),(966,9076825023187707347079),(967,10551947485560669921311),(969,968374535870169230),(970,11437526296992653131814),(971,12765583798204147130397),(973,1108003719860527254),(975,1288059732078305294),(976,2629947),(977,1445688469694595114),(978,4611978784842518511658),(979,16778977463),(984,3579078221848289452046),(985,4612208486566060326968),(986,14352026281799475060742),(987,2580767),(988,29319845686888028321480733),(989,1026944424931451089),(990,1139536065151606984),(991,139102919434394),(993,125359426797777),(994,3383607),(995,4464634531777360658488),(999,3449175),(1000,3357703786015062482966),(1002,2547999),(1003,1139536064883155144),(1004,1396148323769171990),(1005,3579064714900986707990),(1006,3416445),(1007,11745443999),(1008,14315123807345938333762),(1009,16980558011),(1011,106115422945453),(1012,986391133402873998),(1014,7932924192900087103622),(1016,842269348257251467),(1017,96217939001494),(1018,2213875032013177929754),(1019,11745443979),(1020,1414163272303042586),(1021,16980558043),(1024,139104395854029),(1029,837755299443515453),(1030,11141177390),(1031,1134992875118403645),(1036,12550791307),(1038,9335178535359059812509),(1039,136355617013928),(1040,1966183),(1042,837756402579324955),(1045,9076640358562769608851),(1046,16175014089),(1049,1711436585998450748),(1051,611611296259338152540458082447),(1054,138554371571884),(1062,1396148323836420118),(1063,29319808829440772280672285),(1064,9298028310144627318940),(1065,132506453704913),(1066,96216797241383),(1069,9335079442422691348680),(1071,990912328639144083),(1073,134704537428114),(1075,16174882958),(1077,132506252443864),(1078,13873037025297109286968),(1081,74357350617011035043405974),(1082,114362766712991),(1083,132505581207753),(1086,13959913611),(1087,125359158403214),(1088,12282355847),(1089,14631510217),(1091,111063963394207),(1095,1126020317460406426),(1096,1288077324264357913),(1099,37781330205426611837419534),(1101,2066283061724846407694),(1102,4612122915974116999197),(1104,3579082731499056414746),(1105,2066283061724846440470),(1110,117661704470728),(1111,1121520017039089872),(1114,1288077325875011610),(1115,130307229155533),(1118,12765561280205473407007),(1119,986403780672577675),(1120,11437373169657520209951),(1122,12953518141),(1123,9224241334399142174874),(1128,86749319824808420141703193),(1132,61479147827040502342054075154961858594),(1135,14905428604010761609222),(1136,9224214310052061986962),(1137,3579082725447916797974),(1138,9335043413625940902090),(1139,117570471175457090184601610),(1140,1121528812595183789),(1141,1121521666105204940),(1142,1441220604597854264),(1143,1441220604597854256),(1144,9335178535359059812533),(1147,16779256023),(1152,75566276427615165891543194),(1159,1288077325875011598),(1160,136905372598473),(1161,1121528813668958412),(1163,609132998329128193518703132815),(1165,1540281106246066198),(1167,4612231002365173923896),(1168,132505111470283),(1170,833265998367023243),(1171,136903829151945),(1172,2066283061724846432270),(1178,4612231007314788417596),(1180,16779255991),(1181,1666395640982552619),(1185,76170369893575417475563607),(1188,14020966716625669070901),(1189,12214657078),(1190,102266326843558),(1192,13960077451),(1194,986375739837407374),(1195,111063963394187),(1198,4612231002365173915704),(1199,1112509519048122522),(1200,114362498277535),(1201,117661167575191),(1202,914326942295179403),(1203,9113741025488462733480),(1204,128105319817350),(1205,1126003273486385299),(1207,11437733493362508881970),(1208,1288079523287638030),(1210,9076770979995400331402),(1212,98416425255046),(1213,123709823778905),(1214,6863008546769805099142),(1215,981893582163271818),(1216,788210208669253766),(1218,1396148323836420134),(1219,74355800919349513585574022),(1222,9224358442834471370898),(1224,963870386017198219),(1226,8892294524910680924294),(1228,128107467563142),(1232,12617969311018801094687),(1233,1585335794821431325),(1234,3209985700644520189966),(1235,986391134678106271),(1236,1026919682832433320),(1237,842269349062525062),(1239,1126003273486426285),(1240,138554640236716),(1242,123615100178952994481725446),(1243,139101174456504),(1244,139104865886381),(1251,9335178504020361101482),(1253,11745288327),(1255,1294366),(1258,136905372598441),(1263,8154442782960093036678),(1264,138555177181353),(1266,9187577559522083152025),(1268,11745411211),(1271,128104850071694),(1273,119860257472650),(1274,128106460790951),(1276,75564800543955386132258950),(1284,130304611573926),(1289,824252750724522122),(1291,8043744295868559343750),(1294,1414215499172503607),(1295,6752296548333794738314),(1303,1117020814652596383),(1304,8412584596256037658792),(1306,8412557571359201657000),(1309,990912328102273181),(1310,6899906541816393212058),(1313,609135415000036175628993880199),(1316,16175136993),(1317,986391134476779675),(1318,11745411231),(1320,98967590600810),(1321,9224218816400804126867),(1324,47),(1325,174),(1328,1523770),(1336,1966186),(1337,240),(1338,1441218405574606903),(1340,9799024774),(1342,2031736),(1343,11141234734),(1344,93468891430958),(1347,11342503982),(1348,1425515),(1349,3209985700644520189978),(1351,9076626847211648532614),(1353,123314123386407213708361757),(1354,5571353610007043366938),(1357,13873036977466138828856),(1359,1135026959979126877),(1360,16175169681),(1361,12765628834200420605963),(1363,1288061931101593614),(1364,1139516821147582617),(1368,623987670168147298663145332758),(1369,106115221528733),(1372,76473708761173775380611253),(1373,981870487519322139)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2469397,get4 s2469397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2469397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28406f80530109 0x14e0ce84010366 0x392039ca5900e5 0x26041d986fb09fe) (w 0x28420081b30726 0x1ce02980a100e6 0xf941db806d0ea1 0xe9c1d983ad0df6)) (q (w 0x6cc1c982070762 0x1bc12e84090802 0x1640ac807300a6 0x29ca036c19d00e6) (w 0x14c03783930766 0x6cc204806d151e 0x3c2029c0a10802 0x1b602980a10926))) (q (q (w 0x28403680db14f1 0x1be16184a880db 0x1ce050805307a5 0x18c37b841d0f01) (w 0x1a0c1ca876d10d6 0xf841f184bb1512 0xee405e83cf10c6 0xda44ab89cf08f2)) (q (w 0x284036807306e6 0xc9c19d405380a6 0x101c050802f079e 0xb4258405380a6) (w 0x14c07a806d804e 0x8453940738142 0x5640398407078e 0x214c1be8a78810b)))) (q (q (q (w 0xda41e380a114e6 0x2160ac8073010a 0x6ec03d84d70fed 0x101c029802d12ea) (w 0x21403984090802 0x1ec26b820680a7 0x14c042840714b6 0x9c1ca405380e6)) (q (w 0x1be4195836b14f2 0x1cc2048401080e 0x9e04280a100a6 0x5641e387c300dd) (w 0x1be0cc859880a7 0x39c039c12114b5 0x1ba042c0a1004e 0x3ac042807901ce))) (q (q (w 0x3ca037c0a1004e 0x1b603780a100da 0x3a4050836914f1 0x100437c406f804e) (w 0x1b403784070812 0x1e402c813e810b 0x1bc042832b06d6 0xf4a036c06d004e)) (q (w 0x284013806d01b2 0x1bc1b4807280df 0x9c050806d01ae 0x1a04203896280db) (w 0x296c0138083072a 0x564246402780da 0x14f447580ee80db 0x1554289406f82b2))))) (q (q (q (q (w 0x1e60ac832e80e7 0x1dfa042c1590f79 0x56443940a182b2 0x37e0ac87d681b7) (w 0x10da072c159106d 0x56421c40e782b2 0x3e0ac800e81d3 0x22006c1590019)) (q (w 0x564489400982b2 0x3be0ac88ea81d7 0x110a078c1590905 0x56424a40f382b2) (w 0x4fe0ac878c81eb 0x24020ccc15910fd 0x5641a6419d82b2 0x6ee0ac885a8367))) (q (q (w 0x214a0f4c1590f75 0x5644d4420782b2 0x84e0ac8a348417 0x28c2115c1591485) (w 0x564397423d82b2 0x9760ac8698848b 0x8203bc15900ed 0x564110402182b2)) (q (w 0x9860ac83c28443 0xa3213fc1590629 0x56425e428182b2 0xa3e0ac829c851b) (w 0xa6214bc1590601 0x56404e429982b2 0xa760ac84f2813b 0x64210ac1590429)))) (q (q (q (w 0x5640f6419182b2 0x5be0ac816e83db 0xbda15bc15907d1 0x5640e242bb82b2) (w 0xafe0ac8522838b 0x11320acc15905f1 0x24940f542c38186 0x27840dc42df8fbe)) (q (w 0x56a17bc039006e 0x121407d42f98aa2 0x27a17ec36f01f2 0x66c29f82890456) (w 0xc0654d84a48457 0x2a5406d43038cc6 0x1cd4280873681b7 0x118c1cb80da862b))) (q (q (w 0xc8616a85ca81b7 0x576115815d04b9 0x1e2115c2ed0e0d 0xf1c0dd432f878e) (w 0xcbc12241bb80f2 0x14fc148859e848b 0xcce17d873a865f 0x271a1a6c41f0949)) (q (w 0xd8a109c0090426 0xc542564351862a 0xc8e18a832286af 0x1f821b1c3150c25) (w 0xc5430f437f862a 0xe9e18a85968707 0x26d208cc3150231 0xc5437643a9862a)))))) (q (q (q (q (q (w 0xec618a8704875b 0x239a01ec3150079 0xc5413d43b7862a 0xf0e18a8a9284f7) (w 0xb9a047c315011d 0xc5403542e7862a 0x60e18a818280d7 0xc6a174c31505d1)) (q (w 0xc54232431b862a 0xbf618a82fc879f 0x37218ac56708f9 0x15a440e40dd8072) (w 0x64601b819087a3 0x2532109c5690425 0xebc10a43d38956 0xf8601c8502842b))) (q (q (w 0x4d4089802708c1 0x1a4395411386d2 0x296a034c6d30d12 0xfdc2cc813580f6) (w 0x36a1f1c369000a 0x1e4c22d89cf021a 0xed437d808d031e 0xf1c0e28a6114b2)) (q (w 0x150429b8391040e 0xda41f1837310ee 0x136428a40db826a 0xb241668309032a) (w 0x9c0788051048a 0x117c2a088770366 0x7dc09d88bf1272 0xe41b480db0ad6)))) (q (q (q (w 0x9c4c3405194e6 0x4d63cd838c81b7 0x1e440c816f0d05 0x7dc09d87bf0202) (w 0x9fc09a413b80a2 0x1504080802701be 0x2c4c6846108be 0x4d6028856706d2)) (q (w 0xcd41c983550819 0x11620b7c45301be 0x142a0816f01b6 0x1442b383690016) (w 0x36e09a804f0276 0x19dc04c8a8900d1 0x44c01c858d059e 0xf9403881070df6))) (q (q (w 0x1442b3845911ca 0x1a609a836901b6 0x13c034868101bd 0x1a60288369026a) (w 0x1ec0d987a70149 0xda4028856700d2 0x1a60ca81b880a3 0x78c4f489f50981)) (q (w 0x63c0d985670406 0x14403d836912ae 0x1c6c202876c80a3 0x1c63b7870d0e56) (w 0x2142028c05114b5 0xe9c1bf40998aa2 0x944295821d014b 0x37e040813e81b7))))) (q (q (q (q (w 0x602089c7a311dd 0x1fe415982d105a6 0x86c0aa85cd0bfa 0x1060208180826b) (w 0xd1400a8467011d 0x3ec07c84a1094a 0xfc2f885bf0c92 0x2fc49482511146)) (q (w 0x5408e82fc811f 0x54c3cf84a1094a 0x16fc2d4864901f6 0x146c4504015817e) (w 0xe9c191811d08ce 0xf7c05785b30b6a 0x3e41a480170122 0x36a048c22f01f6))) (q (q (w 0x47400d84670686 0x54c3cf84a1094a 0x16ec2e086f50c9a 0x180c2a682530122) (w 0x23c00a866b0be2 0x167200ac425017e 0x1a4102408f874e 0x2154159406983d6)) (q (w 0x86c22340918f2a 0x1fe43d08a74815f 0x1e542f682b281b7 0x29207cc5f10c02) (w 0xdb402183bd0846 0x22f43cb84a10946 0x16a431f864902aa 0x68c12740a588d6)))) (q (q (q (w 0x76418b820104e2 0x18043fc82b3059e 0x5e208ec21b0be2 0x69446c413b852a) (w 0xf34093845a827f 0x5be03a86fa824f 0x1bea0c0c0510021 0x1f9c09d418f8486)) (q (w 0xdc0b8816b07c2 0x296453986fb084e 0x12740d2c53d053e 0x39400841c582ca) (w 0x1abc4f783170572 0x4ec17c83590e8a 0x64c11f824302e2 0x5ac2c980391032))) (q (q (w 0x86c01e413b8ede 0x1bac3b7813b0e36 0xe4386849d0eb6 0x1aec0e281650da6) (w 0x61c3a2413b82d6 0x81c05283e70166 0x31418b810501da 0x144c28c80bd0192)) (q (w 0x25a408e835b0536 0xf4c08681cf0372 0x1d6c375871b129a 0x7143b681650da6) (w 0x25c0b586bb0b26 0x29cc52c86fb0276 0x25c55480390e1a 0x296453986fb0276))))))) (q (q (q (q (q (q (w 0x1d12076c0390e1a 0x1f8c2b5876f0486 0x2943a2413b8b2a 0x1dbc06480c50ff6) (w 0x43401e811d06b6 0x1aec09d871b0436 0x296453986fb02d6 0x1c3424e875b0dd6)) (q (w 0x1db40b286d30072 0x3b607680a5838a 0x9841d2861d0041 0x10ac052840314e2) (w 0x71407680a10866 0x296025881e8043 0x43c076c16b0d75 0x3341068a9f0632))) (q (q (w 0x59436980390e1a 0x8439e8745077e 0xd3c23580ec830f 0x1d141df81870e36) (w 0x1c34010873d019a 0x61e0b286d30072 0x9c42fe88c50ff1 0x1cf445a8a8b0b9a)) (q (w 0x86c0b286d30042 0x71601c870d0e36 0x1b4c0e2810d01d9 0x1a220e2c71b02ca) (w 0x7404a41cf82e2 0x12e44d084a5067e 0x2a2c4d2803f019a 0x23042f886490c6a)))) (q (q (q (w 0xcfc25240958436 0x11cc1d882e707fa 0x8cc118814683c7 0x2a2c12a81c10506) (w 0x17bc2e685c3019a 0x73a0fbc8b50b9e 0xd5c056814500b6 0x17e40fb821d0432)) (q (w 0x3dc18586eb0b6e 0x1c3445a85cd0b86 0xe640e7405b8072 0x99c09c89aa828b) (w 0x51c16782c7058a 0x85c10c87e7015a 0x16c0fb80130002 0xc8c17385f70b6a))) (q (q (w 0x106414f814506c6 0x11dc20d876d11c6 0x5ac35d89a309a6 0x173437a85c30c86) (w 0x3dc185875b116a 0xe4386873d019a 0x61c2b581650da6 0x840e2820d0ede)) (q (w 0x1a5c2f785c48027 0x1a2402e81ab0296 0x5c414185a30ec6 0xb3c1728a51037a) (w 0x8643f382c7015a 0xc2c3ad86eb042e 0x16dc07b80390e1a 0x16e0b586bb0bf2))))) (q (q (q (q (w 0x1f14487801b04a9 0x8d202ec0cd0dea 0x9540e0828305c2 0x73a0b8c0cd1182) (w 0xd8c0b841ab80ce 0x128c2e781450bde 0x19cc0d58643121e 0x4241d4805b00ba)) (q (w 0x107420d816b0d76 0xc2c3ad86eb0832 0x1b4c07b80390e1a 0x61c2b5873d02ca) (w 0x840e2820d0ede 0x16e2fc8013020e 0xfc1e0801d06ad 0x18bc48789a107fa))) (q (q (w 0x128432686430ba6 0xa7c3b6401d819a 0x1bac00e841d00b6 0x59436980390e1a) (w 0x7600980210e7a 0x9c414f84b50ed9 0x714106876f0e7a 0x231449a403f8042)) (q (w 0x8343b7873d083a 0xfe01f8021038a 0x1bec16389e50479 0x29cc52c821707de) (w 0x17d40b881990936 0xe9c1a8845d111e 0x268403181ab0772 0x17cc31787dd121e)))) (q (q (q (w 0x193432186450ba6 0x12743ad86eb0942 0x3dc01c870d0616 0x1dbc0c3856b0e7a) (w 0x42c0838021041a 0x1db40b586bb0212 0x59436981c5007e 0xdd42bb405b8026)) (q (w 0xb1c05682cf0296 0x17d40b882170432 0x6ac1d383510b66 0x17242f987dd121e) (w 0x128c32686450ba6 0x16c20c82e7028a 0x5ac35d810b0212 0x1d6c375801d007e))) (q (q (w 0x3dc01c870d0616 0x15ac39e81650da6 0x714106876f030e 0x4e00981070042) (w 0x1dbc009847701d9 0x4e01081c5041a 0x761e680e30821 0x1db424e88f70e7d)) (q (w 0x8600986a7084a 0xae24c802b0409 0x49c1c5838509b9 0x103419a80f114e6) (w 0xf435d8181079a 0x1dbc3ad86eb0da6 0x1c3438d821b0ace 0x842b5802b0072)))))) (q (q (q (q (q (w 0x1a9c212876d0a7a 0x105c24e80130e7e 0xf400e8180807b 0x1db429e80210056) (w 0x127420b873f084a 0xd3200ec0130d4e 0x862f883970c92 0x9c402582510a2e)) (q (w 0x29cc21383e10052 0x1c6c10d80c30072 0x1cf42ca87fb0ad6 0xe438680130d4e) (w 0x8f41478316807b 0x1cc18b403f8326 0x16e0f581f103e6 0xdc4f0803f0052))) (q (q (w 0xe401e859314e6 0xe24206403d80a2 0x81c01583c700d2 0x12c28985170ab6) (w 0x159c01c83e10052 0x29cc29e84270ad6 0xae01e805111ee 0x41c0da811d0e35)) (q (w 0x120408086490a4e 0xe5c10384a50f0a 0x13f43b5851f0a32 0x4c353827d0ec6) (w 0xac3b680390e1a 0x1e7c369403d803a 0x13745178063007f 0x174c32484a5072e)))) (q (q (q (w 0x131c2a6866d0cd6 0x1d8c27e876b007a 0x4c353876d04fa 0x7401580390e1a) (w 0xd6412f80a4803b 0x16543fd813b0a3e 0x13f43b585430072 0xac24e801d0ec6)) (q (w 0x2ac200ec0390026 0x30c00e8745006e 0xe438680130d4e 0x26444b2402b8eda) (w 0x250a01ec97f110e 0xac410801d0ade 0x6141e7405d8e7a 0x86c319839b0cbe))) (q (q (w 0x1dbc106871b060a 0xac3b5882100ba 0x30c00e87450eb6 0x1c3400986a70e7a) (w 0x12fc3da402b8072 0xd1400b81cb079e 0x3ec16185d50a9a 0x17042f986430cc6)) (q (w 0x10843ed86370c5e 0x5202ec27d0186 0xcc401e86d3109e 0x1bac015827d00ba) (w 0x743a281f90eb6 0x1c3400986a70e7a 0x74c1d5402b8072 0x1dac01b8519062e))))) (q (q (q (q (w 0xbfc0b68689073e 0xf61cb801d153e 0x1c340318083007d 0xfe00986a70072) (w 0xe441b5892114e5 0x128432685d3007e 0x741cb8951007a 0x73417f8316807b)) (q (w 0x27d417b81b90a3e 0x81410184d70672 0x174c01f8a730072 0x4c01e84a50c9a) (w 0x47201ec02b003a 0x1b4c2a3871b022a 0x193432485d307b6 0xf435d846b0942))) (q (q (w 0x4c35380390e1a 0xae015801d0e8a 0xdc2ca813b0ad9 0x1094539876d0a7a) (w 0x1a9c24e802b0e7e 0x42009c01d0026 0x104420983cd0672 0x4c52d401d80a2)) (q (w 0x128400b82fc8027 0x190c07d8253094a 0x173c37a85bd0bde 0x29d200bc42504fa) (w 0x149c308858d059e 0xae25287850c9a 0x149c29483d10edd 0x24c1ce83ac807b)))) (q (q (q (w 0x7f40df818d05c6 0x94412981ef0432 0x19b430885f304c6 0xf43e3854b0f0a) (w 0x92c3ad86eb0e36 0x1cac284854508c6 0xc0a01ec6bb0026 0xfe2f887c50c92)) (q (w 0x1cac284876b109a 0x198c436405d8026 0x1b4c07f8a7480e7 0x7ec33681570c22) (w 0x1cac28c84c70a9a 0x85c12986f50026 0x24e03987c504a2 0x12fc1b18655099d))) (q (q (w 0x1dec2a683430386 0x94c04983130c1a 0xac1cb80730f8a 0x11d43b787450ad2) (w 0xf444e846b08e2 0x118c3ad805d0e36 0x4c39585090ed6 0x24e2b488f0807b)) (q (w 0x183c3bd86490601 0x1cac284876b0c1a 0x282437d40a58026 0x1ca056c1a303fa) (w 0xe5c29384c30cb2 0x176c015858d003e 0x6fc37d859d00aa 0x86c4c281a303fa)))))))) (q (q (q (q (q (q (q (w 0x1dac01f875b0dd6 0x66c009872b0a12 0x2fc3694073845a 0x41437d8a2f0d4e) (w 0x20b428c835d14b2 0x9040cf8247072e 0x1c6c2b480930056 0x14243b5854500e6)) (q (w 0x1ce05e80130e56 0x145c41e837b08bd 0x4b42b58785072e 0x2a7c40780710a52) (w 0x118c0cd80730ede 0xb3c01e85090ed6 0x98c3958a7503de 0x4c2a2824b014a))) (q (q (w 0x65c10b82ca80e7 0x19f428b8505027e 0x26bc33183970df6 0x4b42b5854b0f0a) (w 0x203c038852905ba 0x294404b876f153e 0x7bc167875b0dd6 0x1514052826314ea)) (q (w 0x1cac284876b007e 0x1ce039824b0026 0x203c038861d1475 0x118c009872b153e) (w 0x16341f9810480e3 0x13bc03b80550142 0x334353873d00e2 0x1bec51786d3017e)))) (q (q (q (w 0x13540ea81d314b2 0x118c28c851703a2 0xb3c2a2824b017a 0x654009872b14ea) (w 0x2b44c2871a80ab 0x1dbc01585910ad2 0xe5c3c285270a52 0x118c01f807300aa)) (q (w 0x98c01e85090ed6 0x29d416785450496 0xae009872b014a 0x1bea01ec23910d5) (w 0xa1448d403f83c2 0x1c61fc86fa80ab 0x1ce0d683510bc5 0x8aa022c30d0089))) (q (q (w 0x3343ec4077824a 0x28606687d08127 0x252a052c10301e5 0x2b64e7844f019a) (w 0x36a071c4b30ec1 0xaac04740ed85ae 0x17bc30482b303ba 0x17342e786f50bfa)) (q (w 0x324062876502ce 0x107405040f79146 0x13ac21f85728143 0x3ee29482d70a2e) (w 0xba207fc5a305cd 0x16742d48109876e 0x83c02282730c02 0xd5c1d841158422))))) (q (q (q (q (w 0x23e16d808e824f 0x49a09dc4230785 0x3fa093c75b0dd6 0x128c2bb837109da) (w 0x17207fc67b0c9a 0x1d3c386841d019a 0x1d603a84dc80bb 0xa09fc8770375)) (q (w 0x124453e80038926 0x16a407c4145811a 0x3e608f80630eca 0x168c032821102cd) (w 0x108c1e78383076e 0xf1434484670056 0x3e41c883970766 0x21dc130807907aa))) (q (q (w 0xb4410d82791146 0x1bac3ad80db05a6 0x69c020402b823e 0x1f142fd87950566) (w 0x15c05c814e8083 0x3d41b58079009a 0xafc4f9404d84c2 0xac07c804d809a)) (q (w 0xb3c057821b0d4e 0x1832015c11f01b6 0xcc02384cd0696 0xedc1e7859d0846) (w 0xcc41e2868700ca 0xe441ca83970766 0x3dc031804d00c6 0x140435287570dce)))) (q (q (q (w 0x2bc52c86fb0056 0xb3c10d82791146 0xb541da82d305a2 0xae22a811f01b6) (w 0x8442fe80490269 0x86c3b281670b9a 0x11c2ce4033823e 0x1040218609076e)) (q (w 0xe441d986890066 0x1d6c375876301f2 0xb4437d82790436 0xd7c08f80db05a6) (w 0x1ac30480468067 0xedc07b85fb0b3a 0xd843ab86e70566 0xac019850109d2))) (q (q (w 0xb4416980c9018a 0x28406d88a306e6 0x9e422a8a59023e 0x29840a2821b14fa) (w 0x20453c402b811a 0x9fc01a8393079a 0x43408083b5040e 0xce52d8051020e)) (q (w 0x80c020c3870a31 0x1741b9813f06b2 0x10e248827914b6 0x17f432d893b0565) (w 0x152421181c6808f 0x182c33283130a96 0x12242c68527008e 0xb3c16882d31016)))))) (q (q (q (q (q (w 0x9e410d856701b6 0xc72023c5010dce 0x12241dc80cd083a 0xcc412803506e6) (w 0x10c2808047020e 0x7ac0b9849104f2 0x141c0a88a5b1372 0x29f402880cf0ace)) (q (w 0xae0468a610056 0xd63e285fb0121 0xae3b4802b14e5 0xd1c06484a7024d) (w 0x1ecc305811b022e 0x3b404d895d0b5a 0x124410d8279080a 0xb5c53e85290006))) (q (q (w 0xe0468a610056 0xc52015c06502a9 0x47c1fd84550772 0x2244060862f020e) (w 0x105c1d782f111a2 0xdcc222823910d6 0x21ac400822101d2 0xc5308239075e)) (q (w 0x10e539876914fa 0xed2023c97b01f5 0xe4c23f8063154e 0xcf412f81a10756) (w 0x1464419867b0ba6 0xebc37d804708c6 0x29f453082d714b2 0xe8453980430006)))) (q (q (q (w 0x10e06f86fa8007 0x552023c8810df5 0x187429b40498b52 0x88a026c3af10ce) (w 0x12c28b40578512 0x1ae218832880bb 0x1ca048c5270279 0x45c12a81c102fe)) (q (w 0x237a039c21b109a 0xcfc011836f06c6 0xff425284a10776 0x24c0e0878101c6) (w 0x1dec2f787cf0c86 0x243c44d85cf0dea 0x1d3a04dc21b019a 0xf6410f40138026))) (q (q (w 0x29f2050c5250a42 0x226c00b827107c2 0x2fc373875702ae 0x2acc03782a4802f) (w 0x1c0d883c70336 0x1a41d2820703d6 0x18c26e8203040a 0x5441b98033002e)) (q (w 0x14408d821b0072 0x5ac352811f08aa 0x29e200bc10d076a 0x278404083170576) (w 0x226c04d84df04e2 0x2fc10d81f9121e 0x1ca037c16b0d4a 0x18c03384dd0042))))) (q (q (q (q (w 0x8605f811b03f2 0x8404d803700dd 0x144352801705f6 0xed422a868702d6) (w 0x4c086811f0a02 0x5e01c8a7303f2 0xed4252813b0945 0x5ac1cb83570ece)) (q (w 0x1a9426e8065034a 0x14043ab86e70d0e 0x19241b9815500c6 0x31406480bf0b52) (w 0x5c1ad811d019a 0xe4539801302a2 0xed200bc0390922 0x1372010c10d02da))) (q (q (w 0x16a40aa80630766 0x124401c8021023a 0xecc03a40218072 0x29cc010801680cf) (w 0x298404680131512 0x86085802a802f 0x292426e81ff06b1 0x5c1d78039067a)) (q (w 0x1bea00bca7314b6 0x13ec009402b90ea 0x1d652686fa80df 0x1fd200bc017139d) (w 0xc5c02882cf1576 0x1f7c13e80690346 0x20c52682df07a6 0x2a2453e8a610d4a)))) (q (q (q (w 0x59400980390a02 0xdc04b801702c2 0x219c26c408180de 0x266041851f0132) (w 0x16c444384570b29 0x1437f803100b6 0x29343ef809905ee 0x5940b080811512)) (q (w 0x16009806f002e 0x16e1d7891103d9 0x1bea00bc169002d 0x79437d406f835e) (w 0x2660ff86fa8103 0x1bea03dc07b0df5 0x206437d40838106 0x2be25786fa8137))) (q (q (w 0x1bea05cc97f0df5 0x25f437d40c19302 0x33e3a486fa818b 0x1bea06dc20b0df5) (w 0x1fcc37d40df93f2 0x3a650f86fa81c7 0x1bea076c9cb0df5 0x265437d40f792c2)) (q (w 0x3ee4f786fa81f3 0x1bea085c23d0df5 0xf4c37d410d83be 0x47652986fa822f) (w 0x1bea093ca4b0df5 0x38437d403b8076 0x3f607e86fa81c3 0x1bea09ac2570df5))))))) (q (q (q (q (q (q (w 0x4a437d413b8fe2 0x4f613786fa8253 0x1bea09fc3590df5 0xa6437d4145851a) (w 0xa601486fa8297 0x1bea0a8c29d0df5 0x62c37d407d80fa 0x59626e86fa82c3)) (q (w 0x1bea0b3c9ab0df5 0x147437d41698562 0x2d605a86fa82d7 0x1bea090c1210df5) (w 0x48c37d416d8a8e 0x5c64a686fa8247 0x1bea0b9c5e90df5 0x19c37d406980d2))) (q (q (w 0x5fe19786fa80cf 0x124201ac0350df5 0x1600b8039000a 0xd405e810701c5) (w 0x28740714017909a 0x16b430480bd0bf6 0xe5201ac2d711da 0x1124031833106be)) (q (w 0x18bc31c815707fe 0x60632686430ba6 0x6163c787b7055d 0x1fe1be85b100fd) (w 0x1ee425187890089 0x21604284a8830f 0x29e2098c13101c5 0x6c039418b879a)))) (q (q (q (w 0x33448788b50236 0x30c02a40738126 0x141d0405584ee 0x1400189ce8187) (w 0x102c0258594819b 0x144091851309ae 0x45c0f589690016 0x25c125820902e2)) (q (w 0x5a005c08314e6 0x20c13c821b0f8a 0xed40af800a802f 0x9e400b86090c82) (w 0x33453080c314fa 0x10d4353400b94b2 0x213446080bf06e6 0xcc22a40178436))) (q (q (w 0x2540aa876506e6 0x1294189836f010e 0x16a432486090942 0xe8400b85f10f8a) (w 0x1bac3ad8a61000a 0x105c52c80670d12 0x2c05d8501036e 0x1d200bc24b14e6)) (q (w 0x592019c9850346 0x19242528087872e 0x273c04180330be2 0x105c5308a59002e) (w 0x92c539800b036e 0x9dc05286a6802f 0x23428081b7002e 0x29cc00283a10176))))) (q (q (q (q (w 0x15435340178016 0x10bc220845506e6 0x140401e84170146 0x141d080bb14c2) (w 0x2e00b800b14e6 0x5e19282b70b41 0x29f44e782790069 0xe8400587690006)) (q (w 0xe5308a59000a 0x62c078891709c5 0x10c0d1810700a2 0x11540ec853d00d6) (w 0xdcc4c287f9076a 0x17ec19082af0f4a 0x2f44e780ad0f8a 0x23b42d680350c12))) (q (q (w 0xb5c52c8a730496 0x141d0800b0ed2 0xce0018a610436 0x2f420b853d0039) (w 0x24c12a831b06e6 0x1bd43e2810908aa 0xc44304811b023e 0x1d6c10d82d711de)) (q (w 0x194024401d8dd6 0x11408a86010236 0x18c0ec81a8806b 0x1bd42fd8157055a) (w 0x23bc00e8609049a 0x1bac3b18689006a 0x86c16b8a590eb6 0x15cc0488372803b)))) (q (q (q (w 0x16a42f7867300e6 0xab430085ff0bf6 0x140410d84db09ce 0x78c07f83fc806b) (w 0x1f3c32183410142 0x400d80230cb6 0x17342e786f50ba6 0x176c31682e9035a)) (q (w 0x44a000c59d0b46 0x6e16b81db041e 0x610d824d0001 0xedc13d8065112d) (w 0x1f5417440238192 0x1674000802304aa 0x1a9434380350036 0x7428086e70eae))) (q (q (w 0x9c410d82d714b2 0x613a827704e6 0x3dc28c89f514fd 0xed423b8187072e) (w 0x9dc3ad86a702be 0xcc00089cf0106 0xc539824b00ce 0x1da400283a114c2)) (q (w 0x51a00dca590016 0x180408285c70156 0x5a43fc8025082e 0x92c0718107018a) (w 0x181a00ec0750106 0x34407c812b00b2 0x11dc00e80d901ae 0x1404352815f076a)))))) (q (q (q (q (q (w 0x44e780830036 0x19c019827104ee 0x296453082d70006 0x143b4808d0742) (w 0x60058a730496 0x10bc45784630a59 0xdcc30486730a7a 0x6e15781850bf6)) (q (w 0x82403f805900d1 0x273c0b180830056 0xc02d84550036 0xe8400587690496) (w 0x298410d8a59000a 0x65398001075e 0xe4ea805d0051 0x2e103866101d5))) (q (q (w 0x30200dc3650721 0x20c02880e90262 0x249c10a8084803b 0x285c1eb4023885e) (w 0x55c3b283808053 0x600084908057 0x1ac077826b00f1 0x2cc08240338a7e)) (q (w 0x34c1fa853b091e 0xa4c07984bb04d2 0x16409540358a7e 0xf602385990052) (w 0x1fb2021c53f0ff6 0xa840a2836700ae 0xe941bb88e90722 0x29cc02181910852)))) (q (q (q (w 0x12940464043808e 0x273a022c6f50c86 0xdcc1cb80450056 0x1fec0c8829701e6) (w 0x18c53084170a7e 0x29cc002805f0086 0x40c00080cd02fe 0x8c270402b94e6)) (q (w 0x29cc3fd802b075e 0x8e00080cd0a7e 0xecc015c03502f5 0x14019833b0726) (w 0x15b402880c110ce 0x29cc06689390046 0x6a01ac001008e 0x8c2b68035074a))) (q (q (w 0x453980cd1272 0x1440238a788037 0x33449c80230ada 0x1401540358002) (w 0x23a402b800e800b 0x1419583a50016 0x11c00d816f006a 0x24e4011856d02fe)) (q (w 0x16c0008a73019a 0x33449c80230ada 0x79a002c00114e6 0x15f4435401b808e) (w 0x99415085110b2a 0x4d424384e30756 0x3dc400836b085a 0x7400d83af0a6e))))) (q (q (q (q (w 0x20c0008a73008e 0x13400d4023800a 0x20c0008a730046 0x10c0db401b800a) (w 0x24e40bf801d0ada 0x14041801b0926 0x652c800114e6 0x28c0f680dd0651)) (q (w 0x2002c3af0a7e 0x894000401b8552 0x8e1778000803b 0x2015c2ed0001) (w 0x4b400040358272 0x11e09b80008087 0x2024c1330001 0xb040004055857a))) (q (q (w 0x16e097800080b3 0x202ec1250001 0xb1c0004069858a 0x1ce2b4800080d7) (w 0x203fc2f50001 0x15ac0004085859a 0xfe01f80008123 0x2040c0810001)) (q (w 0x89c000409385d6 0x25e15a8000812b 0x2050c2f30001 0xc7c00040a38572) (w 0x2ae4158000814b 0x204dc09b0001 0x217c00040ad8fc6 0x3064b580008177)))) (q (q (q (w 0x2061c9b70001 0x37c00040c5819e 0x33e51e8000819b 0x2068c10b0001) (w 0x47400040d38c0a 0x366093800081af 0x206ec01b05c5 0x4ec00040df81fa)) (q (w 0x3be094800081d3 0x2038c0710001 0xf7400040f388f6 0x3e60a5800081ef) (w 0x207ec8c70001 0xa2c00040ff861e 0x4260a880008207 0x203ec07d0001))) (q (q (w 0x964000409f813e 0x44e47080008217 0x208ac38f0001 0x63c000411787a2) (w 0x6e00d81828237 0x208ec9a70001 0x5ac000411f82ce 0x4960b680008247)) (q (w 0x2093c61b0001 0x1dc000412982ba 0x4b63f4800080ef 0x27a000c2130001) (w 0x3ea037c29100de 0x26c42a1817701ca 0x24c07e80d1016a 0x24403581230b2a))))))))) (q (q (q (q (q (q (q (w 0x150c12d81028127 0x40c1b940b5815a 0x247c3d9841d08c6 0x29f43b482790a52) (w 0x24c05a84910742 0x1ac1678a73023e 0x4042a140938122 0x16943b440b5815a)) (q (w 0xe5c23184a314fa 0xce41e3839308ba 0x2d423780d18122 0xcdc0d9836500f2) (w 0xb3c53980930916 0x24e046809100d6 0x29cc0918a8702b5 0x2a1c19b80091572))) (q (q (w 0x62453981230916 0x20404980a3006a 0xe2c1c281648013 0x2ec2378287081e) (w 0x47c4bc80a701a6 0x25c0408a730122 0x3c40e440938012 0x1e41e380d108ba)) (q (w 0x11bc04881b306ca 0xcdc55c82370742 0x122c0038229012e 0x2402a80910126) (w 0x102003c08d14e6 0x29c0958461027e 0x260488113010a 0x1e539800701b2)))) (q (q (q (w 0x1efc02f895f01d5 0x1060488595006e 0x5ea015c02b02f1 0xac035823b020a) (w 0x4240dc802d004a 0x6742aa838714fe 0x278428b851304ba 0x165400480670246)) (q (w 0xcac4af883d0122 0x48c020800b064e 0x1c048859511ee 0x4240bc400b94e6) (w 0x624543848b00ce 0x10c028800714e6 0x2c06c800b006a 0x2e24981e6800f))) (q (q (w 0x1e00380911272 0x9624584971019 0x1d5c3a180150d49 0x1c2c36887670dce) (w 0x2940bb85010286 0xdc00980c304e2 0x29cc0918007011a 0x1aec07a814e8027)) (q (w 0x85c3ca81fb12e2 0x17cc2e9807300d6 0x64032808e802b 0x1740aa8153076a) (w 0x8440598015020e 0x1bac3ad86890d4e 0x174c04581ef059e 0x7ec08c8154802b))))) (q (q (q (q (w 0x9443ca85e30192 0x17cc2e98279003e 0x841db81528033 0x2a406e859d020e) (w 0x84400c82170432 0x1d5c35286870166 0x15bc00a85010dce 0x1cc16780ff03de)) (q (w 0x75c3cf40158ba6 0x174c2f98015017e 0x414088401584f2 0x1524293858d07e2) (w 0x131c1d581d303aa 0xe5c20b84250a32 0x6603984a30942 0xed41f980ef029d))) (q (q (w 0x64231846b0b1a 0x54326866d0033 0x21dc07f80790792 0x941b58061023e) (w 0x29d418982cf0a62 0x21a00ac27900e6 0x11ac4b884a300c6 0x1e200fc07f076a)) (q (w 0x18407f88770032 0x94298811f06d6 0x1dec324801f00e6 0x1824306860f0dea) (w 0x26c1d08279002a 0x2b42a1812300ce 0x4aa00aca7d08aa 0x6603f83b50112)))) (q (q (q (w 0x30410b896f02c1 0x1bd43e2801900d2 0xe8413c80710c12 0x1cc22a801514fa) (w 0x4c00389cf0922 0xed2009ca7300ce 0xe5c02284550cde 0x5c1b98117052e)) (q (w 0x220c2a78553056e 0x6dc29e84170922 0x23200ac073139e 0x1c05680150026) (w 0x2c4082401394e6 0x56c17c811f03aa 0x5606a80251362 0x66091813f1361))) (q (q (w 0x105c2128111002a 0xcb433c83b506e6 0x11a41d08279060e 0x11543b4811b0a52) (w 0x29cc04d812314fa 0x5624880070026 0xdec2ca89670719 0x26c428b8003107a)) (q (w 0x104a001c9d50246 0x2f403b83730b26 0x174c0b983b5121e 0x18c1c4864d0f62) (w 0x6e41cb8a7f0946 0x9406d800314f2 0x48c248809b13c2 0x7e22a876908d2)))))) (q (q (q (q (q (w 0x9243d880f90769 0x29fc29980b700c6 0x6e400e8397040e 0x9406d800314f2) (w 0x115404d812313c2 0x742ad801e803b 0x544e781231362 0x234003801314e6)) (q (w 0x2b200ac00b0027 0x12c095401d8a7e 0x23a200fc16f1542 0x2944010c32b074a) (w 0x7403780570066 0xb603d812a8057 0xac01bca79023e 0xf4009402b8926))) (q (q (w 0xa2404f403d800e 0x1bc01f809904ba 0x3dc0678a508083 0x41c08783b50082) (w 0x18c03d85790022 0xac39e83bf007a 0x1bc3698745153e 0x54539801d0926)) (q (w 0xda008c0070026 0x84346402b8926 0x140401580570066 0x86539801d00de) (w 0x112400d84e50a49 0x31c06589491546 0x184431c867d0fba 0x193432186450302)))) (q (q (q (w 0x2ac547401b877e 0xe5c1948293015e 0x52425184170666 0xdcc23486e70036) (w 0x11543b483a10a02 0x92c0088021139e 0x74249853f0072 0x1c009801514e6)) (q (w 0x4a408f4007811a 0x28406b4011807e 0x3ca009c073001e 0x5600381250a86) (w 0xc401780c501c5 0x20c04d80b90052 0x1c0928543002a 0xbdc0be400b8016))) (q (q (w 0x2554539806700ea 0x2c0668121029a 0x9c22e808300a2 0x1c023809101c6) (w 0x1c02380e301da 0x2e40178028802b 0x494041809b01c6 0x9200dc015000e)) (q (w 0x12402d8121002a 0x4b200ac0070036 0x6e04080411426 0x47408580e9024d) (w 0x4aa00dc07d0036 0x4604180e10022 0x8600380150016 0x9609284930219))))) (q (q (q (q (w 0x5400d80210092 0x29ca003c0070016 0xc540f484f90a2e 0xfc00383cd0206) (w 0x2e048811f08de 0x26005800914e5 0xe4c02981e908b9 0x2440d982810672)) (q (w 0x1c004848b08de 0x8e40ac40098122 0x29cc005c0730a16 0x1c03985950a86) (w 0x165415188b6802b 0x145c4cc804b107a 0x13416c848b1362 0x1c0048a73075e))) (q (q (w 0x150a004c015007e 0x6400380ad0016 0x26004801594e6 0x6624583390725) (w 0xcd443583530c45 0xd400582d90546 0xebc2a18019023e 0x1640038a730b2a)) (q (w 0x5a004c0150012 0x1cc07385530a9e 0x1c00480ad036e 0x9b428c401594e6) (w 0x154c28c4017854e 0x5e1d7801710d6 0x277c456837906d5 0x5c1d7832910d6)))) (q (q (q (w 0x2400a8002802f 0xe5398007075e 0x8c00983cb0139 0x7d428b4009862a) (w 0x2141d1811f0012 0x3cc06f81270a82 0xc249809100a2 0x132004c007075e)) (q (w 0x1c09e800b0132 0xc2498081024e 0xb6400184930282 0x1462005c007075e) (w 0x2c01d80138756 0x1c1d780030012 0x97402b80288013 0xfc040811f0082))) (q (q (w 0x56001806f0926 0xb4036812702e9 0x124c01c842f124e 0x5449c801f075e) (w 0x560018007000a 0x7400b843d0829 0x160018007000a 0x1403d8867015d)) (q (w 0x29cc1d78009002a 0x124c08f4017800e 0x2c0018017006a 0x3453c400b94e6) (w 0x40348023001e 0x4a000c073022a 0xebc0278a79006a 0x5c0008493009a))))))) (q (q (w 0x1c539800b0076 0x25454040018006 0x5c001800b0002 0x5443e80048003) (w 0x400b8007075e 0x11c012400194e6 0x2453940058092 0x1e0008003000a)) (q (w 0x1c00180110001 0x29640018001000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h55 h57 h59 h61 h80 h88 h95 h97 h103 h111 h115 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2469397 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1177 u88 88) u95 95) u119 119),Z2200,Z3595⟩,⟨(R u103 Z345 103),Z1413,Z2361,Z3900⟩,⟨(R u80 Z598 80),Z1545,(R u63 (R u55 Z2817 55) 63),Z4034⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),Z3220,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u1 Z103 1),Z1262,Z2233,Z3644⟩,⟨(R u65 Z447 65),Z1440,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3931⟩,⟨Z645,(R u34 Z1719 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4068⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2034 u39 39),Z3327,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1329 82),Z2268,Z3756⟩,⟨Z519,Z1493,(R u55 Z2606 55),Z3960⟩,⟨Z670,(R u34 Z1810 34),(R u127 Z3063 127),Z4124⟩,⟨(R u18 Z972 18),(R u57 Z2080 57),Z3439,(R u18 Z972 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1381,(R Z2328 u111 111),Z3854⟩,⟨Z550,Z1520,Z2706,Z3998⟩,⟨(R u80 Z806 80),Z1872,(R Z3120 u128 128),Z4149⟩,⟨Z1051,(R u98 Z2145 98),Z3498,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1190,Z2212,Z3614⟩,⟨(R u80 Z388 80),Z1424,Z2365,(R Z3913 u117 117)⟩,⟨Z619,Z1552,(R u55 Z2865 55),Z4041⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1991 103),(R Z3224 u128 128),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1285 u121 121),Z2252,Z3670⟩,⟨Z455,Z1447,(R (R Z2482 u111 111) u128 128),Z3938⟩,⟨Z652,(R u98 Z1737 98),(R u57 Z2966 57),(R Z4073 u115 115)⟩,⟨Z935,(R u103 Z2042 103),Z3337,Z935⟩⟩,⟨⟨(R u1 Z213 1),Z1337,(R (R Z2297 u47 47) u61 61),Z3762⟩,⟨Z529,(R Z1497 u95 95),Z2655,Z3966⟩,⟨(R Z695 u16 16),(R u34 Z1815 34),(R (R Z3093 u59 59) u64 64),Z4132⟩,⟨(R u18 Z985 18),Z2094,Z3458,(R u18 Z985 18)⟩⟩,⟨⟨Z308,(R Z1389 u95 95),Z2332,Z3861⟩,⟨Z556,Z1529,(R u55 Z2716 55),(R Z4006 u115 115)⟩,⟨(R u80 Z813 80),(R u103 Z1893 103),(R u127 Z3154 127),(R Z4157 u115 115)⟩,⟨(R Z1072 u117 117),(R u98 Z2154 98),Z3559,(R Z1072 u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1199,(R Z2219 u111 111),Z3619⟩,⟨(R u1 Z414 1),Z1429,Z2370,Z3920⟩,⟨Z625,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2906 u119 119) u128 128),Z4050⟩,⟨(R u82 Z902 82),(R (R (R u103 Z2008 103) u111 111) u119 119),(R Z3229 u128 128),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1299 18),Z2257,Z3718⟩,⟨Z486,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3945⟩,⟨Z657,Z1746,Z3004,Z4078⟩,⟨Z949,(R u103 Z2046 103),Z3385,Z949⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1364 u31 31) u59 59),Z2307,Z3784⟩,⟨Z539,Z1501,Z2690,(R Z3975 u115 115)⟩,⟨Z724,(R u98 Z1828 98),Z3101,Z4137⟩,⟨(R u82 Z1000 82),(R (R Z2115 u97 97) u121 121),Z3465,(R u82 Z1000 82)⟩⟩,⟨⟨Z332,Z1394,Z2342,Z3868⟩,⟨Z560,Z1534,Z2794,Z4014⟩,⟨(R u80 Z820 80),(R u34 Z1917 34),(R (R Z3198 u61 61) u64 64),Z4163⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),Z3578,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u57 Z1239 57),Z2224,Z3635⟩,⟨(R u65 Z437 65),Z1436,Z2377,Z3925⟩,⟨Z631,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z4059 u115 115)⟩,⟨(R u82 Z909 82),Z2026,Z3318,(R u82 Z909 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1319 82),Z2262,Z3733⟩,⟨Z498,Z1481,(R u98 (R u82 Z2587 82) 98),(R Z3955 u115 115)⟩,⟨Z663,(R u103 Z1790 103),(R Z3015 u121 121),Z4115⟩,⟨(R Z967 u115 115),Z2064,Z3427,(R Z967 u115 115)⟩⟩,⟨⟨(R u65 Z239 65),Z1370,(R Z2323 u111 111),Z3833⟩,⟨Z545,Z1510,(R Z2697 u115 115),Z3982⟩,⟨(R u80 Z752 80),(R u98 Z1838 98),Z3112,(R Z4142 u115 115)⟩,⟨Z1023,(R u34 Z2125 34),Z3491,Z1023⟩⟩,⟨⟨(R u103 Z341 103),Z1401,Z2356,Z3876⟩,⟨(R Z588 u16 16),Z1539,(R Z2804 u117 117),Z4027⟩,⟨(R u80 Z827 80),(R u98 Z1936 98),(R Z3202 u61 61),(R u80 Z827 80)⟩,⟨Z1129,(R (R Z2191 u47 47) u59 59),Z3587,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2204,Z3596⟩,⟨(R u103 Z346 103),Z1420,Z2362,Z3903⟩,⟨(R u80 Z610 80),Z1546,(R u63 (R u55 Z2821 55) 63),Z4035⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),Z3221,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u1 Z104 1),Z1264,Z2240,Z3649⟩,⟨(R u65 Z449 65),Z1441,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3932⟩,⟨Z646,(R u34 (R Z1729 u2 2) 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4069⟩,⟨Z917,(R u103 Z2039 103),Z3328,Z917⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1331 82),Z2269,Z3758⟩,⟨Z522,(R Z1494 u95 95),(R u55 Z2607 55),Z3961⟩,⟨Z671,(R u34 Z1811 34),(R (R Z3068 u115 115) u121 121),(R Z4127 u115 115)⟩,⟨(R u18 Z974 18),(R u57 Z2083 57),Z3452,(R u18 Z974 18)⟩⟩,⟨⟨Z300,Z1382,Z2329,Z3858⟩,⟨Z551,Z1525,Z2710,Z3999⟩,⟨(R u80 Z807 80),(R Z1875 u39 39),(R Z3122 u128 128),(R (R Z4153 u115 115) u117 117)⟩,⟨Z1052,(R u98 Z2148 98),Z3505,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1191,Z2216,Z3615⟩,⟨Z406,Z1425,Z2367,Z3914⟩,⟨Z620,Z1606,(R u55 Z2866 55),(R Z4044 u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1997 103),(R Z3225 u128 128),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1286 u121 121),Z2253,Z3691⟩,⟨Z459,Z1452,(R u57 Z2499 57),Z3940⟩,⟨Z653,(R u98 Z1739 98),(R u57 Z2968 57),(R Z4074 u117 117)⟩,⟨Z937,(R u103 Z2043 103),Z3339,Z937⟩⟩,⟨⟨(R u65 Z226 65),Z1341,(R (R Z2299 u47 47) u61 61),Z3763⟩,⟨Z530,Z1498,Z2656,Z3970⟩,⟨(R Z697 u16 16),Z1824,(R (R Z3094 u59 59) u64 64),Z4134⟩,⟨(R u18 Z986 18),Z2097,Z3460,(R u18 Z986 18)⟩⟩,⟨⟨(R Z323 u39 39),(R Z1390 u95 95),Z2333,Z3863⟩,⟨Z557,Z1530,Z2753,(R Z4007 u117 117)⟩,⟨(R u80 Z815 80),(R (R Z1903 u97 97) u117 117),(R u127 Z3166 127),(R Z4158 u117 117)⟩,⟨(R Z1074 u117 117),(R u98 Z2157 98),Z3572,(R Z1074 u117 117)⟩⟩⟩,⟨⟨⟨Z88,Z1202,(R Z2221 u111 111),Z3620⟩,⟨(R u1 Z417 1),Z1430,Z2371,Z3921⟩,⟨Z627,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z2907 u88 88) u119 119) u128 128),Z4054⟩,⟨(R u82 Z903 82),(R (R (R u103 Z2009 103) u111 111) u119 119),(R u127 Z3253 127),(R u82 Z903 82)⟩⟩,⟨⟨Z160,(R u18 Z1302 18),Z2258,Z3719⟩,⟨Z489,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3946⟩,⟨Z658,(R Z1769 u39 39),Z3007,Z4081⟩,⟨Z951,(R u103 Z2047 103),Z3412,Z951⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1366 u31 31) u59 59),Z2309,Z3794⟩,⟨Z541,Z1502,Z2691,(R Z3976 u117 117)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1829 98),Z3105,Z4139⟩,⟨(R u82 Z1011 82),(R (R Z2116 u97 97) u121 121),Z3467,(R u82 Z1011 82)⟩⟩,⟨⟨(R u103 Z333 103),Z1395,Z2343,Z3873⟩,⟨Z562,Z1535,Z2795,Z4016⟩,⟨(R u80 Z822 80),(R u34 Z1918 34),(R (R Z3199 u61 61) u64 64),(R u80 Z822 80)⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3579,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u57 Z1248 57),Z2228,Z3637⟩,⟨(R u65 Z441 65),Z1437,Z2381,Z3926⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),(R u57 Z2922 57),(R Z4060 u117 117)⟩,⟨(R u82 Z910 82),Z2028,Z3321,(R u82 Z910 82)⟩⟩,⟨⟨Z194,(R u82 Z1322 82),Z2265,Z3735⟩,⟨Z504,Z1482,(R u55 Z2595 55),(R Z3956 u117 117)⟩,⟨Z664,(R (R Z1796 u97 97) u115 115),(R Z3016 u121 121),(R Z4118 u115 115)⟩,⟨(R Z969 u115 115),(R u57 Z2067 57),Z3432,(R Z969 u115 115)⟩⟩,⟨⟨Z249,Z1371,(R Z2324 u111 111),Z3835⟩,⟨Z546,Z1512,(R u55 Z2701 55),Z3986⟩,⟨(R u80 Z755 80),(R u98 Z1839 98),Z3117,(R Z4143 u117 117)⟩,⟨Z1032,(R u34 Z2134 34),Z3493,Z1032⟩⟩,⟨⟨(R u103 Z342 103),Z1403,Z2357,Z3879⟩,⟨(R Z590 u16 16),Z1540,(R u63 (R u55 Z2808 55) 63),(R Z4028 u115 115)⟩,⟨(R u80 Z828 80),(R u98 Z1937 98),Z3210,(R u80 Z828 80)⟩,⟨Z1135,(R (R Z2193 u47 47) u59 59),Z3589,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2205,Z3602⟩,⟨Z347,Z1421,Z2363,Z3909⟩,⟨Z615,Z1547,(R u63 (R u55 Z2824 55) 63),Z4039⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1985 103),Z3222,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z117 65),Z1267,Z2242,Z3651⟩,⟨(R u65 Z450 65),Z1444,(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3934 u115 115)⟩,⟨Z650,(R u98 Z1735 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4070⟩,⟨Z922,(R u103 Z2040 103),Z3331,Z922⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1332 82),Z2271,Z3759⟩,⟨Z524,(R Z1495 u95 95),(R Z2618 u59 59),Z3964⟩,⟨(R Z693 u16 16),(R u34 Z1812 34),Z3071,(R Z4128 u117 117)⟩,⟨(R u18 Z981 18),Z2086,Z3454,(R u18 Z981 18)⟩⟩,⟨⟨Z302,Z1387,Z2330,Z3859⟩,⟨Z554,Z1527,(R u55 Z2712 55),Z4000⟩,⟨(R u80 Z809 80),(R u103 Z1880 103),(R Z3123 u128 128),(R Z4154 u115 115)⟩,⟨Z1063,(R u98 Z2151 98),Z3521,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1192,(R Z2217 u111 111),Z3616⟩,⟨(R u1 Z408 1),Z1426,Z2368,Z3918⟩,⟨Z621,Z1617,(R u55 Z2869 55),(R Z4045 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u103 Z2005 103) u111 111) u119 119),(R Z3226 u128 128),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1288,Z2254,Z3697⟩,⟨(R Z483 u2 2),(R (R Z1469 u31 31) u61 61),Z2511,Z3942⟩,⟨Z654,(R u98 Z1742 98),(R u57 Z2969 57),Z4075⟩,⟨Z940,(R u103 Z2044 103),Z3341,Z940⟩⟩,⟨⟨(R u65 Z227 65),Z1349,(R (R Z2300 u47 47) u61 61),Z3764⟩,⟨Z531,(R Z1499 u95 95),Z2667,Z3971⟩,⟨(R u80 Z713 80),(R u98 Z1826 98),(R (R Z3096 u59 59) u64 64),(R Z4135 u115 115)⟩,⟨(R u82 Z998 82),Z2103,Z3462,(R u82 Z998 82)⟩⟩,⟨⟨Z329,(R Z1392 u95 95),Z2339,Z3864⟩,⟨Z558,Z1532,Z2762,(R Z4008 u117 117)⟩,⟨(R u80 Z817 80),(R u34 Z1906 34),(R (R Z3175 u117 117) u121 121),(R Z4160 u117 117)⟩,⟨(R u18 Z1077 18),(R u98 Z2158 98),Z3574,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1205,(R Z2222 u111 111),Z3632⟩,⟨(R u1 Z424 1),Z1432,Z2374,Z3923⟩,⟨Z628,(R u80 Z1644 80),(R (R Z2908 u88 88) u119 119),Z4055⟩,⟨(R u82 Z906 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),(R u82 Z906 82)⟩⟩,⟨⟨(R Z164 u2 2),(R u18 Z1303 18),Z2259,Z3722⟩,⟨Z491,Z1478,(R u98 (R u82 Z2583 82) 98),Z3951⟩,⟨Z659,(R u103 Z1777 103),Z3010,(R Z4091 u115 115)⟩,⟨Z960,Z2051,Z3417,Z960⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1367 u31 31) u59 59),Z2310,Z3799⟩,⟨Z542,Z1503,Z2692,Z3977⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1836 98),Z3106,Z4140⟩,⟨(R u82 Z1012 82),Z2117,Z3488,(R u82 Z1012 82)⟩⟩,⟨⟨(R u103 Z336 103),Z1399,Z2344,Z3874⟩,⟨Z564,Z1536,(R Z2801 u117 117),Z4019⟩,⟨(R u80 Z824 80),(R u34 Z1924 34),(R (R Z3200 u61 61) u64 64),(R u80 Z824 80)⟩,⟨(R u82 Z1120 82),Z2166,Z3581,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u57 Z1251 57),Z2229,Z3639⟩,⟨(R u65 Z443 65),Z1438,Z2435,Z3929⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),(R u57 Z2932 57),Z4063⟩,⟨(R u82 Z912 82),Z2029,Z3323,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1323 82),Z2266,Z3737⟩,⟨Z512,Z1490,(R u55 Z2600 55),Z3957⟩,⟨Z666,Z1799,(R u127 Z3050 127),(R Z4119 u117 117)⟩,⟨Z970,(R u57 Z2070 57),Z3434,Z970⟩⟩,⟨⟨Z261,Z1375,(R Z2325 u111 111),Z3837⟩,⟨Z547,Z1513,(R u55 Z2703 55),Z3988⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1841 98),(R Z3118 u128 128),(R Z4144 u117 117)⟩,⟨Z1043,(R u34 Z2135 34),Z3495,Z1043⟩⟩,⟨⟨Z343,Z1404,Z2358,Z3881⟩,⟨(R Z591 u16 16),Z1541,(R u63 (R u55 Z2811 55) 63),(R Z4029 u117 117)⟩,⟨(R u80 Z829 80),(R u98 Z1942 98),Z3211,(R u80 Z829 80)⟩,⟨(R u55 Z1136 55),(R (R Z2195 u47 47) u59 59),Z3591,(R u55 Z1136 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1181 u95 95) u119 119),Z2211,Z3613⟩,⟨Z363,Z1423,Z2364,(R Z3912 u115 115)⟩,⟨Z618,Z1551,Z2859,Z4040⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1988 103),Z3223,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1273,Z2250,Z3654⟩,⟨(R u65 Z452 65),Z1446,(R u80 Z2479 80),(R Z3935 u117 117)⟩,⟨Z651,(R u98 Z1736 98),Z2965,Z4072⟩,⟨Z926,(R u103 Z2041 103),Z3333,Z926⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1334 82),Z2276,Z3760⟩,⟨Z525,(R Z1496 u95 95),Z2647,Z3965⟩,⟨(R Z694 u16 16),(R u34 Z1813 34),(R (R Z3092 u59 59) u64 64),Z4129⟩,⟨(R u18 Z983 18),Z2091,Z3456,(R u18 Z983 18)⟩⟩,⟨⟨Z305,(R Z1388 u95 95),Z2331,Z3860⟩,⟨Z555,Z1528,(R u55 Z2713 55),(R Z4005 u115 115)⟩,⟨(R u80 Z811 80),(R u103 Z1882 103),(R u127 Z3153 127),(R Z4156 u115 115)⟩,⟨(R Z1071 u117 117),(R u98 Z2152 98),Z3546,(R Z1071 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1196,(R Z2218 u111 111),Z3618⟩,⟨(R u1 Z411 1),Z1427,Z2369,Z3919⟩,⟨Z622,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2897,Z4048⟩,⟨(R u82 Z901 82),(R (R u103 Z2007 103) u119 119),(R Z3227 u128 128),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1297 18),Z2255,Z3716⟩,⟨(R Z484 u2 2),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3944⟩,⟨Z656,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3003,Z4077⟩,⟨Z948,(R u103 Z2045 103),Z3352,Z948⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1363 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3765⟩,⟨Z533,Z1500,Z2670,Z3972⟩,⟨Z722,(R u98 Z1827 98),Z3100,(R Z4136 u117 117)⟩,⟨(R u82 Z999 82),(R (R Z2114 u97 97) u121 121),Z3463,(R u82 Z999 82)⟩⟩,⟨⟨(R u103 Z330 103),(R Z1393 u95 95),Z2341,Z3866⟩,⟨Z559,Z1533,Z2793,Z4010⟩,⟨(R u80 Z819 80),(R u34 Z1916 34),Z3177,(R Z4161 u117 117)⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),Z3575,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1235,Z2223,Z3633⟩,⟨(R u65 Z434 65),Z1433,Z2375,Z3924⟩,⟨Z630,(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z2909 u88 88) u119 119) u128 128),Z4056⟩,⟨(R u82 Z907 82),Z2011,Z3317,(R u82 Z907 82)⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1316 82),Z2261,Z3724⟩,⟨Z495,Z1480,(R u98 (R u82 Z2586 82) 98),Z3952⟩,⟨Z660,(R u103 Z1779 103),(R Z3013 u121 121),(R Z4093 u117 117)⟩,⟨(R Z966 u115 115),Z2054,Z3420,(R Z966 u115 115)⟩⟩,⟨⟨(R u65 Z238 65),Z1369,Z2322,Z3823⟩,⟨Z543,Z1504,(R Z2696 u115 115),Z3979⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1837 98),Z3111,(R Z4141 u115 115)⟩,⟨(R Z1021 u88 88),(R u34 Z2122 34),Z3489,(R Z1021 u88 88)⟩⟩,⟨⟨Z340,Z1400,Z2345,Z3875⟩,⟨Z565,Z1538,(R Z2802 u117 117),Z4025⟩,⟨(R u80 Z825 80),(R u98 Z1932 98),(R (R Z3201 u61 61) u64 64),(R u80 Z825 80)⟩,⟨(R u82 Z1121 82),Z2170,Z3586,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1256,Z2230,Z3641⟩,⟨(R u65 Z446 65),Z1439,(R (R Z2457 u16 16) u47 47),Z3930⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4064⟩,⟨(R u82 Z914 82),Z2031,Z3325,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1325 82),Z2267,Z3739⟩,⟨Z518,Z1491,(R u55 Z2601 55),Z3959⟩,⟨Z669,(R u34 Z1800 34),(R u127 Z3051 127),Z4122⟩,⟨(R u18 Z971 18),(R u57 Z2076 57),Z3437,(R u18 Z971 18)⟩⟩,⟨⟨Z262,Z1376,(R Z2326 u111 111),Z3840⟩,⟨Z548,Z1516,(R u55 Z2704 55),Z3996⟩,⟨(R u80 Z804 80),Z1852,(R Z3119 u128 128),Z4146⟩,⟨Z1046,(R u34 Z2137 34),Z3496,Z1046⟩⟩,⟨⟨(R u103 Z344 103),Z1412,Z2359,Z3895⟩,⟨(R u80 Z597 80),Z1542,(R u63 (R u55 Z2815 55) 63),Z4030⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z3212,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1167,(R (R Z2196 u47 47) u59 59),Z3593,Z1167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
