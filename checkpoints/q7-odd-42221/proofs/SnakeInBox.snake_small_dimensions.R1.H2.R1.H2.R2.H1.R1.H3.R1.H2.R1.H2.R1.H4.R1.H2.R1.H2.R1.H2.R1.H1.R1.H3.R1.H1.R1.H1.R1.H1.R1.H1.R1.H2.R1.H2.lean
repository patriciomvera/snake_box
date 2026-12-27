import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2481618 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15033172047) (lf 286725) (lf 286725)) (lf 35737416605713) (lf 139103053717661) (lf 3285391)) (node (lf 3288473609) (lf 139101174472877) (lf 13208400242012188368966) (lf 3260747)) (node (lf 8117414157133615939724) (lf 1044949476249731208) (lf 132507057823949) (lf 10469212167)) (node (lf 125905692565637) (lf 6241820693) (lf 1007667) (lf 98967589650476))) (node (node (node (lf 11074117765) (lf 131955623329876) (lf 11074117765) (lf 11074117765)) (lf 864788446912544912) (lf 105784551419033653416149022) (lf 3293455)) (node (lf 46732801122323) (lf 1441187618913386528) (lf 62129454227497) (lf 3277151)) (node (lf 53330676293663) (lf 128657491869900) (lf 69826572574823) (lf 85772107743256)) (node (lf 1333122667527872520) (lf 712729) (lf 2072701) (lf 109963242962996))) (node (node (node (lf 110511187370117) (lf 138553766936676) (lf 110511187370117) (lf 110511187370117)) (lf 103366241058964) (lf 141302345474209) (lf 3391789)) (node (lf 117110136283269) (lf 97926090784102505085681668) (lf 7315742819) (lf 3285391)) (node (lf 123705863938201) (lf 13758931085) (lf 9372026984762097385646) (lf 139648178307096)) (node (lf 90673421238059478307602444) (lf 14832853147) (lf 2089087) (lf 12885606464))) (node (node (lf 918820095555379332) (lf 68723570745373) (lf 59930162274341) (lf 3309887)) (node (lf 119857371906203) (lf 98530627489893313900199942) (lf 68727060930637) (lf 3506553)) (node (lf 55528894275619) (lf 62128917192721) (lf 132507192074449) (lf 139648446742556)) (node (lf 4228243499) (lf 105181121517887267174711324) (lf 141304358904001) (lf 16912449603)))) (node (node (node (node (lf 1327236) (lf 15435874383) (lf 1327236) (lf 1327236)) (lf 62126769446953) (lf 9298167940976811344028) (lf 3482023)) (node (lf 5436219409) (lf 139100905971869) (lf 1908841) (lf 3211601)) (node (lf 6375612447) (lf 745551) (lf 132507057627309) (lf 12885426183)) (node (lf 1026915284114751620) (lf 14832804037) (lf 974951) (lf 11543371820))) (node (node (node (lf 7231862348606289805445) (lf 15301640278) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3557187603) (lf 140202833862815) (lf 3326229)) (node (lf 46732801187861) (lf 140750441906336) (lf 7584161833) (lf 3514795)) (node (lf 35736342700049) (lf 7315529805) (lf 110620845065368920025317422) (lf 105563317338136)) (node (lf 96218878664867) (lf 696345) (lf 1711436586065690716) (lf 12080300084))) (node (node (node (lf 1155085) (lf 139653412798566) (lf 1155085) (lf 1155085)) (lf 12617859226) (lf 9445746397716005126304) (lf 3178801)) (node (lf 1302681) (lf 125908377215173) (lf 16040943787) (lf 3408241)) (node (lf 106113677861009) (lf 1695823) (lf 62129856946225) (lf 105563585773596)) (node (lf 103915460059301) (lf 1810525) (lf 14093884496544902398014) (lf 131954281152576))) (node (node (lf 647215) (lf 12953559197) (lf 13134568224772871192612) (lf 3440961)) (node (lf 51129505521685) (lf 4899528773) (lf 68726792429613) (lf 3375485)) (node (lf 55528894308389) (lf 132506252353741) (lf 141303419314385) (lf 548904)) (node (lf 16040468655) (lf 123709890977949) (lf 141304224555201) (lf 116561655005256)))) (node (node (node (node (lf 2483101701) (lf 16912449615) (lf 2483101701) (lf 2483101701)) (lf 91882494582086001678942224) (lf 1826911) (lf 3227913)) (node (lf 11879456905) (lf 69823350956063) (lf 57731273498665) (lf 3424597)) (node (lf 1319071) (lf 876635) (lf 139104127393965) (lf 14227767303)) (node (lf 1892515) (lf 1540295950055694406) (lf 7986798679) (lf 123156845821996))) (node (node (node (lf 22541129293829) (lf 17046683734) (lf 22541129293829) (lf 22541129293829)) (lf 1387141674136125476) (lf 6510321745) (lf 3244321)) (node (lf 99516339658901) (lf 581699) (lf 128108608659657) (lf 3457381)) (node (lf 88521357631641) (lf 5167947789) (lf 140203907735787) (lf 13892780056)) (node (lf 15772000427) (lf 1794139) (lf 1711436585126035516) (lf 131953475846196))) (node (node (lf 9887797112474236461060) (lf 35738221977629) (lf 7181475939) (lf 3391797)) (node (lf 2214797333) (lf 117111747289221) (lf 68727060930667) (lf 3359091)) (node (lf 8265006124671624773776) (lf 909391) (lf 13577312605488510992432) (lf 13892812828)) (node (lf 103915728511117) (lf 68725718605853) (lf 17181958382) (lf 647235))) (node (node (lf 1695889) (lf 16980091061) (lf 129757943210148) (lf 3547567)) (node (lf 88521223397517) (lf 4899512329) (lf 110016824881924623630434348) (lf 3473789)) (node (lf 55528357404677) (lf 123709085524113) (lf 8892402629997261095088) (lf 14227767336)) (node (lf 35737416622125) (lf 123709890928845) (lf 1157564759124213952) (lf 126457259802696)))) (node (node (node (node (lf 4630814725) (lf 14227783764) (lf 4630814725) (lf 4630814725)) (lf 106114751766673) (lf 53332690001951) (lf 3162383)) (node (lf 7674638256168252833928) (lf 35738356260913) (lf 7047274569) (lf 3244381)) (node (lf 1826975) (lf 1925325) (lf 9298226494919463764140) (lf 15435874311)) (node (lf 1333091880732491784) (lf 6510272585) (lf 8389615723) (lf 138550008840236))) (node (node (node (lf 40134926016521) (lf 138553498501216) (lf 40134926016521) (lf 40134926016521)) (lf 103366241058964) (lf 12986944728738600452128) (lf 3424553)) (node (lf 117110136316053) (lf 55531042054213) (lf 128108541542600) (lf 3244397)) (node (lf 123705863954585) (lf 14832771277) (lf 140203773485287) (lf 125354526933016)) (node (lf 1053937981860438178) (lf 6376087579) (lf 140754468831420) (lf 109964048269376))) (node (node (lf 95118293049477) (lf 68723839311901) (lf 1876069) (lf 3522869)) (node (lf 87971199090824) (lf 1026932878649892996) (lf 68726792478765) (lf 3408249)) (node (lf 1351717) (lf 1958095) (lf 13577312604388730732592) (lf 125354795368476)) (node (lf 8707709974640019669132) (lf 68725718556749) (lf 141304359002353) (lf 15033172035))) (node (node (lf 113261375897744) (lf 106115557138605) (lf 1892455) (lf 3227975)) (node (lf 121508719730837) (lf 936859236700815496) (lf 139104127639781) (lf 3408255)) (node (lf 125905692565667) (lf 1794261) (lf 1007735) (lf 15435874344)) (node (lf 62126769446959) (lf 123709890863261) (lf 3187075) (lf 14227767375))))) (node (node (node (node (node (lf 286739) (lf 15034081376) (lf 286739) (lf 286739)) (lf 62126769446957) (lf 139103053652125) (lf 3326211)) (node (lf 5435957257) (lf 139101174472861) (lf 131407277777095) (lf 3293515)) (node (lf 8117414155484147122316) (lf 647245) (lf 132507057823917) (lf 327687)) (node (lf 125906229436549) (lf 5704818709) (lf 811059) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (lf 1080961229026328720) (lf 105785658223678075989245982) (lf 3326223)) (node (lf 29139004497941) (lf 106115557105825) (lf 7047258185) (lf 3318163)) (node (lf 35736342732825) (lf 1679437) (lf 62129856897071) (lf 10200875032)) (node (lf 10920940892388331913224) (lf 794709) (lf 68727732019293) (lf 12080242740))) (node (node (node (lf 110511187435657) (lf 139653278580836) (lf 110511187435657) (lf 110511187435657)) (lf 1540266) (lf 1153045214564942032) (lf 3440941)) (node (lf 810733705035423876) (lf 117111747322053) (lf 7315742763) (lf 3309935)) (node (lf 106113677893777) (lf 15906611405) (lf 9372022478413690945710) (lf 10469310492)) (node (lf 97318390292645) (lf 1827035) (lf 69827243663423) (lf 123158187999296))) (node (node (lf 385041) (lf 11658900734476825231388) (lf 13134568226422340206660) (lf 3350935)) (node (lf 1286173) (lf 13826064583) (lf 68727060930605) (lf 3539321)) (node (lf 29140078370853) (lf 101553310987325458780586000) (lf 141303419347177) (lf 11543085096)) (node (lf 7449600047) (lf 105181121531399715324264476) (lf 141304358772929) (lf 17046683715)))) (node (node (node (node (lf 1089541) (lf 15436734566) (lf 1089541) (lf 1089541)) (lf 62125695639569) (lf 9298167940976811278492) (lf 3514795)) (node (lf 9731940489) (lf 139100905906333) (lf 62129454243941) (lf 3244369)) (node (lf 4228112411) (lf 876623) (lf 139104127590605) (lf 13422362631)) (node (lf 1026919682161262724) (lf 14832803989) (lf 974935) (lf 13892943916))) (node (node (node (lf 73735) (lf 15435874390) (lf 73735) (lf 73735)) (lf 1482805) (lf 1008928926708908190) (lf 3391773)) (node (lf 46732801122309) (lf 1153027620096835744) (lf 62129453998121) (lf 3309923)) (node (lf 53330676293657) (lf 5436448781) (lf 110621361578709332567638062) (lf 10201096216)) (node (lf 11745468587) (lf 794697) (lf 1711436586065690684) (lf 123157382692916))) (node (node (node (lf 24740957921293) (lf 138554572243056) (lf 24740957921293) (lf 24740957921293)) (lf 1392794) (lf 1153045214564843680) (lf 3260721)) (node (lf 1294488) (lf 117111478853765) (lf 130857723322538) (lf 3441009)) (node (lf 123705863905425) (lf 663631) (lf 62129722695729) (lf 10469531676)) (node (lf 130303739125925) (lf 68725987057755) (lf 14093884496544365527102) (lf 138551351017536))) (node (node (lf 9961593105864873607174) (lf 16980123837) (lf 13134568226422339960868) (lf 3473729)) (node (lf 85837127663781805736280084) (lf 44535120453641) (lf 59930162339885) (lf 3391869)) (node (lf 55528088969221) (lf 123709085556881) (lf 141303419314353) (lf 13422362664)) (node (lf 1433771) (lf 139103053766869) (lf 141303419248833) (lf 13422477384)))) (node (node (node (node (lf 4630585349) (lf 16913129596) (lf 4630585349) (lf 4630585349)) (lf 106114751783085) (lf 53332690034775) (lf 3326217)) (node (lf 14026940553) (lf 1432179870104141854) (lf 7584161895) (lf 3490133)) (node (lf 14966595743) (lf 12175328519692063703106) (lf 9298240007368016167116) (lf 704519)) (node (lf 1892527) (lf 6510272597) (lf 974953) (lf 125355869110316))) (node (node (node (lf 22541666164741) (lf 125359358771296) (lf 22541666164741) (lf 22541666164741)) (lf 1387141674136125460) (lf 6510321697) (lf 3277089)) (node (lf 117108525703317) (lf 811075) (lf 132506789404873) (lf 3539301)) (node (lf 106113677910173) (lf 7315628109) (lf 140203907735783) (lf 116558433779736)) (node (lf 11745452195) (lf 6376104027) (lf 141304224653501) (lf 138550545711156))) (node (node (lf 9887797121270329483268) (lf 68723839311925) (lf 6778806307) (lf 3424565)) (node (lf 2214797321) (lf 125907840311429) (lf 62129722712109) (lf 3391859)) (node (lf 1351843) (lf 1712335) (lf 111225344864161882050265136) (lf 116558702215196)) (node (lf 6936768500368374268044) (lf 68725987057749) (lf 17181958366) (lf 1695811))) (node (node (lf 1433759) (lf 12684992669) (lf 127558718357668) (lf 3178821)) (node (lf 121506840682651) (lf 5436416009) (lf 132507057873125) (lf 3539325)) (node (lf 55528894275589) (lf 132505178546321) (lf 9445818464107209818288) (lf 704552)) (node (lf 62125695688749) (lf 139103322218709) (lf 1157564758318907584) (lf 131954818023496)))) (node (node (node (node (lf 10000343173) (lf 123159530176596) (lf 10000343173) (lf 10000343173)) (lf 132504104607917) (lf 69825498701855) (lf 3211535)) (node (lf 1220629) (lf 1441187619047702576) (lf 7047274537) (lf 3277149)) (node (lf 1318945) (lf 1794255) (lf 1957999) (lf 16107044871)) (node (lf 1333122667527872548) (lf 794711) (lf 8389615707) (lf 139649520484396))) (node (node (node (lf 40134926082057) (lf 139653010145376) (lf 40134926082057) (lf 40134926082057)) (lf 12617949348) (lf 123710025212113) (lf 3457321)) (node (lf 99516339626117) (lf 55530236715013) (lf 131957033582792) (lf 3309933)) (node (lf 123708011454623) (lf 15906513101) (lf 140203773485231) (lf 126454038577176)) (node (lf 1417261) (lf 12765696389844770185242) (lf 140754468700348) (lf 12885549120))) (node (node (lf 112710479093893) (lf 33538661785629) (lf 59930162520101) (lf 3277117)) (node (lf 10671595675) (lf 1026937276964839556) (lf 68727060930661) (lf 3424633)) (node (lf 29139809902627) (lf 1712209) (lf 141303419363565) (lf 126454307012636)) (node (lf 8707709976289488437388) (lf 68725718556701) (lf 141304359002337) (lf 15301640259))) (node (node (lf 1187857) (lf 106115557138589) (lf 108203214782563847118798918) (lf 3162443)) (node (lf 6936696433977169445004) (lf 8560226109437932765320) (lf 130307900350637) (lf 3441023)) (node (lf 125906229436579) (lf 1786068) (lf 974947) (lf 16107044904)) (node (lf 35737416605737) (lf 139103322218653) (lf 3195139) (lf 14228774996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640271) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695672337) (lf 9298167940976811344076) (lf 3350935)) (node (lf 3288604689) (lf 103915996946589) (lf 16040927463) (lf 3342667)) (node (lf 8117414157133615890572) (lf 630851) (lf 139104396091597) (lf 11543085063)) (node (lf 810742502000967812) (lf 51132995510293) (lf 1666398940256026674) (lf 11543273516))) (node (node (node (lf 11074183301) (lf 139652204838996) (lf 11074183301) (lf 11074183301)) (lf 1080969475564880016) (lf 140202833862875) (lf 3178773)) (node (lf 29138736029701) (lf 106115489988768) (lf 7047258153) (lf 3342687)) (node (lf 35736342732817) (lf 5436448837) (lf 69826572574767) (lf 94568200896536)) (node (lf 1400875) (lf 6510256153) (lf 68727731888189) (lf 13893009460))) (node (node (node (lf 83572548509828) (lf 131956831289446) (lf 83572548509828) (lf 83572548509828)) (lf 1540250) (lf 1013431976714698912) (lf 3457325)) (node (lf 954862087250813060) (lf 125907840344261) (lf 16040960235) (lf 3342703)) (node (lf 123705863938193) (lf 14832738445) (lf 1974385) (lf 94568469331996)) (node (lf 97318390292621) (lf 14967070875) (lf 14093884496544902529118) (lf 125357211287616))) (node (node (lf 647185) (lf 12953559221) (lf 13134568226422340206628) (lf 3375425)) (node (lf 15944730714125) (lf 15436726471) (lf 62129722466349) (lf 3187075)) (node (lf 55528357437477) (lf 123709085556937) (lf 141303419347153) (lf 12080021544)) (node (lf 11879702699) (lf 123709890978005) (lf 141304224686305) (lf 13422420040)))) (node (node (node (node (lf 872488965) (lf 16107044943) (lf 872488965) (lf 872488965)) (lf 62126769446929) (lf 9298154428528259072156) (lf 3547567)) (node (lf 11879456909) (lf 9298023808193998979228) (lf 7047274597) (lf 3342673)) (node (lf 6375858207) (lf 745539) (lf 139104127590573) (lf 647175)) (node (lf 1026919682631049348) (lf 14295802005) (lf 8523800679) (lf 116559775957036))) (node (node (node (lf 581639) (lf 16107044950) (lf 581639) (lf 581639)) (lf 29140480991253) (lf 1144036915530023070) (lf 3522845)) (node (lf 83418980732527781374738436) (lf 140750441808032) (lf 7047028777) (lf 3391845)) (node (lf 53330676293649) (lf 6241755205) (lf 110621361574202983892762670) (lf 109961363914776)) (node (lf 11611234467) (lf 794649) (lf 1711436586065559612) (lf 125356405981236))) (node (node (node (lf 24740957888517) (lf 139654083887216) (lf 24740957888517) (lf 24740957888517)) (lf 1548349) (lf 1153045214430625952) (lf 3326257)) (node (lf 1253401) (lf 125907571875973) (lf 1941613) (lf 3457393)) (node (lf 123708011454617) (lf 647239) (lf 62129722499121) (lf 109961632350236)) (node (lf 130303739125901) (lf 53332555816989) (lf 14093884494345342271550) (lf 139650862661696))) (node (node (lf 1302673) (lf 12685058221) (lf 130307766132901) (lf 3506497)) (node (lf 85837127663781805736280076) (lf 5436416069) (lf 68726792233005) (lf 3416479)) (node (lf 29140078338053) (lf 132505178579089) (lf 9445818464107210014928) (lf 647208)) (node (lf 16040452267) (lf 121510733455517) (lf 1157564759124345056) (lf 123158724870216)))) (node (node (node (node (lf 1409392645) (lf 17046683727) (lf 1409392645) (lf 1409392645)) (lf 132503030849709) (lf 69825498701915) (lf 3195149)) (node (lf 11879587985) (lf 1432213954964602910) (lf 62129454243913) (lf 3359063)) (node (lf 1302683) (lf 1695949) (lf 8855504637150434525356) (lf 15033171975)) (node (lf 15436464290) (lf 712789) (lf 25233899624) (lf 126455380754476))) (node (node (node (lf 40134925950981) (lf 126458870415456) (lf 40134925950981) (lf 40134925950981)) (lf 1387137825643986964) (lf 53332555735073) (lf 3178789)) (node (lf 99516071190661) (lf 1613893) (lf 132506789388489) (lf 3359079)) (node (lf 123705863954589) (lf 7315496973) (lf 132507192058031) (lf 10201251864)) (node (lf 15772016811) (lf 8255152219) (lf 141304224522429) (lf 139650057355316))) (node (node (lf 95117487743109) (lf 35738221912093) (lf 7181492323) (lf 3473717)) (node (lf 10805780629) (lf 125908377182341) (lf 68726792478821) (lf 3252619)) (node (lf 11476967587) (lf 1695943) (lf 13577312605488510795824) (lf 10469687324)) (node (lf 8707709976289488486564) (lf 68725987057741) (lf 140754603065566) (lf 14227767363))) (node (node (lf 1695903) (lf 16980091053) (lf 129757741613220) (lf 3195205)) (node (lf 121506572230805) (lf 114912455614661) (lf 139104396091627) (lf 3359103)) (node (lf 88255274378863047984037892) (lf 132506252353681) (lf 9445818464106941382832) (lf 15033172008)) (node (lf 35737416622121) (lf 123709890928797) (lf 1157563658807279808) (lf 138551887888456)))) (node (node (node (node (lf 11074084997) (lf 125358553464916) (lf 11074084997) (lf 11074084997)) (lf 132503030833297) (lf 69825364451415) (lf 3244303)) (node (lf 29138736029715) (lf 1441187619047702560) (lf 7584161893) (lf 3211615)) (node (lf 35736342749213) (lf 1925327) (lf 62129856929895) (lf 16912449543)) (node (lf 10920940892388331913224) (lf 6510272537) (lf 8523833451) (lf 105565196386356))) (node (node (node (lf 79791760533807327459983364) (lf 126459138850916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12617949332) (lf 123710025212065) (lf 3522857)) (node (lf 117108525670533) (lf 55531042086981) (lf 1925227) (lf 3211631)) (node (lf 88521223381137) (lf 14832738501) (lf 140203773452463) (lf 131951596797976)) (node (lf 90671650296583557193433100) (lf 14967087323) (lf 1153060608667254972) (lf 13893107776))) (node (node (lf 112711552835717) (lf 68723570810925) (lf 59930430971941) (lf 3326269)) (node (lf 14698127515) (lf 1630279) (lf 62129722662989) (lf 3449251)) (node (lf 55528088969251) (lf 62128917192781) (lf 132507192107217) (lf 131951865233436)) (node (lf 4228259887) (lf 68725718491165) (lf 141304359002305) (lf 15435874371))) (node (node (lf 5435957261) (lf 139101174472885) (lf 13208400242012188368994) (lf 3195211)) (node (lf 8117288054694580748428) (lf 1044945627757707400) (lf 139104127639725) (lf 3539327)) (node (lf 99517413499013) (lf 1744981) (lf 974899) (lf 16912449576)) (node (lf 26941055115281) (lf 139103053717709) (lf 3227907) (lf 704591))))) (node (node (node (node (node (lf 1335429) (lf 15302516836) (lf 1335429) (lf 1335429)) (lf 35737416572945) (lf 8265136760400524181660) (lf 3449251)) (node (lf 5436088337) (lf 139100905971885) (lf 130857454854342) (lf 3178833)) (node (lf 4228128799) (lf 745549) (lf 139104396091565) (lf 12080021511)) (node (lf 1026919682631049378) (lf 1531274456545656852) (lf 1040503) (lf 109962706092076))) (node (node (node (lf 13221798021) (lf 15033172054) (lf 13221798021) (lf 13221798021)) (lf 3557187619) (lf 123710025195679) (lf 3227925)) (node (lf 29139004465157) (lf 140750441906352) (lf 7584161865) (lf 3490145)) (node (lf 53330676293661) (lf 6241787981) (lf 69826438291503) (lf 98966247473176)) (node (lf 1342130966160039970) (lf 696393) (lf 68726792364093) (lf 116560312827956))) (node (node (node (lf 109960827576452) (lf 138553901154406) (lf 109960827576452) (lf 109960827576452)) (lf 12617859226) (lf 1153045214564941984) (lf 3522861)) (node (lf 954862087519248516) (lf 112713432342661) (lf 15906726059) (lf 3375473)) (node (lf 123708011454621) (lf 8707854109071898083468) (lf 62129856946281) (lf 98966515908636)) (node (lf 130304007577771) (lf 1794203) (lf 14093884496544902529086) (lf 126456722931776))) (node (node (lf 647199) (lf 12953559213) (lf 13134550210374361710628) (lf 3408193)) (node (lf 18143888187405) (lf 1646665) (lf 68726792429645) (lf 3219847)) (node (lf 29139809902597) (lf 132505178579145) (lf 141303419347121) (lf 12885426216)) (node (lf 1450159) (lf 139103322218715) (lf 141304224686273) (lf 13893173320)))) (node (node (node (node (lf 1409359877) (lf 16107823216) (lf 1409359877) (lf 1409359877)) (lf 91880723694654925561987088) (lf 9298167940976408625308) (lf 3211529)) (node (lf 10805715081) (lf 69823350956079) (lf 57731273498697) (lf 3391829)) (node (lf 10805829787) (lf 876611) (lf 130307497500845) (lf 1695751)) (node (lf 1433763) (lf 120960574849172) (lf 8523800663) (lf 11543429164))) (node (node (node (lf 1122313) (lf 16912449622) (lf 1122313) (lf 1122313)) (lf 33538661720085) (lf 1843297) (lf 3178785)) (node (lf 86321931657349) (lf 565315) (lf 132506789404901) (lf 3424613)) (node (lf 87046200935750735069642768) (lf 7315497029) (lf 132507192090855) (lf 10201194520)) (node (lf 129204227498147) (lf 598041) (lf 14020088513050138345532) (lf 126455917625396))) (node (node (node (lf 42334217805837) (lf 139654889193596) (lf 42334217805837) (lf 42334217805837)) (lf 35738221977645) (lf 6913040483) (lf 3375413)) (node (lf 18143619751945) (lf 125908377247941) (lf 62129722712165) (lf 3482023)) (node (lf 123708011454609) (lf 778319) (lf 13577312605488510992464) (lf 10469629980)) (node (lf 103915728511141) (lf 68725718605909) (lf 140754603065566) (lf 13422362691))) (node (node (lf 1433745) (lf 12685058205) (lf 129757943210180) (lf 3522881)) (node (lf 88521223397525) (lf 44535120437257) (lf 110016382146554406048989228) (lf 3441021)) (node (lf 55528894341157) (lf 132506252353737) (lf 9445818464107210014896) (lf 1695784)) (node (lf 1450033) (lf 139103053766813) (lf 1157564759124345024) (lf 125357748158536)))) (node (node (node (node (lf 4630683653) (lf 17047347326) (lf 4630683653) (lf 4630683653)) (lf 132504104607919) (lf 69825498701911) (lf 3326221)) (node (lf 14027202705) (lf 1581121) (lf 62129454243881) (lf 3359067)) (node (lf 14966579355) (lf 1794253) (lf 9298240007368015970476) (lf 15301640199)) (node (lf 26940786647049) (lf 5839167513) (lf 8523849851) (lf 131952938975276))) (node (node (node (lf 22541666230281) (lf 131956428636256) (lf 22541666230281) (lf 22541666230281)) (lf 1387141674136010772) (lf 6510223393) (lf 3408169)) (node (lf 117108257235077) (lf 55530505183301) (lf 131957033582820) (lf 3424615)) (node (lf 106113677910169) (lf 14027432133) (lf 140203907735727) (lf 123155503644696)) (node (lf 15771984035) (lf 6241869851) (lf 140754468831452) (lf 12885450816))) (node (node (lf 95118293082253) (lf 68723839311917) (lf 106993846205060452603936802) (lf 3506485)) (node (lf 88520954912905) (lf 954875284611965060) (lf 59930565189677) (lf 3375481)) (node (lf 1400995) (lf 1827023) (lf 13577312605488242360368) (lf 123155772080156)) (node (lf 8707709976289488486540) (lf 68725987057693) (lf 17114710238) (lf 704579))) (node (node (lf 1695919) (lf 16980091037) (lf 1062977070777794724) (lf 3227973)) (node (lf 121506572230797) (lf 1044949476249747652) (lf 132507057873069) (lf 3383707)) (node (lf 99517413499043) (lf 8265082710607389065360) (lf 9445818463007429755056) (lf 15301640232)) (node (lf 62125695688745) (lf 139103322218701) (lf 3162371) (lf 139651399532616)))) (node (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (lf 132504104607889) (lf 69825364418591) (lf 3260687)) (node (lf 29139004465171) (lf 1441187619047604256) (lf 62129454227529) (lf 3244383)) (node (lf 35736342749209) (lf 1925339) (lf 69826572574827) (lf 17046683655)) (node (lf 1333122667058069512) (lf 712777) (lf 8523833435) (lf 12080144436))) (node (node (node (lf 84122371432581) (lf 131956697071716) (lf 84122371432581) (lf 84122371432581)) (lf 12148048020) (lf 123710025113761) (lf 3195179)) (node (lf 117110136348821) (lf 55531042021381) (lf 7449976939) (lf 3244399)) (node (lf 106113677893785) (lf 15906480325) (lf 8855513644349823500462) (lf 138548666662936)) (node (lf 90673421238059478307651620) (lf 1810651) (lf 139104060407996) (lf 116561118134336))) (node (node (lf 112711552966797) (lf 68723570810909) (lf 57731139018789) (lf 3277119)) (node (lf 14698143899) (lf 56630687899719) (lf 62129722662957) (lf 3473785)) (node (lf 29140078338083) (lf 62128917192777) (lf 141303419363561) (lf 138548935098396)) (node (lf 7449485359) (lf 105180088500219139439820828) (lf 141304358904033) (lf 16107044931))) (node (node (lf 2214731785) (lf 106115557073053) (lf 13208400238713586335814) (lf 3244363)) (node (lf 8117414157133615939732) (lf 1044949476249747592) (lf 139104396091621) (lf 10200743943)) (node (lf 125906229502117) (lf 6241820741) (lf 1007715) (lf 17046683688)) (node (lf 62125695672361) (lf 121510330736797) (lf 3252619) (lf 1695830))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2112428c2030535 0x20fa429c49d091a 0x214e429883d0926 0x215640c839b1035) (w 0x215e1cd83ad0e69 0x209c42cc39f0fd9 0xe6c1d587ea90b7 0x2242fc85b10bb)) (q (w 0x1b94324486182aa 0x1bb432846498c32 0x1b62431c6d90ca3 0x219e37588658dda) (w 0x21ae2d588698b2a 0x194a436c24d0b55 0xc7c206486f8c0e 0x21ce13e85b890e3))) (q (q (w 0x19fa43ac3f30b6d 0x1418985fd0daa 0x1a3e376868e90ef 0x21e63f8849b0ed5) (w 0x1ac243dc60d0cdd 0x21fe32a887d8d9e 0x17fc2fe488188ca 0x1b9c30d45fd800a)) (q (w 0x17fe002806b0bf6 0x1b6c441c6dd0cd1 0x1ad2443c29d110b 0x1bb437546b58dee) (w 0xa74445c6671113 0x223e43786ee911b 0x11c2448c1690461 0x1b8a449c50302fe)))) (q (q (q (w 0x53c03c48958c1a 0x5bc11848978276 0x26244dc25d1133 0x58c118489d80ae) (w 0x1ac3028622913f 0x188e05f82408c0b 0x1e2368c6d10b09 0xf6c2d648a18296)) (q (w 0x229626685aa9147 0x1e1a453c60d0cb1 0xe843f548a982c6 0xfe41f483209157) (w 0x22be20085be915b 0x60c00448b18a1a 0x48c15048b382f6 0x22de35a86d6916b))) (q (q (w 0x2245cc6dd0db5 0x1bdc37a48bb804a 0x22f6138823c8deb 0x22cc11d48bf8172) (w 0x230e459823e9183 0x9f411e48c58172 0x8ea464c0b9118f 0x233645988cb84e2)) (q (w 0x8ea35bc6dd0d6d 0x1bd436348cf82fe 0x234e44486c891a3 0x1a9a46ac38d08e9) (w 0x222c15046a78d52 0x235e20085ba8d53 0xc4c30d86e70cf9 0x54c45d48d980d6))))) (q (q (q (q (w 0x8ec46dc23d1177 0x237e08b80e091bb 0x20ca470c8b30481 0x1aba471c7c5029a) (w 0xdbc22646af8dba 0x239e3fd807891cb 0x1652474c4930b29 0x1b9c31f48eb891a)) (q (w 0x23b632886668c7f 0x1902477c50d0b71 0x22542ca46418dda 0x221414f466f8cde) (w 0x16e244ac49d0b2a 0x9f411d48f18a0e 0x23d637686ac91e7 0xb2423948f78d92))) (q (q (w 0x1ab643286ac91f3 0x1bc4322c6cf0c89 0x1836306862c90cb 0xbfe1a9835505fd) (w 0x119a316c6090ca9 0x1bc247dc44f091a 0x21942d548fd8d9e 0x19bc15048658382)) (q (w 0x165c27485aa91ff 0x221644282a09203 0x1ac42ca86090dbd 0x241629985d09207) (w 0x16da483c2870475 0x8da484c33f067a 0x18aa485c2a111da 0x5dc483462b8dda)))) (q (q (q (w 0x243e2c58772921b 0xa1c488c1770481 0x245643185949227 0x245e12782530f31) (w 0x1ba248cc1ad03a9 0x240c47d491b8dea 0xfec0a088e4923b 0xee41db8438923f)) (q (w 0xee61b2844c876f 0x6f40e084c3034d 0x130e13b85ba834f 0xc4a490c26d0489) (w 0x14842a749238cfa 0x249e164846e924b 0x912494c1ab0485 0x24a403c892b81b6))) (q (q (w 0x24be2c085ac925b 0xe1a498c5e511e1 0x182e32b860b0d26 0x1f0a32bc6dd0d21) (w 0x206a348c13f0282 0x8c2349c8210bca 0x172a499c46710fe 0x1bba2e5c5cd0af2)) (q (w 0x223c2d545cd8dba 0x24de2cb85aa926b 0x24e612283c50bad 0x1d5249dc44f08c9) (w 0x19ec189493d8b16 0x7a403c45f98bf2 0x161c2ca467b812a 0x25062828320927f)))))) (q (q (q (q (q (w 0x250e10f821700f1 0x1d524a2c26b0b75 0x24f42ca4947872a 0x252e1cd87549293) (w 0x25363a684ad0e85 0x11ba4a7c4a90e85 0xde4190495189e6 0xb24237850109e6)) (q (w 0x2556064807892a7 0x254c3ac84a50e85 0xe543a984890ea2 0x254c4a7875c92a7) (w 0x254e2978486929f 0x15b24a7c94f0ea9 0x13fc2db495789ea 0x256e29885d092b3))) (q (q (w 0x25244a6894f1291 0x253625888f89293 0x25763a684a70eb9 0x224afc27d0b75) (w 0x18924b0c18102f2 0x1405685f70dca 0x258e43385aa8c4b 0x197e30f86c10cbd)) (q (w 0x8ea14ac06b052a 0xf04070496584ca 0xd0c263832092cf 0x25ae12e823092d3) (w 0x61e0c380070319 0x8c20c6c6f70d29 0x454070469590c6 0x11942bf85aa92db)))) (q (q (q (w 0x25c6445829a92df 0x762450c1391141 0x11924b9c2750362 0x1ac44bac5af0afe) (w 0x195430386090dde 0xb3423946078ca6 0x25e602f81da92ef 0x180618986010d01)) (q (w 0xb3c23a46818d36 0x25ee02f81048d37 0xa724bec5891091 0x19fc189497f8246) (w 0x220e44186388cff 0x18e24c0c4af08e1 0x220c0d146398dba 0x1826304863a9107))) (q (q (w 0x8f24c1c05f03b1 0x2e411e4985817e 0x186e30d806a930f 0x8ea4c4c4db0b55) (w 0x23f4358498b84f2 0x83c324806a8d63 0x8641098078841f 0x23f646985588c93)) (q (w 0x18b431d498d8b56 0x18ee35884648c5b 0x16be2c085830b5e 0x16fa4c7c3f5071d) (w 0x12840d14991899a 0x9b4120499382d2 0x1a163428312932b 0x16b24cbc2530f99))))) (q (q (q (q (w 0x2a4412499987ae 0x6c06b80449337 0x14142db499d811e 0x26862998486933f) (w 0x1b2a308c6d50c21 0x19da4d1c6db0dba 0x17dc00246778daa 0x4f408245f78dca)) (q (w 0x165c2e449a580ae 0x194c2e685ac934f 0x209a329c2330b9b 0xe5441349a98b16) (w 0x103c18b84089357 0x103e25a846e8813 0x16524d6c2690551 0xd7c2ac49af8952))) (q (q (w 0x26ce43385b09363 0x26d627484e3107d 0x26aa4dbc2690489 0x17844d649b98746) (w 0xd641a98574935b 0x21c618c88709377 0x112c1ab842900f1 0x26fe1b8844a937b)) (q (w 0x27061d483950e69 0x31c12580070371 0x36407c887112ce 0x10a40f489bd0122) (w 0xab42e985d10876 0x8ac2f1814d0552 0x1e0dd837d0b42 0x1c063c3950f81)))) (q (q (q (w 0x1de2003c9b91382 0x3e643c84ad0932 0x10ee0b781630eed 0x21c62d786070461) (w 0x36243cc3951051 0x26bc3b949bd815e 0x1b6441889c38b0e 0x138c2d886eb0dda)) (q (w 0x1c1ca83c904ba 0xcf419c82f68dd7 0x25f62c3897c938b 0x1faa4e3c4a70ed5) (w 0x272e1ca89c9874e 0x1bac4e6c3951059 0x4fc0a684088dd7 0xd0c2628320939f))) (q (q (w 0x17324e8c5750aee 0x2a441882370b2e 0xe541e483f9129e 0x15b427988288b9b) (w 0x20ac2e683210a5e 0xdbc2f583950912 0x129424d83bd06ae 0xdbc225877302c6)) (q (w 0x17361ca825d0bd6 0x16541d18395104e 0x253e1be85a1139e 0x253c4e7c3a30e6d) (w 0x2a40a3872093a7 0x58c2ca82370b9a 0x19c432c89d30e46 0x1d042cb85ad0de6))))))) (q (q (q (q (q (q (w 0x173612e83c9129e 0x16b42cb889f0efd 0x19c43778659125e 0xf2436d86e30dba) (w 0x162c418465984ba 0x19642e646db8b0e 0x1bac06389cb0db6 0x66a003c0070752)) (q (w 0x38c20645cd8c5a 0x12cc29985748cb3 0x1bae13382aa8dbb 0x2641a280570819) (w 0x22761b9889c929f 0x274e18a831b0809 0x1e4a4eac3c10489 0x6ac12349d782d2))) (q (q (w 0x187e360861e93b3 0x103232fc65f00d5 0x16b24edc3150636 0xd4c22549dd8b2e) (w 0x2a432949df86ae 0x14e42e8465384be 0x1864372862e93c3 0x107446c49e380d6)) (q (w 0x384122441f883e 0x279e26285d093cb 0x11da4a7c01d129d 0x253c0ed49e98a06) (w 0x70c0488028929f 0x2419e8339129e 0x3cc07a80f7080a 0x24b44ea81ad12d2)))) (q (q (q (w 0x9cc4e98243048a 0x2207ac5a106fa 0x5a439c494f835a 0x219c2d449698e46) (w 0x90a4e9c597127e 0x27b613989eb8362 0x27be07a87bd115a 0x22b24f8c3a70f71)) (q (w 0x12a449f48ad93d6 0x22b613f88ac93e7 0x22b44fac3950ffd 0xa9207ac0f513de) (w 0x110415348ad84ce 0xea43a04441854a 0x1024133844093df 0x75a204c5a106fa))) (q (q (w 0x2552220c343068a 0x84c2d0837d13b6 0x31c4e084090432 0xe543c740f581ea) (w 0x1e00380f50813 0x3d632586c10c65 0x1112325c6f50dad 0x1b9c35e46c186de)) (q (w 0x19f618985290cfa 0x276e28784fb0641 0x253a44ec0431139 0x27de0ed81d500b2) (w 0x240d6c1ad0485 0x27ee13980af13f3 0x27f610e821500f1 0x22368c6f70da1))))) (q (q (q (q (w 0x10942e949ff80b2 0x280e2c184649403 0x2392496c2731259 0x21f42354a058bbe) (w 0x82c46c4a078dbe 0x147e2a785590a3e 0x282625284a9107d 0xa4a2fdc5fb0009)) (q (w 0x434105865f8cbe 0x15440fb85c50aa2 0x59c2fe4a0b8b8e 0x1baa506c229044e) (w 0xf6c3294a0f8bc2 0x187e30f806a8ca7 0x11f2456c8ad018d 0x284e2908a11889e))) (q (q (w 0x1e250ac5e10559 0xd642a1437186e2 0x10ae1ab842a8a87 0x1502216c3570859) (w 0x26e442a454186b2 0x14fe1ac853e90ab 0x19ea1bbc35306ed 0xd2c1b1467b86b2)) (q (w 0xb8601682e086c7 0xb0201ec02b0079 0xd3c21042c1855e 0x108e1a784228843) (w 0x14a2296c3510a59 0xd44295452986a2 0x115e15984568a57 0x25ca49dc48d1275)))) (q (q (q (w 0x86c507497389fa 0x23ae2c488ea941f 0x19f250bc58911d1 0x26ec4e8467d86a2) (w 0x16301800493a3 0x1aa301c61d00d5 0x188403546198c32 0xc4e341831280d7)) (q (w 0x115a1ddc6970775 0x1b4c2c244578d56 0xeee37b83ba8b0b 0x161230ec6cf0d99) (w 0x19c432345858dda 0x18f6338863c8c43 0x185230cc6e50c31 0x1b9c33a46158dce))) (q (q (w 0x17ee37385fa8c8f 0x19e2338c6e71245 0x1b5431346758daa 0x1ae351806a8c4f) (w 0x184a189c6a30625 0x198c30b46138cc6 0x18a633186288c2f 0x1972326c6630c99)) (q (w 0x198c002465d8cc6 0xd3415882e0800b 0xb8e1aa82e285c3 0xc82172c35505c9) (w 0xc82331c7bd0362 0x5d233cc1d709ee 0x17f431a867f09ce 0x5a43ac41758bee)))))) (q (q (q (q (q (w 0x166433f46358e86 0x16c42d583d107ba 0x1e406d82468d07 0x1ddc26d877a8d2f) (w 0x84c10c86968d47 0x8a42fe469784ce 0x3744db46ab844e 0x10c1b980988d9b)) (q (w 0xe7c1d787348d9f 0x1b4c455872c8da7 0x1b561cd87fe8da7 0x20ec372c39b1061) (w 0x209c1d087368dcf 0xeac40146ed90ae 0x1b5440146f78fce 0xa9406486489157))) (q (q (w 0x14e4265492384ce 0x21430286a49433 0x16b408483b30842 0x22244d3829d0536) (w 0x1b8c36c86f510f6 0x236250dc5970dae 0x17fa50ec1f909a2 0x1dd250fc76d0ed2)) (q (w 0x3aa510c833094a 0x88a075c3d7024e 0x80c2ac4a2380da 0x289e0ff8558944b) (w 0x8ea514c35d11b1 0x2ec0044a2b82ee 0x1e2c4a08796945b 0x7f402581c0945f)))) (q (q (q (w 0x105420d88d883fb 0x28c626685bc8837 0x11fa519c5070b79 0x14842e34a35889e) (w 0x9342df4a378b1a 0x23de47b85509473 0xc8251dc16508c9 0x142c27c8a3d8f4a)) (q (w 0x290631e81a0947f 0x290e227849108c9 0x291614782910c05 0x275a523c1631215) (w 0x1ef419049d782c6 0x292e14485ba9493 0x8c2526c51b0ba1 0x13e42df4a4f91da))) (q (q (w 0xb14258846e94a3 0x2956162840e94a7 0x295e290858d0b89 0x19fa52cc2810551) (w 0x1dbc1904a5b89ba 0xd441a785c494bb 0x41c08485c894bf 0x298e34e842094c3)) (q (w 0x210c532c50d0b7d 0x179c41b4a678f36 0x17743dd4a698bd2 0x11842a84a6b902a) (w 0x29b60fb81e30336 0x29be1a583510aad 0x29c62ed85d9106d 0x29c442685e51075))))) (q (q (q (q (w 0x29ce126824094e3 0x68253ac03b033d 0xa72008c19b0022 0x5640cd4a77824e) (w 0x5760ae846494f3 0x1e0a53dc6ab0cfd 0x28f253ec1ff0412 0x29fe3c0851109fa)) (q (w 0x2502540c1ef0555 0xc824a0c83f100e 0x13fc2858a83901e 0x141c2888a82950b) (w 0x292428287c8950f 0x250654289409513 0xc82545c57b0b29 0x204c1904a8d8ff6))) (q (q (w 0x2a4602f8346951f 0x68a549c0590051 0x180a54ac03302d6 0x80c3b14a978252) (w 0x1f6c38b88d89533 0x1e1446c4a9b900a 0x11c254ec7890e0a 0x114c0ae4a9f8962)) (q (w 0xd2c1a8854e82bb 0x2a860bd800888a7 0xf64551c4e10b51 0x2a9e5168756954b) (w 0x2aa613d82790e89 0x1fa21efc68107bd 0x177c4214681875e 0xa82555c83f1066)))) (q (q (q (w 0x1aea094c2070252 0x262a35dc4ef0626 0xa3c14d4aad82fe 0xa4414e4aaf83ea) (w 0x2ac655788d9023e 0x2362559c21b1159 0x173a55ac7010e96 0x77c33e4ab78a62)) (q (w 0x2aee0ef819a9573 0x41255ec3d70ea5 0x114451d4abf80ae 0x2ac60948ab09583) (w 0x15b2561c51b0b89 0x5dc0044ac585ea 0x8ec564c17d158f 0x2b360128ac69597))) (q (q (w 0x2b2a45ac2091169 0x9fc3c04acf850a 0x9fc3ab4ad18e8e 0x7fc4c64ad38f22) (w 0x5dc5534ad589c6 0x8f2553c23b047a 0x13a451d4ad784f6 0x5fc142823a95b3)) (q (w 0x16ac447823095b7 0x2b7626d8169111f 0x2b7e2d588d30a9d 0x163e2c784170b89) (w 0x13a443e86f10b55 0x9fc1554ae195b2 0x5dc5164ae38436 0x1542572c23d0476)))))))) (q (q (q (q (q (q (q (w 0x2b9e49b88d391a6 0x153a29dc53b0ba1 0x16c2574c5c511a2 0x177c4ad4aeb8d52) (w 0x2bbe05c899495db 0xf416086470c1d 0xbc400983ad0746 0x135e26b8ac08c8f)) (q (w 0x111a4aac19312a9 0xdc2560c3e5084a 0xdc6223844d0852 0x2bc61f883690899) (w 0xc02579c9150465 0x19d433f4af586de 0x4640654af785c2 0x2bee0ab81b895f3))) (q (q (w 0x2bea57ec1730469 0xd9c1a34afb83d6 0x2c06090829c95ff 0x92c121826901c1) (w 0x220e44182a09607 0x10b2582c4ff0b71 0x5a42334b078226 0x2c2e1f585ba9613)) (q (w 0x8ca586c4df0aa1 0x12ac2ab48ed91da 0xb7c23d4b0f86be 0x10e609384389623) (w 0x290a589c02705ad 0x7a42a14a4382d2 0x28a22a1c5770ada 0x2c411e4a2986c2)))) (q (q (q (w 0x2c5e2cf88d8962b 0x2c5a267c4cf14b5 0x2c4c2374a5b8b3a 0x2c5e16f84809627) (w 0xa9a58cc1630345 0x90258dc1330c92 0x95c14d4b1d82b2 0x2c8605c823e963f)) (q (w 0x16c2591c0170c49 0x5fc11f4b258d62 0x284e2458a12964f 0x1712045c08b008d) (w 0x12544924b298dea 0x2834119492586be 0x16642d54a0d846e 0x7e450e88d91657))) (q (q (w 0x2cae2688b2a943b 0x2cb624b85230aad 0x2cbe147829111b1 0xe3c0ac809b046d) (w 0x66a598c2c9129a 0x2cd62508b3382d2 0x135433f4b378412 0x2cee2bf85a89673)) (q (w 0x8c247ec8fd0b61 0x2943554b3d9406 0x118a59fc2370462 0x104c46c4b418afe) (w 0x4b415044138832 0x4b446c4419840e 0xccc1e5867e9687 0x16b25a2c5ad0b56))))) (q (q (q (q (w 0x2d261e58b478b36 0xe3a5a5c4bf10ed 0xa143114b4d8166 0x2d3e126823a8c47) (w 0xa825a8c1610461 0x13642d54b538256 0x22dc2404b558b32 0x162424d8594916f)) (q (w 0x2d6625789a096af 0xaa415381110cf5 0x204041855896b7 0x2d762f085d08103) (w 0x2d7e0a1813300f1 0x11aa5b0c4af1125 0x12bc2374b6382d2 0x2d9e0b7821096cb))) (q (q (w 0x2d9a5b4c1610bf9 0x160c2334b6782d2 0x27c1194b6b8462 0x5cc35585fb16db) (w 0x1a542ca4b6f82c2 0x15ec2c184a502d2 0x2dc62ec89048d2b 0x2db25b9c1df08f9)) (q (w 0x27c2fe4b758d56 0x2de629e85d096ef 0x24da5bdc92f0461 0x19cc1604b7d90ce) (w 0x16042d54b7f8bee 0x2e060b784e912d6 0x16ac1e883dd1671 0x1604113892f0bfa)))) (q (q (q (w 0x8dc118809f014e 0xf445a34b3984be 0x2e0e31d8900968f 0x16aa5c2c53316b9) (w 0x8d25c3c59909aa 0x2e260b48229013a 0xa6a5c5c17b0475 0x2e3e1298b8d8412)) (q (w 0xc825c8c0270011 0x165c4cc47518ea2 0x97c12887ca9727 0x2a40518732972b) (w 0x2e6600f82da972f 0xbda5cdc1150195 0xc541a983551732 0x273e4e787329733))) (q (q (w 0x2e761d28397104d 0x2e7440d839d1031 0xd5c2e7439d939e 0x16345094b9d86b2) (w 0x113c24584649427 0x2e8629b85d0973f 0x2e8e3e382030f29 0x2e963df82030f19)) (q (w 0x2e9e3e082030f1d 0x9125d4c2571201 0x9bc11e4bab84e2 0xa3c29385c6975b) (w 0x138c49b45278b1a 0x2ec6266846e975f 0x1e3a5d9cb9b0495 0x17125dac75504fe)))))) (q (q (q (q (q (w 0x94c3944bb78b2e 0x21da5dcc73f0e4e 0x2d125ddc2b70576 0x123c51a4bbd970e) (w 0x5bc26f8b9e891f 0x2efe1cc87a8946b 0x9ac5e0cb9b0489 0x2f1620b87729787)) (q (w 0xaa25e3c4f90b71 0xe643b94bc984d6 0x2f3605e80089797 0x105620b841515ed) (w 0x155604380850aa9 0x2bde12581151605 0x2641a380f301c1 0x7240e181cb048a))) (q (q (w 0x72602a8027003a 0x72e14584fd0b79 0xc825dfcbbf0f41 0x5cc2334bcf902e) (w 0xd42ff42bb8576 0x9c42dd40358072 0x2f4619a80ec8bff 0x16e25e9c4ff124d)) (q (w 0x3c3124bd589fa 0x2f6631e819a97af 0x2c12316c62d0461 0x55c0ca4bdb84fa) (w 0x93c533884e97bb 0x412533c24d04a6 0x1e2c1904bdf93fe 0x2a1627c8a8497c3)))) (q (q (q (w 0x2b42543c4fd150d 0x13fc5b24aa99552 0x28be5438a2e95a3 0x2e8252ac50114a9) (w 0x2e6417f4b658bc2 0x3ae12c80ea9733 0x287a596c1f71659 0x1d3c55a4a1f8e06)) (q (w 0x2f8e13989f8956b 0x10525bfc2af16fd 0xd3c20d4415869e 0xdc64ef83708837) (w 0x104a20fc34f083d 0xd2c5144413869e 0x2c6e13f8b1a9453 0x29b25ddc2af1775))) (q (q (w 0x114c28f4a6d8942 0x147e1068a1c88a7 0x1052505ca5f1415 0x14bc26544158562) (w 0x40a50ec1b109ee 0x13dc5474be581ba 0x9cc1224be78a12 0x2fae0be800897d3)) (q (w 0x225f6c50f08e9 0x278c0974bef82a6 0x14042798a8e93c7 0x59c0ad85fc97e3) (w 0x2eb60588bac97e7 0x2d45fac1910011 0x2fe61ea85b097ef 0x94c59f4bfb89ce))))) (q (q (q (q (w 0x2ff60b48174967f 0x90a5ffc4f50b71 0x3741224c01898e 0x30160d581d29807) (w 0x1712603c4f308e1 0x16f2604c5c903c6 0x5944324c0b89ea 0x1b2c2a8486589d2)) (q (w 0x303e29088f6981b 0x22e4232857b135d 0x106a608c4a90d5e 0x2992609c20b03ee) (w 0x29c3554c158516 0x81c60cca45182f 0xa8414e82370462 0x24bc1194c1b84a2))) (q (q (w 0x16aa60ec6511112 0xd0c2dd4c1f8af2 0x48c4854c218b72 0x136c2354c238146) (w 0x309e1298236984b 0x188a5e5cbcb0ed5 0x142433c4c2982ee 0x13f4190467983ae)) (q (w 0xe643dc4c2b8a22 0x1dd41048836985b 0x5e4287869a985f 0x30c613981ac8d37) (w 0x30ce3d882090ec9 0x24fa61ac3ff068d 0x30de1298b7d96fa 0x11261ccbd90dc5)))) (q (q (q (w 0x129440e4c3b8122 0x1c3df4c3d8ee2 0x21f4377896e987f 0x1eba620c65510de) (w 0x1aaa621c83d02d2 0x2e7a622c2370156 0x24fc4244b9f981e 0x311e4d18550981f)) (q (w 0x12943b24c49927e 0x28243bd4c4b8f5a 0x2c7c4458900989b 0x122c47b488b84ae) (w 0x122e10184df146a 0x17a40a383fb0891 0x100c1f7832091ef 0x258e4b18b56946b))) (q (q (w 0x313e40183d70ea1 0x9643d286230ea1 0xc6c18e831504a6 0x31461d185ab0ff6) (w 0x1fec1d38b990fcd 0xd641aa84869733 0x3156060800898a7 0x12d447c83a30ff5)) (q (w 0x112262bc8030dee 0x9841e48751028e 0xd5c18a89370b52 0x165c18d831d06a6) (w 0x205c62b8b5710ce 0x2e7262bc76f173a 0x175440b4c598bb2 0xd6436c8889126e))))))) (q (q (q (q (q (q (w 0x240c49d4c5b86ae 0x2d644054c5d891a 0xd542c38589102e 0x21b6436823a98bf) (w 0x165c630c5d7102d 0x19fa631c35706b2 0x94c49b4b7796ee 0x319e16f87fe98cb)) (q (w 0x93412e88c10f49 0x31ae0a689de98d3 0x165c24d8c6910d5 0x31b6243880a98d3) (w 0x317c1aa835918d2 0x17845ce4c5f8f16 0x258a62fcc5f102e 0xd545ac880b18c6))) (q (q (w 0x258c6364c6984ae 0x95c63488170b2e 0x1e2c4098c5f0f7a 0xc6c1ac8503150a) (w 0x1dbc266880f06aa 0x31a661c859498bf 0x26ec2ec88170b0e 0x1464110816503f6)) (q (w 0x1c418e83150f16 0x1ef440384a500ee 0x314e629880a9377 0x24ec0ac86231731) (w 0x1e943a888f518a6 0x165412982590db2 0xc542cb858710d6 0x201c25284cd063a)))) (q (q (q (w 0x26ec5438be70f7a 0x203c18d876f18be 0x31b62ef8b9c98a7 0x1b644448c511006) (w 0x31740ac8c6316ae 0x202a628c7bd0b12 0x314c40b8c511342 0xc6c4dd8a8717ce)) (q (w 0x201c266880f06aa 0x110a4d0c76f18be 0xd5c5cc89bb87e6 0x86c28c88ab06a6) (w 0xd4c18a83590aea 0x17ac4554b99863a 0x203c62f89a11732 0x16a41e484429343))) (q (q (w 0xd4c1ab86d91112 0x161c37b859518c6 0x12242598b9d102e 0x1e940ac886c9733) (w 0x23d44448a431276 0x202c5ab86d918c6 0x1dbc26688131732 0x201c40789a10ac6)) (q (w 0x2e6636c8b5690db 0x2e760b2893b11ea 0xe9c3fd89bb0ded 0x2e7440584b30fce) (w 0xd4c1ab886d145e 0x1dbc266831b063a 0x201c40789a10ac6 0x161c62c881690db))))) (q (q (q (q (w 0x2e762c587fe9377 0x2e7412b8c5b0b29 0x1ef462b880a98a3 0x11b43c5881318a2) (w 0x21b42818a85095e 0x13344d084890ac6 0x2b5a236c80f0636 0x17ac63545638162)) (q (w 0x1ffa436c80f1156 0x2fc56b49a18742 0x26864d0873098a3 0x175a436c7bd10da) (w 0x203a629c35706b2 0x46c2244c5798da 0xd5c0f7856b0542 0x46c222456b86a6))) (q (q (w 0x21ec1a983570542 0x107a62cc5950dc6 0x17242e38a1b097e 0x1bd43e9870f0692) (w 0x22242d683330dae 0x2c444054c5b8db2 0x201c25a84af0fce 0x122426084bf09aa)) (q (w 0x188c6148bea9623 0x2c4421085c498bf 0x1d445a388d9097e 0xa4430286a518be) (w 0x7ec103878b18b6 0xc6c18e831518b2 0x200c3e9870f0692 0xf2436b86f50d6a)))) (q (q (q (w 0x1b6444485ad0666 0x21ec5578c6310d6 0x1a9624485950dc6 0x41411c8021158d) (w 0x2ac439881410162 0xd2414287ff1622 0x1b5c35a87d30e1e 0xf2462b88170666)) (q (w 0x318c36c88890b5a 0x203c40186e310f6 0x2ac45d6873098b3 0x1d4462c878b16aa) (w 0x1a943fd83db079e 0x16b41998c57102e 0x1b8c36c887b1112 0xc7418a859510d6))) (q (q (w 0x1f4c38783490636 0x318c4018489101e 0x22352cb9d0ede 0x2b943a84ab19456) (w 0x93412b82590f16 0xc6c18e83150d4a 0x205a352c6d510da 0x1b644448c5713ba)) (q (w 0x16b236acb9d0b2a 0x165436c888918c6 0x1bda572c48904a6 0x162440586f78966) (w 0x122440786d515ca 0x12fc23e46d584a6 0x116435d84c18982 0x12243e983490972)))))) (q (q (q (q (q (w 0x1aaa572c80b173a 0x8c411b88fb002e 0x12d44038bbd02d2 0xd2437b880b15ca) (w 0xf541e587d30e1e 0x1b8c45386d70d6a 0x165436c888911ea 0x200c36a8b9d10d6)) (q (w 0x1e941298489101e 0x318c3b7886d0d4a 0x58443b46f78376 0x2c441ef86bb013e) (w 0x1f4c38783490ffe 0xdf419986b5101e 0x171414884209007 0x19fc25f8b110b8e))) (q (q (w 0x8c4355869f15cb 0x1f4c38783491006 0x1bd435a8253101e 0x11fa401c3330b2e) (w 0x14a423382c118ce 0x1ae435f867309de 0x89c11486ab0bee 0x1f4c38782310b06)) (q (w 0x5644fb45f786fa 0x30242e282730bee 0xc445a383b30ea2 0xc6c18e83151006) (w 0x10bc0dd848908da 0xf242b588f50d6a 0xccc2cb86f5101e 0x94c62b881718ca)))) (q (q (q (w 0x2d442fe456b9112 0x2c4433f86bb0d56 0x1fec05083cf0ffe 0x1f4c38783490ad6) (w 0xccc35a81bb101e 0x94c62b881718ca 0xd24572456b9112 0x17de34f85970fa6)) (q (w 0xc4427781690edd 0x8dc35586b90bee 0x1f4c387856b0466 0x203c35a842f0376) (w 0x205c63283330dea 0xc46444825318ae 0x1d4422281411341 0xd4c1ab8315168e))) (q (q (w 0xf24129831b063a 0x17de0b3876e8ad7 0x29c1ef8b110ffd 0x15ac2fb82370156) (w 0x205c63283330622 0x21ec453888918ae 0x1b5c37186d90d6a 0x1bdc2178b9d0b2a)) (q (w 0x203c3e983490daa 0x1a943d282530912 0xa4401a431190da 0x89c1148b1f0346) (w 0x2abc0b1889f03f6 0x201c25a876f0fce 0x222462b8b81102e 0x1b6443d88a70c7a))))) (q (q (q (q (w 0xd245ce85950dc6 0x122440787d30e1e 0xc443c588ab04a6 0xd643686a50f4a) (w 0x180a188c1fb0335 0x1d422b5c03d0c22 0x94453b45f7975a 0xfec13b85bc8ce7)) (q (w 0xa8408d89de8d4b 0x1b8c43d85b9049a 0x7bc4dd84890b2a 0xd6440785e50ae6) (w 0x204c455835308da 0x1e9201ac86d006a 0x1e2c12782550bee 0x1ef418d831d062a))) (q (q (w 0x1b5656482408bef 0x1b8a37bc163046d 0x201c25285951482 0xbfc17b82c9005e) (w 0xd543ff839f0fce 0x203c5ce857103de 0xbfe1ac835308da 0x1dba236c8b90b29)) (q (w 0x27d43fd42ff85fe 0x2201ac03505fe 0x95c57042ff859a 0x203e1368aca9007) (w 0x2c5231cc6390335 0x2ec5f7486d8512 0x54c0c449bb8476 0x27724fac02513bf)))) (q (q (q (w 0x18f459a4a418792 0x2b9614585be94ef 0x2c4602c80af0209 0xb241c7899d05f1) (w 0x111408d8895100e 0xe543f387fb07e6 0xd4c1ab87ff073e 0x22ac01a820906aa)) (q (w 0xd5c2eb88170b0e 0x30621aac81306b2 0xa8411b889f024a 0x1654371887b114e) (w 0x1e943a8878b02c6 0x934138827704ea 0x12a43e9870f0692 0xc542c380350412))) (q (q (w 0x8da3f3c31d0636 0x38c07047fb982e 0x187c319812f112b 0xa3c387834900ea) (w 0x6824cec31b0522 0xa844ce8b5180fe 0x10bc01a82090952 0x205c3f382451156)) (q (w 0x1b8c31e887b18a6 0x504588894e933b 0x1d42fb80e107f6 0x90c12282970636) (w 0x17dc4ce893e8bef 0x22ac01a84a90e62 0x17de62988170fce 0x1f9c2fb80cd1781))))))))) (q (q (q (q (q (q (q (q (w 0x204c1aa8c53102e 0x38447b88aa86ab 0x91418d807506a6 0x1ef4409835704d6) (w 0x4fc152435586aa 0x7fc0b1819a8bef 0x76c59385128e63 0xc544a780590176)) (q (w 0x1f9e01a8545063a 0x3182409c2591169 0xd5c1ac825d16fa 0x22ae01a83550952) (w 0x26f247bcb151341 0x6440d08009005e 0xd8a4a7c0350952 0x1a1c1498063162e))) (q (q (w 0x134418985f90cc2 0x155c086841d09c2 0x148451b8a571416 0x10bc3ff894f1016) (w 0xaa415285ed03de 0x1c3c1a48297027e 0x168425485450fa6 0x1b5c37a86b51342)) (q (w 0x1b7c30e86e30c7a 0x318c5ce8035135e 0xd5c2eb881706aa 0x25844fb429386b2) (w 0x136c27188070f16 0x1ef41128c65099a 0x22242a2807700e2 0xd5401a89af0db2)))) (q (q (q (w 0x175c40b8293173a 0x23dc3d2835706b2 0xd427188aa8527 0xa4c070434986aa) (w 0x1e2a149c31b00ea 0x9bc13987a50692 0xc6c03a80e10526 0x13841ee85b080eb)) (q (w 0x92456487e68527 0x1d41268244883b 0x2b2445989de8cc3 0x21aa387c23b004a) (w 0x9e43c584e3173a 0x318c01a84a911ba 0x1e2a330c66106aa 0x1e94122834904ce))) (q (q (w 0x313a330c0750cc2 0xf24122844904e6 0x222415085ad0236 0x17bc37186d910f6) (w 0x1e2c5ce85d7135e 0xd5c18a83590692 0x151418d831d06a6 0xd5463180750b42)) (q (w 0xd433087bd0412 0x138c490878a8693 0x318c03a84a910d6 0xd243d2803506aa) (w 0xd4e1428b148693 0x1e921a4cb9d0691 0x94c3a8878b083a 0xd24126825904ae))))) (q (q (q (q (w 0xc5433087bd044a 0xc6c03b8071063a 0xd542d080350a8a 0x13842d8403580ea) (w 0x1d62708bf880e3 0x21aa01ac0350edd 0x138c57340778b12 0x29400243158406)) (q (w 0x8341504005813a 0x20c2ab431b825a 0xd261278850863b 0x16e21aac2750b7d) (w 0xff43a8435784d6 0x2a3a1acc40107d6 0x208c3af83ff07da 0x20a4286878e883b))) (q (q (w 0x1dbe164838e8cc3 0x15e42be825315b9 0x15f452782a08f17 0x94447688b48f4b) (w 0x68a3dec57d0146 0x112316c57d0c5a 0xd4324408f811e 0x137c2508a3a8c93)) (q (w 0x1f9e25084648fa7 0x235a3e9c57b0fa5 0xad41c747ff84ee 0x1d12405c469100f) (w 0x205e20083590362 0x214601a89d50641 0x1d22455c997109d 0x23b65ca875f04a6)))) (q (q (q (w 0x23de0c082d308ed 0x2f4490c2d1071d 0x23de28788f6929f 0x245c3e5825d0f05) (w 0x11040128104932f 0x213a220c05f03a6 0x1f1a4cec79b04ba 0x8c24d0c84704a6)) (q (w 0x140c49348819102 0x1e601a8078937b 0x225a496c0351259 0xd44504897806a) (w 0x250e01a89429143 0x248a4efc03513f9 0xd41904923806a 0x1a5e01a86968643))) (q (q (w 0x2d7a4aac03512a9 0xd458d49fd806a 0x19e601a8678949f 0x30aa4edc03513b5) (w 0xd451a4b11806a 0x26662bc8998806b 0x2251ac38908e9 0x275c3b14b1785aa)) (q (w 0xa2c46b49d78876 0x187452685569637 0xf241c74b5f8caa 0x2f061fe8a48973b) (w 0x18b22c8c5911031 0x2e725fcc16303f6 0x1e1a60bc09b056a 0xfbc54648f191e2)))))) (q (q (q (q (q (w 0x30ae2dd84fd1833 0x313e40d83fb0ea5 0x1742629c3ef0641 0x293c1544b5b96b6) (w 0x315e2bc8988949f 0x315a62cc53700f1 0x12a43f94c5b8dde 0x13d45444c61895a)) (q (w 0x13344474a898f92 0x12c44a6892702b2 0xe3a447c5790afa 0x24631c2cb017a) (w 0x162c1d6882698cf 0x31b6165838e98d7 0x16ea637c58b105d 0x12cc2b64c71849a))) (q (q (w 0xb545fa4c738a66 0x7461d4c7588ea 0xbdc172894d0dba 0xb241b784b50602) (w 0x176c2ef884a9877 0x206461d882c98ef 0x20ac5ac882c9877 0x2dc44164c7985c6)) (q (w 0x162c2c4882b18f7 0x8c263ec58b105e 0x5a42528c7f9882 0x30ec6398829099a) (w 0xdbc2ef857d1056 0x30ee2c4858b105a 0x31cc21285050641 0x14cc1b789570b9e)))) (q (q (q (w 0x20bc415882d0966 0x31de63b858b0b12 0x20ac416836f18e5 0x2fe406987a49903) (w 0x235c3c7824d02c6 0x176c40c87551636 0x31f410487bd105e 0x34e2c983a90b16)) (q (w 0x30ec447878b1051 0x162c2c488191056 0x34c1d480cd04a6 0x162c3f586db18d6) (w 0x1dcc2c587c1075e 0xffc4a740d38b16 0x1ef61bc87508b27 0x253e1648ad11059))) (q (q (w 0x142c2db4b1b9056 0xc8261dc3fd17f3 0x2e144164c7d859e 0x31b40044c838b16) (w 0x321e2c58818990b 0x322625684a50fdd 0x2fe2645cbe30f29 0x14e41904bf987ee)) (q (w 0x162441585d11402 0x2fe4646c5e30b16 0xdac03c4c8f8bc6 0x225c1b5c3f1089a) (w 0x323440c84290a7a 0x178c2e985d11056 0x1b6c1d4858b0b12 0x2f3a069c0d318d6))))) (q (q (q (q (w 0x31ae1fe889787d6 0xc82646c2770489 0xde4648c4f90a16 0xd6420e4c93924e) (w 0x3741904c9586fa 0x32661fe8320992f 0x20aa64dc5d90b75 0x11d264ec5890b16)) (q (w 0x94c4114c9f89f2 0x17745ad4ca18f7e 0x1a061d486809947 0x329628884030b7d) (w 0x32a606e8ca78642 0x24b2655cc8d13d6 0x12fc55c4cad934a 0x94409387a49573))) (q (q (w 0x32c61048b0e995f 0x175a659c8d30b55 0x4f406c4cb58856 0x32e60218078996f) (w 0x1e265dc043196d 0xfc06c4cbd8192 0x91406e837a997f 0x15ec2be89329983)) (q (w 0x32de01f8cb69267 0x1f02661c3c91699 0x2bc0044c2d985a 0x32b24d2c9a5198b) (w 0x33260598cc784e6 0x8242be85cd0461 0x143423a45cd84a6 0xb8c17a8c729997)))) (q (q (q (w 0xbd65ac84ff15a2 0x1fc0838a6d0ad5 0x182406987a5171a 0x21bc33486550c3a) (w 0x18b4499857d0462 0x17422b5c4a10412 0x2c01e44838906 0x31ce04b856e8c5b)) (q (w 0x227610e813d1139 0x16e2666c4011699 0x6c450c4ccf84ea 0x334609e80789433) (w 0x1f943f78b690c05 0x2a4a669c70b0f9e 0x10c06c4a93815e 0x52409b807899ab))) (q (q (w 0x33660c0847499af 0x18ec2d54cdb85aa 0x139402781c08c77 0x21fe43f87d289cb) (w 0x296244ec89d1259 0x13ec23a4cdd8bd2 0x162c069873499bf 0x1d54458878e99c3)) (q (w 0x94c128824f105e 0x32bc3aa48b1849a 0x25341648159199a 0x162c413885f0b16) (w 0x223c42f4ce38412 0x3384671882f19cb 0x20ba671c58b1162 0x338c63c894f111e))))))) (q (q (q (q (q (q (w 0x162c2c488191162 0x26e42c587c10db6 0x2cc2008cc69163 0x94412787550f1e) (w 0x32bc1048c7a929f 0x24cc15a8ccd0eaa 0x129436d858b129e 0x330c3aa494f82d2)) (q (w 0xad437789990b5a 0x94c118893310de 0x15e42be894f105e 0x5a4252858b104e) (w 0x33842c5882910aa 0x22c62c587c11162 0x1a9450085110641 0x1d543c783fb0396))) (q (q (w 0x94412785db0b16 0x46c3d241cb8db6 0x20b45d381631582 0x143427c86610642) (w 0x162c22c8bf905ea 0x1b6c2ed88750396 0x5a4440494f9162 0x13344a78829094a)) (q (w 0x162c2bd857d10ea 0x22c40e586db0bb6 0x10944f08320929f 0x2d7c08d835b0896) (w 0x1b6c2be82310f4a 0x27223d2c4a90412 0x5640b18661153e 0x2fe417a882d0f4a)))) (q (q (q (w 0x1b6c2ed858b08b2 0x1fac2b58c7685eb 0x5a449982b9057e 0x206417a8829094a) (w 0x162c38987fd129e 0x22c40e585a10db6 0xbd627d8c748397 0xde463e8bed0641)) (q (w 0x5640b1878f05ea 0x1fac63c84ad0b9a 0x162c36d8589111e 0xbc40cf42f584a6) (w 0x18242668c810fd6 0x20b432a8c410bbe 0x5a43c582311266 0x15f417a8829094a))) (q (q (w 0x94c36d858b0b12 0x824254819a85e3 0x64c1b885df105a 0x1bbc2d683c91392) (w 0x8c432a886f0c12 0x15f412986db0b16 0xbfc23b42f58af2 0xbfe25884fb0322)) (q (w 0xc841ad84250889 0x15e4266850f131a 0x20b410484a9153e 0xbfc0a0858b140a) (w 0xfa41fc832086e3 0x1e3c4e482ff06e2 0x1b6c17a815902c6 0x194c3aa814104a6))))) (q (q (q (q (w 0x15e42be82f11032 0x32043f542f58b16 0x310415c85df099a 0x1e2c1188933105a) (w 0xbd441484a502d2 0x20bc12982f11032 0x1b6c2c585890afa 0x1f044588ce10396)) (q (w 0x100457241cb8b16 0x1b41e1842a85e3 0x335c14082ad0446 0x1cd45c285d316b6) (w 0x17745bc858b01a6 0x23ba17ac6db0396 0x4fc49142ff8502 0x97c12e87550f1e))) (q (q (w 0xbd42c58371905e 0x20a223bc1cb19c2 0x1b6c6418add19ca 0x15e423b857d0396) (w 0x21542c582f5105e 0x1e6413f875e85eb 0x8c443f878e88ef 0x328c0b48cdd049a)) (q (w 0x20b439a8829029a 0x162c069857d170a 0x72c17a86db191e 0x174c214836a8ad7) (w 0xdae0a685e316f2 0x2ed42718935113d 0x20b41b588190ca6 0x15e42be882f0642)))) (q (q (q (w 0x2e14154837113c2 0x178c5008735029a 0x34c2c582f50ad6 0x327448781cb0db6) (w 0x72e128823681a7 0x291a169c2d30051 0x19f42e242f583f6 0x1ec03c436b9812)) (q (w 0x208c564890686e3 0x2d4004456b8f1a 0x1736126823c8afb 0x13fc16b80271301) (w 0x16c082466195a2 0x1d94129877c8db7 0x1ecc12b87808f17 0x141c2f947a5922e))) (q (q (w 0x21fe20088d70b7e 0x13d428283791479 0x22c634a8464911f 0x30c446bccc517bd) (w 0x24ce19e8660922f 0x1e023fdc7fb0461 0x27b4653493584ea 0x58c622889e929f)) (q (w 0x1f5c3fe878f0c06 0x27261488b00931b 0x2992502c395105d 0x2fcc3fd4a4784ea) (w 0x47409286029583 0x2b961038a4495bb 0x8f201cc0390341 0x2d6e1388b018afa)))))) (q (q (q (q (q (w 0x18125afc1fb0541 0x2d7c342811d024a 0x2de612c8b4716aa 0x8fc5bc8ac90f21) (w 0x7ec14d4ba78666 0xfbc07f4bb5849e 0x2fe6128874497db 0x11c2620c1691835)) (q (w 0x28f2622c4ff096a 0x2ed43c74c758a0a 0x8041504c778f52 0x31ee1d1881898f3) (w 0x1e3c093825116bd 0x1d32640c7a90eaa 0x100c5e74c8385be 0x329e03f89e2991f))) (q (q (w 0x2d7c55782910346 0x93c0fd8bb502c6 0x32ae1458caa995f 0x17ca661c9ed0641) (w 0x33762df85bb09fe 0x2d7a670c13101f5 0x245a5a1cb551686 0x81c4f14ce384e6)) (q (w 0x24b2672c29b053a 0x7ac5ee4ce780f6 0x76a5eec24303d7 0x1e32674c50313be) (w 0x243a9890d04aa 0x93411e80b50172 0x33b658a875299d7 0x3342677c26d0f31)))) (q (q (q (w 0x9443aa4cd18262 0x107c52b4cf18f52 0x33ce1278b5e883f 0x1d4a67ac92d0f1d) (w 0x12d447c4cf786b2 0x59c5ba8ac099f3 0x1f8438e8c1b148a 0xa841038b931022)) (q (w 0x2f5a0b3c127053a 0x8dc11382290056 0x7ec0b1889f0346 0x2f5e664878e96eb) (w 0x49c60dc25516bd 0xcbe1978b7e9993 0x6b267dc4b5124d 0x33ec2f94cfd84ea))) (q (q (w 0x2f8a67fc50d11de 0x31ea65bc92d196e 0x93c37b4c7b8736 0x20a42668b629a03) (w 0x100466e85bf056a 0x20a2666c277199a 0x9d467f81271882 0x23d46668c810eaa)) (q (w 0x1b8c36c887b114e 0x1c4c3eb87a916ae 0x126c1cd885f0ffa 0x1dca620c8bd10aa) (w 0x31066208cff8736 0x32ec1298b7519e9 0x217c41787d70f52 0xdf406680e30736))))) (q (q (q (q (w 0x1b8c31e88a70936 0x33c40b34b7596ae 0x2dd41cd87a90eaa 0x1b6443d88a71112) (w 0x1d520b3cb570dc6 0x2d7a5bac82f1726 0x2dd409386f310f6 0x9b41cd87550f1e)) (q (w 0x32ee11e8bad049a 0x21546208cff02ce 0xb2425a82f682cf 0x113c2488ad89883) (w 0xbd467e878e99eb 0x1d546788009024e 0x2dc1cd87730f52 0x26c42a80b90166))) (q (q (w 0xe6c67842f582ce 0x33f64338b5699e3 0x33c41cd877316ea 0x59c05980b905ea) (w 0xe6c3e0416790aa 0xa820b3c16705eb 0x2abc56e829d15ca 0x2b041148b6c95cb)) (q (w 0x2db61288ae51583 0x94c4ee83c91959 0x32dc3c84cad84e6 0x18f45b68757195e) (w 0x2d5c371887b114e 0x1c543ec8801019a 0x9b411e4cf18936 0x21ac5d389dc9a07)))) (q (q (q (w 0x149c5d687570b9a 0x1b6437a887b1112 0x165c2ca86d70dc6 0x33c43d588bd1072) (w 0x126c38a87d91002 0x30c43c84ba78eea 0x2db43ab8caf198a 0x1b8c43d88a70c7a)) (q (w 0x1f6440080cd16ae 0x206a678c49b0e2a 0x1eac05c89ab9356 0x1f0c5d3877519e2) (w 0x4b44c6416782ce 0x93c6798291051e 0x20a24c6c78f18ee 0x333420084a519ba))) (q (q (w 0x36c6704ba784ee 0xccc5a18bd698ef 0x272455783c90796 0x20641298c6513ba) (w 0x1c4c3eb83a3105e 0x2224371887b0ffa 0x32dc4c649c98db2 0x27243898ba71032)) (q (w 0x23d437188a710f6 0xe6c3aa87a90db2 0x217c6498828931b 0xfb419049c990aa) (w 0x2954279838f1687 0x20a44168cfb0592 0x1294254885510be 0xe6c4c689490b2a)))))))) (q (q (q (q (q (q (q (w 0x1c443ea8b6c931b 0x2e9e453887b0ff2 0x1ff438987d716d9 0x1b8c3d488a710f6) (w 0x12244e44bd78736 0x1bcc5c949c9894a 0x324e1288823174e 0x1bcc4de887b1901)) (q (w 0x2dd442f8829105a 0x129425489c91926 0x9441cd85950912 0x1ea24dec0e30746) (w 0x2f5c4de89c98736 0x22f465d498d931a 0x1d0a4c6ccff131a 0x1b8c2ca49bd84de))) (q (q (w 0x2f5e1cd882a96eb 0x59c42a80b717ea 0xe8c3d3498d931a 0x21ec4538b6c9903) (w 0x32de1e3837a9927 0x9c411d81550492 0xff44284b5b96b6 0x21fa65dc5bf13d6)) (q (w 0x263417a487f8516 0x2f061f58bc0931b 0x2882666c98d1355 0x1e4413b8caf19ba) (w 0x2db43ab840110fe 0x1b8c43d88a70c7a 0x1c543ec8801019a 0x20da43fc7c30eea)))) (q (q (q (w 0x288425487ed17a6 0x21fc2ca8489095a 0x26343d58775199a 0x288459887ec90ff) (w 0x32b43c88caf095a 0x27743ab83c90166 0x229c31e888916da 0x33437186d910f6)) (q (w 0x1dd438a87d91002 0xde41904bd384a6 0x249c52a84f3195b 0x12b451087ed199b) (w 0x26bc2ca88370912 0x20e44dc881b17a6 0x59c41a87ab10fe 0x59e4c687c30eea))) (q (q (w 0x2de40138ac70f21 0x1d5c1e483dd071e 0x22245d68aaf13ba 0x200437186d910f6) (w 0x93411f87150fb2 0x288240dc0b9047a 0x20e440d85951166 0x215405c823f117e)) (q (w 0x26343ba87c302ce 0x1efc1c987c082cf 0x206e4f58a488727 0x1f0243fc3791491) (w 0x22fc5ad498d8732 0x1d142278ae09373 0x22025adc7430eb6 0x340a440c5810afe))))) (q (q (q (q (w 0x2dc0044bd38172 0x122e290848a99bb 0x1bd423e857f14ad 0x6045494ce18d6a) (w 0x5a40cf4a93859a 0x34160b7823699e3 0x2c8e11382291645 0x18920b3c1670dcd)) (q (w 0xaec373c2270452 0x9b43cd4d07846e 0x342e15c88fa9a13 0x333a15fc2bf08cd) (w 0x14446154d0d8a1a 0x13d452e4c2b999e 0x344604389e29a1f 0x11aa5f6c0dd17d9))) (q (q (w 0x7ec58f4d138666 0xb6601182d89a2b 0x223612c888d13b9 0x345e0fd82550535) (w 0x34661038125053d 0x2a4a64cc3eb1931 0x4401e4a938082 0x5ae0b582be9a37)) (q (w 0xc8215fc1771231 0x100c02c818112e6 0x246613b8a6507de 0x2268ec4f5145d) (w 0x2a3268fcc311232 0x16e41f78d2189ea 0x2b1a691c5bb1842 0x349611e823b016a)))) (q (q (q (w 0x3382693c28b1465 0x12942ca4ce18a42 0x34ae1f58c7c9a53 0x34b609382590539) (w 0x34be5f08a510f25 0x6c42df85110ea1 0x9d41bc8243102e 0x164c0d883209a63)) (q (w 0x9cc1bc80090486 0x2fac12045939862 0x34ce127889e97d7 0x2fb269ac4f50641) (w 0xd3c2e54bed84ee 0x2ac57e4d3786a2 0x137c1af8a249a73 0x2dbc3fd449f893e))) (q (q (w 0x75a512c61b0c06 0x141469a4b6f8362 0x34f608e8a249a77 0x8e269fc8b31299) (w 0x2405a8d418306 0xeb44e74d439716 0x344e1968d12939f 0x16fa6a2c6ab0461)) (q (w 0x300457d4d478a22 0x59c1ce4d498b7e 0x25644998ad0873b 0x352e33b82c09267) (w 0x29ea691c2771a45 0x194460e8233079e 0x35361ed888c94f7 0x29ea6a7cc030641)))))) (q (q (q (q (q (w 0x1aea53dc88916aa 0x1dc26a8c16902c6 0x184c3464d538412 0x218601388608c27) (w 0x29226aac50b0b7d 0x1c3c45e4d578a22 0x3566393870f84e2 0x1ea26adc1530475)) (q (w 0x2bec1214417882e 0x1a126afcc011abb 0x16742cf82630cba 0xabc23487da8cbb) (w 0x7ec3a14d618566 0x35966188a2c9ac7 0x68a201c4031aa9 0x16a26aac03b095a))) (q (q (w 0x604674491b9236 0x35966b2872499d3 0x96439082570b9a 0x233e13688ce9acf) (w 0x8f46b4cb8b1459 0x8f456687989ad7 0x37452e4acd8476 0xa5c1be839c9adb)) (q (w 0x5ec238439d8b82 0x35be0ac823a82f7 0x33ba6b8cac90ec5 0xf40ce4cef84e2) (w 0x35d61ca87729ae7 0x35de22784911475 0x240427486b11275 0x59426f8b9e8d63)))) (q (q (q (w 0x15f40aa82429277 0x2e7e2908ae68afb 0xc7c4f24d7989c6 0x2f726bdcafb13cb) (w 0x16b26bec0090322 0x22cc5a74d7f879e 0xac4159847a969f 0x1d8c1a987429b03)) (q (w 0x228e12c88a29b07 0x2c025d7c257175d 0x36161438b01921a 0x32e26c3c2710b71) (w 0x64c45080d90192 0x80c5864bf797ee 0x362e1fb85b69b13 0x1e5a6c6c90905b5))) (q (q (w 0x1bcc4514d8f9592 0x8da6c8c5971926 0xa444f14d93870a 0xc5612b83149b2b) (w 0x200a49dc4971275 0x4246724d97889e 0x8ea672caaf053a 0x23445374d999ae2)) (q (w 0x6ac11248d194be 0x367600c86aa9b37 0x1d626cfcc03151d 0x30c45ef4da1975a) (w 0x7e400c8a1e97bf 0x195c14d8237070e 0x49408e8667114e 0x89c11486f30dde))))) (q (q (q (q (w 0x194c451888d183a 0x94c2cb80a907b6 0x42410689e2911b 0x269c14d829d0a4a) (w 0x1bcc37a887b0b8e 0x2f7a6d1c5970dd2 0x5940cd4da584e6 0x47e08f8a969b4f)) (q (w 0x19e407d80db13bd 0x28f400481b100b2 0x33145ef83e907f2 0x9643a38c310282) (w 0x5f44ca4a97849a 0x36ae449878e9b53 0x130a6d6c3e71479 0xf9c3a84daf87f6))) (q (q (w 0xfec14585bc9b63 0x36d61f383209b67 0x16f26dbc2870f0d 0x14526dcc3f70a22) (w 0x184c1b14dbb9802 0x13345214dbd807a 0x37061f38a5c9b7f 0xa7410681f91a79)) (q (w 0x34f643d88a70536 0x28f26e1c9db08e1 0x10826e2c50f09f6 0x2b1c3a24dc78762) (w 0x8f458a823b016a 0x95c1268d67158f 0x11b437d4b1584b2 0xf6427385a888db)))) (q (q (q (w 0x37261fc8a3c9acf 0x684653c02b194d 0x8246e6c2a11b97 0xa4414785971146) (w 0x300c6e48bde9b9f 0x30c44f58141198a 0x2c5439387810e8e 0x228c2178dcf049a)) (q (w 0x372a6e4cbaf0b2e 0x171c14f852514c2 0x18f444488a31b92 0x1b6446886f510f6) (w 0x26bc25486d70dc6 0x165c1ce842f0412 0x22cc2384dc99aea 0x37261d48dc89b9f))) (q (q (w 0x1bd443d8ce50b91 0x2732672c6d70dc6 0xc9432e4dc99b92 0x15fc51d855908c6) (w 0x137426f865c9477 0x3724502465d9476 0x367c1fc897a9477 0x17c662810492f7)) (q (w 0xa844518dca9b93 0x234443d863d1112 0x26bc25486e30db2 0x94c2cb839d085e) (w 0xea41048291051e 0x22e44d748d19aea 0x94c5c68dd18cd2 0x171c2a385949ba7))))))) (q (q (q (q (q (q (w 0x199433486f51172 0x152c2368a608a8f 0x151c14d829d0a3e 0x31944ee8aa5079e) (w 0x368a236c2530b2e 0x1db4446846d0752 0x23446e987030ed2 0x2734129839d085e)) (q (w 0x33144bd446d9476 0x1e6461889ed04e6 0x10bc39f8caf0282 0xea43af88110e3a) (w 0x1f84649863d10f6 0x28122a3c71d1022 0x25c45d7446d88da 0x286a2a5c2570406))) (q (q (w 0x10bc1ca829b03be 0x171c371887b073a 0x22362cb86d70dea 0x15f611e857d0475) (w 0x23463fd8d9d0465 0xa824b8c3c9148d 0x286e106897b824a 0x26e451dc3950f51)) (q (w 0xd8a552c46d1ab2 0x32be2a885570652 0x12a46accc9316e9 0xe5425487729b3b) (w 0xe1a6e9c5951b47 0xc3c3c28a9b12e2 0x5a41578305061a 0xc160548c9302c6)))) (q (q (q (w 0x1ddc1c389710ec5 0x287c51288d102da 0xa3c52283050ed2 0x8a411382370522) (w 0x94405488a70466 0xc3625481a0860b 0xc3e01587030412 0x297c1878a1b0609)) (q (w 0x18f434782330b02 0x1b6437a887b114e 0x11b46e986d70dc6 0xc1655280a904a2) (w 0x25c668889910ab1 0x2a963d1874704ee 0x2846eac2290465 0x8245378dcc8143))) (q (q (w 0x1db44b882a09b9b 0x29724b8c74304ee 0x1d8c6ebc9ed194a 0x9dc06e89710406) (w 0x37343a183fb191a 0x29446b64971885e 0xfec64682770806 0x12a424e87430eee)) (q (w 0xa4414789709adb 0xc3c36f861d10f6 0x35b42ca86e30c7a 0x25c61ce846d060a) (w 0x1c942858da70e71 0x16fc6008ca90642 0x1c8439183fb1806 0x28fc2df4ca9848a))))) (q (q (q (q (w 0x196c6d382629b9b 0xa64148828f0c3e 0x2436d832084c7 0x1e40d981b5198a) (w 0x37343d6826300f6 0xfec0a08c031256 0x32a44dc87470eca 0x29bc12682430b42)) (q (w 0x29dc37142638532 0xa662ca82990cb7 0x1b6e3ac8a650e89 0x29de69784030f25) (w 0xa6436d8c03129e 0x1d4214cc24f049a 0xf9c3a2894f93d6 0xa64654c3fb07ee))) (q (q (w 0x98c1ce824d049e 0x18f436f861d061e 0xe746b685950dc6 0x1d8c6018dd68533) (w 0x98c12782990e86 0x18741878971049a 0x165437186df0c7a 0xc14236839d1ada)) (q (w 0x80c337829a84c7 0x1e143828d9c8533 0xa643b187810f12 0xc16126827104ea) (w 0xe1a337cd711195 0x23443bb8a650792 0x19bc61980a91a7a 0x7e43b4876315ba)))) (q (q (q (w 0xa6c14e830f0412 0x229c31e868f1a6e 0x1b8c36c86f510f6 0xc1414c85950dae) (w 0x954204430588da 0x19bc6c28a3a8cdf 0xc16236830504a2 0x2702337c2711269)) (q (w 0x1c8a182c263060a 0x368c182468f8952 0x118c15e867e860b 0x34e42a481610bfa) (w 0x167c2e580a10462 0x1ddc2c0857f0b3a 0x299453081090eca 0x278c1fd886d04ee))) (q (q (w 0x7e43b487430ec6 0xa741048203041a 0x229c43d842f0536 0x1bd469b86d911ea) (w 0x1b8c31e830f0dae 0x16761ce89c10b2a 0x362453085251549 0x1e7c10185a10cba)) (q (w 0x33140ab82488a4b 0x1eb46e68bed01ba 0x46c1268d370a4a 0x1d943a38203053e) (w 0x10bc4dc874707f6 0x9264dc878082af 0xfec14fc141122d 0x92458087470a4b)))))) (q (q (q (q (q (w 0x29da0abc24d02ae 0x1d8c1fd8b371806 0x55c1a4824d0e8a 0x187431e830f0b3a) (w 0x1bd436c88f50dbe 0x1654371887b0dae 0x11b413183051382 0xf9c4a74249873a)) (q (w 0x167e29286db07ee 0x167c59b85250e85 0x9340ab83490492 0x23d430e830f0b3a) (w 0x1b7c37a887b0c7a 0x165436b86e30db2 0x11b4131839d1382 0xd0416c4157860a))) (q (q (w 0x98e27f8bf08493 0x273a16cc50717cd 0x34c4d74525885e 0x167e12c89988b3b) (w 0x329215fc26d057d 0x52c4df465d8516 0x23462c48c5c8db7 0x308a49ac7ff1a45)) (q (w 0x1634670494f84a2 0x23c62f288f092e3 0x7224ccc34b1a21 0x5e466541c980da) (w 0x273e2f38bda937f 0x30424f1c25d1701 0x7fc49d4aa589b6 0x72618b81c89277)))) (q (q (q (w 0xc1253dc25d14f5 0x35b40ab43058a8a 0xc142a2846d073a 0x9dc13a874482af) (w 0x96412a8acc860b 0x32e417c4acd849a 0x55e2c381569603 0x2bea59bc4df037d)) (q (w 0xa825c0cc010376 0x2a6609188b51532 0x2cba0abc3a902ad 0x33d45c3872519ce) (w 0x2f6e395872f0dfe 0x9bc5ed8d6b0e71 0x16b467283d9079e 0x1cbc37f839d085e))) (q (q (w 0x2224451872111ea 0x2d5c58a85970db2 0x2f6e39f87230b0e 0x342c0d181250079) (w 0x21ec0b281fb1836 0x113c0b586e30c7a 0x2d5c36c88f50936 0x1e646778aca97cf)) (q (w 0x2104572861117ce 0x297c451871d1597 0x1b8c43d86d70dea 0x161c5ab86d91112) (w 0x1c744088aca95cb 0x1b8c43d8ae50b2e 0x9bc5ad4acb96ae 0xdfc47d4ae584da))))) (q (q (q (q (w 0x1b6447a823b02b2 0xb423f437f96ae 0x9bc572875e805b 0x22241bf89dc91f7) (w 0x1d7a1bfcb570db2 0x23ec1bf8ae5975a 0x2b2c6d0849b08f2 0x23ee2cb8ae486ff)) (q (w 0x28121bfcacb06fe 0x2d5c36c88891146 0x2b2c2cb8a049597 0x2d7c1488dca9597) (w 0x1d143af81fb1a2a 0xe7421788cf175a 0x68a5adc587155e 0x297c5ad4be7994e))) (q (q (w 0x21ec31e86d70dea 0x2b2c47d85870dc6 0xdfe5ab849b06fe 0xdfc5668b1515c9) (w 0x1faa1bfcbdb1aea 0xe541d3882b17ee 0x66247dc587073a 0x5941884acb994e)) (q (w 0x2d40c1823e959b 0x2d6e137898495cb 0x365a5edc8cf0f19 0x3045fa4bed8922) (w 0x222e0fd888a97e3 0x2fde12b8b270e49 0x32a608cb110b7d 0x6446334c238222)))) (q (q (q (w 0x319e05b8cbe98bb 0xc82403c09b100d 0xe3c05b80090d36 0x330a34dc37918fa) (w 0x9cc46b83e907f2 0x36ca46bc1411862 0xb3457a4ca58a0e 0xa8257ac4b50082)) (q (w 0x21ec31e8c9317ce 0x2e425f3c28f0522 0x12bc4c0846f0322 0x330e0a08ce2994f) (w 0x25ea665c0b7071d 0xb546654ce1840e 0x339e2f289589997 0x22677c0b718d9))) (q (q (w 0x203c3c64d119996 0x2e0e2748b82901f 0x2a461b485091521 0xe3a691c4e7165d) (w 0x31546814d2f9722 0x1d0c4de89849a73 0x2fbe0608bee930b 0x7ec4414d3d8476)) (q (w 0x34f669e823c9ad7 0x1e626b6c249071d 0x8a40ba4d719592 0x8cc6328b87168e) (w 0x5bc12986511112 0x4126c2c16102e6 0x95c5ed4d97817a 0x2fcc04e8a0c97b7)))))))))) (q (q (q (q (q (w 0x36ac3d44d9d967e 0x30c45e68da49b43 0x125424b876a9b47 0x36ae22a847a892b) (w 0x94c6ce4db3897e 0x372e1bc8c7c9b3b 0x23b26e6c50108dd 0xde41314dd78b26)) (q (w 0x35ae0b28d6a9bb3 0x27e26edc16f1705 0x377613689f98182 0x1a126efc3750889) (w 0xf7a6f0c4ed09b2 0x24dc4ee8b550666 0x37961e58de09bc7 0x277419983b31571))) (q (q (w 0x34c43a24ab9926e 0x379e036842c9a63 0x28f26f4cbef0479 0x16e42dd84f507d6) (w 0x14145464deb9842 0x1fa40ab87f29bdb 0x9bc13687449bdf 0x1d1c13987809be3)) (q (w 0x9cc3ab4df39be2 0x1d2c13987849beb 0x37e6101877a9bef 0x23e26ebcdd7132d) (w 0xbdc0498045003a 0x1e5a022c2c905fa 0x1d5a17bc00902ee 0x6b469c42fd85e2)))) (q (q (q (w 0xb926fdc26d1a73 0x16fa6fecc411a7e 0x160c2344dff84e2 0x380e45d84749c03) (w 0x165c27484a310d5 0x38162c388230fd2 0xdfc1ca88fb0e69 0x203a47dce0506ff)) (q (w 0x208a47dc8fb06fe 0x33b43994e0786fe 0x381c12c824d06fe 0x128c3b548fb91f6) (w 0xe9c3fa4ced894a 0x165436c88891752 0x38167028ced0b0e 0x1df2704c3a70e59))) (q (q (w 0x1d1a705c7b30a8e 0x5d2661c7811986 0xaec0b481610ed2 0xb43f5844f1a16) (w 0x119a0bacced089e 0xdaa685c1690d2a 0x298e52f867114c6 0xacc3b482af1611)) (q (w 0x33b4217817514c6 0xe542c3859714be 0x359c1e78cc30142 0x2e1c49b89dd1146) (w 0x1ad40ab82910b2e 0x1b8c45386d70dea 0x165436c888911ea 0x1b8c705858719da))))) (q (w 0x38242c38ced0b2a 0x8c20bac8fb1c0a 0x2db434a8a639a0e 0x1b8c453887b02d2) (w 0x161c2ca86d911ea 0x1fa43d38ced0ee2 0x5d43fc87110faa 0x17591f6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,123615100264523036400721926),(3,995364242830393397),(8,1333122667527872517),(22,13208400238713586335751),(26,139103926198429),(28,10920940906132697063441),(30,9740205143287027277828),(34,8560320691627378655384),(53,14942214005766452543494),(56,14020088508101262155836),(58,14020088508101597700156),(59,4612235516962535170108),(60,11678236816),(64,13577312604388730216457),(69,109960626249860),(71,88520887705732),(80,1387155418501259283),(99,12885598272),(105,974901),(117,85838345315541998721253396),(122,2498849),(124,15436677225),(143,119686534126683053747281926),(148,11806208974137992618001),(171,69826572361793),(174,13134568226422339739683),(179,1144037463540572278),(181,107598235323386772274356229),(186,343042014856342481761008426995226935525400),(189,1062977070777671843),(195,125356406571173),(198,3383639),(211,6085460711494573602668853288255500),(214,12617883811),(228,62871706564247692854304901),(229,11363487112520337170452),(245,1884331),(254,742796666782169733297973993489),(263,1582186420220897410657437207363590),(292,125357748953229),(305,1085497817693896828),(329,14020088508100255383581),(330,38084041293688384998473734),(332,35667481111202318548172845),(335,8302025728453023867033),(349,107598235323386771469148165),(351,1062949029674328227),(352,11953868503918762827780),(361,69218567076679453313663109),(364,1085497816955330684),(368,179226167279687),(369,1638599),(370,1884359),(376,1139540462392418461),(378,12885696576),(379,8855252397631707414572),(382,76473265962751512338497564),(383,1153060608197271725),(386,139100904849436),(390,1333127615330197512),(391,162735304744967),(392,10920940901734449225764),(393,14942340130748496445506),(394,38388006967750141697073197),(397,11806425167262682415121),(398,111225344864159679268397065),(400,15705260236),(407,269896318663066720822047588356),(420,11806425149670294986797),(425,99517413433497),(426,139104060407981),(427,140754468831425),(428,1139539363417989148),(433,12396644407632368042000),(437,519972560624373217060128007931353023217730),(440,11678236689),(443,1008921229187940496),(447,9297974234506861223960),(457,116561118240832),(462,1008876143438897217),(475,12986944727088527310875),(476,9445746396615486808224),(477,15237560095721850101786),(495,2150173130585465956269840052797468),(513,1139536613564973213),(516,11543420972),(519,1085497267937943748),(521,2150175607069896720337866078683142),(522,38387305919409498479984711),(523,810717758425391156),(524,11806353092076122742801),(525,2576128492272046993798200480104454),(526,9298212976966775767068),(527,4259615216634763967252362663348849758540267526),(528,12913153249393756520478),(529,12913288357382577635358),(533,123160269373598),(534,139652943790238),(540,106389051217826614904102941),(541,125347882704933),(544,507612242114560930430376452229),(553,33615953909756450349054972688480033772165342150662),(555,14905446649199623692322),(566,9298239946887090839617),(571,9298028311789867204636),(577,1153061707977646279),(581,38387564200851425974460461),(583,13208400238163696099398),(586,109958746939495),(591,111225344823623436009480237),(608,13208400241462633889895),(609,140754468700317),(615,119687825596956837415600194),(619,13134563722822712401961),(626,742798178566701107933872422941),(655,4237311747681449916591401668566320081977720838),(658,14228324449),(659,14093884496543895527471),(660,13503521126143666995246),(661,13503584177088541573166),(662,13503584176538450182190),(669,140754603040943),(671,1080995317913796782),(672,1144046262788341934),(673,633902075796053851399440351440),(675,71949576996190097490320231400722571305),(677,4686036006802416975917),(682,13577312605488510410769),(689,106115020071065),(693,954862635127046188),(702,12617949337),(706,1878068122742439986),(711,14093884496544365551703),(712,116556219342932),(713,14295605405),(718,206715769757737),(719,14020088511400132485149),(727,309517654655852345188011106340),(741,1720444884026638398),(742,12147916861),(763,869298093987963033),(764,14352044320389790793794),(765,14499438098204019703812),(766,14647012050793696116740),(767,140754468700341),(768,14794766178158820032578),(769,14610172612439680614406),(770,15089787958356128956422),(771,765084727195193116863389728804),(772,3481897),(773,1391662868097171476),(774,3547421),(776,3252489),(777,2760969),(778,3219725),(779,3350797),(780,14351918195407746891782),(781,14462598659850004201478),(782,3481969),(783,14794640053176776130566),(784,3547437),(785,959366238043406493),(786,1703885825068828578298268649308164),(787,3252501),(788,3350805),(789,3416349),(790,9740479889253112872969),(794,1026906480504512540),(796,1896072620949184548),(797,309521886043808464729033637924),(798,3547433),(799,3219755),(800,3416365),(802,3481901),(803,436890949927436297),(804,106114751766686),(805,3137913),(806,3350833),(808,3416373),(809,4612235504314728464413),(811,3449173),(812,9298154428528259072029),(813,13909353993863789150249),(814,139101979648157),(815,23576414949478771034554374),(816,76473450461726245536760008),(817,8043699256026075586624),(823,139100904914988),(824,14499618272979467206722),(825,11806353092076257058845),(826,3252551),(827,3252549),(828,72845824258971043720675468),(829,131403519107230),(830,277332120402588647808542720046),(831,14610298737421724516418),(832,14228717593),(833,980563363679057017564230549533),(834,15053020595190753755202),(839,83570467872792),(840,725165861937872960),(841,9482765981148183789652),(842,454917992216961065),(843,869292046472790173),(845,8634107671771312660633),(849,1080989263283986472),(850,1153060608667295901),(851,3514721),(852,1715907196182986784),(853,14647012061241271173124),(854,3088741),(855,3449189),(856,38388006922709194668089380),(858,3383655),(859,3449191),(861,2271899778577775274351287710793772),(864,8892344075504718520480),(870,14698422429),(871,72845197015620544632070284),(872,1860053724232958002),(873,1638552),(874,103366241132692),(877,9445746397714729607313),(878,77380661380308376802107568),(882,17046683745),(883,1703885830812074789711195846787076),(885,1153027619291504800),(886,1835160),(890,3383679),(891,11363464594522804396052),(903,2072757),(920,10920981455572109205545),(936,1053962173263609884),(951,1031445275242733716),(965,1135006066506440744),(978,1135006073687121981),(990,1053959424484540444),(1001,13134617770966043172905),(1011,107598567396306946577735716),(1021,983017480915942727563134345222),(1023,140754468642973),(1025,309521885896220999688992956457),(1027,120960573808661),(1029,881479806750249127858311807012),(1031,116560379936812),(1033,96718677764131256136867865),(1035,9335047913924146331676),(1037,8043699256027082235968),(1064,128657693180092),(1065,131956832239721),(1066,1835220),(1067,1245281),(1068,123158724870231),(1069,15034024032),(1070,1638497),(1071,1835208),(1072,13221847205),(1073,3088693),(1074,309521885785355860172880551948),(1075,3121529),(1076,25569443944),(1077,4612235522460361752636),(1078,139100368904345),(1079,3449141),(1080,309517654655852345188011122724),(1081,1153060608667033781),(1082,1153060608667295957),(1083,2150158270771006118228631549427716),(1084,15301640277),(1085,3547457),(1086,3481957),(1087,1053959424484835392),(1088,37178453918299658996064292),(1089,257511175429753319072771342344),(1090,1697892797673504800),(1091,1697892797807820832),(1092,3416445),(1093,38388006913682204338266153),(1094,62642445476904500542057258341907267590),(1095,9335137999113652961332),(1096,11363649245956354228265),(1097,1085495068914524333),(1098,119857371897885),(1099,76776124651994072762384510),(1100,11363649245956354228269),(1101,11363757354887399489581),(1102,1085478022726000793),(1103,11363464594523139973161),(1104,123706736386201),(1105,14020088513048594620445),(1106,1711498158918287420),(1107,3547445),(1108,7379472288205704077349),(1109,9372081002112122069045),(1110,792728652911124544),(1111,1139540462392541341),(1112,881445952805698014598750609444),(1113,15369412773),(1114,96718234826097956214775833),(1115,13909376516813151330374),(1116,3449209),(1117,1351829),(1118,16980025492),(1119,139102516584601),(1120,15369470133),(1121,15369412756),(1122,125908377051289),(1123,139101174407316),(1124,1139527816666587289),(1125,16980025508),(1126,16980418741),(1127,15369412781),(1128,59380540940324),(1129,14056927951404959334448),(1130,1062975420436349077),(1131,123706669244569),(1132,2150158270771006118235229424582662),(1133,12617949349),(1134,1540277),(1135,122610177507483),(1136,125906699329684),(1137,8412440461270913384512),(1138,9445818456959310438560),(1139,954858789118541908),(1140,206716105793639),(1141,25233776741),(1142,1135012669683114037),(1143,1153060608197230765),(1144,76473450434688703242240044),(1145,139101174407332),(1146,3416421),(1147,1044961021390069893),(1148,1044961021927170212),(1149,623985860247784084737559633944),(1150,309519165960714326864380264496),(1151,4353900011494855540768),(1152,14020097521898190503981),(1153,23958831208),(1154,140754603090151),(1155,139100369035428),(1156,140754468577477),(1157,19647258416743740181053460),(1158,139100369035427),(1159,974888),(1160,846776247359135892),(1161,1139510223138218132),(1162,20737605736),(1163,8117414164280642871449),(1164,1139536611417235589),(1165,1724947384947802204),(1166,4353900032388328095780),(1167,77380587593328782958895257),(1168,990909029768396933),(1169,106114483224729),(1170,111225861386506744732852297),(1171,1062977070777934025),(1172,12617900205),(1173,12617769117),(1174,11611119760),(1175,1711436584052031539),(1176,1139543211976917165),(1177,77380587593332083373277384),(1178,1153060609002283092),(1179,1711437685778645052),(1180,140203706245308),(1181,4685981958111746170921),(1182,10469957660),(1183,25233973352),(1184,9335119983066211024996),(1185,132504104607902),(1186,140754468700353),(1187,10469679132),(1188,25234210844),(1189,10469777436),(1190,1040457422299799716),(1191,2398315446753187569689),(1192,1085496718383685828),(1193,1085496718383702214),(1194,15503401104),(1195,77380587593335932066791632),(1196,1153060609002873052),(1197,140754603090155),(1198,1080973872201539612),(1199,1153060607593291957),(1200,15369347237),(1201,4612235516962467708969),(1202,12953493668),(1203,121506639347867),(1204,1026904281481256984),(1205,11363757328498919055396),(1206,14631010459),(1207,940942028867007175288410308644),(1208,15237582624166152822878),(1209,1139539909952176268),(1210,7708197100478522779962659396091940),(1211,1044961021121560709),(1212,71334187369106840803901597),(1213,11806208974138462412817),(1214,17047535735),(1215,11806208975238779346969),(1216,1085497268072390820),(1217,71334187369105191335133341),(1218,117110135390236),(1219,117110606307481),(1220,14020088513050473963580),(1221,106115020202148),(1222,105559626424384),(1223,1013427027301343380),(1224,139102986403949),(1225,89464680070535919931039752),(1226,99517413490836),(1227,1135012670756855861),(1228,237708969987889299084955287558),(1229,9371900821838244323349),(1230,9372080991117005791285),(1231,1153060609002799309),(1232,9298194946623871098933),(1233,3088753),(1234,66497856833788125914538129),(1235,14093884498194169839678),(1236,15033360480),(1237,15034122336),(1238,1148550409083945117),(1239,206716105793577),(1240,111225344855152483302449200),(1241,1697925786243924028),(1242,1080989263283986477),(1243,12953297050),(1244,16980025497),(1245,103366241001621),(1246,103915995856924),(1247,1139536612960870563),(1248,1245269),(1249,206716709773398),(1250,1044956623343788230),(1251,109958746939432),(1252,12080390196),(1253,1638485),(1254,16107044949),(1255,1139543212245393589),(1256,77380144830936419401334960),(1257,572025879401398364),(1258,14832853180),(1259,125355868725285),(1260,103365838479514),(1261,130307497607341),(1262,1711437685778513980),(1263,132503030833310),(1264,140754603040999),(1265,14020912673430744506413),(1266,129205234024604),(1267,140754603057387),(1268,8892375604548789969060),(1269,15772123309),(1270,15772000413),(1271,139648178307157),(1272,109964048375872),(1273,206716709773353),(1274,125355869642901),(1275,8707709976289488437405),(1276,959370086871048341),(1277,95118293147797),(1278,106114550341789),(1279,95118628724877),(1280,140754602959067),(1281,13134568226422339821604),(1282,16912449621),(1283,13909331477518141128740),(1284,131956697014313),(1285,4259943249667425820696730748161635562192969734),(1286,983017480915942727563469815814),(1287,1148550409084051616),(1288,13208400242012188368997),(1289,1612358493171146853),(1290,1148550409084076192),(1291,25233858663),(1292,1148547663124029613),(1293,11806425149670160572433),(1294,132506923622573),(1295,13904122818233013486354436),(1296,125359358812256),(1297,1080961229026328735),(1298,419244659132234346855631746457575073382406),(1299,111225344855152482161369129),(1300,2292174757820739162940200003551238),(1301,103366241132707),(1302,99516675235989),(1303,9335119983066211024940),(1304,1153060607593250925),(1305,9445872508950931800237),(1306,1062975420973621412),(1307,14093884496544566927422),(1308,139104060407869),(1309,12080291892),(1310,1053962173263806516),(1311,9335119980317432512564),(1312,1711489362959507516),(1313,13134568225872584024105),(1314,119688341966159519812812806),(1315,139103590645933),(1316,1053962173263904832),(1317,1153060607593193629),(1318,17181958255),(1319,1153027620096811165),(1320,1139539913710731452),(1321,1062976521022054601),(1322,132506520756425),(1323,14093884496544566927454),(1324,1153060605781188768),(1325,2576170576490284032236265043787782),(1326,128657491853352),(1327,1720444884832141391),(1328,14093884496544901898271),(1329,266418961505873197272572776792110089450380738525593606),(1330,1139536614571606189),(1331,76774906680429917789200437),(1332,1157564205408059488),(1333,1157564200911495232),(1334,911213333594110427042786172969),(1335,1657386792259280944),(1336,1157564200911765600),(1337,99516809379901),(1338,10920940906132227260441),(1339,626464158842108411139412754476),(1340,1333156206390673449),(1341,567611758935757454295969254151111464501252),(1342,864785694038827049),(1343,9335119974267567374380),(1344,1153027620096704561),(1345,1080992568060772464),(1346,1139541013222342768),(1347,1139541012483776624),(1348,9335119974268373172288),(1349,25233784931),(1350,1053962173800874068),(1351,1135035763589218428),(1352,72846082657519208192385181),(1353,8449514104402369257605),(1354,89464348029139843910148101),(1355,4888617841905776138522275359465524),(1356,96720411758074186109788185),(1357,564532698138107373520033136656),(1358,425883413369146834369548369936),(1359,1062976521022021796),(1360,125906229436548),(1361,14020088513050473889869),(1362,15532721522146049073188),(1363,8264988121269237710876),(1364,869298635421351964),(1365,9482653343878499565664),(1366,125907034874029),(1367,11806488200064943906857),(1368,103366241132676),(1369,8892199933374580301888),(1370,386269332112014665571836854288),(1371,1153061708514549982),(1372,63140905975322031565005558762646765617),(1373,10920972448372451778596),(1374,7822122117520706740308),(1375,66497856833787026402869393),(1376,983017480915942727563469889542),(1377,14094388902452215595102),(1378,633898146676459638310772990149),(1379,846776246015983644),(1380,12148121765),(1381,402910274752487364963871791188223075778584),(1382,10920940921527000735785),(1383,12148121757),(1384,1139543212379906244),(1385,8265010643660253265948),(1386,309521886228275893918706802729),(1387,106115020071060),(1388,107599010100150317097525289),(1389,125906229502109),(1390,119686534126683053747314694),(1391,309521886228302930912586891324),(1392,309521885896220999688657412137),(1393,9445818439363969941661),(1394,125906229338245),(1395,314474553079809162984064254000),(1396,2576168112700828914875934930878544),(1397,37782916774043986845630496),(1398,140203907703009),(1399,959366238043406489),(1400,9445818456958840709280),(1401,4353900008745606725652),(1402,8892362091551219982469),(1403,14631313578),(1404,1826968),(1405,15704883371),(1406,11363649242107861958661),(1407,72846488485888830138253452),(1408,62871559102898838361587865),(1409,119859720831134),(1410,1153060609002873020),(1411,139652943790241),(1413,1153060607526346940),(1414,111225344864159682825420845),(1415,111225344864155832655675433),(1416,139104127500461),(1417,71335183677954199131848869),(1418,815220256393371672),(1419,125908377182370),(1420,89464347812967062064930824),(1421,76473007658788283340341334),(1422,103366240927781),(1423,11806479192865823391789),(1424,117110136406169),(1425,1703893262381393306301675551760390),(1426,1607853793696514108),(1427,125906229502100),(1428,15237582629114894729310),(1429,1711436585461702716),(1430,13577312601638340780073),(1431,21103644591356310488466182758950109190),(1432,762640888115476688961173684277),(1433,10920940921526195453993),(1434,10920981453922841788457),(1435,742798179452144823471930949668),(1436,63144577091456966753701091441725644806),(1437,1711436585126092892),(1438,881506399244266231986502672420),(1439,8052879221495280078494403244793862),(1440,13134635782615975370820),(1441,1053963823135424669),(1442,8032775075259351722838073734086716),(1443,1711436583984922653),(1444,1711436584387829820),(1445,18445249447015289697669823434693066756),(1446,990909029164490905),(1447,15369412669),(1448,10920940892388331888657),(1449,11806353092076122800153),(1450,1711436585058664493),(1451,25233776681),(1452,1148550411634647238),(1453,14295670941),(1454,140203907727553),(1455,11806208974138261184544),(1456,1085494519158710445),(1457,107598382910851808959569961),(1458,140203907358895),(1459,752701397534941437366261555216),(1460,982954919004746136508650536964),(1461,881506399096678750456002289700),(1462,53175367128014906097874914103143931910),(1463,8707921652069246017676),(1464,140204713058535),(1465,108203214755541699262816303),(1466,28991996008),(1467,144294678971646624732074203901694396383236),(1468,4237577169921246848400250581401117624841248774),(1469,114859316620739711664037924),(1470,572025879401398332),(1471,207996898847158477818741964804),(1472,130304745758765),(1473,314474552747727231760134938660),(1474,140203907670209),(1475,1711436585059000380),(1476,11363649242107258019859),(1477,125906699329699),(1478,11806425149670295044137),(1479,96718677764131257546350633),(1480,13221798050),(1481,14020097521897922068509),(1482,1135012663307706397),(1483,954846687443263509),(1484,27918131241),(1485,1269912),(1486,117111142907997),(1487,314474553079800153585719148592),(1488,140754603090095),(1489,8486367059600433004593),(1490,7822284272946888998961),(1491,1072120151775430226237511245853),(1492,14020097521898190544941),(1493,16980025498),(1494,12147990681),(1495,14020097521898995851309),(1496,127558718357613),(1497,1392792),(1498,11806208975238309716009),(1499,14093884498194169970782),(1500,9298023803244316696600),(1501,2150185509078721673959301611405318),(1502,8032775075259351700320075597234236),(1503,109963243167796),(1504,9335106465120168443968),(1505,16980123800),(1506,69825498701864),(1507,1153060608600219836),(1508,140754468479136),(1509,13422567464),(1510,117108861280405),(1511,1144042962843959422),(1512,703182888937228214509074882586),(1513,117110136479897),(1514,1153060608599883949),(1515,15435874401),(1516,1950115816477630500),(1517,69218825407645030770286653),(1518,1884348),(1519,8117414164280642871444),(1520,1053962173263740972),(1521,11611119748),(1522,8117553784115227164812),(1523,2654377318963016491907474694472292151423387700838491422726),(1524,11611119770),(1525,846776247359127700),(1526,37783433332437438158970921),(1527,117110136414357),(1528,127007888679061),(1529,119988322805682997972582406),(1530,1892484),(1531,567031247494518527750348185624),(1532,6346382558636177530924),(1533,14020088501504527933500),(1534,93546062451159088094922321490890741448934485527674884),(1535,1153060609002922172),(1536,15906726076),(1537,14698381469),(1538,6936768501468087222412),(1539,1085496718383685796),(1540,14093884496544902397999),(1541,9445872508951938695356),(1542,15495773989154304360496),(1543,1693493113303924838),(1544,1139531666635063469),(1545,21103786607843360405955800021114101766),(1546,1139536614571483293),(1547,117104230047765),(1548,76473192162263870943240276),(1549,11806208965891655467037),(1550,15385147558008749203476),(1551,1711436585864364092),(1552,140754468577468),(1553,1319064),(1554,107599010140684363212816420),(1555,11363757335096190074900),(1556,959366238043398301),(1557,77380587462704050920988756),(1558,109964048474176),(1559,1080987062314213425),(1560,11611168925),(1561,1080962870977921073),(1562,71334482607099957166186636),(1563,4686036004056255176757),(1564,1697914237344882724),(1565,1153060608197435597),(1566,125358553505876),(1567,8154415749262129758261),(1568,8892362084954620371142),(1569,8486529193584326156325),(1570,1139543212245459108),(1571,13909353998815282921520),(1572,4685981961960507113520),(1573,125356406022196),(1574,131956697071721),(1575,9335047913369357680668),(1576,117110941851805),(1577,1139539363417915549),(1578,117110136389781),(1579,14020088511401206521916),(1580,1148550412170936464),(1581,15495828037297970651196),(1582,1040452474497474717),(1583,117110136479901),(1584,131954817966121),(1585,990909029500035205),(1586,14020097521898660306997),(1587,959354691828981893),(1588,531481933855924260),(1589,9372085528807870210174),(1590,990909029499961477),(1591,16912449655),(1592,140754468700221),(1593,77380144857966264442298513),(1594,76473450488750592482508852),(1595,6936691930377474965644),(1596,11806208974138261110801),(1597,1736801),(1598,1053968221517553861),(1599,309517654655852327595355291684),(1600,116560312934452),(1601,7379400247656378327068),(1602,990909029500076180),(1603,14228054100),(1604,125357748199465),(1605,1035914234817200172),(1606,16979828890),(1607,76776124651994073097543806),(1608,139104127590618),(1609,8782597818727640525625098340900870),(1610,1053963823134769180),(1611,128656551944347),(1612,139103926198485),(1613,1148557009375428796),(1614,1884279),(1615,1139539913710534820),(1616,9298113881829370470453),(1617,140204712665276),(1618,9445872508951267221661),(1619,132506990731493),(1620,9335065932721843175452),(1621,16979959965),(1622,15705219276),(1623,7464758664006427647793953608433680),(1624,111225344864155832655814697),(1625,309521886228302930912586727472),(1626,1148548761897353374),(1627,1736859),(1628,905319193217540233),(1629,1139540462392541357),(1630,11678195856),(1631,720660062952104069),(1632,14228619421),(1633,68010194731447372336168988),(1634,89070979195029),(1635,990887036314656916),(1636,11806353092075116109853),(1637,1031445275242340485),(1638,1085495068914786505),(1639,140754468831405),(1640,95668317429913),(1641,37887054540070218333315048551659732996),(1642,905311496300560529),(1643,106114550341785),(1644,1062975419295572101),(1645,1062975420436422789),(1646,117108861247637),(1647,1058471819668201636),(1648,11806208974137992650769),(1649,990887036516016281),(1650,34438048593006909822404069312260986665644532629510),(1651,1139543212245655772),(1652,72846230087339015056490629),(1653,76471236514625638304849981),(1654,13422633061),(1655,990909029500002437),(1656,10920940921526195396616),(1657,11806208970289970487328),(1658,13134644787066249257001),(1659,9335106465116342353948),(1660,1085493418573504676),(1661,1085497267938042057),(1662,25569321001),(1663,794664),(1664,11363487112520941248532),(1665,12148121748),(1666,11363649245956354187284),(1668,1144018221348667436),(1669,107598235323370277922316329),(1670,140754468774061),(1671,9335137999113988702248),(1672,1031445275242414233),(1673,13134550210374026240036),(1674,11806479192865823367209),(1675,11806208975237772812317),(1676,11806208975237504278545),(1677,6004246906456364983595829548941321),(1678,9335137999113987948588),(1679,139103590260893),(1680,76473450488741795987030100),(1681,1416267479403036666797807287573689943197876230),(1682,103366241132697),(1683,9445872508950931677341),(1684,206716105695273),(1685,9335106469518751998149),(1686,11806479210458210877469),(1687,990909027084157076),(1688,1139527814182436892),(1689,11363487112521276825641),(1690,1139543212782469324),(1691,210015244378174),(1692,117110606307501),(1693,139104396091610),(1694,14295728309),(1695,1040457422299799733),(1696,1031427680908771461),(1697,125906699329689),(1698,983017480915942727563134156804),(1699,1139531665762648237),(1700,1139531664621666475),(1701,14647093138680357363716),(1702,38388006841624610300231709),(1703,128656552198301),(1704,18611402986106112290205841887171256357),(1705,954825249047191601),(1706,10920801280799883427865),(1707,76473302901278406086074432),(1708,21103888014933875039562526150776561670),(1709,12617949347),(1710,15705014444),(1711,15906341036),(1712,1603406818917769252),(1713,702597279286403100),(1714,6678428503397238145048),(1716,1031427680908845205),(1717,257522055946651336867326459912),(1718,8412706206640988389517),(1719,12617949221),(1720,1135006622973657132),(1721,49186790657690541945617042262533996548),(1722,696360),(1723,13134568225872583958569),(1724,314474553079782138634568073261),(1725,846771299422552220),(1726,1540228),(1727,14020088513048997437500),(1728,13208400242012188368963),(1729,815235648146702364),(1730,38091802690414730546360416582377220688796109144070),(1731,140754468831413),(1732,111225344864159682825560109),(1733,1153060608667295949),(1734,9445872501803569422468),(1735,1080963427445112876),(1736,21104029944759379108411043335368843270),(1737,93090719587568061933592612),(1738,172879394713975058762085446783057359142918),(1739,66498779238544706290942085),(1740,103366240075816),(1741,8855301943827430203536),(1742,8052879221495280078494403580338182),(1743,9298212967625222496380),(1744,8892375604541407002668),(1745,990909027621011613),(1746,990887036516016276),(1747,10920940921525859885097),(1748,99517413359749),(1749,108203214782565496453390406),(1750,76473192180283217255235636),(1751,140754468741277),(1752,76473192180283217255039004),(1753,108203214778061896826019910),(1754,1139539363686490316),(1755,9334953325138503335980),(1756,9445872500153832145069),(1757,8855504633850288898220),(1758,237708971094869580593655521284),(1759,13135149190224514818089),(1760,9335106467319728668712),(1761,1044961022262485156),(1762,8744788135111843749940),(1763,12913707192698014449694),(1764,544755581670577554222325407897),(1765,128658230124741),(1766,1085495068914720964),(1767,129757943210165),(1768,176479536029737),(1769,206716105793621),(1770,1387141674135879699),(1771,1135024216971124789),(1772,1085497817693855868),(1773,314474552747727231760135004205),(1774,117110136479893),(1775,8892344075504718184593),(1776,123315045777652445849600045),(1777,517250301749798462151743692890155155562524),(1778,1010196855010560369844457848877),(1779,139652943790225),(1780,117110606307493),(1781,77380587593322185016901684),(1782,76473450488750592482771028),(1783,8855392028461273514049),(1784,103915995889692),(1785,103907338846236),(1786,1008910231990435868),(1787,103908345479196),(1788,1080899647985524776),(1789,14295670957),(1790,8892362084954620371125),(1791,139104060407989),(1792,13134568224770857787428),(1793,129757741613205),(1795,76170148870430250720829464),(1796,109961364021272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ec3d982591985 0xa7c4764b098f4a 0x9343d28bb91612 0x5d614b88fb02ea) (w 0x5d43f783a71039 0x2a44163800882eb 0x160c1c18468858f 0x229c357889b046e)) (q (w 0x24040b786f30dde 0x117c2ca446989d2 0x195c45c8237070e 0x117e37986ef114e) (w 0x203a44dc9c10e65 0xdfc61e886b09d2 0x2c5470385970b0e 0x312c435480f9c0e))) (q (q (w 0x161c2cb84e908d2 0x12945f38b7491f7 0x1ecc0b7877d03f6 0x23ec40887e10e3a) (w 0x228a47dc587085e 0x161c6618c4b10d2 0x2a422f48698b2e 0x165c2c388a307b6)) (q (w 0x2f9e1038be688bf 0x2a74382876313ae 0x1654371828f0522 0x2f9c3a14a9d8b0e) (w 0x9cc55a87010c6a 0xa3c1488df7153a 0x2ad62c385950dc6 0x342a54ec7851539)))) (q (q (q (w 0x29725f3c1691b26 0x1d0c6188c03058e 0x2ad454e89eb17ce 0x222452f89dd079e) (w 0x135437a88a711ea 0x1b5c37186d909ce 0x10bc2c3859510d6 0x1d0a163c45f0b2e)) (q (w 0xb1c2528763113a 0x1b8a163c86908be 0x1df425285950a8e 0x23ec16385478f66) (w 0x8c2163c58708da 0x342c434c2371646 0x23d43b88169174e 0x165437186d9114e))) (q (q (w 0x1c443ea87a7187a 0x5d444d8587058e 0x37246cf4175901e 0x23b44f581411862) (w 0x93458487a504a6 0xa5c44d880f02ea 0xb1e43c881c82eb 0xe74399417582ea)) (q (w 0x161c2e0829702ce 0x1e941298a96873b 0x203e2c3846d13ba 0x22762ca84a51ae9) (w 0xf2440786ef1172 0x5d41bf85470b0e 0x21e42c3889b073a 0x222458a89dc8a8f))))) (q (q (q (q (w 0x161c61e85950db2 0x208c1ce81750792 0x30f42ca480f8a8e 0x32842d686ef1172) (w 0x208c2cb880f0f4e 0xa5c0ba83c90a8e 0x1c8a0bac39d0b0e 0x46c15045479926)) (q (w 0x23ee1d38dee901f 0x1654371863d1599 0x28ca55ac587153b 0x36b2519c7810cde) (w 0x19bc5198db913d6 0x1d9455a866f8f02 0x1daa584c5e519da 0x2a41d3823702d2))) (q (q (w 0x229c1ce88fb1612 0x161c67685950dc6 0x36e46d68a329613 0x1ec43c081b10bca) (w 0x93412882550486 0x28ce0ab839d1612 0x1a946018c0b18e9 0x1d1c2f283fb04ee)) (q (w 0x342c3bd4b098f62 0x23d40ab8def0572 0x161c67685950db2 0x1334352874c962b) (w 0x1a5468584650572 0x300c3a24b2382d2 0x302c2de8507145e 0xe0c5b54c75860a)))) (q (q (q (w 0x32a463a4cc3846e 0x330c0b783051a0f 0x55c1ce8b150bca 0x1b6447a86e3114e) (w 0x2c562c38ced0b2a 0xa7e3ae829f0f2d 0x32a414f85e518e9 0x2c2458a824f049a)) (q (w 0x28ce0ab839d1466 0x2ad4337c5e50cdd 0x55c3d887651896 0x324c3bd4ab59372) (w 0x203462685950dc6 0x2c562c387df0e36 0x27ac6dc8dc10b79 0x5a44eb82750a0e))) (q (q (w 0x1b6444e4c758bca 0x2c5463a82370ca2 0x55c55a80a904a2 0x8040de4ab58b0e) (w 0x17f40828a450092 0x284113809b0156 0x229c3108231046e 0x1b8c0d2824f02de)) (q (w 0x9dc2ca8243053e 0x2034626814107f6 0x161c3ae87df0e36 0x23d4661404982ae) (w 0x165437186d9114e 0x179448f42018b0e 0x9341278d06853f 0xa7c3a184a50402)))))) (q (q (q (q (q (w 0x2c2402485e518ea 0x26e40ab8a33156a 0x21e41ce81751382 0x229c50d8a248093) (w 0x12742ca86e310f6 0x1b8a100c2510b0e 0x247e2ca8771174e 0x26e43d38587187a)) (q (w 0x28ce02481750e66 0x24a40d689a511cd 0x2e9459b48e79256 0x12742ca86e30c42) (w 0x37b435249a58f1a 0x269441086931816 0x239c3c6824f02de 0x9dc1218c03034a))) (q (q (w 0x1e9c5198c4f0ea6 0x124399881d1372 0x10bc2c3829702ea 0x161c4464049873a) (w 0x22361bf8a3a82eb 0x26962c384a51ab1 0x20443f0871d0efa 0x21e4446825108be)) (q (w 0x28ce625859488bf 0x28cc0ba8a970f49 0xdfc3d987a30e0e 0x161c2368049073a) (w 0x2f9c4ee41759382 0x2a3a519c4a504a6 0xfe416c89df16de 0x3ec08280dd01b6)))) (q (q (q (w 0x30c4662800900b2 0x1d7c3cc814104e6 0x4ba519cbb51466 0x214530821101ea) (w 0x171c14d829d03be 0x55c2cb825308d2 0x2224519877d0b0e 0x1bd443d88a711ea)) (q (w 0x227436b86e30db2 0x1241ce842f02ea 0x117c4e0858708da 0x5f417b40f590f2) (w 0x1dea0bac797120e 0x21b43ae81751a2e 0xfec671417582ae 0x2ed43ae87970282))) (q (q (w 0x1c6c3ef887b1926 0x21ec0ba87b10ef6 0x1b5c37a8d370dc6 0x55c07a89c1113a) (w 0x5d60248587073a 0x15ca108cdb711e1 0x10442e5851b1a3a 0x46c472844b07ce)) (q (w 0x179414d829d03de 0xe9c10842f786de 0x846371887b1a2e 0x16e449884f517c1) (w 0x9342dd83f707ce 0x1bd40ab821105ee 0x21ec68b85e50dae 0x21ec68b866f0dc6))))) (q (q (q (q (w 0x7ec17b42118dc6 0x13d46d8445f8536 0x9342dc8c210b76 0x21b41d3874d08be) (w 0x1a92234c5e502ae 0xae40b2846b099a 0xa7c69387a10f02 0x844234874707f6)) (q (w 0x21ec36b86f5094a 0x179436c88f50dc6 0x2a40e542119aea 0x55c17b8b228397) (w 0x11a65da84a50bca 0x17943a68ca50f0d 0x141c65485bc8b97 0x9342e5829f0e8a))) (q (q (w 0x2ed40e583a708d2 0x334a234c5e502d2 0x47417b85c703be 0x5cc0b78581024a) (w 0xa6c14e80a1074e 0x2a412881cb0466 0x287a337c1570b0e 0x2ac2c0822714c2)) (q (w 0x5bc0f882370462 0xa6c14e80850142 0xbdc2e541f18b0e 0x1d0a0f8c15703e2) (w 0x7c412785cb053e 0x844234866f074e 0x21ec45388f502ea 0x1b5c37186d90dea)))) (q (q (q (w 0x161c024839d113a 0x3d643c89c101ea 0x1eca0bac5971145 0x47446c41f184a2) (w 0xa745578b4709ce 0x165c12c886b170e 0x21ec68c86d91112 0x161c25285950dc6)) (q (w 0xbde49888208423 0xbdc1048ceb0535 0x1e341088823050e 0x1e9c371887b1a2e) (w 0x161c25289a50b2a 0x1fe43998049073a 0x3d440e87d50e22 0x127414c421181c6))) (q (q (w 0x8443b842998b0e 0xd4c3d3421181ea 0x222c672878d1942 0x10bc14b88230b2e) (w 0x1d4c38887f90092 0x16541ce87330422 0x3d440e8587094a 0x1a4c652878c85ef)) (q (w 0xa6c10481fb1042 0x1d4c024839d085e 0x1654371887b0422 0x3d440e8587094a) (w 0x21b43d3435385ee 0x1d4c3998049176a 0x1654371887b0422 0x3d440e8587094a))))))) (q (q (q (q (q (q (w 0x245c3c6404985ee 0xfec1a9824d0092 0x8443a9814105ee 0x1261ce80f50e66) (w 0x1dc2108c45d126d 0x29ea024c0f50092 0x13b41c0823702da 0xbde444893713ba)) (q (w 0x17f4355815f12d5 0x2ac0b6823682bf 0xf9c673415f82be 0x95c6b2872086a7) (w 0x1cfc5dc8bf704b2 0x194417b4381852e 0x10343508dc685ef 0x18dc5658cf2881b))) (q (q (w 0x1c4c3eb82f70cce 0xa3c148839d085e 0x1dcc0b181fb072a 0x49463c42f7872a) (w 0x8dc0b1816d143e 0x89c114887b114e 0x5d432980a90de6 0xbdc14782910b2e)) (q (w 0x1ea20b6c3950ffa 0x5b61ca816d06fe 0x10441e481410d81 0x22e44d389dd1292) (w 0x199c33486f51112 0x161c3b98d150cca 0x187c1a1840c85ef 0x7bc38186c10ae2)))) (q (q (q (w 0x3454208851b03be 0x34dc4d385c70536 0x46c09286f510f6 0x353408e86e90de6) (w 0x10bc2c380e302ea 0xe5417b836f0b2e 0x12d44e0839d02da 0x5b62c3846d0092)) (q (w 0x2bd43c78be30ea9 0x1242c3846d072a 0xbde0b689c1073a 0x27a43b187051b21) (w 0x72c15a82af02b2 0x1ff44538657070e 0x2a41ca86f30dde 0x12d417b83db02ea))) (q (q (w 0x5b42c3846d0092 0xe9c3b5416d911a 0x28140b689ca82eb 0x17946d7874282db) (w 0x5b40ab877b073a 0x117c5578d9485ef 0x1bd443d8b5f00f6 0x1b5c37187450442)) (q (w 0x252462281cf03d2 0x15b42bb874f0e02 0xdbc14f84b5160a 0x10bc14b84ff0bca) (w 0x27040ab8049073a 0x2a1203dc2f702da 0xfec13b85bf1806 0x55c1ce807b0eba))))) (q (q (q (q (w 0x1a9203dc04902da 0xe742f2804909fe 0xe9c3a6429f82da 0x1ec47d807b053e) (w 0x2a430581ca80f7 0x9c42db83c90eca 0x11bc15a81590bca 0x179425a8b0508e2)) (q (w 0x1241ce877b09fe 0x5d403d816d02ae 0x1b421686da853f 0x31140e781e90442) (w 0x12d458285770ada 0x13fc2f2835306de 0x324c4dc87b080db 0x1b44e642f78dc6))) (q (q (w 0xe7402489c102da 0x1b60ab82970b82 0xd4e0e583a71151 0x1e821bfcb1308e1) (w 0x229c1a98387874e 0x3e413885950dc6 0x161c68689330b72 0x13fc036829f00f6)) (q (w 0xe74024816d0bca 0x318417b859486a7 0xd4c3ef871b101a 0x5b403d829f00da) (w 0x1b64e0858702ae 0x7c203dcc0317c1 0x874496416d84b2 0xa7e208836a83e3)))) (q (q (q (w 0xbde27b8509192d 0xd4e52f85971021 0x1c21cec59b1afd 0x139c2d8407187b2) (w 0xe745c388d907b2 0x117e27685b0881b 0x117a234c4c915f5 0x1c4c46c445f87b2)) (q (w 0x2ec6a045cb8fae 0x175c49c88de8bfb 0x187e51686d48c17 0x174c329c3c511bd) (w 0x912332c2450caf 0x10a462c466f996e 0x1a862ef85d30ba2 0x33d40b28bd90d65))) (q (q (w 0x1ff42e546a58922 0x1b564f5853e8b97 0x92a36dc39d10ed 0x10aa3a7c4c9196e) (w 0x92c445c117078a 0x22766018bce911b 0xfe441c48a984e6 0x12846d348df8ebe)) (q (w 0x23ee2828d8a91e3 0x14fa483caf90ba5 0xc820f6c4c903da 0x1b2c6c4465d8cba) (w 0x26962ec8d269263 0x11ba4f4c5050ea1 0x16e250fc9090a16 0x12d42b64a2d84ee)))))) (q (q (q (q (q (w 0xf244974a338a02 0x29ee496879494c3 0x2a144a084f5107d 0xc8427a88369283) (w 0x2ad61cd882c952f 0x1dd2565c3050b75 0x136c5754af58936 0x2c261e1842c95f3)) (q (w 0x2a1c51784f50f2d 0x2c4e4ed8474945f 0x2c5612a824f0e8d 0x2c8e58a8bf90f01) (w 0xf7a59bc17316d1 0x166c5a24327864e 0xffc5a14b698cfe 0x145e1a185169687))) (q (q (w 0x1dc25b7cc7d1b99 0x13ec2384ba78752 0x2f961f68be4976b 0x2a1a5f3c28b1855) (w 0x9d466785bb07d6 0x2fde3458362950f 0x94010827f01f5 0x2d543c94021830e)) (q (w 0x7ec6fc4187970e 0x302e1d0877297f3 0x3f2615ca511959 0x5943b34c599736) (w 0x25ba63ac7c50f06 0x348c4354c7989d2 0x165c12c8ce1168e 0x1b6444486e310f6)))) (q (q (q (w 0x329625285870b2a 0x32a62df8379145d 0x1652478c1ff11e1 0x1f4c2ca4cc3983e) (w 0x1f4e25086af1172 0x334e2ca8863046d 0x34c24e888110d5 0x339e24e859499cb)) (q (w 0x13cc43f4ceb81a6 0x3392676ca55124e 0xe843e04ce589b6 0x33b667687b89a0f) (w 0x2f3268cc50b1959 0x38041184d1d9862 0x1bcc37788a70d5e 0x2472691c4e91202))) (q (q (w 0x954150491d891a 0x27644fe4d27824e 0x1a5c0eb49d984e6 0x14746d54d378362) (w 0x27fe61889fe9a83 0x16b41998db30d75 0x13f46564d4d8b56 0x1cf4666872c9ab3)) (q (w 0x129434784ad0e72 0x1c826b2c7230912 0x13d46564d6798be 0x362e0898b089aff) (w 0x17944728d918886 0x2ae26c9c3f306de 0x171c14d89370a92 0x1bd443d8889134e))))) (q (q (q (q (w 0x161c36b86e30db2 0x35942ca4ab98b2e 0x1cac23c82591572 0x32926cac89b0b0e) (w 0x222469f8739170e 0x35942ca86d90da6 0x964397872b0dfe 0x226c2c38d950e46)) (q (w 0x22245d487249b2b 0x321436c87391852 0x359436985951a7e 0x365439080bf07ea) (w 0x30a644d86ed0b0e 0x365639c8b310da5 0x1c9c2c9872513c6 0x1b6444486e3114e))) (q (q (w 0x1cfc14b8c291772 0x2ddc6c24dab9136 0x2ce45c3817302c2 0x324c5a38d951112) (w 0x27741998dab0e42 0x1b8c36c88a71112 0x1cac37f859510d6 0x165c44d85870e5e)) (q (w 0x1cfc6148bb90e4e 0x160c4054b77852e 0x202e11b82310136 0x2dde44d8d6516ed) (w 0x16b439085470de5 0x2ee45bb83c907ea 0x1cfc2cb8c290e4e 0xa5c397872b0dfe)))) (q (q (q (w 0x226a2a3c89b0dda 0x30c43924b779aca 0xfcc62e86d29773 0x30a644d86ed0a8e) (w 0x1c940b284df08d5 0x321439c873d1226 0x1b4c15a82c91b26 0x1c9c5f883f3071e)) (q (w 0x1c8c61487211926 0x165437186d911ea 0x1cac37f854716ee 0x1bb42c385c10e5e) (w 0x7b42e845479136 0x11e45ee4b778486 0x30a633b868a97e3 0x31762cc84d50b51))) (q (q (w 0x359627182610b61 0x36160ac899518e9 0x75a6c9c26f0e91 0x292433184f703e2) (w 0x355e27e8d5683e3 0x365605e82d5071d 0x36ae28784fb1491 0x18ea6d6c5230901)) (q (w 0x18ee63f88810b06 0x8dc05182770e91 0xcc42354881849a 0x35fa198c4eb0382) (w 0x1794275c87511f6 0x31fe1d0883091f7 0x36be05c8d7f8e82 0x36bc6d8c5db0bfd)))))))) (q (q (q (q (q (q (q (w 0x176c4834daf87e6 0x355e6ab8782920f 0x131c22386530495 0xb926d9c5db01aa) (w 0x35c17c83010906 0xc8448483b906ca 0x21d448380b31b66 0x364206bc3f30bb6)) (q (w 0xee61f983b906ca 0xd52241c24f1a09 0x229c241879b1622 0x34c24e85950dc6) (w 0x12240ac8cd2920f 0xb24069892708ea 0x299c588cc911213 0xfcc3e689071086))) (q (q (w 0x35c3da884d0136 0x35e6d788fb06f2 0xfcc06b85e91289 0x1274503859481af) (w 0x241c0b2877e920f 0x210c418858b120f 0x213426684fd0f36 0xb241618cad11f6)) (q (w 0x35c1f9838f056a 0x1e6c26f8906940f 0x162c1c782b51226 0x23d4685877e920f) (w 0x241c3da85950db2 0x16fc126858b093a 0x20c44218009140e 0xb2415a88fb109a)))) (q (q (q (w 0xfcc06b838f0596 0x34c2c587a88597 0x176c4f3887491f7 0xe3c1618cad0596) (w 0x91a06bc3f301ae 0x194c12342cb81c2 0x244e1618320920f 0xa4c46c851f12f5)) (q (w 0x1cea28fcb2b168e 0x2d9466b45478a8e 0x279e1eb8d6492f7 0x8e011834105b5) (w 0x2d5422f839d0cfd 0x117e0a28abe85b7 0x18ec27482730f05 0xfd43df4a07849a))) (q (q (w 0xfb440d4a67800e 0x2f7c00387bf07fe 0x334240dcc31198a 0x1e0c503881b1252) (w 0x229c36c888913c6 0x34c25285950dc6 0x1f0a40dc1690f96 0xad45de81f11522)) (q (w 0x1f241188d0b0d56 0x1edc26d85a70b46 0x1e0c47a87090f76 0x222437188a713c6) (w 0x281c06985950db2 0x2dfa0f8c169094a 0x7c40ae846b14ea 0x23d431e87091a26))))) (q (q (q (q (w 0x37400583a91712 0x278c3c180590206 0x1b6444486e3114e 0x129450380d30b2a) (w 0xdb40e441f182d2 0x76c0d5866300f2 0x136c3e489df0cf2 0xdb606e8059099a)) (q (w 0x11942bf81f10b51 0x164081810f06da 0x229c4f1878311ea 0x165436c88890dc6) (w 0x12940b48a0701a6 0x278c3c18c310012 0x1b6444486e3114e 0x43e25280d30b2a))) (q (q (w 0xffc1f68663048d 0x2f34503810f01e6 0x30c40b483a90f7e 0x1b8c45389e30f06) (w 0x12942ca86d91112 0xeb43e1410f81a6 0x2f340878bdf14ce 0x206c39483a90f7e)) (q (w 0x278c3c18a071862 0x1b8c36c88a71112 0x129406987cb0b2a 0x338c4cb410f82d2) (w 0x1ee41cf87c083e3 0x299c2ef88e506db 0x198e21786910f96 0x27741d98ac30995)))) (q (q (q (w 0xe3c0048c7d036e 0xec404d84cd1b2a 0x378c11b89370f7e 0x338c3c18997018e) (w 0x1b6437a88a71112 0x165c2ca86d70dc6 0x1eec3db86630f9a 0x1f2c53380d301c6)) (q (w 0x21aa331c42f0d22 0x206e271896b0b02 0x229c6718783132e 0x198c3e489af0dc6) (w 0x299c08787c501a6 0x198e21786910f96 0x2cc4503c0c70f7d 0x249c1e787be9523))) (q (q (w 0x2d5419984cd06d6 0x1bd437789dd126e 0x1e0c548864f10de 0x1f1c06987b719c6) (w 0x1f342cb86c10822 0x1a4453388e50bbe 0x1ee43e587c9085e 0x1224256849b0952)) (q (w 0x7c408787c50cc6 0x1f2c533842f0d22 0x198e05086da821f 0x43c0b18ce30f05) (w 0x299c21787290d22 0x2746ea410f8f96 0x9740b1881a8d23 0x263a360c4a901a6)))))) (q (q (q (q (q (w 0x341c08746db8592 0x43c17a87c2821f 0x43c5ad879c821f 0x22244ba410f8726) (w 0x18f4478481b91ea 0x263e59b8b3e92eb 0x1de2533c3a11055 0x117c53d4a918952)) (q (w 0x1d6c04d83c904e6 0x8c459c8237125e 0x1b643ca88a71112 0x18ec2ca84e90dc6) (w 0x1ebc62180d31342 0xa5c40487dd0e32 0x117e41e84a50b42 0x222463c4a7b9bf6))) (q (q (w 0x59460d866711ea 0x165255fc259094a 0x2cc637788b9193a 0xeb43d78bd30e75) (w 0x1b8c33f88a71582 0x167c2d8859509ce 0x1c6453d883507ae 0x2e1c25288090fba)) (q (w 0x29ee41e8259168e 0x14c46c810b01d9 0xa8414e816b03ba 0x21ec30688f519c2) (w 0x1a1437186d90c2e 0x15e42bf84e70b2a 0x207c1ed88a30b62 0x20243ee871914f6)))) (q (q (q (w 0x2d1c5c381bb094a 0x35ba0b5c259107a 0x2b043d7819b04da 0x19fc37188a70c7a) (w 0x15e40fa84e70b2a 0xf6c451840d0b62 0x129440487dd0e32 0x103612c8b47170e)) (q (w 0x49c41a8bd308bd 0x49408e840d103e 0x5ac091873b107a 0x20f42528b3082d7) (w 0x307c481896e881b 0x5ac3ca84e902ca 0x20f42528259081a 0x23d40b28c7882d7))) (q (q (w 0x37942d5440d9112 0xfcc42348a38b5a 0x29ee42481670b2e 0x15642cd8435064d) (w 0x138c595886b0b62 0x1b7c30e86d91112 0x327c68c43278b2a 0x27640804b3188ea)) (q (w 0x1646cb4b3f84e6 0x30c4621c00917bf 0x1e543ad814707ea 0x93412e825f1342) (w 0xe544154c91908e 0x240bc847099a3 0x5ac3bc4ce39996 0x338e2818ce29adf))))) (q (q (q (q (w 0x364609382510541 0x3e24fcc9f91329 0xad42354d9591f2 0x103445e88469b2f) (w 0x20f425285950db2 0x2b2445987790f2a 0x25f411e823f049a 0xde41c68b12917b)) (q (w 0x36562448d9492fb 0x2e4533ca670e75 0x2d3c03648bd917a 0x22f440f83a901ea) (w 0x207a07ac8490f8e 0x36542ca48bd80da 0x1e525a7c8b3193a 0x22cc0918c1b12fa))) (q (q (w 0x2d6c3ad80b90e76 0x1b8c43d87c70ef2 0x36c239dc8c3169e 0x3d45eb883507e6) (w 0x2d3e6b7884681eb 0x2d6c3ad873b01ea 0x334440f40f58f8e 0xbe207ac0f50e77)) (q (w 0x21aa6b7c0b51b1a 0x9945ee4d8d89d2 0x85c15340f581ea 0x36be1308b7c9b2b) (w 0x289a6d8c4f90641 0xf2c2d44db389c6 0x17642db4db78b36 0x2d7e1938b5e9b83)))) (q (q (q (w 0x322e3ca80591915 0x75a215c42f0855 0x27f44ec81ab01e2 0x75e2f3835681e3) (w 0xa9a2fbc2690bed 0xfac5174dc784d6 0x16bc303889e9b93 0xaa46ca89fc8b5f)) (q (w 0x1444656460784d2 0x37361048b529b2b 0x19fa077c0ef13b1 0x8246c84dd5966e) (w 0x29961408a649bcb 0xd546cac4fd1b29 0x2f761338bdc9bdb 0xa9a6f7c92913f9))) (q (q (w 0x9fc5274df78c92 0x2f561408bd4949f 0x1e26fcc24d0b71 0x137c5014e018132) (w 0x335a44cc89902de 0xa04501c9231252 0x36c66d885b69c0b 0x2f546dc8db50b75)) (q (w 0x36d65eb88350502 0x1b62100c2910401 0x16541e88db9983a 0x89c0b9845d10ee) (w 0x34c3488233046e 0x381e05184d509ce 0x36d2705cac10cfd 0x36d65eb88350bd2))))))) (q (q (q (q (q (q (w 0x27fc32480db167d 0x1fc41cf882a967f 0x20d42e080d71c1b 0x20d206bc73b17ae) (w 0x802275cbd709d6 0x8061278299051e 0x21d427c83b91959 0x1fc214ccbd7106a)) (q (w 0x20f44158299073e 0x212427588450402 0x1c643ff875b01ae 0x3d43d788090fba) (w 0x16cc12140d78e76 0x2cc404d81551212 0x2470682c90ede 0x3d43d7824f1996))) (q (q (w 0x2f5c41a83f314ce 0x2262100c0d70e76 0x1b8c36c88a711ea 0x20f44298c0f0533) (w 0x176c2f288450402 0x3d43d7824f01ae 0x37b206bcbd7106a 0x1e545eb883507e6)) (q (w 0x1de206bc73b01ae 0xa4c5a3867f1582 0x1b6445388891656 0x1c6454885950dc6) (w 0x268406988090fba 0x3d43d7875b052e 0xee606b88470403 0x4e40d58967048d)))) (q (q (q (w 0x13ae22584431142 0x2f5c41a89291141 0x2adc53d47f194ce 0xf241f285ad0642) (w 0x1b6444487f1088e 0x13ac1b780f90b2a 0x1ebc14b89a101a6 0x211406b884701ea)) (q (w 0x299c5eb88350772 0x6c448343b98e76 0x1cec1bc84eb8642 0xf0c27543b98772) (w 0x24a436a85d689d7 0x1b565eb88350bbe 0x37c1f28ddf00f1 0x27ac12288a10642))) (q (q (w 0x1cec36a85ef1252 0x2f5c41a83b909d6 0xee606b829714ce 0x2482275cd1114cd) (w 0x6b400486d5816e 0x299c5eb883507e2 0x1de21dcc3b90e76 0x21244ee86f31926)) (q (w 0x20243ee871915da 0xa5c4d08bd7106a 0x35c42380f50f5e 0x229c36087788fe3) (w 0x1fc44228d650de6 0xf241f883e50642 0x35c4238bd7106a 0x2d3a3f8c0f50f5e))))) (q (q (q (q (w 0x1594238482b81ae 0x182c2f745658ad2 0x111c222856503da 0x5540d986531142) (w 0x20ac2758243048a 0x2f5c41a829701ae 0xee43ca87f114ce 0x382a0aac73b0eb6)) (q (w 0x2d1c59582930ca2 0x2cac149867e8367 0x80442243b9968e 0xc82100c0d7108e) (w 0x2bb4500814b15e2 0xf2467144eb8d42 0x1bcc2ca89dd0912 0x1f7438c8c930dc6))) (q (q (w 0xa5c4d080d31012 0x211c0b580f50f5e 0x21220b5ca6701ae 0x20d439d816b09d6) (w 0x5541468a6717ae 0x35c3ad8201052e 0x5ac45e44eb81ea 0x20d427585df1092)) (q (w 0x268453380cd17ae 0x554146875b0f5e 0x80414b80d701ea 0x299c46b81558ef2) (w 0x26620b5cbd7106a 0x15442ac810703c6 0x18741a482a10403 0x165437186df10f6)))) (q (q (q (w 0x1c6454884e301a6 0x3d43d789a1019a 0x2f5c533815501c6 0x5ac3ca82971746) (w 0x5ae42280d7108e 0x3e447283f50e75 0x5540a080d318d2 0x2f5c41a85df14ce)) (q (w 0x1ebc0b181fb02d6 0x33a45f144eb81ea 0x322c13989fb18ee 0x55453384eb0f2a) (w 0x117c41a416b82d6 0x3d406b884717ae 0x13ae27485ae88bf 0x5ae3bc816b08bd))) (q (q (w 0x22f405986db1c19 0x2684066816b1092 0xa5c07a87af01ae 0x5545eb883514ce) (w 0x15960b78d2288bf 0xad43ca845f107a 0xfd4059838f1b46 0x5040b58849117a)) (q (w 0x3345eb883502aa 0x211c14b89a114ce 0x35e07a87af01ae 0x35c3e3814d122d) (w 0x5565eb883514ce 0x17a4533814d1791 0x1e540aa875a82d7 0x1ebc003825d04be)))))) (q (q (q (q (q (w 0x55612680d701ea 0x1d6c12d8db50f29 0x1f1c07a87af07f6 0x31c45eb883501ae) (w 0x20d406b87c70bd2 0x55440f445f97ae 0x1ebc22f88471922 0x5565eb883501ea)) (q (w 0x1b0222fc1191285 0x1de42b4c59d10c6 0x53449145af8f2a 0x20d453380d70f8e) (w 0x1ebc42385af17ae 0x13cc67d45af81ea 0x3e607c84a5107a 0x1e54305c21b0dd5))) (q (q (w 0x229c444892f113e 0x3e42ca86e30db2 0x1ebc423815501a6 0xf9419083c901ea) (w 0x334440f85eb15e2 0x1f1c0a685af108a 0x2f5c41a8a6701ae 0x239470640f58ef2)) (q (w 0x1f1c0a685eb01ea 0x299c5eb883501ae 0x2bca07ac5af108a 0x5ac41a40f981a6) (w 0x35c3e380f517ae 0x3d6249807681af 0x2bf2036c3a900d9 0x6423140a5814a)))) (q (q (q (w 0x12742ab415591a2 0x16be0bf8cde82d7 0x12ea329c4f30ad9 0x12bc06b44bb88f2) (w 0x12de23c84b6895f 0x1502172c47905c9 0x14cc06b454188f2 0x121e24380d68a67)) (q (w 0x65229fc4790a7d 0x12cc06b419588f2 0x12c625880d68967 0x35a25cc4790971) (w 0x14e406b452f8a5e 0x14f629e80d68a73 0x35a242c48501ad 0x64406b45358a6a))) (q (q (w 0x64e0c980d68323 0x35a350c94d01ad 0x2a7c06b46db8dba 0x1bae52980d68dbb) (w 0x35a38cc95501ad 0x2dc406b473b96b2 0x1de648280d68eb7 0x35a3cacad101ad)) (q (w 0x11e42a147af9302 0x1f1e5b080d68a87 0x35a3eecb8501ad 0x11e40f547f1943a) (w 0x20265fa80d683d7 0x35a40fc9e101ad 0x11e464e482b9432 0x198633080d6906b))))) (q (q (q (q (w 0x35a41ec93301ad 0x329c06b48459a7e 0x35e4a980d6908f 0x7b2424c47916ed) (w 0x11e45ee41ed88f2 0x214e0398b0288f3 0x2942cd816117f9 0x24bc2d685b10462)) (q (w 0x2965c3869113c6 0x1e243ac2d11869 0x11040ed81ab0392 0x16406d80f30c92) (w 0x228613983390686 0x1cf237bc25b0ded 0x275454148bd875a 0x71c15248d78686))) (q (q (w 0x23962638afb1846 0x2392482c3a11059 0x144a472c38f016e 0x239219fc2d5067e) (w 0x1f24263833f11ae 0xff41f58a82867f 0x235e0b788d08a27 0x2396263851115f5)) (q (w 0xcfc47283791505 0x1e5a19fc243098e 0x97c12e875d1862 0xcfe19f8d7c898f) (w 0xaa415381370c91 0x44404a807891cb 0x241e15382a903ce 0x2e4a484cc670011)))) (q (q (q (w 0x93c44c492184be 0x25360b18bd89267 0x2142474c64b11d1 0x143452381db068a) (w 0xd160ac81691066 0x328a428c689195d 0x1854307495384d6 0x16da028c03d00a2)) (q (w 0x13341ab461589f2 0x259e12d8d0492ab 0x6f24c0c9af106d 0x23d4405499983c2) (w 0x202e37186d9114e 0x120a4d0c25105f9 0x120e069848d122a 0x253c3ab8277115d))) (q (q (w 0x34c2e081670e6e 0x24560b181fb052e 0x29c46e0895b1931 0x15143c889151076) (w 0x15145388cce929f 0x324c17e49e1929e 0x253c4f08b570dc6 0xbf638a87d91002)) (q (w 0xbf41aa87f11931 0x1d6c41d494f8eea 0xbf44a78791122a 0xde454b42fd8eea) (w 0xbf62a282fd0a0a 0x71c41983450fcd 0x32641aa8a47099a 0x160c13a89eb0486))))))))) (q (q (q (q (q (q (q (q (w 0x143464c8354838f 0x2db4415883a868b 0xbc416487570976 0x14341a28c9f176a) (w 0x8c40ac81691066 0x1c543ec8801038e 0x1cc43c886d911ea 0x1b8c43d88a70c7a)) (q (w 0x20dc25480d31302 0x353a0e3c77505fa 0x26843ab84fd0a22 0x1e440e3824d04a2) (w 0x12a4371863d0e62 0x1dd417e88371302 0x71e4d580d31072 0x26ac1408d951975))) (q (q (w 0xbc60e387c31072 0x1cc217ec5e7133d 0x16541a2c6e30c7a 0x326248ac4a901a6) (w 0x9ac1ab85bb1802 0x1dd448a8790929f 0x2684534894e9343 0x71c3e188391356)) (q (w 0x14cc2e741c785e2 0x173e1d0882685e3 0x173c39b88bf1071 0x71e42a81c70f56) (w 0x11d22e7c4ff0f5d 0x30e44f948398592 0x253e0ff84a902ca 0x4de15381371285)))) (q (q (q (w 0x9f411d89f5118d 0x27860ff8d789343 0x16c24fac51b1819 0x14aa4fdc25f07b6) (w 0x6dc0044a0183c6 0x28764fe89ac9433 0x294e41b85690ee9 0x2232533c1c70bc2)) (q (w 0x299c2e885d308d2 0x7ec634488d8f22 0x34c3ba81630936 0x223644687c30f22) (w 0x13a40b7848d0c75 0xdcc1804a6784ba 0x12cc166819300f2 0x20dc0c880090082))) (q (q (w 0x71c06487750ad2 0xf24677885486e7 0xdcc4198a2109d6 0x58c12e81910012) (w 0x223442f81c70eea 0x21521b9c6ed0f22 0x12c4275c4cd124e 0x17dc1df840a911b)) (q (w 0x26c4a1876f14aa 0x15a411b883710aa 0x1bcc453877502c6 0x9742d0888d0b56) (w 0x217c06481c70b2e 0x223634a8ae090ab 0x71c12e87751442 0x71c2cb88551066))))) (q (q (q (q (w 0x12342278dda90ab 0x13ac4354a6984ba 0x13ae0e3825d01a6 0x294e0e384b514a5) (w 0x217c5298af509d5 0x165c42a8a691066 0xdcc41d8167038e 0xdce3c880d30dda)) (q (w 0x1eaa275c40d0db1 0x1c622b1c3730ac6 0x35ec12148558292 0x1eac064856304ca) (w 0xc7c65a456386e6 0x20ca529cafb08d2 0x7ec0ca86a502f6 0xdcc3d58791038e))) (q (q (w 0x157c29b85330eea 0x174c2eb85f50ab6 0x324529824b1116 0x158c3e181c70b42) (w 0x20ec2c3816686e7 0x8f21b9c56306e6 0x994153456384ca 0xdce1b986ec8d4b)) (q (w 0x1e4636c86ef1985 0x1274271840d0fa6 0x641ed8d4a94a7 0x11942d882930d06) (w 0x15fc47a888908c6 0x12742ca886b0db2 0x95c1d48b5e94e3 0x1b8c43d81ff0952)))) (q (q (q (w 0x30a41b14a7b935e 0x21aa548c3250582 0x28743324a978b2e 0x21aa50ec5e116ca) (w 0x1b8c2c088a71c0e 0x964246859501f2 0x76254fc0a301a6 0x2dfa0ecc1b109f6)) (q (w 0x118c34880a5065a 0x15fc45388f51112 0x1b8c36c817302c2 0x94c6758ce510d6) (w 0x127426d83a901a6 0x2b465f18372814b 0x9fc07882f713b1 0x9e46cc42f786e6))) (q (q (w 0x63c5f54ae18376 0x9e41528cd701aa 0xa9a06ac7c306e6 0x34dc64b4aed84ce) (w 0xdca578c37301f6 0xdcc13381db13fe 0x70e0e1869695e7 0x2bd60e180f10549)) (q (w 0x41401088a115e1 0x5f402c826701e2 0xdcc0c080250386 0x27f43248c048043) (w 0x1672078c2670266 0x29342a841c38db2 0x2fcc0558d44949b 0x7645a140ab941a)))))) (q (q (q (q (q (w 0x9cc5688bdf00b2 0x412578c9ab06e6 0x15c5e68253101e 0x30c413987ab1686) (w 0x71c5ad89ed125a 0xee2407c9ab06e6 0x167456086d91112 0x66c0ac8aef0f56)) (q (w 0x1d5c12c88b50e6e 0x20043ec8715101e 0x151461789ab06e6 0x229c3ba84a9038e) (w 0x2f4c3d543b98c7a 0x1b8c409859d0e6e 0x71c40783b90eae 0x30bc4d5877506e6))) (q (q (w 0x26a44c043b98a8a 0x1dd41dc86691172 0x22240d943b98a8a 0x6040788af08367) (w 0x203e1b98ad100b2 0x414568818101e1 0x30c45e6826713fe 0x70a078c9ab06e6)) (q (w 0x18ea0d9c7570366 0x70e26d84a102d2 0x70c419880f0365 0x71c40087d90e2a) (w 0x6ce1dc87c30eea 0x13ec4b0869703a9 0xdcc0788b430362 0x27ac5a140f19356)))) (q (q (q (w 0x97c3ab824d1356 0x1a5e1b981c70366 0x24407cdef17bd 0x97c3ab8c310d2e) (w 0xdcc0e381b3049a 0x6ce1dc87c31356 0x1eac1b982791561 0xee61dc87c30366)) (q (w 0x8f234bc0c11b51 0x1a5c1dc481384f2 0xdcc4d581b30f56 0xee60b48b388367) (w 0x229c44487ab15a6 0x1b8c36c80d5054e 0x59c49f82970436 0x20043ec87151076))) (q (q (w 0x1dd41b981bb038e 0x283a06ac1b3106e 0x2984118497b92f6 0x94c48e82b5071e) (w 0x222437188a702d2 0x162424885950db2 0x260468187aa9303 0x71c06a897b0f86)) (q (w 0x6cc41b89ab06e6 0x3562c487750922 0x1eac4d58dfb06e5 0x96455387aa92f7) (w 0xdcc0e3824d04a6 0x89c5bf49818f86 0x290c1188d0b09ce 0x1a5c3d581691712))))) (q (q (q (q (w 0xdcc38a8ad10016 0x229c39b89ab06fa 0x165436c88f50dc6 0x16243ba8491038e) (w 0x1d5c54f897a93ff 0x1c543e1898113fe 0xb9c0e388010fb2 0x86c576497b8e6e)) (q (w 0x26061b981b3106e 0x2b8a06ac0d512f6 0x20ca4bdc75705ee 0x34743ab40d581aa) (w 0x26ac1b981c704be 0x26ac6ee837293ff 0x1eac0b48c26941f 0x165437188a7141e))) (q (q (w 0x35404d89810f86 0x20cc24881c70b12 0x33ea06ac85b0eea 0xdcc0d988370a06) (w 0x126c0cf44919356 0x354248885890b7 0xf445a540d5904e 0x258c23e862507ba)) (q (w 0x89c114892f001e 0x8c411b85810b06 0x1ad424d8589032e 0x222437188a70dae) (w 0x65e1298b570db2 0x2d5c371863d10b5 0x33ec42f44918eea 0x12440b488330a06)))) (q (q (q (w 0x94c15083a1032e 0x20043ec87150f86 0x20dc4d5837d06e6 0x1dd45ab86e310f6) (w 0x65e41381c70366 0x8dc0518a030e6d 0x99c078875704be 0x1dd45ab86e3114e)) (q (w 0x62a078c373038e 0x13346188af30042 0x20cc59c8a430eae 0x20043ec871501e2) (w 0x222447a86e3114e 0x71c3ba8b570db2 0x6cc41b821b0456 0x1304277402186e6))) (q (q (w 0x1a0c4ee86b90666 0x2bcc3ab825f1582 0x6ec40087d90e2a 0x1b5c35a849b0b12) (w 0x1b6444486e3114e 0x178441d821b16ae 0x140c0ac81c701aa 0x1dd401081691066)) (q (w 0x861b981b3106e 0x2d0c44585310bad 0x2b4402c8bdf01f6 0xdcc6188273179a) (w 0x65c08d88371356 0x16840d980210be2 0x1fb206ac0d5038e 0x20cc24082df19f2))))))) (q (q (q (q (q (q (w 0xa6c0ac816903c6 0x2b0456e81f50336 0x65c12980d50eae 0x1f6438a80210f86) (w 0x162441b89ab1002 0x21ec36b86b50936 0x2d5c371863d114e 0x209c0e381b30eea)) (q (w 0xdcc50789948043 0xdcc56480210f56 0x2e42010c0210f56 0x12bc3d7846f02f2) (w 0x6cc41b83730a06 0x27fc66940d58042 0x283c3d580d302d2 0x288404d88330eea))) (q (q (w 0x204c3d540f181aa 0x65e13388e48317 0x222437188a70771 0x9b43d543b98db2) (w 0x20043ec87150772 0x354419877506e6 0x12461b98df5038e 0x1244260c0f10479)) (q (w 0x89c1148b7e89df 0x2dac1188237002e 0x1b6427388a711ea 0x94c2ca863b0dc6) (w 0x71c4d5837d0e2a 0x20cc0b480d31442 0x25ea39bc77501aa 0x20043ec87150772)))) (q (q (q (w 0x1dd406a8833038e 0xb9c39b87c30436 0x1fb61b981b3106e 0x204e49f87791075) (w 0x217c06a8a210fda 0x1fb601081b3106e 0x840d98813106d 0x1eaa409c0d51442)) (q (w 0x13be40987ed09de 0xb9c39b84c10f55 0x20dc27785e10f86 0x26a42ca44c18366) (w 0x35451084c10922 0x2d0c621449190be 0x2b4c61882f70fe2 0x1f6438a83b90eae))) (q (q (w 0x26ac3ba81bb1002 0x17c410d88330042 0x6cc41b84ef0b42 0x124441d893f06e6) (w 0x62c0e380d51442 0x168427784910be2 0x860788373038e 0x1aea06ac3ad0e41)) (q (w 0x59c37640f19baa 0x22ac0e1416781a6 0x13f444b418b909e 0x2fa20d9cc210b76) (w 0x13f441541c781ba 0xdce5d2882085ef 0x12461a6835108f5 0xd340698351116d))))) (q (q (q (q (w 0x1ff2260cb570936 0x13043b644ef8736 0x1bb61cf87fc8983 0x1baa38ac9a30a9d) (w 0x130465686eb8a16 0x8c239bc6ed0fca 0x114c2c084cd1472 0x179c535880d14be)) (q (w 0x1a4033870d0696 0xa5c3e883090606 0x229c36b86f502d2 0x165436f861d0dc6) (w 0x114e069876d094a 0x16dc12684cd1161 0x5a4229870d8b76 0x12942ca86d911ea))) (q (q (w 0x3264229c0d30eda 0x823abc737100a 0x249a3bac3f309de 0x1dd422947ab89f2) (w 0x1d5c3d58453900a 0x114a3abc6ed0fca 0x1f9426087570962 0x8240b544538dda)) (q (w 0x17642f2816682d7 0x23d40b4870c82cf 0x34c25285950db2 0x1b8c31e8b328e1b) (w 0x1db406984a50b2a 0x59c543878903f6 0x1b7c30e816b101a 0xd2c06984a50b2a)))) (q (q (q (w 0x114c3dd876d06a2 0x1eac39b416b8ff2 0x13040b588050962 0x5ae3fc86ed0fca) (w 0x27f2229c52f12ad 0x8239bc9ad16ca 0x51c01045e98bd2 0x178e2f18020828f)) (q (w 0x822edc5db0041 0xfcc01045e58bca 0x17ae2f5802087e7 0x821fdc3fb0041) (w 0x5040104145828a 0xfd61fa80208283 0x822efc5df0041 0xfdc010436586ca))) (q (q (w 0xfe61fc802087ef 0x821f8c3f10041 0x1094010436986d2 0x109e2138020884b) (w 0x82214c4290041 0xdbc010443d887a 0x10fe21f802086df 0x821bac3750041)) (q (w 0xf94010414d829a 0xf9e1f3802087cb 0x821f4c3e90041 0x4e4010413b8276) (w 0x4d609a80208273 0x820a7c14f0041 0x1134010414b8296 0x110e2218020889b)))))) (q (q (q (q (q (w 0x82223c4470041 0x111401044498892 0x862258020888b 0x17d21bbc42f06ed) (w 0x10bc2f9444b885e 0x101621784048be7 0x102a203c42f080d 0x10bc0a8440b885e)) (q (w 0x17c621785f082a3 0x59a217c42f0bd9 0xfcc62741678bce 0x11b62c3846c8bdb) (w 0x36b21b3c3671465 0xc5c5b745f5892e 0x159612e85648eaf 0x2aca3bac5971b19))) (q (q (w 0x330433247c3852e 0x1f6626d8a708fa3 0x15d23f6c14d0899 0x200603c89430a6a) (w 0x110c2268113029e 0x12cc409c36f0227 0x20ae254876c904f 0x172a419c3f30b75)) (q (w 0xf9c1904837872a 0x2166252876c9077 0x176c42dc2711065 0x205439783ad10bf) (w 0xe3c40f89129117 0x1ff41cd85db07e6 0x205444580b906f2 0x19c03288369117)))) (q (q (q (w 0xc2c184830300d2 0x222e44587f9112f 0x1b5c0c6c18d0721 0xd343b684a50b2a) (w 0xe464028587069e 0x1ff444b87f9108a 0x162c2e5488b9116 0x1e8c41b816a912f)) (q (w 0x1a403380651116 0x5ae18583090606 0x172a41bc2090ed9 0x268c2ca45cb873e) (w 0x22c637687e49117 0x250c153416b82d6 0x1e8a45bc2a90276 0x23960b584c104e2))) (q (q (w 0xe423fcc3950ff1 0x1f9439780b90ede 0x13043d1839f0742 0xfcc2ed881502d6) (w 0x5ac472883282d7 0x534154416b8ff2 0x9f4472c5e90723 0x13bc0b587fc92af)) (q (w 0x25ee24b876c82d7 0x2ac24c0c3f70b79 0x9e40bf847505aa 0x138c26d87891536) (w 0x165c2c38ae9099a 0x1941a783510696 0xc24181806900ce 0x26a60b588110616))))) (q (q (q (q (w 0x249a4d5c59d0ed9 0x136c54d89ad8962 0x1a40338065099a 0x204418583090606) (w 0x1bb43f284c102d6 0xd2c38a89aa8983 0x1306260882b06a2 0x21143f284ab0ed9)) (q (w 0x12ae4bd84c10f46 0x1c56255849d1009 0x162c415c88b0a9d 0x1c543fe83510696) (w 0x5ac408880d09b6 0x7b42ea488b900a 0x1e240bf827903aa 0x29bc26684e303de))) (q (q (w 0x20441a8834b0a9e 0x1b1a4bdc80d02d6 0xd344bd818d831a 0x1c5426087a3069e) (w 0x203444587fd0b16 0x25ee1cf87e48d8f 0x13043d186c7108a 0x1b1e406888b0ffa)) (q (w 0x1e8c36389a91029 0x1b1e40687150982 0x187441bc83714dd 0x1b1c3dd85950dbe) (w 0x20343fe858b0e2a 0xda41f884428d8f 0x165c48d83529117 0x17542c584cd102a)))) (q (q (q (w 0xc8429787fd0ada 0xdbc22183c907ca 0x1b1c44588b10966 0xc8248dc16b1022) (w 0xdbc22183e5156e 0xd4c40a86c71116 0x113c24886b70df6 0x246c2c48805091a)) (q (w 0x172c3f246b782d6 0x1a403380650d6e 0x172e18583090606 0x126c25688450fc9) (w 0x1bee1f283208d6f 0xb2425a844312a2 0x172c363888b06de 0x19444b45cb9162))) (q (q (w 0xc24181806900ce 0x192c49f46c78616 0x222e0b5864b86a6 0x25441e18a550641) (w 0x172c45882c9096a 0xebc590872e9163 0x1e8c45984c10f46 0x6342a7472f8982)) (q (w 0xd441a6834b09c6 0x6360b58811069e 0x6343c4817f1625 0x1f9416483c30ffa) (w 0x1c543d186c70e5e 0x172c458880d0982 0xd2c26d882a82ff 0x20440bf880506a2)))))))) (q (q (q (q (q (q (w 0x27420c6c6c702d6 0x113408c83e51286 0xab21a6c36f029a 0x113c248472f829a) (w 0x1db46d387888923 0x124436d81ef13be 0x205435a863d0852 0x165444586d70dc6)) (q (w 0x1b1c0bf880506de 0x25ec0c6880d0b96 0x5fc40288590ffa 0x5ac2c3864a82ff) (w 0x129435b8a9a831b 0x1a403380650eda 0x63418583090606 0x33ec42c88048923))) (q (q (w 0x1bb463287e5099a 0x222440884910f46 0x5ac2c383530df2 0x5fc2e085ef031a) (w 0x153a0c6c7bb02d6 0xd441a584db093a 0x20da1a9c16b1022 0x18741a98a9b0956)) (q (w 0x1a403380650dbe 0x1eec18583090606 0x63440a85df101a 0x203438a859502fe) (w 0x5fc0c688150bbe 0x1a40338065112e 0x63618583090606 0x136c3c48aad1535)))) (q (q (q (w 0x1c5457487a309c6 0x20342cb85870982 0x6342f185eb102a 0xd3c1a8834b02fe) (w 0xc0c034806700ca 0x5ac408830b0612 0x1963fe87f909de 0x19d433882e11a81)) (q (w 0x108c032869f0d3a 0x1a6213844480cf 0x30a09bc1370551 0x1cc51140c381c6) (w 0x5fe2f4898082d7 0x6520c6c3690899 0x19414a42e182a6 0xc0e0328682852b))) (q (q (w 0x19fa184c0650c05 0x19430c430b80ca 0x1ae032806a8697 0x18121a7c0650c35) (w 0x194342435180ca 0x108e032867086a7 0x17e2213c0650c01 0x194189449180ca)) (q (w 0xf7e03283de8627 0x2362255c0650d75 0x19452244c180ca 0x172e0328b4489df) (w 0x2eea2fcc0651671 0x1945de460180ca 0x83e032820e8c07 0x197a302c06515b9))))) (q (q (q (q (w 0x194649461980ca 0x192e0328b6c8c37 0x2de232fc06514b5 0x1946a8467180ca) (w 0x19fe0328a248ceb 0x2cba08fc065023d 0x1946f1468380ca 0x1a7603288768d0b)) (q (w 0x329235bc0651bc1 0x19428f46bb80ca 0x1b1e0328d4c8a3f 0xb6a267c065099d) (w 0x19433142db80ca 0xc9e03283268cc7 0x1f62376c0651145 0x19453d46f980ca))) (q (q (w 0x29603280a48e2b 0x3c21dcc0650771 0x1945b440f180ca 0x30ec1f98db080cb) (w 0x1e2601f80288edb 0x199c47a8a8b08cd 0xa823d1c6691172 0x78c28f47bb8412)) (q (w 0x187460f8551064e 0x138c36c86df1112 0xc9e12b82a1020e 0xecc08482070981) (w 0x4264d3829b053a 0x81e16086770615 0x2a82329c52f0ca5 0xefc5e747d995ca)))) (q (q (q (w 0x1fe625288288fcb 0x1ff61d08831127e 0x20b452a89511959 0x24fc24486d30592) (w 0xe84066883113e6 0xea41d088190ffa 0x53c09d88008ffb 0x64c03c48018bd6)) (q (w 0x20360218718900b 0x2046418858b0b29 0x20c240ac843094a 0x20c6412882b872a) (w 0x20de16483f51699 0x21343fb8ccd1061 0x204424484a9095a 0x52c4024815902a))) (q (q (w 0x2b9440448058272 0x841de832090b3 0x368243bc653089a 0x15c2445c25704a6) (w 0x218426548978a6a 0x14bc603895109e6 0x1a458484449147 0x5044518a8d07d2)) (q (w 0x1f54244861b0ea6 0x126c61e87bf0e22 0x21643d348b18de6 0x30f41b78a551162) (w 0x367427748b18936 0xe6c40c48d98252 0x10641a886ec9237 0x21ec444828f0522)))))) (q (q (q (q (q (w 0x165c37186d91572 0x1e9c3e3878c8ddb 0x2606129825712f7 0x2a324d3c1671a19) (w 0x256422989a987ce 0x122445149ab8bca 0x12a4410849b187a 0x2186430824a93fb)) (q (w 0x1334238846f078e 0x26042e088b1126e 0x246c1b789ab1046 0x27f454687bf0912) (w 0x1fa4254882114aa 0x22c624d8c3d095a 0xd446ce86b712f5 0xa44094893709de))) (q (q (w 0x21ec4538889051e 0x1ff437186d91572 0x2a341d888b11136 0x26ac411898113fa) (w 0x1fa452a891b06de 0x12a42568c3d1042 0x1f542e084890936 0x206235bc7bf0e22)) (q (w 0xfdc19048b18742 0x2e1c35d497b87ce 0x328446c49ab84b2 0x16843df87110faa) (w 0x27f6458889a91b3 0x256450f88a31075 0x1eba4ffc4af0bca 0x7ec5ec8a0382b2)))) (q (q (q (w 0x1d4c13988e6941f 0x1e3444987a70c36 0x13344ee83c9141e 0x1b8c36c886b1112) (w 0x208c2cb85951302 0x1c443ea858713fe 0x27f40668049095e 0x27ca449c6b70f7e)) (q (w 0x28863d38a0f868a 0x23a62cb88e9146d 0x12ae19984bf0955 0x1b4222bc4570da1) (w 0x34c59b845b0452 0x13cc2808a8c8da3 0x28962128a8c9447 0x250a519c6070ea5))) (q (q (w 0x51c1554a398192 0x28645464a4584d2 0x296e1328d429433 0x234252fc26b17fd) (w 0x13d44d44a6189d2 0x1a4c2dc85bb1842 0x2eb43d346939042 0x26a60fd8733129a)) (q (w 0x1a0425a817b0011 0x1e9c535c26f0bfa 0x208468a89a911b2 0x138c40e887b114e) (w 0x2a5c3ba86e3099a 0xa5c35b85870b2a 0x26a630d8b7491b3 0x195a537c5051a41))))) (q (q (q (q (w 0x187e13682450c3e 0x16e461084fd1519 0x6b430f46579046 0x1ab43f3461f84da) (w 0x16a42bc857f19ce 0x1ab626d8aa50dde 0x1e232bc26d0cad 0x15ca538c13b029e)) (q (w 0x1adc2ca457393be 0x221c2ca4a7b8b0e 0x25fa543c259110f 0x16ea4bfc9ab04b2) (w 0x195e4118657077e 0x1dc2545c8cf1879 0x2224567875312fe 0x24fc37186d910f6))) (q (q (w 0x233c40e80491516 0x187c41287110faa 0x192230fc26d0cae 0x9b415482a70222) (w 0x187e30f87bf0caf 0x174a545c13b1bed 0xbbc5484a9b8852 0x11ac2ac80810026)) (q (w 0x137c0b281ff0346 0x1b64365863d11ea 0x24fc177c7d30dc6 0xbbc2ca4a9f893a) (w 0x294c3b842ef893a 0x1e3412682711046 0x294e410881d0c3e 0x209402483ad153d)))) (q (q (q (w 0x1b2c2a8851b0ba2 0x1efc1b987710fa6 0x127430f878d09be 0x88a553c821103a) (w 0xa9c154809503ce 0x25630f8a53154e 0x16da111c1170855 0xe7c40c4a5387ee)) (q (w 0x20941268b82954f 0x1a944a184290552 0x1dc40b2848d089e 0x1fa41b7814d0042) (w 0x1e3440e8095154e 0x9f434946a58c3e 0x2542a286a51046 0x32e46b780d88d4b))) (q (w 0x208c1fb8a8d0a76 0xb94214844d077a 0x2a9c3f4836f0042 0x1efc0248825012a) (w 0x29dc0cd0d4a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,123615100264523036400721926),(3,995364242830393397),(8,1333122667527872517),(16,1153043564357484640),(17,125358554259597),(22,13208400238713586335751),(26,139103926198429),(28,10920940906132697063441),(30,9740205143287027277828),(34,8560320691627378655384),(36,1026937271796375576),(40,188188647669256628425568886788),(50,980563363679048020811007410236),(51,32702504242858514865814424716871119953305623085086),(52,8117553795110544859232),(53,1823983139865886726),(54,954832945695694908),(56,14020088508100792393788),(58,14020088508101597700156),(59,4612235516962535170108),(60,11678236816),(61,8633995064185690759212),(64,13577312604388730216457),(69,109960626249860),(71,88520887705732),(74,9445813955008413474900),(80,1387155418501259283),(82,2535581005433370872624847540920326),(85,8052879209406021859830113696366598),(97,810731505810702365),(99,12885598272),(105,974901),(106,85772108308508),(107,1085496718383431782),(117,85838345315541998721253396),(119,869289846644121749),(120,152464613262181271276534353499174926958598),(122,4612235519711582675004),(124,468407350152544276),(132,2341892650473401674225514170476143875736807805148778012678),(135,9298023790596242014249),(137,633898146455026638637543243872),(143,14610114065644726198278),(148,11806208974137992618001),(154,88521357631584),(155,1153054008711544985),(156,88521357598816),(157,106113677910112),(160,88521223381088),(162,88521223315552),(163,106113677893728),(165,88520954880096),(166,106113677860960),(167,106113677795424),(168,7084274890716363227233),(170,107598382910852910686158853),(171,69826572361793),(174,13134568226422339739683),(175,65969186582495076837594343561932980230),(179,141304224686133),(181,131953275011231),(182,1135006066506440733),(186,13422469160),(189,1062977070777671843),(191,9335115463521987952736),(195,14020552411300689174588),(197,628949709367726141273463496745),(198,9445818454209524400224),(200,1335398),(201,1433702),(202,11678269543),(203,140750441783449),(211,6085460711494573602668853288255500),(214,12617883811),(217,633902076238780201220271612030),(225,4612194980714644938793),(227,14698258589),(228,62871706564247692854304901),(229,11363577191111095255069),(235,139104396083393),(236,8671001142323861291148),(245,1400935),(246,131957435752551),(248,623988277804180849720545484853),(254,742796666782169733297973993489),(256,500914421643819637893888129993084955197446),(259,262470492258837264976979705860),(263,158471136067117589551607054342),(264,114852638899392178383454245),(273,122610177499233),(292,125357748953229),(305,1085497817693896828),(329,14020088508100255383581),(330,4648863258642112184326),(332,113945427931269348685422637),(335,519988511461744589402785597147636669448258),(349,107598235323386771469148165),(351,1062949029674328227),(352,11953868503918762827780),(355,15302557796),(357,981888084269580444),(361,69218567076679453313663109),(364,1085497816955330684),(365,119697676230340994650308653),(368,11678294119),(369,1638599),(370,1630311),(375,35667481097708563572564009),(376,1153061708514443366),(378,12885696576),(379,1148557008972390502),(382,1139543211641512129),(383,1153060608197271725),(385,119697676230353639034028061),(386,139100904849436),(388,1783450743219552262),(389,1783483732595408962),(390,1333127615330197512),(391,162735304744967),(392,10920940901734449225764),(393,1824016129241743426),(394,38388006967750141697073197),(397,11806425167262682415121),(398,111225344864159679268397065),(400,15705260236),(403,4204126052124160867354157215605610898428108806),(407,269896318663066720822047588356),(408,7221280614359363798183568682098724),(415,8855504625602877325376),(418,13909353995513056567337),(420,11806425149670294986797),(421,1751925545827958790),(422,5192893615759688926705598801846368),(423,1765436344710070278),(424,1841997538375368710),(425,1837526928123854914),(426,139104060407981),(427,140754468831425),(428,1139539363417989148),(433,12396644407632368042000),(434,114912724066400),(435,9445818464106740031689),(436,132505178579040),(437,519972560624373217060128007931353023217730),(438,13423345728),(439,132505178546272),(440,11678236689),(441,8855392024066247000113),(442,132505178087520),(443,941364485729419361),(447,8707908163812768448712),(448,9298190421031528144920),(451,109963243069492),(456,1153027620096647264),(457,116561118240832),(462,1711436583985127484),(475,12986944727088527310875),(476,933444572279579254040194949126),(477,15237560095721850101786),(495,262472305979671137239836409884),(498,121510733455456),(499,139103053766752),(500,121510732996704),(504,121510330736736),(505,139103053717600),(506,121510330343520),(507,139103053652064),(508,121509793472608),(509,139103053258848),(513,1139536613564973213),(514,9298154428528259072097),(515,8154442781860312612961),(516,11543420972),(517,9298154428527721807969),(518,126035128849273409461657641),(519,1085497267937943748),(521,2150175607069896720337866078683142),(522,38387305919409498479984711),(523,810717758425391156),(524,11806353092076122742801),(525,2576128492272046993798200480104454),(526,9298212976966775767068),(527,4259615216634763967252362663348849758540267526),(528,12913153249393756520478),(529,1769972933713297474),(530,140202699612256),(531,1806001730732261442),(532,140202699120736),(533,122610177523809),(534,139652943790238),(535,1157564759124344929),(540,106389051217826614904102941),(541,125347882704933),(542,122610378874976),(543,122609573568608),(544,507612242114560930430376452229),(545,1153043565163184224),(546,999920077515260000),(547,1153043565162791008),(548,9445732885816805687392),(549,1157563658807017569),(550,1153042464845856864),(553,77380587593334282597826662),(555,8377635458736473879637560861802530),(559,132506118004913),(564,16040427691),(566,1135039056016220225),(571,9298028311789867204636),(572,12953428071),(577,3800484178484217094164),(578,16040927334),(579,130857454583910),(581,38387564200851425974460461),(583,13208400238163696099398),(584,1751958535203815490),(586,109958746939495),(591,111225344823623436009480237),(597,277332120513260106701752254508),(599,132506789388390),(600,128108474212454),(601,132506789159014),(603,131957033566311),(604,128108407095399),(605,131957033336935),(608,262470491963644309505084358662),(609,140754468700317),(611,8855171310846839595061),(615,14610330273066020192322),(619,13134563722822712401961),(626,742798178566701107933872422941),(629,113945870653127117714595881),(631,14610393299268996825094),(649,9335133493865295290480),(651,9298240007368016109740),(655,517282369375238855954257225126464555556870),(658,14228324449),(659,14093884496543895527471),(660,13503521126143666995246),(661,13503584177088541573166),(662,13503584176538450182190),(663,132507192090726),(665,140203907735654),(666,132507191599206),(668,140203773485158),(669,42539920779448226967764506936326488148),(670,140203772993638),(671,1080995317913337959),(672,1144046262787883111),(673,633902075796053851399440171111),(675,684616969194315800),(677,4686036006802416975917),(682,13577312605488510410769),(689,12953493652),(690,4686036000205548462125),(692,563012079385419817),(693,954862635127046188),(697,77380144857966262831390878),(702,12617949337),(706,1878068122742439986),(711,14093884496544365551703),(712,116556219342932),(713,14295605405),(718,206715769757737),(719,14020088511400132485149),(727,1058471819668267181),(741,980563363679120083354256949308),(742,12147916861),(743,1139543212245155942),(749,141304359002208),(751,141304358903904),(753,141304358510688),(754,141304224686176),(756,141304224292960),(757,141303418986592),(758,1139532208202743836),(760,1157564759123951713),(761,1157564758318645345),(762,108203214796074094030086185),(763,106114684526745),(764,7708078258234492957876059268947974),(765,14499438098204019703812),(766,1031427680908845189),(767,140754468700341),(768,262473817026188621641226010630),(769,980563363679120080605477879868),(770,14610114065644726231046),(771,140753663172765),(772,3481897),(773,1153054008711422112),(774,3547421),(776,3252489),(777,2760969),(778,1153060608600219868),(779,3350797),(780,2361466993502127783942),(781,1072094459851175063384188231686),(782,3481969),(783,1153038064987512916),(784,3547437),(785,959366238043406493),(786,1703885825068828578298268649308164),(787,3252501),(788,3350805),(789,3416349),(790,9740479889253112872969),(794,1026906480504512540),(796,1896072620949184548),(797,37782916828106973583417380),(798,3547433),(799,3219755),(800,3416365),(802,3481901),(803,436890949927436297),(804,106114751766686),(805,6491133682618564365657779818700806),(806,3350833),(808,3416373),(809,77380144844453266335596646),(811,140750441849005),(812,9298154428528259072029),(813,13909353993863789150249),(814,1139539363216335005),(815,314473947251642101741538902022),(816,76473450452709699896279142),(817,4237560836368202573108849644834255883902959620),(818,140754602655900),(823,1736892),(824,517282369375147248391350043935178219560966),(825,11806353092076257058845),(826,2271899778577406276412820123099173),(827,3252549),(828,72845824258971043720675468),(829,131403519107230),(830,277332120402588647808542720046),(831,51177326524515450954035860108170362886),(832,14228717593),(833,2576128490155725788161253572739078),(834,63140905975317195086882768413532725276),(839,83570467872792),(840,1387141674135920659),(841,9335007367779645653076),(842,454917992216961065),(843,117110136479877),(845,8634107671771312660633),(846,262470491963644302907209203716),(848,1031441426146426982),(849,1080989263283986472),(850,5192861423272931459959300582801492),(851,3514721),(852,1715907196182986784),(853,14647012061241271173124),(854,4612194980716792324132),(855,3449189),(856,38388006922709194668089380),(858,3383655),(859,7822284248207340503081),(861,21104029996759812081859804496444760070),(864,11363757361484469215273),(867,284382461052198403030109918043344383372759641318981676),(870,14698422429),(871,72845197015620544632070284),(872,8377618127575591820382593001758726),(873,1638552),(874,990909029768437893),(877,77380661380295731948421222),(878,1062975419631042662),(882,17046683745),(883,1703885830812074789711195846787076),(885,1139536613565079654),(886,513166913346762057985610665153125541027846),(890,3383679),(891,11363433064927097757716),(892,309520677302442764093006250013),(893,1053963823135424608),(902,9445872497398072647721),(903,2072757),(906,2535593388460319819828003992731673),(908,10268835942),(919,1153027619291340896),(920,10920981455572109205545),(923,140203907358877),(925,1148550411500175462),(935,16040943828),(936,1053962173263609884),(939,8892384613399527071949),(941,140204713058406),(950,9445872502353728020576),(951,1031445275242733716),(954,38388006990264841097674797),(956,140754603090022),(964,59243416382305122873606277),(965,1135006066506440744),(968,15497138588087734829116),(970,1139543212245418086),(977,1445712661769125924),(978,1135006073687121981),(981,9335110974768183681225),(983,1085497267937640550),(989,11806425149670160670752),(990,1053959424484540444),(993,1085473624679514197),(995,1085493416425791590),(1000,140754602852540),(1001,1896077572308312105),(1004,125906229436569),(1006,140203907358822),(1010,1144042963045286014),(1011,107598567396306946577735716),(1014,9445723872019474489440),(1016,132506923147366),(1020,125351372701737),(1021,983017480915942727563134345222),(1022,206725232009241),(1023,140754468642973),(1024,72846340857886445178503264),(1025,309521885896220999688992956457),(1026,88520954527840),(1027,120960573808661),(1028,1081446),(1029,933473288400054951567937675300),(1030,110511187370086),(1031,66498779261078098664464517),(1032,206725232705640),(1033,633898146455026634789252546656),(1034,206725232705577),(1035,9335047913924146331676),(1037,1032479775680835256241600561188),(1039,140754603040870),(1043,77380144776882227078021216),(1045,17046683733),(1048,17047388286),(1049,1153060607123488864),(1050,974951),(1051,8449568162991060492384),(1052,1062975420436652196),(1053,1139539363417915488),(1054,77380587593330982720700518),(1058,1031441426146566246),(1059,132506990714982),(1060,1153061708447055975),(1064,7951615722656582002306281183248400),(1065,119859720872106),(1066,106113677860966),(1067,1245281),(1068,125906229338214),(1069,1153060607123431520),(1070,1638497),(1071,1148557007496061024),(1072,13221798042),(1073,3088693),(1074,309521885785355860172880551948),(1075,3121529),(1076,51176981730981642758366302125848461318),(1077,4612235522460361752636),(1078,139100368904345),(1079,3449141),(1080,309517654655852345188011122724),(1081,1153060608667033781),(1082,71334482607099954548801669),(1083,5192893615759910265118132232044640),(1084,15301640277),(1085,3547457),(1086,3481957),(1087,1053959424484835392),(1088,762647535842285814455130685465),(1089,257511175429753319072771342344),(1090,1697892797673504800),(1091,4353900011494989856800),(1092,3416445),(1093,72846340952424648924471357),(1094,309521885896220978797466722345),(1095,9335137999113652961332),(1096,11363649245956354228265),(1097,596751179088114605386317332521),(1098,119857371897885),(1099,72846488539933673256247398),(1100,881506399428733672723598188589),(1101,14228324376),(1102,9371999943920060702846),(1103,11363464594523139973161),(1104,66800715568068329194348677),(1105,1085496718383685734),(1106,1711498158918287420),(1107,3547445),(1108,9371999943919054069886),(1109,9372081002112122069045),(1110,792728652911124544),(1111,1139540462392541341),(1112,14227767321),(1113,15369412773),(1114,96718234826097956214775833),(1115,1153054008711544928),(1116,3449209),(1117,1351829),(1118,131951596798049),(1119,139102516584601),(1120,15369470133),(1121,15369412756),(1122,125908377051289),(1123,139101174407316),(1124,1139527816666587289),(1125,16980025508),(1126,16980418741),(1127,15369412781),(1128,59380540940324),(1129,14056927951404959334448),(1130,1062975420436349077),(1131,486445391383273517),(1132,4300259587534496576404146136391721),(1133,12617949349),(1134,1540277),(1135,9298154421375527026716),(1136,125906699329684),(1137,8412440461270913384512),(1138,1139516821214535776),(1139,66498742345063705697525844),(1140,4686036009554417606718),(1141,25233776741),(1142,1135012669683114037),(1143,1153060608197230765),(1144,1333127618887000105),(1145,139101174407332),(1146,3416421),(1147,1044961021390069893),(1148,1044961021927170212),(1149,1474679),(1150,309519165960714326864380264496),(1151,4353900011494855540768),(1152,14020097521898190503981),(1153,23958831208),(1154,16107044889),(1155,17181450428),(1156,959355791810437265),(1157,19647258416743740181053460),(1158,139100369035427),(1159,974888),(1160,846776247359135892),(1161,1053962173867958469),(1162,62125964107817),(1163,8117414164280642871449),(1164,1139536611417235589),(1165,14227873876),(1166,531481387657101348),(1167,524924964405674022974077181981),(1168,14020097521897922011165),(1169,106114483224729),(1170,111225861386506744732852297),(1171,1062977070777934025),(1172,12617900205),(1173,12617769117),(1174,11611119760),(1175,1711436584052031539),(1176,126941380519149862096740397),(1177,881506399428733672723933732909),(1178,1153060609002283092),(1179,1711437685778645052),(1180,140203706245308),(1181,4685981958111746170921),(1182,10469957660),(1183,25233973352),(1184,1139541012483276900),(1185,132504104607902),(1186,140754468700353),(1187,10469679132),(1188,25234210844),(1189,10469777436),(1190,15975348771333997961257),(1191,572019281861386281),(1192,1085496718383685828),(1193,17114833089),(1194,140754468479085),(1195,1139516820744773728),(1196,1153060609002873052),(1197,140754603090155),(1198,1080973872201539612),(1199,1153060607593291957),(1200,15369347237),(1201,4612235516962467708969),(1202,12953493668),(1203,11363649242107526488084),(1204,1026904281481256984),(1205,11363757328498919055396),(1206,14631010459),(1207,940942028867007175288410308644),(1208,15237582624166152822878),(1209,1139539909952176268),(1210,1950120767836758057),(1211,1044961021121560709),(1212,71334187369106840803901597),(1213,139103926198368),(1214,1031441424267378837),(1215,517282369415833396300641252732358625533958),(1216,596756317760708723308631695421),(1217,71334187369105191335133341),(1218,117110135390236),(1219,117110606307481),(1220,14020088513050473963580),(1221,106115020202148),(1222,105559626424384),(1223,65969186582499912540895320075426480134),(1224,139102986403949),(1225,89464680070535919931039752),(1226,99517413490836),(1227,1135012670756855861),(1228,742783066366712582817779580940),(1229,9371900821838244323349),(1230,9372080991117005791285),(1231,1153060609002799309),(1232,1139536063003795628),(1233,3088753),(1234,9408979020803512574109),(1235,1139543212245229621),(1236,2576158204947540066547380898734086),(1237,63140905975318705358628001118479949830),(1238,1062975420436652134),(1239,206716105793577),(1240,111225344855152483302449200),(1241,1697925786243924028),(1242,1080989263283986477),(1243,12953297050),(1244,16980025497),(1245,103366241001621),(1246,103915995856924),(1247,1139536612960870563),(1248,1245269),(1249,206716709773398),(1250,1044956623343788230),(1251,109958746939432),(1252,12080390196),(1253,1638485),(1254,16107044949),(1255,1139543212245393589),(1256,77380144830936419401334960),(1257,572025879401398364),(1258,14832853180),(1259,125355868725285),(1260,869289846644121754),(1261,130307497607341),(1262,1711437685778513980),(1263,132503030833310),(1264,314474553079782138634568048681),(1265,14020912673430744506413),(1266,129205234024604),(1267,14020088508101597437981),(1268,76473450488750592482312220),(1269,15772123309),(1270,15772000413),(1271,139648178307157),(1272,109964048375872),(1273,206716709773353),(1274,15496341444356620484656),(1275,8707709976289488437405),(1276,959370086871048356),(1277,14020088505352013127709),(1278,14228324436),(1279,1139543212244648032),(1280,13503584177088541573183),(1281,1085497267937132581),(1282,16912449621),(1283,14228652096),(1284,131956697014313),(1285,4259943249667425820696730748161635562192969734),(1286,983017480915942727563469815814),(1287,4685981958658280759337),(1288,13208400242012188368997),(1289,1612358493171146853),(1290,1148550409084076192),(1291,25233858663),(1292,8043735291420029780052),(1293,11806425149670160572433),(1294,140203907358908),(1295,1153060608398893261),(1296,524940983004865853530451583017),(1297,8892398122548403535956),(1298,77077655081078384784834644),(1299,111225344855152482161369129),(1300,2292174757820739162940200003551238),(1301,103366241132707),(1302,140754468831389),(1303,1139541012483276844),(1304,1153060607593250925),(1305,9445818449810671960092),(1306,1062975420973621412),(1307,14093884496544566927422),(1308,132504104607897),(1309,12080291892),(1310,1053962173263806516),(1311,9335119980317432512564),(1312,1711489362959507516),(1313,13134568225872584024105),(1314,1153027619291373664),(1315,139103590645933),(1316,1053962173263904832),(1317,1153060607593193629),(1318,111230621285991657998450736),(1319,140750441783453),(1320,1139539913710731452),(1321,1153060608667132000),(1322,132506520756425),(1323,14093884496544566927454),(1324,1153060605781188768),(1325,125907034874009),(1326,128657491853352),(1327,1153060609002922177),(1328,563006585048506404),(1329,266418961505873197272572776792110089450380738525593606),(1330,1139536614571647149),(1331,563006585048571949),(1332,4686036001307274682413),(1333,72846488526425073732788249),(1334,911213333594110427042786172969),(1335,9335137999113988767828),(1336,106114550341728),(1337,99516809379901),(1338,10920940906132227260441),(1339,626464158842108411139412754476),(1340,1333156206390673449),(1341,13872906412112225140777),(1342,864785694038827049),(1343,9335119974267567374380),(1344,1153027620096704561),(1345,1080992568060772464),(1346,1139541013222342768),(1347,37783285762968656699195421),(1348,9335119974268373172288),(1349,9445602263833077096544),(1350,1053962173800874068),(1351,1135035763589218428),(1352,29017319088586640263872516),(1353,8449514104402369257605),(1354,89464348029139843910148101),(1355,4686036009554082070588),(1356,96720411758074186109788185),(1357,140754602418272),(1358,4353900031286400360489),(1359,38387564191841479215652905),(1360,125906229436548),(1361,14020088513050473889869),(1362,15532721522146049073188),(1363,14227767369),(1364,869298635421351964),(1365,9482653343878499565664),(1367,11806488200064943906857),(1370,16107044961),(1372,933445177628094913627862581308),(1373,10920972448372451778596),(1374,7822122117520706740308),(1375,37782658398018768581427229),(1376,983017480915942727563469889542),(1377,14094388902452215595102),(1378,633898146676459638310772990149),(1379,846776246015983644),(1380,12148121765),(1381,1153060607592071196),(1382,10920940921527000735785),(1383,12148121757),(1386,309521886228275893918706802729),(1387,106115020071060),(1388,107599010100150317097525289),(1389,125906229502109),(1391,309521886228302930912586891324),(1392,106115020202024),(1394,125906229338245),(1395,314474553079809162984064254000),(1397,37782916774043986845630496),(1402,8707732500884695064733),(1403,14631313578),(1404,309519165702405851792168845344),(1405,15704883371),(1407,72846488485888830138253452),(1408,62871559102898838361587865),(1409,119859720831134),(1410,1153060609002873020),(1411,139652943790241),(1413,1153060607526346940),(1414,111225344864159682825420845),(1415,111225344864155832655675433),(1416,626466878925315149982148763668),(1417,1031444174590025892),(1418,810733699196231725),(1419,125908377182370),(1420,89464347812967062064930824),(1421,76473007658788283340341334),(1422,103366240927781),(1423,11806479192865823391789),(1425,810742501396193341),(1426,1607853793696514108),(1427,125906229502100),(1428,15237582629114894729310),(1429,1711436585461702716),(1430,13577312601638340780073),(1432,1139536614101909668),(1434,10920981453922841788457),(1437,1711436585126092892),(1438,881506399244266231986502672420),(1439,990898032773275805),(1440,13134635782615975370820),(1443,1711436583984922653),(1444,1711436584387829820),(1446,990909029164490905),(1448,10920940892388331888657),(1449,11806353092076122800153),(1450,1711436585058664493),(1451,25233776681),(1453,14295670941),(1454,140203907727553),(1457,107598382910851808959569961),(1459,752701397534941437366261555216),(1461,881506399096678750456002289700),(1465,108203214755541699262816303),(1469,114859316620739711664037924),(1470,572025879401398332),(1471,207996898847158477818741964804),(1472,130304745758765),(1475,1711436585059000380),(1476,11363649242107258019859),(1477,125906699329699),(1478,11806425149670295044137),(1479,96718677764131257546350633),(1480,13221798050),(1481,14020097521897922068509),(1482,1135012663307706397),(1483,954846687443263509),(1484,27918131241),(1485,1269912),(1486,117111142907997),(1487,314474553079800153585719148592),(1488,140754603090095),(1491,14227406873),(1492,14020097521898190544941),(1493,16980025498),(1494,12147990681),(1495,14020097521898995851309),(1496,127558718357613),(1497,1392792),(1498,1058473471150235812),(1499,14093884498194169970782),(1500,734173061125079064),(1503,109963243167796),(1504,9335106465120168443968),(1505,16980123800),(1506,69825498701864),(1507,1153060608600219836),(1509,13422567464),(1510,117108861280405),(1511,1144042962843959422),(1512,703182888937228214509074882586),(1514,1153060608599924909),(1516,1950115816477630500),(1517,69218825407645030770286653),(1519,66498779238551853317988485),(1520,1053962173263740972),(1521,11611119748),(1522,8080633274370043838604),(1523,9445872493004858826836),(1526,37783433332437438158970921),(1527,117110136414357),(1528,1540199),(1529,119988322805682997972582406),(1531,14610253696477514235920),(1532,131945757810733),(1533,14020088501504527933500),(1536,15906726076),(1537,14698381469),(1539,1085496718383685796),(1540,14093884496544902397999),(1541,327705),(1544,1139531666635063469),(1545,21103786607843360405955800021114101766),(1546,1139536614571483293),(1547,117104230047765),(1548,76473192162263870943240276),(1549,11806208965891655467037),(1550,15385147558008749203476),(1551,1711436585864364092),(1552,140754468577468),(1553,1319064),(1554,107599010140684363212816420),(1557,9335083946572275876028),(1558,109964048474176),(1560,11611168925),(1561,1080962870977921073),(1563,4686036004056255176757),(1564,1697914237344882724),(1566,125358553505876),(1567,8154415749262129758261),(1568,8892362084954620371142),(1570,1139543212245459108),(1571,13909353998815282921520),(1572,4685981961960507113520),(1573,125356406022196),(1574,131956697071721),(1576,117110941851805),(1577,1139539363417915549),(1578,117110136389781),(1579,14020088511401206521916),(1580,8117288054694446530700),(1581,15495828037297970651196),(1582,1711436585059000412),(1583,117110136479901),(1584,131954817966121),(1585,990909029500035205),(1586,14020097521898660306997),(1587,959354691828981893),(1589,9372085528807870210174),(1590,990909029499961477),(1591,16912449655),(1593,77380144857966264442298513),(1594,1026926279699988517),(1595,6936691930377474965644),(1596,940942028866989159237881798692),(1597,1736801),(1598,1053968221517553861),(1599,17046683673),(1600,116560312934452),(1601,7379400247656378327068),(1602,990909029500076180),(1603,14228054100),(1604,125357748199465),(1606,16979828890),(1607,76776124651994073097543806),(1610,1053963823134769180),(1612,139103926198485),(1613,1148557009375428796),(1615,1139539913710534820),(1616,9298113881829370470453),(1620,9335043410325660368940),(1621,16979959965),(1622,15705219276),(1623,7464758664006427647793953608433680),(1624,111225344864155832655814697),(1625,309521886228302930912586727472),(1627,1736859),(1628,905319193217540233),(1630,11678195856),(1631,720660062952104069),(1633,14021218918205875879996),(1634,89070979195029),(1635,990887036314656916),(1636,11806353092075116109853),(1637,1031445275242340485),(1638,1085495068914786505),(1639,140754468831405),(1641,4353900008745606610964),(1642,905311496300560529),(1643,106114550341785),(1644,1062975419295572101),(1645,1062975420436422789),(1646,117108861247637),(1648,11806208974137992650769),(1650,4612194980714644938788),(1651,206716105793637),(1652,72846230087339015056490629),(1653,206715770150965),(1654,72846340952473034549690432),(1655,990909029500002437),(1656,10920940921526195396616),(1657,11806208970289970487328),(1658,13134644787066249257001),(1659,9335106465116342353948),(1661,1085497267938042057),(1662,25569321001),(1663,794664),(1664,11363487112520941248532),(1667,12885426201),(1668,1144018221348667436),(1669,107598235323370277922316329),(1670,140754468774061),(1671,9335137999113988702248),(1673,13134550210374026240036),(1674,11806479192865823367209),(1675,11806208975237772812317),(1676,1139541013557977301),(1677,6004246906456364983595829548941321),(1679,139103590260893),(1682,103366241132697),(1683,11806353092075317469213),(1684,206716105695273),(1685,9335106469518751998149),(1686,11806479210458210877469),(1687,990909027084157076),(1688,1139527814182436892),(1689,11363487112521276825641),(1690,1139543212782469324),(1692,117110606307501),(1693,139104396091610),(1694,14295728309),(1699,1139531665762648237),(1700,1139531664621666475),(1701,14647093138680357363716),(1705,954825249047191601),(1706,10920801280799883427865),(1707,9335119974268372779052),(1708,1139541012148486317),(1709,12617949347),(1710,15705014444),(1711,15906341036),(1712,1603406818917769252),(1713,702597279286403100),(1714,14020088508101261893661),(1715,7859128222050779627544),(1716,1031427680908845205),(1717,257522055946651336867326459912),(1718,8412706206640988389517),(1720,1135006622973657132),(1721,49186790657690541945617042262533996548),(1722,696360),(1723,13134568225872583958569),(1727,17046896766),(1728,13208400242012188368963),(1729,815235648146702364),(1730,8412580088255745622053),(1731,140754468831413),(1732,111225344864159682825560109),(1733,17047478433),(1735,1080963427445112876),(1736,11806353092075653038109),(1737,864795044451188764),(1739,13134969048988400787492),(1741,8855301943827430203536),(1742,8052879221495280078494403580338182),(1743,9298212967625222496380),(1746,990887036516016276),(1749,8744788135112649056320),(1751,4686036004056255012893),(1753,111225787599528249327460393),(1755,1711436585126076507),(1756,13909408032111985074196),(1757,8855504633850288898220),(1758,237708971094869580593655521284),(1759,13135149190224514818089),(1760,1148557009375559900),(1761,1044961022262485156),(1762,8744788135111843749940),(1763,140754468479152),(1764,9335119975919049900076),(1765,128658230124741),(1766,96718234970215894344867865),(1767,129757943210165),(1768,176479536029737),(1769,206716105793621),(1771,1135024216971124789),(1772,1085497817693855868),(1778,96718234970215893875105821),(1779,139652943790225),(1780,117110606307493),(1781,77380587593322185016901684),(1784,103915995889692),(1785,103907338846236),(1788,140754468831293),(1789,14295670957),(1790,8892362084954620371125),(1791,139104060407989),(1792,62870636657588969543925896),(1793,129757741613205),(1794,139101174341785),(1796,109961364021272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbc3578cf50ee1 0x14ec12b84e90b62 0x187c3c6844d0792 0x2a9c3f4836f103a) (w 0x14ee35287bf012a 0x2afc41182710d25 0x46c0a087530ee2 0x1e3435287bf0a76)) (q (w 0x2542a2881d0c3e 0x149229dc9fd1236 0x1d6c41246a5819a 0x25414b86a51126) (w 0x1a4a556c8230a76 0x1efc13e85250a8a 0x33404a8823155a 0x1de44124aad8ee2))) (q (q (w 0x14ec3ad80949563 0x9f409b4ab39046 0x2acc41280490f7e 0x2ab43998823012a) (w 0x2ace1328136955b 0x209455bc5870ee9 0x87c0a4824d142a 0x187c3c68719026e)) (q (w 0x2ab429d8095103a 0x14ee1308a32812b 0x2564fe8c3d0129 0x1e423bacc3d0ee9) (w 0x5940fd840d0c72 0x95c40e84e90ee2 0x1e3455680950f7e 0x66a04acc3d0c3e)))) (q (q (q (w 0x5940fd840d0c6e 0x1bb4449463984ae 0x26043bc88250ffa 0x1e3438887d5052e) (w 0x373a3c8c0950c3e 0x25425785ab099a 0x1b6444488250b2e 0x1e3429d87710ffa)) (q (w 0x1dc43c887bf0c3e 0x12bc562846e8a77 0x14ea39dc5330e76 0x1a94449453b8ef2) (w 0x273c41e873b104a 0x1dc429d882309fe 0x1094178453b812a 0x1ccc52d809485e3))) (q (q (w 0x2604376453b8a76 0x1efc38887d514f6 0x173c4118ab11126 0x1dc429d861f0f1a) (w 0x14ee04a88b3012a 0x95c2cb89630ee1 0x1e3426684ff1046 0x1efc29d80950c3e)) (q (w 0x19c446c87528ddb 0x1dc412b87110faa 0x1bd443d88890a4e 0x13b436b86e30db2) (w 0x14ec2c68a97127e 0x1efc30f878d04ae 0x1bb46c388230b2e 0x1cee24d87708ddb))))) (q (q (q (q (w 0x250a376c53b0dda 0x99415482a70222 0x15b2376c6ed0f23 0x14ea19bc46f066e) (w 0x174429b817b032a 0x5ee04a86ed104a 0x5ec25a839f0fd1 0x10920bdc819012a)) (q (w 0x16c42e9826f157a 0x165436c88890fa2 0x14ec2c886ed104a 0x1e3412b8a23099a) (w 0x5ec27f88230c3e 0x1cec3c887bf012a 0x35a456b417b8a76 0x26ba29dc27b032b))) (q (q (w 0x14b22c8c8190b16 0x1a1c361836300c6 0xa4c49b84910626 0x1b644448b471656) (w 0x1f546d985510b22 0x98425481ff05ce 0x222445c8cc28923 0x98424886c90d96)) (q (w 0x12a448d861f0f1a 0x361a248c17b1042 0x17fc1f38a8d09f2 0x208c375891b0d0f) (w 0x124604a87530922 0x208a343c6870129 0x124426684e31b0e 0x5ec410861f0f1a)))) (q (q (q (w 0xfdc34344918ee2 0x1fa22ffc91b0bfe 0x12462488687954e 0x1bb607185ed1495) (w 0x1cee248827b0fa1 0x1efc3b88c870e29 0x1f545d687330e76 0x208430f878d01c6)) (q (w 0x1244376882302f6 0x51403c47159236 0x1f4625487708e77 0x22245d7853b0f7d) (w 0x208c3b885910db2 0x25448d84910dda 0x187c3c6817b1042 0x14ee45c893e8923))) (q (q (w 0x124638a84911049 0x21222c8c2650551 0x9845cf882504ca 0x124c2c881470ea6) (w 0x20840ff84e30922 0x1bb630f878d02f6 0x1bb404a8a5b0a49 0xf045d546ed8ee2)) (q (w 0x30842dc84f9151a 0x1bb4411827d12be 0xc9c58f4095812a 0xf062ca86e310f6) (w 0x1efc1b985ff1046 0x12442498589012a 0x187c3c6817b1042 0x68a04ac7110faa)))))) (q (q (q (q (q (w 0x1562018c20b0062 0x187443e846b1522 0x124665081c282f7 0x114a2ffc3cb0981) (w 0xf9c3308bcf06de 0x25642578a1f07e6 0x19861f985b68c3f 0x126c252861f1085)) (q (w 0x57e050815e8c3f 0x6600c8017046d 0x16c2376c11b11fd 0x17cc1f9471589d2) (w 0x299246ccd0d148e 0x12943bf498198d6 0x13a44e7c25f0c76 0x5a43bf4a1582de))) (q (q (w 0x27c07c49cf939e 0x22245a380f10452 0x288e22e85950db2 0x1b6445388890bf1) (w 0x20543bf4a338dc6 0x288c3f1871f1466 0x1c7c26d84d509ce 0x285412f80d30fc6)) (q (w 0xcb43008b7e942b 0x118c2d889fb013e 0x166c47a888901f2 0x1b642c0857f0b32) (w 0x97c069859510d6 0x273e50a89ce8c03 0x22624fdc1670be5 0xfbc6474899893a)))) (q (q (q (w 0x50422644c38986 0x13d42db4a1586de 0x130c27a8a2c9447 0x31fc43687408987) (w 0x130e26181670f6a 0x16e2516c16f0c75 0xfb45e741b38366 0x22840044a4b87fe)) (q (w 0x99c57a48a19862 0x3744508bce94f7 0x22a41d283f89143 0x71407d8cc50e82) (w 0x99c53d89f7048e 0x276452588251862 0xd0c3f240fb9142 0xe9441240fb81f6))) (q (q (w 0x51c3a08009101e 0x30c41338da5027e 0xcec70047e581f6 0x110400d81db0356) (w 0x40406d8009004a 0x3bc44e8c3100be 0x99c07d8b3f0fca 0x362077c26713d6)) (q (w 0x97c5bd40fb99ae 0x2674077876083b7 0xb5a220c5a104be 0x13a451642d786d2) (w 0x203e4d388d88fcb 0x1cba442c8851291 0x13d464c472f8bd6 0x22861328d92913b))))) (q (q (q (q (w 0x2f32087c10f0e91 0x1e5a454c7211772 0x15b24cec75d167e 0x233c02449a786de) (w 0x11324ecc0cd130e 0x258447c49f786de 0x174a516c489189a 0x24c6cd4a4b884a)) (q (w 0x143c43a898312f2 0xa45f281d90642 0x76613982d500b2 0x2a0a43ac3791041) (w 0xb6a4c1c3f707ce 0x1b64453888902be 0x2664302415f8dc6 0x58c6808ac101ce))) (q (q (w 0x1dec5fc8d1719e6 0x229c43d87df0e36 0x1bcc12980e78c42 0xb6c516879685b7) (w 0x34c37788b90b2a 0xb6e3ae89cd1042 0x20fc62683b90b29 0x1dec06987df0e36)) (q (w 0x28b64b086a09333 0x5e40ed8cdd1739 0x11d44e6882102b2 0x229c5608303099a) (w 0xb245168b570dc6 0x1f7c38d877b1332 0x1d744e6882104a6 0x2022516c79705b6)))) (q (q (q (w 0x13342d883c919de 0x16545ab848908de 0x39c4cc86e30592 0x1d7416d8a2d0ef6) (w 0x2734410825301a6 0x31344818d0a85b7 0xad441f80d30ef6 0xfd40598b4d0ede)) (q (w 0x2734410825305b6 0x52c09c807885b7 0x1fcc1cf882c8297 0x241439e42db85b6) (w 0xb6e55a82db1207 0x32a24ccc3ab0fe5 0x1e5c13a89eb0a26 0x273441082db1096))) (q (q (w 0x28b66a38d588a27 0x165243ac9cd10e9 0xfcc069880b189a 0x208416d884b156a) (w 0x144c0b7824f139a 0x133443a8941150a 0x212c13b88af10eb 0x29ee4e6882105b6)) (q (w 0xd942268b070885 0x21d44254a85862e 0x93c07342db85b6 0x12244938c4c81cf) (w 0x1fcc07386e30b2a 0x1d7428980d3073e 0x273441082db14f6 0x53406c40e7905a))))))) (q (q (q (q (q (q (w 0x134c32f841e85b7 0x23fc2a88329010e 0x80c14782910aae 0x1bd429085890692) (w 0x1874371887b0dae 0x2062043c93f0dbe 0x279c417441f80da 0x1e9c03687b489a7)) (q (w 0x197e2f28b048a27 0x1fda43ac1591b2d 0x12b424d8843108a 0x18f418849e7894a) (w 0x56468488150dc6 0x29ee1f98d2e8623 0x261c11f89e70621 0x1dfc41588250172))) (q (q (w 0x10941f384488623 0x17ac53882ac9057 0x2a464f9881493cf 0x129424d88450f25) (w 0x163e2c7878e954f 0x1e4a556c5df0ef1 0x2abc0844ab1894a 0x622084c9dd1356)) (q (w 0x18440a9819f0c5a 0x61c4b784e70616 0x18f40ac87850f26 0x1b8c43d8ce111ea) (w 0x165436c8889168e 0x1e646f987d90ec6 0x1d8c2c58aa7117e 0x261c11f878f049a)))) (q (q (q (w 0xb9c3c080cd0172 0x1f661728c408c5b 0x1e3a4b7c36f1bf9 0x1e3431687250742) (w 0x16e2316c7830812 0x26ae2ec8c9b1b92 0x1e3a553c3fd17c1 0x18b455ec787073e)) (q (w 0x8a400c832e8c5b 0x8c45b58b3d044e 0x265c27c88ae865f 0x77c14d4ac5849a) (w 0x177c36d41df83c6 0x14ae0ef852a8db7 0x18f4568ca7d1669 0x34c25285950dc6))) (q (q (w 0x24d2569c7630c5a 0x265c591893582ce 0xebc1974add8456 0xea4569879715ba) (w 0x1b6447a81690e0a 0x12942ca86e3114e 0x18b43b1878301a6 0xde425e8aa695a7)) (q (w 0x1e64278879b1b82 0x189435c83b90c96 0x133411382290d56 0x8c411b8019056e) (w 0x1e3456e8d0b167a 0x21ec0b487850e0a 0x1b8c45386d911ea 0x1e0c06984a50b2a))))) (q (q (q (q (w 0x18b43b183a70f2e 0x14c401a42b795a6 0x59c51785d10b7a 0x18b412689971806) (w 0xe0c11b44f18f2e 0x1d143cd84f11a16 0x11641be81cb0092 0x229c36c88f502d2)) (q (w 0x34c25285950dc6 0x2b4c31687630f06 0x13c456e832e89e3 0x5a43828797056e) (w 0x1b8c45386d911ea 0x1e0c06984a50b2a 0x18f4568862d0ec6 0x34c25285950dc6))) (q (q (w 0x155a15bc7630c5a 0x1b7c30e81e305e6 0x1fc0838705052a 0x12a443d8b8d0f76) (w 0x34c4d786e314fa 0xbce31687630f06 0x17ec05088390f19 0xbcc3c3803d0c1e)) (q (w 0x229c15b87930f0a 0x66c0ad81590022 0x78c2a884cd0c7a 0x1fc0838705052a) (w 0x1b8c43d8b8d0f76 0x1b7c30e8a7d0952 0x1e0c0698763135e 0x17ec42842f38c5a)))) (q (q (q (w 0xbcc3488dcd0076 0x78c0cd801102b6 0x12a43c28705052a 0x187431e88a714fa) (w 0x1fc5c681070dbe 0x26bc371887b0f76 0x1d8c316878301a6 0x14842e184568023)) (q (w 0xc65889b1097e 0x4bc35580ad007a 0x2834317800f019e 0xd2c03586110c4e) (w 0x186c0ab8aaf09de 0x1e14382807f0022 0x1b5c53e84a9056e 0x41c36f861d114e))) (q (q (w 0x1b8c43d8b8d0f76 0x18b40698763135e 0x29f425481a10f06 0x1d8c4d786e30c7a) (w 0x1ea001c62d01a6 0x1e0c5918403158a 0x19bc4cb824d0456 0xc12682b70f26)) (q (w 0x7ac5d940038c5a 0x1ee3ab8be08023 0x12d4164895106f2 0xadc3c98abd00ff) (w 0x1e1a001c0030f2e 0x10243c6407f80fe 0x9ac4d540038006 0x1e320adc0030a8a)))))) (q (q (q (q (q (w 0xee43b142b786f2 0x1e1438287370e8a 0x12342ca815b0f32 0x256a0adc00301a6) (w 0x56c3ee42f38bc2 0x33ec55e415b8006 0x56c3c985010697 0xadc00182f317c2)) (q (w 0x12a43b1415b8f1a 0x2b04595830a856f 0x3082179c25f168e 0x357222bc5dd04d6) (w 0x1d8c179874504d2 0xc8c18c87850e0a 0x1b6444486e3114e 0x34c3cb82b70b2a))) (q (q (w 0xc22b879902b6 0x178c08c842a88af 0x2bdc26485d10bae 0xbca18fc003063e) (w 0x1d1412f82f38526 0x2f8445388890d9a 0x167418f86e30db2 0x1c143b189530f32)) (q (w 0x56c3cb80030f0a 0x4544f2415b88ae 0x9141fe83eb17c2 0x352408ac00304d6) (w 0xc7e001826b0486 0xad411a809b071d 0x119423583eb8b06 0xa0c20088af099a)))) (q (q (q (w 0x1b6447a89d7063e 0xc3c9849d127e 0xc7e3c6815b0f36 0xa0c200837914ed) (w 0x2bea22bc4590006 0x9ac121811514a2 0x20ca08ac00308ae 0x17a44a244578bd2)) (q (w 0x45418f44bf87e6 0x27cc3b141158f1a 0x24dc1268d5e863f 0xec39244c9899a) (w 0x12c40cf82db0f0e 0x11bc0ac8025003a 0xb541cd84c908ea 0xc0c887630012))) (q (q (w 0xb8216ac79b0f1e 0xb2423a81eb10a6 0xde43c782df0f0e 0xb5429084c90902) (w 0x1b8c31e86d70d6a 0x1e6c18f86d91112 0xade15b80d30006 0x153c0ee8089041d)) (q (w 0x1e32044ca0b0aa2 0x229c08a8799056e 0x56c3cd831f0dc6 0x295c086808883bb) (w 0x2d8a044c8e90a42 0x1d8c4eb87e707d6 0x127426d89d30792 0x4543cc81dd0f26))))) (q (q (q (q (w 0x1b8c36c88a711ea 0x56c3cd878d063e 0x17ac09b8724822b 0x8d43628db7000a) (w 0x160c22885290cfa 0x57468984651576 0x1e14382879313ae 0x163b187970006)) (q (w 0x1ee25788a300f5 0x11441d9858f07bd 0x1468984650b8a 0x1e1403d879313ae) (w 0x97c12687970f1a 0x18f445386d70dea 0x34c54b88f50dc6 0x24fc36c88890b52))) (q (q (w 0x160ad879b0b2e 0x34c54b824d17e1 0x97c3a28c03000a 0x4540698a97049a) (w 0x1d8a002c15b0f36 0x12b403f407b894a 0x1e4c3cb807f8ec6 0x4543c6800500f6)) (q (w 0x165403f8ab0800b 0x13341a5407b8ec6 0xfd44fb407f8f2e 0x1c920adc5eb028e) (w 0x291409b81ef1aaa 0xeac00182690bd6 0x56c1cd878e82bb 0xee43a2815d0f0e)))) (q (q (q (w 0x18f403f879313ae 0x1c143b1807b0dc6 0xc069878d0f0a 0x1600281150f2e) (w 0x1ee0b38dc70005 0x32439283ad097d 0x1e5c001807b1286 0x1e3408a80050f32)) (q (w 0x1ee1358136800b 0xa03fc8b312c9 0x456002878112ca 0x143c08bef0f19) (w 0x143c081150ac6 0x28e439740038006 0x4460888078800b 0x22da001c4090005))) (q (q (w 0x12b453a41158bd6 0x776132890682bb 0x83e2cc859b0615 0x256215bc5330bad) (w 0xea402442d582ce 0xc7e05c838e85c3 0x13021a5cd1b0619 0x23d45a043eb823a)) (q (w 0x136c24e86d910d6 0x116c2c2440999ce 0x1b8c36c88a70462 0x11462cb893f152e) (w 0x3ea111c3c50445 0x115a021c0b90086 0x5bc23540fb84fa 0x116e2008c2a878b)))))))) (q (q (q (q (q (q (q (w 0x3062240cc510f69 0x13262dd8403178e 0x1dc40ca84a91441 0x1efc2ee88250506) (w 0x18f44788770832b 0x20942c38ce70dc6 0x1efc0ca881d0bba 0x13c64ba86e2832b)) (q (w 0x153e40e894f0005 0x137c3e986cb1499 0x153c41284a103fe 0xa0c264881d0ee2) (w 0x1efc00181950006 0xaac07985bc832b 0x26dc366894314de 0x20842f382831256))) (q (q (w 0x22ba079c7bf032a 0xc646ae41959b76 0x153e5ad80f28993 0x163e22d85e70329) (w 0x3ca1e2c49d0789 0x6522c7c4c90b1e 0x59c22d80f30992 0x3cc2a7858f0f3a)) (q (w 0x9dc07987ff0992 0x34c405859481e7 0x1f2424e84df02de 0x16d4126800302ce) (w 0x654138879c832b 0xb24701876e832b 0x16cc0ca87c506da 0x31cc1bb41958b6a)))) (q (q (q (w 0xb5e1b782d686ef 0x1ca422dc14b0899 0x15dc2b681e90752 0x1ee41b78007096a) (w 0x13262ce87c9074e 0x305209ac1350e75 0x78c23e454f87f6 0x16ce05189668b1f)) (q (w 0x882140c2810005 0x14c401081cf1bce 0x7a4524814b180e 0x15dc2b683e707ee) (w 0x179432f836f0b6e 0x333c00141cf896a 0x88626684df03d3 0x14e029861706a5))) (q (q (w 0x10e22e1cbcd0e8d 0x99c001443987ae 0x86e10d800284cf 0x28f22fdc3a90e4d) (w 0x2964001460f87f2 0x189e66c80028c2f 0x2a8a316c3a10f51 0x128c3d0462f87aa)) (q (w 0x52c010465f8f5a 0x1ae627185508cfb 0x1b1654783fb0ea1 0x1b1636283f711bd) (w 0x2062382c399105d 0x142392c7350752 0x6f40df800d066a 0x195432281a680a3))))) (q (q (q (q (w 0x4007800d046e 0xeac01e400184a6 0x58c1a7863f0002 0x48401583090c22) (w 0x10640fd8b530542 0x12b4028400184a6 0x58c30486450336 0x8c4219892e801b)) (q (w 0x78400686f10caa 0x106414d8d2702c6 0x7ec12982a116a6 0x18f40b181990002) (w 0x1ce2000c1fb10f6 0x37ec001400d8752 0x1461a18320807b 0xa0ccc76f06f2))) (q (q (w 0xdbc3f6417982f2 0x2564695883c834f 0x200443b41bd8f2a 0x107c3e083a306de) (w 0x20643758b05049a 0x69c1de802083c3 0x1b1219ac36f1002 0xb8461e434f87d2)) (q (w 0x106c20a85f48867 0xd841ae847d08aa 0x25c424b852106be 0x19821aec4970d6a) (w 0xdbc33e43618bca 0x106e4b28728882b 0x103222ac3f30b7d 0x140c001460984c2)))) (q (q (q (w 0x18fe5ab85468a07 0x238464c81b718a9 0x226c1388dff0486 0x1c9c04387348c8b) (w 0x93437f872b04e2 0xa33ec5470926 0x1cf433e86c584ea 0x133444d86610bca)) (q (w 0x17fc4ee467d90ae 0x48443d8889155e 0x1b6427084d1025a 0x26bc5be88ff0dc6) (w 0x1bfc395873f0702 0x1c8c104868f0b0e 0xfcc51684548243 0xc13a8857025b))) (q (q (w 0x1cfc290889b1b12 0x24fc36f861d0b2e 0x11522ffc5470926 0x80c2a884cd0cfa) (w 0x1ce442b88d90006 0x24fc36f861d0bfe 0x170414b85970e7e 0x124c29085451136)) (q (w 0x294468c45ff8a8e 0x3122347c3f308aa 0x124c290868f0cfa 0xc10188570a8e) (w 0xa5c44d85c111b2 0x4b457d467d8a8a 0x226c22a82431802 0x1c9c24580028d1f)))))) (q (q (q (q (q (w 0x1a3a13ac27104ea 0x19f439c827510ae 0xecc1ef42758a8e 0x222428f8a5713ba) (w 0xa3c14886f510f6 0x134436b86e30db2 0x30dc49f88e909c2 0x22a233ec4930b0e)) (q (w 0x2c9c43d88890a3e 0x1b6414782910e4e 0x2a44474867d0dc6 0x1cac1c087230242) (w 0xdf42c385c10dfe 0xc5400185ff1136 0x148413a873f0926 0x311c54841218a8e))) (q (q (w 0x136c2e087230412 0x9d439f81210e72 0x4862a385210926 0x1b4a13ac40f0da5) (w 0x258c26682750592 0x48439e889b0702 0x1cfc2a387230b2e 0x161c12c810884eb)) (q (w 0x1c82084c4d509ce 0x25a439381090c46 0x1cac48e846302b2 0x1b5c37a889b0dfe) (w 0x222447a86e310f6 0x126c2c385950db2 0x1ce45f68003089e 0x123a207c7230b2e)))) (q (q (q (w 0x1c9c129832f05d2 0x424230872118be 0x226c1be86ff0e56 0x21ec36b86f50d6a) (w 0x222447a86e3114e 0x126c2c385950db2 0x165c39c8bed0006 0x1cfc13a840f0e46)) (q (w 0x9646b341098a8e 0x42461b85ab0e4e 0x9d439c8bed0006 0x1b6444485971136) (w 0x1c8c24d85870b2a 0x1c82084c73f0a8e 0x18fc37189350c36 0x226c1be86ff0e56))) (q (q (w 0x1c8c08481210e7a 0x5644fc800284eb 0x1152174c8d11aee 0x151c17484cd10ae) (w 0x18fc36c88f51136 0x1c9c08482710e46 0x16bc00142e984ea 0x1ce44a08644881f)) (q (w 0x9d4393812105d2 0x42644d810906f2 0x1b4a090c90d0005 0x4b4001427593ee) (w 0xba62f28958825b 0x2ae2230ca470005 0x1bd42cb8527051e 0x162c39a448f8dae))))) (q (q (q (q (w 0x151e3e989308a4f 0x60e0c184b112ed 0xbf219bc501066d 0xc8217ec32107ee) (w 0x93c19745af8786 0x229c24683ab02de 0x23ac36c88f50dc6 0x1e402a8ce88bff)) (q (w 0x24e406f80090a7e 0x17944ad4055848a 0x267c19040df92f6 0x174c2f280df084a) (w 0x179406f8a230bca 0x1ca42f2835681bf 0x13d406f87410212 0x14fe2f285bb12f6))) (q (q (w 0x188e1b784b31001 0x424394826b0a7d 0x25ea29fc0df0e82 0x1d0231fc5bb178e) (w 0x191639481090ba6 0x113424e82030dd9 0x144419d87390006 0x191421283210a16)) (q (w 0x1d0429f873d01a6 0x9344bd87290212 0x19164bd85b70b76 0x1ce400188d7103d) (w 0x16dc30a84cd09fa 0x191439481090e82 0x19161f9889a8c2b 0x19142dd46158c2a)))) (q (q (q (w 0x1856393861504d6 0x1d04322c1090e51 0x642376c5db0bd2 0x1cf400181891276) (w 0xaa2378c7230e72 0x8f401286f11516 0x1ca413e863f11e6 0x1bb430a853f0212)) (q (w 0x1854138868e8a7f 0x18fe42b86158dda 0xa347c26b17e1 0x137c51346ed94ca) (w 0x1c860ff8b0c8de3 0xa143c2870005 0xd44346473583fe 0x2224179435186c6))) (q (q (w 0x1cde1f88a8e8d1b 0x133428687350aa1 0x1cee58980028e6b 0x260a3a2c0950f4d) (w 0x28543dc4763978e 0x2a0a3c0c0070e92 0x15da3c1c4fb0a1e 0xc723c2c36f096a)) (q (w 0x184c1a5420b8416 0x155c27082eb06c6 0x1efa105c20b0aa2 0x25641f981cf13e2) (w 0xacc23f41cf89fe 0x18b439342b18562 0xc7626380088567 0x22aa2c9c5930005))))))) (q (q (q (q (q (q (w 0xa220c5a10882 0x18a405641d383a6 0x6ae0d58002815b 0x1f22309c8ef0005) (w 0x57a314c7b101ce 0xafc001415f84ba 0xb245d88936857f 0x1e364c580028f0f)) (q (w 0x231a3c7c3a91041 0x20823c9c8f31176 0x2c9c0014797939a 0x9b613680028f33) (w 0x1e6e13288db12c9 0xa146c1bb0519 0xa14001427984f2 0x9ce1398002850b))) (q (q (w 0xa13fc27f0005 0x60400142198432 0x5f60be80028303 0xa0bbc1770005) (w 0x141c001450d8a1a 0x142628480028a0f 0xa27bc4f70005 0x144400141d583aa)) (q (w 0x143e28780028a23 0xa02ec05d0005 0x6ec0dc405f80be 0x6160dd81848373) (w 0xa0c4c1bb0311 0x164001428b8516 0x14560dd851480b3 0xa28cc1bb0a31)))) (q (q (q (w 0x13f400144fb89f6 0x6be0d7800289fb 0xa0d8c1b10005 0x85400142138426) (w 0x87610e8002842b 0xa0e2c1c50005 0x6a400141d183a2 0x7360e680028353)) (q (w 0xa02bc0570005 0x24a400147ed925a 0x20064b980028fff 0xa405c9950005) (w 0x27b4001481f92f2 0x20f64f580029073 0xa428c9df0005 0x248c0014853915a))) (q (q (w 0x1926324800290ef 0xa456c1bb14f9 0x258400148af97c6 0x7260e48002916f) (w 0xa0d6c1ad0005 0x19e400148c79b4a 0x23664ed80028cf3 0xa16cc2d90005)) (q (w 0x30c400148db91ee 0x2386663800291bf 0xa475c1bb132d 0x246400148ef937e) (w 0x1e960dd87a491e7 0xa467c8cf0005 0x33a400148f79526 0x24666558002921b))))) (q (q (q (q (w 0xa1aac3550005 0x370c00149239592 0x24ae68680029253 0x2a6234dc69b0005) (w 0x6ec234492d8376 0x239e473800288d3 0xa498cbe70005 0x19740014939934a)) (q (w 0x253e68f80028cbb 0x31d24a9cbb50005 0x244400149618376 0x258e60880029223) (w 0x61a4b2cdab0005 0x6ec28b41878376 0x25a65ef80028a2f 0xa23cc4790005))) (q (q (w 0x1f0c00147c78f8e 0x1fc63f880028f87 0xa4b8ce050005 0x28ac001497397aa) (w 0x25de4be800292eb 0x26824bccae10005 0x6ec1b9497d8376 0x71e0e3800286e7)) (q (w 0xa34bc6970005 0x293c0014197832e 0xbde17b80029307 0xa0b5c1bb02d5) (w 0x276400146578cae 0x203e40780029317 0xa0ecc1d90005 0x336c00141b38366)))) (q (q (q (w 0x26064c08002932b 0xa4cbcd250005 0x351c001499f9a72 0x15ce2b980029343) (w 0xa48bc9170005 0x3bc00149a5959e 0x26ae56d800281df 0x3ca2a7c54f0005)) (q (w 0x6ec0ca40f38376 0x6ee6e28002832b 0xa305c60b0005 0x1e0c001405580aa) (w 0xe17f80028f07 0x292217fc26d11b9 0x5f400448dd87e2 0x2462a8c6c936f))) (q (q (w 0x275e1048af8937f 0xc824ecc1770011 0x26dc12049db89fa 0x6b400449119222) (w 0x279605f891093bf 0x5f41204285850a 0xa1c11e417d8182 0xde41c5896293d7)) (q (w 0x27b614389eb93d6 0x20724fcc26d0479 0x26dc3c6400d801a 0x294a4bac27912ea) (w 0x6bc2654a0b8a16 0x1afc295847c835f 0x8c415780190d56 0x1b8c453887b123a)))))) (q (q (q (q (q (w 0x113c36b86b5005a 0x1b644448253170e 0x14ae069848d0b2a 0x2d9a23eca0108f9) (w 0xa6c4438b73010a 0x1654371887b089e 0x83a042c0d3091a 0x118c2d8886b065a)) (q (w 0x165436c88f5089e 0xea44114a01891a 0x6040044a158e7e 0x288e4a1872e9443) (w 0x180e3018bfb041d 0x1d52513c24d0229 0x23d419743998732 0x58c0774a2b914e))) (q (q (w 0x3044ec4a2d846e 0x9e44ecc23d0f1a 0x291e2f58790945f 0x1cea526c3a91049) (w 0x98440d473b82f2 0x1f3240dc16509d2 0x19d411840ef81de 0x16b449785b10b32)) (q (w 0x21dc23c88548ceb 0x6440a4890888f3 0x215443b49098e32 0x2d8c60b85a890ab) (w 0x194447a8889046a 0x296612b840c949f 0xa9a532c1790011 0xa0430b8cd70426)))) (q (q (q (w 0x29be0b187428c2f 0x2253ac2971141 0x17ac0d342bf857e 0x6860fa81a0834f) (w 0x21da53bc73112e1 0x13a459d4a7d829a 0x2a0e44488f515b2 0x1c459580ab0615)) (q (w 0x1552055c0a1073a 0x1b0c09780630a5a 0x109c18981070c66 0x2cac58f82a10746) (w 0x95c101839d00e2 0x178c332406389c6 0xa92189c76100e3 0x12a4193439d8432))) (q (q (w 0x1b8c43d8d1503f6 0x11cc1c6823e864f 0x66c3ac8159095e 0x1b644a38753081a) (w 0xe364a486e30c7a 0x1d643a681830011 0x1d741c684a5095a 0x9c43af8191064e)) (q (w 0x251c3a58701049a 0x1d4c69e81fb1292 0xf43a18749128e 0x17121c6c9470ea6) (w 0x1ac1d986c30a52 0x123c4ee82910d06 0x1b5c37a85970b0e 0x1eba035c6d91112))))) (q (q (q (q (w 0x33c31244278a06 0x33cc0d1800f0452 0x3e0b18d011a66 0x1eec067c9b10401) (w 0x140c3ae8209171a 0x8bc0048995099a 0x21ec4a387530e02 0x252436f861d0dc6)) (q (w 0xe409742018c6a 0x160431885cb020e 0x2cac1198a0d110a 0x1c043af88ed171a) (w 0x18f4453887b0e96 0x252436c88890dc6 0xe63a4838d0e8e 0x203c23082f719ed))) (q (q (w 0xe343a389470ea6 0x6441008039045f 0x1d7410486a10e9a 0x18d44a38753084e) (w 0x1d240ac838d0e8e 0xe401d830c8073 0x1d344a486e30c7a 0x109c3ae82090d42)) (q (w 0x1d1c31a89470ea6 0x1d0c3a48159071a 0x1d1c22c86348073 0x109c4ae4201871a) (w 0xe410087590d42 0xe64a3875302b2 0x1334100c9950011 0x23b411885810b56)))) (q (q (q (w 0x251c3a9822f0ebe 0xe40c886d91112 0x1d1c4a486e3114e 0x180c1b4422f871a) (w 0xb4402e86ab068e 0xde400487510016 0x251c3a9874b0e02 0x16ac266892f0792)) (q (w 0x33943ae87f10b02 0x1b6444482530462 0x1b8c45380390322 0xe343a387491292) (w 0xd5201cc22f0eb2 0x34c43af405d899a 0x251c3a98039045f 0x2c1d086248073))) (q (q (w 0x1d2c38080090eaa 0x8a41138237128e 0x1b8c4538b150462 0xe453787471292) (w 0x1d241c687470322 0x28a42ed882a8073 0x14741ad83b10ec2 0x15643a885210a46)) (q (w 0x133427c850b0aa2 0x8ce249874b0e02 0xa52168c5db0cc1 0x41c01c87010a46) (w 0xc6c1a48203110a 0x2524371887b049e 0x10dc44242f78e92 0xc363a4824f0406))))))))) (q (q (q (q (q (q (q (q (w 0xc342ab852105ed 0x124c4a486df0c3a 0xbde3a482030072 0xb443b080870ea9) (w 0x41c3af823305ee 0xd2444283c10236 0x1d2c38084930406 0x251c3a980390b12)) (q (w 0x1874371887b049e 0x21e3a489490dbe 0x1d0a119cd630e91 0x8cc4a486e3129a) (w 0x1d341b787d88467 0x1d4c01c82330932 0x252c043875d128e 0x251c42f8752810f))) (q (q (w 0x154413889908467 0x14844a486df0c3a 0x124c10182330ec2 0x251c2f682e90eba) (w 0x21c3a387490072 0x25bc1cf874c8467 0xb464a387530eaa 0x124c174c2030781)) (q (w 0xb443ae42f78b12 0x251c3a5870105ee 0x1d7c04387470072 0x29e2119c7490466) (w 0x126c4a486e30c7a 0x1d243a181fb0072 0xb460438747047e 0x1d4c16880b901a9)))) (q (q (q (w 0x21c3a38233128e 0x43418d84c0810f 0x138433e8a570796 0x165c24789dd11d2) (w 0x203c3af8b2b18ca 0x1d4c3a587010ec2 0x1d2401c8589128e 0x21ec36b86f5010e)) (q (w 0x252436c88890dc6 0x14344ca89de8467 0x251c3a9875f0d8a 0x25b2186c08705a3) (w 0x1ffc0d6824500aa 0xe7c3aa4055907a 0x33ec21bc74d071b 0x2e3c3ae85030933))) (q (q (w 0x1b8c43d80870ea6 0x251c3a487431292 0x251c24c87528a3b 0x1266043875d0a06) (w 0x14b6104863d16a1 0x15fc10584350b59 0x163c0f185f50342 0x16242968295165a)) (q (w 0x824444863d0936 0x82e43d87bb020e 0x1b6410580cd0021 0x1b8c36f861d0d6a) (w 0xe43a189490dae 0x8cc2e087010e92 0x82e186851d0932 0x23b423088170485))))) (q (q (q (q (w 0x251c3a9820b049a 0x1e643a3420b810e 0x25da105c0870416 0x21c4a38753116e) (w 0x18d411b40878416 0x1b8c453808704a6 0x1d4a105c7491292 0xcba117c947045e)) (q (w 0x166c2c2822d071a 0x12342c489470e02 0x21c3ac8039089e 0x1b6447a86e3114e) (w 0x82c3a482531292 0xf7c33a87428417 0x251c3a584db09ce 0x94c5c386e3114e))) (q (q (w 0x1d244a486d91112 0x8bc10580870eb2 0xcb41ef422d8e8e 0x82c11684630b62) (w 0x113c24689470e96 0x94c5c388f50072 0x252436c8889045e 0x21c3ac87490e8e)) (q (w 0x118c1c682068417 0x12344a3874b02aa 0x2e1c47a8039089e 0x252436c888904a6) (w 0x8b604387590e92 0xeac119c6d1065d 0x12344a3822d0b46 0x1b8c45386d70072)))) (q (q (q (w 0x2fec5a4860311ea 0x1b6404387591112 0x94c380874b1292 0x11f4042422d8e92) (w 0x24bc2d8823109b6 0x193435e822d13ba 0x2d245fd83530846 0x8bc1298b870416)) (q (w 0x1b6435a88a71112 0x1d1c4a486d70dc6 0x12342c487490e96 0x21c3ac8039089e) (w 0x251c01e8752810b 0x2e44884085810a 0x177c4fb84368417 0x16dc27a89e8845b))) (q (q (w 0x1d7c5f68742861b 0x1d643a485df061a 0xc360428039010e 0x23d434c8d4b08c5) (w 0xbdc36c817107c6 0x1d7426f894911a2 0x251c3a58701061a 0xe4227848d0e92)) (q (w 0xf2404280870eb2 0xe6c1da83070762 0x1d7a183c755073e 0x1d6426684e91b82) (w 0x137c3ae8085010e 0xc3604280870eb2 0x1a641f0825716a9 0xcb416082070cee)))))) (q (q (q (q (q (w 0x1d54641847e8583 0x118c0aa82c105ce 0x1b6435a88f51112 0x251c3a589490dae) (w 0x113c24685890e92 0x21404387590072 0x5561e48307061a 0x1d0a160c2570e29)) (q (w 0x17b418683079aee 0x23d444482c10ebe 0x1d244a389490db2 0x21404387590072) (w 0xc1c01c430d82aa 0x2144a486d911ea 0x1d1a196c0870eb2 0xe438085ff04e2))) (q (q (w 0x137c3ae85d90b72 0x1d7c4a3832d099a 0x252436c88890582 0x1d640428155061a) (w 0x1d7a0aac749010e 0x1b644448ba9117e 0x1d4c0aa87611292 0x1c044a385ff0e8e)) (q (w 0x1d6401c8749010a 0xc1a186c0d5010e 0x23d401c8dff099a 0x1d7c4a3830d0bda) (w 0x252436c88891752 0x1d640aa8761010a 0xd82183c749010e 0x122c46b875d099a)))) (q (q (q (w 0x251c3a983070e8e 0x22245d4875f0072 0x1d8404289490db2 0x1d24043875902aa) (w 0x1bc0214039861a 0x21653a87468087 0x1d4a043caa9133d 0x8f45c5894718aa)) (q (w 0x556126825d0e8e 0x265428784fb0ea1 0x1d4c1bc873b0012 0x99c0d64307928e) (w 0x2160428038861b 0x1d743a1856904cd 0x1c404280390fba 0x2c5a038c94b0072))) (q (q (w 0x251c3a98307035a 0x11bc4518c7c810b 0x138c1d8875d095e 0x24dc34284cd060f) (w 0x1d2c3a3808504ba 0x1d4c4a486d91112 0x1c43b0894b128e 0xc1c34240859182)) (q (w 0x93449b84cd04ce 0x1d2c0388761010a 0x252436c88890072 0x1c64a589470ea6) (w 0x1d34042c4b50f0d 0x99c271875d073e 0x222401c89370eaa 0x251c3a989490db2))))) (q (q (q (q (w 0x1e143a64307849a 0xf24116839f0546 0x1d0a116c0390bc6 0x8b449782a3913e) (w 0x229c26684e30eba 0x1b6444487470dc6 0x1d843aa824d1292 0xa8a116c94b060e)) (q (w 0x229c11685ab0b02 0x252436c88890dc6 0xe41338747049a 0x8b601c82971142) (w 0x10da151ca1d0071 0x22241518761010a 0x55411687530db2 0x251c4a484e30eba))) (q (q (w 0x24dc50e8760810b 0x214116803902aa 0x5564a486d91112 0x7fc2a885210625) (w 0x5543ae84930e86 0x1b7c30e8039010a 0x8b4038894b1292 0x15141168848810b)) (q (w 0x165c044415580e2 0x1c040aa80898ec2 0x1b5c37a8039052e 0x24f44a486df0c3a) (w 0x5560388493010a 0x1c040aa85e30111 0x1b5c37a8039052e 0x252c4a486df0c3a)))) (q (q (q (w 0x1c42498085127a 0xe4186820080e3 0x133404289470ea6 0x45401c407180e2) (w 0x22634b82be810b 0x1d744a5822d0109 0x216168807180e2 0xe20aac5e90cc1)) (q (w 0x1c43af84f903ae 0xe41cc815483af 0x1d4c038875f09f2 0x7fc0cd4155928e) (w 0x327c3a1849302b2 0x5543a682c9135a 0x18f427c81d70eba 0x251c3a989490dc6))) (q (q (w 0x21604280710ebe 0x9ac2df850b0f79 0x1c43af83590072 0x1c64a38753010a) (w 0x2842042cb5d0071 0x1ad428d87550b16 0x14cc24689490dae 0x2160388759010a)) (q (w 0x16e42dd84f51929 0x1d7c2f389470ea6 0x24043af41558072 0xe4126826b04ce) (w 0x1d644a486d91112 0x216042876100e2 0x8f40a980250311 0x229c4f187470476))))))) (q (q (q (q (q (q (w 0x252436c88890dc6 0x2140aa80710eb2 0x64c66b80d482ab 0x86c0428115054a) (w 0x2145f8803902aa 0x17ac538860a810b 0x16942c18a4e81ab 0x136c67286ad0fce)) (q (w 0x1b6447a89470ea6 0x2143ae849d1292 0x1c431a87430eb2 0x18f43a188f1045e) (w 0x2143ae89490dc6 0x1d0a0aac0710eb2 0x2524371863d11e2 0x1c43ac80850eba))) (q (q (w 0x5543a38039010e 0x204201cc9470ea6 0x1f32038c4a509e2 0x1f32042c3111192) (w 0xfcc27a83571992 0x1b8c386887b18d6 0x1ed406981670b2a 0x12942618039010a)) (q (w 0x1f32042cc7f0e82 0x29644f180390902 0x1b6445388890c12 0x21442788150dc6) (w 0x2041b14085894a 0x21340f78559033a 0x108c08a82a50d12 0xe412682b9028e)))) (q (q (q (w 0x11ac1e983d9079e 0x135c5418609081a 0x18f43f1816509d2 0x187436c88f50dc6) (w 0x29f43a040878dbe 0x129404383a30752 0x27ba043c84f102a 0x21e043884314b6)) (q (w 0xe20aacbad0071 0xe413d89bb15ae 0x6761888d7e8337 0x26820ebc2850071) (w 0x2764412422d87ee 0x8be13c877f010e 0x26da0a3c1470071 0x1f3411788cb0242))) (q (q (w 0x130c038884c8243 0x1dfc6288825010e 0x210c0ce81210f9a 0x9ee0a98188845f) (w 0x1f343bf897d010d 0x2092043c19d0242 0x9f46bf8087130e 0x13aa043c19d0f9a)) (q (w 0x21c427881504c2 0x674090822f0072 0x21e3bf8843094a 0x21a090c9e50071) (w 0x6743e6407f80fe 0xf745e8407f80fe 0x31fc34d8740810f 0x6741ed8824833b))))) (q (q (q (q (w 0x19d418583c9097a 0x33cc14e810b010e 0x273c42186050612 0x2b041818b470c1a) (w 0x22243f1871f114e 0x1b8c43d8ce10db2 0x1fc3da825f102a 0x1bdc25e819c845f)) (q (w 0xf7407488250616 0x229c56083c907b6 0x1f8c38f88150dc6 0x67603f87b504be) (w 0x15fc213849b0b1d 0x76c2d6815902c6 0x7d414d82a1033a 0x273c42180d3045e))) (q (q (w 0x229c43d86d70d6a 0x1b644448b470dc6 0x1fc3da825f102a 0x58c23c419d909a) (w 0x229c03f87b503b6 0x205436c88890dc6 0x6743e68c7f0e82 0x8bc1eb8004845f)) (q (w 0x31fc3a0819d0f9a 0x229c44482f3109a 0x205412f86e30db2 0x1fc3da87e30e3e) (w 0x7fc0b184e4833b 0x27541168bce845f 0x379439884610d8a 0x1654371863d10f6)))) (q (q (q (w 0x1fc3da80d30952 0x17a2142c19d109e 0x67442780030dca 0x1654371863d0e62) (w 0x1fc3da80d30952 0x1cc4362883c8007 0x213c00187cd050a 0x1654371863d033a)) (q (w 0x1fc3da80d30952 0x25c44fd82208007 0x28c412874108aa 0x8dc36284cd0152) (w 0x210c0388169167a 0x229c0ce884f0006 0x165436c88f50dc6 0x1fc3da80d30952))) (q (q (w 0x2f3c1d6817e8007 0x119426684cf0762 0x5a411a85830d56 0x28c25487e30e3e) (w 0x2932038c07f0f6a 0x2c03888431302 0x1d0441e81ad0012 0x94412d87cd12e2)) (q (w 0x229c47a8003049a 0x12a42ca86e30db2 0x213c03f87b501a6 0x33ec4124003833a) (w 0x210c3fb83a309fe 0x165425284ad0c3e 0x1fc3da816701a6 0x5fe25788a280e3)))))) (q (q (q (q (q (w 0x209467d83ab0fed 0xc42684ff0746 0x3112110c19d109e 0xe9c11b87f702b2) (w 0x8841f988250152 0xb5427f85b9049a 0x229c03f87b502ce 0xc42680710dc6)) (q (w 0x266a110c19d109e 0x9343628237010a 0x229c03f87b502d2 0x67442780710dc6) (w 0x209404281b2850b 0xa1409b87cd0396 0x229c110884302d2 0x59c3a080710dc6))) (q (q (w 0x213c001884d18fe 0xe03f87b5033a 0x1c612f86510d19 0x11c21680930889) (w 0xe3c00f883706f2 0x1294685401f87ea 0xad400f8843008f 0xb6c1fa838f0192)) (q (w 0x28b404d86d911ea 0x110440a86e3114e 0x7e09f807f0f6a 0x57c05587c31099) (w 0x1ed422087e30e3e 0x222437188a700fe 0x17da042c8150db2 0x24e01c884d1472)))) (q (q (q (w 0x15142b4842f1305 0x214412801f0126 0x168463f8741027e 0x7e03f87b50072) (w 0x1b8c31e873101dd 0x130c42684a90b2a 0x34c3e6801f109e 0xc01c807f0f6a)) (q (w 0x2160fd894c803f 0x34c04286e3135d 0x1ed401c84c3109a 0x130c42684a900fe) (w 0x24e001801f0072 0x213a077cc39135d 0x67603f87b50ad2 0x13342568cfb0fed))) (q (q (w 0x89c42185ab001e 0x209469989e30b02 0x21ec453863d1112 0x205437186d902be) (w 0x24c427819d109a 0x1f8c38f824f03f6 0x1fc3da801f0006 0x140c67d88308127)) (q (w 0xfd4463419d909a 0x6ce01c80b30282 0x2402c8c771219 0x2094059827311be) (w 0x21340ce87f7074e 0x198c312419d8072 0x64113822909ce 0x2e1c11b823108ca))))) (q (q (q (q (w 0x5a434a84a516d6 0x23d4444819d1086 0x205437186d9114e 0x2134261884f1156) (w 0xa5c01c87e30e3e 0x676066807f0f6a 0x62a110c58f0529 0x7c14b819d1232)) (q (w 0xc01c807f0f6a 0x22bc01c418b8126 0x1ed44a788aa850b 0x209214ec29700fe) (w 0x23cc0ec884f0156 0x1fc3da87e30e3e 0x153a0c0c1810a8a 0x766145861313f6))) (q (q (w 0x209405981810509 0x22240ec884f0156 0x26bc37186d9114e 0xa5c06987e30e3e) (w 0xa740ce807f0f6a 0x2224055407f8072 0x62c03f88428157 0x35fc00f80030126)) (q (w 0x7e1fa80388007 0xe2001c0030efd 0x1fe127825b01e6 0xe2049c27f0071) (w 0x4fc43b40b38166 0x1c143fa40f38072 0x8b441d85ba8303 0x22ba0c5c28112e6)))) (q (q (q (w 0x314c01c419d91ee 0x5060a08038845b 0x16ec1f38d570b71 0xa2e054896684ff) (w 0x1e0214ec4a50ecd 0xb8406342a3874e 0xc15fc37d0573 0x1d6c00142d188b2)) (q (w 0xbce3bc800285ab 0x1b6a178c2f10005 0x1794179430786de 0x2a142d78442861b) (w 0x114c18685c112f6 0xdbc24684890bca 0x12743bd84a30ed6 0x2e440208300861b))) (q (q (w 0x2e411f81910312 0xad440683008623 0x1c8c18887650aca 0x116421987730742) (w 0x128c3b5836f0912 0x1df4246849d0ef6 0x2ab40014301861a 0x12343bd8301061b)) (q (w 0x9943b34301893a 0xb241bc873a8627 0x1dac1cf8772865b 0xd8609284c086b3) (w 0x5c42bf820708c5 0xb0463c85ab07ba 0x2d1c5aa88f509d2 0xbdc3bd41719112)))))))) (q (q (q (q (q (q (w 0x5c43bb884512de 0x1dcc2c585950db2 0x1dc412687030ed2 0x1df413689bd1aea) (w 0x1b621c6c2e704e2 0xe341ac417182e2 0x1ddc45988f8871b 0x9b41c684890602)) (q (w 0x33fc6ba877106b2 0x10e0218718871b 0x356c189c38d0625 0x8f411d80250012) (w 0x2fc01c438d8626 0xe6601e8764817f 0x2a321dac10f0ecd 0x16c16943cf8a1e))) (q (q (w 0x7ec45687c880b7 0x1ecc58c877c85a7 0xd3e071834e87a7 0x1f2a1efc3e90c1d) (w 0xbf21f0c79d187e 0x1dda17ec5e514be 0x1dda1f1c48d0936 0xfde644876b0946)) (q (w 0x14fa08cc1190891 0xb844f8440d8752 0xc2f284f50cc2 0x1a04024442381be) (w 0x13d433084230f7e 0x108e06f80030bca 0x14141b484b90a85 0xbf42f284230642)))) (q (q (q (w 0xb44163436981be 0x12405184828847 0xe421187bf0f4e 0xb1c362843384ee) (w 0x25ec28285bd0cc2 0xc17e85e50642 0x10cc163443581be 0x16e436280df0006)) (q (w 0x13d42f282fd0cc2 0x17946c34433886a 0x2541708a89086b 0x37c00182fd0a8a) (w 0x110a219c4330bca 0x10cc1f989f71b16 0x37c2f2836906de 0xda427f843486d3))) (q (q (w 0x1efc0e7840c8867 0x37c001895907e6 0x1b8c5ab41cf8bca 0x1f543b8840d8c36) (w 0x73c03685130e22 0x16e401c824d0866 0x256427f83fb07e6 0xc17e85e506d2)) (q (w 0xda64ff81cf81be 0xbf41b480df0845 0xda4449877086d3 0xbf406f8003039e) (w 0x4460c98110839f 0x179469d8661039d 0xbf60f3814a839f 0xb1c02482d10f7d))))) (q (q (q (q (w 0x17940e783e712b2 0x73c1bc80df0006 0x9de13b803881bf 0x37c168c3a91161) (w 0x316206fc1cf06f2 0x17944a243699846 0x73e0e783e701be 0xa211c6cd0071)) (q (w 0x2e8400144339496 0x6d409d82ca886b 0x99c30580d5148a 0xcb410041b58436) (w 0xb2e16686268403 0x28c12f8db9127d 0x10de06686d2859b 0x3243608a230fe5))) (q (q (w 0x1dac3f5839b14fa 0x1b8c45384370e5a 0xe6c0024441927e 0x11062208c610fd6) (w 0x35c229c7571959 0x322424d846585c6 0x1c6223ec48918c2 0x12a455a447f98ce)) (q (w 0xb2455087a08903 0x22cc3d44483804e 0x73c62281e113f6 0x1fac14b84891636) (w 0x20a4254882d095a 0x786001849b094a 0x107a1f6c3ed0071 0x784417888b199a)))) (q (q (q (w 0x12243f5882d1052 0xc25484a5095a 0x107e12c803883c3 0x122e1e483f513ba) (w 0x1e5c03682570f8d 0x12a424d82970d6e 0x130e0e787f48933 0x18a2267c4ad18c2)) (q (w 0x139614b8ccd108a 0x1394232c46518c1 0x139624d84a90912 0x94c01c819d0f41) (w 0x1b40b687a50212 0x139435b84990752 0xc25682970b42 0xd3e1a78038833b))) (q (q (w 0x126614b83950d6d 0x6f2272cdd91359 0x133c3d080d713f6 0x122427282e30fea) (w 0x126424d84ad052e 0x139600181e1033a 0x1fd43ca84830b9d 0x8ac422849b095a)) (q (w 0x67424c849b09ca 0x32b2241c00303c2 0x1fcc42586eb0f56 0x12240ce84990906) (w 0xc254849b095a 0xe6c0e7419d83c2 0x1aa24cc83f0907 0x277439c83330252)))))) (q (q (q (q (q (w 0x345418881870b56 0x1b8c36c887b1112 0x165c3ed8717058e 0xc4408444e584ae) (w 0xb1c01e84e50ffa 0xe6c41f836f0006 0x111224cc4991082 0x12ac2e28411100a)) (q (w 0x16ac4ee8b470212 0x1bcc37e87fd0916 0x164c01c861b0dc6 0x165c3ed87170b0e) (w 0xdbc00182c704a6 0x46c67944e5907e 0x104443784450cd2 0xccc185836b0ff6))) (q (q (w 0x61c2d589dd168e 0x186c37986fd0916 0x10ec12985970b0e 0xfd46318808830f) (w 0x13940c384eb8072 0x1c5c41f82c706de 0x12643d680030fb6 0x120c42044998736)) (q (w 0x6743f7883f0932 0x126c25284a903c2 0xe20cec489095a 0xe6c41441e187de) (w 0x1ce2241c4a507df 0x1bbc45c87fd069a 0x274410d826113ba 0xe401083c907ca)))) (q (q (q (w 0x188c2f5815b13ee 0x20fc0e7884106de 0x21e461e415b8006 0x1fbc3e2848302b6) (w 0x126c256819d0912 0x1e5a0adc4a9094a 0xc821a6c4a9148e 0xe8c3f4448389e6)) (q (w 0x126c0c188088933 0x56c256834d0932 0x12666018038869b 0x1714546851b06cd) (w 0x8437a8411077a 0x161c1e489dd0dd2 0x73c411859706de 0x194c311825f089a))) (q (q (w 0x73c41185eb06de 0xe42f5860686cf 0x20843d3836709cb 0x1c50243678fd2) (w 0x17ac4134505839e 0x1ff4220872c8a27 0x14d453844418006 0x86c28187c30ade)) (q (w 0x1f3c3fa844102be 0x73c28285130e16 0x31ec1b3819d0bd6 0x126c254815b069a) (w 0x11062448003095a 0x2a41ed825f1839 0x9ac3b189448a0b 0x11044e645138bd2))))) (q (q (q (w 0x56c1a68c7b06ce 0xc256849b0952 0xcd415944418912 0xdbc3298501147a) (w 0x188c08c43358bd6 0xf7c4a185eb06de 0x104420a87268233 0x1bd445c85c50ffa)) (q (w 0x9844ee86e90dde 0x146c08c803907b6 0x1e142b6821b042e 0x194c3d98597066a) (w 0x1ec41b785eb039e 0x31ec1b384410f42 0x126c2568489069a 0x56c00185870952))) (w 0x8cc19d140e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,130870832096186937089826857),(1,2080894),(2,132504104411232),(3,995364242830393397),(6,125358553890916),(7,239480565467465614805071234997035487614605309602136070),(8,1245287),(12,1387146622408237061),(15,121510329843740),(16,1153043564357484640),(17,125358554259597),(22,13208400238713586335751),(24,89464680084040120937881605),(26,139103926198429),(28,1277980),(30,14295670828),(33,7859218305040390496358),(34,8560320691627378655384),(35,13134536681430987481129),(36,1026937271796375576),(40,130307833176282),(41,262470491963644308404633182212),(42,9408870905271102005292),(43,86321394720812),(44,86321126219820),(45,69218567076684401652859013),(46,139102985756716),(47,112710479093804),(49,34714767659307841477311408743373564363628970475544),(50,980563363679048020811007410236),(51,32702504242858514865814424716871119953305623085086),(52,8117553795110544859232),(53,34438048597089301507342012670012807015113030762502),(54,954832945695694908),(56,1032479775865131533801154125830),(58,14020088508101597700156),(59,4612235516962535170108),(60,11678236816),(61,1153060609002578073),(63,1139456889307177005),(64,13577312604388730216457),(66,15975348777931403272233),(67,703187725267695971531898462234),(68,1062966622195941420),(69,109960626249860),(71,88520887705732),(73,106115556016156),(74,140751716917332),(80,1387155418501259283),(82,2535581005433370872624847540920326),(85,69292256571965829701594463864411725830),(86,123615764234714201433718788),(89,117108257234972),(95,117110136283164),(97,810731505810702365),(99,12885598272),(103,500914421643819630942564667208967200636934),(105,974901),(106,1085473624746098732),(107,1085496718383431782),(111,139104395722848),(115,131948912058421),(117,85838345315541998721253396),(119,4353940565331173253156),(120,152464613262181271276534353499174926958598),(121,106113140097052),(122,4612235519711582675004),(124,468407350152544276),(125,1139527816666587232),(132,83571407069208),(135,9298023757608678400028),(136,10805706854),(137,633898146455026638637543243872),(138,132504104697952),(140,139652204666921),(143,14610114065644726198278),(144,959370086869991452),(148,11806208974137992618001),(150,1139527816330346540),(154,95668317429856),(155,1153054008711544985),(156,88521357598816),(157,106113677910112),(160,88520954478620),(162,88521223315552),(163,106113677393948),(165,95668317397088),(166,106113677860960),(167,106113677795424),(168,7084274890716363227233),(170,12147957788),(171,69826572361793),(173,139653278408745),(174,1333105624627839001),(175,113945870567539482871308294),(179,141304224686133),(181,131953274904621),(182,1135006066506440733),(184,513166580613830030271091241225607505616925),(186,13422469160),(187,99516876611628),(188,125905155678252),(189,4739062180264293245549874890880678384057319428),(190,959370086870720556),(191,132506923606118),(192,138551887888481),(193,1031434827734229094),(194,810738653508698157),(195,1397795337793188950553099462485293589438746459907536691206),(196,1026911435622481965),(197,1153060605780557868),(198,9445818454209524400224),(200,1335398),(201,1433702),(202,77682818922113507938271277),(203,140750441619500),(204,8744810659159509377172),(205,12953493532),(206,139645023690793),(208,10920940901734583443464),(211,8892321545959897243744),(212,96218744381484),(213,11745452076),(214,12617801772),(215,1071986469458173996),(216,15771983916),(217,959350839712251932),(218,77380144844445567337365548),(220,1053937981793255469),(221,8744788135111842758700),(222,77380587593333732640620646),(225,4612194980714644938793),(226,97318255829036),(227,14698127404),(228,62871706555237193722404908),(229,11363577191111095255069),(230,130303604662316),(231,16980516960),(232,103915728248876),(233,6936768498718703976492),(234,8707709976289287110700),(235,117110135423004),(236,76776124629460127947595820),(237,114859316620739711194136605),(238,17181450421),(239,1441212908016468015),(240,139103053766684),(244,140754468831276),(245,1400935),(246,131957435752551),(248,623988277804180849720545484853),(254,742796666782169733297973993489),(256,1062975420436652076),(259,262470492258837264976979705860),(261,959370086870884396),(263,1783494180170465346),(264,114852638899392178383454245),(265,106114751782956),(266,132503030849580),(268,106114751537196),(269,132504104607788),(270,132503030603820),(272,59485508687170330566049175120222748678),(273,14966546529),(278,1139539363417915420),(279,742798178566701110682651533341),(281,309079557702771573987771800185932586565488700765413382),(292,125357748953229),(305,1085497817693896828),(307,12953559084),(310,12685058092),(313,12684861484),(314,9445818454206504435808),(315,16980090908),(316,106115557138476),(317,125355399610413),(319,77380587372632053205434412),(320,139101174472748),(322,8858730524),(323,139100905971756),(325,11363649259700249534493),(326,9298023808193998848045),(329,14020088508100255383581),(330,4648863258642112184326),(332,113945427931269348685422637),(334,105560163524672),(335,519988511461744589402785597147636669448258),(337,42540184401247009095798693068882223132),(344,1612353544764842051),(345,12080840756),(347,140203907596390),(348,1026937276158959701),(349,107598235323386771469148165),(351,125357211508821),(352,14020088501504192290861),(355,15302557796),(357,1062975419630788652),(358,38388006927207846023241753),(360,1736729),(361,1080969466973888553),(362,139104395182182),(363,8892285521561193054304),(364,1085497816954929196),(365,869278850655256672),(368,1026937271796539457),(369,1638599),(370,1630311),(372,2535593388461721857957545321537542),(375,35667481097708563572564009),(376,9445818453654466510944),(377,140753662623846),(378,12885696576),(379,309519165776156799840079421446),(382,97317584838752),(383,1482796),(384,3874271171822290837544),(385,119697676230353639034028061),(386,139100904849436),(387,9408924955614798200928),(388,1783450743219552262),(389,1783483732595408962),(390,132499607699552),(391,162735304744967),(392,4706083593088076317097824197853229),(393,12685058088),(394,38388006967750141697073197),(397,11806425167262682415121),(398,8855031699258391109685),(399,990909029164687513),(400,15705260236),(403,7646777939741754849287808460595206),(406,1031441426146418732),(407,59156893052108737706391653046831841286),(408,7221280614359363798183568682098724),(411,9445818464106941554893),(415,8855504625602877325376),(418,13909353995513056567337),(420,11806425149670294986797),(421,6004246909177628777439703091838992),(423,1053963817161850908),(424,237708971094869592689223008262),(425,1837526928123854914),(426,139104060407852),(427,140754468831425),(428,1638440),(430,68623971440603950927022911820937895942),(432,17614096549201299611998955276435955718),(433,12396644407632368042000),(434,114912724066400),(436,990878239886049420),(437,519972560624373217060128007931353023217730),(438,13423345728),(439,132505178546272),(440,11678236689),(441,8855392024060341133357),(442,132505178087520),(443,5192893617573557357046250717380705),(447,8707908163812768448712),(448,9298190421031528144920),(451,109963243069492),(454,1482792),(456,1153027620096647264),(457,116561118240832),(460,117101478379560),(462,869298092914122796),(474,1135012665723715612),(475,12986944727088527310875),(476,933444572279579254040194949126),(477,15237560095721850101786),(480,20771581038278425460388211274237190150),(482,107598567396306944564568109),(487,71637488919837450334535724),(489,732936672224967214445346791432),(496,9298154425228381814848),(497,15301681255),(498,121510733455456),(499,139103053766752),(500,121510732996704),(501,17614096549201299611998955276368740358),(502,121510733455388),(503,15301640289),(504,121510330736736),(505,139103053717600),(506,121510330343520),(507,15302459497),(508,121509793472608),(509,139103053258848),(513,1139536613564973213),(514,9298154428528259072097),(515,8154442781860312612961),(516,4612217505312603144252),(517,9298154428527721807969),(518,314467902253604647370875969542),(519,1058471819668267052),(521,2150175607069896720337866078683142),(522,77380144785889425058111584),(523,810717758425391156),(524,11806353092076122742801),(525,815241702708609048),(526,9298212976966775767068),(527,85770296107069),(528,12913153249393756520478),(529,14698422300),(530,140202699612256),(531,1085493415284359212),(532,140202699120736),(533,122610177523809),(534,139652943790238),(535,1157564759124344929),(537,140752186228832),(538,140753663025278),(539,1638425),(540,106390084249006641032732701),(541,125347882704933),(542,122610378874976),(543,122609573568608),(545,1153043565163184224),(546,999920077515260000),(547,1153043565162791008),(548,9445732885816805687392),(549,1157563658807017569),(550,1153042464845856864),(552,314474553264249578272152002610),(553,1085496168627871957),(554,1139540462392541280),(555,1139527816666644576),(557,9445723872018199421024),(559,132506118004913),(560,139103590645804),(562,70126147105810929947557929),(564,16040419373),(566,1135039056016220225),(571,9298028311789867204636),(572,12953264172),(574,117111410991145),(575,959354691828883558),(576,131948442558505),(577,1085497817693896908),(578,16040927334),(579,130857454583910),(581,114856107283606899226574913),(583,113945944534659763609763887),(584,5111692164729929484554181194194985),(586,109958746939495),(588,14698381340),(591,111225344823623436009480237),(597,277332120513260106701752254508),(599,132506789388390),(600,128108474212454),(601,132506789159014),(603,131957033566311),(604,128108407095399),(605,131957033336935),(607,139102516682848),(608,262470491963644309505084358662),(609,1085477469681352776),(611,8855171310846839595061),(612,511827219932172267389686715533689004400681),(615,900788102242238505),(617,114857250531363011189645341),(619,13134563722822712401961),(626,132504103944220),(629,959377228394397724),(631,14610393299268996825094),(632,1697919188704010281),(635,132507057872940),(637,130307900350508),(638,139104127639596),(641,132507057823788),(642,1878069769794920477),(643,139104396091436),(644,132507057627180),(646,139104127590444),(647,130307497500716),(648,139104127393836),(649,9335133491114636345440),(650,8855504637150434525229),(651,9298240007368016109613),(652,9298226494919463764013),(655,517282369375238855954257225126464555556870),(658,14228324449),(659,10201522200),(660,13503521126143666995246),(661,311998672964313385238547308580),(663,132507192090726),(665,140203907735654),(666,132507191599206),(668,140203773485158),(669,28253872232),(670,140203772993638),(672,1144046262787883111),(675,34156213156239381232984105),(677,4686036006802416975917),(689,12953493652),(690,4686036000205548462125),(692,563012079385419817),(693,954862635127046188),(697,77380144857966262831267884),(702,12617949337),(711,108203214755541699262930991),(712,140750441848992),(718,206715769757737),(719,14020088511400132485149),(729,11363649242107526488089),(737,7859123712403637174300),(742,12147916861),(749,141304359002208),(751,141304358903904),(753,141304358510688),(756,141304224292960),(757,141303418986592),(758,1139532208202743836),(760,1157564759123951713),(761,1157564758318645345),(762,108203214796074094030086185),(764,7708078258234492957876059268947974),(765,98966247743540),(766,1031427680908845189),(767,255046177048780294421918097414),(768,2535568626940742236125506387886084),(770,14610114065644726231046),(772,126035128849273408454991901),(773,1153054008711315500),(774,3547421),(776,3252489),(778,139098422247448),(779,1153060605781024812),(780,2361466993502127783942),(781,1072094459851175063384188231686),(782,3481969),(784,3547437),(785,8892235973166782791776),(786,1703885825068828578298268649308164),(788,131954281709680),(789,3416349),(790,12080021529),(791,14020088513050473930829),(796,4612154448318334083113),(797,37782916828106973583417380),(798,3547433),(799,16979787800),(800,3416365),(802,105563317854232),(803,436890949927436297),(804,106114751643692),(805,6491133682618564365657779818700806),(808,3416373),(809,77380144844453266335596646),(811,140750441848876),(812,9298154428528259072029),(813,13909353993863789150249),(814,1139539363216203820),(815,1026930678283706420),(816,1153060608667197536),(817,4237560836368202573108849644834255883902959620),(823,1736892),(824,517282369375147248391350043935178219560966),(825,11806353092076257058845),(826,517280375533242710559309535422690617630761),(828,72845824258971043519103020),(829,131403519107230),(831,51177326524515450954035860108170362886),(832,14228717593),(835,14228717652),(839,16980123751),(840,1387141674135920659),(841,9335007367779645653076),(842,454917992216961065),(846,262470491963644302907209203716),(848,1031441426146426982),(849,1080989263283986472),(850,14227873817),(851,3514721),(852,1715907196182986784),(854,4612194980716792324132),(855,3449189),(856,38388006922709194668089380),(858,3383655),(860,111225787599531549472981037),(861,21104029996759812081859804496444760070),(866,16980090924),(867,284382461052198403030109918043344383372759641318981676),(871,72845197015620544632070284),(873,1638552),(874,990909029768437893),(878,1062975419631042662),(883,1703885830812074789711195846787076),(885,1139536613565079654),(886,1139536614571647020),(888,111225344837136434384445481),(890,3383679),(891,11363433064927097757716),(892,309520677302442764093006250013),(893,1053963823135424608),(902,9445872497398072647721),(903,2072757),(908,10268835942),(912,111225344864159682825396265),(914,14228324438),(919,1085473624880783456),(920,10920981455572109205545),(922,911200342216918585003840700457),(923,76170960707363512788156512),(925,1031444174589943852),(930,140751716122676),(935,16040943828),(939,8892384613399527071949),(950,9445872502353728020576),(951,1031445275242733716),(954,4624914314597244848159721211265069),(960,348489190615015498512782893624681956810780),(961,8855504634400983613484),(962,77380144848955214816215136),(963,940904556003994820404514365500),(964,59243416382305122873606277),(965,1135006066506440744),(966,106115020128300),(967,131955623329817),(968,140753663172789),(969,16980123829),(970,1139543212245418086),(971,16107864176),(973,1581237),(977,1445712661769125924),(983,1085497267937640550),(989,11806425149670160670752),(1000,116555816706132),(1001,1896077572308312105),(1010,4612154448317998604333),(1011,107598567396306946577735716),(1014,10537271340),(1016,132506922565676),(1020,125351372701737),(1021,983017480915942727563134345222),(1022,206725232009241),(1023,12617900076),(1024,1139539909347999788),(1025,309521885896220999688992956457),(1027,120960573808661),(1028,1081446),(1029,99516809379884),(1033,633898146455026634789252546656),(1037,1032479775533247787902085439517),(1039,71334187369106840199864364),(1043,77380144776882227078021216),(1049,1153060607123488864),(1050,974951),(1052,15771869228),(1054,15772123180),(1058,1031441426146566246),(1059,132506990714982),(1064,132503030710316),(1065,792721501052207148),(1066,106113140572204),(1067,1245281),(1068,125906229338214),(1069,1153060607123431520),(1070,1638497),(1072,13221798042),(1073,3088693),(1074,309521885785355860172880551948),(1075,3121529),(1076,51176981730981642758366302125848461318),(1077,4612235522460361752636),(1078,139100368904345),(1079,3449141),(1080,309517654655852345188011122724),(1081,1153060608667033781),(1082,13134969080324750639205),(1083,106113610752044),(1084,15301640277),(1085,3547457),(1086,3481957),(1087,1053959424484835392),(1088,762647535842285814455130685465),(1089,257511175429753319072771342344),(1091,4353900011494989856800),(1092,3416445),(1094,309521885896220978797466722345),(1095,9335137999113652961332),(1096,11363649245956354228265),(1098,119857371897885),(1099,72846488539933673256247398),(1100,107605761649013688889679917),(1101,14228324376),(1102,1139543212782493909),(1103,11363464594523139973161),(1104,103915996053532),(1105,1085496718383685734),(1106,1711498158918287420),(1107,3547445),(1108,7858997604460198592536),(1111,10537173036),(1113,15369412773),(1114,96718234826097956214775833),(1115,15369281580),(1116,3449209),(1117,1351829),(1118,131951596798049),(1119,139102516584601),(1121,15369412756),(1122,125908377051289),(1124,1139527816666587289),(1125,16980025508),(1126,16980418741),(1127,15369412652),(1128,59380540940324),(1129,14056927951404959334448),(1130,1062975420436349077),(1131,486445391383273517),(1132,130307497607212),(1133,1044961021389742124),(1134,70730314890238215982940224),(1135,10940031020),(1136,990878239953158188),(1137,8412440461270913384512),(1138,1139516821214535776),(1139,66498742345054909335502892),(1141,1135012663307706413),(1142,1135012669683114037),(1143,1139536612960788524),(1146,3416421),(1149,1474679),(1150,309519165960714326864380264496),(1151,4353900011494855540768),(1152,14020097521898190503981),(1153,16107372656),(1154,16107044889),(1155,17181450428),(1156,117110941622374),(1157,19647258416743740181053460),(1159,974888),(1160,103366240927788),(1161,1053962173867958469),(1162,62125964107817),(1163,8117414157133615931436),(1165,14227873876),(1166,531481387657101348),(1167,524924964405674022974077181981),(1168,14020097521897922011165),(1169,12148056108),(1170,111225861386506744732852297),(1171,1062977070777934025),(1172,1044961022262411308),(1173,140754468773932),(1174,96718234826097956483211289),(1175,1711436584052031539),(1176,9445872493003784486956),(1177,881506399428733672723933732909),(1178,1139543207412662325),(1179,1711437685778645052),(1180,9408979020803512442924),(1181,4685981958111746170921),(1183,25233973352),(1184,1139541012483276900),(1185,132504104607902),(1190,15975348771333997961257),(1192,1085496718383685828),(1193,1058473471150161964),(1194,140754468479085),(1195,1139516820744773728),(1197,140754603090155),(1199,1153060607593291957),(1200,1026926272452075557),(1201,1139531666635063340),(1202,8744788135112648163372),(1204,66498779238544706290884652),(1205,11363757328498919055396),(1208,139101174177836),(1209,1153060608599924780),(1210,12953493548),(1211,1031441423663276076),(1212,106115019145256),(1213,139103926198368),(1214,1139536063003795501),(1215,517282369415833396300641252732358625533958),(1218,117110135390236),(1219,117110606307481),(1220,14020088513050473963580),(1221,6936791007368508350508),(1222,105559626424384),(1223,65969186582499912540895320075426480134),(1225,89464680070535919931039752),(1226,1062975420436095020),(1227,103366240968748),(1228,131954818023521),(1230,72543666613562225063198748),(1231,117110606307372),(1232,1139531665762648108),(1233,3088753),(1234,12147990572),(1235,77380144857966264442232928),(1236,2576158204947540066547380898734086),(1237,125906229370924),(1238,1062975420436652134),(1239,206716105793577),(1241,1697925786243924028),(1242,1080989263283986477),(1244,16980025497),(1247,990909029500231842),(1248,1245269),(1249,206716709773398),(1250,1044956623343788230),(1251,109958746939432),(1252,12080390196),(1253,1638485),(1256,77380144830936419401334960),(1257,572025879401398364),(1259,309519165702405851792168788000),(1261,1139541012484030508),(1262,1711437685778513980),(1263,12617547820),(1264,314474553079782138634568048681),(1265,14020912673430744506413),(1267,1085473624880955488),(1269,1139527816331042860),(1270,139102516584492),(1272,109964048375872),(1273,206716709773353),(1274,15496341444356620484656),(1275,9445818454209255964768),(1276,12147916844),(1277,9482770507293168246837),(1278,14228324436),(1280,8032775075259204157895983390801980),(1281,1085497267937132581),(1282,16912449621),(1283,14228652096),(1284,131956697014313),(1285,1153060608197369952),(1287,4685981958658280759337),(1288,13208400242012188368997),(1289,1612358493171146853),(1290,138552693424252),(1291,25233858663),(1292,8043735291420029780052),(1293,11806425149670160572433),(1295,1153060608398893261),(1296,125905155670060),(1298,77077655081078384784834644),(1299,132504103944253),(1301,71952923294185351015167006252420333574),(1303,117110941851692),(1304,1153060607593250925),(1305,933444572279579254039859404806),(1306,1062975420973621412),(1307,14093884496544566927422),(1308,132504104607897),(1309,12080291892),(1310,1053962173263806516),(1311,9335119980317432512564),(1312,1711489362959507516),(1313,13134568225872584024105),(1315,132504104640608),(1316,1053962173263904832),(1319,567626381255116420912903852094673220083748),(1320,1139539913710731452),(1321,1153060608667132000),(1322,132506520756425),(1323,14093884496544566927454),(1324,126035128849273409797201961),(1326,128657491853352),(1328,563006585048506404),(1329,266418961505873197272572776792110089450380738525593606),(1330,125905155424300),(1331,563006585048571949),(1332,4686036001307274682413),(1333,72846488526425073732788249),(1334,911213333594110427042786172969),(1336,106114550341728),(1337,99516809379901),(1338,106115557138460),(1339,732936974936168073359843041321),(1341,9335011858738245173344),(1342,106113140523052),(1343,9335119974267567374380),(1344,1153027620096704561),(1347,37783285762968656699195421),(1350,1053962173800874068),(1351,1135035763589218428),(1354,89464348029139843910148101),(1357,140754602418272),(1358,4353900031286400360489),(1359,38387564191841479215652905),(1362,15532721522146049073188),(1365,9482653343878499565664),(1367,11806488200064943906857),(1369,1153054008711487641),(1370,16107044961),(1371,4686036001857030553645),(1372,933445177628094913627862581308),(1375,37782658398018768581427229),(1376,983017480915942727563469889542),(1377,14094388902452215595102),(1379,846776246015983644),(1381,1153060607592071196),(1382,10920940921527000735785),(1386,309521886228275893918706802729),(1391,309521886228302930912586891324),(1394,125906229338245),(1395,314474553079809162984064254000),(1397,37782916774043986845630496),(1403,14631313578),(1407,72846488485888830138253452),(1408,62871559102898838361587865),(1409,119859720831134),(1413,1153060607526346940),(1415,111225344864155832655675433),(1416,626466878925315149982148763668),(1422,103366240927781),(1426,1607853793696514108),(1428,15237582629114894729310),(1429,1711436585461702716),(1430,13577312601638340780073),(1432,1139536614101909668),(1434,10920981453922841788457),(1438,881506399244266231986502672420),(1443,1711436583984922653),(1444,1711436584387829820),(1448,10920940892388331888657),(1450,1711436585058664493),(1451,25233776681),(1453,14295670941),(1461,881506399096678750456002289700),(1470,572025879401398332),(1471,207996898847158477818741964804),(1472,130304745758765),(1475,1711436585059000380),(1476,11363649242107258019859),(1478,11806425149670295044137),(1480,13221798050),(1481,14020097521897922068509),(1482,1135012663307706397),(1483,954846687443263509),(1484,27918131241),(1485,1269912),(1491,14227406873),(1492,14020097521898190544941),(1494,12147990681),(1495,14020097521898995851309),(1499,14093884498194169970782),(1503,109963243167796),(1504,9335106465120168443968),(1505,16980123800),(1506,69825498701864),(1509,13422567464),(1510,117108861280405),(1516,1950115816477630500),(1517,69218825407645030770286653),(1528,1540199),(1529,119988322805682997972582406),(1531,14610253696477514235920),(1532,131945757810733),(1533,14020088501504527933500),(1537,14698381469),(1540,14093884496544902397999),(1541,327705),(1545,21103786607843360405955800021114101766),(1549,11806208965891655467037),(1550,15385147558008749203476),(1551,1711436585864364092),(1552,140754468577468),(1554,107599010140684363212816420),(1558,109964048474176),(1561,1080962870977921073),(1563,4686036004056255176757),(1564,1697914237344882724),(1566,125358553505876),(1573,125356406022196),(1574,131956697071721),(1578,117110136389781),(1579,14020088511401206521916),(1581,15495828037297970651196),(1582,1711436585059000412),(1584,131954817966121),(1586,14020097521898660306997),(1587,959354691828981893),(1591,16912449655),(1597,1736801),(1598,1053968221517553861),(1600,116560312934452),(1602,990909029500076180),(1604,125357748199465),(1606,16979828890),(1616,9298113881829370470453),(1622,15705219276),(1623,7464758664006427647793953608433680),(1625,309521886228302930912586727472),(1627,1736859),(1628,905319193217540233),(1630,11678195856),(1631,720660062952104069),(1634,89070979195029),(1637,1031445275242340485),(1638,1085495068914786505),(1641,4353900008745606610964),(1642,905311496300560529),(1643,106114550341785),(1646,117108861247637),(1648,11806208974137992650769),(1650,4612194980714644938788),(1651,206716105793637),(1653,206715770150965),(1654,72846340952473034549690432),(1655,990909029500002437),(1656,10920940921526195396616),(1658,13134644787066249257001),(1661,1085497267938042057),(1662,25569321001),(1663,794664),(1664,11363487112520941248532),(1667,12885426201),(1671,9335137999113988702248),(1683,11806353092075317469213),(1684,206716105695273),(1686,11806479210458210877469),(1690,1139543212782469324),(1693,139104396091610),(1705,954825249047191601),(1707,9335119974268372779052),(1712,1603406818917769252),(1714,14020088508101261893661),(1717,257522055946651336867326459912),(1718,8412706206640988389517),(1720,1135006622973657132),(1721,49186790657690541945617042262533996548),(1722,696360),(1723,13134568225872583958569),(1728,13208400242012188368963),(1729,815235648146702364),(1730,8412580088255745622053),(1735,1080963427445112876),(1736,11806353092075653038109),(1742,8052879221495280078494403580338182),(1743,9298212967625222496380),(1751,4686036004056255012893),(1753,111225787599528249327460393),(1758,237708971094869580593655521284),(1759,13135149190224514818089),(1765,128658230124741),(1768,176479536029737),(1769,206716105793621),(1771,1135024216971124789),(1778,96718234970215893875105821),(1780,117110606307493),(1781,77380587593322185016901684),(1784,103915995889692),(1788,140754468831293),(1796,109961364021272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120219acced0f91 0x12240ad8119199a 0x1ebc12e88a4869b 0xd3423e4367884e) (w 0x228c229434d8232 0x56c232811887bf 0x2022220c4890936 0x1cf40a6845388fe)) (q (w 0x1e1c37788b90ffa 0x33343d8878304ba 0x1104493884506f2 0x56c08c8335069a) (w 0x674256849b0952 0x212a1a6c4890006 0xde4131c94104c6 0xddc3294441924e))) (q (q (w 0x13fc0de82cf0a5e 0x1fd426785e70f2a 0xcd41a6844118c2 0x1294254815b0232) (w 0x67424484ad0936 0x11bc2978dca8233 0x67627d899482b7 0x2219acb5b0071)) (q (w 0xb9417d434d99de 0x11060c88b9085f7 0x10aa134c2690071 0x41401c44658192) (w 0xdde1bb856c820b 0x7ac12583c701c1 0x28c37b40e18192 0x67e015819e88fb)))) (q (q (q (w 0x280223fc1691815 0x222404e802d131e 0x1b6407c86b5114e 0x16542c086d70dc6) (w 0x34c246844f00ee 0x77c294407784a6 0x21ac2528c0a813b 0xc320efc25301a6)) (q (w 0x1de03b81df0b2e 0x1dc07387130149 0x1de1d683af0742 0x17140f783070005) (w 0x123404e83b30542 0x1afc107830b01a2 0x8dc118832f125e 0x23d44448691131e))) (q (q (w 0x1b6437a887b114e 0x139c12986d70dc6 0x18a4389847f09aa 0xa5c115807709b6) (w 0xeb41d083af086e 0xa03bc3a901a6 0xdbc18385711586 0x16542528772813b)) (q (w 0x1de06983a100ee 0x1de03b83a10fad 0x12d44a887570641 0xa052c3790592) (w 0x2a6c42840d18bbe 0x4220efc5df0f0a 0x177c00182d11316 0x1e9c13687970e8a))))) (q (q (q (q (w 0xc1e4668822841f 0x76449a83731299 0x1654371861b0072 0x1c4414b83070f4e) (w 0x46441185870faa 0x1740bd41d98b82 0x24c401b89fb0bda 0x24cc1d78993152a)) (q (w 0xa5c49a80e70412 0x229c36f80491046 0x5a436c88f50c7a 0x1b8c30d8039103a) (w 0x170408c85870b2a 0x1e9c0ec87110faa 0xc94194846a80bb 0x7641d68048860f))) (q (q (w 0x208c465805c864b 0xc943498a9f1246 0x76440e805d04e2 0x6c4265405d9046) (w 0x17602e877083b3 0xc9601c8273122d 0x23fc148811b0a3e 0x16b41e48d530536)) (q (w 0x123c271887b1112 0x165443586e30db2 0x17bc3a282530fa2 0x1f5438882970a8a) (w 0x165c2d085870b82 0x192c3b8432980ba 0xc942c3891e86e7 0x1b6444485ad0792)))) (q (q (q (w 0x165447f811b0b2e 0x1dc2192c05d0b0e 0xc942ca86e3129a 0xd82192c5870212) (w 0x2eb426c8039168e 0xa4419287a7119e 0x424388829b11fe 0x1b8c43d87d5091e)) (q (w 0x1b6444485ad0666 0x1742cb886b0b2a 0x7ec3b843258b0e 0xece13988e686c3) (w 0xe41eb8373041d 0xf2419283610766 0x21ec45388890b5a 0x1c442ca86e30db2))) (q (q (w 0x1742cb85870faa 0x1dc2192c1090652 0xc962e083250232 0xca61298bdb0f4d) (w 0x17bc2a285f1041d 0x1742d085c10e8a 0x29ac01c4361852e 0x16b419983610ce2)) (q (w 0x21ac43d8889099a 0x46437186d9091e 0x1d142f787710ffa 0x1f5438882970f4e) (w 0x165c2d085870b82 0xd8602e8329064a 0x367408f84ef110d 0x123c43d88a70252)))))) (q (q (q (q (q (w 0x17043fe81190dc6 0xc941b087710b0e 0x1c443ea805d0652 0x161c12b87748233) (w 0x83c02e8119103a 0x1d142f885ef0a8a 0x46440e804900ee 0xa5c2e0805d0b42)) (q (w 0x199c4448c568093 0xd202ec8b511fe 0x208c1398939107a 0x12400181690a56) (w 0x26943d341198a8a 0x1dc440e8119023f 0x8dc37382308233 0x328401a89388253))) (q (q (w 0x165437188a70252 0x2406981690016 0x4643f888df023e 0x1f54388829701c6) (w 0x207416880490006 0x73a01ac771187a 0x208c19781198756 0x1b6451988a711ea)) (q (w 0x5a412885950dc6 0x47e3ea871101a6 0x2d1c5c38bfb00a5 0x1bcc2cf859480a7) (w 0x246c2ef420f8dc6 0xe408f83258e8a 0x20740248003006a 0x265a01ac771187a)))) (q (q (q (w 0x12443d3811f84da 0x207416887331046 0xa5c01a87970ee2 0xd862d0856a85a3) (w 0x34c1b9c65b135d 0xb4410483610f4e 0x1dc401a8797103a 0xb464368038806b)) (q (w 0x208c2ed85251a4e 0x34c40187a70e8a 0x13c44d785790af6 0x12400187d30cd2) (w 0xd440e8203093a 0x93c14c859486c3 0x1dc214cc49d01a6 0x299c3a2436186c2))) (q (q (w 0xc0e785df1046 0x1e5c01a881d0092 0x1764411447f86c2 0x11fc2ff8a610e8a) (w 0x1e5c02480030e22 0xd43b8816506c2 0x12416a447f903a 0x95c3f2832485ab)) (q (w 0x30f423f82d51046 0x12400183610f2e 0x199a01ac035103a 0xa16acde500e2) (w 0x253437143258ba2 0x82425380d30b2a 0x1b74430846e86c3 0x175c28d8551099a))))) (q (q (q (q (w 0x1a1c25883c3078e 0x1b7c30e84a90412 0xd40698771135e 0xf3a23fc0490006) (w 0x22dc25886dd12a6 0x1b8c31e847f0e62 0xd43b889af0952 0x228a1e7c0d30d0e)) (q (w 0xf3c3cb86870962 0xf0c15b447f806a 0x1a1c52a847f151a 0xc01a83cf0f2e) (w 0x12a41e042b78092 0x9bc01c43c183f6 0x1e9c42c89fc84df 0x207a15bc035056e))) (q (q (w 0x24287805b0122 0x71c41c87ed151a 0x237c51088df04e6 0x208c17b88ce80b7) (w 0x1d142ef85db0f2e 0xc3ea87110f4e 0x24615b80350092 0xe446f8cc500b5)) (q (w 0x1f5438882f700e2 0x165436c8091006a 0x16e15b85890936 0x2441fc80850765) (w 0x162424d85950dc6 0x174c2128a8d056e 0x16c3cb85df12b6 0x1fa20e3c0490006)))) (q (q (q (w 0xc2c26c839f03be 0xe45a38ac10606 0x2a341918501038e 0x20644ad85d3084a) (w 0x222402d87970bbe 0x165437186d9114e 0xd43ea87110652 0xadc24d80910b12)) (q (w 0x289202dc0490006 0x282c2e885d30e9e 0x9cc01c40918bb6 0x208c02d8010838f) (w 0x12400180350122 0x2862008c2b70ee2 0x90c60184030bfa 0x93c41180390f4e))) (q (q (w 0xd4126832904aa 0x227c113800e80b7 0x49c43d88a70c7a 0x1e9c2ca88ff0dc6) (w 0x442c487d50e22 0x3e0fd82b70936 0x1ccc0078bad01c1 0x1dc4008805b0d4a)) (q (w 0x9b402a400f856e 0x42c14a405b9356 0x19d42d881f5010e 0xf5c0938d910ce6) (w 0x21e5a4841905aa 0x208a048c27317e1 0x229c3068889010e 0x1b6412886c510f6))))))) (q (q (q (q (q (q (w 0x165401c80550dc6 0x3c02d87a70122 0x1f5438887710936 0x162401a80490006) (w 0x23fa007c011056e 0x462c4849b03f6 0x3a01ac5d30005 0x20f452e40498746)) (q (w 0x16e18c875680ab 0x1a72043c1b90495 0xda2048c0a7013e 0x28545e6800900b2) (w 0x94401c824f11be 0x1ffc03c409f84a6 0x27c41e841c814f 0x94450a824d06fa))) (q (q (w 0x20e204fc253049e 0x3861288039049e 0xce40e4833d0051 0x2384121803f1b3e) (w 0x331400480590fda 0x384014c03911be 0x94c127824d013e 0xe4646803f84a2)) (q (w 0x37432e409f84a2 0xe401f824f013e 0xe4127883904a2 0x176c001403f84a2) (w 0x3861fe89a0813f 0x3840dcc83d0641 0x20a20efc3790d8a 0xde446c824f8742)))) (q (q (q (w 0x94e03b882e84a3 0x20a2128c3a104a2 0x94410083a104a6 0x23641004251886e) (w 0x77c007420186f2 0x3c12882538752 0x37c41742518752 0xe84128820301ce)) (q (w 0x94603b8297075a 0xe840b78253105d 0x28c01f82511216 0x1aa2128c0770246) (w 0x93a129cbaf0406 0x1ffc09a425184a2 0x9cc46f800912d2 0xea400783ad07ea))) (q (q (w 0x1dda128c2510072 0xe84417427386c2 0x39c1d680df056f 0x94412780770532) (w 0x26c5884077852e 0x37e1bc83f30ede 0x37c15b85690ee5 0x10dc05280e70402)) (q (w 0x3c01f83ad0742 0xa03bc0770752 0x22dc21340df884a 0xe405e88ae81cf) (w 0xe41fa838e8403 0x4d609a803884a3 0x28f2055c6510155 0xb5627e82870a22))))) (q (q (q (q (w 0x25ea15ec2bd06a1 0xc0e2dd85b909fa 0x132a191c1cf0f2d 0x107c2d8432989f2) (w 0x1efa1a8c3c907ea 0x1b40074361801e 0xb86170800e80db 0x98a1b4c28108ed)) (q (w 0xfc0e1426388b2 0xf0e0e785128767 0x24721e7c03f1719 0x9b44c543f58b12) (w 0x100e12e87e484db 0x267220ec5970b8d 0x137c1e2441f8436 0x10960bc8928878b))) (q (q (w 0x1bc223bc4a10e41 0x1294180447f8942 0x81e15782068603 0x23b2117c25b045d) (w 0x125c4f041f183e2 0x62e2f4818a8903 0x2202247c2551259 0x16341ae449180ee)) (q (w 0x11462c3845086bb 0x2721a5c4a90695 0x5a4527409d8966 0x129e2ee8002892f) (w 0xa277c5d90005 0x14cc00145138bc2 0x147e29880028a3b 0xa294c5370005)))) (q (q (q (w 0x14e4001452b8a7a 0x14c62f180028a5b 0xa214c4290005 0x175c00145338baa) (w 0x10b62e0842c8007 0x17ba29bc5c10a81 0x170421745398b82 0x14f62e085f2885f)) (q (w 0xe206dc0db0071 0x37401c40f781ee 0xffe1ff803881bb 0xe202fc05f0071) (w 0xa0c01c40b18162 0xa2614480388507 0xe2200c4010071 0x4f401c413f827e))) (q (q (w 0x50e0a18038827b 0xe205dc0bb0071 0x2bc01c40bd817a 0x16602c8038815f) (w 0xe202bc0570071 0x4c401c41338266 0xfa61f480388263 0xe21fcc3f90071)) (q (w 0x51401c43fb87f6 0x3fe07f8038828b 0xe2081c1030071 0x40401c40fd81fa) (w 0x18607180608073 0x101a080c0e30815 0x38c0a8440781c6 0x38e071828c82a3)))))) (q (q (q (q (q (w 0x22146c51b0a65 0x2ec004440b815e 0x26602b80988177 0x3621cbc3970f81) (w 0x202429fc041015e 0x150e06e80fe8a83 0x355a2a7c51b0649 0x88c122455586f2)) (q (w 0xf2440d801e8447 0x15b60e381ac8ad7 0x277a128c0b304a1 0x14841924585817a) (w 0x2f400445938a36 0x167e29683248b37 0x168e25480d319a5 0x1ee4350839506c1))) (q (q (w 0x5640b4839f0f8a 0x11822d1c7c10b46 0x31f452885a5832a 0xfcc1c783790eda) (w 0xfcc6ab83548b57 0x170626283248b5f 0x16ac3e282ef0b5d 0x168c04d80d306f2)) (q (w 0x12140d745ab86fa 0x259400488b708e2 0x9441bc8ccb18fa 0x1b643e28071003e) (w 0x1f2c2b489af0386 0x34c3db87090b56 0x1f2c038810e8387 0x165436c87b70e12)))) (q (q (q (w 0x16da2d5c0d30952 0x31f427c8a510b4a 0x30b22d2c379071e 0x16945e084f9135a) (w 0x70c2d585a30136 0x5a44c6832e8b4b 0xdf438485a50f8a 0x1b6447a86e3114e)) (q (w 0x70c06984a90b2a 0xcbe39884608387 0x1b621c9c1c30725 0x2ae06989af0156) (w 0x15b402cc0590011 0xcbc3e288990b4b 0x18f447a8277020a 0x165437186d9114e))) (q (q (w 0x1f2c1fd84a901a6 0x2a41c981410156 0x168c04d81c306c2 0x73a0e1c7b70e12) (w 0xbca197c7c905ea 0x1f2c3e484a516fa 0x2945034393865e 0xbc45be84ad0f72)) (q (w 0xbd43e4832f0f96 0x1f1428084f31492 0x13340e187c90726 0x12941dc893e8a03) (w 0x147406d842c8773 0xc5c19b844901fa 0xdfc01382d70682 0x12bc0a087af08de))))) (q (q (q (q (w 0x1c1be82370136 0x229c3e4878105ce 0x43c28084c90dc6 0x280c0e1832f0f96) (w 0x9e0e187c90a02 0xde463e82e301ad 0x9c1b0825119f6 0x43c28087c9095e)) (q (w 0x412013c1c3065e 0x27dc2748249038e 0x2cc128801f0726 0x43c0a087cb0f92) (w 0x9c3e281c3065e 0x9c1518360804f 0xcbc3e587c9021e 0xee417940278386))) (q (q (w 0x109a07ec7090f6e 0xd845aa899514ca 0x16b41ee83db0616 0x229c4448ac1168e) (w 0x1edc38486e30db2 0x3f43e282f30b2e 0x1f2c3e48501004e 0x1ee2087c1c3065e)) (q (w 0x16542568a0719f6 0x9c07e87c5021e 0x1f2c3e480d30a02 0x2922013c1c3065e) (w 0x12bc02d837902fe 0xee43e280fd940e 0x43e3e487b70e12 0xe40e2c1c5048d)))) (q (q (q (w 0x3f43e442a381b6 0xe1443440fd8386 0x222411b8b6b0b5a 0x1b8c36c88a711ea) (w 0x1f1425281690b2a 0x1edc384810f01fa 0x3442cb80cd01a6 0xcbc3e580270f92)) (q (w 0x1ca2013c2f50386 0x43e01380fd9a0e 0x576371863d02b9 0x70e3718a2b0db1) (w 0x269a16bc3a906c1 0x73c3e543178966 0xa0c2de432f8f92 0xeb403d863e866f))) (q (q (w 0xdda03dc1cf0bce 0x13fc2578a1f0a5e 0x2cf20dec1cf037a 0x1ac21a0c5e712aa) (w 0xdde3e587c504c2 0xdfe39f86b10e71 0x279c21e85290a65 0xc821c9c5eb055a)) (q (w 0x1b2178c0d105e2 0x1a0470443b984aa 0x1462798050884f 0xc9221ec1cf0ef9) (w 0x1464262844981a2 0x21c2264c1cf0686 0x13dc19044ff82de 0xe9c41144c98992)))))))) (q (q (q (q (q (q (q (w 0xef401a45018fea 0x9840b885948b47 0x1df43bb87670ed2 0x16be4d9859482e3) (w 0x291c3d445cb84ae 0xd0c02884c88b9f 0x3a028c0d10b46 0x168e08484c98752)) (q (w 0x1f022e8c25900d9 0xd841ca848305c2 0xe5400385ce8ba7 0x174c14b8483187a) (w 0x22e449f83bf0686 0xf242cb85a90dde 0xdaa241c051099a 0x39402784110776))) (q (q (w 0x358411b84bd0042 0x10ec28c8a710382 0x86c10b83e304be 0x291c4e88c4b03de) (w 0xd0c0e785450bd6 0x1ba437a83bf0b0e 0x1abc3798621114e 0x1bbc45c893f0912)) (q (w 0x13341e485970b52 0x2941b7801f00a2 0x43c3b3404f8906 0x1da433f877681cb) (w 0x1f6c30d410f8e06 0x13da0e0c4a50e2e 0x85e19087770602 0x70612f80e50382)))) (q (q (q (w 0x13dc1d083110c89 0x122425283211052 0xeec10b87668777 0x2941b781c11896) (w 0x1bbc45c893f0de6 0xf8c26685970b52 0xefc1a180a5009e 0x16a437788b9127e)) (q (w 0x14426683c90b2e 0xfda027c483003e 0x24fc027832109e6 0x165c2d486ef1172) (w 0x1441a184cd0792 0x1abc59e404f877e 0xe7c417421790de 0x13c0e787f50687))) (q (q (w 0x8422f872e8777 0xeec2f5836f029a 0xfde15b873e8777 0xeee02781cf0776) (w 0x2a7222fca051045 0x1f2c3be8587094a 0x98c16c88410776 0x151402883bf009e)) (q (w 0xbc16d4051839e 0x98e0e78a04805f 0x1cfc16cc1cf056d 0x120e00283bb839e) (w 0xef44a1842d0725 0x146630d86e28727 0x133e2c384cf1351 0x21042d4c4a50ef9))))) (q (q (q (q (w 0x174e12481048b9f 0x9b22eac24d1221 0x9bc11e426d959a 0x18f413683f68baf) (w 0x173c3be85950dc6 0xb82136c5871082 0x93c08445cf917e 0x141c29e45d98b9e)) (q (w 0x176e1d681088a0f 0x21d22eec26d0b9e 0x75c120838f0602 0x306c3bd4241817e) (w 0x9044f58123091e 0x1b8c36c887b11ea 0x73c2ec85cf0212 0x9c422a84cd07e6))) (q (q (w 0x12743bd424185c2 0x73c1208d290b2a 0x9b42c385d90bba 0x9b605f823c8483) (w 0xe7c41442718512 0x2c2c4ed448f8fde 0x14f20f4c0e103d2 0x33fa2e7c5bb1a76)) (q (w 0x173c2df45d99a52 0x173e200837904ee 0x161c2ec85190ee5 0x173c1cd87d70e26) (w 0x9041f789c9052e 0x141c0f4451985c2 0x258a283c6c506aa 0x177618285cf86f2)))) (q (q (q (w 0xdf42efca9f0ec9 0x4b6362812c8bc3 0x18a417087ad0bc2 0x6b22f0c297039e) (w 0x28243bb45e38d8a 0x242f182990bcb 0xa5c03b864519de 0x17b617081cf07e6)) (q (w 0x1b8c3bb843b17b1 0x80c14c85ed0b2a 0x191467780090bc6 0xfcc31485e100ee) (w 0xb8414b8519039e 0x4b228cc2410b0e 0x9ce17087ef04e6 0x29ec65682491001))) (q (q (w 0x2405b86d5071e 0xa5c03b864507e6 0x9cc14c85e305c2 0x9ce14b81cf0c52) (w 0x16ea0f4c6c503d1 0x217413945e184ee 0x187424f85de84e7 0x127e2c385950dbe)) (q (w 0x127c0f4853d0259 0x1e843d682e106fa 0xa5c31482730cbe 0x127e20085dc825b) (w 0x1e822e9c5d304a1 0x1464139812d0232 0xaec0e141198482 0x5a434a861b0252)))))) (q (q (q (q (q (w 0x1b8c4538077007e 0x161c2ca86d911ea 0x21043d985a90efa 0x90408c871d0fc2) (w 0x41208cc2e106fa 0x1694082412d9ada 0xda400f81470483 0xaee254877c84e7)) (q (w 0xc921b4c5310559 0xab228cc51d0a26 0x32fa10fc21f0a26 0x5240c88009016a) (w 0x13c467340b58e32 0x13c603b862c8293 0x1cda2d2c51f0649 0x17ac01045a987ca))) (q (q (w 0x122429d45dd829a 0x278c3f8453b8dde 0x1b6444486e3114e 0x59c6fc80e48bbf) (w 0x1f142ef87cb09ea 0x14bc5d481d889eb 0x1b644448c65099a 0xd3600f834c83b3)) (q (w 0xdbc1a681870fe1 0x1ddc64487f90736 0x151438b87db0322 0x34c08c859505c2) (w 0xe6c18087f08bbf 0x1dcc06985df0b2a 0x1dc32285df1a52 0xa742ca45df81a6)))) (q (q (q (w 0xa762ef87c501a6 0xd3464444f589ea 0x1ddc3258419010a 0xb84453887b0322) (w 0x1fc43ed8717007e 0x1c5c3ed8ab900d6 0x19144ee833303b2 0x46403b803f18ca)) (q (w 0x1b8c36c888909ea 0x1ae25e8545053a 0x2cc0a081c70481 0x1b424587770c36) (w 0x2224371803f0892 0x1ce43ed87170db2 0x36c12241d980ee 0x8b2170c1c7053b))) (q (q (w 0x16e42dd8c2109fa 0xcce058823c845b 0x3202cc0590209 0x321a6c0b1017e) (w 0x14742ba400d823e 0x122464483e306de 0x2e44fc411f81a2 0x3601e800c8893)) (q (w 0x175a13dc53f04f5 0x9bc4c3434d869a 0x13d65c08242897b 0x1ce207fcb9b01fd) (w 0x2aac2d2424f849e 0xfc41f28321107e 0xf043bb453f87de 0x1c5c414858b0a7e))))) (q (q (q (q (w 0x21041be800d0fb6 0xc4229fc3ef07e6 0xf8c5048c8906de 0x22e42ca84890eee) (w 0x14fc2c389dd0dde 0xfbc1f98841049e 0x341a682550792 0xc7c0a98b90869b)) (q (w 0xd3429fc0b9047e 0xd341d08738869b 0x21e4007434d9052 0xfec2dd400f869a) (w 0x3c0ee87c4869b 0xaa41098a708baf 0x209c6444213854e 0x268c35c45df8936))) (q (q (w 0xea4136881c8bc7 0x17b600787c514ea 0x5dc50489b51b5d 0x8ec01280090eee) (w 0xeb42f58531047a 0x17b400787c50bae 0x9e44da8b7c8477 0x14c411d824d0bd6)) (q (w 0x3c3e285d7075a 0x175c1d685eb0bca 0x41211dc00f0f8a 0xaa21ffc3ff00be) (w 0x175e2898a75027e 0xcca2f2c5131565 0x158c3e2433394ea 0x2e41634563801e)))) (q (q (q (w 0x8ee11d87390ac6 0x241a1aec35d0aad 0x1f1213ec27d094e 0x8ec420800f12fa) (w 0xfec19b400d801a 0x335c0f382a6801f 0x79e5e1826b0552 0x91a11dcb0b0641)) (q (w 0xe606e8039039a 0x283a0e6c9710e71 0x20fc3d687771412 0xeb40e64337801a) (w 0x129c19b81e70bd2 0x8b20e6c1e70bce 0x7343e28119013e 0x173a0f3c3050b42))) (q (q (w 0xc140f380490802 0xc820f3c1cd0f8a 0x28c42a8422d81be 0x1b1441e851b12f6) (w 0x82436f861d064a 0x27c06989af1412 0x16840e687c50232 0x343d681cf107e)) (q (w 0x1b1441943378eee 0xcdc0f480488aaf 0x37920f4c1cd0f8a 0x1ddc2b1c0d31ba2) (w 0xcdc0f48167107e 0x1eb40e687c503ce 0x21437141e7801a 0x34c4d78a0903d3))))))) (q (q (q (q (q (q (w 0x79c0e7883f0f5a 0x7360e687c5001a 0x79e1fd809f0bc1 0x7361f781cd0eed) (w 0x41219bc0b30481 0x2cc2e945858b0a 0x71c02c45cf803e 0xfa41fc81b88ba7)) (q (w 0x71c0d6840b0ba6 0x178603b87390282 0x214c151c2a30c91 0x210400687ad000e) (w 0x1f140a38093039a 0x17be2cd85d28bdb 0x17c60a38093035a 0x17b440e801f0f8a))) (q (q (w 0x178600687ad0bc2 0x3cc39c881d074a 0x4cc05343a58f8a 0xfb40dc45ed8286) (w 0xe941ff81ad0bde 0x6b42cd87c50126 0x17b41d287c50126 0x9120d6c7c50126)) (q (w 0x7243c443a5838e 0xce43ff824300f2 0x3dc2028009067a 0x174c1d280dd01b6) (w 0x1eb403b8739039a 0x71c2f081ad001a 0x1ce42b6840b0ada 0x343d681ad00ee)))) (q (q (q (w 0x71c1ff81b881ef 0x1ce407b80b306f2 0x343d681ad00ee 0x1e40e387fe81ef) (w 0x3dc098c13d0262 0x1eb40d680770e72 0x9a415440f7801a 0xc8209ec1470a62)) (q (w 0x111c0c680df0b4a 0xf0441f8aab035b 0x50443c881d003e 0x1c5c3e280770e72) (w 0x343d680d30fb6 0x1ddc07b81cd1082 0x4da0dcc3ef027a 0xce628981c984d2))) (q (q (w 0x7a606981e90b29 0x7a464483e309d5 0x1eb407b87c5058e 0x72219ec777001a) (w 0x15a441f81c98bd6 0x210400687ad0eee 0x68a1d2c0f7039a 0x1b8c31e82691502)) (q (w 0x177c3f7893f0076 0xea440e801f13ee 0x20fc2f583a50e72 0x210419e81470ad2) (w 0x10ec3bb81b9039a 0xfbc07b800d0f5a 0x167403886d881ef 0x1eb428e81d880e3))))) (q (q (q (q (w 0x68e0e68841001a 0x10a406f89131601 0xc9401a85290a3e 0x207417281b986de) (w 0x1ce436c81a30a0a 0x1c4555883f00ee 0x1eb40e6884101ee 0x123c38b87db001a)) (q (w 0x76621484148347 0x165408f821510a2 0x1ce4069848f0346 0x1c4555883f00ee) (w 0x1eb40e6884101ee 0x68e38b87db001a 0x222468080e903b5 0x23fc37186d9114e))) (q (q (w 0x7ec12f80d30b2a 0x13c17e844c81d3 0x47c1b7851d062e 0x10ec0748c8907c6) (w 0x1c441f8aab0346 0x1c5c3e280770e72 0x1eb40e688410fb6 0x3a63bb80f7001a)) (q (w 0x12cc18b804f0225 0x14127411f86de 0x1ddc0748071107e 0x73442087db0e2e) (w 0x3a607b800d0f5a 0x27420d1c52b0295 0xf241f289dd0a76 0x34c4d4424f86de)))) (q (q (q (w 0xbf453e87c485fb 0x3dc07487771912 0x1c5c3ed800d0f5a 0xcf421b8738867b) (w 0x1c4002883e867b 0x1ddc64482fd0f8a 0x73442080f701d2 0x1c5c3ed800d0f5a)) (q (w 0x194436c893e874b 0xcf41d2873908fa 0x343d687771912 0x225a19ec0e901ee) (w 0x111409c814b10a2 0x61c25585c50822 0x122c5a3836f099a 0x12245048c6513ba))) (q (q (w 0x1ce403886f30dfa 0x1dc206861b05fa 0x1f6c38b87c5058e 0x1eb407b825f01a6) (w 0x21040748597001a 0xe4a0c3c33d039a 0x238c0d380210192 0xdbc0c385eb052e)) (q (w 0x1ddc38b8071107e 0x1eb40e6884101ee 0xb1e19e87db001a 0x1b5c1e884ab1651) (w 0x104449f8b7d059a 0x86c12784430bbe 0x17ac2cb825f01a6 0x1c441f836f030e)))))) (q (q (q (q (q (w 0xea440e87db0e2e 0x3a43bb82c70e72 0x1eb40e6884101ee 0x177a166c33d001a) (w 0x1b644ee893f0792 0x11f443786510dde 0x17ac1638739059a 0x1ddc0c38071107e)) (q (w 0x3dc12f87db0e2e 0x734420800d0f5a 0x144c0cb400d81d2 0x361f7800c81d3) (w 0x339435683c903e1 0x15ba07bc1690b42 0x12e4428851f09ee 0x39421480df0642))) (q (q (w 0x7c0f88447031a 0x16843dc83a706c2 0x1d9c07b87c901a2 0xd820c3c00d0282) (w 0xdbc3c0844d003e 0x1f24068818705ce 0x1d9c0a0800d01ee 0x1e746f88ac681ef)) (q (w 0x307c20440f781ee 0x37c2d28a48830f 0x1f24068818d088e 0x342e7824d030e) (w 0x94415a801f0282 0x61c2e6879c832f 0x27da0c3c4e90ad2 0x65c0c387c901a2)))) (q (q (q (w 0xad423586af0dde 0xd8400f80b304a2 0x3dc2748961018e 0x5040068767094a) (w 0x1ffc170807881ef 0xfe441e8a3c830f 0x3407b83b307d2 0xa120cbc1410482)) (q (w 0x1e5c0e38197015e 0x10a405340af86fa 0x156402b835b088a 0x2a941e486cb020a) (w 0x136c10484a50d5a 0x37c40c340a79be2 0x37c458e80a6839b 0x5043cb80af0162))) (q (q (w 0x29e006837d01ee 0x24ba057c169070d 0x8c411b8047070a 0x1b6445388f51112) (w 0x34c01f85950dc6 0x2bc1c38285894a 0x234418640af801a 0xdd410e8576858f)) (q (w 0x34418681cd0972 0x2bc00682c7099a 0x2bc0588df1163a 0x32e404c8078815f) (w 0x10a442885730a52 0xdbc226802100a2 0x50405380d1015e 0x29e0ba809981ee))))) (q (q (q (q (w 0x166445388890cc5 0x21ac37186d907b2 0x5840b98ce70b5e 0x1e2c3b280d319ca) (w 0x127438187690b42 0x147c2b940af9b06 0x37c1fc80510642 0xdbc010844d0852)) (q (w 0x1a8c057402181a2 0x26405380210f2e 0x3dc0a0800d06fa 0x102412681968043) (w 0x23ec12882b50166 0x34010836103ae 0x29e0e385ce8133 0x7c0a080d113ee))) (q (q (w 0x102404c878a815f 0xad447d80af0c52 0x841b0825103ae 0x8607b85a1001a) (w 0xc4c058827b0471 0x26600684030eca 0x18e40a083a70ed6 0x3407b80210602)) (q (w 0xd8404c85ce832f 0x18e43b28313032e 0x3dc01083010806 0x2b2a010c141001a) (w 0x1df404cc09f07f6 0x65e14485ba81ef 0x1f2c04f830504fd 0x3be10480ee839b)))) (q (q (q (w 0x18a40e780af08bd 0x8ac069816901de 0x3401081cd094a 0x8404c8a04815f) (w 0x27c18288328133 0xd820e6c1d70f66 0x8405781cd0132 0xbba04cc02101ee)) (q (w 0x212c50280af98de 0x3de00680990042 0x3da0e6c54f0a8d 0x7c0d640f783ce) (w 0x3dc068826306c2 0x1d9207bc0210282 0x1dec0cb821d8532 0x1df404f81cf07f6))) (q (q (w 0x8404c80f70ece 0x3440d64021801a 0x3de29385948133 0x16120cbc1690509) (w 0xb8403c8057028a 0xd8400f81c70ffe 0x1cfa02bc0211382 0x23d453141ad8c2a)) (q (w 0x1b8c36c81c3114e 0x165434a872b0dfe 0x34c01f816900ee 0x8407e4239894a) (w 0x9fe252863884f7 0xa16144809f1065 0xa14057c0af1095 0x6b41d4836109e2))))))))) (q (q (q (q (q (q (q (q (w 0x84006805704fe 0x9fc0d682d904f6 0x84006805704f6 0x1d944c28ba680af) (w 0x1d9c010872300ee 0x6e43dc402180ae 0x3443e082e5073e 0x1edc38480710f92)) (q (w 0x3f406383610f3a 0x15e3ce825f01ca 0x8bc0fe8bf70aa5 0x164c560839f05a6) (w 0xde445387c11aae 0x1b2c3218a430d66 0x1334126821701ca 0x31c1b086611066))) (q (q (w 0x5a425287b70e12 0x73c3e4809f0f3a 0x76202bc0570f96 0x361435641b980e6) (w 0x16943e441d9801a 0xf241f886fb03b2 0x8402b8a070172 0xbbc2ea41fd801a)) (q (w 0x14fa10bc37d0812 0x8402b8a0703fa 0x162c10b41fd801a 0xf2418f87c1056a) (w 0x7f406887c903b2 0x8402b8a070172 0xd820ecc0fd001a 0x1f2c04f80c710b6)))) (q (q (q (w 0x34010805703b2 0xc94234824a80af 0x32444a8923018f 0x2e41bc81d9847e) (w 0xd840cb8a3a83fb 0x72e0b481ca832f 0x26bc10bc2630f2d 0xd840e586510db2)) (q (w 0x840cb88fb1476 0x65e02b8361001a 0xc3c23181e30579 0x21ec31e86af171a) (w 0x15ec37986ef1966 0x23f4092811d0af2 0x136c4eb85af0b62 0xf6c25283a70412))) (q (q (w 0x46c4fb41cb84b2 0x133402781ef15d6 0x147425983170aea 0x8c367411b86de) (w 0x32e403c82dd05f2 0x146c294814b08f6 0x13a435a88510ae6 0x2d5c2d786d7099a)) (q (w 0x6e408d8589089e 0x72c3cb89cb06de 0x8412c83db094a 0x8e006836100ae) (w 0x73450282870605 0x8c10b800d094a 0x8e0cb836100ae 0x3443cb81cb1409))))) (q (q (q (q (w 0x15c0108023013e 0xd844e0800d06c2 0x46e1f886fa8047 0xa4c3cf8a6d07d5) (w 0x10245c687bb061e 0x1b7c30e863d0766 0x2d1c371887b19c2 0x165436c8889170e)) (q (w 0x2620cbc259094a 0x10d40a5851f0236 0x65c31480d1064a 0x8c010800d11f6) (w 0x2e40ec409980ae 0xf7427385ae832f 0x2a9462d82ee8397 0xdf411f81591246))) (q (q (w 0x16520e6c0b904b2 0x363c2c58a590db2 0x3440e6823f105a 0x129404c80b903fa) (w 0x8c02b8021001a 0x7361f9853e8133 0x18f41048b350f65 0xa320ecc9af0dc6)) (q (w 0x133416a855101be 0xfcc41986610e1a 0x1b7c30e81d9013e 0xdf410489af05de) (w 0x16a44fb41d9894a 0x14a41cf814b0fea 0xc9406881cf0a3e 0x18a40e780d1105e)))) (q (q (q (w 0x26401188fb03b2 0x248a0ecc00d00ae 0x2e41be823f015e 0x65a057c545039a) (w 0x7341bc884b01a2 0x3404c81d9015e 0xaca04cc0230042 0x284428e40af8766)) (q (w 0x1b5c35a83250a36 0x18a406888fb0b2a 0x6b2057c4a5015e 0x2be057819789e2) (w 0x26402b800d05fe 0x964091805c839b 0x3da02ec209094a 0x2afc52c81230db2))) (q (q (w 0x26400684a5039a 0x19aa07bc02100ae 0xdc01d803302f6 0x7ec0b28d6b0542) (w 0x212a019c4df0942 0x6b201bc09f01a2 0xcc01b885b056e 0x6b409181cd04aa)) (q (w 0xdf404c80af01ee 0x8400680570046 0xce27e8a5c8047 0x1be201bcb470121) (w 0xee2c58769073e 0x1a74048822901f1 0x5840b98b47170e 0x72c36c8a331112)))))) (q (q (q (q (q (w 0x26612c80578b2a 0xdbc0dc88510ae9 0x1234251851d0ed6 0xc4c4c340af8912) (w 0x2640bdc76501ef 0x162c01d877b015e 0x96438187690ee6 0x1dec01d87728133)) (q (w 0x35d41b0809901a2 0x8c3b3802104b2 0x1b14181403b801a 0xec3be8099813e) (w 0x1dc1cc403b8046 0xec3918ba7015f 0x172a01dc0230ece 0xd841ed8301121e))) (q (q (w 0x13a401187670042 0x5c20dcc00d0076 0xc043b9858b073e 0x168401187670042) (w 0x6e41be800d0076 0x8c6ba83608043 0x20cc189821c82e3 0x27c0e7877b02e2)) (q (w 0x1d9c01d80210efa 0x1802010c00d0046 0x1274672816102e6 0x15a011c25f09b6) (w 0x61a01dc25f01a6 0x136c2d74057838e 0x27c2ab4161893a 0x5ce09e802082e3)))) (q (q (q (w 0xda40c3c0c90c91 0xad418f41b9829a 0x59447a856b08d6 0x10cc44a41cd89d2) (w 0xab4002816b018e 0x90a063c531029a 0x37c51e41d984ca 0x6361f8818c83fb)) (q (w 0x85e0b4825f19c9 0x14c421486490559 0x8be10d872e843b 0x6e401042638f62) (w 0x136c55289f484f7 0x86c214873d0a66 0x129429881ef0c92 0x51c04982aa84ff))) (q (q (w 0x8c305873c850b 0x1bfc0b4827f050a 0x8429886570e4e 0x10d45384287801a) (w 0x8c39e82870513 0x1c9c0b4827f050a 0x3413d86ff0cae 0x1c8a13dc0210a62)) (q (w 0x61c15641b98372 0x6e413d81ad029a 0x5ca0dcc0210a62 0x5ce01081b9018e) (w 0x1c9a13dc0c70279 0x14c42b4827f83ba 0xf241448274850f 0x13a4298825d10e2))))) (q (q (q (q (w 0xa1c39e8165094a 0x340b9827f0e46 0x5ce0dc80210a62 0x6e40b9827b0359) (w 0x7bc59a41738042 0x85c37182850c7a 0x14c432b862d0b3a 0x6e60b9800d0042)) (q (w 0x14a43118dbf0ae5 0x21f436983a1105a 0x97c05182370caa 0x192414280cd02d2) (w 0x10fc53885310852 0x840b981b9043a 0x10d43d84217801a 0x195c10e8a71042e))) (q (q (w 0xd401085310372 0x5cc60580210a62 0x1b2c2a784768373 0x85e0b28531154a) (w 0x97427f83c904e9 0x1e4421a82b314e2 0x129427480210a62 0x8410b8905001a)) (q (w 0x5cc06681b9001a 0x5ca0dcc1731816 0x19ea0b9c1b9056e 0x4ee15482a70276) (w 0x6e6006849d1899 0x16e461084c50a29 0x3160628104842f 0x84298813b0649)))) (q (q (q (w 0x860b9802104d6 0xd8209dc5ab0ecd 0x87601081738746 0x1edc384803b0f39) (w 0xbd40104275894a 0xd4c1eb80ac84f7 0x8a44978017055e 0x224411b8b6b1692)) (q (w 0x139c45388f51112 0x18ec37186d909aa 0x34c01f81690b2a 0x540294017894a) (w 0x130408580eb01da 0xa8420c8bfb03ea 0x9646968b4718ba 0x272200ac3d7024e))) (q (q (w 0x84006837d002e 0x2252029c27b043a 0x6fc0d2824b078e 0xf5c16086f30c42) (w 0xbfc27481fb04de 0x8f40648021001a 0x8fc0ac827b0b9a 0x2b6029821d0172)) (q (w 0x222452c801503ad 0x1b8c36c887b0c1a 0x1bfc25285270b2a 0x3402980ad0e56) (w 0x5613d821d0042 0xa60e3883d0051 0x129469483ab0385 0x1ecc069803f02d2))))))) (q (q (q (q (q (q (w 0x1c741be8021001a 0xc64037808680a7 0xde40808151112a 0x2e4400e838f01b2) (w 0x8fc25e81530312 0x2e401082ff0192 0x1cfc10e827b00a6 0xe6c4174015802a)) (q (w 0x4c466a8056803b 0x33fa037c0b300a7 0x8200ac021002a 0x5600a8087875a) (w 0x1d9c03b838d0ec9 0x2e60988240815b 0x366070883d10fd 0x23fa080c37d0439))) (q (q (w 0xd82098c12711f6 0x40600a810103be 0x16e20a8c2170649 0x23ec0a4418984ee) (w 0x1c3444785b6834b 0x10040d28ab509de 0x9ec00a80210092 0x4c20d2c00d0202)) (q (w 0x340d28255094a 0x9ec08081fb0042 0x694168863e834b 0x78469a41a5802a) (w 0x77e2328034837f 0x20c1e683b701d9 0x135c32382070096 0x23d435380130662)))) (q (q (q (w 0x19b43d1862b0c82 0xe8c60d88830cce 0x49c12a84a50756 0x4040fd8165034a) (w 0xeb4010800d04f6 0x1444019404b8042 0x20e02487668067 0x3b6391829902f5)) (q (w 0xdf438185ff05e5 0x16e46108d0e834b 0x6943b283131616 0x20c076877b09de) (w 0x54010800d0202 0x12c056804b0ece 0x15b405d880a802b 0x16541d181c28097))) (q (q (w 0x2b626f88d68107 0xaa205dc3390029 0x212a076c4a70506 0x2ec3d880ed0806) (w 0x5409f800d091a 0x2b605689c88177 0x2ee010800d0176 0x10d466b821f1979)) (q (w 0x543bd80ed8a26 0x3b438d80828203 0x162424682e704b6 0x3b43d841a582ca) (w 0x5405d8101034a 0x34056800d0042 0x261c3cb40ad8042 0x2ee00a85d714ea))))) (q (q (q (q (w 0x2b400a85e50ef5 0xf5c5928cf48203 0x212c0d2c4e904c2 0x2ec080827d0bca) (w 0x2b400a8021001a 0x40667f80208177 0x1bbc13e84d30665 0x4046bb86af0736)) (q (w 0x3405680bb09be 0x1faa056c0150042 0x2b442e40bb8736 0xeb431f40ad8042) (w 0x78605680210203 0x1cfa0fac29d1285 0xacc5338207875a 0x2b4010800d03c2))) (q (q (w 0x540f581d8815b 0x5ac33d40ad815a 0x9ac15383250552 0x5ae00a807b094e) (w 0x1ec253828302a1 0x12141924151802a 0x10ac234800283b3 0x85e3c7873c83c3)) (q (w 0x1b6445388f51131 0x2ad40698ce70dc6 0x5403d800d0042 0x520a8c15104b6) (w 0x146210ec0ad0a32 0x87e00a877b015a 0x87c24e84030ef9 0x212a10fc151001a)))) (q (q (q (w 0x129420185190292 0x340568015043e 0x36ca0a4c15101a6 0x1f4c35686cb0862) (w 0x27220a8c4a502ca 0xe340a4c0210292 0x2b40218014843f 0x22f40a4821d0f2e)) (q (w 0x8744cc821d0042 0x2d4103421d8042 0x524056801502d6 0x8410e81510042) (w 0x185c056c21f001a 0x842928015094e 0x5261d18822816b 0x8ea05ac021016a))) (q (q (w 0x129c140897301c2 0xe72070c0ad002a 0x15e04980570286 0x215202fc05f068d) (w 0x11e439f415197e2 0x8405a80e1075a 0x8205ac0ad002a 0x1bc5e540e18746)) (q (w 0x8407087230ee2 0x34c0b040e1815a 0x584074877a82c3 0x343b283d704be) (w 0x2d405680150042 0x76a070c0e10e46 0x229c444805707ae 0x5a42ca86e30db2)))))) (q (q (q (q (q (w 0x1c9a02bc4a501a6 0x34070805708f2 0x2d405680150042 0x5605682ff010e) (w 0x1d9a010c1f50555 0x62202bc0150232 0x1f2c4688167099a 0x21e00a800d0232)) (q (w 0x15c056c07b0ef9 0x59c0c440b58ef6 0x133408c87c90f96 0x34a436c88f51486) (w 0x38600680150b0e 0xa0c074c5e7026d 0x25c17d4161803a 0x79403c87f31972))) (q (q (w 0x20b415280db073e 0x12dc1418243048a 0x38409f81611096 0x340b783f5056a) (w 0x46404387c8812f 0x1fc1a04087802a 0xe8c10384a502de 0x1b6447a86e3114e)) (q (w 0x3400a85871a52 0x5bc04b8087117a 0xe8c03f4087801a 0x5408c87cb004e) (w 0x9e55a8161010e 0x21e00a83ad0c89 0x9c043807b040d 0x2392013c027117a)))) (q (q (q (w 0xcbc241884b0506 0x5408c80b5004e 0x3c19f8216810f 0x139442582830bd2) (w 0x2d4013832f010e 0x2232007c0150232 0x4a2013c25d094a 0x159411b80190706)) (q (w 0x1abc6b086f3114e 0x97400a89010dde 0x6600684e902de 0x165c01380cd0e06) (w 0x62043c00d002a 0x165c0138c0b0dfe 0x3c043800d002a 0x179c6f58c80801f))) (q (q (w 0x1ecc3ce8283039e 0x3c3d880150232 0x135c20b836a8033 0xf2c1ea86f511ea) (w 0x23444e986d70db2 0x1d940b284a51a52 0x34274879f0b0e 0x3c00c80150b2e)) (q (w 0x1e742f58136810f 0x312c5be824d04ae 0xacc00684e9002a 0x21c00c800f0f62) (w 0x342528056801f 0x21e1d580828033 0x5bc2c387090032 0x464007825b001a))))) (q (q (q (q (w 0x12940564019802a 0x1c4c0414097801a 0x161c04b839b0756 0x96c00a800d02de) (w 0x6e438d80868107 0x340b780150b0e 0x62043c00f04b6 0x66043800f0106)) (q (w 0x1bbc45c85870bb1 0x6400680151242 0xe4200cc9c9001e 0x21e2f4808384d6) (w 0x32404bc42d088d 0x21c42540ad86f2 0x5408c832f000a 0x10f43bd40878032))) (q (q (w 0x26c08d838e816b 0xa2c11b82b506c2 0x1bcc453816f0aca 0x29a4035825b1202) (w 0x1dec0028015001a 0x540438597004e 0x21e007800d0032 0x640d683bb1209)) (q (w 0x16cc39140db810e 0x240401386f3114e 0x96c04380db0b2e 0x9e007800d002a) (w 0x1bbc45c8c4b127d 0x73c3d982611202 0x9c3d8800d002a 0x1912007c00f0032)))) (q (q (q (w 0x46400787cb05a2 0x3c1998019802a 0x30840df8872804f 0x9c39f85e712be) (w 0xeb4007801914ea 0x22e469483128033 0x3412689010dde 0xd8413680150b0e)) (q (w 0x661d18019001e 0x8f405880bf0e65 0x3c00c8a750746 0x9940074019875a) (w 0x1f2c45f8644804f 0xe8c00a811906c2 0x3dc3914087801e 0x261c41140b18ee2))) (q (q (w 0x3c1d1802701d2 0x257c44e8872804f 0x9c399873f0bce 0xeb400783a3010e) (w 0xeb469480b0804f 0x2e4c37788b90b0e 0x9c0068261002a 0x6600780190746)) (q (w 0x212c00788c90f2d 0x6400a81190f92 0x2ada013c019117a 0x21e00a800d04ae) (w 0x6941d580430fe5 0x3c3cb877b0666 0x9c04387c9001a 0x6445e80190372)))))))) (q (q (q (q (q (q (w 0x17ac3c8800e8033 0x6400a8119065e 0x1e5c07d884a804f 0x5408c832f004e) (w 0x552013c019001e 0x1234043896106ee 0x5400685a1001e 0xa7c22240db804e)) (q (w 0x3a615f801481c3 0x3ee25283010ecd 0x12cc074831106c1 0x6406d800f06de) (w 0x191407d808706da 0x340138019002a 0x3c2f58ab281b7 0xdfa074c01901b6))) (q (q (w 0x36c2d08019144e 0x1c8c0b28027002a 0x2702094c00d01d2 0x14bc190413781d2) (w 0x27dc08f818d07ca 0x8ac31181370e8a 0x36c2f58027001e 0x3a436981290032)) (q (w 0x29ca074c3a901b7 0x321407d8ab702a6 0x9c006801f017e 0x3a41b0800f002a) (w 0x3ec55b40bf8032 0x3400c80bf04c2 0x36c21b8027002a 0x51c00f89f6817f)))) (q (q (q (w 0x291c05f40db8bd6 0x240a00cc00f0032 0x6e404387c90666 0x3e00780270032) (w 0x340078261156d 0x6401381b9002a 0x66141834c801f 0x540ff858706e5)) (q (w 0x33fc4e4800d001e 0x226403f877c804f 0x1b8c36c88a711ea 0x35d4006800f19d6) (w 0x2040098dbc817f 0x23d41838993078a 0x1b641d4847f0c7a 0x34a417786cb0dc6))) (q (q (w 0x5bc05f81ff0fa6 0x6e42c3800d09be 0x9c00780150a8a 0x1c9a040c7650027) (w 0x2a7c2f483a90106 0x4c3d9879d0102 0x464007800d004e 0xde404b4013802a)) (q (w 0x1df406485e907e6 0xe9c02b8771029a 0x6b2013c3ab002a 0x9e1d58027075e) (w 0xbbc365835f08fd 0x341d380270fa6 0x4c00780150b0e 0x4c3c980568027))))) (q (q (q (q (w 0x4643e040278efa 0x20ba02bc39b002a 0x4c1cd805712fa 0x4c4dc87ca80af) (w 0xbba040c0150232 0x3404081ad072e 0x5408c800f0b0e 0x208a040c02700ae)) (q (w 0x1fd441783950086 0x24ec02b801312ae 0x340078015004e 0xea417740838102) (w 0x9c04181ad012f 0x542c3800d00ae 0x114c4114057801e 0xeac0d68957029a))) (q (q (w 0xebc49d83a70102 0x340098057004e 0x1d92009c00f002a 0x15140dc800d0806) (w 0x252013c013001e 0x15e2d083a3085e 0x20607b8d750ee1 0xea43914027804e)) (q (w 0x25660587228107 0x15a451d4027804e 0x2fe009800f004e 0xe6c0048a7118cd) (w 0x1ea40c881930e32 0xacc05f87a701d3 0x5449d85690f3a 0x4c0138087001a)))) (q (q (q (w 0x2fe00785450372 0x6e40098087140d 0x35ca07bc00f0a8a 0x1341b1868b0c22) (w 0x2b5431b832b00fa 0x6e4130860910ca 0x59400985970a8a 0x3c00a802703fe)) (q (w 0xccc07b404d801a 0x1abc612407d817e 0x2b5407bc6ef05da 0x1f4130804d1312) (w 0x9c0b28597019a 0x6e400980bf00ae 0x540078545001a 0x1f404b889a80fb))) (q (q (w 0x542c3800d00ae 0x9c009800f0a8a 0x10c3f54057817e 0x4c043893b0f82) (w 0x2fc02b85450372 0x3c00a80270756 0x10e42b839b001a 0xccc0a085390899)) (q (w 0x36cc1ad85a1003e 0x15c05f81cd0d92 0x6e400a800d0086 0x9c009800f0a8a) (w 0x13407b898880fb 0x1b246d9807d04c2 0x165c2a281b9039a 0x25c02b80bf02ca)))))) (q (q (q (q (w 0x161c00980270086 0x136006800f002a 0x191420d82651bd1 0x15c0218097009a) (w 0x3400a8587017e 0x6e40098027010e 0x91a007c00f0a8a 0x1d92009c0790356)) (q (w 0x844519402792f2 0x540068b950076 0x29a021c6d91112 0xec142404d8282) (w 0x1da400689790eca 0x3c10d80b50e06 0x34251877b0bd6 0x3c01e40578ed6))) (q (q (w 0x15c057876680f3 0x1d9a02bc00f0e46 0x1f63bd800f045e 0x10c026408780ae) (w 0x1da43bd81cf001e 0x165414b80570e06 0x21c006876b0946 0x10e00a8587016a)) (q (w 0x10c3b283130415 0x44a021c00f00ae 0x97c244848d049e 0xdbc00a800d0076) (w 0x36c2f5800f0436 0x7542848060809b 0x53c0bb81a903a6 0x86c4fb800914e2)))) (q (q (w 0x9e40be80db0bd6 0x17ac00781b480af 0x15c1f283f114ba 0x1da4007804d0eca) (w 0x1dec02180b50e06 0x1dc03c8764809b 0x136391804d0ece 0xec402a405780fa)) (q (w 0x8a407882c3038e 0x70c12884d509ce 0x24fc01d8b7d08a2 0x1da4006837d001e) (w 0xb9c05a80150e06 0x1e2c3b2804d0086 0xee3bd81cf00ae 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,130870832096186937089826857),(1,15973728382),(2,132504104411232),(3,995364242830393397),(6,1867876),(7,1867821),(8,3800322046148315783200),(9,846763601700192300),(10,1867902),(11,309515538777337026517479530520),(12,1153060605780557852),(14,16912449633),(15,121510329843740),(16,9445818439364976574492),(17,4612194980714174980102),(19,106106362101800),(20,1134991227058749468),(22,13208400238713586335751),(23,869278850654928905),(24,89464680084040120937881605),(25,1139541012482719784),(26,17181687934),(27,517249969057384208597381839661498288480262),(28,71636972365950894028980252),(29,68916630841718775785193512),(30,14295670828),(31,4362575925),(33,8412674674290865209384),(34,8560320691627378655384),(35,13134536681430987481129),(36,14227873857),(37,99516808527900),(38,8412674647902586142760),(39,1085497817156264032),(40,132507057758304),(41,905307647673466908),(43,8412674625911279583272),(44,66497856784247429896962076),(45,1085495068914786509),(46,37783101282017119312257049),(47,71334740861516989098983452),(49,34714767659307841477311408743373564363628970475544),(50,980563363679048020811007410236),(51,32702504242858514865814424716871119953305623085086),(52,8117553795110544859232),(53,72846451628422327945707573),(54,116556755902524),(55,959377231816523804),(56,37783101124384535284523014),(58,14020088508101597700156),(59,4362510361),(60,15302566069),(61,16980517057),(63,1139456889307177005),(64,12147957800),(65,10201243688),(66,15975348777931403272233),(68,1062966622195941420),(69,109960626249860),(71,88520887705732),(72,2150158270166174214993048353546246),(73,106115556016156),(74,1245224),(76,139096677417004),(78,63475525443812666542667501262695301214),(79,141304223744096),(80,1387155418501259283),(82,132506520821961),(85,309519165111992945093902671878),(86,77379369982083391212740704),(88,99511439786008),(89,117108257234972),(90,68177237901352),(92,8117414153284720361500),(93,13422567496),(94,117107988668444),(97,810731505810702365),(98,4462655056206179564918571820679196),(99,7121132332470549979165),(103,500914421643819630942564667208967200636934),(104,141303418437728),(105,974901),(106,1085473624746098732),(107,1085496718383431782),(108,9335011873583396290604),(109,8892290020762505183260),(110,14698111004),(111,122610244370528),(112,285866434202735918735058181569650698719868818542919746),(113,9298023808193997938717),(114,864747207843610677),(115,132506519912492),(116,7859182269094666485812),(117,85838345315541998721253396),(118,132504104411262),(119,4353940565332314103844),(121,106113140097052),(122,4612235519711582675004),(124,468407350152544276),(126,12886147136),(127,8117414157133280346140),(128,16979787873),(129,8117414153834476961820),(130,8117414157133011845148),(132,83571407069208),(135,6247546676718471480259933334904848),(136,10805706854),(137,633898146455026638637543243872),(138,132504104697952),(140,125352849408065),(141,128657693253728),(144,959370086869991452),(150,564567156693426008649184215068),(152,54405499242310546458279965),(153,106113677910044),(154,95668316930076),(156,88521357598816),(157,9298023766406986203189),(158,106111328583708),(159,106113677860892),(160,88520954478620),(161,106113677795356),(162,88520417607708),(163,106113677393948),(164,138552693194849),(165,95668317397088),(166,106113677860960),(168,106115489800236),(170,12147957788),(171,69826572361793),(173,72846599238425711719653478),(174,1697897194444849177),(175,113945870567539482871308294),(179,141304224686133),(182,1135006066506440733),(184,1139527812169596972),(185,14228652129),(186,13422469160),(188,125905155678252),(189,117108256440360),(191,132506923606118),(192,138551887888481),(193,1031434827734229094),(194,810738653508698157),(195,106114751602732),(197,139101173710892),(200,1335398),(201,1433702),(202,77682818922113507938271277),(203,810731504132685889),(204,8744810659159509377172),(205,12953493532),(206,1058471820808724524),(207,1333122667058069511),(208,10920940901734583443464),(209,8818268830894268399712),(211,8892321545959897243744),(213,11745452076),(214,83571205996568),(215,1071986469458173996),(216,15771983916),(217,959350839712251932),(221,8744788135111842758700),(222,9445872508951535878246),(224,324031083501072829849401265932788652202403938859130909),(225,7646725942633327431491224695242758),(226,846774047060631596),(227,12683935772),(228,1085473623336812572),(229,37783285762988448915357725),(231,16980516960),(232,103915728248876),(235,117110135423004),(236,140753125752934),(237,114859316620739711194136605),(238,17181450421),(239,1153041361642963041),(240,8043550618543519965229),(243,139096677416988),(244,468410098931572777),(245,1400935),(246,131957435752551),(248,76170444067893169862713397),(254,70730388614145969666916404),(256,117107987939356),(261,959370086870884396),(263,15938549886819588644893),(265,1153027620096180268),(266,132503030849580),(268,106114751537196),(269,132504104607788),(272,59485508687170330566049175120222748678),(273,14966816865),(278,1053964922042433632),(279,1085473623336812588),(281,309079557702771573987771800185932586565488700765413382),(284,45942907765996904352391196),(288,8117414157133011058716),(292,125357748953229),(296,959374483037880348),(297,38388006967725399732494368),(305,58337312313384715199873068),(307,12953559084),(308,12953559068),(312,139102516584476),(313,64382421004292376454594588),(314,58035080732374218878296093),(315,16980090908),(316,106115557138476),(320,139101174472748),(322,9445602257230838988828),(330,4648863258642112184326),(337,66498041368791103958253596),(344,1612353544764842051),(345,12080840756),(347,16912449561),(348,1026937276158959701),(349,138546787524713),(357,1062975419630788652),(361,1080969466973888553),(363,14228652057),(365,869278850655256672),(369,1638599),(370,1630311),(372,2535593388461721857957545321537542),(376,8892384597999451160672),(378,12885696576),(379,309519165776156799840079421446),(388,1783450743219552262),(389,1783483732595408962),(390,132499607699552),(391,162735304744967),(394,38388006967750141697073197),(397,11806425167262682415121),(398,8855031699258391109685),(400,15705260236),(401,139102448910432),(402,17181819006),(403,7646777939741754849287808460595206),(404,1139541563380900010),(406,1031441426146418732),(410,14295670812),(411,66498779238544706021720092),(417,16912449609),(418,13909353995513056567337),(420,11806425149670294986797),(421,732940296530328134488372215824),(423,1053963817161850908),(424,114856107283605798574096449),(426,139104060407852),(427,140754468831425),(428,1638440),(430,4605604800244467917894340546389674806615547910),(432,14228652116),(434,114912724066400),(435,940907276086868235156638711861),(437,519972560624373217060128007931353023217730),(438,13423345728),(439,132505178546272),(440,11678236689),(448,9298190421031528144920),(451,109963243069492),(454,1482792),(474,1135012665723715612),(475,12986944727088527310875),(476,954832944353353757),(480,2535593388460983907129252548780038),(481,1139536612759044192),(487,11806425149670294986793),(489,732936672224967214445346791432),(495,1085495068914786406),(496,9298154425228381814848),(499,139103053766752),(500,121510732496924),(504,121510330736736),(505,139103053717600),(507,16912679036),(508,121509792972828),(509,139103052759068),(511,64382863906313925277614108),(512,139103053717532),(515,8154442781860312129565),(517,89070710726684),(518,314467902253604647370875969542),(519,1058471819668267052),(521,2150175607069896720337866078683142),(526,14093884498194169970750),(527,8117436684474580828188),(528,12913153249393756520478),(529,14698422300),(530,1044961022262403116),(531,116561655562325),(532,122606217838688),(537,140752186228832),(539,1638425),(540,106390084249006641032732701),(544,13221797990),(546,999920077515260000),(547,1153043565162791008),(548,117110136315948),(549,1157563658807017569),(550,1153042464845856864),(554,1139540462392541280),(555,1139527816666644576),(557,9445723872018199421024),(559,16913170556),(560,139103590645804),(566,1135039056016220225),(572,12953264172),(574,11363433064927097757721),(576,38388006967746290453422121),(579,130857454583910),(581,114856107283606899226574913),(584,93096623027622779346518041),(586,109958746939495),(587,69290329743056203724719708507650539561),(588,14698381340),(591,139102515462172),(595,141304224292990),(597,277332120513260106701752254508),(599,132506789388390),(600,128108474212454),(605,131957033336935),(607,139102516682848),(608,262470491963644309505084358662),(609,1085477469681352776),(611,8855171310846839595061),(612,14227611673),(615,33233276067680706982447057928347426822),(634,15906340909),(637,130307900350508),(640,138552693817468),(641,132507057823788),(642,1878069769794920477),(643,76472675617390009772679212),(644,132507057627180),(646,139104127590444),(647,130307497500716),(651,9298240007368016109613),(652,132504104190054),(654,132507191197798),(658,14228324449),(659,10201522200),(662,131407411134566),(664,141300197212256),(665,140753462083710),(666,132507191599206),(667,1080995313886421095),(668,1157563658807017599),(670,1157557058515492961),(672,905311496300183580),(673,8117553784115428491292),(677,4686036006802416975917),(682,9335119971519593709612),(689,4169401045559898611741),(692,563012079385419817),(694,10939105308),(702,12617949337),(711,108203214755541699262930991),(712,140750441848992),(717,117108861214748),(718,206715769757737),(719,140753259970662),(721,116558434132033),(722,140753663516798),(725,76169410694406030976524329),(727,4612217502564025598012),(736,140753395081342),(737,7859123712403637174300),(744,954832948380049437),(748,206716105695329),(749,83571407331393),(750,8892330557007442681952),(753,113945870693664465116069933),(756,141304224292960),(757,141303418986592),(758,869298092980404252),(760,8117526765262147518492),(762,108203214796074094030086185),(764,7708078258234492957876059268947974),(765,98966247743540),(770,14610114065644726231046),(774,3547421),(776,3252489),(780,2361466993502127783942),(781,1072094459851175063384188231686),(782,3481969),(786,1703885825068828578298268649308164),(788,131954281709680),(791,14020088513050473930829),(798,3547433),(799,16979787800),(802,105563317854232),(812,9298154428528259072029),(816,1153060608667197536),(823,1736892),(828,72845824258971043519103020),(839,16980123751),(848,1031441426146426982),(851,3514721),(858,3383655),(861,21104029996759812081859804496444760070),(866,16980090924),(867,284382461052198403030109918043344383372759641318981676),(873,1638552),(878,1062975419631042662),(885,1139536613565079654),(886,1139536614571647020),(890,3383679),(891,11363433064927097757716),(903,2072757),(908,10268835942),(914,14228324438),(920,10920981455572109205545),(922,911200342216918585003840700457),(925,1031444174589943852),(930,140751716122676),(951,1031445275242733716),(965,1135006066506440744),(966,106115020128300),(970,1139543212245418086),(971,16107864176),(973,1581237),(1011,107598567396306946577735716),(1016,132506922565676),(1021,983017480915942727563134345222),(1023,12617900076),(1027,120960573808661),(1028,1081446),(1033,633898146455026634789252546656),(1050,974951),(1054,15772123180),(1058,1031441426146566246),(1059,132506990714982),(1064,132503030710316),(1065,792721501052207148),(1066,106113140572204),(1067,1245281),(1070,1638497),(1073,3088693),(1075,3121529),(1077,4612235522460361752636),(1079,3449141),(1083,106113610752044),(1085,3547457),(1091,4353900011494989856800),(1092,3416445),(1098,119857371897885),(1104,103915996053532),(1107,3547445),(1108,7858997604460198592536),(1113,15369412773),(1115,15369281580),(1116,3449209),(1117,1351829),(1121,15369412756),(1122,125908377051289),(1129,14056927951404959334448),(1130,1062975420436349077),(1133,1044961021389742124),(1134,70730314890238215982940224),(1141,1135012663307706413),(1143,1139536612960788524),(1146,3416421),(1149,1474679),(1151,4353900011494855540768),(1153,16107372656),(1156,117110941622374),(1161,1053962173867958469),(1162,62125964107817),(1165,14227873876),(1169,12148056108),(1170,111225861386506744732852297),(1173,140754468773932),(1179,1711437685778645052),(1183,25233973352),(1192,1085496718383685828),(1193,1058473471150161964),(1205,11363757328498919055396),(1208,139101174177836),(1210,12953493548),(1211,1031441423663276076),(1213,139103926198368),(1215,517282369415833396300641252732358625533958),(1226,1062975420436095020),(1228,131954818023521),(1231,117110606307372),(1238,1062975420436652134),(1239,206716105793577),(1247,990909029500231842),(1248,1245269),(1249,206716709773398),(1250,1044956623343788230),(1251,109958746939432),(1252,12080390196),(1257,572025879401398364),(1262,1711437685778513980),(1270,139102516584492),(1272,109964048375872),(1273,206716709773353),(1275,9445818454209255964768),(1278,14228324436),(1287,4685981958658280759337),(1289,1612358493171146853),(1290,138552693424252),(1291,25233858663),(1293,11806425149670160572433),(1303,117110941851692),(1306,1062975420973621412),(1307,14093884496544566927422),(1308,132504104607897),(1309,12080291892),(1310,1053962173263806516),(1311,9335119980317432512564),(1312,1711489362959507516),(1320,1139539913710731452),(1321,1153060608667132000),(1323,14093884496544566927454),(1326,128657491853352),(1339,732936974936168073359843041321),(1342,106113140523052),(1343,9335119974267567374380),(1347,37783285762968656699195421),(1350,1053962173800874068),(1351,1135035763589218428),(1354,89464348029139843910148101),(1367,11806488200064943906857),(1376,983017480915942727563469889542),(1391,309521886228302930912586891324),(1394,125906229338245),(1395,314474553079809162984064254000),(1403,14631313578),(1407,72846488485888830138253452),(1409,119859720831134),(1413,1153060607526346940),(1415,111225344864155832655675433),(1429,1711436585461702716),(1430,13577312601638340780073),(1432,1139536614101909668),(1443,1711436583984922653),(1448,10920940892388331888657),(1451,25233776681),(1470,572025879401398332),(1471,207996898847158477818741964804),(1475,1711436585059000380),(1476,11363649242107258019859),(1480,13221798050),(1481,14020097521897922068509),(1482,1135012663307706397),(1483,954846687443263509),(1484,27918131241),(1491,14227406873),(1495,14020097521898995851309),(1499,14093884498194169970782),(1503,109963243167796),(1506,69825498701864),(1509,13422567464),(1528,1540199),(1529,119988322805682997972582406),(1532,131945757810733),(1540,14093884496544902397999),(1545,21103786607843360405955800021114101766),(1550,15385147558008749203476),(1558,109964048474176),(1561,1080962870977921073),(1563,4686036004056255176757),(1564,1697914237344882724),(1578,117110136389781),(1584,131954817966121),(1586,14020097521898660306997),(1597,1736801),(1598,1053968221517553861),(1602,990909029500076180),(1622,15705219276),(1623,7464758664006427647793953608433680),(1627,1736859),(1637,1031445275242340485),(1638,1085495068914786505),(1646,117108861247637),(1648,11806208974137992650769),(1655,990909029500002437),(1656,10920940921526195396616),(1661,1085497267938042057),(1662,25569321001),(1663,794664),(1684,206716105695273),(1714,14020088508101261893661),(1720,1135006622973657132),(1722,696360),(1728,13208400242012188368963),(1769,206716105793621),(1771,1135024216971124789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481618 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x193c0a586f501c1 0x11742b885f90a6a 0x2e1c5a383dd099a 0x161c2cb89dd126e) (w 0x342468489002a 0x43c034837080ab 0x27414885090382 0x111420885c91812)) (q (w 0x161c2cb800f0296 0x123414b836f002a 0x1bd40c988a7001a 0x1da402a86e90de6) (w 0x1dec1b7800d091a 0x150c48940558e06 0x2cc1288141038e 0x13405a800f00aa))) (q (q (w 0x1ac08d81cf0f16 0x1d94006803b091a 0x10c02b8015052e 0x7440e240558ef6) (w 0xc842b3811715fe 0x1a44fb84451226 0x46c02a88510272 0x1d9401d848d00d6)) (q (w 0xdbc0078015001a 0xa5c02680430ef6 0x13406680b100ae 0x29fc2de403b86fa) (w 0xa042f483f31616 0xffc65640438f66 0x2c2c01985bc809b 0xce14085e907e6)))) (q (q (q (w 0x34011801f0be1 0xcc3be87030076 0x8e0078027001e 0x9e00f8093066d) (w 0xce0a6800f10ed 0x9343c582590241 0x168426d849d16fa 0xec01187670232)) (q (w 0x8e0078015001a 0x186201dc4370359 0x171c2e28055821a 0xc454a81f70a92) (w 0x1f9c23384dd16fe 0x1c742c08583044e 0xdf405184bf046a 0x5a42528587052e))) (q (q (w 0x23d431e86d70dea 0x1b8c4538b890db2 0x34011801513e6 0x804139403185ce) (w 0x6b4007803b0062 0xee26187f28063 0x15e006816902b9 0x115a030c5eb0509)) (q (w 0x1ffc06a40698502 0x1a4425806b84ce 0x125a018c031001e 0x5a426d87e70b06) (w 0x24fc36c88f50b2e 0x8c00684a5002a 0x89c37f809080d3 0x2d1c5c382af0146))))) (q (q (q (q (w 0x11c0e582370462 0x1f60b484a504be 0xa142f580570fe5 0x3c20f800f0046) (w 0x18439e4057803e 0x3c034841f00ae 0x23d4444807d003e 0x24fc37188a70db2)) (q (w 0x542c38031094a 0xc7202bc00d0046 0x70c2638059017a 0x15c06d82e70e36) (w 0x1f400f8093028e 0x229c47a888900d2 0xc449f86e30db2 0x161c1be800f02d2))) (q (q (w 0x8c00684a5002a 0x84c2f48d708063 0x75a02bc2790f1a 0x15c0214061801e) (w 0xaca021c031001e 0x3c5be824d133e 0x3426d8015094a 0x21e2b685c280af)) (q (w 0x2460068a130029 0x10c01880570045 0x1ec4007806a8087 0x10c018800f145e) (w 0xe7c3d440318066 0x3c2aa83548087 0x5408c87cb07e6 0x1e413a40578062)))) (q (q (q (w 0x54018864500ba 0x176006802300ae 0x93412c820b04e9 0x2df4035c00f001a) (w 0x8c252803100ba 0x15c00684db002a 0x11340a2811080bb 0x824048855906b6)) (q (w 0x1b7c3ce86b50c3a 0x75c4f980690dae 0x136c01184a5001e 0x16842a28539001a) (w 0x7c018801500ae 0x1c1c4bf405d80ba 0x5400682750f3e 0x229c47a807d00f2))) (q (q (w 0x1b8c43d86d91112 0x19142c3800d1a52 0x8c0188057002a 0x1e6007844880d3) (w 0x130435d811d150d 0x3425280150b0e 0xabc023879e80fb 0xac67887068123)) (q (w 0x33845a3809100fa 0x18f447a8889155e 0x1b8c36c84d510f6 0x9d42ca8b7d0396) (w 0x12942c3806b00f2 0x122a015c015001a 0x1ae2c3859510ce 0x8c018802b00d1)))))) (q (q (q (q (q (w 0x1a6030802b80ae 0x5a40238807046d 0x229c00f85a11bae 0x1e7436c88f50dc6) (w 0x161c0118d2900d2 0xc402b800d002a 0x170c64240478056 0x15e0eb801f0ada)) (q (w 0x19e2034c00f010d 0x40c10a81ab01ba 0xe3c0968249026a 0x8e400f805700d2) (w 0x34011804706fa 0xac00781d70c52 0x3c0e3805d0062 0x50412040238056))) (q (q (w 0xac00f80230166 0x3c01581c7001e 0xd8415c80148047 0x6b2015c0330046) (w 0xac4e040318752 0xac01189fc8057 0x15b420580588067 0x15e0498114808f)) (q (w 0xca02cc3a90c89 0xac1b0800f14fa 0x24c15140238046 0xce00780f28057) (w 0x13202ec3a30045 0x3c049883d0bda 0xcc399800f1152 0xeb4011403380ba)))) (q (q (q (w 0x8c5e28014809b 0x3426d84d506d6 0xf2c00a85970b0e 0xc2a034c02307aa) (w 0x13541d585a70466 0x542cb805d001a 0x1e601183d50796 0x1f2a019c04d0065)) (q (w 0xd8203ec0150232 0x21e02e803302f6 0x24601983b50045 0x11243d4839b0045) (w 0xd84007804d0c8a 0x25e019801500ba 0x1bd4444806913b9 0xfc00a86d70db2))) (q (q (w 0x8c02e8077002e 0x17640064069801a 0x27601180150b0e 0x1c0c03c406980d2) (w 0x229c47a888913ba 0x165436b86e30db2 0x5c00a803f0b0e 0x34011805d00ee)) (q (w 0x1e4246806880f3 0x1f400680970122 0x176c04840698066 0x42203cc0150046) (w 0x2cc05c404d809a 0x2df44e9824d0792 0x21c034800d094a 0x1e4007805d06c2))))) (q (q (q (q (w 0x1e600a803300fa 0x319437788b90139 0x1f403480790122 0x141a034c033002a) (w 0x3c00a80690802 0x17401983610046 0x1a402687b680d3 0xd82026c0150066)) (q (w 0x18602e803300c2 0x1843cf80170ed1 0x1edc08c804d019a 0x54006803300d2) (w 0x8a00bc05d0046 0x215c011403385ea 0x1340078478809b 0x1365ca80e4801f))) (q (q (w 0x1762007c00f0065 0x9645c986ef1172 0x161c00680170232 0x360078023002a) (w 0x56c2b7400f88b2 0x17ac25785030436 0x98449b4015801a 0x211421b401789c6)) (q (w 0x35c1784023801a 0xce00684af00b6 0x3332013c14d004d 0x3fa02ec00d095e) (w 0x10ca030c093028e 0x39c00640698a62 0x1f607482b280f3 0xde40dd89951011)))) (q (q (q (w 0x12bc1ef4087801a 0xdf42c383c10c52 0x343ce87650e0e 0x26b44a881988123) (w 0x25e00684af0592 0x6442438cdd05c6 0x27600684af0a3a 0x27431488fb0781)) (q (w 0xacc3b280870122 0x1c1c3d9807d0f3a 0x22cc006407d86fa 0x246164800c810f) (w 0x3204ec2c50019 0x11d400640a78a06 0x2c6238800c815f 0x3205ac46f0019))) (q (q (w 0x142c00640b9859e 0x2fe287800c817b 0x3206ac4b50019 0x13e400640d788e6) (w 0x38627d800c81b7 0x32073c4f30019 0x294400640e9947e 0x3ce3ca800c81e3)) (q (w 0x3207bc8db0019 0x28d400640fb98fa 0x40e477800c81ff 0x32084ccfb0019) (w 0xe04006410f9996 0x116022800c8223 0x1b1a08ac9530019 0x2cc40064117801e))))))) (q (q (q (q (q (q (w 0x46e423800c8233 0x3208fc73b0019 0x1dbc0064121895e 0x4b6350800c8253) (w 0x3209bc4b10019 0x25dc00641398dba 0x53e462800c828b 0x320adc6eb0019)) (q (w 0x5fc006415d95ca 0x3e00784aa82c3 0x32052c0a50019 0x60c0064165935a) (w 0x5ae376800c82d3 0x320b7c4610019 0x5e40064177881e 0x5ee212800c82f3))) (q (q (w 0x320bec92b0019 0x1434006417f932a 0x62639a800c8307 0x320c6c8b70019) (w 0x230c0064199865a 0x6a6194800c834b 0x320d5c8d50019 0xf0c00641b58596)) (q (w 0x6760ce800c8373 0x3202dc05b0019 0x6f400641bb86ce 0x64462a81a4801b) (w 0x2ba03ec07d037b 0x6fe07d8321017e 0x2bc24484cd16f9 0x31844e341c181ae)))) (q (q (q (w 0x35c08a80fa8387 0x31840e1877a81af 0x70e15d893e822b 0x71621b83ab0e59) (w 0x71e05780e10641 0xc82019c2e30065 0xde40ad81cb81b6 0x63409641cd82ca)) (q (w 0x74e0bf880883a3 0x74c05f80e11959 0x5860b0832083ab 0x796090805b06f2) (w 0x16e090805b02c1 0x2d20b0c1d1086d 0x6ee09081bb0882 0x20b20fac165086d))) (q (q (w 0x1bbc05288b91386 0x133449b83a1086e 0x58415b825d03ea 0x22a403041f580fa) (w 0x5439e8071003e 0x5632287230dfe 0x1b6426688890375 0x1cb4256893f10d6)) (q (w 0x9742b4873d014a 0x1cfc2cb8723002a 0x1f4069885703ea 0xe240c680ae802b) (w 0x2f406d8cac80c3 0x6ee0e6843681b7 0x1e7a00ac0150c7e 0x7d600a872b0046))))) (q (q (q (q (w 0x2940e885690fbd 0x1f840fa8769086e 0x72a0e8c0150e56 0x6ec0e841cb817a) (w 0xc8200ac0150e56 0x76405a41bb817e 0x1a4298859f01f6 0x51c22641d1802a)) (q (w 0x4a419d80250186 0x4b405283210a2e 0x14c42cf81d1086e 0xeb4115801500d2) (w 0x7660ea807d03a3 0x7540ec88eb01c9 0x1cf20ecc07d00ee 0x7d639185690a32))) (q (q (w 0x1cf442b80a50065 0x7d439487230782 0x76439f86ff03aa 0x1f4069801506fa) (w 0xcc0b0872a8067 0x1e7c03b87b703a2 0x8e019872b0046 0x36c33040338202)) (q (w 0x8c0198161813e 0x1fc06c4015802a 0x8e1be80e5049a 0x1e7a019c0bd0641) (w 0x36600a807d029e 0x220e8c8550029 0x242400a41d98332 0x1f63cf807c83eb)))) (q (q (q (w 0x74e61b84cd03a5 0x38452e84a9186d 0xde407284cd017e 0x74c07241f782ca) (w 0x1e431481f7022a 0x112403e81f51bae 0x158c01441d3802a 0x1f403c86290efa)) (q (w 0x5422481d30f96 0x186c0d9402983ea 0x18a40e186e30efa 0x1f843e5802900f2) (w 0x112403e81d30e3a 0x2172014c1f5002a 0x15a467f405d80ba 0x364115805d0c52))) (q (q (w 0x156c027845a80bb 0x121c08d81930aba 0x5409080a505c6 0x5643fd8604809f) (w 0x229c048812d04a2 0x30dc379828f022a 0x94c2a587030ed2 0x18a42b484e3175e)) (q (w 0x8ac00a805d009e 0x13e06c88eb01ca 0x18a415d8c390385 0x58c0fd837900b6) (w 0x23ac072804f0efa 0x7d401480d90456 0x13e01281848053 0xde406481e115ed)))))) (q (q (q (q (q (w 0xa402dc1d1002a 0x31c0c3801480bb 0x167c15680fb04a2 0x1740348531029a) (w 0x5fa02ec029002a 0x77a03cc19d0376 0x541bc81e50896 0x25a03ec05d0052)) (q (w 0x121c171812d009e 0x13e28e81210322 0x59412880e309e9 0x25e00a81150122) (w 0x34c2b4876905d1 0x324042877c8193 0x1654371863d061e 0x34c1be8629012e))) (q (q (w 0x23ac072822b009e 0x1740ea80d900fa 0x59c00640298052 0x1760e68028801b) (w 0xce2df80f10065 0x72c2db811b0a79 0x1f4135803280fb 0x2f2a03ec02906f2)) (q (w 0x100402e80230ac6 0xe2407981f50c52 0x1745df802900fa 0xde413b803280fb) (w 0x8c5fc88ff024e 0xdf447d8bbf00fe 0x16c02e81150052 0x8e0ea807d009e)))) (q (q (q (w 0xc9400185b50445 0xff41bc83210a5a 0xe03e80230052 0xc1f9810f1011) (w 0xe0148015037a 0xe40a181330025 0xc0b9401381ba 0x8e1df8406802b)) (q (w 0x4e13483e90025 0x15da014c03f00d9 0x17ac1b7821b014e 0x3840098a8c8067) (w 0xac4294013817e 0xfe451e402b800e 0x13e2b480828073 0x2a3201cc3e90071))) (q (q (w 0xfa41fc834f000e 0x1dc42b4882080b7 0x1f60f880e480bb 0x1fe07283e103e1) (w 0x1c443b880711041 0xf2408940838faa 0x29e12b806c812f 0x2fe27184a916f9)) (q (w 0x3a200cc5e90031 0x9ac1ab85bb07ce 0x2f452940d98bd2 0xd42cf822c817b) (w 0xd42cf81fc81bb 0x111c0d1853281c3 0x37e04f83e701be 0x17a071c0030a49))))) (q (q (q (q (w 0x2a3402d809d06ca 0x108c1348013107a 0x1742f580208027 0xc41187a70026) (w 0x204a009c269028e 0x13c1d4873d0bd6 0x168c15980070056 0xc409b81470006)) (q (w 0x38c00185a30026 0x1fa41d78732800f 0x1c009c003084e 0x8602c8360800f) (w 0x2772003c0070006 0x1bdc43786ef012e 0x1dc42f5803306de 0x97c09b80030106))) (q (q (w 0xc1598b971382 0xc01888228057 0x4c00380e30056 0x32a003c0030042) (w 0x38c29880350852 0x28ec3d3402b800e 0x167439e40318006 0x13e02483b48067)) (q (w 0x1c8a02cc02b0006 0x3dc190405b974e 0x93441e80c50932 0x214c0728225011a) (w 0x16c2b4819307c2 0xd842fd8a150f2e 0x1cac055405f8006 0x17c1d4803f061e)))) (q (q (q (w 0x16c2ce86e30c7a 0x16418681350f2e 0x285400381370326 0xc01583610bf6) (w 0xc0158361084e 0x1bfc038805a80b3 0xc343cb83a90e56 0x28542fd80590a4a)) (q (w 0xc003802b06c2 0xe8c001891a800f 0x16610c87188057 0x17e003813f0a81) (w 0x4fc04980590549 0xc1c387a680b3 0xe8c02e408d80be 0x1c6c3ef815e8127))) (q (q (w 0x1740ba8569127e 0xc42a81c9022a 0xc046802b0a02 0x2efa046c05f000e) (w 0x24c0a4405f80be 0x1464001805f00b2 0x23409e8007011a 0x17e1d1808280b3)) (q (w 0xe54416859d0ee5 0xf6c4ee86ef1172 0x117c02ec25b00ba 0xac0188855000a) (w 0x1602c80070006 0x2154063851900bd 0x31a018c0310006 0xc441188550746)))))))) (q (q (q (q (q (q (q (w 0x1c0018059000a 0x1fc401c8046800b 0x11b40538141049a 0x1ecc3ce801500da) (w 0x502018c00306c2 0xa41f0807d076a 0x1c00280030062 0x1ecc2e8879c8063)) (q (w 0xe4014804c8073 0xc600280030062 0xe60018a3b06c1 0x1f5a023c00300fd) (w 0x18f418780ab072a 0xfc6ba859d0dc6 0x18c45a8812e809b 0xf3c050810717e6))) (q (q (w 0x23fc43d88a70c7a 0x165410480ef0dc6 0xaec38e87e10efa 0x1e5c023803f009a) (w 0x34c027830d0282 0x141b080cd0072 0x1e01880070006 0x34c28286d91ba5)) (q (w 0x78c1d38cae808f 0xf3c56082950d16 0x229c30e8125023a 0x1b8c36f88ff10f6) (w 0x1df415d89af0412 0x1e5c023871d0fc2 0x2e540728049061a 0xc4003803901a6)))) (q (q (q (w 0x16001800506c2 0x82003c1691011 0x55400280030336 0x22843374021800a) (w 0x18c02540318006 0x1b7c43d88890c3a 0x26bc0ac86e30db2 0xea4293872b01de)) (q (w 0x1e5c25483610062 0x16c0718a15061a 0xc00280210336 0x1e5a010c00502aa) (w 0x1d143b885eb017e 0x1c21340318456 0xc13080e30062 0x3f40018a1512ea))) (q (q (w 0x772003c0030b46 0x1e00380e30a62 0xc61b083950e49 0x1401080070006) (w 0x860ae8808800f 0x1a01cc2650af9 0x2e42002c0050042 0x60c05a813902f2)) (q (w 0x149400c4007826e 0x5aa00cc0050006 0x56c001818b0046 0x11f443189f28043) (w 0xea43d387711042 0x84001863f00f6 0xc8200cc0050032 0x129c2cf80e300d2))))) (q (q (q (q (w 0x4c002815b0032 0x1413b866e8027 0x4c16b40198006 0x4e00180050c7e) (w 0x14001826b0cdd 0xc8c0ab80988043 0xc1b0879d0092 0xd840ab89f08047)) (q (w 0x11e00680030f2e 0x1c01180150132 0x28f2003c021000a 0xee404f80df0b3e) (w 0x56c001879d0092 0xa406f837a802b 0x5412d80e50092 0x4c00280030032))) (q (q (w 0x79a00ac0070042 0x1e74024832302ae 0x33c3b5401986c2 0x21430e8349061e) (w 0x1b8c36f887b0c7a 0x3945fc88ff0b2a 0x16ec2db824d099a 0xac1fd8047013e)) (q (w 0x34c0068797022a 0x33400180050032 0x5400380210026 0x27c05e80e0801b) (w 0xc3ce80490772 0x27c05e80dc8027 0x96c01580e500da 0x84003800d0026)))) (q (q (q (w 0x12001c0050006 0x22001c0030e1e 0x422002c37900f2 0x6340e34007899a) (w 0x4fc51c82a4801b 0x9a45f880028027 0x6642cd838e802b 0x277200cc091003e)) (q (w 0x20b2010c00319fa 0x1ea403885af000e 0xc24d87d70e26 0x542003c3d70736) (w 0x1c011c24d04c2 0xe8c0768082800f 0x8c1eb80211392 0x215c00a8cff000e))) (q (q (w 0x31ea003c003106a 0x1e42b8007029e 0x2404d86f7023d 0x244677812906f2) (w 0x1e003801c8047 0xc12f8c1d1731 0xa613081c0803b 0x24462a80870332)) (q (w 0x35940ff88d28057 0x1262c080f4808f 0xd9419080290339 0x30c00d802505f2) (w 0x6e1bc80910252 0x1bbc05188b90065 0xacc12f89dd003a 0x29400a801b0792)))))) (q (q (q (q (q (w 0xc1728007012a 0x10a40f68b028037 0x2941bc8035064a 0x1c00d80030a62) (w 0x120200ec38d0037 0xac094402584c2 0x11a014c01b002a 0x240c290897509c6)) (q (w 0x29400a80290792 0xb9400d80450912 0x113200ec003003a 0xc82014c2f9011e) (w 0x2bc2e0802906ca 0x24409480870182 0x692014c53106f2 0x6c00e80290716))) (q (q (w 0x6e001800705ca 0x6e00d89c113f9 0x229c4448a410045 0x126c49f86e30db2) (w 0x2943d8877b04be 0xef432c401d8006 0xdbc06a89c50bba 0xa60038015034e)) (q (w 0x74015c2e50f2e 0x28da00ec003002a 0x7cc37a8a5700aa 0x2b9c38186e9040a) (w 0x9842718481002e 0x5414b804103b2 0x7424985210b2e 0x138c56f40178006)))) (q (q (q (w 0x2dc1ad81d904c2 0xb9400b82db05f2 0x165c00380150122 0xc00e84930a42) (w 0x1742408764802f 0x151400b887704c2 0x1c0a68015003a 0xb9401440178006)) (q (w 0x5e00b801a803b 0xa60a680c710ed 0xd60038033802a 0x6c00b80070051) (w 0x53c0154017802a 0x944ba40298006 0xc00a80290102 0x1642012c01b002e))) (q (q (w 0x53400b80250a62 0xfdc00bc0070036 0xde4048800c8037 0xf4c04d802e801b) (w 0xfc400686f703fe 0x1b8c453863d0046 0x1df4425849b0386 0x6c0038015014a)) (q (w 0x3600180170f66 0x76001801d0035 0x1b8c45386f714f9 0x74425877d0386) (w 0x1ecc00688230152 0x6c00b8007002a 0x6a003c01b0072 0xc3478007006a))))) (q (q (q (q (w 0x360818008800f 0x1e8200bc0070389 0x845e5401b8086 0x2ea00ec3d704be) (w 0x9a40094021800e 0x20ba009c39f105a 0x841cf8013003a 0x4e00b80070036)) (q (w 0x2c3c60984d11249 0x18bc5e587eb0e26 0x1bd42cb839b176e 0x1b7c30e86d91112) (w 0x285c36b86b51b02 0x16342908007092a 0x4c00381810006 0x1c03d87f28027))) (q (q (w 0xe7c03d882c803b 0x24544b8401d803a 0x1c4e4801d1796 0x2efa009c013002e) (w 0x3b44cc401d800e 0x4e0098007002e 0x1f3c38580710ed5 0x541d580070fea)) (q (w 0x29da00ac013003a 0x1dac50b86e30c7a 0xeac0018493000e 0x1c00a8017177e) (w 0x3643d940138026 0x5e00386d2802b 0x1dcc003839f0ed5 0x1ecc0e787b0803b)))) (q (q (q (w 0x15c01387968043 0xb7c08684208047 0x45c34f841d0b8a 0x1fcc3ef8ac1001e) (w 0x2d1c4ee822f0e36 0x1ad437a88a71112 0x2df436b86e30db2 0x8c131825f127e)) (q (w 0x165c24d8589000e 0x1c00d400f8006 0xdc05687d48047 0x5342f581c90a0a) (w 0x89c5be84ed09b2 0x1b6444489dd0792 0x412012c25d127e 0x9a400582db0116))) (q (q (w 0x1f7c0af80370c4a 0x8a404d83c9004a 0x8dc0cf89dd044e 0x229c31e888912d6) (w 0x1b8c36c84d909da 0x58c12e893f16fa 0x126c003800f0046 0x2e001814d019a)) (q (w 0x2c53e85690035 0x5c00e8013000e 0x3e0e783428017 0xec00781b91095) (w 0x283c00a4007800e 0x5c005800714fa 0xc009801d0936 0x1c0198016800f))))))) (q (q (q (q (q (q (w 0x1f2a003c79b0026 0x2e00387b300ee 0x1c32280a5086d 0x3e003864505ae) (w 0xc3c619835d0ec9 0x1ad46c083b500ee 0x163431485210926 0x10da009c0070006)) (q (w 0x18f430e80130032 0x24fc36b86e30dbe 0x3c32286290926 0x75c0018007093e) (w 0x4e003864505ae 0xc543ce825d16f9 0x1c249852109c6 0x1dc15940158006))) (q (q (w 0x16e429e83fa802f 0x187424881890b7e 0x2d5c37186df114e 0x14843ce876702c6) (w 0x18a400a800b0926 0x191400b8003000e 0x560038013001e 0x124c29085e3127d)) (q (w 0x9c416b401d8006 0x1d9c169801d0f96 0x132200ec0070f92 0x3c009801d066a) (w 0x4e00380150c8a 0x6a200ac00705e9 0x1ffc4bd85370362 0x5f40b786c50a7a)))) (q (q (q (w 0x1edc3ce80710016 0x1c00187c90e12 0x5dc46e89be803b 0x10dc04883790332) (w 0xb5c003801d002a 0x4c00786450ece 0x191400b8015800e 0x1334044401d800e)) (q (w 0xf400e402383de 0x1c32280150992 0x138c130886a802b 0xc249858d0b2e) (w 0x19840ca8454803b 0xb5c06d8025800e 0x1f2400e87cb075a 0x54009800f0c8a))) (q (q (w 0x443bd401d800e 0x80c47f40278006 0x48c12a80270926 0x3c0098015003a) (w 0x1c001858d0c8a 0x4e05286d2801f 0x3e2002c56d0009 0xc24984e30092)) (q (w 0xde40bb81be802b 0x3f200ec9230122 0x2c39f4027800e 0x5e00b80268017) (w 0x1c009c0130c51 0xa403887228053 0x5c39586ff0e4e 0x5c40054005800a))))) (q (q (q (q (w 0x160078857000a 0x1dc09580110ec9 0xc002802704ae 0x165400086e2801f) (w 0x3c39387230936 0xc0028589004e 0x4080800a8003 0x2e00887228003)) (q (w 0x1cac37f82f70025 0xdf401382b300ee 0x160038003000a 0x140008197004d) (w 0xcd4000c0070062 0xc2bf8220800b 0x4e01e8000801f 0x126c2d7802311fd))) (q (q (w 0x1cfc08883d70e46 0x49c2c4800113da 0xc1d68027000a 0x954093800a802f) (w 0xeb40138005002e 0x4404a400b8006 0x1400982550246 0x1cf2002c003004e)) (q (w 0x1b4c052801d05ee 0x1439586ff035a 0x4013837d0016 0x600380310006) (w 0x161bc81cb0355 0x1d9a005c0cd0001 0x29442e4011800e 0x512009c0070c52)))) (q (q (q (w 0x16ac3ce401782f2 0x14c000401d800e 0xdf43cf82f7177e 0x18f42d0801d061e) (w 0x4c67f8b570dc6 0x96409840238006 0x7410484930046 0xc0098cff0b42)) (q (w 0x18441d5834a8047 0x2cac31e820900ca 0xc6c36c888900ea 0x2c5ab86e310f6) (w 0x8c01f82b10006 0x2d5c36b86b5003a 0x124c2c485a119fe 0x1e72005c0030026))) (q (q (w 0x19a011c0070276 0x42c5c987070826 0x1a9c21c8d81076e 0x3ac35a8889183a) (w 0x153427084d10a92 0x1b64370820d03f2 0x23fc2d7860d0dae 0x83c50b88870756)) (q (w 0xf5c011812704b2 0x124c005809b0166 0xc00985a10b12 0x2e000814f0002) (w 0x60c04881b50019 0x8e12a88fe801b 0x9e005849f0301 0x1cc4013806f0001)))))) (q (q (q (q (q (w 0x272450b86e30c7a 0xc0098cff0936 0x740068c2c804f 0x76003801319fe) (w 0x1e82014c5630f65 0xa41d58563001a 0x4c67f800b003a 0xd1450b400b804e)) (q (w 0x1c001849b0f3a 0x340938022801b 0x4c013800b03fe 0xc2c48cff0936) (w 0x1692005c001029e 0x2941b6400d81a2 0x35a009c0070c52 0x15a400c84bb031a))) (q (q (w 0x1f2c009854500e2 0x443ce87090f6e 0x1c001800b06f2 0x72c012817a8023) (w 0x4a408784bb0012 0xde400881cf07e6 0x4e00080030016 0x4c45d80050021)) (q (w 0x18a405283588023 0x5ec0044013800e 0xde4094810f0976 0x18200cc0010006) (w 0x32400c8351099a 0x22243b2877d0e06 0x151424985950db2 0x442c4837d0026)))) (q (q (q (w 0xd6200ec0030016 0x2c00e83f30252 0x18a4052801a803b 0x1584226401b800e) (w 0x5ec0d7814b0abe 0x4073800b031e 0xc24d81e88047 0x3ec00d8023004b)) (q (w 0x44087838f0012 0x4314801d06f2 0x1ac0064023800e 0xde40088021147a) (w 0xfc4314801d0936 0x8600380030016 0x22240ed815901fd 0x165437186d9114e))) (q (q (w 0xf2400e849b0b12 0x2c00f862900a2 0x9e00380030042 0x1f84267800d151d) (w 0xfc401080270e3a 0x18a40528023003e 0x7400583790022 0xc9c3d9400d800e)) (q (w 0x1b8c31e830f0f3e 0x860018589135e 0x126c1be8019010a 0x344d786e30a8a) (w 0xc008801d0b12 0x1ac00785ac8033 0x222436b86b50f66 0xf2431e830f0db2))))) (q (q (q (q (w 0x126c47f81071436 0x2c00f816d0536 0x16244d786e310f6 0x3e00180110412) (w 0x1b5c35a82b100e1 0x2c00f863d061e 0x16244d786e30936 0x32ba011c0030022)) (q (w 0x2cb42fa81a105d6 0x2b0434583090a46 0x41c00780230fc2 0x5b450d88ff0536) (w 0x18741878019003e 0x1ad443d88a70c7a 0x26bc36b86e30dbe 0x1624005800d0412))) (q (q (w 0xc00e849b0022 0x72c0a980b0801b 0x4a408784bb0012 0xde400681cf07e6) (w 0x3600180010016 0x8dc0ac80150289 0x285c37188a70eca 0x440b6809b0026)) (q (w 0x4001800d0166 0x564002400f8efa 0x285c37188a7046e 0x73c3148765007e) (w 0x26c008800b001e 0x160038003001a 0x229c11b81590289 0x5b400d8b570dc6)))) (q (q (q (w 0x26c0598005039e 0x2c3148011001a 0x9400080070006 0x1e00280110036) (w 0x1c1be8021002d 0x2dc00480050022 0x462007c001001a 0x1cc44a401382a6)) (q (w 0x6dc265824b0a6e 0x2e41bc832101d2 0x2dc004800f0026 0x3405980070a8a) (w 0x3c0b080010006 0x360420640098016 0xf3c2c782950a42 0x49435a887b005a))) (q (w 0x160c36b86e3023a 0xfc07c89af11fe 0x126c00382090012 0x3404d80b3000a) (w 0x400185890022 0xa000c001029e 0x465b400383d6 0x30496))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h84 h89 h91 h92 h93 h95 h105 h107 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4118,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1196,Z2374,Z3324⟩,⟨(R u7 Z340 7),Z1541,(R Z2619 u19 19),Z3666⟩,⟨Z702,(R Z1870 u108 108),Z2791,Z3897⟩,⟨Z909,(R u44 Z2130 44),(R u57 Z2925 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4136,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1229 u84 84),Z2404,Z3388⟩,⟨Z450,(R (R Z1632 u28 28) u64 64),Z2660,Z3754⟩,⟨Z768,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2811,Z3939⟩,⟨(R (R Z995 u19 19) u28 28),(R u60 (R u44 Z2233 44) 60),Z3158,Z4022⟩⟩,⟨⟨⟨Z182,Z4156,Z182,Z182⟩,(R (R Z1339 u89 89) u122 122),Z2477,Z3528⟩,⟨Z486,Z1734,(R u37 Z2706 37),Z3823⟩,⟨Z797,(R u101 Z1938 101),Z2857,Z3959⟩,⟨Z1102,(R u101 Z2311 101),Z3211,(R Z4071 u107 107)⟩⟩,⟨⟨(R Z295 u69 69),Z1520,Z2560,Z3611⟩,⟨(R (R Z647 u69 69) u73 73),Z1787,Z2767,Z3863⟩,⟨Z873,Z2031,Z2891,Z3979⟩,⟨(R u7 Z1143 7),Z2354,Z3299,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z4122,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,Z1200,Z2378,Z3335⟩,⟨(R u7 Z344 7),Z1545,Z2647,Z3690⟩,⟨(R u7 Z714 7),(R u37 Z1879 37),Z2795,Z3909⟩,⟨(R Z913 u84 84),(R u105 Z2148 105),(R u60 (R u57 Z3001 57) 60),Z4006⟩⟩,⟨⟨⟨Z87,(R Z4141 u107 107),Z87,Z87⟩,(R u57 Z1245 57),Z2418,Z3420⟩,⟨Z459,(R (R Z1655 u92 92) u95 95),(R u60 Z2665 60),Z3763⟩,⟨Z775,(R u37 Z1908 37),Z2829,Z3945⟩,⟨Z1050,(R u60 (R u44 Z2239 44) 60),(R (R Z3179 u58 58) u64 64),(R Z4026 u107 107)⟩⟩,⟨⟨⟨Z247,Z4161,Z247,Z247⟩,(R (R u93 (R Z1498 u89 89) 93) u125 125),Z2485,Z3545⟩,⟨(R u91 (R u75 Z525 75) 91),Z1752,(R u101 Z2742 101),Z3827⟩,⟨Z801,Z1958,Z2863,Z3965⟩,⟨Z1107,Z2329,(R Z3234 u64 64),Z4075⟩⟩,⟨⟨(R u7 Z316 7),(R u93 Z1529 93),(R Z2566 u58 58),Z3616⟩,⟨Z665,(R u44 Z1820 44),Z2771,Z3873⟩,⟨Z879,Z2051,Z2902,(R Z3985 u84 84)⟩,⟨(R u71 Z1165 71),Z2359,Z3306,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1205,Z2382,Z3353⟩,⟨(R u71 Z366 71),Z1563,Z2651,Z3710⟩,⟨(R u75 (R u71 Z736 71) 75),(R u37 Z1885 37),Z2799,Z3921⟩,⟨(R u91 (R u83 Z958 83) 91),(R (R Z2196 u11 11) u41 41),(R u57 Z3013 57),Z4010⟩⟩,⟨⟨⟨Z153,(R Z4146 u107 107),Z153,Z153⟩,(R (R Z1310 u28 28) u58 58),(R u44 Z2446 44),Z3471⟩,⟨Z478,(R u37 (R u1 Z1672 1) 37),Z2676,Z3780⟩,⟨Z785,(R u37 Z1912 37),Z2834,Z3950⟩,⟨(R u93 Z1058 93),Z2276,(R (R Z3184 u58 58) u64 64),Z4030⟩⟩,⟨⟨(R Z269 u5 5),Z1512,(R u57 Z2493 57),Z3564⟩,⟨(R u44 Z559 44),Z1756,Z2755,Z3833⟩,⟨Z808,(R u37 (R u7 Z1974 7) 37),(R Z2881 u64 64),Z3970⟩,⟨Z1116,Z2339,(R (R (R Z3259 u95 95) u123 123) u125 125),Z4081⟩⟩,⟨⟨(R u71 Z322 71),(R u93 Z1533 93),(R (R Z2589 u113 113) u122 122),Z3620⟩,⟨Z680,(R u44 Z1833 44),Z2777,Z3877⟩,⟨Z883,Z2055,Z2908,(R Z3990 u84 84)⟩,⟨Z1184,Z2366,(R Z3313 u124 124),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4132 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1222,Z2389,Z3382⟩,⟨Z386,Z1608,(R u60 Z2655 60),Z3745⟩,⟨(R u75 (R u71 Z749 71) 75),(R u101 Z1892 101),Z2804,Z3929⟩,⟨(R (R Z991 u19 19) u28 28),(R u44 Z2228 44),(R u57 Z3110 57),Z4015⟩⟩,⟨⟨⟨Z160,Z4151,Z160,Z160⟩,(R (R Z1335 u89 89) u92 92),(R Z2459 u64 64),Z3510⟩,⟨Z482,Z1726,(R (R Z2697 u84 84) u124 124),Z3813⟩,⟨Z791,(R u101 Z1933 101),Z2843,Z3954⟩,⟨(R Z1072 u69 69),(R u37 Z2291 37),(R (R Z3206 u122 122) u125 125),Z4067⟩⟩,⟨⟨Z290,Z1516,Z2541,Z3570⟩,⟨(R (R Z598 u92 92) u108 108),(R Z1761 u97 97),Z2762,Z3859⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),(R Z2885 u64 64),Z3974⟩,⟨Z1127,Z2346,Z3292,Z4089⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1537,Z2594,Z3645⟩,⟨Z697,(R Z1866 u108 108),Z2784,Z3882⟩,⟨Z897,(R u121 (R u105 Z2096 105) 121),(R u57 Z2919 57),(R Z3994 u84 84)⟩,⟨Z1191,Z2370,Z3318,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4119,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1197,Z2375,Z3327⟩,⟨(R u7 Z341 7),Z1542,Z2626,Z3668⟩,⟨Z703,(R u37 Z1873 37),Z2792,(R Z3899 u84 84)⟩,⟨Z910,(R u44 Z2132 44),(R u57 Z2927 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4138,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1231 u84 84),Z2408,Z3390⟩,⟨Z452,Z1646,(R u60 Z2661 60),Z3756⟩,⟨Z770,Z1905,Z2813,(R Z3940 u84 84)⟩,⟨(R Z996 u28 28),(R u60 (R u44 Z2235 44) 60),Z3166,Z4023⟩⟩,⟨⟨⟨Z185,Z4157,Z185,Z185⟩,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R Z2482 u108 108),Z3530⟩,⟨(R Z487 u73 73),Z1749,(R u37 Z2710 37),Z3824⟩,⟨Z798,(R u101 Z1939 101),Z2858,(R Z3960 u84 84)⟩,⟨Z1103,(R u105 (R u101 Z2313 101) 105),Z3226,Z4072⟩⟩,⟨⟨(R u7 Z305 7),(R Z1525 u29 29),(R Z2562 u58 58),Z3613⟩,⟨Z652,(R (R (R Z1813 u67 67) u97 97) u107 107),Z2768,Z3864⟩,⟨Z875,Z2033,Z2896,(R Z3980 u84 84)⟩,⟨(R u7 Z1149 7),Z2355,Z3300,Z4101⟩⟩⟩,⟨⟨⟨⟨Z35,Z4123,Z35,Z35⟩,Z1201,Z2379,Z3337⟩,⟨(R u71 Z361 71),Z1546,Z2648,Z3691⟩,⟨(R u7 Z719 7),(R u37 Z1880 37),Z2796,Z3915⟩,⟨(R Z914 u84 84),(R u105 Z2150 105),(R u60 (R u57 Z3002 57) 60),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4142 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1288,(R Z2430 u107 107),Z3452⟩,⟨Z460,(R Z1656 u95 95),Z2666,Z3773⟩,⟨Z777,(R u37 Z1909 37),Z2830,Z3946⟩,⟨(R u93 Z1051 93),(R u60 (R u44 Z2240 44) 60),(R (R Z3180 u58 58) u64 64),Z4027⟩⟩,⟨⟨⟨Z261,Z4163,Z261,Z261⟩,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R Z2486 u108 108),Z3548⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),Z1753,(R (R Z2748 u113 113) u125 125),Z3828⟩,⟨Z802,(R u37 (R u7 Z1962 7) 37),Z2872,Z3966⟩,⟨Z1109,Z2332,(R Z3235 u64 64),Z4077⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u93 Z1530 93),(R Z2567 u58 58),Z3617⟩,⟨Z675,Z1825,Z2772,Z3874⟩,⟨Z880,Z2052,Z2903,(R Z3987 u84 84)⟩,⟨(R u83 (R u71 Z1167 71) 83),Z2361,Z3310,(R Z4106 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4129,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1210,Z2383,Z3359⟩,⟨(R u71 Z367 71),(R (R Z1574 u27 27) u29 29),(R u60 Z2652 60),Z3713⟩,⟨(R u71 Z740 71),(R u37 (R Z1888 u5 5) 37),Z2800,(R Z3923 u107 107)⟩,⟨(R u91 (R u83 Z961 83) 91),(R u44 Z2224 44),(R u60 (R u44 Z3060 44) 60),Z4011⟩⟩,⟨⟨⟨Z155,Z4147,Z155,Z155⟩,(R (R Z1311 u28 28) u58 58),(R u44 Z2448 44),Z3472⟩,⟨Z479,(R u37 (R u1 Z1678 1) 37),Z2679,Z3783⟩,⟨Z787,(R u37 Z1913 37),Z2837,Z3951⟩,⟨(R u93 Z1060 93),(R u37 Z2278 37),Z3199,Z4032⟩⟩,⟨⟨(R Z270 u5 5),Z1513,(R u57 Z2497 57),Z3566⟩,⟨(R u44 Z564 44),Z1757,Z2757,Z3835⟩,⟨(R u83 (R u65 Z840 65) 83),(R u101 (R u71 Z1988 71) 101),Z2882,Z3971⟩,⟨Z1123,Z2341,(R (R (R Z3260 u95 95) u123 123) u125 125),Z4082⟩⟩,⟨⟨(R u71 Z330 71),(R u93 Z1534 93),(R (R Z2591 u113 113) u122 122),Z3632⟩,⟨Z682,(R u44 Z1836 44),Z2780,Z3879⟩,⟨Z884,Z2056,Z2909,(R (R Z3991 u84 84) u107 107)⟩,⟨Z1186,Z2367,(R Z3315 u124 124),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4133,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1223,Z2392,Z3384⟩,⟨Z440,(R (R Z1628 u28 28) u64 64),(R u60 Z2656 60),Z3746⟩,⟨Z758,(R u101 Z1895 101),Z2806,Z3931⟩,⟨(R (R Z992 u19 19) u28 28),(R u60 (R u44 Z2229 44) 60),(R u57 Z3111 57),Z4016⟩⟩,⟨⟨⟨Z161,Z4152,Z161,Z161⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2463,Z3512⟩,⟨Z483,Z1728,(R (R Z2698 u84 84) u124 124),Z3816⟩,⟨Z794,(R u101 Z1934 101),Z2847,Z3955⟩,⟨Z1076,(R Z2299 u41 41),(R (R Z3207 u122 122) u125 125),Z4068⟩⟩,⟨⟨Z291,Z1517,Z2548,Z3602⟩,⟨(R u93 Z628 93),(R Z1763 u97 97),Z2764,Z3860⟩,⟨Z866,Z2011,Z2887,Z3975⟩,⟨Z1128,Z2348,Z3293,Z4091⟩⟩,⟨⟨Z334,Z1538,Z2615,Z3661⟩,⟨Z699,Z1867,Z2786,Z3883⟩,⟨Z899,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),(R u57 Z2920 57),(R Z3995 u84 84)⟩,⟨Z1193,Z2371,Z3319,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4120,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1198,Z2376,Z3328⟩,⟨(R u7 Z342 7),Z1543,(R u83 Z2627 83),Z3670⟩,⟨Z704,(R u37 Z1874 37),Z2793,Z3901⟩,⟨(R Z911 u84 84),Z2135,(R (R u57 (R Z2929 u41 41) 57) u58 58),Z4003⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4139,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1233 u84 84),Z2411,Z3412⟩,⟨Z454,(R (R Z1653 u92 92) u95 95),(R u60 Z2662 60),Z3757⟩,⟨Z772,(R u37 Z1906 37),Z2815,Z3941⟩,⟨Z1023,(R u44 Z2236 44),Z3168,Z4024⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4158,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),(R Z2483 u108 108),Z3531⟩,⟨(R Z490 u73 73),Z1750,(R u101 Z2729 101),Z3825⟩,⟨Z799,(R u101 Z1940 101),Z2859,Z3961⟩,⟨Z1105,(R u101 Z2317 101),(R Z3232 u64 64),Z4073⟩⟩,⟨⟨(R u7 Z306 7),(R u93 Z1527 93),(R Z2563 u58 58),Z3614⟩,⟨Z657,(R (R (R Z1817 u67 67) u97 97) u107 107),Z2769,Z3866⟩,⟨Z877,Z2048,Z2899,(R Z3981 u84 84)⟩,⟨(R u71 Z1158 71),Z2356,Z3304,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4124,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1202,Z2380,Z3339⟩,⟨(R u71 Z363 71),Z1552,(R u60 Z2649 60),Z3696⟩,⟨(R u7 Z725 7),(R u37 Z1882 37),Z2797,Z3917⟩,⟨(R Z916 u84 84),(R u105 Z2152 105),(R u57 Z3010 57),Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4143 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1296,(R Z2434 u107 107),Z3458⟩,⟨Z462,(R (R Z1657 u92 92) u95 95),(R u60 Z2667 60),Z3776⟩,⟨Z778,(R u37 Z1910 37),Z2832,Z3948⟩,⟨(R u93 Z1054 93),(R u60 (R u44 Z2242 44) 60),(R (R Z3181 u58 58) u64 64),Z4028⟩⟩,⟨⟨⟨Z264,Z4164,Z264,Z264⟩,Z1500,(R Z2487 u108 108),Z3551⟩,⟨Z546,Z1754,Z2753,Z3829⟩,⟨Z803,(R u37 (R u7 Z1971 7) 37),Z2875,Z3968⟩,⟨Z1112,Z2333,(R Z3236 u64 64),Z4078⟩⟩,⟨⟨(R u71 Z320 71),(R u93 Z1531 93),Z2580,Z3618⟩,⟨Z676,(R u44 Z1829 44),Z2773,Z3875⟩,⟨Z881,Z2053,Z2906,(R Z3988 u84 84)⟩,⟨(R u71 Z1171 71),Z2362,(R Z3311 u124 124),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4130,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1212,Z2385,Z3373⟩,⟨(R u71 Z368 71),(R (R Z1579 u27 27) u29 29),Z2653,Z3716⟩,⟨(R u75 (R u71 Z742 71) 75),(R u101 Z1889 101),Z2802,Z3925⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R u60 (R u44 Z2226 44) 60),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4012⟩⟩,⟨⟨⟨Z157,Z4148,Z157,Z157⟩,(R (R Z1312 u28 28) u58 58),Z2450,Z3488⟩,⟨Z480,Z1712,Z2685,Z3784⟩,⟨Z788,(R u37 Z1915 37),Z2839,(R Z3952 u107 107)⟩,⟨(R u93 Z1064 93),(R u37 Z2284 37),Z3200,Z4033⟩⟩,⟨⟨Z285,Z1514,(R u57 Z2499 57),Z3568⟩,⟨(R u75 Z573 75),Z1758,Z2758,Z3854⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1997 71) 101),(R Z2883 u64 64),(R Z3972 u107 107)⟩,⟨Z1124,Z2343,(R (R Z3262 u95 95) u123 123),Z4085⟩⟩,⟨⟨(R u71 Z331 71),(R u93 Z1535 93),(R (R Z2592 u113 113) u122 122),Z3633⟩,⟨Z685,Z1845,Z2781,Z3880⟩,⟨Z887,Z2057,Z2910,(R Z3992 u84 84)⟩,⟨Z1187,Z2368,(R Z3316 u124 124),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4134,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1224,Z2394,Z3385⟩,⟨Z443,(R (R Z1629 u28 28) u64 64),(R u60 Z2658 60),Z3752⟩,⟨Z761,(R u101 Z1896 101),Z2807,Z3935⟩,⟨(R Z993 u19 19),(R u44 Z2230 44),(R u57 Z3116 57),Z4019⟩⟩,⟨⟨⟨Z163,Z4153,Z163,Z163⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2465,Z3515⟩,⟨Z484,Z1729,Z2700,Z3820⟩,⟨Z795,(R u101 Z1936 101),Z2850,Z3956⟩,⟨Z1097,(R u101 Z2304 101),(R Z3208 u125 125),Z4069⟩⟩,⟨⟨Z292,Z1518,Z2554,Z3604⟩,⟨(R u93 Z635 93),Z1765,Z2765,Z3861⟩,⟨Z868,Z2025,Z2888,Z3976⟩,⟨(R u7 Z1137 7),Z2349,Z3294,Z4093⟩⟩,⟨⟨(R u7 Z338 7),Z1539,(R Z2616 u19 19),Z3663⟩,⟨Z700,(R Z1868 u108 108),Z2788,Z3886⟩,⟨Z907,Z2117,(R u57 Z2922 57),(R Z3997 u84 84)⟩,⟨Z1194,Z2372,Z3321,(R Z4116 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4121,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1199,Z2377,Z3333⟩,⟨(R u7 Z343 7),Z1544,(R (R Z2641 u113 113) u123 123),Z3689⟩,⟨(R u7 Z713 7),(R u37 Z1875 37),Z2794,Z3903⟩,⟨(R Z912 u84 84),(R (R Z2142 u41 41) u58 58),(R u60 (R u57 Z3000 57) 60),Z4005⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4140 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1244 57),Z2412,Z3415⟩,⟨Z457,(R (R Z1654 u92 92) u95 95),(R u60 Z2664 60),Z3762⟩,⟨Z774,(R u37 Z1907 37),Z2824,Z3942⟩,⟨(R (R Z1049 u5 5) u29 29),(R u60 (R u44 Z2237 44) 60),Z3178,Z4025⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4160,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z2484 u108 108),Z3534⟩,⟨(R Z491 u73 73),Z1751,(R u101 Z2736 101),Z3826⟩,⟨Z800,Z1957,Z2860,Z3962⟩,⟨Z1106,(R u105 (R u101 Z2320 101) 105),(R Z3233 u64 64),Z4074⟩⟩,⟨⟨(R u7 Z315 7),(R u93 Z1528 93),(R Z2565 u58 58),Z3615⟩,⟨Z663,Z1818,Z2770,Z3868⟩,⟨Z878,Z2049,Z2900,(R Z3984 u84 84)⟩,⟨(R u83 (R u71 Z1161 71) 83),Z2358,Z3305,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4125,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1203,Z2381,Z3352⟩,⟨(R u71 Z365 71),Z1562,Z2650,Z3708⟩,⟨(R u71 Z733 71),(R u37 Z1883 37),Z2798,Z3918⟩,⟨(R u91 (R u83 Z954 83) 91),(R (R Z2169 u108 108) u122 122),(R u57 Z3011 57),(R Z4009 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4145 u107 107),Z141,Z141⟩,Z1305,Z2435,Z3469⟩,⟨Z477,(R u37 (R u1 Z1666 1) 37),Z2674,Z3778⟩,⟨Z780,(R u37 Z1911 37),Z2833,Z3949⟩,⟨Z1056,(R u60 (R u44 Z2243 44) 60),(R Z3183 u58 58),Z4029⟩⟩,⟨⟨⟨Z267,Z4167,Z267,Z267⟩,Z1511,(R u57 Z2490 57),Z3563⟩,⟨Z557,Z1755,Z2754,Z3830⟩,⟨Z804,(R u37 (R u7 Z1973 7) 37),(R Z2880 u64 64),Z3969⟩,⟨Z1113,Z2335,(R (R Z3258 u123 123) u125 125),Z4079⟩⟩,⟨⟨(R u71 Z321 71),(R u93 Z1532 93),(R (R Z2588 u113 113) u122 122),Z3619⟩,⟨Z679,Z1831,Z2776,Z3876⟩,⟨Z882,Z2054,Z2907,(R Z3989 u84 84)⟩,⟨Z1182,Z2365,(R Z3312 u124 124),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4131,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1217,Z2388,Z3380⟩,⟨(R u71 Z370 71),Z1606,Z2654,Z3733⟩,⟨(R u71 Z746 71),(R u101 Z1891 101),Z2803,Z3927⟩,⟨Z982,(R u44 Z2227 44),(R u57 Z3106 57),Z4013⟩⟩,⟨⟨⟨Z158,Z4149,Z158,Z158⟩,(R (R Z1314 u28 28) u58 58),(R u44 Z2453 44),Z3509⟩,⟨Z481,Z1724,(R (R Z2695 u84 84) u124 124),Z3787⟩,⟨Z790,(R u101 Z1932 101),Z2841,Z3953⟩,⟨(R u93 Z1067 93),(R u37 Z2285 37),(R (R Z3205 u122 122) u125 125),Z4065⟩⟩,⟨⟨Z287,Z1515,Z2511,Z3569⟩,⟨Z583,(R Z1760 u97 97),Z2760,Z3858⟩,⟨(R u83 (R u65 Z849 65) 83),(R u101 (R u71 Z1999 71) 101),(R Z2884 u64 64),Z3973⟩,⟨Z1126,Z2345,(R (R (R Z3263 u95 95) u123 123) u125 125),(R Z4087 u107 107)⟩⟩,⟨⟨(R u71 Z332 71),(R u93 Z1536 93),(R Z2593 u122 122),Z3635⟩,⟨Z687,(R Z1865 u108 108),Z2783,Z3881⟩,⟨Z895,Z2059,Z2911,(R Z3993 u84 84)⟩,⟨Z1189,Z2369,Z3317,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4135,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1228,Z2401,Z3386⟩,⟨Z446,(R (R Z1631 u28 28) u64 64),Z2659,Z3753⟩,⟨Z764,(R u101 Z1901 101),Z2808,Z3937⟩,⟨(R (R Z994 u19 19) u28 28),(R u60 (R u44 Z2231 44) 60),(R u57 Z3117 57),Z4020⟩⟩,⟨⟨⟨Z178,Z4154,Z178,Z178⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2470,Z3519⟩,⟨Z485,Z1732,(R u37 Z2703 37),Z3821⟩,⟨Z796,(R u101 Z1937 101),Z2855,Z3958⟩,⟨Z1098,(R u105 (R u101 Z2307 101) 105),(R (R Z3209 u122 122) u125 125),Z4070⟩⟩,⟨⟨Z293,Z1519,Z2557,Z3610⟩,⟨(R u93 Z641 93),Z1773,Z2766,Z3862⟩,⟨Z869,Z2028,Z2890,Z3978⟩,⟨(R u7 Z1139 7),Z2351,Z3298,Z4095⟩⟩,⟨⟨(R u7 Z339 7),Z1540,(R Z2618 u19 19),Z3665⟩,⟨Z701,(R Z1869 u108 108),Z2790,Z3895⟩,⟨Z908,(R u44 Z2128 44),(R u57 Z2923 57),(R Z3998 u84 84)⟩,⟨Z1195,Z2373,Z3322,(R Z4117 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
