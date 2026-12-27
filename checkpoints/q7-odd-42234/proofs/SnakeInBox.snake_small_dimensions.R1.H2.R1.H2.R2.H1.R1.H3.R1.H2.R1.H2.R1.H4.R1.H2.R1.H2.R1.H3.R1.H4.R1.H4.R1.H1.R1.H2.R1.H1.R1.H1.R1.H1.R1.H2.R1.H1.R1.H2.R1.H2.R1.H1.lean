import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408169) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 12214255640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687883331) (lf 123709622460577)) (node (node (lf 1302673) (lf 3342673) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 15436611686) (lf 7449600047) (lf 7449600047)) (lf 7449731147) (lf 7315480619)) (node (node (lf 819742003734659206) (lf 3408249) (lf 819742003734659206) (lf 819742003734659206)) (lf 34638576050203) (lf 122610110881943) (lf 3080313)) (node (node (lf 4228112407) (lf 1105937) (lf 4228112407) (lf 4228112407)) (lf 106115691421873) (lf 139103053717709) (lf 3285391))) (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508168) (lf 589864) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 12101424440460528091144) (lf 1876069)) (node (node (lf 1450129) (lf 3490135) (lf 1450129) (lf 1450129)) (node (lf 12953460911) (lf 136353669906516) (lf 12953460911) (lf 12953460911)) (lf 53331750412361) (lf 13429788191944442740780)) (node (node (lf 32437673615379) (lf 3383707) (lf 32437673615379) (lf 32437673615379)) (lf 68723570810925) (lf 136354476007636) (lf 70926889492573)) (node (node (lf 53328528793625) (lf 14227767303) (lf 53328528793625) (lf 53328528793625)) (lf 9445602264933595545776) (lf 52232909938767) (lf 3293453))) (node (node (node (lf 1237127) (lf 3522875) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 123157382692916) (lf 3288703019) (lf 3288703019)) (lf 113263389532354) (lf 127558718357668)) (node (node (lf 46731190509587) (lf 3408225) (lf 46731190509587) (lf 46731190509587)) (node (lf 103366442524820) (lf 138553498501216) (lf 103366442524820) (lf 103366442524820)) (lf 6107586627) (lf 7449927727)) (node (node (lf 981886983952621714) (lf 1187973) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472877) (lf 53332555817037) (lf 8657952863)) (node (node (lf 10699552938607316860963) (lf 196625) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 13624713411) (lf 1008928926708973726) (lf 3211543))) (node (node (node (lf 1417361) (lf 3260743) (lf 1417361) (lf 1417361)) (node (lf 11879686309) (lf 12886425658) (lf 11879686309) (lf 11879686309)) (lf 13758980293) (lf 131407143297191)) (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (lf 104465954168982) (lf 121510330671253) (lf 15906513073)) (node (node (lf 14832345243) (lf 14228168788) (lf 14832345243) (lf 14832345243)) (lf 4228309039) (lf 105181121531399715726983196) (lf 141304224751809)) (node (node (lf 99517413499043) (lf 14362001425) (lf 99517413499043) (lf 99517413499043)) (lf 117111747289283) (lf 12987084341976450596896) (lf 3211553)))) (node (node (node (node (lf 286727) (lf 3522857) (lf 286727) (lf 286727)) (node (lf 127005338427555) (lf 14227767320) (lf 127005338427555) (lf 127005338427555)) (lf 118211393151171) (lf 9445746397716005126304)) (node (node (lf 1433735) (lf 3277139) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 14362001480) (lf 16040468655) (lf 16040468655)) (lf 100949364644900102929465414) (lf 1630363545496207402)) (node (node (lf 18143619768341) (lf 3506553) (lf 18143619768341) (lf 18143619768341)) (lf 1414163272302936090) (lf 122060287959190) (lf 141303956054201)) (node (node (lf 10805829787) (lf 327687) (lf 10805829787) (lf 10805829787)) (lf 106115691389089) (lf 9298167940976811344028) (lf 3416479))) (node (node (node (lf 73733) (lf 3522869) (lf 73733) (lf 73733)) (node (lf 3959808043) (lf 15033172008) (lf 3959808043) (lf 3959808043)) (lf 1663051) (lf 59930162274341)) (node (node (lf 1812111379) (lf 3440987) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 125358687682646) (lf 33538661720085) (lf 33538661720085)) (lf 12396644407632502259728) (lf 16980484301)) (node (node (lf 10404368998033204142098) (lf 3506559) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187765) (lf 52232909905947) (lf 1711438235534458972)) (node (node (lf 123705863954589) (lf 14630469639) (lf 123705863954589) (lf 123705863954589)) (lf 9445602263833815416992) (lf 6376087583) (lf 3244303))) (node (node (node (lf 79791760533807327459983364) (lf 3211583) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703013) (lf 138550545711156) (lf 3288703013) (lf 3288703013)) (lf 1679437) (lf 61029808365639)) (node (node (lf 46732801155093) (lf 3375461) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (lf 51132995625029) (lf 16040960233)) (node (node (lf 4093878299) (lf 1089576) (lf 4093878299) (lf 4093878299)) (lf 7084401006900703232156) (lf 68725718605909) (lf 210015311741022)) (node (node (lf 93469629776035) (lf 12080021521) (lf 93469629776035) (lf 93469629776035)) (lf 46734143692867) (lf 1843297) (lf 3408153))) (node (node (node (lf 1679517) (lf 3424585) (lf 1679517) (lf 1679517)) (node (lf 15906218149) (lf 119859250413626) (lf 15906218149) (lf 15906218149)) (lf 15906513101) (lf 127558852591782)) (node (node (lf 30238650343447) (lf 3506539) (lf 30238650343447) (lf 30238650343447)) (lf 106115288719541) (lf 120960574849172) (lf 1153052362330144976)) (node (node (lf 12684861589) (lf 14630821978) (lf 12684861589) (lf 12684861589)) (lf 106115691405487) (lf 123709890978005) (lf 17249018081)) (node (node (lf 810742502000967812) (lf 15033171985) (lf 810742502000967812) (lf 810742502000967812)) (lf 954875284410613892) (lf 141302345490653) (lf 3457315)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035923583015338118) (lf 15301640216) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 963883583311200390) (lf 827491)) (node (node (lf 1695919) (lf 3424597) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 15435874376) (lf 12819226791) (lf 12819226791)) (lf 16040730831) (lf 1941613)) (node (node (lf 10330320810210796666888) (lf 3375485) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819325083) (lf 123709622509781) (lf 140754200232120)) (node (node (lf 10671579287) (lf 12214255623) (lf 10671579287) (lf 10671579287)) (lf 106115557171377) (lf 1826911) (lf 3547567))) (node (node (node (lf 1220741) (lf 3473719) (lf 1220741) (lf 1220741)) (node (lf 102816082665643) (lf 16912449576) (lf 102816082665643) (lf 102816082665643)) (lf 5302214723) (lf 13134568224772871192612)) (node (node (lf 10109185061857406386195) (lf 3195229) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 169328347742228) (lf 123159932829786) (lf 169328347742228) (lf 169328347742228)) (lf 1008921229322190992) (lf 1135037413527748780)) (node (node (lf 120407194837147) (lf 3309953) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665325) (lf 12765570287955624935450) (lf 1711436585126035516)) (node (node (lf 1008894837821505680) (lf 15301640199) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 5570601027) (lf 123710025195735) (lf 3391763))) (node (node (node (lf 630801) (lf 3547567) (lf 630801) (lf 630801)) (node (lf 7315234853) (lf 116560447045686) (lf 7315234853) (lf 7315234853)) (lf 7315497035) (lf 1612349146651181094)) (node (node (lf 83418980840616371454885892) (lf 3506533) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 170427993604118) (lf 1531274456545771588) (lf 16040927441)) (node (node (lf 6241394717) (lf 12214902838) (lf 6241394717) (lf 6241394717)) (lf 9298010295745849426076) (lf 53332555767885) (lf 2105473)) (node (node (lf 55528894275619) (lf 12482723857) (lf 55528894275619) (lf 55528894275619)) (lf 46734412161093) (lf 70925010329681) (lf 3522841))) (node (node (node (lf 385041) (lf 3162443) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (lf 8707854109071898132676) (lf 16712016103)) (node (node (lf 47832447049751) (lf 3359091) (lf 47832447049751) (lf 47832447049751)) (lf 105565532897460) (lf 52232641470487) (lf 1153052362061512880)) (node (node (lf 1302559) (lf 15301910628) (lf 1302559) (lf 1302559)) (lf 105015911309487) (lf 121510733455565) (lf 1157563659344150720)) (node (node (lf 1368103) (lf 15435874321) (lf 1368103) (lf 1368103)) (lf 1026937276964839556) (lf 123710025179297) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 10920688686960707141640) (lf 12080021544) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 40136939708425) (lf 6913024067)) (node (node (lf 270353) (lf 3359063) (lf 270353) (lf 270353)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (lf 16040714439) (lf 8389501005)) (node (node (lf 1261025489527668744) (lf 3473789) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 33539064504349) (lf 123159866687700) (lf 2072763)) (node (node (lf 14966579351) (lf 1572871) (lf 14966579351) (lf 14966579351)) (lf 141300197728433) (lf 6510338135) (lf 3178765))) (node (node (node (lf 73735) (lf 3391803) (lf 73735) (lf 73735)) (node (lf 102266259734699) (lf 12080185396) (lf 102266259734699) (lf 102266259734699)) (lf 113813212455107) (lf 128108474179749)) (node (node (lf 84672462880915) (lf 3277151) (lf 84672462880915) (lf 84672462880915)) (node (lf 103916265447573) (lf 138553095848026) (lf 103916265447573) (lf 103916265447573)) (lf 5704933395) (lf 7449927727)) (node (node (lf 120407194820755) (lf 1106053) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021021) (lf 14832853147) (lf 16980353213)) (node (node (lf 2617548835) (lf 16643981319) (lf 2617548835) (lf 2617548835)) (lf 6644359235) (lf 123710025162911) (lf 3227925))) (node (node (node (lf 368669) (lf 3227973) (lf 368669) (lf 368669)) (node (lf 11879686315) (lf 125356540198966) (lf 11879686315) (lf 11879686315)) (lf 6241755205) (lf 13208364209366475784230)) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (lf 105015777091735) (lf 1531274456545656852) (lf 15906709713)) (node (node (lf 85837127663781805736280084) (lf 1572997) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638576148511) (lf 68725987057693) (lf 70926889590881)) (node (node (lf 55528894341157) (lf 589841) (lf 55528894341157) (lf 55528894341157)) (lf 97926090784102505085681668) (lf 70925010313249) (lf 3277083))) (node (node (node (lf 647175) (lf 3457359) (lf 647175) (lf 647175)) (node (lf 3154468903) (lf 14362869846) (lf 3154468903) (lf 3154468903)) (lf 6376005711) (lf 7449976907)) (node (node (lf 100615985488019) (lf 3506547) (lf 100615985488019) (lf 100615985488019)) (lf 1531963) (lf 1540278906820018198) (lf 2039929)) (node (node (lf 6375612447) (lf 16644087928) (lf 6375612447) (lf 6375612447)) (lf 864796144299262110) (lf 139103322218709) (lf 3219847)) (node (node (lf 56628003282983) (lf 16912449553) (lf 56628003282983) (lf 56628003282983)) (lf 56629748359235) (lf 141302345474265) (lf 3227943))))) (node (node (node (node (node (lf 286725) (lf 3424553) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 12482723864) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 56630687948871) (lf 9445746397716005191888)) (node (node (lf 1433745) (lf 3162451) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 16644571256) (lf 11879702699) (lf 11879702699)) (lf 6375989319) (lf 7449894987)) (node (node (lf 963857191810515078) (lf 3424633) (lf 963857191810515078) (lf 963857191810515078)) (lf 1414164371881812010) (lf 119311441649815) (lf 25233981561)) (node (node (lf 6375596055) (lf 1187975) (lf 6375596055) (lf 6375596055)) (lf 106115691421857) (lf 139103053717661) (lf 3293443))) (node (node (node (lf 1597603) (lf 3424565) (lf 1597603) (lf 1597603)) (node (lf 1333091880732491784) (lf 14227767336) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1477220814650114056) (lf 59930162520133)) (node (node (lf 1712273) (lf 3539287) (lf 1712273) (lf 1712273)) (node (lf 12953460909) (lf 138552693194836) (lf 12953460909) (lf 12953460909)) (lf 53331750395977) (lf 16980484325)) (node (node (lf 50031738740763) (lf 3408255) (lf 50031738740763) (lf 50031738740763)) (lf 68723570810909) (lf 1794139) (lf 70926889492541)) (node (node (lf 53328528777241) (lf 14228185172) (lf 53328528777241) (lf 53328528777241)) (lf 9445602264933595545760) (lf 6376087639) (lf 3326221))) (node (node (node (lf 1368199) (lf 3178813) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 125356405981236) (lf 3020251173) (lf 3020251173)) (lf 119860593524939) (lf 129757741613220)) (node (node (lf 46732801122323) (lf 3440993) (lf 46732801122323) (lf 46732801122323)) (node (lf 101167217803412) (lf 126459138850916) (lf 101167217803412) (lf 101167217803412)) (lf 6107586579) (lf 16040911055)) (node (node (lf 1286173) (lf 196613) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 68725987057755) (lf 8657952831)) (node (node (lf 11208532131) (lf 1187864) (lf 11208532131) (lf 11208532131)) (lf 13624729795) (lf 1008928926708908190) (lf 3227927))) (node (node (node (lf 1679505) (lf 3342663) (lf 1679505) (lf 1679505)) (node (lf 12685025453) (lf 12482838586) (lf 12685025453) (lf 12685025453)) (lf 14832738507) (lf 130857454854342)) (node (node (lf 17044108140563) (lf 3391851) (lf 17044108140563) (lf 17044108140563)) (lf 101167352037526) (lf 120960776315076) (lf 17248886993)) (node (node (lf 10805813397) (lf 14362001413) (lf 10805813397) (lf 10805813397)) (lf 4228309023) (lf 105181121531399715726917660) (lf 17249050849)) (node (node (lf 125905692565667) (lf 14362484822) (lf 125905692565667) (lf 125905692565667)) (lf 125907840311491) (lf 12987084341976316379168) (lf 3244321)))) (node (node (node (node (lf 548871) (lf 3162411) (lf 548871) (lf 548871)) (node (lf 127005875298467) (lf 14362001432) (lf 127005875298467) (lf 127005875298467)) (lf 127007486173379) (lf 9445746397715736690848)) (node (node (lf 1695879) (lf 3342675) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 14630469704) (lf 11745452199) (lf 11745452199)) (lf 14027448523) (lf 1630363545496010794)) (node (node (lf 13745439023113) (lf 3539321) (lf 13745439023113) (lf 13745439023113)) (lf 1414164371814563866) (lf 118761685827734) (lf 136904835801273)) (node (node (lf 10805829783) (lf 1105960) (lf 10805829783) (lf 10805829783)) (lf 141300197744825) (lf 9298167940976811278492) (lf 3449251))) (node (node (node (lf 172037) (lf 3359031) (lf 172037) (lf 172037)) (node (lf 3959775267) (lf 15301640232) (lf 3959775267) (lf 3959775267)) (lf 5302231115) (lf 1603340847750594628)) (node (node (lf 5570207763) (lf 3490139) (lf 5570207763) (lf 5570207763)) (node (lf 1387141674136010772) (lf 126458199326806) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14027448525) (lf 16980484269)) (node (node (lf 10404369013426501156891) (lf 3539327) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115557187757) (lf 50033349713947) (lf 1711438235534458940)) (node (node (lf 123708011454623) (lf 14630838362) (lf 123708011454623) (lf 123708011454623)) (lf 1597507) (lf 6376054863) (lf 3260687))) (node (node (node (lf 79791760605864921497911300) (lf 3244351) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094042157) (lf 102266795671606) (lf 4094042157) (lf 4094042157)) (lf 5436448843) (lf 56631493189671)) (node (node (lf 46732801187861) (lf 3391845) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 138553901154406) (lf 34638307581975) (lf 34638307581975)) (lf 51132995624981) (lf 17248936173)) (node (node (lf 6241361947) (lf 12080021509) (lf 6241361947) (lf 6241361947)) (lf 9298023808194401697964) (lf 51133398294557) (lf 210015311740990)) (node (node (lf 1351717) (lf 12080783412) (lf 1351717) (lf 1351717)) (lf 55530236715075) (lf 53332690051153) (lf 3424537))) (node (node (node (lf 1679533) (lf 3457353) (lf 1679533) (lf 1679533)) (node (lf 15906349229) (lf 123157785346106) (lf 15906349229) (lf 15906349229)) (lf 14832738501) (lf 130857387475110)) (node (node (lf 47830836387863) (lf 3342701) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 990910679573102740) (lf 1153052362330144944)) (node (node (lf 14832345237) (lf 15033171973) (lf 14832345237) (lf 14832345237)) (lf 106115691405471) (lf 123709890977997) (lf 17249018049)) (node (node (lf 1026915284114751620) (lf 15033573472) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1026932878448541828) (lf 123710025212065) (lf 3522851)))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 15435874328) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1035941177349128326) (lf 6778806339)) (node (node (lf 927837191354318982) (lf 3473749) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452263) (lf 16643981384) (lf 16040452263) (lf 16040452263)) (lf 13893198023) (lf 8389501029)) (node (node (lf 1261025489527685140) (lf 3391869) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 855787295844155546) (lf 136903762043093) (lf 136904768684216)) (node (node (lf 12819095707) (lf 12214919222) (lf 12819095707) (lf 12819095707)) (lf 106115557171361) (lf 53332690034775) (lf 3383707))) (node (node (node (lf 1351813) (lf 3506487) (lf 1351813) (lf 1351813)) (node (lf 102815948431523) (lf 100067638165556) (lf 102815948431523) (lf 102815948431523)) (lf 6107553867) (lf 1603340847750348836)) (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (node (lf 1387141674136010772) (lf 125358956118106) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5839167571) (lf 1957999)) (node (node (lf 102814874558611) (lf 57349) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665309) (lf 12765561280206010400794) (lf 17249050861)) (node (node (lf 1008911880453079184) (lf 15301927012) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 6644342851) (lf 123710025195727) (lf 3490067))) (node (node (node (lf 237573) (lf 3424579) (lf 237573) (lf 237573)) (node (lf 7315365933) (lf 117659958689846) (lf 7315365933) (lf 7315365933)) (lf 5436448837) (lf 13208364209366475784230)) (node (node (lf 99516339626131) (lf 3539301) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036613654) (lf 1531274456545771540) (lf 16040927409)) (node (node (lf 4093878293) (lf 12482723845) (lf 4093878293) (lf 4093878293)) (lf 9298023808193998979228) (lf 68725987057749) (lf 8658067577)) (node (node (lf 29140078370853) (lf 12483436602) (lf 29140078370853) (lf 29140078370853)) (lf 55530505183301) (lf 53332689952801) (lf 3162395))) (node (node (node (lf 647185) (lf 3195211) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 1695823) (lf 16712016101)) (node (node (lf 84022336846697872777953286) (lf 3391859) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136351858475188) (lf 47834326425623) (lf 1153051262549885104)) (node (node (lf 2214846491) (lf 15435874309) (lf 2214846491) (lf 2214846491)) (lf 105015911309471) (lf 139103053766869) (lf 3162371)) (node (node (lf 30239321546787) (lf 15436226662) (lf 30239321546787) (lf 30239321546787)) (lf 1630279) (lf 141302345490641) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3260721) (lf 1335431) (lf 1335431)) (node (lf 1333091880732508196) (lf 12214255656) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 44535120453641) (lf 6913024035)) (node (node (lf 401425) (lf 3408215) (lf 401425) (lf 401425)) (node (lf 26941189365801) (lf 123159530176596) (lf 26941189365801) (lf 26941189365801)) (lf 16040845519) (lf 8389500973)) (node (node (lf 1269787) (lf 3506557) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 1117015867454570708) (lf 1794235)) (node (node (lf 14966841503) (lf 1572999) (lf 14966841503) (lf 14966841503)) (lf 141300197728417) (lf 53332690001951) (lf 3195149))) (node (node (node (lf 188423) (lf 3440955) (lf 188423) (lf 188423)) (node (lf 102266125508770) (lf 116560312827956) (lf 102266125508770) (lf 102266125508770)) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 125359358771296) (lf 101716973625493) (lf 101716973625493)) (lf 6107619411) (lf 909391)) (node (node (lf 837756402579759250) (lf 139269) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557138605) (lf 999920078253801626) (lf 141304224653533)) (node (node (lf 2885984291) (lf 16644104312) (lf 2885984291) (lf 2885984291)) (lf 6644392003) (lf 122610245099727) (lf 3277077))) (node (node (node (lf 630829) (lf 3342661) (lf 630829) (lf 630829)) (node (lf 11611234469) (lf 126456051843126) (lf 11611234469) (lf 11611234469)) (lf 7315497029) (lf 131407277777095)) (node (node (lf 810733704834072708) (lf 3457383) (lf 810733704834072708) (lf 810733704834072708)) (lf 101717107859607) (lf 121510599237829) (lf 15906709681)) (node (node (lf 10805813403) (lf 589829) (lf 10805813403) (lf 10805813403)) (lf 4228341815) (lf 68725718556749) (lf 1729453183732744288)) (node (node (lf 88253503491431971867082756) (lf 1187912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97926681079912863791333380) (lf 70925010214945) (lf 3522845))) (node (node (node (lf 647199) (lf 3178833) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 14631305306) (lf 7449468971) (lf 7449468971)) (lf 7449747535) (lf 7449976875)) (node (node (lf 118208171532435) (lf 3539315) (lf 118208171532435) (lf 118208171532435)) (lf 34638710399019) (lf 1540282755446259734) (lf 25233981561)) (node (node (lf 2080595991) (lf 16912449541) (lf 2080595991) (lf 2080595991)) (lf 864796144030826654) (lf 123709890928797) (lf 3227907)) (node (node (lf 56628540153895) (lf 16912621692) (lf 56628540153895) (lf 56628540153895)) (lf 47834058006599) (lf 123709890961569) (lf 3260711))))) (node (node (node (node (node (lf 548869) (lf 3457321) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1572888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 98531217785703672605851654) (lf 8302034753247350751392)) (node (node (lf 1695889) (lf 3195219) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 16913006716) (lf 11879702695) (lf 11879702695)) (lf 7449731143) (lf 7449894955)) (node (node (lf 963870385950048390) (lf 3449251) (lf 963870385950048390) (lf 963870385950048390)) (lf 1414164371881811994) (lf 122609976533143) (lf 141303956185305)) (node (node (lf 6375858207) (lf 196615) (lf 6375858207) (lf 6375858207)) (lf 141300197744829) (lf 9298167940976811344076) (lf 3326211))) (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1400875) (lf 14362001448) (lf 1400875) (lf 1400875)) (lf 1477224663142154248) (lf 59930162520101)) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 119861129461846) (lf 864788446912544912) (lf 864788446912544912)) (lf 12396576851988690042896) (lf 15906676941)) (node (node (lf 50031738707987) (lf 3441023) (lf 50031738707987) (lf 50031738707987)) (lf 11658617006051033448476) (lf 52233044189211) (lf 70926889361469)) (node (node (lf 10625473221738958618640) (lf 14362001415) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9445602264933595480224) (lf 52232909938719) (lf 3162383))) (node (node (node (lf 1630343) (lf 3277117) (lf 1630343) (lf 1630343)) (node (lf 4094009387) (lf 126455917625396) (lf 4094009387) (lf 4094009387)) (lf 119860459299010) (lf 1062977070777794724)) (node (node (lf 29139004497941) (lf 3490145) (lf 29139004497941) (lf 29139004497941)) (node (lf 103366241058964) (lf 136354743648356) (lf 103366241058964) (lf 103366241058964)) (lf 102157552558725185994768402) (lf 16040911023)) (node (node (lf 2214830107) (lf 1089560) (lf 2214830107) (lf 2214830107)) (lf 139100905971885) (lf 53332555816989) (lf 8657821759)) (node (node (lf 11476967587) (lf 327697) (lf 11476967587) (lf 11476967587)) (lf 111063963566275) (lf 1008928926440472734) (lf 3277079))) (node (node (node (lf 1286277) (lf 3375433) (lf 1286277) (lf 1286277)) (node (lf 15906250925) (lf 116560715481146) (lf 15906250925) (lf 15906250925)) (lf 15906480331) (lf 130857454854310)) (node (node (lf 30238247673875) (lf 3441003) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552431766) (lf 120960776315028) (lf 17248886961)) (node (node (lf 12684894365) (lf 14362386518) (lf 12684894365) (lf 12684894365)) (lf 11732412989545260630046) (lf 105181121517887267174711324) (lf 17249050817)) (node (node (lf 125906229436579) (lf 14630469649) (lf 125906229436579) (lf 125906229436579)) (lf 125908377182403) (lf 123710025212121) (lf 3277089)))) (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 14630469656) (lf 127005875364007) (lf 127005875364007)) (lf 127008023044291) (lf 9445746396616225063072)) (node (node (lf 1433759) (lf 3375445) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 15033172040) (lf 12819226795) (lf 12819226795)) (lf 14027448519) (lf 1630362445313294378)) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (lf 12819341499) (lf 999917878962077846) (lf 140754200363224)) (node (node (lf 12819112095) (lf 12080021511) (lf 12819112095) (lf 12819112095)) (lf 106115691323553) (lf 9298154428528259072156) (lf 3482023))) (node (node (node (lf 303109) (lf 3408183) (lf 303109) (lf 303109)) (node (lf 10994520702001000833058) (lf 15435874344) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5167996995) (lf 1603340847750594596)) (node (node (lf 1812127763) (lf 3539291) (lf 1812127763) (lf 1812127763)) (node (lf 169328817643556) (lf 136353804124246) (lf 169328817643556) (lf 169328817643556)) (lf 15101206735) (lf 139104127590605)) (node (node (lf 87421711769747) (lf 3178881) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187741) (lf 12765570287955625001034) (lf 1711438235534327868)) (node (node (lf 123708011454621) (lf 15033171975) (lf 123708011454621) (lf 123708011454621)) (lf 4765294659) (lf 6376054815) (lf 3293455))) (node (node (node (lf 237585) (lf 3277119) (lf 237585) (lf 237585)) (node (lf 7315267629) (lf 12886392886) (lf 7315267629) (lf 7315267629)) (lf 5167996997) (lf 61029808136231)) (node (node (lf 83417800140907063963435012) (lf 3424613) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 170428463505446) (lf 138555109113976) (lf 170428463505446) (lf 170428463505446)) (lf 46734814781461) (lf 16040960209)) (node (node (lf 2214830101) (lf 12080685108) (lf 2214830101) (lf 2214830101)) (lf 9298023808194401697948) (lf 68725718605901) (lf 210015311609918)) (node (node (lf 29139809902627) (lf 12214255633) (lf 29139809902627) (lf 29139809902627)) (lf 46734412128323) (lf 70925010329693) (lf 3473689))) (node (node (node (lf 918828892453732484) (lf 3490121) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8707709976289488486564) (lf 125356808634426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15906480325) (lf 15638257893)) (node (node (lf 47832447000599) (lf 3285391) (lf 47832447000599) (lf 47832447000599)) (lf 136902151184567) (lf 1761367) (lf 1071986469257216176)) (node (node (lf 14832607389) (lf 15033475168) (lf 14832607389) (lf 14832607389)) (lf 106115691372719) (lf 139103322218715) (lf 141303956119745)) (node (node (lf 1026919682161262724) (lf 15301640209) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1026937276495052932) (lf 123710025179345) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 16643981336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1035945575395639430) (lf 6778806307)) (node (node (lf 1187857) (lf 3490133) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 16912449608) (lf 16040583343) (lf 16040583343)) (lf 16040714443) (lf 7315693645)) (node (node (lf 1261021641035644936) (lf 3416479) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1548349) (lf 136904298930391) (lf 1153058409375531192)) (node (node (lf 14966579355) (lf 12482723847) (lf 14966579355) (lf 14966579355)) (lf 141300197728441) (lf 53332690034767) (lf 3178761))) (node (node (node (lf 1613957) (lf 3522871) (lf 1613957) (lf 1613957)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (lf 6107521091) (lf 130307766132933)) (node (node (lf 10403094675) (lf 3342685) (lf 10403094675) (lf 10403094675)) (node (lf 1387141674136010772) (lf 126458467762266) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 6107603027) (lf 909415)) (node (node (lf 120407060603027) (lf 1105925) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021045) (lf 12765570287405265141786) (lf 16980484317)) (node (node (lf 1008911880453062800) (lf 15435874311) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 5033746499) (lf 123710025195679) (lf 3522835))) (node (node (node (lf 368645) (lf 3178821) (lf 368645) (lf 368645)) (node (lf 90673421238059478307651620) (lf 119858981978166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6241787981) (lf 1612345298024710182)) (node (node (lf 117108525670547) (lf 3359079) (lf 117108525670547) (lf 117108525670547)) (lf 1396149973036613654) (lf 1531270608053633044) (lf 16040730801)) (node (node (lf 6241361941) (lf 12483338298) (lf 6241361941) (lf 6241361941)) (lf 1564735) (lf 53332555767837) (lf 8658067553)) (node (node (lf 55528357437477) (lf 1572881) (lf 55528357437477) (lf 55528357437477)) (lf 55531042054213) (lf 70925010329633) (lf 3195163))) (node (node (node (lf 253959) (lf 3342667) (lf 253959) (lf 253959)) (node (lf 4228259887) (lf 1572936) (lf 4228259887) (lf 4228259887)) (lf 5436465227) (lf 136355080093924)) (node (node (lf 84023517438318590189256710) (lf 3424627) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136352328261814) (lf 1540282755446358086) (lf 811091)) (node (node (lf 2214846487) (lf 15436128358) (lf 2214846487) (lf 2214846487)) (lf 864796144299327662) (lf 121510733455517) (lf 3187075)) (node (node (lf 56627600613411) (lf 16643981329) (lf 56627600613411) (lf 56627600613411)) (lf 43435608825923) (lf 123710025113761) (lf 3162407)))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 10920688686960707141640) (lf 12482723880) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1477224663142154308) (lf 811075)) (node (node (lf 663569) (lf 3424599) (lf 663569) (lf 663569)) (node (lf 1369121227842879504) (lf 125358553464916) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 8781650092566125297862) (lf 68726792429645)) (node (node (lf 32437539397651) (lf 3539325) (lf 32437539397651) (lf 32437539397651)) (lf 68723570860077) (lf 136354006221012) (lf 16913219770)) (node (node (lf 8191210140627843104918) (lf 589831) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288670369) (lf 6510338127) (lf 3244301))) (node (node (node (lf 319495) (lf 3473723) (lf 319495) (lf 319495)) (node (lf 102266259726498) (lf 117659824472116) (lf 102266259726498) (lf 102266259726498)) (lf 120410282221763) (lf 129757943210180)) (node (node (lf 29138736029715) (lf 3342687) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915996881045) (lf 126458870415456) (lf 103915996881045) (lf 103915996881045)) (lf 5839151171) (lf 909359)) (node (node (lf 981871590655615122) (lf 1187845) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138589) (lf 1810525) (lf 139104127525053)) (node (node (lf 6644080675) (lf 16912449543) (lf 6644080675) (lf 6644080675)) (lf 97322144410151951708749891) (lf 122610245099679) (lf 3326229))) (node (node (node (lf 9887797121271134814212) (lf 3162439) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992683) (lf 136351656640566) (lf 12684992683) (lf 12684992683)) (lf 7315628109) (lf 131407277777063)) (node (node (lf 954848892909928580) (lf 3506535) (lf 954848892909928580) (lf 954848892909928580)) (lf 105015642742935) (lf 121510599237781) (lf 17248919761)) (node (node (lf 10537361557) (lf 1089608) (lf 10537361557) (lf 10537361557)) (lf 4228341807) (lf 68725718556701) (lf 17249050873)) (node (node (lf 88255274378863047984037892) (lf 14227767313) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97926681115941660810297348) (lf 12987084341976450695248) (lf 3522847))) (node (node (node (lf 647215) (lf 3211601) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 15033958496) (lf 4228243495) (lf 4228243495)) (lf 5302214727) (lf 7315677259)) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (lf 34638710399003) (lf 12617996332616565440534) (lf 25233981561)) (node (node (lf 4228112411) (lf 16912523388) (lf 4228112411) (lf 4228112411)) (lf 860289795624386718) (lf 139103322218701) (lf 3252619)) (node (node (lf 56628540137507) (lf 327704) (lf 56628540137507) (lf 56628540137507)) (lf 56630151028807) (lf 141302345474257) (lf 3309863))))) (node (node (node (node (node (lf 155655) (lf 3506473) (lf 155655) (lf 155655)) (node (lf 100617059360931) (lf 589848) (lf 100617059360931) (lf 100617059360931)) (lf 98531217821735768159698950) (lf 9445746397716005191840)) (node (node (lf 1302663) (lf 3227987) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 14227767368) (lf 12819243183) (lf 12819243183)) (lf 7449862223) (lf 1630363545496207434)) (node (node (lf 963870386419851398) (lf 3473785) (lf 963870386419851398) (lf 963870386419851398)) (lf 11584834534455803985946) (lf 122060287959238) (lf 141303956185273)) (node (node (lf 86441664369572614550798358) (lf 1105944) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691389105) (lf 8265136760400524181660) (lf 3350935))) (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 3959791659) (lf 14630469672) (lf 3959791659) (lf 3959791659)) (lf 1477224663142137864) (lf 55531981545509)) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (lf 12396644407632502292496) (lf 15906676909)) (node (node (lf 10404224882845128286226) (lf 3473791) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11658900734477227884572) (lf 51133398278171) (lf 68726792364093)) (node (node (lf 10625756950164884652048) (lf 14362402902) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9445602264933327044768) (lf 6376087631) (lf 3211535))) (node (node (node (lf 40134926082057) (lf 3162431) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234859) (lf 136351522422836) (lf 7315234859) (lf 7315234859)) (lf 119860593516738) (lf 1892455)) (node (node (lf 46731190542357) (lf 3514795) (lf 46731190542357) (lf 46731190542357)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 1744981) (lf 131407076245678)) (node (node (lf 1946378261) (lf 327685) (lf 1946378261) (lf 1946378261)) (lf 139100905971869) (lf 51133398294605) (lf 7449862207)) (node (node (lf 11476983971) (lf 1187880) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 1004422578034032798) (lf 3375385))) (node (node (node (lf 1417373) (lf 3408201) (lf 1417373) (lf 1417373)) (node (lf 12684992677) (lf 117660227125306) (lf 12684992677) (lf 12684992677)) (lf 14027432133) (lf 1071984270166769830)) (node (node (lf 47830433718291) (lf 3457387) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 118761551593620) (lf 15638077617)) (node (node (lf 14832378013) (lf 14630469637) (lf 14832378013) (lf 14832378013)) (lf 106115691405495) (lf 105181121531399715324264476) (lf 141304224555201)) (node (node (lf 125906229502117) (lf 14630920282) (lf 125906229502117) (lf 125906229502117)) (lf 125908377247941) (lf 123710025212113) (lf 3391779)))) (node (node (node (node (lf 548899) (lf 3260715) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 15033171992) (lf 819750800901554310) (lf 819750800901554310)) (lf 127008023109831) (lf 6913040483)) (node (node (lf 1695903) (lf 3391829) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 15301640264) (lf 16040452267) (lf 16040452267)) (lf 14966989007) (lf 1630363544824922154)) (node (node (lf 10330320810210796666888) (lf 3219847) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819325099) (lf 122060220711062) (lf 140754200363192)) (node (node (lf 14966595743) (lf 12080701492) (lf 14966595743) (lf 14966595743)) (lf 141300197744817) (lf 9298167940976408625308) (lf 3514795))) (node (node (node (lf 565253) (lf 3424567) (lf 565253) (lf 565253)) (node (lf 96218878664867) (lf 16643981352) (lf 96218878664867) (lf 96218878664867)) (lf 6107537483) (lf 1603336999258325028)) (node (node (lf 5570224147) (lf 3178845) (lf 5570224147) (lf 5570224147)) (node (lf 169328817643540) (lf 138552827412566) (lf 169328817643540) (lf 169328817643540)) (lf 15101206733) (lf 139104127590573)) (node (node (lf 102815008792731) (lf 3211649) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472891) (lf 12765570287955625000986) (lf 14020102025498287898684)) (node (node (lf 864779649745649808) (lf 15033491552) (lf 864779649745649808) (lf 864779649745649808)) (lf 5033730115) (lf 105784551419033653416149022) (lf 3326223))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 4094009381) (lf 12214403126) (lf 4094009381) (lf 4094009381)) (lf 6241755211) (lf 1612349146651181126)) (node (node (lf 83418980732527781374738436) (lf 3457381) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 170428463505430) (lf 51132995510293) (lf 16040960177)) (node (node (lf 4093911069) (lf 12214255621) (lf 4093911069) (lf 4093911069)) (lf 9298023808194401632412) (lf 68725718605853) (lf 210014103650366)) (node (node (lf 55528088969251) (lf 12215001142) (lf 55528088969251) (lf 55528088969251)) (lf 55531042021443) (lf 53332690051105) (lf 3490073))) (node (node (node (lf 253969) (lf 3539273) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (lf 15906611405) (lf 136904835916005)) (node (node (lf 47832446984211) (lf 3482023) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184565) (lf 52232641470535) (lf 1153052362329948336)) (node (node (lf 8117414157133615939732) (lf 15301640197) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691372703) (lf 123709890977949) (lf 17248821441)) (node (node (lf 1026919682631049348) (lf 15302008932) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8412670172895966150788) (lf 141302345490649) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 16912449560) (lf 22542605918217) (lf 22542605918217)) (lf 44535120453701) (lf 843875)) (node (node (lf 139273) (lf 3539285) (lf 139273) (lf 139273)) (node (lf 8781505959783715651750) (lf 117661971955796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14966972615) (lf 7315693613)) (node (node (lf 1261025489527685128) (lf 3441021) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33539064504365) (lf 136904298930389) (lf 2072795)) (node (node (lf 12819095703) (lf 12483354682) (lf 12819095703) (lf 12819095703)) (lf 106115557105825) (lf 6510338139) (lf 3227913))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 95669055742114) (lf 12886376500) (lf 95669055742114) (lf 95669055742114)) (lf 12175256455500821782594) (lf 130307766132901)) (node (node (lf 10403111059) (lf 3244383) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 136354072559706) (lf 103916265447589) (lf 103916265447589)) (lf 5704933443) (lf 7449927759)) (node (node (lf 102815008776339) (lf 1089543) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021037) (lf 14967087323) (lf 16980484285)) (node (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (lf 5570617411) (lf 123710025162959) (lf 3195157))) (node (node (node (lf 630789) (lf 3195205) (lf 630789) (lf 630789)) (node (lf 97318390292645) (lf 123157516910646) (lf 97318390292645) (lf 97318390292645)) (lf 7315529805) (lf 1612349146650951718)) (node (node (lf 117110136283283) (lf 3408231) (lf 117110136283283) (lf 117110136283283)) (lf 105015777091751) (lf 12544200348022960848916) (lf 17248919785)) (node (node (lf 6241624093) (lf 1572869) (lf 6241624093) (lf 6241624093)) (lf 34638576148527) (lf 68725987057741) (lf 8658034785)) (node (node (lf 55528894308389) (lf 1573009) (lf 55528894308389) (lf 55528894308389)) (lf 55531042086981) (lf 53332555735073) (lf 3244315))) (node (node (node (lf 385031) (lf 3457357) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 14228652116) (lf 7449485359) (lf 7449485359)) (lf 5436465223) (lf 7449976931)) (node (node (lf 84023517546408279781031942) (lf 3473779) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136352328261812) (lf 1540282755446358038) (lf 24831082578)) (node (node (lf 4228128799) (lf 16643981317) (lf 4228128799) (lf 4228128799)) (lf 864796144299327646) (lf 123709890928845) (lf 3195139)) (node (node (lf 30239724216359) (lf 16644186232) (lf 30239724216359) (lf 30239724216359)) (lf 47833655337027) (lf 123709890961617) (lf 3211559)))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 1333088032240467976) (lf 1572904) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 12101424440460528091144) (lf 811043)) (node (node (lf 1319057) (lf 3473751) (lf 1319057) (lf 1319057)) (node (lf 106114751783085) (lf 126458065109076) (lf 106114751783085) (lf 106114751783085)) (lf 1712209) (lf 68726792429613)) (node (node (lf 50031738724379) (lf 3359103) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860061) (lf 136354476007638) (lf 2072701)) (node (node (lf 1318945) (lf 1105992) (lf 1318945) (lf 1318945)) (lf 7121298999747529801888) (lf 6510338079) (lf 3260685))) (node (node (node (lf 581639) (lf 3506491) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 119858847760436) (lf 1417261) (lf 1417261)) (lf 120410416439491) (lf 129757943210148)) (node (node (lf 46730922074131) (lf 3375457) (lf 46730922074131) (lf 46730922074131)) (node (lf 103366442524836) (lf 136354475212896) (lf 103366442524836) (lf 103366442524836)) (lf 5839151123) (lf 7449927759)) (node (node (lf 981886983952629915) (lf 1089553) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472885) (lf 53332555817045) (lf 1153060608667254972)) (node (node (lf 2886000675) (lf 16912539772) (lf 2886000675) (lf 2886000675)) (lf 13356277955) (lf 1008928926708973774) (lf 3162391))) (node (node (node (lf 1286289) (lf 3227975) (lf 1286289) (lf 1286289)) (node (lf 15906218155) (lf 138550679928886) (lf 15906218155) (lf 15906218155)) (lf 100344827939109294114947140) (lf 128108608413863)) (node (node (lf 954862087049461892) (lf 3539303) (lf 954862087049461892) (lf 954862087049461892)) (lf 104465954168998) (lf 119311307415701) (lf 17248919729)) (node (node (lf 12684861595) (lf 14227767301) (lf 12684861595) (lf 12684861595)) (lf 4228341791) (lf 105180088500219139439820828) (lf 141304224751841)) (node (node (lf 88255274414894044026257412) (lf 14228267092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 97926681115943859833552900) (lf 12987084341976450695200) (lf 3178785))) (node (node (node (lf 9961593105864873607174) (lf 3260753) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449468967) (lf 15302393956) (lf 7449468967) (lf 7449468967)) (lf 6375989323) (lf 7315677227)) (node (node (lf 118209782210711) (lf 3375481) (lf 118209782210711) (lf 118209782210711)) (lf 33539064422427) (lf 122610110881991) (lf 25233981561)) (node (node (lf 6375596059) (lf 1187847) (lf 6375596059) (lf 6375596059)) (lf 106115691421881) (lf 139103322218653) (lf 3260675)) (node (node (lf 56628540203047) (lf 12080021528) (lf 56628540203047) (lf 56628540203047)) (lf 56630687899719) (lf 123709890896033) (lf 3375401))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x258c5dd8977000605ec0708053000224cc5e5894f01ee1efc3e087c30eea1de43be87df102a1f543d48bd902512f76289871297b30154029893b005a00ac014894717b225cc4ab81a70b2e2f744a582b1103e20843c98789123e20043a7821904ee0a725eec93d126a24ec016802912662d245de820d06de024c239840f00fe142c289895f16c6223444787930f12247c400874f04ee08625ecc94700aa24ec016802b0052191c5ec896b0b2e255c5ee894b0562207c41087930f12247c400874f04321b0414e4bdd85da24d40138b49177a0a44108801f03860afc161833d070a03745edc5130e212f66016802b005214545ea894b05622f5e41087891002087a5eac2eb17a92d8e017802b16c52f563b4871097a7144c3864bd18ce21c325e5cbcb128d2f3e3378712976b20ac3c98bb4979b0bbc3874bcb805a00a410f87ff17931e4c41582cc978f1dac4ab4bc5859a2b8440f4bc38f12235a5ddc00317752f063ab85970e992efe2c88508977b0ba41704bbb928e2ee60168029176f01f410f4bb58ffe087a5d9c5bd0a1d2eae49d89330dfe23fc3c9891f0e9a1d2c2438baa97631acc3324baf8f122eb648086fe97571b0403f48298f2220a2001c003128d2ea61a0806c974f240448a882105612e963c78894974713545d0c8cf11de224a5cfc4d5173b0ac45cdc8951733231c4134b97922a223a5cac2b10c5e2e4e5818824972314545a34b8f91fe2e36490891e970f183c5c34b8b8c9e2e2659c88fe970f00bc016862f170b2c4c3804b83920e1c0a5b2c3fd0c9d2d76307862e968321ac477890690c3247c3c9885f91fe1bfa3fcc8fd0ff11fee176870e85572e0c387400383e2038400180ed129e0aac4bb8b5d05c51fd65b7894a8bb30c0c17fc793106d0aae01680290bb209cc00180ed02f624ec4998b6505562d5c139817b00aa014c49d800111322dc40948b410fa50aae13987f480070bfc0f8817b01c2014c0168029000224cc155894f01ee1efc3e087c50eea1de43c087d50ff62184093800312ee2d244a58b6f10421e24400885f04452dbe016802b05612d7e176871090bf07c45a4894b168a2dbc3c9885f06aa0b945aec2ed12ad2d1614c819f062a0c6c4ab897b05da1d841d4485f8532067c41b8303062a255c176876b0751000e0168029000607e45a285d9844601f65ae8804800700bc0168029000a000c499820500fa09cc4ad84070446108c2ca880685570bfc0bd82cb03f607dc42f8b5f12ee256c02a893b12662d0c14c819f005a00ac2ec886510ce1e4c3c4883710422e1418182ab12a6252c4ab876b06520bbc1d44b858532067c016802b062a255c3b583a917070bbc5c0c2b112952df6337870c96bf05ec0fb81fb10be256c5af893b12662d925b6c909101f108c2cac78f10d90bfe0f882790b2a2df40fd894f02f6203c17f80e116d92dfe20184f5090e193a5bec59502f609e440782ff03e203845b38b6d129d2dee27a874f16f32274482892496db00b401580290446200440287890f1a20844838b6c96cf03b442f4b4d85de2d2e3b5870e90bf24ec017802d005200144998223100e1e3c436895b0bb2108c03f84070f5223f442f459582f609e440782ff03e203840298001169a04a42ca894f16ce258c25d8b4b16de2dde3c988f116eb185c37b4b7392b60ffc2114b718976168420184f496df00b4015881f11fe2db6155894b16922dae380897696d30ba45a74b4b84f21fd60018933040a2d2c3fa4b6784f2000449984ed01ee2d2c3df4b6187e6193a2cac05302f6000413c8b4d025224ec49980ed0b2a25dc5b08b6580fe2d2c3d24b63896a13525b0c95b16bf17644358b5d8f1a2d6e483870096b31a8c39f4b578f262d5647f870096a71c04588cb11104116564b1880f05fe0c0402a893b1266256c2ca8b4380fe2d043d24595805a00ac2ec88670f122084155859512952d063ba8815053917660178029168116562198053127600bc014895705de2d0c40d87810fca069c2508595084e21943c988a5123e1d343a885d90e2214b42898b51896a257a5a7c33f07512d3613c87d316971dd45a24b4985d60b8a5a3c7690e192d1640a8b4380aa24ec14e4b41884611dc213480f80aa014c0018001024e08b43ec88ed101d2cfe18d82ac967b1d4c37e4b3b903e2ce649088d4966f0f543174b358c1e18b2599c3e709be0b1419e8b31867601b2597c4b50ded2cb62898508965709c41164b298c8218fc23686a700d92c9e320863f08da0fa258ec49916392c9614a86c301252c8e44788cb09aa18bc05d81cb05892c863a9874a963f1844349868691c324844704b1d852a024a58dc6110d1d2c6646a8b1792421ffa58ac4f7141e03b452b4b1391962c4648a8900961f03c407781fc961b0b343288b0b90622c2647788da83fb07f40ff8ad795ae0042583c1cb0c852c16483862b16071e344674b0183ae28a257fc0ed059d2bf61ea84d095f707ec1664af795ee226257cc78910420aba57bc79311192ba600881d915d12bd648787e095e71e9c578c05d15df1de43cd4aed8ee60042575c01115d301743b9890d0f312b9e486877295cb0b34571c8ff15c324844154adf8d5601b256ec871121a21ea56dc35b0e952b661ea8a8c95af01fc3bb890f0f4d2b563d3807e95a71ca4568c78b122d2b3e478892111fd) (ReplayFast.packedGroup 6 0x30243a5874d090e2e040d387df0fca1dd43c087a510ba21fc5d58407094e3112604c02d00520d54165835b12a60ca41d2829918012d8e3e487cf0f121e3c44789090dfe1d4c3ab897b12d60cfc60d895f16c6302260dc93d004e14442bc84e50e7e036456f4c1987e6127c20f4bc7978e258a5f5c02f00562faa60bc329057d2fde0fd8bb8978f255c61180290056095c4bb87510dfe24243c787cf0232241c3c6886b100a23fc3c9891f01c200b45c0874d05962fda5c0c02f005216442e98c46968b13645b185628f5f22f43c3c07f0f0e1eba41bc31b06090aae46a892110c9095e014802b01c20aac076894f0006255c5c0811904ae20dc4a5486d89662e7a41bc2ed189e254c016802b00520ac440f88210f261e2441b8801183207c44a382e504460d545a2830484af0aac076894f01c22f1c4ab82ed0e1e00a40168b4903e2251c10f88070f1e21b412b4b81805a00ac3e487cd0f121e344108805189a2e025e5c89710520ad22edc88f122a2302155c96301c22f1c5e585150a2625ac4af85db06aa255c60b888f112a1e243c788270556253c5f787f4982f00bc0158c6a85570aac400802d0052306c5fb45db8a2a25ac289895f12b600bc015802918de31b460b85db09b2223c3c48867084d31be28a896b0a26257c4ad802f005600a46368c1709b2223444787930f12247c433874d0b22174c20f83f30a1d31b6017802b005204643e48789111e31ae26c8c178aa614fc604897a97972f1c016802b12ae30a45af894b129e2f2c1658c16983b175c2134bcb96be253c60e8bca98d30efc2094c678d7e1d22632c2eb0e252026352806c8f231e444044803920a200a631cb8d1191316e58c86548fab2e8c59b4003800603843ea80ed18b6253a630c02f005a2d7262fc6a90d56058c0364c5d8d4a1bca62dc957005600a408c87c90f9a1e243c68821100a251c3fa8c5985d200b401482e318af07c410f4adf8d522b7a62acad11045203e40788dc98a72b444484c518c1e193a5b9c60f0ca9095e12b802f00522dca627c36705c131360168029169207c45fb4c498b321d325b5cc2b10011f56001817b01c20004499896316d60b2407b87bf0eea21ec62487d4989712643784c49805600a408c87c90f9a1f3c3c4878d0f1e2084435890916de252c4ab86ff0eae25ac49e893500ae24ec0178029177a0db41b7809308e616dc2538c478a1e0fcc622c41f12b5310e3a886fe988300b4015802902320ad461dcbc90f911f564bb805302f600044998b6b059203dc3e087790faa04a44b18003187530fe1488092987b1e2c4614c3b805e00ac01481190f921f2c3c4878b1042223c4618b6f129630ec61885150a2625ac4af853f09b130ee3a889570eda1d844b5897b0b2e150c2ef4c398b4e1aec3a74c3185d61c425b5c003129e255c5b582cb186130de3ab859d186b1784619c47b0e9130c6016802b005204643e6878d100a2fda614c2ef0e212f2648a882096d7000c015802918522f2408c87c90f9e1e243c7882112122dac60d82ab805a00ac1554c2f8b621422616c867185724544654c29800605ec01580290ea22f2408c87c70f9e1e4c3c7891f121230a44b5805312760004499874d0e9616742cb827f17f130a63a8876d0dfe25da5e4c0031791309e4848c25918e1f3a5e4c02b005204645e487c698471dbc4b54c218d6a196260fc78b12051f4e48687d2983b1c3460dc67112e607ec4a34c0b8e9a121c3a54c098e2e259a5fcc07f02521e9c424c90f0fa9095e3388972800705ec070800304ae03b44ab894f033e2fe44b5884906aa16646048977181625ec3aa874d123e1e4c3ff8c19805a00a45fb4c0b805a00ac60c82ed0ec21c3c013833f16920afc1d481c304c219cc0f54c098b321d5c609484992ae253c4248bed12ed21264a7895712d630244bd87590dfe23fc3c9891f00a6000460581270faa1de442485990e9a1d241408364981725ec4b587590dfe24043c48821005a2cfc5de894a98131d94606894b005a00ac15888210f1224045fdc7570dfd2fe64ab894f033e014c49d80010b92069c3ef87750fa6049c0948c0b0b4630244bb876d183625ec0168bf917f62cfc4a54c1b805a00ac5928c199296305e5fc82b098130d54604897b182b1d4c609c6ff171e1d32604c19f005a00ac6048b258ece24f449a836d06de024c013833f05d20ea415f82e304c2070c0f582110d4612b43368b250dd1302e4ab894f005a00ac605897705da1db45f783a312960c545fc82b4982313d42428748981f1e4c48f874c9817255c605894e981b0cfc17483a2981700b40158bbd1813252c603cb53056130163c48c0392021c02600c219128d2fe6016802917f220825ffcb090ca92ff6017802b17e12fee017802d005600a417587110a2e257c25984d5111e2fe63c4880117ef087c4a34bf58ce61c325f9c3e700d92fc625984d497df0bac1704bbb8f1a20123bec6af00d9095e3be835501c22eec4ab8257129e2fb617682e084af255c1aa8003033e05ec08d805500a624ec016802b0052000412b4beb8aa6136212bc35b06c2254c09387d30eea20544a3825712960ac4410878910020a7410c425785de0ca41cf8313057e095c1418be9838a08da5ddcbbb12ed2f9e4808be5922a244a5f1c51517c31db43864bdf8e9e2f665c6881e8efb)) (q (ReplayFast.packedGroup 6 0x27ec4e18ccb19be0b1459180dd079e029400887730eea1e6402e854b19d1332e66c8ccb09a60f3c6674cdf911e232c4e381d5039e075c4e58cc913ee336c28d8779197627ea3bcc70112121e3c3e788ff0f2622644ef8cd9096618444bf893d012a1a4c31583cf1386333c269855d00ba1e643cd87750ef21dcc3f0801101ce13dc0898179034d146e27685c90a35336e4f18cdb1992271c0e781d503ae244c46581cb0c2233844ef8ce513f61a4c66f4ce58396232c48989c703ae07540e78cc913c6336c67089df1386272c447861100be250467280bb057203740528ceb13d6276c65483d50d22332c29e8cef8ec61cfa675ccd912fe24f404a8ceb079e00443b987750f3201742aa84d3096a33a2675cccb0a7e33a638b89e699cb271c0eb89cb039633a2670c9c313c6271c4fb89cb0a2227ac67582f50eae14444f589db008e184467782c509be137467089fb19ca18ac3488cf38eca1cfa672c3d307963392670c6110d261ca4315845907963382678c53d078e13a2677c315067e27ec676c6930e5533ae4e582e913ad33a665d82c499cf07ec32a4ce592fe24f404a84e901761d5c38189090f1e1f3c08c8ce503462baa672c11501ca338e4eb82e9139d33864bf893d012a1d643818729121214f42ac878f09d201743e780bb0f3204543ba877313ae004417480e5139d336e4e38cc913ee075c4e589131196072c3088cdb13f61a4c670851113d61d643958315057d33864ef8cdf9952276a66ec4b709722baa66dc9c703ae272c0e58cbb057d3366308869507ae18aa665c6110c561364268869519b1332646586111996332266cc4b7199d335e338875d0e1d335608b8cd3905624843e34cc98c561a443498cc899a302ec1614ca1814602846504ccb9996276a667c97f127a025405f80c715d5332e31489c703ae272c48981cb07aa277c6658ccd85de275a665c62100c6018466586b10e6e0afa664ccc913f5332e28b89eb057e0c5466489fb0eaa1caa664c0a301420214041875d0de6331e37786710d8d33163598662998713e420c81148eef243c3bb4af395e601fa660c0ed09f132fe07682d0997b1a3c3448451086d32ee19f89d6997303141574bf181922fc265bc6c70ddd32d63cc805c996716443044cb18b221d3a657cc9d0e592b4e5698902995b12cc655c0c909a532a61ea862a994f1dbc4eb4aed8eea2bb2652c355062a0e92651c3ff09e9327e64f890899431a443794c9f974a134a64ecc6d122d326e06482ae99330f5464bc62b192b2e842684c93844e08ac297852d023e049421a842f15d532465c9862c90e303240eb82b087df2434438434d878211841f7434b869a019c1a54c8f8e5a24443c9891f15b531762578c5c97530d0c5d44c8d88d2119c31e4c8b8d8a08243324c89835a15fc3034c6b881e31aa643c1310a75321623583e89907103464086630a1e1b1436180ff01253206011840d0cc619a4362820e98ff2aec28a8aa898fb2a3428a8a8898f711ac1f74c798d8a1bc263bc09f0146278c4f585150c1531d6030806301461ac43794c73808e0462638c7170b2e2ada5b1c33f058120865b18820970716dc3014805843e20143c68b8297fb2ff43804c6f96261bea636cc1f0df521ae477886a98d71b0c3314baf975e208262cc02d00562e9e5d386fe989b1a4431e4c4783e219aa622c35b189130ce349896e97fb2ff4611cb971201306e3c78908983307c4332480f901e193a604cbfd12c530060f882e297ef1e4c44c84f4978f1ca45dccb8d12212eae3c988d50ca92e06001894296cf2f643a44b63922a20025a2c92111912c962cc8c4916332de427a4af5920a227249dcb19043d206e57b84f48f7f248444c45678ed61c4212bcb391191015e338867300a725cc630896e800b01fc1b287ab11da2132001c00501da253c12b897701d6000c07089570f7e1d5c3a9896b12f6206c4a5805312be2ff444a878f104e2dba029c97b00ae014c49d802b0052131c38b89670976168c5b7881f10421e4c3c488a50f9214bc08c8567034e21fe57a88b0903700ac0148bbd164a067c08c87cd0f1a251c4028c588f7f00ac01486ff120224243c4878f10421f3c08c87f50dfe241c3c6880511fe1e4c48f895700a624ec016802912662ef4174835505c61d343a58c4903e216ac0d387df0eea1e9403f827718011e061ff864e800b095c4bb8963000a1efc029893b005600a4000893310361e243e4890102321bfc0ba87570f01206e4108b6e8f7f00b401580290562208441387890f1e1f244338901112a046412b89770dfe03a40708751033e015c029893b005e00ac3a9875712f625ac0d387e10ef222c43df8b4512bd1efe01780290a2215e4285860d1832256a002c25712ee00144a7895701c2252c4b18bbd005600a43df87510ea61d5c5b1897b12d604640cf8b248f7f095c4bb8005129e255c070894b12c62ef41aa8053127600ac014800112661bfc47f890712121e4c3c6878f123e21ac3e7874d0232060c5c0878181ee069c3df890d0fbd015623c8c32800b095c4bb894b01d22f1c4ab896300aa014c49d802b00522d8c08c80050eae069c3f287811036251c5fb8bb903ee0a745b34005805200ac12b897712c60384074895716c604640cf805700a624ec017800512661bfc47f89070f261e3448f880510d6) (ReplayFast.packedGroup 6 0x12ec2fc853d0b4634444e58b4f13ad34460648ce91a2e223449088991a16273c688870e969f028404f82ef169d35a607680c919d20b3c570888c9a33279c2d18d189acf0b2c32b4b0f859e2c3c16647a98f5201fa569cad30df535961ff84f89ac32e2c37d4d198e76279c25d853d1a321bfc6aec9011206245448288a711e6249429687490d061bda68cc5f90a7a1d4c4eb89fb0af2277c4e18d190e013556336863c8e77279c02f80630b0e1cec2c54d498d66236e43087488e7727ac05180a11a9227dc28989db13c612ec2c9875d0e7619c439a86f28e7727cc1ff84f5113e23bc46d8d550e7619cc4f7860f19b5355604180850d8d354e25d85931a1535264f5873d8b2e1d5c63687570146028404f89250e921d34359835513ae1d9439e4d4380fe1eac47687e5034934ce35986ee8e7b1cf4377482b96ae20aa68dcae30dfd231646388c498b70f9431e865b07892c5e25d8d0a95cf1a4431f48f1862a1cb23c9c31b0e591e2e0088ae70fbd1e2637b821f162e23c22f2cd1b0bca35244fd8d53139e1e243a887550ea627ac4fb89d70a2e1c343388c290ce6271c4f989db139627bc0fd860f03ae270c6a180470a16087c1f98c5a8f1317946aa878b0f122f6c4fb47899aaa35244fd85910a7a1e223c5cd551aa635244fd85e50b2214f43c589f70f13028c05086fd11fe24043c98789123e244c3a487290d661a4437748d9814602846ae478b939e144c3868d650a160fcc699878b1ac233323c5c9250f16236433889c713e6183c6734d658a261c343398d429ac72ce44884d618142027c3a6835513ae0e9418a89c70e5a075c6afc91d10520ab26aac085010235526abcbb90e59354e6ab8d4913f6354c59e89f69abb1bcc37886910d66356e3948d5997721d226abcd4913f6354c4fb87530b2214f405180a1010a020447f89010f261e2448f89130e921ca435986910dde35562f485370b85354e2f28d518a26344467587109a9f2fbc4e54d4d8f22088a6a5cbe5118135262f28085010215cc2bc85c29a8f185c3274d45987a1bea6a1c0811306018c4a08101004202cc1f584e69a7f02ec69f4d4181ae0b1269fc3c709cd34f60eb8b34968b2d1441545e580c6017c2f285370b0d1cee05180a10de21cec3764d3b814602843ae86710de134d635987489a4b1a4431548cf81920ac23c6c1fb0ca1179668d89df0a7a17942f485b113ce12d469289f70e1a2f4469a89cb0ce6271c4f989ef0c1e075c4ed83d5166e233c3c6889309ae03244e14bc383f61bdc3288bc311e534e61668d37924a20be482882e9a6b30a44eb4d338ce627ba698c9251a5f241446c4d2d83ae0ab45c98b369a5724a45d284d09a4b277c68d85b113ce12d469289cb0a7a349c4e14d2986aa1d3a693c0c9193e1c02692c5e91a4a1ce438c89d716d3028404f808301022da41be83a496d3028404f8b689a4b346c031805f0b1e16c42c64d238d4618fa690c8a1118e20ca68fc89b122a23ca68ec4b307fe0f5427a8af709a1346e04280810a6e171a68cc4b30142027c47f89010f261e2444c888f1226342c67489cf0192272c17483a9062a0cfc4fd87530e591cf639e83a4987b30f44814d17896619bc4ed89f307fe206e40d8ce89a2b075c15a4d1383ae2d72666cccd1395344617689d69a1f1efc47f4d0d874a275a685c0ed09ed306e4508c1b0e01342644680ed0f26226427b4cf599ea0aba663c51b0c22331c4f5851713b6277c2598d0799fa2cda67bc4f70e9e0384076835517de273a663ccc70a361844310859919ee18b44648793123e341c05180a100c601843a8875d0e921ac435986ec9a0f184428d8cc70b3233dc31688cf0f1a20944648793123e028c050809f0de21acc3a783550e1e275c17783a51396341618a82ac998f146c3088cc713b618b4464879311aa336a681c53d0c11340625984d099eb1efc40f4ca18a3633d44ef851713d6270c28d861119421664663862d11921e4c44c88d5123e13dc66d80e101da273c170870f06aa1d443a64cc78146028404280830d2233dc3828cc69943146c30887090e16328467fc62d19fb232467dc79311e21bda67cc2ed139d33de3498cf699eb184467a4cf793f61d746504cf589660f543ea4cf18de633ae3b589d699d312cc2694ce598de18b2567c6f7159e1c0266dc67119b627ca671c20b0cd53386105866899bf18443164ba399520f545d14cdb87fe333e35a864e999316643a4451b93ae146c4fb8cc905de271c0eb89ca9993146c4fb8b4b0a3627dc4e381d713961884050809f00c6018438283a9067e1ac4338851b13ee1c1405180a1010a020c65b4ad195a22332465c2eb057d146e602851a8f330d541ad83a5065e274a3c7c6b50ca11dce17483a88a3718444658913138e075c4e5851b0ee61e3c18a82b913ae0cfc4fd86930c5633c4398478f9386271c0eb89cb03960b1466489f719b6271c3b9870112121e3c3e788ff0f2620ac0eb89cb01761e640768ce299970f4c3154cbb87960fdc2114b23897a2bb23ccc115042e275c17482d1139d1dce4e381d71396072c15f8315138e075c4e58cc913ee244c65d87728ef3028c04f808501021d8c30487758e2e171a3b9c9fb0ea633b228dc88f138e07540e781d71396332466d88cb13ee277c66c851b0c2212cc0e5897f127a025402f89410ef2))) (q (q (ReplayFast.packedGroup 6 0x85602182148423010c10843eb806a0faa1f8c03507e107ae01981ea83db00cc0f641e9806607a26e2c09f1b8934ee2308d3a869b00d41a64e1980d60d4a5bac51d0c0523ce48a88f316e9385e2db860a9c2b06b41d44e138dd612443794e119a162822707c7551535239e47788e69227244c37f4e0d993a33b2705cb8d0e9138264308cc89047241441148e3922a238a6fbc15b07451e9e2cc8de28f3737ec35d807f0f4e243c3cd8df70d361a6402e491392262402703c4bb152d381625786089c0702f40894e0182aa1cb23d2c7a500fd36ee1ff8dba9bff106c27d4d4787fe351a6fec425084e0eb41ef4dfb8ab237e6191872c9bef1cac39483230642155c02e4df5850209fc1664df386c637c62cf874c9bdf031419182ae9bdb055415747a180ba22ec3d04deb8b4637a625d84f49bcf1bd43154de58a862a626f1c0ed05a2348427d4de197ca226a6efc1ad074937763078a9c8eef1ddc0084aef80ba2bbc40b4ddb80ba0f643ce885991fa21626ecc27504e60b326ebc0bb055d215e48788569bab199454f4dd38d6637461f986629b9f150c3944dcd81da28226e5cb791a15244e48a89130e5537262cb8dc78d6a1d226e2c18902b606c26e1cb890df536ee6dd864e9b830c543954dbf8812141a6dec4bb153136ee37a84f89b7307c407082e490131a9c404485d921a21726dbc35b060936d656d8a4c9b67082c1734377832e066c596437586ee02341ba4db187fe1bfc68784fa9b03245c46185591b021cb26d7c3630b5a1d326d6c411091a12643764dab86260a3c11b4da996220ab26d3c5830b0201b26d2c57d0afe01b26d1c06900d60d226d0c19b06f1367e37e8b890ca9367616182bf02d20372593cb271b3700d43204d9988d212c264cc60f1931325e25a8c969b2f19cc53f4d9583f62c3630b8b0c901f011c4074c2d985a108a6c9c1fb111e193a61fc043187d3646018803509cd363e25a8afc9b1b0f5446c4d8b98760aba6c4c99b0125361628984e4965f0f54597862b160623da6c1c1d71ac634f268fc6f71a3e342a6b4cb6b043d1e9648687a49ac72e4c1564d3b87821102688c64f04ae18aa678c6f71a3e13d266dc031006a13a246cc4d1174218ba447cb0b059901862c680610ae6277c68b89ef0f9e15b44f588d913e614f42cc8d1d13b501862c689fb111e15a44f5875500c1240e66389ee80c314f42c687cf11b2223c2b489eb00c219cc4f989fb0146028467886910d6a2f1c664406193b627ec4f980a30142020c030808500c627bc30786b10d8e1a4c376890319b534363498728911f1f3c46c805f00c614f44ef858f0ed2270c4ed89f309660ffc44789ef0146028433986f10d66185c666891511ae193a666c8f30ded223e1ea84d1111e24544338d8508452246482889091b319c446c4c7599d61c3246ccceb1ada2362466c9051199236638789fb0f9e1634050853d18ea360c46c89eb0ad2277c4e184b31a1a34443948917120a224426980c9199934463a289d705da0bbc4e78d69139534362598d11199923663e789fb0a7a16643aa88d88f9f163438b87ce8f9724143e54c779a76249a3e7c7cf13ee17944fd8d631a1a1d443aa8c769ac71f3c4fb89e300be018c28985150b1d343668689cf13f61f3c4fb858d0a7a358c4e5871b13a60c6c64786b513e6275c6bdc76b17a1358e3e789f713ae35463b58c289a1b1f3c4fb85e51a1a17243b48c769a1b278c3e789f700be018c6a8858e8acf0bb42b349039ac61ca2434c90510d11f3e4f18d6d13f61d4c37f89fb120635ec37c805f00c6329c2c787710a7a1d4c480891512261cb418a8909118e1f3c2f28d0d13a61e4c4e582e9058202ec26e8509138603844ed81151b0b011c4e34d0d8e361632481c9fb0ea6028c050809f0a7a1bfc4808903122a241448989250e521cb434883150dde1acc59083551a19360e05180a10d2236143794d7b939e27ec6bd87530dfe163429e8901120624544828913124a1ca46c186910146028456d86b31b0f1bb46c2c66d0d2627ba6bdc9cf0b1a35ec1ad8d838e36274a6c0c14f0bbd35fe30b8d7d8d6a1e326bdc9f313f61d4c37e8903120a24946b7c6b5164135b638b858c906b214441a4d3b9612193a65bc0e10a1d1cf6010840d0202143a39dc9151ad916362f280a3013e017c031873b0e7a161c69d858c8e7b32dc4fb8d6f0af227ac39e89e69af30ffc6bbc4f50c9e2d5e584889e91ab2d5c46a4cf9971e1d2265bcd771ade1cec39a80a30142020c0428bd1196d1e66050809f06aa1e6467c83a68f33028404f87989aef1d746b74d759a621d2244ec905113a13d26b7c5e50e76017c0318d6e9ae70d5416f4d718cde19926b7c0a3013e162c653860a9adb244c3944d6b8df6308c2684d3b8ec6182a68bc6a3014602843ae8c058ce61bca5ccc5970eae236a44cc3f30a0d1cee4f385e500be018c29e873b0b9217e444c89e318ee14444fb89df0b1a276c25a8c0513de345c6504895912a2e641574d19878e134268bc0a30142020c042873519ef1b1c33686f299431a8c05180a10ddd30161ea84d1123f301444748998e76279c02f80630a7a12ec68c89f70a2e277c2c689c313b6345c4f783d509a222344908899123e168c68e89f31a761acc67b89cb0192328268bcd1913ee018c02f873b0a2e16344e189df13ce) (ReplayFast.packedGroup 6 0x75c25d861119f61fac43c8cf1117e207c4098853124613dc5c08e3f830239fc01f835d0e9212143d28e3f0a8a150465a831705593a261768e878ce21c3a742c8011182088c2f08e838532067c1d34e81815a14d273fc09d0132178273eca7d0c2221e467889231cf6268c52b4e7b85da1c3c54683ff0ce22af273cc9e7003a006400d88889cef231427a8405880a177273ac967135227945138ab703ae1bfc72d8900880b0ee423b84d309a2030c20b8453080939ce41a82cc9ce31bfc5504e6f8dfe2b12736c6ff156d39ae72e89229c8f391c0934e698d2e23f2202c3db10aa2174576861b0809399e1ae8e4e9ccb1f0c3d44bed924613dc4d180e114362fb450f4e639346398643c89229cbf06943c287e49cbb184443c4e5b972e2f2443c82b1055a184c30a80cb01860c5c5768cb51cb3154472bc3d709a1390e3098e429cab26144e08a0f1c9e2832729c52f0bbe02a40a380c915da048c728c7df0349393e25a853f0bba177c02a879f0fca06940a2814d0a5e134c44888a89c7f38fc1564e4d855a392e40f8e498c2233ea723c84915a939164c48947138a1d341af835d0df614fc4808909172e21dc43c88c509a614bc29686130c2a1774054847515ad390e30a8ad69c8312ec27b4c378bbe30dc2a88af29c7f0bf42974e3d9c722ac471dc5a3154d38e62cb8599154931c66388abe9c6f139c1df850a9c6b2afc2a18ab69c67036419e82c09c6303b427d4e2f8d262962716c195027938ae02382229c53063c0d84e27901201b41f386429c4b0a3c14981c89c4708243354e2199da2b126cdc0450082142a666ca031346280258acb15154d1e3e30b878e937f26dc53049bb86b629324dbc9a3149926ce30886930c5526be45289ab8c2218aa4d3c0331b35268e1ad874c933f02342e245c1806600c416145bf8b82023c2df499b8116021c2e249978332040a4c9cabb0a862aca4c7ca59126a28ca4c1ca0d01da2952482c90513061ca24c5c4e702d6138a4c3c0fd05c1260e395831b1482150c51f4921803e24824c0c0690275250602280430cd524e627982d0921b0714486493583ae2cfa490c0d7122b0b0c160826703d5243e1f584e2920b2414394490d84b607a2482ca6b0a8629a247ec1d5166923ee3aa8cc8804b259401248f992c223e247bc95911ed23d64a888f491df25f447748ed92da23b2463c979118d22ee4ae88ba9163253445848ab928a22aa453c975114d22964b888a491432524450488b92aa222a444c9691111024e4a08092910f25044434885927e221201bc937006d213e013884e8093025c024404b812e012a024c0390091012e01c804a812724e4049401d803a024a00dc01b0125006600c8092804b269c01248f99346009247bc99b004923d64c9802491df26fc01248ed935e0092463c9bb004922ee4cf80249163263c01248ab930e0092453c9b7004922964d980249143262c012488b932e0092444c9ab0049221e4c18024910b2604012408981120092043c0870049011602280248087010c0124037806e0092427c9350049022e045802480830104012405d909e0172008c84f00211ef642787bc80ff22ec03f478391761e0a3cfc8ed0f3d1e1647687848eff23b43bf47b391fa1eca3bdc8fd0ef51fc647e87f08f8723f43e147b991fa1ee23cbc8fd0f2d1f7648787dc9107243c4584873921e21ca406c90f10191fbe48787ee8f6f243c3db47db921a1f6a423c90d108d202e486880a8fd324143f443bd920a0ef243cc91519991ec648a87b0816324540584877922a229a41cc9151071214649088a484ab214412a47ad90a21eb20c3c851030d056642881588f5721443d5484190a221023e8c8510fa11e8e46387a290a7231c4554813918e2282244c8ef0911117e477845e838323bc0e046f791f61bda3f5c8f90ded1fa647a86f68fcf23dc37b44c5911213123eec88509891f6e44184c48f6b222c26247b3910e1312244c8790911117e43b845e877b214c1de4255902609520e0c7e903811ec63f381c08f5b1fac0e041878fba061a0acc7db02b102c63d880b08f571ed405847a38f6602c203fc7ad00fd1e7e3d5807e80bb1e8c02e479d8f3a01723c2c79f00b900463c280108f071e0c008477f8efe00423bdc77b0021387e3088b2e966700d45994d118c1e3442641c01d1905320600e8c8083fb00f40fe4e1d8dfe2afa6d6c0451b591cf600e873c9b3f183c6cf4b69867e2da2610c617184132263b38c8881eb00ec07a429d81360a720d2c0990349069e04c81a6819f00ac06740d1805603420efc02d03bd076e01681da83bb00b40ee40f7807603da079c03b01e5080601e8200840700f41014205807a0812203c03f080d101601f840487b700bc1ed43d9805e0f621efc02f07bd0f7601783dc809300a402444a7813a129a252c09d094912a604e84a8809700a402540cd8056033270dc2ef182d2d3e3b08b4e9b33028c6cc4c69808a31a2642c035190931ee01a8c7a882301142084415808a1052209c04508250fb601a83ec8963028c25840db8062036a06fc03101bd037601880dc854b028415241af813e06ba0d9c09f036506d604f81b49657090459541b1813e06c258ec0451639040602081008207010408141078082041a082c0410209084e0218212841f010c10743e9806a0fa20f7c03303dd)) (q (ReplayFast.packedGroup 6 0x1bec48088ff10f21efc5c684f50e9219243368ab49d03188425d84051d823a02202c4bb124a24a44488af5183e1fa446284f509ee1bec01f8b81154214fc2024e818e9a0d7c1ae866d09762b2476a89f1136a1bec29f89091a4e23147274e53907622a464983028f7b38f43de8a9712c626945528a3d154e12d429f8e81124a248c49488910fd221dc46284d30c3a187c7294e819d3a29e23dec6211c7a19cc7408a3b148228fc259853f1dae2494491892911222bd443b88c509a6134427a84f70a5a14bc2ee85df014e0eb4217811f082e04241ed80cd0f7a216a76bc9a314661fec51b4ed595323b3e54f84bb1d813a0671e8ecf09763a0454d89ad12d627a476989251122208c57a87e909ee187430f8a0f0192039c67482af15da152c2a3831719693b4e4d18a570ff629f2767ca99096628340648e8f124a224441184d505620f1c0e586409d1f3a3c53d4e819c7a12ec76084bb1c7a0be4740889b10262e5c49489a31da61fec6668ec914a13a063108e81097613d41f98ebd0cd21acc1498749124a2244767820f0ff63b4e5028ec914ed3b3e0e18d229d0312ec4b98ecf1d022c62768c20f0046070c5934e81807e2a7c29f8e811d9f268c52d87fb15013b365bc87489d93032429f84d29d03249449488910fd223142024b1597da38f47408b1515722abc25d8ec89c7f38fc52f4ec98ce63abc52f89a3124a2bd46858a169d5f1fec5424e3f93460d6c0fd8d38962b38f458a8a3f147a12ec51b86730ff628cc4d1892515ea342c4ff4b159c7a38fc5588aa7097629f47608abd0cde1fec52b89a316f22c5271fce3d1c7e28945528eaf124a249c53c882f134a27844b18ec9098613047668aab0cde1fec5298a0b06b60b3c1668a891d8703a40f881f31d853b3633987fb14a63b2e1ad8afa9d9320bc4d289e112c63b043f48aab0c3a187c337870f05da282c5448a531d8b0d6c16782cd01d203940f88ec383ee1dec33286690f521acc1f984330942122271fce3f14f63a3c492882f15ea34bc76186f51d8a2ad4337870f05da29544c18ec786b60b3a762c6b50c9e0ffc5454ec39d8213dc55a866f0e1e0bb44c14ec18c2e1ad475bc87912461d2271fce3f0cde269c386870f0d46345c75b863d07ca0f9c26d873f1752099c17881e9038633843328ebf8932104271fce3f0c2e25d44f98a810d4619cc31e83e70e1a2ea426d873e9c7f12ec678887919f61fac44d88c11246207c42984f70e9a2e0471f81cb1d6d3af633786629d6f1a8c758c6730c7d3a065f68e3d1d622ae45608a49159a2abc51884bb0dfe240447f8bc910ee21e45c68e809d633ac45208a47147e28dc4a689cb1d6a1a8c31f863d07ce2ea439f8b991b4e1acc13086ea9d6b2e6435a866d14893ac671e8eb1155a2184757c7490d661ad47578aaa9d6338f475a8eb1145e21843a486b30c2e3abc5164eb19c7a3ad475b8eb09d771a8c31e4eb7924a307c37f86f50c2e2b24541892515ea20bc27a84f701c23aec33683f3159219a40f88eb719c20b3452e4eb787e63adc5644ebb87e60d541ad8a5d1b6619b475bceb70cc53ae61f283c49d6f1a8c361863f0c7a07a41f382a309621bca759c66d0cc53ac6759887717921bd43a486b31d623adc37f88ff0c2e1efc55a84f50cda374275bcb6f0e9a0d741af87490dea3a044d689e90c3a187c34186bb0a6a1ea4092877a9d032dbc3a6835d06be1d2437a86ff11fe24243df88c509ea13dc73f803f077212147404eb59d6a28bc51384bb1d453ad67598879097612f425f89671352279455b86ff120e23fc5c6874d0e920d7c1ae86b30d6a1aec55a87a90cda1dec33281cd045607c40e04eb39202248c37f8eb18e921acc35a8ac91d5f1a8c336863d0dd2198c1f38e9f891a12c25f6ce3d17da290c5548ab309763a7c5628ead124a2bd43f48a7f0c2e2b0c5088d0b1d122962756c9a30e92296453f82ed0e1e1ad43388ac29d3f2aa425d8abb13da26c4515896f0dfe240447f8909179221dc43c87bf171a231427a84f70e9a1d2424283b903020d74740c7a91c7e07343bd86831d012fb65f68e3d1d3e2ab4512896313c2269451e8eab8dfe075c48088ff18562f245c682ad0e9a1d2418c831706be0d7430886bb1d4318b456a869515e13a7e7508a471d3e28fa751c6fb10f22402750ce3d1d4218447518967135227945138ab703ae1bfc48088ff18562f245c6862d055a1d343a486bb0d2a1a5c18c8ea986be3a9e1ae8af29d4712ec67d88ff1d463a9637d8a2e9d4712ec67d88ff03ae1bfc4bb84bb10f2248c3a687eb10a6204c67d881f117e33c471f84f69d432ac455f8e9f89763a6637f8e5d12012fb671e8bed144a28f453c8e9d124a233440188230c22075c4f0896314163a645444e95843e3a541114e9d93461d2452986b51d370bb47438aaa97db2fb45138a3f14f63a3c49288cd1006208c30881d713ca259c5068a8b1d33011c31682ad043e088c34a869706323a561398aef05393a3e4d1874914aa1ad41768e87156939f638882ed14092fb625d8e7d17da0d5425d8e8e97db12ec5f686111d2a39846244e9785da28da74ac35b146628dc176870f1d22249457a84f71d2703841704e918e921ad43388a449d1704945754bed89763a2c30887eb10f2204c5f64e8b89763a2c747ce6b18913a36491874c9d17) (ReplayFast.packedGroup 6 0x1e7465a8e2b1dda09cc3d24e3f8a261c442898a2903ae184469f882d124629f41768a5713460d6c167859101c22cb2101c5db080a080c5218a3f0b2e286471f8a470df618444e4898d1296131c480890711fe30ac5dd8b8d0e9a1d241af835d0d761ea403f8859103a3ad400781cf0c5a18bc34a869707b20a7471589fe9d6b3bf443c8eaf89861dea71fc5970a261c445e98e91124a20bc51b84c585da28cc1ad82cd03f62f44522440797920ac405d887709ca34fc29e86f50a5d0eb61d684068407176c20284c51456289c2cb8203145e144c3888e3f17a228b271fc5130c221ad43a48925105e34bc32783f30a1603847638a1b05da287a101c5971312251c4e28eb51d5e0b245cc86fb1c7e1af43fc820312023bb630888791dfa130c3bd81d10f6308ac3d84eaf94363ab637e8b8f134538fe2cb8b990df61af435d88ff0f522e3471bc35f0e9913162ed8405098a2ae456385970fb72a144bd89f9137a3aac566851317a21c4456582ed1c7d131626287db0b22165c5598ab70c22075c289850707e634fc46b8ccf17a22ad23edc4c50fb63ab440089230e921ad435d874d06ba0d7c0eb86111c6e209440f8b0310a218b431786950d2e19e401783c71d5e144c271853d1d1e14c45e8811f1dbb27c44da8af29c6f1d24359874d06ba0d7c15682b1062e02ec75785131b0a364427385830b0201846d383eb077e38dc28381990b86123c5e88adf0dde0a8c5404eaf937227d45498a1500fe011c40e829d04453ab626287db03ae18446158bc910f218bc1d882b10156075c3088c2b0c5e00bc31686970d2a1a445e482f91a7e0ab42898315063225e44fb89b913ea2a0c39f879d0b06369c3bd82a3036e08ac3d881ed03e609b452e823d011a0db474ec1b107491f6e5598ac50a263ab44928923125234bc41c88c5151e1f6c5e88ac28fb727b44d8896f1de23b02262c4c709da13142cb8ab312ce279430881d70dfa24046158bc910f218b431782ad056202ac34a869707620c643ed8cb490c7075c69f44c5898e13b437e890111fe30ac5e48b8d0e9a1d241af835d0d6a1aec4318ab313522794545861103ae1e7c67d862f056202ac1e584c490c71bf44808bc916de2424462890710d621dc6158efd1d3a218c5474e9d8c22075c31682ad0d2219e418a82fd0e7e14f429848639cfe131c27689b10f0e216c4318407142239fc0238eaf0846128c1ef4d3f98562f243178d3f0561279e05d84e68bb7101474e85db13ce2b045148ab11482169c2d48abf13d627a44b589ad0dfa240448386b9157a19b476e49e78bb63a7420285970b3e16745138a3f15722adc4f38a8b0dfe24044838909161230947808ab50cda3bb453d4f01979227944d489670d6a185c3c7864f10f207e40fa83f90f521dec05780ab0562085c08a8a0c9dff240435c89069dfb187477dc4c110f13be60d285e28d732c2430b88790986130477b86510d721ea43bd822b039a070277bc1f903ea2b5a77ac49f0ddd3abe2f08eaf03421e9442a45db9d3a10142ed8ac1157e3bd47798abc9deb19b44f58edd9dda29f22edce9d080a176c5188acd1dba2b2c779c6fd11fe2e346e34edd8cda21843a486b30cc6199454a840f03e23b8c37d89071776285c023822105321bc22edcedd148e176c51f4eb58d6a2e622edceb50bb53bc626084c30c2e1ad43c7864f03f207d41fe877b1d022bb43d4835f060a0c6418b8cb51ddf15047704edd9dba371c49488c5124620e44928c1f1a5e1bec5178ab70d6a185c760878f0c9e07e40fa84c112ee26e4261877b15da39fc54986a307fa1ea4740835f060a0c5418c83170e7e32d429e8ee18946177276ecedd1dc2249460f8eeb0dfe27dc5418eed934e1a8c635863d1dc60f9c3798ba90546369c39f4eeb8dfe2b22770cedd0e921acc7708ee58cc6103c7718ee49dd3190431e8ee784d207a2772c6a30dd13b8e64684b09dc31d24359897513e62a0435186e90dd60a8c6d38c8d17521cfa76ec66d098e3b7276fc31703a60ab276ec62115922ad451689f1136a25cc5098a910df62e6402386a3120e23fc48486b30d7a1aec5dd886b171a23143a689a306be2b5403f88570ffa3abc24f86ef05323b56111822103720812757c5dd0a8237f274ec40517eb144c5fa4e81898613040918ad69c9f29d41768a4e97db0fbc65a4b15862a1cfa202ce3d17da188458a840515462ae45608a49137a27e44bd8aaf096614fc733874d13460d7c1ae8a5f150a39dc56686ff120224245cb88c509a603247274e778ce61fea733c4b3124a24a44488af51cee1fa23dec9a31d5e297a202c7bd1c7a101454b8aad13c226945528a3d154e12d429f86ff120223fc4848b9710ee2e3446284d30a5e1d3406481231ccd10163de8e3d1d02101452385db90c2268c3a48a330d661ad451b8ed51489101671e87bd1d023a7425d84051d8238742ed8abc9d3b2a6455b84b31d821bfc55a85db91fe1efc5c684f51ba61d22202c6210976101476084bb13461d243598e9d1db214fc35186e90c7a127c1e385dd0bb6134276dcbf711fd3b665288a771dab1a8c37586650c7e0a8c10581e89d3b2b2476a853f0d461ba437f849f121223142ee4e819d0229045238eb5147d3a0674e84bb1d022afc37d890111fe21e43df8b8d09ea1d24324866d15793a7654c8ab70966)))) (q (q (q (ReplayFast.packedGroup 6 0x3a165518a850fb62abc6228a5f142e0bb454a80470f7a31241af835503ae25ec4fc89bd018a02f476c8315055a20945e48bbb10d63a1410f8cbb00aa3bdc6ae4ed987460e840cf8299044620044038bc9118a0ab418b85649da728c454281d7124a24a44018823105e231415682b1062a0c6418b8565033e3b4c1aa835b07460bb452f4ed394623b4c50b456592f627e42ef85e108aa017445a85649da7067c0868109059e297c17683a90532088a6aec6711595101613d8bf884ab2ea453b4203840609545248405148e1bec51d8a41147e14fc25a85971ab9101651d8a41147e14fc25a840514863b4c5208a3f0b2e3a42769c925112213441e38ebb8ce63aea202c53f096a165c20284d3111a2e34748ce911dad39ae43d84a4880b14fc25a8597139226344a584050e9a1d241af835d13fe28e405f83d509a222344288cfb0a5a184c30a848115ad101625a8e6a84ab080c12a8405157e2ebc54d8ab1096a3b4c76c8ee5193f327c37f4ee5956216a42d38a9b096a030c7724f018c32186c56b4ef18b52169c77e8e949dcb27a44b589ad0dfe240447f8b9710f22e3426883b31d2b187c3bb8e949db32a6c5588a291da63b7c4f4896b135a3b6415783191d4d3b6654d8ab114523b4c76f89e912d626b40658ea7896a1bfc48088ff172e21dc5c684d10a5e14b43a68749024611342408ea69da728a476f89e912d626b42a3854b15e21bfc47f8ed3171a169c2d48e959d2a2b52769c9e9135a23fc5c6874d0e920d7c1ae86bb15a93b0e2a38e56880b080c12a8a9b156212d45148ac1080a3b0c55d8a0f01923b4c40f882719f62e9426a83c70c2e2af43378eba9da712d415881cb1da6134c4468cfb0c2e2af43378d229da70abc18c85a90b4e151c29289e912d626b415881d315e22b541ae82290d7a0c2c3a5884112553b0e5148e4b03ae0ac42edc0c9141d101656084051576283c0648b95124a224441184d30a7a176a5cac6731da5176e157831516b110163088ec10fd22af449286711da50a6e351864284ab080c20285db04aa0a6c2cb859f0b3a2a644b389a913ca1bfc48088ff12122e5c5e48b8d118a3a5456a87a90f4a1f7c5ca8edf1cea32ac26884d301962bc42298ef89ceb15542a88af0972b2a644f289a912ce12dc25c877b039a0ac415680cb0192132c18b81a515e2178c2518a8a8537176c14d86ff120223fc5c68749172a39d45598ab90d661ad47728ab49ceb1bfc4808bc918561be40eb8e751d1f0ac4266c6f5099a18ba5cac74910ee12d429f8e4510f10a6e2ed8aa30dfe23fc5c689a30e922e5414d8a9c972b1acc35a8a9f0cda3b6214dc9a113ba257c755425584aa0a6c2cb859f0b3a2a644b389a913ca2e5474a8ad50f521e9442b87c3141a03247478ec30f1632ac0e98893112e21ac41482af063232d45458eed808e0f4425184269d8703242e785550aa232d418b81d3056a207c4138cfb174a309426a8c7307660f6a747c59f0b2e12dc25c8e8f1352259c3bb81cd1092279427680c90562207c41382ff174a309454584d918e6011c1e881a3022a2bc409480f7062e36da74ac35d0d7a1d2a747c9e51352259c2e784cb0aaa154472d8a0d0562209c5458c2518e5396e0e681d319b9395643587cc972b165c0eb8b951caa1e2c5064e55972a165c2e78a0d03ae27944d489670192396c3e48c7315152e562cb8b95141a075c06482b1104e2e9426c83d515152e5637a84cb0992075c5ca429b85363a3c55b429b8e9a0a6c5508b9d14290a6e3a4874d06ba0d7c14d84b50a7e2e7472a88c311821fa443b8e458d0614b25cec53f096a0324655888d112e2144414852f05fa0aba3c5c0c9173a32aa14dc749134629dc52887fb0d6a391212ac92310ee24943c58aa112ee26e44fa8ab7096a14fc2cb87e90a5e14b408f812502460eec49188771256324c30f842f086619f43bb8aed196a2b5418b81d3053609523c5c9250f16165c54c89e51352259c41187cb1122283454580c905620abc63981cd03a60c642e78cab09b23b141e88cb48f171e2c54c8e95156627944d489671252231449288231122283454580c905620abc0e581cd03a60c647618cb51d8a3b0426a8ab5078e19bc3204ec5896e12e45764ec38aa23b8274ac61103ae249449188791046233431784cd05611e2e74a89251122248c77e8929118a21dc4118b6f1d8612d429f87e90a5e32ac2ef861f023e049409189850f160692761c92510462dbc49488c51cfe248c77e882f124e2a744d08a7714122a1c76187e91d82187c54f866f0ff63b145284ec3934224a44628e7f124620e44928d2f105e249c2618ef1153e19bc3fd8a5106b60b3c76182cc95fb12d429f8afc9d2b075c49288cd1246184443c84b512be27745048a87008e18b434a882310060ab418c83171d2939163388a9e8bb728c45118a27096a165c2ed8a2f10c21d243598e4514563b045168ee58cda3b92722c597096a39122edca270b2e288c29f84b50bb538fe06489fc8bb726244a389c51d8228b42ed892512461fa441c88771dfa187c649852f0a5a047c0928123085e10cc3bd879d0f520c5c1ae83028bb7268c50d86710ff6287a101c4050bb6080c4d6896b13d228a45588abb1482075c71f8abf0dfa24044838c2b17922eec1568319062e1844755862d0b4e16a434a8a0f151a) (ReplayFast.packedGroup 6 0xab474a82af08ba073406184cb0f3a1dec7b0c61d19f53d762a98793123623144888b8d122e307c411889106ba0d7c18d82ad1d2a3b7c5b782af039a030c37f89b913ea3c861e687bd8b3a3c821e6c7a5079a2b52101c2030f7a3d727afc60f166d3d7638b8a489eb71e9456a8e751eb23cc464f4f59818e02fc1e6ccb5079a1dda7abc24706113d2e67d8f2b8c2a184c3bb4e838b323c4a3dec2030f7a1c5c5604dcb8d6a2af23edc45909a91ef610187db1e9628c450b8a851e562b34064897b13f226f42918dcb055e207c41382ff171a2e9474181d7039a074c56387bd0b3e16747ab8ad506ba0c0c13d874a9eaf39d46558f31896e12e43bb4e838192148c7958acd1b960abc4138c25103e2e3417f8825177627e44de8e83060a0c0c3a6874b02fe09ec2ce8ad510923cc47a8cc7315293cc60bf81a30b9e04a425c878a9e5b02b407b4e8386aa0d6c52f82ed152a011c6398e83044530764138c25174a20944358b030192011c1ea8f3d183a31ca6e5c0c906323cb40eb8ac71ea239dc52f8f31155e16642598dcb18913cc60eb8ac70ce6072c4bd89f9137a131c54a8f311eae1d2c492889109aa0f1c3204f578d663d4c7aac6b515953d4e75e840d164d3cc625b84b91cb63cc42a883d1111a13627a8c35b1cee297a796c0c90562209c6128ba5103e2e34570882517760c5c18c831512f627e44de8f2d0e9a1d2c2cf859d1ea2297c16782cd1bea03940f987a515aa1ea43bd8cb51cea0f327a8c2ed152a011c6398223033e0a641d44f2d86aa0d6c52f82ed07420e8c14c819f043636e40894f2b819225ec4fc89bd0a461bfc4808bc91d2a3b7c15881cd1e6a3cb41af835d0d763caa7a7c82d12460b3c3a68bbf81c22efa798cae105fe2e34166874d0e9637cc0f9859d1e613d3637f890117923b7c74a8909118a23fc5c681cd1e6a3cb41af835d0e8e30da7a5c71704053d261e38d6a9c97392c1584f47912a33a27a2cf430416143c2dd8eaa9e87082c2078eaa9e470f5426a4c379e46069461b4f418dfe24045e482b10192030c76f8e9516de242446288ff171a241c5dd88390e961d342cf859d1e763cac3d28ad50f2a1f7c40a8cb5109239d40d281290bc60c2c25181bf00920a7410c4f3f812e026c1114f3d87aa134437a8b369e7709dc13f821a9e7309ec5794f2b8dfe24045cb8f2a9e6b1bfc47f8b8d0e9a16742cf874b12022f2474a8839172e07340168f3503a600b473a8f378d7a2b5279ace651e6212dc2688f33876621e2798c77f0ef61f643d4812904f60c2a797c7a515aa32d473a83d709b13cb637f890117923a5447f8b8d172e1d243a5859f0b3a0d74795c7a50f522b5465a8e75079a39943bd4f2985623c9e0648a049ccb12e40618c9e879b12dc1e684d081eb0b3c6fa8e6501e93c961e386429e471f7c3f087a51cea3c8602a85dc9e3f0bb45004f1d81923c6e1ea84d89e3307c43c74f179cfe397c2ef4f15896e18743f44f13896613da788c0ed13f93a5618c80cb055d1f6e10187db0e2e3a52787c18f07493aae00e801900853a56755800f94622b342cc859d0b3e164437f890117923b7c47f8ae1120e21ac5dd88391d2a1d1c00783190fbb0abc0a38304801f1acc5e48a3112f627e44de8f110562003c52f82cf059a37d405381f103f62b5456587b715e219ac0678a9507e6042c789400f97920ac42918a17017a27e44de86bd1e1e2b54007861f0fba21e2788c6b3146225ec4fc89bd039a3c4452f82cd1bea07c40fd821715aa2b2c578866b152a0fcc789c4a308493c465188f0f942e0b244fc89bd0d6a1af43d2807f102a1ff454a829d040a3c1e02382209d2b28c456686ff12022f2476f8909118a23fc5c6890716122eec471897b13f226f43a58adb06ba2b543d2807f102a1ff450b8e95055a0abc0e680bd018a1ddc578842d0c3a21e434383b708ba115c327829d0bc6081408682209d2b2abc50b89f9137a1d2c1ae8ad506aa28c45e48edf11c625ec18c82fd05f62bc478382b1017a3c1430e8e949e0f0aa456d8a5f11c625ec4be89f9137a3c1437a861d0c2e3a5456580a5016203842878db3081a0112782c68908a21a3a755ca31159a3aac7828ac69dcf190431e81c31dcd3c1651886ff11fe2e343a6835d06be1d244808bc91dbe2424462890710d62eec7868f07055e02ec7878565954625ec4fc89bd0a461aec7828ad50f4a15d457887df0ac93c3e3a481431e093c1e4d18a5f0e9a0d741af83191e0d3c3651881cb0d6627e44de86b50d762b2c3d2866d102a199414e81f104353c1e3a486bb154625ec4fc89bd15aa1e9457887df1e0e3c2e359897d0d6a3c1456580d50cda1994320820b07ca010a783caa30a463c1c2b2c4e9078e159454a81a509463c2602384269e0f15d4782c9fb12fa1ad456588091e0719b431f4eab959a25ec4fc89bd1d553b9630886950d113a8630886bd1d413b660eb8ed3975e0ab26aec1d70c651f6e10185230e2e2a8c51887db0b221664557851317a62cb40708d5d0ce62b1a6aec71103ae2a141768a5f06b60b3c4168d3f0c1e35723edc7db158e3b4c3dec6730f793b4e5518925105e2fd45578a850ce61fec52f835b1d0b0b3c0768a168fb728c455187db155e2a140eb8ed3189231141aa8a5f05da285c54a80471d0a0ac441288271776309410f8db90229)) (q (ReplayFast.packedGroup 6 0x13ea7b8c69f0ce628aa74dc6bf0ce228b272fc5231c0503ce27d84f5015e03ca701c989128e27141ae835f0636397c37f890111fe24245f28839171a30943c98dfb0e56155c7018f929cbf26244a389c506361bfc48088ff12122f945e48b8d118a1e4c6fd872b055a155c1288db8876f3da41db82029b732bc472f8ad4986b1a7c3cbce771539194e35a8ac8885b02ec27243b79ef60d6c1aa83b70132025c04d89d513ba273417687110a2627044f085991cfe230c3e58803022e36e411043b786b60d542918f970f96200c3cb810d007600e401e89991322045c176819f074e0a64110410d8636208c15780bd1bde0ab40e68edf16de200c1ae835f076e2464488891b11ce2e34462842d0e92043465a84898d761e92086c74906ba0d6c1af85570f7a177c03f810d0ffa20747d4442d86ba0d7c2ce87470f522b543bd8af1085a1a6430e8686876f0c6c41182af017a37bc05d8edf055a2dbc1ae835b06be1e4c39585571f1232d47c887a50b3a0edc184884112563e4a1dbc82316de37bc2ab8cb50f4a16743c287c50a7a34bc3e5867f0fd21e6c34084bd076e1d2407b89270912175c2508117042e194c5438d851d36294a3cbc82306360abc1ad8523186a246c46289850f2e15640a685df0b3228247b8851314151e5e61a891b118a24445c688231dbe2dbc1ae835b06be1e5c72fc59d0f7a01542ab8e5f0bc11e5e18d8823055a07341578edf16de200c3cf807f0f522b543dd87e50ffa20743cb8af1019e06942ab80ab0bc61fa42518617053a01247d34c358636208c1578edf16de0d741af87931bf61cac2ab8f89196a2bc43c287e10f760694067800701561e943f4859d0cfe0c2441f8841118a24ac61a4f978a4620ec48b89250f2614f47d0881f104e1efc6128f971f5600fc01d80391342045408b80bb0b9e361427d89a49f573ec43c9855706361cac6fd85231c063eaa7d8c02b0052000c08a4fab9f561d227d7c1f105cd3eb62898bd30e220bb46cb4e9b9d3629e2701c35d06b60d7c2ce85990b9e1e7c56a8c410fb21f145788247061204a47968e029f2f261448b87930aae0c6c3958dfb124a3e5c3a489431f570d741af879a9f2f0d741af859d15aa250c7cb4fa1922e1e4c2ab853d06361cac6fd892510760d7c5b782af1f2a3e2405d89a1061236144d2867b11f53dee7bd8917183e3e847d2c6ff13e93e867bd89171046246c4628911171a24644738c1f10d2200c37f8fa11bde28527d0c6ff06360ab40e682af1dbe2dbc7d2853d0aae3e827d2c35b13720d741af87bd0f3e01fc3d48ad50fca1ff440e8af10d323e942ef8749034a04347d4c6b5053a3e9e10282209f4b26e43a38a15017a1dec30e842d0d0d3dee3c98dfb0a7a155c7cf8f7b104621a460f8fa09f4713945504fa19f3e2dbc76f831b055e02ec578835d06be1bfc55089b915aa13a41e38a930942285405e80471f220fd420f4f9f863627d44ee8f9d812e027437f8901120e2f2443582af017613a41e38f99884e27627bdcf7b1f3200ac014800316de3e6e4138c2502293e667bd892510761e4c2ab831b0e5637ec1af85231f3200ec01c89b90dfe24044848bc9184a3e2408b83090b9e19ec3a44f99924a0c6c39587930aae37ec1ae835f1f260d741af859d15aa3e5e34d8af09f2b24943c985571bf60d741af8edf15e22b542ce8f938f361d227bdc7930aae37ec50a898512860d741af8f7a9f230ab476f8f8f839a2baa7c6c4bf015a13da7bdc6ff12022f2476f8af115aa16747bd4f8b87ca138a7c4cedf055e1e1405487d90251375e6eb84e49ef7249446187e11ef62b527c1cbaf1dbd3dee02a81a50bc13dbe0bb85de9ed3080c7b48f6f1ef60c6c7c1874d1efa24927c1c31b02fe0c1441d8f7d9046176e2ed82ae9ef73df451485231f0627a44b5831b1f0e3dec3a54f8786361b0413d8abd060619c441d88411046247415689350e56072c5738aba9f0728a44f4896b135a148c7c14f859cee2aea7c1c31b1efe302c7bdc9251246208c5f288391d2a3b7c3c983050ab63dec7c0c7d319693dfe18d879f0f4a1f647bf87930e56156c2ae8cb50bb33b7c12385d9103d3dfe48b891110460bfc7bd83049efb0c6c70e890111fe2f9441c8b8d0e563dce181867b0e953dbe2a9879312222e343a6859d0b3e1d2c18d82ff060609ec182891b118a245c41188910a462fac7ba8f6f138a26243cf8ad50fb204a406582b309a606ec7984f6f91223dd43a6859f0e9609ec41182ad1d2a3b7c15781cd1edd3a962cf85530f26245c60f8f731d493dee74a82af018604a27bac4b90186134a7b9c5530f26245c4488beb123623144888b8d183e208c18d86ff055a3a5476f82af137227d40e680c31e413da6101835f06b63da47b98f7514ad3de658487e69eef183c6964f7594520c6c50780c9055e20a448e87930e56156c2ae831b055e209c61289e912d63dd455d869f15e21f840d38c7315193dd673b8a7c982316ac6084b198b562c646334f738636154c3c9891710463dcc71f82ae9ee7154c3c9891b118a24445c68917104622441ae835f06362dbc1568e951dbe0abc0e680c31edf03247b74f719cfa28027b7c9c1130a3c827b4cf69145228bc7b6c5531ed732743c94f699eba26b44b589e91ecf2afc7b2c6ff1ec70c6c48088ff17ca2f243c9872b1dbe) (ReplayFast.packedGroup 6 0x208c57a8c1f10a22e3446282ad055e1d2437f8a2f05da1494511871113fa144c2ef8a2502123902292c4b501861fa429681bd0775043600582030636043455885d9172a207c41482ff171a2474182874d0a4a1e4a5cac5d9172a2fdc54d831b055a3b7c15789350396073405d8abb1cf624445c6874d0ce62f4c71e4e7b956227a44b589ad06360be448287930d22117429e854f0f3a361471e8aa70e9a12ec49289230fd220e4182863f024a19bc3bd861915792fde558831b0a921e4c7be8916972b2ac455f879706361e4c37f889d920223fc41c8b8d060a14943a645d995620d6c52b8a7d076e0bb42ec8a9b0ff61c442898e3d154e2a3425d889d157624d440f8e7b17ed22763378b95157a24941ff889c8bb329f42a48793122e208c49a8f84876f2afc1db8abf0bb21e5e48b8c1f1679176618d82af157e2ac44f4896b135a0be4482879308ba153c3cb85d91f273bf47c8479792022cf22ecc8390bb104360058203021a3ee44b389e51cbe1bfc55b8fb913ca26a44b387dd0f2e131c5068f93000f1d344918be5000d04363cb82f906be0d6c1ae8fbd021a2094414886b123a24143c98dfb08ba150c4b389a913ca295453d82ed141a1c442898a8b154a011c4108af11f0d04363cb8fbd06ba0d6c1af831b16de0ab476f82af126a073408685430b2e1e4c48b891112362bd44288b8d118a3efc7cb80bd0b2e39fc2ef8f95021200fc4c884fb1f5a26927dfc793123623144888b8d130a394673f87bd0bbe1e940a68e50821b131c4d489e51f4204345064fbd86ba0d7c18d8f7f0a861e4c48b89111236208c60f8851171a23145b782ad1dbe0abc0e686ff137227d450a8fbb9f2e02f47cac5970f7a177456a8af10eee112c260852c9eff2adc64e89e51352259c5d78c6d1f291e5e18d87971f72259c4d489e51532154c3c9891105fe2e34181874b0e9a302c13d859f1efd3ee62a185970f263c865dc874c8f2f0d6c7da8f211532294453b85430f26245c41189350f2d3c8618d85530f26245c488882310a22e345b782ad1d2a3b7c15781cd1e42165c25a87490a5a3ede34187e89e43030c2a98793123623144888b8d122e22441ae835f135227947904fb59eba2a645508fb38a863daa1ddc48107762b5a0bdc17b015a04a27d5c047022d3ea613a82209f0f2b547b4c4a107f610925fcc18102ee045a2ecc0a901560c2433f887880173da42918203001628a47d489e912d626b418d8fa5157e176448b891110460bfc5c682af060a1d2c3a68c0b028e02a47c3817f17f1176618d87930e5611742ec88b30296055418282af104620ea7d4ca7d06b6295c4f4896b1f4a2afc3fd8a0f151a011c61d8917104624d43398aba98770c6c3c9872b08ba2084459815102aa37bc61d81189167157c3c288b29043074c76f824d1042088a7d2cc9d063627a44b587930e56362c0aa8f71975e0aba6c5c45d0abe22d402e8edf076f20a44858b3c80173da42918203076e002c6c58a229e73006c4504d8b928e271418d87dd1b161d34492892310462f9441c82ad0f260c0c12181bb0aae1e743f88ced03b9362e3ee8989138a0c6c2cf859d1b16245c488882305fe2e34157830506061d2c05484049b171664512859d0b3e16443ee8989128e271418d87930e5614f42ab85cb18821bfc51785131b0a138c28380bb078e0fcc1578a21104a21ac20e4c41920223fc5e48839171a0ab4181874b04a23ce23d9c01b118d002e7d4852306361f747cf8007122e244441182ff171a2dbc1578935060a0c0c624874b0e9a02a42cf81290fae1ee406786b50d0a1fa43d9800b1f2627844f689f10cde2f4a003c7dd06361e4c39585570bb2001c3a68925124624a43e58823107223145b782af060a02a473f8af11f561e72003c7930b9e16642c8853d06363104003809713c2361459689c1017603846c58116800f1e4c2e7859f06361cac2ec85570fba3dc43c28007007600e43ec8129130a0c1408b87cb10751f7618d87dc9f3f148c18d8f9f122e24444118c1f05fe2e345b782af060a0c0c624874b0e9a02a42cf81290fae1ee406786850fd21ecc0058fa51f253eae7c4887d0f723eca7cfc52306361e4c395853d0aae17647cf8fab0e9a249449189290f96208c41c88c516de0abc1828af10f0a02a47c4887d0f763ece03d817b02e6033c2f08117008e12927d5c7930636173c7d58c419882250a7d5ce5f1ee21bfc4dc47dd9bf6245c488882305fe1f727d4c9a113ba257c291831b14123e5c7c9874d124a248c3e5882317ca20e43c983050aae3e240bd8173022e3e9e0238a869f2f37ec62a8dee9f2716742cf831b1ee2245c488882305fe2e34157830506061d2c05e84049ee316742cf831b0f261cac2ab85d915e22b5435e874b124a248c41188391f120c1274dc9dd12be148c55086ff1cbf0c6c48088ff17ca2f2441c8b8d0f2637ec182874d0aae167c7c443b79ed2148c101835f06b60d741db8a231436287c72f8a2f05da1fec388851313fa289474d8a209dc3155c7704e9b8b3226244e2831b1d361e7c03f8ad50fb21fcc7b88def104636027b8c947138a0c6c7b889171222233441182ff055a0abc05e8129061206ec12181dd15e20f4c4d94f71928e271418d87930e56155c7b88af09d3716641fd84a11d361d24492882310d22bd415784250216))) (q (q (ReplayFast.packedGroup 6 0x131448285cf019239d404b89f50232309c37f4e758a463a42262c9051cea27042624e758e2e2b32262c59d0a463e0c37f890117922dbc73a84c51eb23a5e38b89bc8a4b016c2928ed718a224143a6835d06be3a5c1e64f2f839a0ac274bc0c91d2e1bfc72a8909118a1ef276bcc511dae241265cc31919713b5e29180c91d2e3a4674883cd019216742cf86ff1caa240403b8bc91e6a0ac274bc09d0132025c2f181190f96230a748c35d0b3a167c1e68e5581921bfc7c1890112122e5c5e48c2516de0ac40e68f5b007600e408a4c51946230f63b28a1e986f241461b89f51a8a39fa61bc3cd0e9a0d741af8f8308621bfc4808909179223145b78187830e30da482caa30eca29da292c15900b5131637f890117922dbc0c38f4d1e8110c637f8b111d290f3656682038eca2a0a0c3c9bd0eca26620acca170eca281202dc20300162864520805b1476056451f8543030e0f344928923125220bc69788c509890f365208a3f0b2e150c4e4898d12960be44d1874d0e923b5c519835f06ba28dc1768e770e22290c2898a3d09760f34482872d1efa0c7c7974187948e21845238c9d148228fc2cb8a470a8627244c6894b0e5a0c7c59e8c3d1cf50566005820300b628ec4e4898d1296290450c85230a4a05644928923125224ac3e5882f10d22bd46978be51072238c46284c50aae156472a818714660d6c7768af1196a1f4c4ff82cf059a03a4072817b03e607dc1828aed15aa1c9c30e86bb08621a1a0c3ca3b139226344a589ff1d2e1c3c3888513147a28e40238f691d222bc43ce87b91eb2314456a80eb0342061c0888f8d01a131463398671148629141ff86c118a13d661af835d15a93a4618e872b0d3e19cc52144c597ca27244a5872d0e520c5418e831f146e3d644ff84c5147a177c2ee819f0342115c5788e911f7e2bfc5194fbf939226343fd8a3909422b5433986711486291430783ff03f21952748c35506b60e8c1768a32898b28dc28984c50e210566005820300b628ec2928a4102b239547484fbd80aa12142124f2f939226344a5869f1e5d395629e85910b32173c2e58a3d0a262cb46c2850709c6038405d83f3078e27fc51c81131caa10720acc05b147629040ac8917105e3d647484fad8d3e23f27acc5910b3228f42898b2d0e22038451b82ed1d8e28ca0acc05b147627244c6894b0e5a1ca418e831f146e05644d1874d1dae28cc1af835d1efa3cbe5788ad50ce2319c5224159946e29042cc8159147a2b6c2898b5f1465149600585251e5b249460f85d98df6291a292c00b148e080c4e4898d129629044ff86ff1202242460f8be5118a14943a68d8106be0d7473d85571f0a176273dc74d06ba0d7c39687290bba1ef418e845715e5149650c86ff120e2eec480883917ca27244c6894b0b3e167429285570ab2390c3a58e7b15aa2bc4776c31d0e56091c1814e43939226344a5835d0bb3390c56a45258b3a167c50c86ff120e2eec4808be5139226344a5872d0e520c7418f85d90e96149473dc27704fe08840238a388bb316742cf89c9131a252c2ec4e4395e2379618e869b0e552fde0708508972b35146f243cd922e2444428852f0a5a04942408e430fd105663968729063a0c7c73d405b9482154c4e4898d129628645ca8a4700b60f3448b8911123a233444887cb105e21a45c68c490e961d34605859f13fe28dc0ac8a33059e0b346fa80e503e62b543d48f310ef628e41e484d082b329042cf85531392263450c82c917ee1ea43e18e7714863d640ac8a410b3e28644e4898d12962fdc56a8af11dda28e25fbc2ed0d823a1c52243cd948228645ca8a4700b6154c4e4898d12961cb43948315063a0c7c4ff83cd0e9a249449488cd112220bc46285df0bba115c65a8bf714660b3c166810903e63b142694bf7929627242a985dd08ae2bc443e85df033e28dc4c682ed07460db41b78ef908e639dc5218bf709493be64e58019003a006c45843cd948228645ca8a4713fe154c396831f063a1ca402d89c9131a252c2cf859d1df228cc73d874b124a224441782cf059a03940f981f7079939ee520859d0b3e27244c6894b1cf53be6520859d0b3e154c51b87290e5a0c7c18e89c9131a252c7be8af115aa1af43a58925119a224473b89c9131a252c5218bf71471016e2a989c9131a28641af835b06ba28cc51b8fad122e244448d891d119a22443e58b8d118a27fc3de87a510f63cb42ee8f2f1df2016c0ea8f3d09493cbe2a985df034626344e487bd15aa252c5788ee114713cb64c6835d06be27243d487c3146e0d6c51985530b323ef47978159863e031c0d181591e5a044a7dec5531df23d660ea8f3d14713cbe4c689c915aa154c4a58af11efa3be456a8af10f4a3cbc1eb80bf1eb23cac0e786309f5b28dc1ad8a3305da0d741af83550aa627244c6894b0e5a1ca418a831d063e0e8c0cf8f7d15e22b542ce85df117e2e347c2c6bb0e913df634e8ef99cee290a5caca410aa627244c6894b0dfe240447f890917ca2e34462872d0e521ef418e831f172a1d2c3a6859f1cf71af42924de58f7a1e946dc87df08ae3be25fbcf3d07aa1a740e78cdd09a12e564e4898d12960d7c2ecc35d0a4b2b5434c8af0821b154c6f2400b8016080c18d810d145227144a38989144e150c2cb8fb90f260d7c1ad835d122e244448d8a1b143e) (ReplayFast.packedGroup 6 0x2e7e1ea8b9e90db03241ea886c9f9b2e6c26a4fcb8fc2069a7e4c5b90b6e3aaa7e3c039007a26c47e2c1d7043d3efe0648c728efb1ab43be45e58bca3efa7e1c031006a25842bc84ea8bcb027c05185e50c193f060d383cc8f4712d406181250f453efe04f80a30c153eee2bc84e49f6b00fc01d84f880931e540244fb388a63aa27d2c2231f43087c139829c9f3f01744404f978a6a14b4092811f0a8e2baa7cac79f15aa22e42d784b515e20f442a384d09f1b015424184249f0f0a641cf405b80b6001c2ec876b146d3dfe1ff8f7d8c9e1bd427a4f7b8ce21c4a7aec5591bcb0c7c3964d4b918636047708cb48fdf352c39445d99e82001c4e4898d1296290450c8a470bb237942c8859f0b3a166451e8a390df6240448388ff17ca20e45dd886b15c22e343a58f7b14660b3c1668df51dda03840f98ad50f4a20547ae850f07e627fc3f780471c56039421181df07961dda7bdc6fb120e2eec4808be50b3a167c35a82c9139226344ff80471ef609fe13b827f04413dee3d287a9102a1fe47ae8ed49ecf1ad45224f2d90c22c826f2c5d91e5a1d322ecc9c9131a252c5208a1906be0d6c1ae8de50b2216742cc87471eb21e943d48a3d0fde20543fc85d91202241c47f890917ca2eec5848c2513fe28e40238f5d1c563b54110861b1ece183c0ef831d04a21caa7b3c0470c9e0fcc1fc850f1dee038408a80ab19f53d7614e824d1c870c743954de586ba0d7c52389c9131a252c5208a1914721bec48088ff1212307c5f28b8d118a36047708e431bca36e2721c6fb1212231460f8d8111fe2e344808be51dc21d24483886b06be39547214f5b8442087c124829c9e9b37947544f41800e016c51b87651491186e30d81f50ca13cd61e0846107d53c961ff84fa9d4b394420e4e0b856213640e58f249c0712d42684d9787ee3d02007c0bb09d1001e02d800f000e1dac53e43b797ca20b2003c00f000e016c3b58a1e800f0edc007805b000e0c6c3b58a770aa61e4c48b882318ab326c5024c4198aa0aba003c3b7001e016c70180070b22165c2cc895913ae29ec53c85130a0e310429e85750f26245c4118935167e29fc0e586731651001e0038a0498ef1afc1fe8c7718cd001e2638d971f72001a6cbcf9706360d7c1ae895713aa26646cb8a7b0a861e4c48b89111236208c4288b8d118a0abc59f8edf017a07347ca4d97933227544ab84c70636148c7058d970e922494491882317ca0abc3c980bb0a7a361453a8f3514f1365e4cc89d512ae3e5c263831b1b2e1c4c2898a7914ea3a9448b891b10462bd446282af1dbe3b8405e8ea91f2212147a0c4bd09e93a964cc89d512ae3a9479ac7930aae011c1ae835f1f42348c4348f869b2f26644ea8957063619c46cb8a811b061a7c35f869d1d51382e4eb895906361c243838e0b055e2cfc49a80bb039629fc272857516513c366e38a809c17207c705899913aa255c752c35d06be20a448e879a9d3731a42734e5f805600b41594c41965a36140598c409ca31efc4324e35896613d2701c00f0ed6016a691ccb91dbe2bc21dbc05b076e003a620c5131b0a138c5ce80db077e14ec0348905892611021dbc76b0eba2a12007c3b7001e2afc517831b1882397c55085530f26244417f8b8d06061d2c482874c988327d44dc8977157e28bc18d8d23156e38d42cb8fb90f260d7c1ae89171222246c4118851171a231459f82af1dbe07347dd8e508fbb1ddc7ac43b7801e1f744d6896b13d228a41db8c411ece2a6a620c4c70a463e92482c27b1d491f76430800f120a1f747d98a268fbb26244a389c50a46380c3a68c0b0b3e1bfc3ee831b12022f943c9872b0aae3102482c00f1eda241472f8fb91d362a6272fcfb51eba3dea482c00f120a165c6918f7f0dfe259c4f28e5e9a47131c7bd87dd098e3dec7cf4905898e1d347bd8fb31efd15963368d22830f15140c342038c222b12007c00f124a307c10186ff1599080e007805b10c2080a007c00f120a2b021e6c04718e6045c05e80f6830f047c29741598a5e113c29a400f80b60f340ac8a1702b228c400781871e6a28c437f8901179232e448488c5120e21ac5dd8f831346297c3a6835d06be2f246158749146225ec4fc89bd098e30f42928ac71e1a159279acab90dfe24045e48cb9121223147c1897b13f226f43a4874d0d763d645788eef15293c2e02384229daf065405c45258d76149261ec0bb0562072c0eb8f0b158d056602d8159187939560238fbc98a3083433544c581c204521dcc0e70eee12f443c83b909e90566007805b0e2e05643a6835d0e92016c37f8f831202241c4848bc9177621ac4628b6f197239fc2628c51008e3ef47778e549d23081c16f4b9d82ba02d406d400f8b2e061c2638b9d001e2ae21d6c047084a0eb42134e5595e2205c7ac829d007a0882628c76514e92b960fd8ae50df930de52a8ecb15692e762cb805b0e2e1312292c1d71d41061e02d81870a4a2b02482c52500b5101615783050606030c0bf84048a4b1d9453e418780b6061c2928c51186e24143a68b9d1caa2ada292c597157213163b28a7a830f016c29284c518a2061c48283cd1cab1d341ae835f0e921bfc48488c51cfe1aec72a4187830e241273ac3191bd9061e2aa83cd0e9a0d741af8f830dfe24044848bc9118a2dbc73f8186898b131438b8a30898b)) (q (ReplayFast.packedGroup 6 0x14962d18aa888bf1bfc4808bc919722dbc47f8b8d0f7e241c5dd887718563e0c1af874908be075c79f8fc70a49117e54e89b113da2acc288845f1551101e3b183550d461cfc2bc856d0b1a25842b08f8482270d741ad835f06aa016c089840712f227dc5668a830ec60f3418a8ba90afa12bc35486030c1a16441cb86ef142a1acc5b38c9a879b28540648717156e12d41e68ac503ae392a1e6c9f712f21c5c55b84b50ec627d44dc86a3134e1cfc3368da515262b241518ec10c2e0e942d385a310f2067c3cf87c9142a1f141e64407880e0c547fb8a17062a3fdc76c87db14213b96257860c8fb71ce435183150e2e1f6c53d84b51e951f6e37e87630d46179418a890111fe2f245c682ad0396190c01a8ba9095e180c3068591072e34cc3a44407880e3b647fb8a1714221d8c7fb86a30e7e3b9425a87da9e972eb45e48879055a185c0e58f499e062a023edc7630d461cfc29e86fd12022f2415681cb1e92190a203c35d06b60d7c2e48319062e1edc20389bd12f62b1c50b80c90dfe240447f8909172e2f245c68c25056207343e0853d0fb5382e3a48c670d66382c5654eff9d523d6422c8f3109a9382e33686630dd2191425783bf07d11f060648e65195a327c79887c08fb70d5450b80c9056207340e58a850ede27ec4be83dd1e062b2c3ed87490b22181c0cf8f508fb725ec4fc89bd0d7e3aa47ac8f310fb6382a1eec76f07ba2022203c35b06ba0c5c3db840687bb06b41ee47b78c42075c37e8901120e23fc6158bc917762dbc1588fc7018613347a588790fee205c30a860f2005101e3b185e505fa0c5c18c81590b22101c53f896f136225c44f6871719122b7c559873f096a169c29e8ea9085e14cc63688a8880f2eb43b186a30e7e14f417e831706322f2443b8b6f080e3b9425a85a70a6621e477f89d513321eda77fc5a716de0c5c18c835d06be0d544d3866d085e185c76e49a78ec61a8c39f89a71b4a0a8c1d285ff0de53b962b68a0c98bf0a8c1d2440797922e5c0648e0a82b31bfc3b182fd062e0c641aa890111fe2f2443b8b8d16de1d240ac853d0ada30f455986a3080d30f625a852e880f29ec4b48f8482b31cfc38b86a3156626c44f684b50d760564754411386b60d5402d811312f227dc5668aa114ba2a0c3b1857909ca101c5d48343095e18341c982e1095302cc06d44078ec61cfc2548ade8227016c0898591080e2a8c4ef896114ee1d8c6448adf187a3b6454e85610e722ea42578602987b2a8c18a8319062e0bec2b08a9d0dfa2404471885792be26844ee87470e2e2a642d38ee51d5115863b18a7712c2277c4af89a113ba0d7c1aa871715321cfc2d38da505460e942ff86f30cda1bf477f8a9e880f101c42b86fd06b627e44de835d06be172448089091792309415780bb1fa22ae42d385a30f3e1f143f28a1719723f0454a440786ba0d7c1aa8319062e0c542b085910b92101c4fc8a17152a011c37e890711fe24245dd886b171a30947c6879f00fe1f9440e81a7053a04641548e2a880f1d8c2bc8fc31f7617943038c5f0e7d044e02d811313f227743b185790e2e279442b831505fa1cfc35189ed03ae101c5d6411386b60d5402d81131db230f455189df12c2294453b8a9d0ec61a8c7c2834117523694257860d0c060e4c1cb82df18ba1bbc32e829309361b1a7c2c7630e7e369415183a50bfe35243774c3d80b6215c50b897b137a0d741ad835f0b922a5402386fd1202241c47f8909179221ac3df8b8d184a32e415782ad0e923ef405d81cd0f3e3f443e287e51572069c1dc83cc90af15e427280bb1ee1121615186ee877312ec27b84f5077212147ac411386aa0c542b08c5918da044a3dbc42f1d51158649b897f137a26844cc87630af21cfc56f84e50953058c1eec3a50dc21832089c6ff022624943a488a905fa0c5c18c890117920f7435d8f591d521edc0ac84c30982033c797877687bb24045e48c2b06b60c540898a09124a1d2418b831906be3fe42928ffb07ba30f452f41138dfe249447288a905f60bf418b8319022612a475481590dea10bc346845d0a6112a64928f8488bf12ec27a85350a5e12142278ea882271d2418b831906ba0d7c2e490011ffe1aec7ac8ea90f0e1e7c42b888311021f143f28561034e3ff43a4835b06be172408943dd8ec61cfc38b86a31565044e4808bc90562075c4848c25120e31cc08984a901ee003405783dd10f219dc341845ea007081414e821a8f831f043f080f7034e044a800c31906ba0d7c2e48f851eb21e7c3f281a7200202ec7fd8ffea003242461288ff0f7e24045e482b1022607341dc4fff95461c5c54c4ffd81763fee2728ff98af215a455c4ff781923dc27fac1bd03b93fce06481149fe329ec7f48a549fdf29dc7f48a509ee722cc2d38ea8970320ec4928f72805300ac0148b8116de3e6c4a14fed822e3fae3e888a29fd31db45af4fe792022f943c9831b0e5611745e48e751d52169c7b18d8a9fcb14f43c94fe38a9a153c7544fe192223f7e428852c9fbb210448e4fdb89762cf448088ff17ca1efc3c984f502aa15347a6c3fb1e993f6626a8fd7974a1faa7eac4b314453f4e1df83ea9fa315a42724f2381923c8a3d7c7af0b5d3f3e3088d2c8767011c25980c911221f2c41187e909aa04541588cb91dbe0f441d980e71f1d3dfe6978af51efd) (q (ReplayFast.packedGroup 6 0x27d44138c251f62011c22e8c7302a2069c3f0882115e12d9e02388291216209c61286ff18e6045452e819f01c20e946d982a303d125f62568b828f331bfc54947979a7614ea1eec50b092e31a21dcc05b0ede17941d9831b06aa172459f8e5f1dbe0abc0e581cd017602f42948fd107720f7478184e509ce14f42bd85770f2601b448882a3074a17ac2ff86ef0f2e141c24c8c688f2f1efc5c68cfb0f32011c4be87db0f2d25f655689a51556278459e86191fce1ddc6338f588fb7168c27a803f07fe0fdc1fd89f10fb91e5e55b89e50f2e30ea3ccca8b13b226745488a890c322dc43ee43dd8ede1794404857b07b914a655089dd13422a1c02386ff1202241c47f8fe717ca21ac5c687490f2630ec72a8fe287731dbc2f2831b1fa2139429e857b0aee1e4c404806d122e24441518c1f05fe2e341d2826d0bfe089437783090d662cf43a48529156d0ece1ad805b02261da41dc8a5f150a117c55183b3062a3fa428a8a17155e2a540648c9b0966209c5d284d507aa39dc56343b387721da41ad8a5f150a117c55182ed13f625ec4be89f9137a0d5450b83a30742067c0d682a300da11240648b5f0a2a2abc54a83b3096631cc47289250f922e5c5e484d51936348c15883d505f63d640e58ac70fb616ac705445f8a2e2d7a1dcc35b07720c5422f8b670a2a1e645028a7914ea032464d84b3104e2e9426a83c707aa3aec53f47b78ce618f23ccc515062a1da41aa87990f6e25444a289650ff6326c25986730ce2207c67d89710c1e25d23dbc3150b921c5c5d487b71c9a207c4138c251d4e284450684b51c913a9e0648ea71c921bd42598d2d18f93a9e52c8a8f05da011c26282e09c9b326c5088a0d140e18440eb8b37096a33f23dbc7690ce61c3c1c88c5c88bf0ee43b4835b0f6e095418a876906b63f0c5e88fef08be2a04386867314fe075c156882516062d744d3c3c709c5117e3b485e5175212bc30683930e210ee61ad83b916ce145422f895913ae281453c8a75019212cc4d38a7f173f075c5cf49a78ed21a8c339873f0bee369437982610c7d117e28a876906aa1e644d3845f12e225144b2895d10db075c436445f8ed2393422f873e9c9b1da438b89a70d222b7c0d683a305da393c52c8e1f14a9269e33989a696cf1da45e88b6713762a0473e870d019219cc53f8a7503ae0f541588b9316b92d9e3b48bd106b62d7c4c8894f139a296c38b8ff1096a185c35a8ec119f61fa42d3881f115223947ac8edf1d2a2bc42a3842f1e0a0c0429943b98ed20ee43dbc5170a2a294453b8a970e2e1fec54c86710b463b3a1dcc7690bca3f0c7f78fbb0af21cfc56f870d02c6056636c860c8227016c0898159062a0ee456687b71546215e7fb8a168f6f1bfc47f8b8d120e21ac5dd890117923e0c50b8cb910ad0ee618a83b912f227dc5418ba90d521edc5508b67158a1c5c55b84b50c22392e67d881f1943326c50a4b6795421c5c55b84b5142a326c064881f104e33ec5d2861709aa2b243e0c3c71aa91ede35485110e2e2ab455b84bb0b463b045648561158a075c726456187ce35521dcc3150dfe3b644808bc9055e0ee40648a11062a1bfc4808bc9055e0ee40648a05062a1bfc4808bc908620ab4483886b11fe1d8c0e586a31e060c5432187c1078e00d45d484490d72158401f80390846267235cc09d012e3e622b0c2af01862dbc72d8f611f210ee618a86ff12022f2415681cd16de23fc5c687bf1db21ae454e89b113da144438b8aa914222acc2b083b90e911ae618a86ff12022f2415681cb16de23fc5c689070ec60d7c3518f030e2e1edc32187c1006a1ae41f38ba914091ae64ee89a1153e2a6435a86b912d3169c3a442558af215f42b6858d12c209523dbc6a31e062f245b7886b0e2e190c1e387c10f6e27544cc8a8114f629d435c804707fa108a3e0c08501061b1c65047b786860d043518643006a1c5c18a8bc9055e02f465c8b6f1752389c22489dd13423e4c54c415986ba0d6c1af85c902b226f44fc897b159a285c37f8f831202241c47f8909172e2f244718bbb10d62c245c68c251972215c55180c91fee1edc15882fb158e07343e08eff0fb6072c4bd89f9137a3c0c5658c670d7e120c32b8217079a2a523edc6910fb5215e4bd89f9137a0d741ad835f0a222a545578047079a0ffc1fd87a900fe1fe440e8407853a3b521e6c425084601547d9415986ba0d6c1af835502b22a0c20383cd1541101e3b185110af21c5c556873f156e12ec34886a3158a075c3088cfe82b3056420347db8d761d2423f868a82b33e0c21886ff12022f245b788ff171a0d540ac853d0bf615b473287db14f627544cc84b51d4e3bc443c47db8ada163429e8763074a0a8c6d28969096a349c4a2415986b60d747c187b708621bfc4808bc916de2e5c3b1873f0e2e1a8c55989b113da27bc50884b501923fdc43c84d302b2187c2d38efe88bf17ec3ed44078ec6101c53b85790e2e281439f86910d46117a203c76306aa101c2bc85fb0ada16344b087db874a0a8c6d24407880e1bfc4808c2b0ec61cfc38b869108be28440eb8cde88bf1bfc4808bc916de23fc5c687bf08be3b641568a9d136227b45598561039a14443a483b91551117e37f8901179232e44718c2b1f060bf417d845f0ac2075c31988570f8b0ac4007c3c7001d158654e8ab30a22) (ReplayFast.packedGroup 6 0x184c30a8aea9f133fac08a4f858c121c143024f839f360ac27b0c6731ec225c27bbc5171b213dce3f58813198133d625980c919ea342a7b5c1fb11413d961408af29ec719540758ef69ec3005c00a80130ce2229c4508f7712b93d5e1eb83cf15d53d4667d891095ef12cc6858af719553d3600b8015002603b416788331026342c25d8f4b8e2e22227a4c51109c93bfe0ec8cde8d6301a403386b09de313e476ccb570ca93b3e1ff80470caa3aee15584249d4f10042018ad69cef0d141a3806c9ce320d437b4e5f896a3b22726c4b30192388644a84d495f30b3c57c882c9c1709e40df822c9baf208c1564d8b831e06ba67eccfd0c5535ce4f5801b003223b2574c1d115d130ee3a581f11ae52fce190869f0e552e6e30a887897070bac16f4b67807e2bc43ef4b3195c233ec16782cd0c32039407481fc915f0c6c2a48883855e2e6c2694821832204023efc4830fb7061456a4799859e09f41684529897a0fdc27c4431817a0aba216c76b1ced107e27284e702da2fca1dece3316610ee631b863908e10ece1d9805b07720ef420f8ac51d7624d220fc31b1db225bc4d889ed1eca2d9c21843bd885a0ef450a43f58036007402043bd93ea25dc18d835f0b920ef40648c9b103e209c41482ff184a24743c9872b0a92156c2ae8a93008e31cc08a81a70fbe1f843e98af102f63d5a1dec9f5137225dc18d85c9154214445498aad008e0fd448b8911104621a457a8b8d167e3b7c1578cb9039a02ec05e87db156e15a427483c70a52107c02a8f591d521ddc22584bd0c3a0ef2294c3f707f61f721fac04713ea26e44bb831b06ba0d7c3c9872b08ba0fd440f882705fe1efc612852918e6045c06287990976168c7a684f48f3311742af88b3115e091c3e9817b061114a60a881a70fbe1f843d288830b560fec6f4855e87eb0c6c3958793167e0abc65c81cb017a0fd2216c6ff085a30ec218c6ff12022f943c9831b0e5611745e48e75055e397c7c185c9141226144e08a070a223dcc6c58fdb141510b618d85c91fee14a21dcc3b907660c6c6eb83b907662e0c21643b9877228541d9843107720ecc7388a088773016c17c83b30e3e0ee41a5876f06360d741af85c90f323fdc0648c9b137227d440f882710521efc612891d0f2614f42a4855d15262adc639819f034e181c3ef85910b621e9455683fb1c691e6602d82f907661c7c1dc834b0ede179418d8e4d15422a4c0238799122e208c4348b3f055e072c0e680bb017a20826e9c5a718cd20864fa89b912f225dc27284e70af60f1c4048f031592108c1fe83f90fb91f6e5c684bb0b461f6c3a484f50cda374a3cccaa10f32207c3df8e2106361cac34887930a7a0be438f8a93008e0d6c52e89f5137225dc1aa85c9155a3a9c56488211c153a9e1a5876f1e06099c0f48351003e36cc0b289970c0d393602d83b30b9214a2710c31b0e3e0be43c9872b0a7a1a4427284e302d2036c1a880b304ce14242858f030b6e31a2294cecf0a5130ee480831b1792397c4c289c11ec52e0e18d8ff7193620a448e8e2087730ee45c18a15076610c618d835f167a2404483843117ca2f2441c886b0f261cac72f82af0a92156c26584cf10f21ae47c4867f06112e0e1dc83b306360d7c02d85c91fee032464d8829123a1e4c3958b8315250f361f4864487730ecc18d805b07720f346eb8b678636172475385111d7624d472f8edf055e2b144d889ed151e2aa437f804712023f9c5f28fdb18750f362e483cd150629dc7678a04879b0c6c2e483cd1412285428886ff1f0626144a189c1140e282c4808fe717ca2f243c9872b055e39d47ed8d8a879b17241e68aa10a53257c7c18528879b1dbc18d85c90a223b3c5498aad008e0f34414891d0e562084414891d0f260c6c395845d0d22207c5c687bf13ea26e44bb835b06aa382c5648f0316ce03144598e4d097633ea705c793008e382c61d43cd808e27d44dc8977063632e459f8edf055e072c0e680bb017a3bfc3c98917122221a45c683cd13ee25e4404857b1de13bfe18d82af01762cfc0e681cb1dbe27d44dc89770b9214f41fa872b122e24444348b8d1de20f367818ac907fe0f32778cb8d05fe27d44dc89f712f225dc3b78355101206b41d2816f0dc2046c30483090b221d2435d86851eb233ec25e877687eb3b7c4fa89b912ee1a4422e8f0311663e447548ac909760fd458c4ecf86360d741af86ff1f06240448388ff17ca2f244358b8d0f261cac72f8cb9167e1a4422e81cb1e063b3c0238ef10e923e3418d86ff12022f2415780bb17ca1e4c395845d0a7a397c483886b1f0613a47ce83c71d5200fc2114ef19caa1ad476e4ecf93b226745488ea91ee6319a1dcc3b30636016c2e483b913aa266454189571db229fc53a8b3d120223fc5f28bc9171a1e4c3958b3f1dbe39d46c58fe30d2239340e58fe718ee3d221dcc3b90859375e5088ed9142910b61d98ebb126a375c2168ac49d770c6c414891d12162cf47104dd78636375c753caa11db22a721dcc3b30772282450a8e71967a24045f28bc90f331e4c29e831b1bad0ee61d983b9006200d44bc896109d610b629e8f6a87730ee4414890b1ce2016c1d983b91052242c21687989c9b11747b98e498cee1d22216c31b10522474395842d0f25382e5b88fe2885b14f41af85c9085a2e0e414890b0dfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x419e308862ea0cb127c14c86eca0c70f2c309862e9803038460050618b4613da82fc4ad0dd141761fc8422a0b703841aa82e0a0b31a7445950578b461d3282ac4bb0b2613da829c5531a0141462598878a09f0b0c4a65039896613e2405c17702f21d3214dc0c9208100d600b8015002640e4463880b006a1d4c4774035806a00cc14d502b85220842405c80b207225e275ac127006200cc17582c2901700d4019902b1016256249bc21105cd202e00b80150026228449b88b10dfa241c58486b50c3624044718be5006a00cc32186910d4623bc4ae86170e52244c18d864f0ca21a1c190832307f20ff4227880a926f049c018803305d20b0a405c8e3127e24dc013879d196a202c1f78e0b0d1e3ad421b4127824e2562826c4b910f1412e23b84a6a0930f24575504783e20b4a822c0ed1e2532ce023882d106220cc5cb886b184a204c6808f09022e3c4c29e849f033e32ca821c5490e59410625a854909a540fe3b48bd0a063120c3274e7383f639ca7c7c1d31f1d3fae2d583fb09e93dde309877a9a131d3460587ae998715a42744c07819212cc72682af103e209c3df8c2519852256178871084f7032444a8cac824f005c00a801304f6049c6034c91896a32b42d18d08983b3244158495181923072093c0150026005c13d812712f2254481888f919b6005400980170066386c4588f771b2222ac4b6851312ca16644ae87550a7a228481f88c3122e249477087bd0e5a312447d83211fd540fe023859901da24fc49b80270f9620bc4348af5022a397416887991ed213dc29480ab03e62b5a818c12712f240c481c8970a07b1454284503b822a334c1685039806a00cc3398640a06f07ec81ac3ff1bc540ce0cf8299194940c600a8013002e00cc13d812712f2386c458903111a620a445081d7202e0ac2818c945002a004c00b803304f6049c4bc8e1b1162032445088bb1f37075c7cd412784f600c40198127129a0ca4162502f846e40b6362828b0cc926be4b88017002a004c34989ae824f09ec4a88017002a004c450812712e21c6447780350066409c815c975205319b43205027967a408e4838f6b961235fa093c017002a004c60381d705f224fc0138753167a240448388ff121630ac5f28bc917762e345708bf305620ab4191900715e232d43ce88170fa6216480c8945019202f40938f6b0dea18bc1d883d91c56376414e501986c60b3c0c1874ca00f1a746ae8ffb88b21ca27b5c937004e21e45cd861315da039405e87aa9e9b1c6c4444e5d86c603a41674d0f8dfe343c27c4c078e3223ba422c53d1a4d0eee01a80311ff50c9e1938785108909ee4a8895504f60eec4a28017002a004c46388ef180e23e47a6896d0af2336a603c013002a005c47788c7201a22c41ad8033019239741668c0712e21a8c7818f6b114d397600b8015002620b441a8b971792242c15786ff062a1d443ab896d200e1c5c39f88890d4612d472e8970980f301c7fec1d712913d363ab80350062005c00a80130dfe23fc5c689a30b2e40621ddc013002a005c13d88ef12aa254480688b11ffa25b481189451e9a00941dd88f9204b144c6c843bb8b2e0d6c49f8937004e14fc25a8cab0f1622345c68ae110a233ec3a782cf0a5a06f46fa80e901ca0eea811c013002a005c13d8f4b11dd3d364aa835b0b323d327fec0150026005c4aa835b20463ff47a55023802a004c00b87610e1a19c445388a120131ad46ca4ffd92aa0d6c00b8015002614544b288ab0b463d327b0c3d51c9909ee4aa895104f63d844a68ffd201225e27fec9511ec225343a986ff1202307c5f2875306b600c401982c5062a2e043954f618b92005c00a80131ec2231c3a9831b06b624fc49b802712261bfc48088ff17ca2f2441c8b8d0f263bb459089a31816227473a845d080a22ca7b0c31b06b6005c00a80131ec2145428b896512c222ac57cc0ed01922be27b0cbe1063600d40188017002a004c7b084e711f109ee4aa895106b624fc49b8017002a004c4b68755204622c47dc831b1ffa1e4c64789171222208c4178b8d05fe37cc6058305060609ec56a8849055e0b3c0a3817aa04725544a8875506b624fc49b8031002e005401380130066402416288c7062a1bfc48088ff17ca20e45c68ae10e5a3d7477683031be6302c1668557196a09e43d2502185860dfc162501f875e10da80ec83505a1406e15083a4a0333fec4445011896a404280bc0c912893dbe2cd8f6e81e303c427b4f6d92da005c00a80131eda1e4c47c90158a7a336a809c785108a0c92808c0c9115d40260188033201123c647882c4a01f1d6437f500d806200cc805c33f0589402617782c29be30d7c6f85007802e0054009853d0ada222425a84d2a00b114c22a8d00a007055c0a98ce8a0030c6c4894fff86c237d43a54feb927e24dc0138747050236047f585de9ffb005c00a80130a7a154c66d88f89ff715cc2744ff197ca188c3944fef899e0ac2311cb9710f2188c2684feb82ee2bca7f3c611170b2e143164fe38d8619927edc1d719c93f0e28a8fc18eda30a27dec6631f6719a4362820e9a67183c0fd82cd105a20c46158bbb10d62c243158221084e19443488299093e34ca7cec6130c2a2bb260ec1d7183a0ac27cdc3d5166e0ac437a8fcc9a27005c00a80130ce2229c68988a09f33225426c4f938d3e) (ReplayFast.packedGroup 6 0xbc01686329f9318941564f45832e04027a1c35b15b60b343598c469d6b035c06c813c9157270c00d801d003222aa755c16901b539de20c82cd059e07ec0768a1288332bec55543bd878e13a405d81190832276a005c00b0779389e0058e769bb7002c7e443f580160fd23bec00b0ef9107e005841e9b4f002c7a14da580163aaa6cec00b1e89366e0058e268113002c044499b8016266a043c00b010d010600580408117002c04540438016010a6c8c00b1b35011600580449283002c4a04cdf8016369a404c00b1011336e0058da49847002c6ce4adf80162b7a5d4c00b17512ca60058b2880db002c0364ae997ca21e43948dfb0762155c2a98dda92f311b41f549618b461d224aec15f027523f611e826c910f0cfc1c489608283002c19f808701121d9438b895d02822224174888700ce1aac39f89790e3214f41d2823d036209b42bc81cb03ce23e445284b511fa184446c48878016257417481410eca0cfc0438089110e2ba439f8adf0d461c640f5837d058a2e7e0b183a495d3002c4ae82e9110e05043b2833f010e02246d288ed074a25e638c837c91db059c0d8414192ba0ba447a82ef118e1c5c3b2833f05460e7438c800b1112021c443888b028223b43488adf0d46229439a816f01b223e470f88ba91db002c443873f1b4a23b44b8c5970eae3ab24aec00b110e1d9419f808700860104044895d054625c439f8da7058225d60b580dc92e31a8c4b6c1eb057d25763b2833f0e3225741d0496182c60b024aec2e306f91f6e23c87da92b307ac162494d8b3217724a4c3d7079e2ba247ec8a507aa22ea2e0c4f9090613da018cb3511fa00c2093c0eb0b5a13da01ac1f90d821942019c1d50063073c575401783a20ac200ac611159d004e38c888a80172564093800b05da00ca005c0150026005c0058035118d002e01884ed00161d4409380150e1e25d466f82e10ce240aa01ac6f9006700cc0098017002a00d447c803109da364466d85790a3d00d64ae8959002e005400985c1118e00d44b8803107aa12cc019900d116222ac4a2c0c90e02228661184d48b83251400a8013002e3ad4458803512e200c425980c9173e2282019c03312b1117e0648b9e8067004c00a801711de00c40058751006a25c409387530eaa25e44b6845f05da25842e088a1115612cc45880c9173e22ea018c9590026005c00a8025006225b400580330eae231a019c0150026005c0128031024e4094176896100662572018c0311291024e07f82e08063005c009801511ee22ac005803512e2024c4638753006223bc3808511201a25327d0c0c91f3500c600b8013002a23dc455803512e2002c018875311de1c048068fbb129b24044588961179221c2049c0170026005409388f700161d4428a82ed01261c52013c76d08bd002e4a2800b024e009c4a682e912b12e9e0238f092096108a013c027174e245c4ac803512e2049c0058017002a004c17688c711421c0c4808bc91dbe222c38c8bf311dd2e9e0058127002e00540098c1f11ee0bb437e88c6927f06440814027802e0054009800b024e23dc17688c7006a25c44508703120e2eec4808bc91856075c5d3893f004e0ac406290150dea18b4317845b07620f66578879d102e21641ec80471f4238aa80ac017002a004c005812711ee0bb44638703120221e401a861112e12e9e01a89710016049c00b80150026032447b82ed118e22840eb8ba69fcb0ffc2c9c4bb0b2613d27b6c0e105cd3d361ff83d51e153d2e4808c2b166d3d06023905c9b3f16a43a64d1381fe0b9a4d7c323018a0ad24b2c5ab18cd25561aa874c87770a141d3400b8016344c01a897112ba25841ea8017002a004c463870312022e5c4ac83bb11de40344588f4b096a405c26a43bb8e0624046158035135d01962a48d6a8017002c00b80150026344c463870311fe2e344808be512b2049c2e088b112ca3644288896d00ca0d541b389550e9a165c44483bb1eda23ba032cd910a22005c00980150b82049c03282e101fe06c46cf88ef0e323d044aa4d9f9b3e0c5480a872c9b3f0e8c372839e92cb005c00a80131a26231c4b2870311fe1efc4808be51156367c0708fe51ffa3d327f2c0150026005c2e088b112aa005c00a80131ffa22241dd8cdb1fca23ba7fec4bb20c1367e00b80150026344c46385c11162131c38188ff171a24045e48be5006a25c44ac8127127e009c62782e112aa0d5465c9057111231241dd88ef17e60c6c39690592001344e005895d12b2049c00b8015002617044588093006623e4812897519be313c003895499bf00540098103011a19c41084975824e004c16f82e306de040a019c96d002a004c00b80331141024e01a8971002a004c00b85c111622574093876d1156117c4b080c90126234c4148ffd0561024e00b8013002a170445881270eda117c4b0803512e20f54689400b92b2002c5a58978806700d44b880150026005c2e088b112a22512005c949006200cc827803512e21c0c47f8b8d120e2eec4808c2b12b2075c8358cdf006a25c40eb895d024e005c00a80130d221a4c47787651b3e25d400582e105be07c4106821b0532384c1d3818b0125002e153812706ce0db41b7895501261b0c82f800a9b3f00d44b881271b3e07c416f906f86aa41b635a874a9b3f367c20c821ea0d700d44b8906983ae)) (q (ReplayFast.packedGroup 6 0x20c04080850e3639e42a18ad2938f19b433243bd93c627dc2c689eb0eb21bf44808be50e521cac4fb89c7139e270c4ed858d13d615642ab87590dfa23fc5c68df312123094483886b177625fc04a893d008e0ef435e86bb15aa2bc463ac24f0b97092c71543bd8a7a16344f587490b96173c21283bd084d278e4e3805f13de16344f589c318ea144c4f18d6313e619bc6a783f30cd2198c0f886b31ada273c2cc88fb124a20bc57a89399272342a6a7c9c718ea358c4f9805f13de19bc28989e30b1a27ac4ed89c3008e16646a78423078e19040e58d6d139e38c444f8af51776249410f88fb176307c45d84d6d80be42dc4f74d4f8b1a27ac2cc875512fe025449e886710ca2f945c687bf11f6312471884fb05020d540c089cf01c21e6c6a74d6380be27bc4ed851313c60ffc4e180a3014219cc4eb876b085a1bc44e786b303f603b432b8cf3a03a237a63ac05f13de19cc63a4ceb8c1e42725fdc1d71ac635725a7c1c503d5269e05d82c6921f2f24156451b803e070c61143d98c2a06e4316405f921e241c5dd89011792021404180810a363be402f89f70b1a27ac3ab8095127a270c4e381d7134e1bd47ed90ab055a0ac4467825308b60ec406283d8934f24f404a805f13ee021404180810a363be42c689eb1386243c4808be50eae269c4fd8bf31bf630ac4e390070f3a2e6c0eb8bc912fe0ac443c80bd1eed269e02f89f7010a020c040851b1df216344f58757000e4232197c32f19e51cce3608b2104fa431228dc05f13ee16344f58757175a1ccc4fd86930c222d3c4ef858d13d62fec29e8c2b00be27dc3ab8ce50c56146c4d34cc7878e18aa5fdcbe500be27dc39989fb0b1a27ac3ab8d0c96d31c6c73c4b4f8b1a1ccc4fd8de713d5243e02f89f70b1a2fec4f5473393ae018e19f80630e321ccc5b440639ada33cc4eb4061976a0b4202fcb4f13be275c3108ceb21a2278c663862113ae2d3c4ef8ceb00c2017c031890f09ca434e61480da921f008448750d180c2017c0318d850a2641ec61483eb219f008406d50cd96be04025a7c58d13d62d3c4fd8de78eaa1a4c2a98729122e233444889db07aa379c2684b4f93ae020c0408085169e3be44e3858d13d6270c4a889daa1970c546ab874aa193154c39450c78206421a862c60f0ca1430e349861119da18b418a81cb057d361e0e181ea994f166457f8d211c61240e5708afe8ef3028c05086911b0d1dd625d85a319451636653858c8bcb007c09d458d920616343bc89df0eea27ec05180a1013e179430485170b2227dc4eb86fb120223fc5f28b8d0e921d3435983550dde0e946e0c6911b81240e3bc89df0eea27ec3a885e50a2e240a2c6c77913be15a42c650c18e9a42fe0c084f6a17b12cc6b550b98aba1cb2859c55b07a213423bcc77513f642cc3bc89038ea627da3bcd0b30ea217943bc89c30146027c030860913b616444eb90b90966020c0408085120610b438789cf138e0bbc0768d0b008e3be445180c90fa2045285dc66f0e1d42d67f883daa167329c2f2877909da131c05180a1013e42d4304859121661d2435986f10a3a42e63bc89c312fe025449e86730ce2276c4f789c713e63d341ff8f6310c942ce3bc80a3013e329c85a86090b22179425989c3124a2bd460f8d0b139e42cc48190b7885a275a85ac4c7194e17943bc84ed00c21472859c6fb13ed42660708bee98231efc5c68c109ecb0794162477993c61de44fb87692131345e492892311222f9467c84d0989b0f1c62647cf98a641023bcc9c3194e1f3c4f1877513f625fc051809f012a020c040893d010a18242c885b113b639e43a98549096a1bfc64f890111fe031c5cb8be510ee2e3426890430e5230f429687490e9a0f44129817d09023d923bac7631a2e27dc3bc86910bca42d44f7877513c614444ef89db07aa1c044808c2b216d1dd6051809f21661824042808109da1dd285bc51b0c6542d635187789a2f179428a89e31a2e240a3bcc0a3013e42cc30485e5010202143bc89f70a2a1dd23bcc0a30142020c04286ef0de61de44f790758cda1b1a3bcd0b30bca1de438b851113be18440418081010a41d473c50b38ada1632858c3d5215542be16180b3184542b60d085dea1571bec589862ea1531a4c31650a783ea1dea700cbc917ca0c8c70082b4a14b14b433c87489f3f3e7c25250a39612249c47d50a1896635e284fc5910f7e328a84ec55321370f543158b0312321ca284cc5150bc9425e5898ca8a12b21e4849c82d15fd424625d8e6120ad423e2088662a11b1c644e94cf9878e31343944cc5998a33e25f4c36705d2019c845815d02c60c4c1cf828317d20afa845c2e9058142266bf8a4aa10f0b8c81582e0a10b05ac64290838042037283ec2c3057e05a483e508186620ccc036507f85860afc31f864102d211b483ec26b00d93d8e59c87bf1efa13d427d86bf0dea12f425f8f629efb2ce43df8f7ca0f7144c271507988de05b40364eaf89823aba0adc53b0e3606240ad813aa0ef1b0c2db849c9c8f0a14376414b8a6a14b40be814b1c8d41d625a8acea0e71cfc838c4e90c760b12835c2290d1d41861f983ff14a64176288850699971a7466550598ed60a8c1d0484786360c841b288471969413e77085dd0bbe12840a78af2a04b273c00d8019003a23d280bc5691e9140563a98a84a01b) (ReplayFast.packedGroup 6 0x45a6273898b01b5459e0648a61115e2a128b2c40d0089458e6c48668a2c319ac36186c50035457e07f836f05cd4556207836f06da455277ac2990d223bd4212515d8fa21314173515b850e1bba8acc0fd0a1d455e1b780a305d20db472d82e2a2ab006c8a1515385ba453c3355151839620128a7c6c30d8a396a8a6c6f10dd20994152514b977621ac11084250532127c37851498fe21e728a3c8090dd945163fe8ed4a28710342078019008945060b281aea27f007400c801b0049412e1068da70a1d1e5621c849d08ce0f12025c7950095109e211904b084d44f603683e709c544ee61180dd00ce07aa89ccbe51b9d44de0238703184f309c08a491d8fa22472402c047100944d62468410a2670a946d6513183ca0b0a83ec1e720fa190a897c4b319e1122635e8488a25b1d5c003512b8d6a185c6bc51298a9214ca372c6e50dae09b2893c33d067601b2892c4b50a7e327a891cd8520f605a4236806ca243144c2834d8b8c1a362c301511f972624d288ec25d047135d635a8d750f1d3afe3328ebf0cd1446e4808be5063622743c951198df21d2c56d835514a60b7c1749117944a0ecc51e46e38dc6181a19cc32d065601b219bc339066e01b288ac42f15e5444e17a82bea2230d9c16f50798b4635e202fc05f20f141f602f907ca0ff017c83f400b80be002a713c05f1c4d376e02f8dda87eb017c1fa477d80be1df220fc05f083d369e02f8da69b3b017c6ce4d9b80be366a00dc05f0035006602f8018803b017c00e4cdf80be337a404c05f1011336e02f8cda9907017c6414adf80be2b7a5d4c05f17512cce02f8b329653017c5944b1d80be2c72036c05f00d9443e1299012a21b183c315510b80be15d42b8806ca153184485447b380be00743d95109892e126c67149f78d2627da883ca5703f62af2882c86120ad420602f9080a207099c880c16d069d43fe3ab86fb1212231447f8b8d12022f942cc84b30aa623ec6fd85df1a4e1ef43a6880b0502275a87ec5531a1943ee3aa90c89e73017c00e8f389b4b017c17186691b4a199287cc50921ef02cc08050f586b62a1470d8a729ad335a45ae50f387fa12842124ea59d4a13e2878c3eb09d143be02f85770af601b2876c01f16920bac0598914a1d734c486250e980be006c00c801d1115401680a8acc96af2494461859911f61d542a98df312ca1b042ee8d810e5a1ca456a900504a62bc208ecb5709f503065788777018204743d550e781fa0b9a872c02102053a9e0c88ea68dbb181c36e8604a0ef103c2569076a1c7058c0d750e18a921ca286fc2a30751437602f86eb0dd20a8c2578cdb17521cfa86dc0fb010d4366348849f0dd13e7e2a985991a3a12cc49289231252224457a8be5118a340467484f50e521cb44a683d702a6100c34f8f9ea1af0d6c16a50d58356181a868c05b146942de28a8506a13b0f54688509b841a1992846c7551ab140761ad900790f2248c3a74d599ab234327ddc3ff0d6a34427cbc3d50966183c6518f9711353ee61ea84b30c1e0ffc7cb889b11ae328c3a0864e9f2f30ac5cb862b0e4213427a9c3ff1a213bfe2598c989def3d443944edd94da075c50e498f931e286a753c0b70275396e02f801907e904360868a9b0a922ac2587c4b319e21bdc2018401106a2c3a6dcc05f0036007400c88ee9b4b065c58e4d89852602826a1c0ff0a11028602f80a0999f1d546dc4113854e044a1d9c2a7076522be25a88ae987f1d547dc4007854e001a602c66f1ea52da634b8efe8b13017c0ae806c8b0b1614034858893f712d47cb48478646211a4fbc60f213500ce0168032929300b44a449ef807e3a9a4f5c02d1cb5278e01e8ef693af02646a149d392e63b722b0c6a50ac1272e30b8cce8fb702743ed47df807e1f7a4bfc5111f75208605b8820927f017c00d8019003a229a49ec05f1b111de605b893e8b1b017c00c801d00362502051c05f187d028600d8da4813f07a432140958fa2225a042c5530f15020e1ad82cc81030c5405d82c080c7007c0f28c2280bf275c4f180630ed6018c02f89ef01460284602406396d2272c03189f70b1a27ac3ab897f012a020c040893d010a27ec04f86fb120223fc5f28b8d0d321a6c3bc8b210e9216742cb8e790e36274c4f9cf5d1d511de604f86b30d6a1de44f94cf78b2e150c2ee4b6996d2278c4fd805f13de028c0508083010a1d9467b86ee9eef2e5c6804b698b1a27ac4fb8759054e020c0408085000e274c7bb82a713ee16344f58759000e274c04f869100be27bc05180a10dda19b44f986b50b1a27ac0418081010a2da27bbc6b316d32e645b44f37838619a26f3c59909f62de46244d6d8386421a6b1c01f01b5278e02f89ef0d221a8c4f14bd7808e2f5c4674d4f984642bc00f908693c7027c4fd49c3804204ea04fc9d71386017c4f7809f13ee277e3398b4c813f16344f58759193a027c4ef858d219227aa4e1c9c3013e277c2c689eb0aa6224448b89db8eaa1ca24e1c9db13a6021404180811df2027c4ef89c3019241045b449db810a020c0408ef90b1a27ac3aa8006939f1d642a98ad28bb3167463343bd86361caa04fc9e3077a16344f589f70eb225fc050809f012a24f44e789d30bb21bec48088ff17ca2e3439587291eba37c418a831d0aae275c57882e9073e0d543a58c0b1e6d273e2c689eb0eb2))) (q (q (ReplayFast.packedGroup 6 0x46e61a691ab1efe009c1b687971e6a19d43b791b90c12056c1c680190d86479a8dcc6d1095a16328a9c2e912293dfe8d5834d0f2e43fc7bf837d01220a5414392070dde1d443b5915309be482a8a9c79706fa0a4414a867509ca19ac1df804501ae463a7bfd1ab069a1e5c87f8355078e454c2c891b909be48742e2849b091e468490c86710ed61bbc1c082c1239a46cc5578acb152a1ad43a78f7f124948761b685bb0a26007400c90e91b72455c77c9173114a1ecc18d8e0ca373164490e8567237148762c88671243345cc8fe51538f2e454c338876b1e6a40ac5af853b09be48428a9c79722a6486428f84e4a433474479a853aa2a70db48a98674881314242838e5b01fa10240225153a286454c28751ab8f2e0de48d2859106aa0f1c8d5867124322a1290dcf7d103d486653f89b311922e343a792178d6a2a028d5c79706f20a5414391a506aa024490b85b10b220a448d545ef8bda17bc37751aba00a02441e392152355485e2c883c7240e1bbc3a88a8514fe478e8f189b28f2f023c3cb51a5812234ec8d2853aa42b19ac909c3bf082148466c2870b05c602dc081520f920e47ce37d8a82a34b0d3404691d109ca0a1c148829501224694905851723ce119c1f583bf23e548363a9919ea417481c37791a10ea21c141c282c1231f016c5368a7314e2287451a8693231d46961a6808d23a213941438291052a02441aa83c72412145c288900524160efc8d2520ba00a024420891a58cd64692904d2070dde1c143b8520788ce12c20f6c1ed04d947fe3aa91ff153548163a988c6869b1c6c1a651fda3c61d3449291a9983e46a21a6c717069a064c4c051d99cb61b1c8d082e2869b47641a6853b03360de41be90ff23fa16448fa83c707da0fc400e806b0b7616cc24d82ed06aa1dac33886ef03d6464c1c082bf239a48147078aa2a40b47fc54a9203955e2b2c900c3ff225d47fe3aa8a8d157a2aec7cb8aa6a39b016c8e68a72a3fb066c1aa91fd003a0fb28fec5910b6645cc3a689251246307c5f286fb15422b1456690fd157d47ee3b286eea3a302d48e851d9a3b21c5c14a828723ea43fc37783f10ea21dac3b4870700d647ac0f582bf23f3016c53051a5a34a1bf448088ff18562e343a591a323ef26cc542498187da0fc40108980a3eb119c1f851d9a3b20a4414a91f38cd619d28f8c287052a449c1c284670ddd47ae034806b069d47661df83eca1ff1c6c87f879700360a3405191d90c7207228f4c74d171e47aa8f2c4ff08211e5e0cd81930f2d47668f890ff1a760a1c14a808d0046007c1e383eb00d2119c09d853b23b247a433a8287052a0d542c881cb0dde1dac53f919323c947c687f8d3b011a008c00f83eb00d2119c8ec813b0a761644338871703960a1c14a83550dde1d443a68c13124a2b1456688cd215147be5158ac314b241b48f6cd311afd47ae02d86ff14e147a63a886eea3cf1dbc37751e58c5e478e60788c8a3b347648f0c19b032614ea8ecc01b01460a340e451d182ba04ea87fc08f0e3602441be837921fe0d548e8863907ce470c38b91d923c216cc33991dca3c3023c048837d23b2007c048808f06f20d5433991dd095a1dbc304815b071a477e24a86eea3bb45cc8ee805b14e1477637d805b11fe29bc8edcb8d20d94766048808f003e082c0e491090472019c09d853b0926125467151d1811e1c6c048837d06f243fc011801f07d601a42308467027614ec38b85910b7616cc24d91090cea0d541e391a10ed61bbc38883810206137c17182c103e247448d98a95158e28c45248acb142e475e0eb91b6a367474c8ea88c916721d548d98b01235d47564d987551575474e3aa8a40a3a347348e7cd751595473602d8a351dba46ca8e5c31b17f543fe01190ff08760fa2450c8a10df5472630b8650a38f185c54f51bba20e28a287fd1bb0ce643fa8e2cd75153d470e89391c185d20afa8dfca67096629928dec023003e14ec09d806907d143fe38d91bb0c72008c33683e908ce023c00f8069027601ac04883790e2e14ec11c85910b7616cc24d81c9234207c48de82bf22e635d487f51bd80c645f28ddc02307d9462e8c58a9ca37345cc8d551b7808e35a28d9d1b3236b464c4668d2f0c5e46ba8d9c9250e9a1d3c3aa8dcaa363233469789b3235f2aa45618a8f235b0ffc4e551ab982646928d4c6fb158a26cc56651a187160e1c3775173a2e6468456651738ea61d5c5605005a2e640128d3d06d159546965628ac9159a41b463189b29cdf464c73791a32156194a8d1c6b5158539be3a58925119a307c3178e6ea1ff43fc56551a18eaa2afa8cfc9b315894676152919b8ee21bba87fc9b5157a2b2454f8a4521fe2aaa8ccc1fb1ae9465e5578599158146368c68aa8a32b2af42cc8aaaa327184430b8ac2a3232ab42cc8abea31f18447ed518d8b322aea8c5c5531575462630890aaa30f1ca453b855314f9461623383e89e0311544594b31966233ec1b08f00a30715d46c251819596152455a517f87fe12cc20e85950fd545f6034806b06a1370e6e190c4a2f70d5c1ac8ad4a2f306842ef8183022d3b963b78ee4a2ef0db41d34939913620b449c5175862a449c39691738ea62a0a8b8cd0109a212d4552516f81f6143a745c11f1d1545b648b90fca2d7108c0238a16a1cf006410690e69fbb0c6c1de8fdd0609) (ReplayFast.packedGroup 6 0x23f43a8900505460db41b7823d003a09b425683830c1523f61aa9235193a490492b872d062a486c151836d11f9469e1aa91a70a1e0b6491151a7a386401491a80dd234d495e55190bd155d469e8e19005058a1bf448088ff17ca2e348ba91a6a4ab163c8ee924f82d605b416251a1811e4682453c34d249e15cc270837f0ad218e41aa866d0ce64774453902106e9229e1aa85690ae64774235800b0ad215cc8b984db09c20d544538507246a47742b990ff8a7a0b1418a90fe914f104c047848d114d494e53380ed1405493e642834ca49b016c920ca65237e35aa48fc91f1a0148fe0c980b9010d486e18d8a36a423297c5658acd15ca28c28f4c82f183e1bf45178ac915f629728adc46b07e2136c283437f86fe39be29b834c914f0de43b88385852a456a1bfc3851cde0d3423588a709b615cc88585690a7a0f1c1f58023047a19c481591e905461dac3888c2906fe07b28f4c35506f20dd40cb8b490f2e46a6542919b8eaa29f23cbc05b14da29cc3498796870b0d342358fd3114e0f1c2b985691cde442c2708f3507d6008c1c29207011e0de41be918fa2a6431a1c2c23d233645cc1aa82a3231e0e1424e858d0cd60dbc107519b86aa1dc48b9918f0dde098413182c5218d463e359874b124a23348d450c7a2e6463a737c34d08d63f4c45384db0a0e15cc8858569078e0244046829505220a34143920723d20084011866b070a39bc3b584849cdf0dd43778707218d0e161aa9173233639bc24281cb070947a61a691cd88d60faa8d0c09106f943fe37d890117ca1cb45424d41854647ea458c4b311b1229e1a6846b07e11e5e8c98729122e24444668b8d0c56468c3a545efa1020b121a6c71b0699009647c8025117644ac453434d8e2e0d34339834d23420f9c1f292110f2e18e487f83550cda22c41be8091052a0a1c0448413239a16446a091e90b621dbc2f791e709ca127c2fa80bb249a0bcc1d483152436304a6a0d1271a8147363cb837d012234ec143829506aa0f1c7bf853b09be046c05b90210a1e492c8ee91e7101e127c3a98a5f155e2b2c5188a95239a285a458c34d0cda48443cb90ff06aa0db491f8591240a1d344928c1f11620d5437d923480170ba400582be870b0e14136523f869a19b490887970c720d541e39241247e48b45c5c80f0ea62abc5658a950c2e1ad41ff8b8b0e01203e5498ac9145e2ab450a86170d6a0ffc4075249808e2db2916d2350df6240447f8c1f17ca2e343a58f6720da2b2c913d06d14de0c6c5c083bca3e319ec18151a1869a19cc8d051d994be2b2c6bf8a30a34347643cb837d050e0a54908834d06aa0f1c92491a10b2219b48f485b123ce127c9139251249d47a68b991e8a3430d3490891d9249219b42c8879723b20df4048829524220d3431c835523e20afc8d0849f240e16c4916924d24a31d4c5518aaf15962a54895c4b3225549365498ac9145e29745568a15239b185c8e652498f2e0df40488d3b0c720d5429d91d1204219b469d853b02360f1c634924923ba1dbc5ba849f2496493c3a98aa3155e2b2c9268a94a49f2a845498ac9155a493630b917ea49748d437f8901120e23fc41c8b09171a1d2c7b39089106e469a844ca6f21122872924c8210a1d48168b985b3003a00649028db8a3b30d34339834d0c72484492490ff24960db433682110f2e0db41aa91dd0b6600748c291d8a497455c17482bf0936123c1c083850ddd22c61b685b10b76007400c90e90f66455c6b9912d11614926908836d0f2e0d3431c8355247e492433691dd0ede2dd423384ad003a0fa2924c34d0cda4902923c46107820fa2922c0fd008214841df8506a4830d3431c8797242243fc91f836d06aa49048ee84ad0ede18241c681ad0712479c843849524873a9c29d52419cb631a4287523fa3860ba423082c323a214ea91ec48500d910665298419144948ee89382c4a4231c5c9085239860a29c2908c34d0ce64842913cc1324554846908879706f20a1c14a8091244e1e5c1bc829505220244909866b200a0d54916523781a602e2916c591182648d2913c5b1240e466a911d0af05c548463cb8379012234ec1438291052a0dd41aa853b0e2e474491384e52422401491692130cd6488c91aca93155a2b2483683ff246734c44e552319f62250a916d0172411489e1a690ff06aa0de40488295052234ec29d9227004202dc91692130cd619cc917d005244648aa916c50f0cda104a913c379012234ec29d91d105220a5431c808902760efc0af82c5244d48ae5508aad159212cc914c6171cc241b2913c66b06aa19cc8028a8524462a845388a151592291c18d906d244b2f6464d52238df6488647f8b8d243f41b4540434d8e360d328e6c1fb1d9d46e635a874e869b1c5c1a651ab9dba28d28d2c0b3210d3dfe8e6853a869b46ac1a6879706aa0f1c7bf91b906fa024414a8291050e46942f785910b62485490f84e501763f0490591b1124a1d3c8d189b311a620a47b382b1055e0c6c76e521f8f2e46e41be8091052a0a448d28f7f0b62485433a521d958a2b345498aad15923eee3498fbaa4371d4c5248aaf15962a5435a83ff24360aba905ca5f155e2b2c50b86b515fe34dc3a751e390562bfa8e6d1d109c946e67bf91ab069a1e5c87f8355078e0db401391b90b2216cc00e80191b7222943d9875323c5)) (q (ReplayFast.packedGroup 6 0x142496ac49708252d065a08f08a5a716c42888f7f1a76124c28352d1a48e14ec75392cf8a421422962c6fd11fe2e344df8591251e14ea932c0bb0589481e3c78a6ea227164429d40b7816e010212cc9030c720d34047808d1a764afc336841317664b141f392650426444c12c917323fa1bec48388ff16122e348449119a23246768ca92a2a2331e3c35a91bb11b6166488c42598b6a1dbc0d592c704b21b9c89382f3074d444e04689030cda023c69d92bf08262ecc1a68639258a499436392cf0a7616d4903919d0ee21bbc1319113252a40d2967d005011a084c08d8139010e072488e9113249647f44dd92cd8dfa4b2e5c49088a4cb023c69d83e70cda4afc31c834d078e0b9c0f8926500164b2c8b9929514d629bc9458a66a5974b1c24f880f0e02241c4358b090f1e2a445168f09142549960478d3b257e0d3417381f1078e19b4802880f0e06241c5849264a58b023c69d92bf08262ecc04683c707d201ac2338239258a084c0e48087027214ec2c885b522e647f437d88ff171a1d2435a92a2a58b4afc96292c722e62ef4407805b249a4b265398a6b0aa62992963c76f190d4b16046806b0472023c3639005233a16d429d8139010e0724907c1f115021e3c584920ea57f066495f52c38b32294a960c8fb14d547f653891fd24694afe0c8853a990f16d495f853a84b314ec6438139031201b404383a504b207228f9cc1f23e54afe0c48608a57b0c6c56d8a32a57729ac2cc8a66a5732af43c08a8ca56f2aac6858a12a56b299c9558792a5673df447f4df782be37da958c9071612339a957ca4f1946296a5cfc169173d4ab673f89e8a5572a9c2a98a969c4722840aa8d6a928316347118940a55302cc02052a78aa62af2952ca6d15b62962951ca6f1346296a950caaf154629245f88a16a53f04e4043529d8b62141a94dc4b319f94a6624a8d3a84bb07840e4825d05890e5616182c523d60e541c9860ca3d347a4492529791da0e9294ad17300b54a4e18d8308a523142c0598d90999329e46648a7ca51f4744162528d83f62972945c5991ae949963c78a80840f0b8416f8041040e396a481c717120548161ad8a509337396c17049039206266c1a683c707d6119c9329204a50b2a545658aaf22c21e0493bcd310e9d48162d985b50b2219d48b5900524de006c902526f8d8a0a848f352658b6216cc2da867507eb499400c83f501420b9a932c6c5041a485290cc5bb0b7a142c4c38e5b1d2236424cdc903069a266a8b6d26522d9266e1e391730b2219d44cd921922c2439c58189070df629c48fec35b14b9463e8b9916ba2d629c452e835b23f945ae37d890123fa30ac873916194e60d6c52f50e7a4f60d6c942499b87da266c28f85bb0b7a140487382e71b66010a4cdc53709ca458486380d7132e36cc4cd51618b7616f48738d91041636cc2829160920747344814c2da18e463c0f0923a92070d341e38c2d1e6a0fac1f6926f0a7601a4224811b1d4e49dc8b592890ea648345388aad14ba2854464835b12054a265398acd14be2abc50b91e386b6478a8b5d28922d623244688b03171a2b8417f8595120e246435c86fb12ee29c49418a5ca51329cc5668a5f155e285c8cfc35b0df62b8c57f516ba33e1bec480890711fe24245f2883910d62e345708c250d7245aa616d26f07da3cd41f5853b00d211247538c2ca50f29cc5658a5f25031ad456d516ba4624a1a616cf350a76046c8b983c72502147c28783f322d62b145498a2f159a28543498047185a26aa8b5c6fb1202241c47f890918562f9441c886b171a2b8461286b90a1e0fcc9189287152a45ac5185287a4f64a0c942c9b314d949ee93d8a58a5070d6c6db8adb1d8e40647768c0b063e37d401d8af2a50319d479a9173078e3dfc284808f242649fe93f8a71155a2afc52e859906b6486293fc6fb120223fc6158b8d15c249fc4d98a731e86297a93fca6d1e86296293dce2f135541a617a82c120d224048f95069985649f493d8a7f146241a4524527d94da46ac833527b90722f244c7921b1b6d49e629d860503123dfa93bc511185d49d654192738dfa240461591f7a3ee29fa938ca2d14de0ecc522526f9e6a0fac29d806908ce3a9c17386751b66197c32e820d0086127409c8018a4db41b48ca526ba4c22a12934c1d7149131ee2b48c7aa4cf007c0f55265919a26ca931cb03241d49866868a7ea4b716cc24e5255a242495428552598ce60faa92ac5bb1cb549163088aa8a4831af44e94e85955e3a1452f434d8e360d32908d0bd14f140d65358a4b143a298c5378a67140607ec2cc9034a34f136c642502b8ad23212737ca710f26291a1a6ce6f06993e662b7806c9e8b2a8c2598aae91fb29c4523831b1f31229e922850e86ff0374162434d914e0d34010871706fe0f941df863908d614f41aa83c70cda19cc92a856f11fa0dd481591a71e8a143a8d3d25f246a327492091e924221e4c4928a331ece2b6a815c0dd204123f61aa92550ade01b4011902b004214f48d392590bf617dc2fc925b11fa497e92e87531546247c557525d95422ab456484b31a02185c7eb525b870a0d54287819705b20de4151848507521acc18a885716233e643a98aa31492285c3808b1119353e665508a15148e03247cc4857a4b61cb45518acd10ae292292dc911171a1d2a92cc0230a0e) (ReplayFast.packedGroup 6 0x2b2c5578a950df6185c8954dc593662b4467643ed8b6a14ea012c717004a19c41f64421808e108263dd2bf02050fb663d802507da40ac1a683c724b23cd4034846b236a45f48db87050a261c2c9048dc5074548268d4924100b60b7c5358a6f14ce07c494551b789ca46dc3b58b5f21a602d4904853b206a164402d91b3a41640d43aa91b306b6295a8dbd1a923f1267e048899ea36b496403583c724321dac177871109be144c16082c3062a072c6c38b83236a329e5658a9514be45845578a1715820ffc65351b5a36a1d5455d8a8d157a28a450791bb236d46d68da8925122e33b4938d1a325494866235806b00d23cd41e391eb2432137c38582c0a433139406b9271237a16f42dd84130a1604041759218a4e349c46189241a3524902938c7510e0e0afc6c38b832483490466489bf0d6a46526e2ce291b8a14ea920d1e9124a23346979089136647ba63dc0250ce231ea873c20d05bd31ee01283ed0a2e40ac63d83c724b21da479a806908ce180c30692410b221c448c98d8b05de009c1ce91e70d664a148d889250e9e439c46488d3167220a4844835b131d494669f882ca417458490551ef94b20d6c8f752439b0e47ac15f5209973a482429d52418b6249e2245c53b0c06122c69d521194321e3451952098b7a16ec87b84130a1547f66ba8a80a37b490c28443ed87da40ae33980249edf23c454f4903a5562aba478d2a71595009601288f10ae63212478c9030cda0094478902b22e523c601291a708d6240c31c83c7190a13842b488f114e24a5491d8a8291e314f4885856911e23dbc91d805b14de1bfc4838b090a6e456628390ff87e6272a7b7c53d21fe016c37d8a7312022f9412e48f1847e1bec480890711fe24245f2886b171a231435c88f12476016c4a9899514c629cc5358a6f14ce1cb447d8c490b321b047b7904e91e31bec4808be5150a23c412e4283a42229da12ec72d04b3486c53040258e2e240c31c83c704b219b412e802505064b4c8b991bd22b147a68ec8d31250d46f61e3828325a645cc8ee91bd14de2b2c52d8a91145a2af450986fb06b6240448388ff17ca20e44358b8d15c23d747768f0915b6406460584a32481477602d92cca37b0f1c14192d322e61ad41f386fb11b6241c47f859116122e3484489cb1b6a2ccc91d83f321ee1432141c28322e647f4830c6fb120e23fc5848b8d2112467435a878f15b61d2496191ba8507203c141875325110a0e37d890711fe2c24570908905062aac52d8a131f5f03b476342838df623fc5c689071612272c83686b506b6236c527859120c1009612e89030cda0f1c92383e900d21124012828322e63ebc8acca71145e2b2452e86b5223335fc6988ada9f5f0f1c92383e900d2112414191731de616449684ef39de629bc52d92a306b647a2141c5b10a76046c753850f07e60a0c5388a2f1592297435a86171b270d6c6c942838e02240448388ff12122f9441c886b16122e345708c250d7242248ec92310ea64a0c4e58a5a804b240c12e866d078e2e2c01291731f5e3bac37d9195120e23fc5848b8d21121e3c0f89118804b240c336825d17160fa42338259004a0a0c8ac876f16ea16442d992e2a2b32e2c37f8907161242244dd922e971728bc5648aa114ba2ab46bf8617072b12cc7bc4025920619b41f48467004a0a0e3a892510b222dd2012c9030cda09741f4846704b20a0c3b78b750b2216cc012428387d2491c31c91eb25890976481866d04b218e41a682c9072a2e2c969917304ba016c8ee899513a229c450e8a6b14de1ad430b86ff11b6241c0c2859d161200d4002425d920609641ca834d0c7219b45c583e723862a0c481866d072a0d3431c825917164b4c8b986fb07ce18e48e1866d120e23fc5848b8d15020f9c31c91c30d6a272c3c7874907e607c42c885070a1e456426f804104ba072411c828f01220a0c9044b8b87d22e2c2c885b10b7645cc20991bd00b629c4916cef314dd46f60348d4f05d214848f5850b01fa0dfa5c5c3e900d2491c8de853b1d4e143c1738413012208421cac9030cda18e41ca83e7171645cc7d791c300b629c45318a6b14de299c37d83ff0b321ad49594faf950645cc37d88ff171a485c6644b8b8cda0f1c5c58523078e18e433683e71f5e4b841e3866d0a4618e41f38faf0592172437d890711fe21ac5848b8d0d7248b445cd271109b1ad430b89cb0f1e1d2401f827d090606143cf88b9109a16bc1b2878114420ecc51c4faf8b92470c8028faf150544ae35a8b890f013ebe37d890711fe21ac5848b8d0d722a044e5878f0d6a41b401f827d14ea0ff43a481850f3e0ffc45c85ae872b240c336834d078e491c1f48069072a45cc77585912322465429d86fb1d4e241c5848fae9dd74b7477586fb22562a4a96ec90111fe2e5c5c687490d6a2b2c5558a9f20a62af21cac90307d2119c923866d04b218e41a6839525ba1dbc5ba85910b664b8c972d25115262b24895caa122562ab2971c02525c329c4517923525bf0ecc5234025804a0a846a4cd4923cd009600d801900494b761f48069248e401454186fd120e2c2496e859125b14b7629d8ea715023ebe35a86171f5e1942712c8f318050e561ca91d10a7616cc712900525b93896174899b0542479c6c48e2525520b9296ec59125b72a0c96cd21711b50e5628e8394a5af)))) (q (q (q (ReplayFast.packedGroup 6 0x3f745244c878ed2321a4b6c6710ce60f04011871b0a7600840ad83bf078e44841f0905912da37dc04692bf04220b9c9204df78ce219cc29d813b23a225747bf806712b21c2c904496d8ce61dac4b68b9d09ca1c2c6fb83a3074e098c03650598a2e1b8a631d19318c53f7654a8aa314622b1c5608951142d352652b855314a1318e4668d2f0c5646ba5c5c23100d91b9638b871b0dca0fd43388673236e0efc0118021069a0f1c6318d4907e201ac0f591a917160bbc6114b8b80d246a43a8917d1fba2d7c5c54fdd8ea21c2c7ee4b8ba3521d442c891b30b7a2e2a6a4d1a9077e008c01083e10ce625b43a88d4916be0bb4289899705c125b689382ef20b225b26a4c6710ce616441e38d490a2646ca6a4c7510ce219cc2c883c709ca352415091b30b7a49526d4cf0d00b62494466927c98c70fd41a691b70042008c372871b1b5219c43398591078e318a830c05b14e5318e7868c6323ed36a633886730ed636a41f88ef30e1601ac0f58c2320c141a66e28a6ca0c301a48be8fdd9c520e8a779cb5f185247a402d8a6314de29ac53692d314c936a62c88da90a261c2c26f8997122a0b8402d90349b531c445af82ef00b629bc50e919914952e2e866850a8dcb1c5c8db85b50b6600741a683f50ce216c433985910046008438d8da91de647d41f8806b03d61b9438585f1184645f49778b8a8dcb0f1c5c591930ed20a845af91e70d661b949424ef38ce219cc3b48021078e145c2728fdd0c1a1b9c6a48a8514fe29e45408fbb14e936a633885b10ed216d4339859100420f1c6d485f11fba0fc403481af16be3bca7eec02109ca058c86981ae9b5319c42d887690ce616441e38da923ea1834385899705c23bce37291e89b531da41e3851709ca18343738d490ce23c3449286710ce634bc8d788cd232618bc6d48c31136647626d4cd2f235e46c49344d49973e434a5c5d19311722a549018aa2917329fc53b8a7915023e5c53a46e5a3261b944d988c9167233ec97084b3144a2aac6bf8a528dcb2a3c54e8aa924022b0a1fad1b707820fd438b871b0a7600840ad834d078e1b943a89173200a18247798467062a257489388b9171629c45668ac5145e291c88f920c97171d4c3808a49158e49a46d448b987820efc95f8bb30e2e45cc010815b0ea2181c1f2851c8dcb46dc1fa834d0dca0f0438b80230e3614ec01083bf078e2e2c33a88b9257e2ecc863927517f72ef493f48b98276019c0f588b9218d2e2e1e0871700461c6c29d83bf004218e41f2866d114e22e404692bf04222ecc1739061171522e64ae928e914f0efc01183c700b629c496491dd114e4932372c3f5236e00841e0815b0dc61c5c45c853b00461c6c1df834d17f6023409892bf047a2ecc6a4851d078e0f8403686e5062a49cc5668dc515891b9637281cb1fba2b34562926321513f768c48a7e9a9314ec08d83c7258e3bcc24f8467224e35245388acd158a28bc523869307663f726a4c6fb1202241c615886b250628ac5478f0914211b8e371860497f714ec08d87170e36056c1e3895d23a204ec4c08ef3202e019c63d81eb20d20b1417b82e0917346dc1e083f50e3614ec010815b077e0d3431c866d1172143c95f895d23a2040477982c505ee483c16f48b9878e0d348db802100460f041df83f50e3618e41f283e30cda2fec38b853b0236056c2919117011a04c495f823d042201b417391e9171622e437283150df6240448388ff17ca20e45848b8d0e5642244dd83070cf636d2372c26d0dca352245cc5c91de6449c92586ff0e8e241c47f886b16122e3435c908915b622e288bc95d23a23bcc1628a830e06241c9178b0914ea485c5408d47222e299a5fdc53b02b62fec28792bf12ba474408082c51de60bdc16f81f123f93bce3b783a51a931b9c3044bfb8a76148c6a4808d257e08441738b8b25b22e2c2e48bfb224e4bc26a4c95d23a20b1491592d917f748643b786e707490fd638b871b236e35242c891730b623bcc80285b50b6600741a683c70cea49bc1fa86c508ce47d42f685f5242a4bbc0f88315224e45ac3a98ac5145e291c3498bfaa2d7458452f8ac724d22924308925105993bce1f2866d25c9352677991b70e3635241a6916b078e49d28b5c591077e00841e3867522d616ec2de801d0d8a19ac106918ea2d71644863918f132e2ef2779d1b70e3635242da83bf078e45ac33a4d498b220d341e3863907ca0f8c3368d4925b63bcc5388ac9145e016c6ba91c325193bce77991c300b648b26a4c5911a924b6a775cb8d1e19352677585b5003a16c42c8802105424b7c2fa91e7020636241738d4917154b7e2da85b10b92164429192ef224e4bc4915ca7124564b7c51752f18df6236c48388ff10d62c245c686b90e9a22e435a835b14dd32fe5288cbf141145ae2c885b3003a1b14628916aa5df1dbc2d983a505420072976ca8325d71d5c53e52e99476075c51152e7985626ca971d04514094b865518a97150e3eec54f52dd8966328a969c69319d54b460eb8a2ea59b0a94962c48f09361bba959c9250c2e4a9e6978780a3ab4a2c12b91d4a5171d54944d1bb0f1e2af2943c2a50ddd3bae2c885bb0b663baa853d0a70f394a0e8c489ab0d2649a293cc233039149a69348a3097fb2ff44af52198ede2dd2905c6b51af146de38d8024a36b1a4c53f512b959a) (ReplayFast.packedGroup 6 0x23fc75392a9171a10f48898f0ca3d3485c8f451f58d6a29ba8f4ca1f150226644ea895714ee185c37d8901120e23fc5848b8d006a186c4e5874b1e1a1f7c79888788e771cec8f451f38e2e1c6c1fa8a84a3bb035c27451db9b6a29828eac8e7124d36ee30c864e960f2f245f283bd167e1a445834d6787fe359c6dd48f7810e23dc04482e9133545d61ad81fb10560b327ccc0d91f3145ae3c3888122d5330e50a8c9b055e2a8405d8cc288f311e42124183830645d28dbc0bd13c546ce52f916115f546c618d8302a333294c8c7c35b08313ea60fc8fa8a2eb05e408b516b8846109422984a69ce72a5456586b5155e351c58489070e022b322c7ca311596163c52f91611ce6237a835c5ad0e9d203e2e4852315262b2435a8aad1a8e23742ca88d711c60ffc30b8a2f13ea26e450a880f008e109422984a710f60fbc3d2901f20d5456e18e831f05f63c14754512b95020c7c18e8973136a27c41aa835f0e8e3aa47708abd0ede0c5418e831f057e0e8c4e981e7035a1124036473b8df60a9c480890711fe2f9441c8b09171a2b84844873b225627c44da8a9114b60d6c80c8adb059a3bb424481f30fda077c47f8b8d14b62b6c4da89f10e762b8480c8489102a1af4480883917ca0d6c776890717760a747158a12a25735fc4e5878f20da253c4e68a4f07fa0fe41af89e311e602ac05791371401445e31a82828e7728b49408a1a8e171cec5668a490e022b2c35a8a95120e2c244e58d4707e62abc2d8850f0a0e0384288870a8e771d4c39d8ac91526291c53884e30d6a0c6c274851101762ab46a38b3b055d328622e88b287eb148c65082c907ea272451a8a45252a14de2e486fb120e14dc47f43f58df6328416485231202241c47f8c1f17ca2c245c6912b252a172488b915b138a0fd28adc3b320d944ae47f8b8d120e2c244808be5183e254c4e88a6314de287490386b5244e272c46d8d4707e6120c1fc8591030a299c4f1850f11e6038405591371405328637f8901120e23fc60f8be516122e348448ca1148a28cc6bf8a189943328488bd15b1459328635a922715b60ecc50d41138a7a044c8b985690e7625ec4de89f915962b345398a31152a292455186b50c2e1c04480890711fe2e5c43c8b09171a3dd425b89cb006a186c3bb83fd1eb22b543a781830e151cee3a98ac9145e2a4c5238a7115421ad418d873b0f92235c1a68d4707e62ab42d8850f142a03840238ff28e772f2465041138e762b2c5668a73146229240898e6f90c241b239dc53d0e762b247378a2f148e29c448883b323b51cee88b82c90a7a148c37d89010e76240448388ff183e2f945848b8d0e5a44ac5168a4514de456e1d99226a25744ac4e48a35252a17241fa512b8636254c4e88a1d0d6a0fd430b8699006a41b446d859f108d445e29e9117223e163c3a988df159628c452f91611ce5447e5648a2f14ba29c4447cd7f03f60d6c4475117a3d2445c37f8ac9148e297453886b5191f0c6c64751179202241c47f8be516122e343969089257a0c6c7b350c787fe328c32a84b31b5141665438553151940ae54a83ff155d406e1b983710035303e5c6926d181d2f1e5e3874a9f33442c274439b8c060e6c30247b380321eca616c56b1f31309e1b4901a97f70c843964b118a3e138a4c0c6b511fb4acc47d48a78d821e9242bc1e70bdd213621e88c68f2f1ad46bb470b8ea62a8c5188a95142e011c38080c9184d163e3a991d88a6f2c245c683f5909a41b21f8c1fb17ad0d364e58ac8804b0a0c33883f5004a15cc235858f07e10096141853707ea11ac1a683c70e36009401083bf0cda456c1f884e1221615a48b99275218e2fec61681048b1f19b4141c3f508d61e5c1f8828307ea11ac3cb898085071c5c3cb871b205618e429b83f50a7a0d341e3885724be0f1c29e88570506008c235858f0ade01b445383150e16245c60f86fb24b9229e151876f074a09b42ff823d051e121242bc3bf004211ac29e83c70a0e416442b9173219a0c548938b1090af11ac01083bf0a0e416429e83c70b1e15bc2fc85f7219a01b42428315224e1acc42b88a7149229cc1d98a30914f1cb464e88fc8b1f11ac453924f0b1d43362b785fb0bf2317e62f806ca0b340148669059150943368f98916a0b314f412e9175249e0dfa81aca251556294c0fd91c88e171cb43854283a00a0a0c5414fdd8bfe0e926d4ca2303f629423cbcfdd07ea15a42b984e109b614dc235853d078e19cc92c8fd30046448438d90350f2e245417592408f2f46a482c8da90e8e1e5a81ac76b16be354481a805b23aa465c8d950698c1e1e0282cd1a920c209745dc8cc89fbb0fd426d853708d641647ee8fd30a0d41661fa85690ae645cc29e83c71fba487489586fb1202241c5f28b090e521a4c8d74fdd87ca46da779c2a3067209b24c0c67307e104766a383ff02391c2e92b8acc8a6f14dc1fa46e5a5621bea1fac34d236e0fd438b86e50e1525b609d91d112ba019c4ac470b8782008c38d853b0042056c1df83c70ce619c48c9896d13020fc48fa808d02624afc0358211176607ac1738c8720b23f7438591eb06fe47e2385c6730ce2464c82c8fdd0ed61c2c1bf83151de5416654a8acb155e2b0455183ff0b3244ba7eed1ff251646347bfd2e711ad3bce8f490691b8a47ba385d17d07461c2c77991d51bef)) (q (ReplayFast.packedGroup 6 0x31f463f8a25155e258c4d28a970d6a49f450583d50d2611cc4d98c63119223444728b390b2a2c7c30d92239e124874225c44b10f6129a245c113055619cc8d0927d0a2a42dc6178413032e0e56010810084af044c33982ab09da095c93f42ab8ad2145c2728fc109c62e742454257822619cc828825715462a545638a31142e3d546a382ab1e99095e089867323261ad4911867323260e5412b529b9ef21e0212bc6b52536095c6a34395872a351a911ca21150e2a3c259869305da33ec47988c911ae42a469e878f039628e40f89222a5370bb454e90a90396353c9745051a326414435a929b0f022c2490284b30fcd48169028a64a5034a0426a527da32649f45558a89155e2a5c55486b50d260f5431588c9167240d41b6836f227d49f61aa919309da49f4828927ea4fb0db41b78db90036006400e88f9117649f44525051a3261ad4828929b94422a1c52784b31ef235fa828c78111ae237c5848835124e1d3c8288a511b520b54947c4f10fcd4a368c987811612249c3a54d6d9ada2d22945cb1f14fd49fe8c9927f15954a0e130826707494a060aa8562a4ff2b0c54f8aab152249f634983d5253549d67bc8ce6a4e7079c3214f2994ee3ca451b526d84ce057c036500388b2400a931ca430c1e291292fc499092a0f14045525d84be08e292bcda9059a294292acef9063643a2913c60f0aa61cb448b88cd1632244417f889107aa2cdc67584d90d3e0c1418181470376489a928c9f123d22762926c01b003a2292925d24b151d442e274891505860784885524b95862a7496e8aa8a48349848c58a7721fa29f291ac1ad0c1148ce90d872aa45f2b1c59b8aa29f33019c7cc47db8eee1f6a10ac28b038e08522b1c05d116a158a916c16302ca0b02915c0ab019d489e65a921d9d8a33ea90ac35f0e9d3c3e0cd8f0ea41f183c0eb8d7f1d1e235a906c83505a52d4e5a982aca4131aac1a0873e9ae700746b9520786720da41d24e8f98562f247478878a407007c06e51ff9b8e2a428fcc80d10e6382c65e51f79512166454645e3813a02642f148c792b6276435a8749118e48ca8f9cc2b17ca332c4f951e9813a025c4f083ff084947761ff8e30a2b7332c37a90b293e7390c4f94de58aba3792895cb6915a22fca66ec4d909a2032c66e48a78b3a167c7ae89f3196a229c3a54e438d3e390a88fc729077a4b224d3c1cb134d444e18d8d82a1931a4c3078d7f11ae30ac5f2904d13662c6468683cf0aba00c2861c2e905bd42e625285dc9e73006479c507d839e088a324c64909e93cee79d8b2104ea09f410d506183f21b04862500388ba18aa7fdc56b08e13c665f28c2b0d3a3fec8864e73807e00f432a4d2588b61ca2661c32321712fb62ab869d0e510a0e1e38d2505052d3e12d8b4e972b1574801872c96330f5c34e862a92571c5c56548c78e92248c4718be5124a23346ac90a9136633b458f8459049e055c23e8bed203d21366158be52185044e0898674901f075c854470b94561e3452c463781c22ef22c7c9090e01056e28884e28243038408b41138e2e1c6c88b812122e64014089858f223e47cc1749061185a056c71991dd101201b46cd847103ca21320adcc2d0ea2056c97285912431163e88b87530b1e0ba48f99061185a18dc71991dd101201b46cd847103ca1c2a31bcc2d05d21d4488b8e730b6218246a78063035a18dc843806d08e203f4385c43d11dd044e8b981130e151eae07082e28e771ad41fac917122234bc5c6834d98764722090c71b07ea29c438b9117223e1cec54182e920c20484719910b23ba01b46cd81e5210e231c753843d1d7214ec2828c7a8243445c38b83f50e3629c488f873b145e2a0c1748a9315921ad430b8acd13ea26e44bb8aa1101e2afc2a98b19124a248c4958d2f17ca186c01a834d23921cb48648f5d07f20ff40f88315063a1a643ce82e305822bc465a877b01c202ec56a8ec502421eaa58cc6b50c2e1d243a5859d06aa14dc46b8be511c6456c396480f87ea2a8438b91170e3629c488f873b15060ba48308a9315921dbc8f9815b246a2ab41af83ff09662c64407415b985a0ba42d880630c12421c0d680fd00da231c21e815a8e7728bc56486b5159a291c94a831b07661d2c492882319850fd688987170e36445c31083f50e760ba483086fb1e323d545ca8e33221601b46cd84e309d247740f290871d4e4aa421e853b0a0231ea5cac71b222e444c1fa86210e2e1cec17490610df63c648fa8909118a309447f8b8d120e2eec4808be523d227c44da8973145a2a4454f86bd0d762e5455e876f185a47cc83e874d22561cb4395855d0ab61a6c754507d957a2a442c8907d16e947ce3b782e9095e1b9c256912722ae0e8283ec9b513e2148c27687af20fa284a8f4c6fb0d6a3c625cac55321923d746f8872d0d2201fc18e8643103a2e540e5829d1c5545468ab82e0a0fb011c0c1506180d641f278cc6210e361c5c39d82e911fe2e343a4874b0b220d545de82df1e3238cc4048ea70c86079c0f2910b00da08448ee853b087a022278cc8ff171a1d2c4838b0906aa0b7c0f88537145a2a446a79151142514de78c82de87eb1c5c38d852307ea27e45658a73146241848ba8536a22747cc38b871b222e188439d91130c861a9c4048f9923d1444e0f381e50e3647a48858f9909d201b415d86fb210e) (ReplayFast.packedGroup 6 0x341e3078d071efb0ffc7dc895f13ba26845118a3b141224d4412881f16123d8c3a090689abf3304076920d114534c640987ea9a0f289454b8a3d164b0c6c69649f183ae341a458c8c9166d229e1ea8d328fab0f5416082bf0176072c3ea434d8386010a12bc3ff164906965338a6514c629ac9648f7e813b02744ad89d9151a2a1c54491f7149e3e7c4d1409d8c1e333c0d2809d04ae245c4178af51a62466212bc60f199e095c44d88b084af183c6678f5d1c8630ac43c8057199630ec453834d13e224942cf890315ea431a04ec60f199e235c46e8b0918562f9443c8595102623144938057199630ec9288047013a240c6a483ff0b3238c204ecf5d1c86027401f8256999f28a45538a9b14ae0ffc2599274834b183c0d289171222246c466886915ea34bc5c688c500ae332c9288e731be234c45128a9714a641847d6835b199e0c7c91341a58c1e069444d88d71163248c45889031a63166486348b19eba390c30787290d3a229c017802d12c622c44af41a58c1e30ac43c8057199630ec0d289031a920ffc6228d299a62339a0d2cf5d1c8606944f84c3b9faa28924f8c8a7125223144928af5105e183c1a6859f0bbe431c0ba8a5303f6435a453cdf1069a286c6228a24869b183c7399061069a0ffc1fe89e115e506967ae88dd16121654462892724a237c43c287e5034a177c2cc89a5114d081e8ab8206869b39cc673864f139a1afc579409d9eba390c2128423013a0f544d08257914e39ea005c11300161dac540811300161dac542800b0dae009408987690ed61c143a886731876138c29e825724c224445c686b51991095e89083f324c2245c69789ca8017044c33991930a46095c1a6800b14de28b456189b513e22af45488acb0eaa1a4c69491951556016c6af92a3124a248c3f488cd17ca12f425f90a919963d740194d5f8d261d5454082ef1a522aac4f889b512e6284c426804710ce226c460892319763da47708c4906aa3d644f982e110e62464070843711ce13dc34684bf04561dda694c7550a261c446948a450636075c6af83bc9a530bbc540400b869a095c08986732326002c539897b137a27e454a8ac714622b047aa8d29232e2abc94283ff0f023df408e8b09142e207c43280e1124e011c3a784231ed20d547ac83d317de348c5244d298a262cb4890871101c20fcc4e588df106a3b1c52f82ed186246a402d413b909a235a005c5230226095c339834d1a52464c7dd813b0d6a002c8d48cc9124a4a9c53c413b951a47dc3aa88c680171ad4089867304ae0d34694869323263eec86490d30eaa28a455392b91ea6235c46f8b09078e30ac4718835124e42a469e8b1f0396474c21482ef12423e64005910714ae0d6c86b928f0e9d002e00585710a7631ec09d819317dd434e35a805b05de213482888d720d240d2864ca670f022c2449392c0a0a3213446b89230f1e41b40f8835517053eee596912107e6144c34986b51396344446b83c717ca41ec4c584e70a7a02cc4ed90d314f934a65368abb0eaa47bc02d8c310a2646348d78d311b8d0d3612b81130ce60d345618abd153e2a4456587550d260f5487e8ad113550d3612b834d150a30ee089867314ee464c53f8fbb14e90d3612b81130ce6464c61d8a731eaa0d322e8d0a1155d0d365518a95158e0f54518834d14be34cc50b434d958228c45638a9515460bb450b834d1bee0f546a781cb166e23244688b8d167216543c78f0903e217446948b82869b0bb402d8d4f03962cdc4648b8d16720d3261dc1130ce6095c61d905112de26c44f68a6d14562aec8c591a30eaa47bc02d82ed07eb0fd487d872d062a0b0405d869921f61a6c3aa8f5d196a432449288911a5e134c30d8ec4a1931d544538dc6a0a3044c339825718764144510895b133a27645468a630d261d5487d90c900b6245c5278e4f119a353c846c1cb21514146089867304ae30ec8c98fba9a67011c1ad8d329f770f5434986b51366427446488d1160600fc1fe8b3911c2165448c878f163e1a2487d81bf145225ac9118a0e98772a6c5328a9d14461ad43aa805b05de213446b89231afe1e3c61d8a509b27122c6c98a8d151e416435a91f72119364e8c98d931552468c8c690a09b270f546c94f7f8b3234726c9c6930d6a318c7a989171206276c553448ba3262a6c54b8a6512be27744d08a87153a1ad42cc88fb0eaa31dc49191f32519095e08982570ad2145c30184e30db2009212bc2571502044c33982570a46122c85b83f314ee2a148c98d9314fe4acc53a4d9391922ce490b864e891717248c98a7709162abc4bd89f9152a2b1c25983ff1eaa0f54688864f0d2a1a5c46b8b9725023402245ca7514fe122c53b4c2f922e1caa245ca7907aa3eea155d05124f9095e08986730556095c2458a6f145a2b0c54f8aab15222b2c3498fc307aa472c522448b84ae044c15585c90ce6122c61782ed16be0b7c28a8c7d18fe07c45578a970d6a0f547bf90c4985f095c0898673055649f428a8fc3216e30bc1f980e11b264ac45518a3114be483c52452b19b26444c95892b31442293c9078a389b27464c52c8a6d1456468c6c952b387aa26ca958c8c911a62ce4570882921123b1c4c7511394ca2a745118a3b0d26444a93eca89155e2a5c55486b507aa3dfc81a448b84ae044c33982ab0b92464c2458b5f0a2a))) (q (q (ReplayFast.packedGroup 6 0xbb4624905b1e252c3e15387170b224a9c58792b5154e3ee455752b5885a164425992b5135a27a45078ac11576032443c831b0dee33ec44d8829111a3c4c1598bf1195a039c2ae8948a56b164495e912fa25e0ffc54a4b0f961e2a9c5578a530eaa4ad4963cbb913452c3e5878a0f1582295c18d8cf4961f4af44bd89f9137a45845878a5ea57b12cc3aa92bca54f4a9c55148bb8032007400d88baa583298400387172351392e0258ac90c2e012c53887171c954afe47387e69c972b3418d8aa1155a12cc72551f38e2e45ca2aac0cb0aaa134a896c0cb09a539ee3aa8e7a95d300b4574479b8d7a1e6a664d1a9199144a600f91f29e331d4c78c51238b9244b2827c4b5225139fe02f912297d30ccc5f44e7b9cfe39ea202c48708093a8673f904e97d71aec75049f38eaa27ca060cf3101812d5e5f58b5680634034018479b8eaa1e6a103c2e9040d2d0e04d8b42a19b15ac8664ef380d63bca47bc08b11ed00d630b803499ef1d5467b50dd8ede43726cec20d1b3935063558d40a53b144494e512384d6448a6d3c20d1b4d48263b29208a3cb0ba45b1501f892e4792226c44d203d4216270908480bf09ac02f52bd8aa63d443c952b982e604a295bc5991b8d49b60648c9ea3674adc52d404b8e2e012a868c6f31c2612c26e6c2af19f6207a1facdcd152d012e883804b17220fd493682ed05de2f5e9068bd714be28c48d98b0b961635fa5ebd20d17ae474c70790d106361d5453550d1a3a61d545078a571452326c59dc6170d6a2cea5ebd20d21a2016c4e88a65132a29ac9648a0314c647d45258a1d0192185c0fd8bd70f1a235c5cb8be511e613646fd83d113d54ac669b8ec6a4db49b41fa82eb2543298454091a9254149b6291825d950a46a412e8a7687eb441c387876b150a29f45308a81220e1c3c3a8926d14ee4a842a986b512ae27544cc83f5143d4a864dd86170d6a41b44928a4d143e34bc3c6526da20e1c3c3b591070e1e1d442918a77150a09765408a7d0aa6097448b89191222246c44888e7171a23145f587bd1e1a167c30b86b514c22e343a58cfb06ba27544cc84b715aa21cc7988e67845632f2708c76d1799323e7088a96964712fc5914b7f83ca41fa025d10724da2d34025456388d618f2025d26d16fe10b42918c8f0b92012c539897b13f22a8c5578a4914be285c07691611d8e2be4416831706322e5c65692a108b2158a025c04b152e299c5298a3d14160d6c18d80c9055e207c57084188097399c4e88a6f14ca26548df8a351496280c47980c901da1f24416889b022a39743cc82d109f217043d281fb07fe012a733cca71cce291452d8a1306360d6c57c4e67994e12cc7338a33256227fa733c4b30636399c50086172519399e18d84b306b62be4479882d1cee27f2653ca9f12be27744d08a3b14a2481435a8a0906362bfc416882f179220e4479892508622cfc8d884bd0e9e06ec11485ab0b5a2b5a647cca716fe18846478a6f12e626d454f8f6f157a2aac5228a5b0b321d547338c44991f323c5358a67237e1d542cc8ec0991f4ae44818aa714a628f435a8755191d4ae695384b300b61d5452b8a0f25630d6c4799092a54f3ee454d528f8eaa001a864cc0713762a0453b8a79149a281453a90c9143d49b653c8a8114ee29d4259861724371ad494d50d98d4e18f27bcc2610de53d86479892298c307945934bc58aa629e452684b31a2e31125bfcbc516fe14548838b4696ff2dfc5518bc5220e2abc5638acb0ed22a54259860f1ef1301e175870e96ff2f14883876924da4a3c7b082ed05de2f8c5bf8a6d14b22aa45218a11151e03b418d8c0696ff4ac495c8b258c1e2dfc5448a3d164a28925bfc60f096633ec43c921b1192207c432889b11ae4a9c58c8c61131e49447da8b7f21b245ec5108d2314714ac65558a45145a284c4368a909ec32f143b491071ec214543864f61a4da4a3c95882eb1ec229b495cd1bf146a287450192b388be298a7b0ca7f24da4ac4175928f1ec228da958ca61150229fc5e2926d251e441c53c8769243626ec953c4b30c1e21e441688d715fe4364527528f953e29dc17791129efb0c6c7be921b251e341c63e528f8c1e12cc946ccfb250b207c64d4f7d950e3df454b528186b6425293ecd2d144949d6064831b096633ec4468911103e2fc41de86290565486e3078a07141612cc7bccf7921b13d8690d8a79140a3d8453a526d978a441c926c7690e1d2cee59d878c978b2f1453e8bc515022f1454291a914fe29dc2a989f714e9466691382c1058647ac936517f84ce01b25e2d24d24ea0bb48cc8ac1157629ac5208a2914ae46ec49a835b17894366259860f0fce2c0c1ea906922fe18ac35990d8a4eb441c5a5524da20e2d32913c0b502ba037278eca751e3a2812911c60f241f0f548e541a5834a29b27bfca4f14a63dfc52c51999bee3ee45368755233148365378fbb159547de18d91d2999f2aec546860f199d3bfe5228a3b148628f477f8a38a3e703f484351cb9fae13428ccc05b21a2299450e8a6314d6254450151078e2e002a84cc3552131434e2b4851709c543261ff84b303f6357a75dcebb0c9d431e954891484c7098413182c4a14f0f5467e4fd580324932668c1cb19a13eee55e8fb98eaa016a7cfc3ff008e3d8c46487ff103e219469e821f1dbe32e42128457214d) (ReplayFast.packedGroup 6 0x7b286cc1b715d5331e66384e69273245c5f28af5127238c2864ca81140a29e453a8a1f21322932857d09907fe1bd4660509987fe07ec0768cf319cd414e2088dc49fe32c9c77481e900d60fa27ebd13b12290b5616a8a769f2f102c3314f7f8ed61fea7becc8b0035355e6ab87489edf125c24d86629ebf0a2414286648be717b42f9870c9e3b103c85b4cbf997e2a5a741c5f70e1938660348e18963b37140518b1d0cc9398602180450cd133e600e801b19f1392e8b189409b8b19a46c486628aab1254249866285571ad4548404b813a0aac2d8871b0095122e30b868885ab29e49718a4c8557027437c871b0aaa0b5424589df055536ee25685b30de20a8c1c68c2d0c1121b65578aa3158e2a545248a3110da285a5ebc0ed14092ee60118ee8853f0a7c90348c782c60ea212ed0d90c7a1194036409d8e36012c2c8825d0a461dac38b8bd7013a36ec4638e0f0eaa29ac55e8a57141e28a454688a71575231e6dd88b9118e3dbc2a991bb1ae9231e6e288c7254627de5dc8d0c918f37144fb88c69b8b47bc536409d84ba02743b5871b009616f42dd82ed16be266c28080a105c52f5e12e87170e3610b44ef8bd69b772a8c5658a731462297c5638a95114e285a4cdc2a106da266a6c9c05b21d134e635a8a9e917322e454f4d0792de26c44f68af299f30114020850e99eb29244678a1684bb1c6c38b825d2541333e69b89be8e272b2c7af8ac684bb097438b91a9013a1c6c025859105d61c4c8c98d4f03963c344928923119a2f94920922f14e91c4e175867316fe1c4c280908684bb1c6c291871704b9333637986e905120a92647c72d0e561a4c8c54c419e3a29fa5efca770aa62a125e2cb4901462fba090c1210a1d2d5e02380c920752bde020804305c5266e1d383a102ca06c2495cd390e95240e620872c91e33f5c65548b99b5235d2458d1a90e91206e1b980f917dd1926259881a8be3019c0f38b288ba3190c012863e880310046dd43bb8346177a04ec6f90e360272155c71724fe012c2da85b305560bbc3b68fe922ae0b7c2f883bb13350aae38b82aa89e7449c1d4448b89160b543108a3b147a291402585910c2e3df2245c04b0b22498c51d8a3d148a480451c42d594c228dc16a87690ce6432216aca81146e1c5c53c8af714ee012c2c8852305aa0bac6a781cb14fe2a1445c8eeb1162231a16ac4b3149a347c502409d813a2a845568ac9157e12cc089919123e60b543078ac50e2e2b342a981a51a2e226c324874885ab027455691f3157e2a842598ac910f2248c95b41a58aa62e5c5f28cf920a50276495804b0b222f1404e86f50e2e2f7c0d28abd153e2aac4788acb0eaa0b545cb8be51fe2414c87d8ac3078e1a443db42d59136248c74192a321321d320d2cbc51256185c04ec04b0b22027455e8a9f15562914259871715961d540d2871715962af43aa8a9f05de2aac259842d15862a443ea83d5062a37120d2ce61254502765ef8717013a277c0d2409d8e2e012c2c882d5013a10b46c98a951eaa174204ec04b0916171424d848f05aa1dac38b859113be13cc5538aaf14a62aa43aa89a3013a248c3748be50d2243ea279c71700960b542c884b309e6277c16a84b30096164466785531efe1fac67d8cf10fd22e942ca8911007e49445ab448b85aa1dac38b82ef009616440cd8199031e2fbc1d1831509162a9c557890314a61d54963872c8917012c2c884b3091613ce52f8d1f142d122e02585910966122c3aa84f2891712cc24584f394ae347c507448b8aa61cb448b89111236224457a8b8d118a33a478985df0212333216ac71715460b54216848a85ab2a8c707804b0b224814528874d124a2bd46478aa30096164470792050e9a2494697882f14a22a5c6d48c2109e60b525efca350e2e29248e9805a978b2a045308bdf1256183c025899f1b4228dc38b8a7714fe19cc5e282eb1a0e2e0a5e2c60f14fe19cc8d48a7d178a2a125efca61125629dc0258717133e368451b8bdf17de2e0c1758cf49a0f2dfc1084cf5a15e329e0e1821097bf164453c84b3235239844db492b9c9615545508ac90c2e2ab45648591096621e444d92dd1525155672585551256185c537492b92561c5c30b8acb06362aac54f8591142633d452d842d232524ae30b8a808aab15544958a9f155612cc5378cfb103e0c6c592cc9b1425155672585910aaa2994533920114c5155638b8e4b0aaa164415392a7194e2c948978aae964b164488982a7254e329c592867317be3df45544bdf86360a9c5ef8d0715112f7e2598f9719f64a145034b2586362c947be8a0b155210b452986b506b62f7c64d4f7d89661fac678881307fe492c7898a07085a03b45274b258eda172415386211efa1c541768b24a227164418d82a7254e329c88991ff14162aa42168a53244a268a8ffc4b310f233c449183ff23fd444e18d9113096633c493a83ff140d444e93e8a88994f2a8c54b9113153a10b465351138c42444a953ca7714f22a14259831b19f6207c62a45558aaa1c5c30b82a7241936663788c539b321baa57bc60f14fd1556725859115ee26d455e8a9f12e62aac53784b310f21fa43f588c11246245c5d285550e2e23c473d8aca95ef392c57b92c0961f314c3944af78e2e16445878a6714e646fc5328a6b25921d545018cab15ee22345258b8d0f7e)) (q (ReplayFast.packedGroup 6 0x293453d8a770a92168c49c873082732b1c07683d519660b4a02fc67100be008c0f28f0308c23acc365870d0272145c593413988c23acc338805f16fe0bac01181e51e061b2c62d870d0d461acc35292e716521a449278641169a46a489d81b32352321c91381390b2214ec71c4139827222c2643c5ef14ee476c4918be521f62a1262dcbd3164d06ce26f82c50bde476c18a81b288c31184338805f03ca322c0118b4d164e2f4c89a841110371b0c8a6446180be07943388b7f1652008c384924f164e036427241b392462f943958a848273249457a82d481a70b34526405f8ce2034c40d876900be04e463281b31d7a103428c41b390361da406986cb18b504e60698139081a034c09c83bf103619c431e86cb138e083c04681f110121a44320875d07e6017c3b48b4d190e3dec15b82bb0366357c38d8d9908c22a126ccc81b0ed244ea230ca7721f6293423089169abf16140b7811b1abd04e63388138990f206c3b4805f0a312dee9708dbc80bf206c06986710be215841f2806d0c7a262c06c870909d2017c160481b81a619c45a68c070e1a320409c83f3077e102c31e86a31012206c28b8f991dc60edc8a686b3235238f43a4892515ea29e427a84fb0976260a40dc0d30ce2301c09c870f077e190431e88090d460adc20583c307e61c3464085f1169a146440d86650d8a1b3493f8c8716f629ea643c56f190d2dee35985230e3a04bc6d5835514f2168c25d8b7a9037034c3388c0702721c3464085190e1e0efc320863d10121a8c15b82bb07e62d340f8820f076e17dc300816f0236206c38d8d5f94f229ec2d184bb09ea226c43b852f18f32a142a48a76903729e45268a0514c229dc4dd84b31abd11864178af5036a280c53391bf198106d64dd82cc81a719c40da80d3180e04e489a8411076e083c7f143b79ebe31e209ccfb31d65034e0da86711cc2034c047808d027240f407c820f082219a209cc0d3011a023c3ae81b50ce239842f8880900da18f423084110cd2083c40d81390e39034e0da86710be22d3408380d3101218f49098dad01220a92083ceb30d8633a2069c6711cc2034c3ae81b5076e0bac08380b9026604d438e43b781a601a43ae86710be22d345e782c12102057c8808411203e155429d871c836b19c47308c6b036a451c6e28019163a36247af902d22de1a44351880901a62e446cc83b70e12140c160815f01710ede3388b9101a6369c5a6923701c2208494c871d230629345428a7d14c229dc76383b721f54a661998312a46f02e428481350b8545be37686eb0ed23b8a8a3c67118d617c45a6808d01f60a948b78ed7207a3b8c8a341b58ce239845a686650cd21acc362914301f62d2476b903d101218f40da83c7253140f609692369daf16e481e41b58ce218f463585f1169a3b8c666875d036a3b5c7bd41b581f6144c38484ff07d201a40da819d026e466294cc0fb06aa0dd41bb819b03261c6438d8509017214548d492f901764a6298ed0412637025408c52998e96249444884d914ed45be07d8661041e4c6c8b74c5b8ce218f494c86c50d860efc00e8669041e319462d8c8301fe4c6e0cd8bee98b7316c28c413981f204e45f780b923c2034c235806ca27719c45a68a7c9daf3c0c63581e50576398476b80190d8a3d7c89d4ed781f63b5c2845319922e22a44d1895713aa150c25d852f0a5a4c5e394872d08a20524887531594ae165c52a53098a16141c0cc9308a6274c3487b530f8a264c1c98783dca62314f483d43dd8a260f74596530f8a264c24986c08f03324c2e6349120a61343dc08084e5004216041f5530789ce45a4059802125ab2cb496a850aa60b079c03653038eba0a24868873f0e1e09841c882a4a603008c97fc1c31d7d1c1631e87050e7d4bf61fc83fd15ad042e46488d315c21e4441482d1043e042c15843bb8a8a0eea97dca9d156614fc55d52f9821a2ae4560853f15454bde30f8878a5eb3abc3d452f399a21352978c3e90822137c7a447a794ce292c53587a714054bbe1e192e78aaa1102972c1990b894b8e492874ca5c312d42598aa4a5bf130c43c52dd817a0ac296dcc2b215207445b48be50c2234346769003064621e43ce8eaf11650a26969809105123b8c37452d39c263b8c379494992921352963ca69077a28fa960ca4b077a28ca95ec17702ea0b3a56ccad9154149f65268a7f24fa2812132c26504d60e9295ac1e70c7d4a8634892a11c5d4a9e34c869b0f394a860f2863e9833306416652858c2229fa93fc01d20a549f653c8aff0c2239c293ac6a70dd933e600c8cf8a4c7071c107524b83f608822e0c79d196a1dec2e080ef0f314906576877b196a1f5c113831702520c2212dc25b046d396672c8ba119b140e601f803b207226922e0c7a515da03bc2e0522f87aa228256cca9307aa2b122cdca9b15b22aea078c59b01e148963088cf099d319bc6e241098aa612cc48088ff1212307c5cb87bf118a36046748e351e263ed42ee85df08ee04220b2c3a1074e0ce4893826b02ca0d42084c1750212275a903c2a30dd547fe55d8759158d47ce0f28642a3df116422985dca2c718445635157954e41a455d513b9dc61bb2090c3f308360482897c1e30c7d444e37d8b13221918d65638a491fb628c220ec63500490f7e1ef841ca1d32b143498acc847b0f0c33141ed847a) (q (ReplayFast.packedGroup 6 0x2f945c68c491b5629e452685131e9d25b62cb8a7a81a719c45a68cd7150a19c45a680430e1e1d44069805f14ee498448b88cd112229fc53a83d51e36184434980bb0c62072c16149219eee226a069c671020a2d3453e8671169a3dec2898a790ce20a9c5a6805f020a010c7bd8cd70e1e1d4428980d3069a38f44ea899912ae2a145028a7f143e29d453d804712423b8425d83bb12ba200c4348af519763ff407080e705c600cc62b495d9152245c492852d0a5e39ec98b4921918622fc57a8b8d0e9a0d545f780e11ffa29ea1a6ca7d14f629e471e833189762a145028a4d0662342a069cf7b0ce21c3c3a88cd70086041402f8b4d01a60d3435986c30d8a2574011801d1242144c48a84dd0e3631ec6d58a7f0e96248c5f28d0d1509257628989210e1e1d447308ebf04164c0438d8a85057e36ac865434d9242144c4b686650cc60d3480f8411057e023c161871b12ba137429d496d8a26008c3318665077e102c4cf85c51242442c26e871b12da14ea4cfc9210a2602341078c7b09ba442a069cf7b0a2619c4069823d847a155484740d380be10a47bd867119ae04145a68cc88087041402f8671169a14f40698c6505d6335c4cf851312422f7c6ce8c7b0852010c664c6b30a263322021c6650cc6082c1e180429993332449188e325162a1263dcc7b23c22fba6cec0d305d619c466b8105169a29ec53e8543150936365538aaf0a862a925efc0d305d6017c4cf89210ce231942898103178a0b8c361820b1f2e010a4cfc10501a60bac66b92f90e3619c4632805f169a2f7c4cf85010b7a36741714bdf8ce2041429e80d305d6335c97c871b169a466402f853b0aaa2f7c171820b1fae0084973806b24852f7e175805f0ce22dec7be820b032e2e0a5bdc91501663f5a4cfc2eb133e36845c18bef0416431c010899684c7352452f40d38a7a2dec5ef8671169a2a1429e8b7b1c5e098c2a18e510ce22d3453d84e509c6034c06b8d8d1cc1034e5ef810500be19c45a6802319163afc0f891a909c625e41f5806b08ce0a9437686b30e3636ac8ed8925105e034a728c53d16f638bc13185430ce22d3402f8c811b0a41ec06b80d91b223cd46358f7d14f61c6c2de91bc9c5f19c45a681050a7a2dec5ef91a9150a29f42a18513140a293453c8a7b01da166438d89bf256229826dec0231d7d36660118d8d877e3ef2659ca850a8629ea5efc05f0ce22d3466b875d12b20d1415c87371c4e333423384e892b31d7439f86ab15be1aa406c84e912b2008c1f54b7b8ce22d3413183750e2e29dc29f8a7a90372204213446186ea017c38b8671169a29fc53b8a7b14ea12d41ea861123950dd63388105169a46a41318375150a017c3388b4d14fe29dc53d84b50c223d4487e43758ce22d3408291a900be1c6c1ba8461122e49aa230ca8514ee20bc44888cd1b5627544cc8a0514fe293450f82cf01ca29d41ea8f1b1e7a456c26880c7096e00ca1bac671169a2f7c131434f9536166c268433195ea249498c42b79b5649f2131c671169a29f4082c05f0ce22d343b48b91180e1c343878517020a00840118263056e1c6438b8dab02720d3c53b86910d561cdc4ac80bb036610847de83f30b460dd457a89250e9e1acc33281f1041e0cc424f83b688432aa45449245214d0dd62d18e348663227c451886b106a0b3452c8a1b149e28041ea8420856f19c43b4870d0a2e2d3460382b70e362e4453b805f1b560cc215bc67100be2d34942805f0ed219c45c88c070e1a145c08280231f7a0fcc1d58b4d149a04e415b8a7714fe29d41ba889b14f2330471a85a314190dd61ea8c2b172e413485991710aba15244d489e5144e32fc0198630856f2a5450b8a3114be2a8c5578c5b008e3304728842284c704143388769180e008c7de83f317221c3c386851700be2d340e582b7057607ac13182690de6127c2fb873f08c21c6c09c928506ea2a5450b8a5f15462abc62d80ed1d490dd609c8a7714fe206c5528a8b13060dd240dc5491b1a29d2230cdab066229da1bac3d51d490416338876917222d341ba81051e6e19c43b48c07169a2e447de8375882244d4048881a820b19c43b48c07020a3ef2198ca79096649f209ccb7b25c22a5a082c6710ed21c3c3868517180e2e445a6801f020a198c33486b30d8636240f881c702720d3c19885b50e360dd423082c5062a47ac9738cb3023636646d5c9bb14c1366652682cd105a20e41828a60996716d429d85fb03392e8e7178a5e88c3489c06e816303390cc602f86710ed21c3428b8b4d0e1e007c1a78b91180e1c7419880bb244e037494c835508c232fc6af8925112220bc6598ba29abf0dfc3a74cbf95661a4c55c4cb3a5c213542698c5b2542152416986cb93062a92230c46106fe1d3c4928891105e1b2c5d18c87a082135462dca9507aa2b1a5d1ca5107ea0b4a365d2e1197d11865528b7b03650dfe2d18a7883672acc54c81b315150cc616285ef06620dfa1a7c34f058a0d14713837f895e33321a7c2b9035303740b5873e82731acc33887690e1a145c6038b9100be2d3434886cd02721c6438b8adf0d52389c2bf81a9058a182405d859114ee4b841a789bb0e9e249441781b514b206cc527434f94da298c0d9c611174504e6348801f0d620dfc18a826b069e1c6c53c81b3152a285c5188a5f154643d409c41b3940a) (ReplayFast.packedGroup 6 0xa063a482810e991d7e25d929a8b1b2fe4423446d896a41e2193c2ef149905062d1879681b7258452940458eda1c5201bc75f0da23a0a00ec46d09c5006e1ea8a0680330bac16040139e720d343d9801b003a006400987510ea61d5c4778d73127a050477c8037114a075c3088701120230ac317862d078e1a4445d8b3711f215e439f84e90686036a009c34d0f66004c6dc86ff120230ac79c8327101e3f5401bc037127e006c00e8019008a19b472544ef8d360c8439544058ab61a643944327869a1ecc37f88ff171a0c9c01b893f0e961acc2c64327802636e41aa832700323be400d801d11ee0be41a687b30dfe24045f28c2b006e24fc79c8045110a213c7de866d114a22ec6768d0d21521844665815703aa404a193c34d1e72007400d801911160c9c1aa83b306b63be447b88f4864f007400c801b069a1ecc37f88ff171a00dc49f8045080a1d2a103c2b1055a054c12983268027081c79c834d0f66006400e801b127a050477c86ff11fe2e343a583b3002510163598940840f1acc00c801d003600dc49f80451281074e8f784d08093011c8b54037927a006c00e8019006e23bc009834d0f663ce400c801d00361c0447f8ae1171a241c58489011cb6028476588f50c2e272c43c804906aa0b9a024c6b50e9e13bc2c88cf8806f3ce41a687b3003a006c00c87530df623fc570820711f200dc44584051d96398201bc34d0f661d4c37d88ff171a41b41a687b30ea61bec47f8b8d1b8e074c00d801d0032081c47c834d0f663ce43a986fb11fe2b845c68907161224045cb8885109e00dc3a381850c3622ac57b81fb13de1e340248d910c321e1c168877b117a029c8208c9f0aa616ba57bc01d0036006472d80a115ed22ae1a687b31e721d4c37d89071612186c1aa81d310b2006c00e8019040e23e45dd8901172e213c01b906103f20d8432888f50dea186447b877b1df222ac0618e651f5213542ad804707b5074e00d801d0032081c47c834d0f663ce43a986fb11fe2e344838b09177624045f28885109e00dc6b78ef91986101417c8ca11d6a1d240c28ecd03f209d4328821b0dea074c455879d0ab6349a766c84b0f520d940fd8d909d6b0d343d987530df623fc5c6801b003a006410388f91ade10146508885006e396c05086bf0d821ea41b18af79ace23d2202c34d0f661d4c4808be51df2330c79c88ff171a20e45e4801d003600644428037111649541d9911b15ee10143a64d6f869a1ecc3a986fb11fe2e344838b090036007400c8885006e35bc57b874d18161b042c887a90b5a33e667c913e9adf3ce400e801b0032221401b835511ee40940fd836106c636443d44ca1869a35bc3d94207869a1ecc3a98ca1040d364663386bf0906195a650cf39069a1ecc81186fa840f007400c801b11ea131c1a687b31e721d4c37d890110722f245f28885109e396c05082071df2359c445925522460ecc88d88371dbe1e4c8008f71028e32826b3c36705cd27be37a878d0e8e2b92024c8ff15c207ec4838b090ca20b4416681810c32195c30d87bf1776359c07680ef13de2bb40248fa895ef0d3479687b293af1ef44eb85de8f1714fc25a878a91133ff42d18ecc869b24f400e801b00323ce457b9025069a3be417780d3111219cc45d88a51d6a44fc6c88fd69d6b24fc3079099115522261a68b4d1df10d3645d801b003a006444488f9069a1c6c73c84b51e720a9c75a88a508be22aa75ac01b003a19cc7f84ea583f603b48578d939a420b42444cf3915ee40943b5801d003600646c8913f115622ec4448d730a2e1c345e88673127e22943079098911322ec4558019003600746c8913f1e722bdc81280450b3240dc49f86711f790d3657b9025054e006c00e801911160d6c7528d91227e22ac57f80ed105a20cc5e488131ffa222438b8db924aa0abc05d834d1ae61d546c94ea58036007400c888b1d4a006c00e801911f22bdc812835b1e7224fc02581fb1cf20b3425a88f310592bde00e801b003224f41768af69b23144c6c84ea58036007400c8045014219c43344e61840e23d2645c4bd19153946273846b1b0938be233846b0c1138b656f80d912fd314e1db8f5f0d8a314a6d0c505033237126cec0c709a53326069804305d61182663cfb31d7931ee3a98b3d11b6241c2c88c2f961245620d7c6030c16059c0d749f78af225fc755873e8d6f10cc35b86868f771c0458990a8819b2f945cb84b520861ca4268825302a6116c65a878500ba1eec42d8c2f18f603344fb8c8b8c3a21e263dc00d216930be5cb84b509a221dc1e489f7019a02a443c867d209d27de5cb8f7525ee2bb24cfcd8509ce0f9c2c5441d883a434a4b6d0a30f0122c66eb8c2e86eb3af4206866f180a070c7f8434d8a2e3f42198c0670b150ae60828671169a29f43388b4d00be010c06982eb0e3e0dd44cf871b020a0a9c53f8c7b069a322c19880d9057222c42898c6b1efa0ddc4fb8313038e1994359896d1ab127de4108e2d0a1122c60118e3d1d7e071c45886b30cc61044047837b1d6a0c4a458c71f13ee22c263dc2a701ae0cc653f8a7b0e3e165c8da92851a1a245c1988a79119a144c663434d8ce20a9c5a6810501a60bac38f899f0e363ef48b2834c97bf354c508499f81a60bac38f8375020a19c45a68a7d133e010c02f8671169a49824cfcdab1222))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x25d401080b325ae4a4274cc57d19b6079c91d90850c853a0e35189df0eba19cc2f888eb1ce34b4c14482a491d71d8c66d8ccd0e7e12bc71346a191d61a82732c1b903bd1abe35792b499af19c4351863f0eba1fec5a690dd17221b144558bb8806f19c4351863f0c7a1d745c8810519ae0bc45dc820b1fe207a41df826704c23acc39f80370de539860f88bb89cb7045c08a81a1236d392e36d83a89bb70efc6634db990a620fa625c411226a312a6dac517168d034608b8119014e03425dccfe30cd23afc9098bb89ae714645be4d6f831a062c1734b459a7a2d1457d4d5b9ce20b3268dc7551561343e2078f6f224133e6047809106f1020646188c111222f946438081208532863aa85971ab531ee0b0806c81ab03540434c6d9f123c4a3e7c7cf21c130661759087011a065c1088b82977f48b40d84bb5896a410426890b3018e02fc8244b938d820d743a54b5b8a863f846e74b0594ae268c5354af78ede48d230cc6191df52b8e1c1914093df103428385b71377142c6d08506929343bc89e49418c7e18f40f383e700d924fe06c857b09c924f613481ea92173dbc6e248f98b2e2a6a47bcabb0b2e2aca045d00d12dd02261b58012810f021c0458089002523d619c836b074923be06481d7119e2e4c7cd482b8d8a20aa45ec51d0c0d213e6ed850e90571b0c00947e39eb241ac56a4201941628945448a9708be2aa20dac0d900d903ee1008a4d01f61f8c53d871b14c236ac9148a81105606d40f8884f23b61acc4e38e9914fd213e10088608fc729d43f18a850e3236ac07d8201109e2a047b0921e90ab218456d484f84021bfc52687e3150a1c645308dab040227544cc890711fe21ac5c68ae123b640647a18c0b17821af41f98a050092287a3f1c2010fc6327442a47e394ea1c7c29187e314f214f463c854314fa1c7428884e3078e080442788bd14fe18443498b050df922f63f18a791e9202ec28882010cda31ac45e8da10b72142c0098b1d1efa40b48b280d7016a28dc18983151ee122f63f18a790a223d2405d82010a1203845029137143d21561008d0d0e5a1ca453f8a750d22213c336863d078e1a6434d80fb0fc629e41008a4d13aa26644ab86ff120223fc4848b97171a2b8446284d114ee15841ef8a7d0a221fdc2c885a70b52142407088550e960d8456a8af102860c8c03685f1146d21563598747208e19923fbc8ff171a240443b90a487bf165c6f982811d4103ee3f18a79040229344cc89570fee298438c871b150a29ec25a8a7714ea03ec28886ff14fa240447f89090b2e150c5f28b8d118a373c39682811be61a6c75040fb8fc629e410086f50fee298438c8a850e3629ec26084c314ea213c45e80fb0a12164428583f3096a29344ea899912ae1bf446d8901120e23fc48586b30d761af46158be510d62e345708665203207c424487a91086215443d8eaf11de29fc1ef87290d2219ec78181cb0f590f7e2a1854d094e0f7a477d0a919da34340e8824f02ae0c9245ec9d5133219b437e8a1f14fe24043498c2b17ca1ca43168ccb0a9e00ca07dc7f714c21c6c53d87e314ea213c53c8201149a27544cc895718d6368428380e10dfa23fc5c68ae120321e6416881f10cca1acc8a788db01f6169c8b287a9036e3aba42fcce7143d20ae1008d1a8fef1f8c53c8201149a27544cc895713761c0448388ff10d62e345708db51346302c0da8ec7203237d42c880e1015e03d43d4850f07e629d450f81f3008e1dec1d884228fc7080452687f714f61c6c53087e310be13c65c68ae1134613c476347e3949a1fdc53d871b14c236ac3f18201245221e4540861114fe19b437f88ff171a2b846da86b318311fde25d87e3040229344ea899912ae168c3fb89251b5e258478682810d661aec3d488791dfa4a1430f8eb30ef60fcc0778d0e8fef080463647e384022eb23d9cbbf1d8d13fe2098c69004245a2100d0150e2e29ec53a82010f662a02100ca75140a293480a92eb0e32298427f8a371b561c5c53d88bb14f220ac76380e501c206d472e875713aa26644ab86470e02240447f8909172e2f2477e8b8d184a32e445e81b90ef61ddc3c187e30fee1fcc0d3820114ee326c06484b512920c5c63981dc840314444bf850901761644639874f1bea080245eca371e520ac405d897e917703b457f8d211ff913fe3a88a7525d6405438c8dab14c2281452686f9143e0bd4023888f150213fc3628b5b10d622f415f83451c4e1cdc88e82a5095e1bcc32e81c90e022b8c45d48bd8e3229845ad886b160601f4526888f15021b0c3628013008e072c715829910563b1c57f88bb01c229e40f285b914fe14243088511166e29da45dc6c30d8a004c38c8a611d8e2bfc0708a790b72143c1f991650cb6109481e849f15be1bca455c1c3041d13fe5268a1f0e3229844478a81140a011c37c82f509fe072c45581f1176a06d2455c047138e19ac53f83f30c221c04480890718562eec435862d1dea38aa27fc71705860afc1a281691c4e1ce439b84af1b161bbc1528091011a0a148a0866b0c1213fc2e348a583e2271a445d05716f23ff2442c8131ff9213e540884f0f6629ea427c6f90e2e1c6c54290051b56488459e47b38d6a1ecc5428b9914fa2cf448086b50c2e1d7c53c88f318f612d42888a768f67293438c8a61111e287a3cbc2d11321) (ReplayFast.packedGroup 6 0x3f407f8d3f0af225fc4fb90e302b134fe5858dd50a261d7401b82b70ce230c498383dd208e141c07f80e10dea1c5c2e18fe108e641ac1f583ab146e29fc4ab89d5140a287c53a8a8114fa075c0238d3f0f92396a835c09100d61aa4966504789fe3f4c0488499091a01ac35492869fc3375415b86710eba2c2c2898c31260e0f1c01b8a37140a29fc50f8a7523ae2a027eacd751555375638b8dd49e3f03ac4f14b0b856e19c401b871916161c5c78f8a790a263f141f98a4d150236ac37a885f90be2bec50f485f90622c2442f4fc58a0e142c984819921ee139a585c717056e19c401b875d16163c7c7bd8a3d1f330bbc614833f0582256626e89589ef70adc33880370a2635449874f1f8dea12ec5458a27141a295484c8ab496171c5c15b8671006e0a9c9878b0b1c9f294c25d8a5496171c5c15b86711616393c5448a251556282c0eb804703f624ec6bf4e4f89762a2c5138a0d1d4a2ad220cc2b70ce200dc38c91931c8a20b446b9089208e0d6c7d784189c8b464c43c4d1f944228946518a2c976300dc52c8b0b806e0adc3388ac3145607ec58582cd06b61c645364b0b806e0adc3388ac3161628aa401ca3314362944500845f149d0ade38b875d0e1a0adc28985171c7a1c3c38c880305d60bbc53d8a79149a298425d8d211409200e38b875d0e1a0adc28985171c7a1c3c38c803710060bb47228bb114da2aa452c8a111a3e2aca722ca3f147a28cc51a89ff1a3f12ec6904bb18c2200dc3ae870d056e144c38b85171c7a1c3c40182ed0e32347c50d8f1f1322294c5278a4b14aa075c02384bb1c8a3f5467d8cf11002226c5d888c907f6088c093835d16d22d0a68fcd1f1dba299c5358a691406391444d8d529a3f38f41ad8d1f14162a24512804703ae39144168bb1083139166158bc90c5e18b415883c70d2202ec2748cdf0b020a8c8684bb19002248c10f8bb10e9d347e1ad80291c7a347c50684bb244a3f841f98fbd208d347e1ad8d1f1f5e03b425d882d106620bc5588a8b144e26a44f28c2b17923094492804703ae2da465c81170e9e06845f548038eba1c3415b85170a2600dc38b8e3d1baa200c53f4dd594f212ec53d48038c2228dc53c887919e2200444d83f314ea328c540866903e2281450f80471f890ade3ae870d0e1e1c6438b8037056e145440182eb05de29dc66488a7149a12d48c98dab1ab646ec29f8f7a914f2acc5458a27141a29a454c8a55114e2ad2401c75d0e1a0adc28a870f0e321c5c01b8dd513e2200c5598ab11516289c50689511531200e01486f5096a27744d08a9b153a288c5328a8714124ba42cb8a77008e0bb47cc92051c8a1d3c49288cd1006208c5b4862f043e32e41e981f31d5e1e72722c6b30d6a2a7c332866303e20fcc166914b1061375672782ed1f32413c722920515362a742cb8611200e356c35986b503e23752722d04f1c8a27fc50889fd141e006c0eb86110a7e2362722d04906b641ac55d8a4325f623dc72f88f1111a2e344288e450e9d41ae842906b14823ecc83c8a38a10b28a4510861120f314fc907506b91de075c3c58a8ca09f2acc5458a27147e28344778a989c9f29fc3088a771c9e2ac45458a27147e25445064e4f9c9e28a45468a0f08be2902727c2f10592287c727853f07aa2364826c1d7146d27c651f84b514750ade15b8717027200dc82689ff141228444fe8a070c2227c2826c0370e2e04e415b82010eba1c3c38c9049209a0bb4827907920d6296283ccfaf01da20b44198879102618447fe8ab28403080451e506b9466286c22f8a50a09f2a3c5448a8b1c9e18442d18d1ea09b29d401b8a7f143e0adc38b8139206d412651a8a6514da4acc50e42b78e2e04e43ae870f0e3200dc15b50479416281c90d8a12856f0bac17782b6a07b023c04686c6a06f281451b845f14ed409640f82aca02b28848d68a24817302e40434fe18fd21fac6ad8925102607c46de8e8323653f5652d8a5714a6293c1ff859919e13ece3088a429c3f2ac45468e1f153503e607c80409f3328cc52c8a1b14ae3c7c527895114a13e5e53b84b514f53dee8c98dab0fd61bdc5d28835069e29d47bd8597262a3ad675a8ab49ef7464c3f489251b561d3c53b8f27a41e468a741c35b2371333655585a3156914962928ab2806f19cc3ae870d199a00dc33986a30c7e098431e875d1d061c3c0f4828900460e448d3873e999b00dc33986a30c7e098431e875d0a2e336c39f8e830e1e0e440f48ccd0046461201bc6a30ce61d7437986eb006e1b1438b863d0c7e32341e381cb1d061c349698b910a2e17dc09c873f062a2ea451b82ad103e209c67d8ba5238e3c9c26a40378d461d743398e130dd61bcc741870d0d8e4b4c28b85f7006d0a1614982850dd50a2696982890c7d266e046899a9eef1a8c77a43998dda0e643744f718d2628aa7b0c3e50c853d461a090de9e9f1cfc1c092c49e870a848bb4f398e72437c66d401b80362822677c57919dd3cde0fb82189df70c2c6dc85329df3214c4744ef5867e3b363b3873e9a4303b46858d211d8d368e1f98da29d6b2bec5134c61804631820d4c2bd0351368e3598ebc99af0cfc56f86db118e0b0201bccd70eba19cc351863f0e321cfc6d180372605335e3ae86730e1e1a8c31e87fb19ae35cc9698c810722321439f428985123a8613082a48167)) (q (ReplayFast.packedGroup 6 0x1062199114806f1d7401b82b70ce21c5c0ac80c10b9a2d7c0d480410a26145c8c98e3d00ae2b0c4da8a91145a284c5558a4503ae011c3f5887919f64894409880111920fec0938223043e2da41398b4280af1c5c060875d0b9a2d7c02085130a2e38f415b86710e3200dc8c981a902b2015c4ce895b151e28844ec8a89140e28e453182ab19f635dc80388c9103e100c76f8cb91a7a1a5475440578ce2464c1f0870b00ae2aa48d18d788e171e2453343e1947a3d9c6bc40578ce21fac67d8595102623249288ca31a3e015c50581d707c10106020871914ca06a401b8a9d056e4ba451d8671153e288c54389dd12be056450483e1808e183c43c8cfb1002235c464881f044641843178edf19720a741e98aee835303042e682ed0eba2d7c38b82b7006e1c2c19f8cd70e7e232c46383e11b0e43b40d445cd818201043ae85cd0f2a30c42898a768f2b0adc3388a810b9a01040ac82b70ce200dc53b8513260e0f1c53f9193143e41343178b7711911e268fa8d788b9b1c5c53d82b70ce22a0401b815914ea29e43ba889b14fe183c43c44198b4629ea1bcc5a3144d030602082b70ce203041bc8a9f0e162a021bcc0c106f21c2c52680c106f21c2c53a8719056e19c401b81590e2e10642e6470b8eba00dc7cc45cda32617340fd91930e160ffc533835b1ab51c2e8c989f119cd173651385cd1449106615b8671006e0de48c987190a263dec7e28dab07e6217a1bcc7190082056401b8a9d14a236a430792051ab503060208159056e19c401b80c114b62a7c987841881832ec402081590c1e0de45438a2314124ba46d480c086f32ec430781590e2e0adc3388037261e0de45278a5514a617361ff85a319e1146684c8a3c86f30adc3388037261e056420c40c1808e1e22020c159056e19c401b804101821c648c98e450fd620b446b8ba521121eac1bc91a30e150de6263880306b62bec5108a1903df3c8c4fe40c1856e0de42638717006e1d74177833f19ae1cfc16082bf1852231c1f081eb003e25d2020c379098e1c5c01b82ed12b20f8402080c1067e479415f922d01bb499c06e40c18082256415b8671006e464c1bc875d05da131c0ac871713ee07c416f8d6f06aa0e0c47687d50e7e4bec34887eb19fa387c5d287b080831c5c263837912b20f8415b8037132e0cfc0f78ba908921c643ae82ed1e8608e4338919316be056438f86f90a3244a44fb81f1007a0b7c17181c922be0d5407085010a06010400987d507561e5497d86b324be401c1e3887919f61bdc67e88671246232435c874b00ae18bc2e6875b235606e412880c1125d27de3d5919310f2235c3c749f19c8a235a3d5cac30f562a424cbc75d056e0de4176899712b22d7c26386710e7e27c40b58519225203724f8c37905da1d741d18355056e265c39f853d12b2056438b8671006e47943ead193098e1f548c98f270555265e39b8e4a92b30de417682b70eba256456f87370db638524acc75d06f22d7c17688c70a2a1c5c15b86710e7e2ea425789591e863e1447b836f1e9e171a47bc2e105be23dc4cb4959872e0e0c0d591e705c20b7c081829311ef007c10848c78bf63ce2453c57d17511f5680388f70fd6472c5d2859b0f63131c1ea801b1516397c51c4415854247ea1bcca750e2e29ec26384150f620f5438c8159056e19c401b875d114e231c1758c311a9e44a428a81cb1fae070c5a48b8301fe0de48c987d511b218bc39b853f11a20e145078a290b2a24ee24f8f08918f1d743d883d50e320adc3388a1f149a2a045308d331409229e3d882b70ce22a0453c860f0b4648023d8c03714fd105601b841514fd1eae5228a2d08be284a20aca1f02b2131c81b4159882a12d43d582b70e2e056433880370eba1c6445344158e2e056401b86d914ee10540e592e905de0cfc15f441582b20adc338871712761eac6d48a51118e1b2437a8415008e087c3ff8b391af91eae38b81591f2e1c5c0ac875d0272105415b86c9118e19c449d80370db22d7c1768515225206a44f8802903ae25644ee8a99153613043d5871702b22a644d089dd056e1b2401b86d903ae19c449d88c70dea30ac5e48d3d0c5e0ab415883d304a6031438c8a650dea1e7475781f50f611eae02387c91002219c10f90f303e21eac72d4959896a254455848f991f22a6249dcab5096a2a7a463ca8b096a2a1a36ccab3096a2a72364ca27096a288a20aca09096a28321f0c06b00ce161c90441a9a3ca335c0d48c2282b300dc3ae8b0b02b22d7c1f091e5067e25621f0c71702b22c2c013875d16be144c71e82ed0e320adc3388037082a2aa45448a251556282c51e80470d6a075c1f0836f05be07c449d91c887c3056458582ed004e1d7415b867107c21b245d486d9241213a439f806d0db6231a36cccdf11da3d42364c6a90b021cfc2748eab003e469220ac4bb097a12fc5598a8b144e259c51f8a0d135227945348ab503ae3e7a1f0cb0b02b2009c3ae82ed1336004c38b8b5f0a2616fc71e87190dea0adc3388037078e136c79a86c90e7e0c541a18ba9036211241f08467082a127435986d3074e0d543a78925124623344348d2f18c620e402b9251235e18bc8d58251060a0c0c0dd86d909762a2c3c08ab48db32a944d284c11d151b2636c86a90d923f4c24e41598eba2c2c15b86711baa144c618930707ba) (ReplayFast.packedGroup 6 0xd9c62782df03220c4c14581c704b6305a0c8cf1f0322364278fc0b70322008278dc511081e141a6f6cc670d7e40c26b8cda505bd2f9e40581a696fb1bec5f38cc296cb1afc5b24995864637b4657495d8c4e3fba022c2ed00891e9e530899512ba19c43d38a65169a1dac51a8b7d143a29b450188ef14c52f863b58d72932b29844ca851514ce1da44ae81050ce21e9c7918a64932b280c531803714e629ac3aa899486eb0dd46b8499594c22f8448b87a714ca25743388b4d146a032401b8a73223e1a444ca8893112e2c0c4148f1b14da3e6c50e4f1b92ba19c45a68a350f4e299478f863e932b1e9c532899509b23c6c1e3863d14d92f863d38a6512ba19c45a68a3501922654448882309b23c6c1e38a6d1e3e19023d3ca61006e1e9a5e8c51717c11e9e4ae90370cde29cc5018fe1146a1dac2168bd117a6292c5318bb9143a145c5339253008e07c4535903b05a2031441988c50f4e1d542cc8ee0a06f3f8451a8a73132a257453686710ed61c3450e851714d61a4c4078b031232276a7f0cfe105de29827f0c0d312b93f5e17580d29f3f0bac16f8b49032e43927a7c197020526564ae8f4f14ca2654793c517207d26567a78a6512ba29ac01b804314e615642ab8f9f132a144c3d3499592ba19c4793870c8f4f00dc539895d0ce2280c5318a1d008e28d4525925314d6299c2cc875512ba254c4e889951fae2ee40f887a7127240ec1f983f709de02f486c8fbc9faf287451a895313a2265453691ab0d261844895898700c232d40f98b229f3f25743388f7f14c13e660e181e89e9f131c7a785c9006e4b226a6cd4d11a53d3e4ae8a6b020a3d3a7c2c0e7017e3dee26a809502293d3e4ae867114d63d3c5338be314c13d4606f80ff1ef93d3e530876d1e471fec51a8a03019212cc27684c7149603b4531895d143a4124730c0471cc240ea4aec95d14c126fe01a89be9a3b14545a3495d94de257468e804b14d2299401b8a730a9212d450189df0c2e3c8a78fc1cb119d34764ae8f1f1a393cd628b8b478ce62d1a68ec95d0ce629bc50e8a4b14c21dac5e98d1c9e4f1dac5304f1f885a29825b8c3dd09cd26fe1ff84bb10ce226c27c8b7101d645aa4aeca6f137e25745258a1d1a3b299c5018ea514c525764df8a6714da00dc5398a6f12ba183c4a989d1132a29840138a6b143a280c53187550b32011c1ff896d18ee3d8c36088c90f8e21947d68cbb16c224946a58c4917f21e925b0caf51a5e13d427d8b73015e3c7a4dfc95d0a2626fc2b38a60937f25742898a6d14de183c52589bf0ea229846149307143a280c51a91ab078e07ec085862e937f28745258b6114d225742898a6f14da07ec4df85910b2e44845968a6b07e603845b988d711be218c41a8a3505a63f046d549bf94de292c0fd895d0a2629b468e80e10a160fcc5b988d71612218c4938a351aa226fa68eca6f12ba292c0fd8a630a2629843b58c29140646ac023806096c325742898a6d006e29cc537860f23ea1a4c5b0907b078e18ac68888c9171a0fcc94e850714d616443aa8dc696c31a4c307853d0ad229ac3aa89db1ab2245c2c88d2f16c244824aeca6f009629a45368a65140625747938d1d14c13c9e53784b50c1e3c9c7914d1d9f86299c68e8a629e4723c451a495d94d625743aa8f2292bb29ac29f859714de12d4307895313a2265401b87e914e6230c6c088f112b934762d18d1d1e4f1524791c03714e52d2e3398b4a973707447228b9a9db723445d28d0096271bec58989aa9d9315740638c9e9a4b1bfc4808be50ab6349485e4af39e321ccc5794eab8b3e202c2ef4e8f8b3e42b2066cb97019a4102725c0c30561391637a8e8e9c3f05fc0c292389c2b06ac3044dd581f236a609680b898c71644283429f8aee43bc2f485eb053d105e20b84d093e34c6c26946b7805627c21f0c3e1148905062768c62827b185c0a041378df20eca06bc6170d6d021e06b8086826704cc043412d825a021a07ec137010d037e07e8086816b02d404340a5814a021a010c0210279007e00f80de9b23007c09e4101803e0402081c01f020535f65188805152935de5048a0d2086285a69fca270a92288a68fca17146244dc54a4cf598f229ea663c4b50a8e0f446b54ca199ea2a8a02bc057153d325e2a48c9098c746cc95784f7194603b450341c983ca072261fc6050e121822611d181153d04d609a8086976312cc76d86fe961712cc6084aef8dea1ca4264862a821323fc0848b8d05012bae2a18ca090c7183c4314ae983f6200441688d71246086c80c90611b222d0a4fbc12315e527c6297852d028e0ebc5754997868e0b024c3c1d719fd25d6011840d198d14164c38504921745541b7866912160b748254505a2ca14146d9495b83362c724acc53f07aa325a476c693232623ec4b689251246276451c88cd18c62f945f98ae92151217e6e389cb0b220fcc89048039056199a3ead2c314ad1ec66ac8a7e8f2b0ea41d0818d11d91e265208abb1a5a2a323aec40d0cc50d260b48267057a0d22109c29104251c2e514845f157517361ad8c3e87e3285c55183f11529100e3388b9087e32924518845f158d0ade5068a07165e28420d4ca77140a28dc8b38a7a82b3283455a8a99151628fc52a83f1144d030643c8cfb11ae22343c6921113fa397c513405794262ad455e8ec91489))) (q (q (ReplayFast.packedGroup 6 0x3de38f80ff01ee1d543a990ad1dae43a207bc5af01fe0b8489d81a1081a16bc07f8f711b660294825871f21d22cf447f8b8d0e9a164445b871b01fa32fc05c8597017603dc85648b78e3e43a40d085af01fe0b9c7b8904b167a23fc5c6874d0b2207c48da8bbd1fde40c440281d71dba3e5494a45af834245548da40f781fe14240b884ed05921c7c2e48ed70a223fbc874904d0dfe44dc48088ff01ee2e5c5c687c32082302c3a688b70b5d06860d091b497670b74335448f8b6e16e400941a18f62338c825871f091e038407f80df1fde1d743358c510ce23dc40f882db05ba004c874804708e61c0448388ff12122eec5c68c250442045408b8299033e05341d3839f0ea21dbc18a90ad195e068422e85cf171f0a04851448f8f621a4438f850f0a162ecc8568c6d06aa411c24785bb197e2e3c87486710ed61ba25c7cb8f167931b634887b10a1e142c5d990ad0b221c7c628911d197e3cb4009875502e2412c38f82e11ee23fbc17690e9167a241c47f8909183e236c4358b8d118a360472a828118d93cb634887b10a1e142c5d990ad0e3e314488e8cbf0a86164482584730eaa0b847b882ed21d23fbc59e804711fe242460f8b8d184a23146c0828122f231b677790a2976716e42db85ed24de004a3d8c82b0f6241ac07f8bb3215a16e4287871f18da43a43a9882b0f6241ac07f86b30cc20b9c1aa8f2c976746d438f8c6d21d220ac3d8906b01fe1acc8af866117662e6465f4c6d90561ec483580ff1fae40c476b90ad21ea44f23d8cc6d223e3f5c81886710e3e1acc85690890eaa43d43d38f7f0f62150c87e4c6da23e46d4793869318d9447e38f84ed10561acc82590e90d26447a89fc76b236944f63d3837322760b82704c7531c1144ee17691b4a25303f4189511f8d3627b44d88753059241ac0b886470dfe241c47f8bbb171a1d2c3a485250b561c6c536835d1fde3dc403f8b43008e451288ec5bd0b76004a88ac6eb1c261b1a885cbd320d544063498ac2a1eb0a9c2e48f739f7242b26decfaf1a6f34dc62248898e3e2e8c83580ed0ce2023c44480231b7a10440f8866305a21acc417892511f5222604687550e3e2e8c0768671041e1c6c3328cbf0d662222636c6711efe1b667f7846d215a413438f8ba3209619c45a686d9231640c434d896f13620324655888d112e2e5c5c6882911820abc391831b0f4e1c6c1ef8cbe8db342b436c84c58eaa42d2236c46d0ce231b2236c71f23263fbc262904d009632fc36c846d206233ce0648cfb111a4102236c4c500961b6438f8fef1586464c7e1906b20960ffc7b9846d174513167f78ac323261c7c0138ba31ee213147e1906b2132412a262c71f1ee2009c5d18fef158613148358ea5209513160fd8517260e0f746bf80e119e511b6826871f009632fc2a486d91fde2b0c8c982ed2096468c2368aa91f8640c47b880c92022011c26987a7112e313c3e884c4a197011c4f850b580963324732c71b00b61e9a6fec2a321dd216685a871f0d2231b4874904b095e127c3b7869913da25bc3758f7105320a8c03687010286241c953886b10b239946fe90bd808e3fba732c9ed12de050c95387f120961c044838bbb1fde3dc434d90f5008e38ac53682212196399282fc76f1056417c85e50f5a0d61c7c87a875305f212cc34c869b13da25bc37f8ec91202404c5f2904321fb1c6c65f50f58ea612cc0648c9f0e4e3fda636d0b517a23fbc825904d020a40c4064906b0e3e3dc402390cb0f4e1c6c65f85250a9231b464880e1174643b61768c4ea19741ac25986990d3627b44b789b10636326c13d881f10461c842ae8af118223d645c050b58ede1c7c34890c12196103c85e8f950a0642d438690e8a16b1a443b790cb081e42f40d590c120963e54281860b095e3d443038753216a43bc37f82a311fe1bac47a8b8d0d664a927cac71f0356412c20684ed0b92142476b851121d23fbc7ca9155033a36cc86fc0fd21b34a7c38e4f958e3e2e8c82681710d3627b44b789b10ea61bfc48088ff183e2e5c8538b8d15c21c6c53692a506b62e044d184871bea0c7c7ca50cb8e3e1a4486090b721d2143c283904b0a2242d407f8ce110561d7406f50c18ede16dc2dc90bca16b3fbc38f90b5174542f6415801305421baa85ac0e10ea61bfc48088ff214e2b8438d8ec714d93d46206840f1ea1429e8268b970d3627b44b789b10e3e32fc36c854925ee2ed2203c753211242b437f88ff1212307c5c688c5255a360477090a70f7a101a856c6931575429e84487530dfe117448488c5255a23fc5c687490ab21aec203c7530dfe23fc5c682810e9a242446287bf120e2eec851880b06c606042f084fb1b62106c349896f0d364a9c57887f9102e101c7b850a38d361a4c683508f8ede12b492d85b3090a10ec847508989da42227fdc76f1ff61214847c06d185a2bda844c6932319421634991fea0f316b4860506b8d262aa2826c6931539412e3498a8ea0931dac743504786da0dbc009503792da2aa2818c693148512ae1b6836f00260d9c3b58e870ace40c481b88cb2042470c6a783810956137426f91df08e140de0f58d871692040c289804b0e3940c63b580d300d60cec15191c30ee607845df9087004e2dea7f7c69314213f863b7912707460e840d68f23854601b25c7cb8f17813c7e1948be905d2) (ReplayFast.packedGroup 6 0x2e8c07986b300ca43a456d84298e361e9a07bc71f00b22e8c079882b02e21acc03290e90ce21a6465f91b5169a1dac8188fef01ee245c49287490e9625842d3836120d6428c5e98cc3209903de38f806521d21dac338805917462bd407b8f2717a642b46a9906a81ef208c448871f00ca43a43388b4d2062016482686d90192152425a88cf0c52135a079c71f00ca43a489f871f00ca43a433886910dd2127c07b87a708521c7c856875500ca43a40798fef215a1c7c87e871f00ca43a43388059174633dc461889115ea397c6a9910b209910a638f806521d203dc3d38f27020a413438d9031197e12d47f780c92082223444b8cfb1052233c312846d236903de38f805917460d6c07b90ad1fde1c7c03290e9020a40c418d8f27209a19c402c8ba315f209de5c8906a81ef1c7c03290e90eaa43d4079c2b9206101968da8065215a1c7c07987530d6601645d186ff0ea61c7c47f8277171a32fc56d87c280cb1c7c02c8ba300ca03dc0798b3d03561dbc3a986b302e21a64348871f120223fc5cb8be5171a2b6c3a48b210f6216441b084070c121bcc29e82a30e5a43bc616904d197e41042d381532145101e0d5876f0daa12bc47a40f380ca1a4407990ad0ede1ba4349885881e71c7c2038cbf0eb2172437f88ff171a1c6c07944078eb21c7c02c8ba30dfe09de2cb85430eb223fc4848c1f171a23146c087bd085103de032869120be03dc8358407209503de07b801300ca31aa07bc82b0d22019482f90ad0e3e03dc65f908505421bb424f8d4519ed03de348806520be1c6c07b40f38e3e01645d187b106b6421485686ff120223fc5f280f281ef1c7c02c8ba30f620d6c84290ad167a240447f8be5171a03ce5708fff0e8d019638f805917463dc43808907177623fc5c6806504ee1d4c60f86990d2603cc0b880f721461aec38d92a481ef1d4c38d87b106b6212a079c0f70b221c7c02c8ba31ee203cc3808907177623fc5c6806504ee1d4c348802512022f9434c882b002611cc45b8493214642b47ae87c281ef1c7c02c8ba30e0223fc5c680650ea6268c3e14065888a03cc032801302e21c7c65f8f7120961c0447f8b8d120e21ac48088770d321d4c14088db08c603dc85144638a9e32bc0a486790a6111160798065002605c438f8cbf1ee2412c3808909184a23fc5c68907177601645d186990ea6169c13b90a30a9e32bc0a781530b5d09de1b082771641019638f8cbf00ca42b42cb8065215a1c7c842870108e623fc5c68c1f00b22e8c6c084298d3237cc5c7406588e61c7c65f904b0e0223fc5c6890110ee01645d186990ede1d4c03282810e9a0d8c851854f195e0524298852f085212ec83b906a80cb1d4c256808f0e3e32fc02c85910b4641ac39e9077088a118c30185111fde413485384b507aa0192249c4ad211e124c7fd48b78e3e01645d186911b5e16a46f9906b197e42b4207908e84ef412c0fb8277116d03ce38f805917461a6413780f306aa0da43a98b3d11fe307c5c68ae118161ec480c90a310970c7c5c047478ea6302c3a686990b3e428c7ae87b081e71c7c02c8ba30ea62cf447f8b8d15c2406438f8b3d12022f9460f875304de1a6407990ad0e8e428c6c08f5d0b2e32fc3e1c71b0f631a4c53647478ea60d962ce86bb11b503ce079906b167a2424612890117921d4c150826f011a412c7b880590d321a443b7926f095e0d948518143132a01b4818833b074a067c2fa86010bfe3fbc87c804709ca0464063904c86cb1c7c59e88ff171a1d4c8258f7100b2302c1b287470b4e32fc38d8693254903ce38f8b3d11fe2e343a982a104de412c7b8805917461a6434884071b5e49bc25780f3214616ac1b2cb3d11fe2e34483886b0ea6236c07bce551fdd03ce203876f167a2424612890117921d4c0a1899500da40c419d83a5033e3fbc0768faa80b31a4438f904b0f6203dc83591b51ea243a43a98b3d080e016447f81710b5a2e343df874d20f2060425d84fb197e0fcc8478c5100250166636904b01ee3dc483582c90d321d4c59e88ff12122e343df8c2500b240c479d80f31f2a428a079c6f907f616ac60580f307660d943e1884a9e772cf44848c2511fe2e34483886b0ea61a6402381a121460fec02a842483430c8c0628caf02a231ca02cd04b01ee46d47b88b3d12123094483886b177623fc835875318da1a6417481a1214601647f780472112072c7158bb7007a2d0a31bc3550c6e3ff2636c71f209646d47b88f5121d21d4c6368b3d120e23fc4848bbb171a309479d81cb1f2a40c41748fef2113011c15f82c3062a02ec657906582a204627cac323195e05440aa85ae9ea346d4796c6711efd31b603b80710d322cf448388ff17762e3479d802d04a232d42448b2104ea09f445bd0bd044116be6398fee83432e341fd8055217a109207bc1a10b5e03dc07f82e71ee2197c17083f30f62412c89d80ff05ce07c4348871f21d22cf44838bbb10d63fbc023822120ca109207bc0f70b5e068420783f320961c7c6d3801305ce09bc0708f510ce23fbc8748f71008e1d4c59e9137120e23fc484886b171a3094212811717f2115c02a88b681ef16bc0d0840f07e6412c38f80f71b4e004c173826f01c23d443388fef21d23dc40238753167a44dc48388ff121221ac5c68c25084a302c3a6811708ae060c45bc14d2145)) (q (ReplayFast.packedGroup 6 0x1c6c3d3853d0e3e3fc4593801f0396070c0948d6f1a263dfc0c991e10696491c0b7825c825304342918d4906b6016c3aa91f71c1e474c50789e912d615742ad82ad103e2b8417f82cf060a0c0c0728129044e3e02357c5150a261aba382c31500311abe2a9871f25f202747968a76883f011c5db43478586079c20f82c0814b02941a2ccdf068a2eba052c0a50efa03641a39070814b029405d8a050d5e138c32181cb05760af450f87050e7e2a0c3a880fb14ea1c1e89b8c0110091abe0528a0501b202ec38c8a611332255c4ea83c707ce0f9426f8e2700da29d404387170e7e079c35782bf036e29ec3a8870715061c0c48388ff143e21ac5c680471e1244dc211805501c20fcc2858a7907ee415c07387dc814b26644ab84e509d20f1c1f383e51c4e29d4160873f058a1c243a881cb03ca18e45418a1f014a1c0c48388ff140a2eec4358b8d008e3c244028e2b084607c413983f30cd22a04786921f1e8207d43ed4baf99be079c1628cdf03ce160c3be84e10c852e8e5d782b49743150c5fd409f80d61ab404f4b8fa19e358c9484b678a2a42dc28585b916bf43dc1ca83eb09cd2be62a7879c88cf01b4877860308ce138a56ec395082526fe25d90948a3328cc51c89ff0a3228624cac1ab002525b6909864091db183c1ea8fd8916f1ddc7e548898192284a438cbb910e20244046820920a633a41df8ee890e33b445dc48598a922ed2425c3d50d2645c45d089aa901b28340648a988f8714547f446298eaa245c4928df30f3516962a184bb16b61a0c77b44a78b1a009c7bf85670ce2144c8c98537094e28a45168a210b4a289229bd1931586468c54790371575129e2c68f7f0ce2159c289876b05da009c4cd82ed094e284c55e8a911556465402387550a6e213444d89230e9a0d545c18bef11ee08440e180e11c3641548838ab48a6f0bb438f8a45241a075c407836711a60b7c3c88c56894f464c17680f30c52129c553875520a228f402d880f0f4e23241b38b390a6d129e35a83ff1ea625b46a383d30796283c46b88dd008e238c4098ebb0d0e1dd423a843715ba129a314c6b5151a2a243aa88fb11da2134491458d81e629645268a4f1402163428b8a1b008e3c9c52d86b50c52294c2368a33260e075c40783c71192234c6b488e10f2220a40fc848b044624d41208e0b053a1ec640688168c533c9c52d86b50c523d4c46e83c71026434c3ba8a548b1b1dac500894f139a295c3d88671179a2f4c50d8a4f1466294c3ea804703ae203c46488d111a62e3461288c50f22087c11182730eaa22c46248ee10b191ec650d8a5b14ae1ec43aa87c28f63295c52d8a4f0eaa1ec23efcc2b101d1f0e49188d710be4adc52947b194ae18444c889cd18562f943a3862b19961ca452987d50796156401884bf24151cf6023873c8e8f30ac5f2862b0e520f1c988473d91ae26fa314c6b51a8e293a2d2c6b512d912ae25d85a501d613da066c5490199117e2ac8cae888b16e46a141a180d212bc2358d8a81e746d4032c44500b2464c38f81a121d20194079845f2062412c25585130a2e41ac85683ff21ea1e9c3148ba305da0d9c17082df01c207c476c84fa8c531114825871f034243a407984ab0a2641ac7f78ea51ee112ae825845f20621c7c0d090e901e61dac2228059232630cc34c869116be3dc45d181fb095641ac5e98fef260e011c01283dd197e03841688061105a075c5e488790c3226c44f68def09863e3a255c71f034243a43b58b5f17463dc482584451d4a3fba22fd04b08be227c584871f034243a4079844508da41ac1ff82ef00b2464c34886551ee207c40fd8ba309562e0a22fcfef088a1c7c0d090e901e611b483583ff00ca117c7188ba288db144c6a8445f8e3e068487482ef01e601943b584450d2230c425582e10a260384792906a81e7111438f81a121d201640258cbf209a019407991930d6a12d475b40658e3e0684874805900ca41340258cbf0b2e168c25a90ad20d611b47e1904b20623dc422f8fee80cb1c7c0d090e90c52019485646d983ae218c57446298e3e0684874876b00b21a442cb8599197e41ac5e98513004a16be6a8930683431a4c07981a1215a412c34d89ed0df623fc5c68907161224044718be5088a01648c98c330d322d948d1878f1396371c8368b9904fa0fe45b387df1eba47e20d0c1a12095124e34d8dc720da2d9c4e541a180b203cc37e89071612464c22288ff171a37b4739886b177624047b88fef0ede172437c8c330d321a44023867503420a6415182a11c5608840dc81f909261ba435988db0e961e0432781852146013497e92df0f5d124e128849f095e12b4784806d002618a40a181711a0d06867f780f30dfa241c584805923261c7c22288ff171a37b44848c250ede1a6434886f30dd6445425786b304de0a5446d874b0f1a06145d190a3034240c41748fe088c7153c6fc444580b24402079c71f01e61d4c874427b89762b3a13bcbff106103de0eb82ad104a207c5848ae10f1a1d0c57d40f380ca1d5485640658d2611b202cc71f00ca43a433880590e421c8c3aa90ad1e4e041482690311fde09ec13b40599fde1c7c02c806521d219c48da8b4d206203dc49288231ee203cc82688710db103ce38f806521d23c9c856805901e620ac3388b4d0ed63dcc5e988890f4d03de07b871f00b2) (ReplayFast.packedGroup 6 0x26e40168b07113927de26689b908e63adc0168b0717ca0c6c1de872d08ba09445ba8ab70a9e227675489f68f2711cc75b802d099a2f943a983bd16ea34fc26383b3130a1e4c50643b39d6e2f943a983bd04a20c6c396845d005a13345838bc91bde2cf4459889d076626247544d3f9d6e2f943a983bd04a20c6c396845d005a2c1c5e4871f1aee3fdc6f78b3d13422a64754889c96eb36a407946c9895a023c3b785c91d6e072c2668be506360be43648753077a1cb4348853d1c261ba4151849b092a12640798af71c8a191403683e316ea34fc29d85e5016e143a69fceb717ca1d4c1de825106361cb422e802d160e2f2438f8d771a7e3fdc37f81371bde446c45946c9899a2f2418d8a150d92326c55046c9899a3adc0e58a2f03ae2b1472285b30b6e3dbc3644e45895a1dbc7228e130c8a0a8c1f390ef15ee01b275bcbc9167d3916353880921de2bda6edc527116533565f283bd099a20e443c83b30cfe46c23ebcbe506361cb42a783bd08ba2c1c41c87d70c4a21e23c9cb0717ca0c6c1de872d0a9e1e4c953400997ca0ef4263869b063633b4396845d0b922c1c5e48b6f167e39d445992a71dfa1fc43c980090072261472281dc8f271174583883906361e4c3eb88788f27187c34d8792991f183c55446c98d922ada56bc9b912ee2b5a62ac6e90dd6199433184ad1ebe1044011820e98472f245138b01926a2aca4fbc4cd12ee26e45838839236220dc114811f13ed1b2655686c91591256e55b875915611e4e41c8efd0cfe1e4a3ebc5271d5e06ec94947939d160c22364c4bb11e5189612891490c49176e7b7895a899b13342ed86c90f263cd453f47938d922f2449a8a1e8d93176c2668f270a2e2c1c41c8bc906360a9c0138b3f055e02ec7e886c9126a3cd45598efd1362263c6db8bc9055e02a40a38b6f17ca3e3c38ac54d0d321cc2364cbc906360abc59f8b6f160e20e45f28a1b13fa26245168a271b6e0d6c05e86192362090c0dd8e8b15da15343f687310d3a07722edcbc906364a3c2ed8abb16020ab22edd28f14fa1dac4b589ad099a20e45e4831b0ce610b45e98a57151a283c5538db706b603b48d88aff167e32e421881bb106630944098ffd0a5228a43bd80470fae4ae408b45cd94f610b452a44cd97922f9418d85cd099a176c2a987550f2513362e684cd17ca0c6c70786c90c42323a364cbe506360ef4348804b17922a74337863f03960ab22e6c5cd099a012c153876d0d921c5454e866f0ff62f8c4384715979238fa364c5cd0eda13340258b0717922e5c61586c9184619c438a851518aa250c4c2801b140e282c2598d0113fa42cc26a88790aba35740618f9298ab2f2418d8c9a98471734266804b17921b243b690bb0636308a364c31b05da2cfc1578e3f039603246ed8a108b9b29dc5e4831b18a913365f2831b0e3e133467a8a7b14ee1b2439844cd97ca0c6c38f84cd25f2173439887931c1e1b2634986c8899b13345e4831b1d6e0bb459f81cb1c7e33546edc66f0c822c9c0118dda9c7f0c6c1578b3f054e24d471f92e89d6f13343b68e8699ab335454e44cd97920c6c2668a99193628322e6c71f25f23ada266c4cd0d9229dc54e8a9f0ce610b452885cd15362f8c09c88f28d930c6c25a85490d9233565e48c2399362842364cbe506361cc43488b970ce6346431e44cd97ca0c6c38f84cd18461a4c39844cd8636183c43c8cd5153213343644eb79a361e4a266cbc91856075c26682b299ab2f2418d82a7096a4ba41564b0793aa3adc4ee8b0713ea025c04c8bc90ed62cfc4e281d713da19cc2168bd3139a27844e080ed19aa3eba583cbc900a201340388073009e01bc5838d07126a2712583c753000e2f9418d87530e5a14f41de8691160d2db61ff86b51d752c1e75b89dd13b2025c039807100de0144026804f17920c6c59f82af160e072c05d83c71e063d244e989e10dfa0ffc5b64eb797923adc06489c09d6f0c6c15746258c4a3fd2722c31b086232e41538d231f221f84722870100ea00ec4848c25034e045a722c6f90e3e172494a4e0b87623cca6fcc54f195d36be66a82d09b5319b408946238dfe24045f281d70e523914311477d8e7e41cc06c877c9adf185467d414f829e054c08c44938d32124a20cc26702d201b216aca7908320b526b4cd490e9114962928a1114b241145544d4986fe29ea6a2d0db1b51350e18d842899ef46a415c4ce98a362dea636c2ef01a5315e01b91a898671e9c18d8902985b33240254c05979e017c6bd82f08b5f144c6bd85ae96bf144c890850b03322d7a431c86311ad2ffe2578bfe980306ac47a4bff8aee362a5fdc0eb01ce2b5a443c3a10752063444381b09243248471a4bb58f7e3ff25d7cfed1ff925d66158b9725e618ba3eec8c911a22c0c5c688c51232312477089f28fb7145c7e047898cde25d2382c66f0c791abe05d87048697411c873801282531454289810d013a19c4021871b0f4e416409486650eba0d2c357820b153628a45208ff106363f3c8c5434b821a0274338866518d6010c38d87a720b2016c3a887551c1e474c6298a0f145222ac4778c05231504a62898515021a0274415817100861c6c3d3834b231618443ed812925d2016c2a991f70f1228a23edc5130a2a043404e86710d5e3dfc53e434b821a027433886c5223a320c41581710086)))) (q (q (q (ReplayFast.packedGroup 6 0x166401d803f09f5044e323803d007600fc08989b90c9626c43078b7311ae237461588130c4a268427e89a90506434c4d6859909f513f601f803d0c9626c45b988dd102600ec25d85a309f9192e08986731371189627690388bc73f1c4c441138c8e1be4089821d935212ec01e803b007e185c778412989ea2a9204dc037156d026656d87d50e91025e8b08ca117b21d2a040cd690e36476a03ec641077e2c9a039c55b1cad002e00589c480e3240447f8be5171a1cac6528b2080df1a8c5d48cee80a315dc772404f868a13a41f38e27058901360048c02801701bc038804f00e60134028807d13a61ad400589f5010227e459e88ff171a2c841aa89c100de01c40278073009a014403e89d30136025c00589f5010227e459e8907177608840fd89cd03e2242461280991eda045a040c9d5009e01cc0288071009a01bc04089c900fa274c38c89d1111e273404b809923ca0ba404a80bb03963cfc3ff8807167230943c781f105c6038408789c0812b0cfc8e040818136025c0408901120e23fc4848bbb0f7e30944628221001627d404a89e90eae1c5c4f28597255902560378071009e01cc026805100fa274c38b89e5012a27844e08625017603244bf89dc812b12ec6f5864b10f10206005870113e9002e3c989d500fa026400589c913b2020435c9251078e16bc4e089dd009603244f28c73012a4102040c06f00e2013c039804d00a2275400589c910ce21bc004879113a202044e682ed085a0d9c16f8d0703e20872040c06f00e2013c039804d00a201f44e9809b012e492a005c9d513be01bc038804f00e60134028807d13a6341c307800b139a07ec4ea876b13b21b240408c28801727543b5871f00de01c40278073009a014403e89d30ff610b42b38d0713b2183c38a8367010227848f486c907fe21940f887bf169237ac07089e509f61644005408185de1c7c7e1846d025227a44ee804b0eaa178c4f284b501011c560378071009e01cc026805100fa274c2168d070c1e27641778b8317de07c4364846d19d11b264f091e907fe2eac43243ed919600645c18bef0386084460c92a905160c4c38d815d00410ece175907e80fb0ecc03e89f48767013c028806f00e201cc02683b31a0e0fb40e58f3f100230ac8548792876701f44fa803700be27e44e486c900fa27d41f681cb00be272401b89f90e2a20dc02f89c9006e27e438a866f13b2026c04b8099043207c45dc87ef0766144c46189dd13821f2c7df4837806e27e440388c507661fbe6bd89d480fb0fb40e5807c8faf30342c7d28303d10fb61f689c90fae27e43f7858f13d91fbe0eb880f16d63cfa2c7c66d0c82163c4fa87d713f21fbc4838b3c8fdf0f1c43586b88faf0fb44e4858f13ea013c039805100e2013403785651a0e075c03ec07d1e7d163e2c78793806e27e22c7c3ed1392025c04c858f13aa1c5436489e90f2619c43b58bd31382277406485530232247439447938ce227242c789d50e2a1b244f489e10f2627744e087d7009e0144037807100e6013468380970132129c07681170fbe1f223ebc9e113aa270404b8099177207c47bf89cd01da36ba3c9c5530fde178a38ac6c90eaa27a2364c09701323c9c4e089dd019204643e48b97160e41044e8871b13c9163e039807100de01440268691214619bc31f43ed87da27d43388b4d13a90fb61f680bb1382163c312c097013204622c7cc250b1d0fb61f689f9201627521f6c3ed058a0c5448986911e0603ca1f6c9d50ea6402c4fc43b393d24ab42f185990252278210ec1d70136025c10e42438b56169c55241cd80122eb20ddcb410e0104de2bd8b28801300242668079150500265e48be506361d4c3968e750ea6001c3a985c9026e002203cc4cd0e3e01e4153929480f33adc2668b07063606ec03c8243142a0ecc0e68a1517ca072c0eb8ac51792326c55082af01762a4c02384311bde18942248ae70e6214f42a684551e922adc5568fa309d20f9497884410c7e20242948ac919c204d41f690528a53185c5b641cd899a0c6c5f28eb70396075c5628bc919360abc05d8a93008e10c46f781cd005a2c1c41c8a5d1b6e18942948ab70a9a2b9c3984529954226e42e49017155a3ebc0768833184a204c08b852902e622da312caa1137200b47c78efd156e405c6458aac8767133451782438b922f245f2831b0ea61cb409b8e7500132c1c75b802d17ca0c6c39683bd08ba189443c82510b922f2415784cb11660ecc00489a0826f3adc5f28753077a094418d872d08ba00b45838839179204dc41b82af1cea33542658dda80f317245f2831b04861d4c1de8079026e2cf460f8b8080f301e44fe43b39d6e2f941de825106361cb422e802d160e1f5c57c40799d6e2f943a983bd04a20c6c396845d005a2c1c5e48ff71bde0ecc459879d00f21f5a121c4cd142a28bc2668eb713ee2f2418d8be5156e2c1c6f784310e2a22720ddc5c91d6e13345f2831b08e61b243c981bb0e62090c55b89f79b524b445624243899a26e475b802d160e20e418d854f0a9a27dc182929304863aa24fbc54d0a9e133475b8b07024a28bc44ec9b9005a075c7c78ac50cda186456441bb8d9217243c989f7099a26e4239872116ea2adc0dd811f0d3222720ddceb7005a2c1c43b883906360c14949874506be0d740dd92f50a5d227675b8251099a) (ReplayFast.packedGroup 6 0x6f603681e7058a17bc027826b0ba21c720afc0b902be04b416286391639033e2638a07141e250c3aa8543019e226c57a8be5118624943968ba107bd033e2a18b6b0eaa12ec6cb8feb20aa03c4067892312522f944628dfb17423bbc78b40cf81de1d5414080430f52208c3dc877b037a0ab41588323019d010e3aa88c300852dae3aa84bb212221e43f48363113623044918d5300852d8655a860f15160ffc5068e31113e2c246738a2696871dec3d44b41956a328c54549b9947a12ec51f49639bba2a7a1bccc8f1555090e0fd813904860de44b18aa5151228f450585490b520324023903b09a603944dc888c86f3168c1bc8a8b15da2832598c24913a12c8e44e8836960f288c5048a9715da2a1a57cc7a5106d2ba65748a3095e728f451f877514712bc67c48ffc95db0ffc0fd80ed1b263302574caaf152a3a9450b4ae7a4ee431256bca310eaa28a2169c0ed05a5002e0058ad6819b002c78040398072002c0664ad58072002c5fd44938016124a4fdc039001634223eec00b00721f7239ec03900161cf236cc0390db118a601c800b0c5101060058039008127e601c8ae893ef002c5b040058072002c00249f5801600e457946b78072002c35b49f38016396a1efc03907bd1f8e00580390fc527b600580391f1d27ae01c800b25f9216601c800b10b127a601c800b1ead2796005803925b5081e0058206809300e4005804893c7002c01c92408b8300e400585c093c3002c95349dd80722c8a4ecc0392439275e005803913e52756005901293a300e45a147af801600e43d749cd801600e48b549c9801600e466e49c5801600e48bd49c18072002c74549bd80723e72244c039001612224dcc03900162cc24dac00b221d052e01c800b029526c601c8eae935b002c01c8f62806700e400580328063002c01c80309353002c6a549a58072002c4fd49a180723cc24cec0391d8926660058d229323002c01c8bea931b00e479549898072002c7ac49858072002c4f54933801600e475448b3801622ca48ec0391cf51e0e01c8782802300e4008477f80721dfa3bbc0390eed232e00580391ca522de01c800b1d011dee01c877a913b00e4576486f8072002c56a47a98072002c3d447a5801600e43d247878072002c3c3479f8072002c3cf407f8072002c03f478580161e123d0c00b0f410176005805c8f3b002c3ce484780162bc241bc00b1969201e00589e28f37002c01c879a8fff00e40058c9283fb002c0fe47ef81da04723cbca7d0b3229e23c9c6730e2b20244a0405980b22b4a364d0a90d911c266158be50d92016439446c9958e2a8c8b18c5b0c5d1ae620985068c4b21ec21345e385c63d3c16f41b5a1de06d487841a18342138a27ecab9158e2a8c25a8c5b11b1121e8778f48834306841f5442396923d3c5c141138976168c6904109806e297a07ad0a914fd02be84192a8815b1d24056931515b629aa056c74917324c5456d8a6880ef002c01c883915b6268c1ad8ec72032121c07a80af015a21e4342830a808700e41408d8113ad00fe3a98cae807b0c0c185814902f500ee3ab81088073010c4dc87011212309447f8ae1120e2eec4c4803d007200ec10f81cb0f2e00fc4c68999007200ec1748625058500fe4c48985008626e44ce8113136a00f401f8701083e241c0e581d710d626c403b8f0a850716dc78d421da1a21cfc1518cde80ef0f1c81440758eae21845e04043933a002c10e89a50086044c4da8f27135a00dc4de8077007a01d401d8933007e16643aa84fb1bce226c57a8be511863b844c2828313620ae44c68de3108e33b2141c00b17ca00dc4de821d134a044c4da8077007a01d4499803f00be26342668de30f4e211c396871b0a8626a2021c985043a26944d08113136a010c4d88283096600e401d80c9022a1f1c3df8fb4808708744d289a1096600e401d83d51ef603244c689a107aa08744d28113136a00e401f842310ce2e5c0218d00843b26644c28113136a267427e89b11312087428a8513135a26844a88c6d1319087610e899d09fa26c44c28c29131a3f1c4008c2b0bc626441768bdb1f4226822f1c4fd1f8e1ffc570871489fb13f42f182ed1331178e4c88113136a19bc2f1821d0e19178e27e8113136a19bc01e80390076144c38489a1130a40ec064898d179a266227ec113136a0a0c08989b50cde2f7427e89a90e362f3c28a89ad130a268485d8751019200dc4de8553186513f608989b5179e14544d6866f130a2f744d08039007613f444b87d10bc63fcc4c645e38226017c4da44fd822626d472f828380be2632089c6171ce6237c3c886b90bc60a0c4c68e730d7226c446b8c2b11be13f408989a50c8e1e4c4c882eb0d922f6c0e589a1166e26723c9c8350e2b00f401d82d08d73237c41a87910226269414184fd0c8e00f401c803b0d7226344c4821f03961e5c364c2eb17b6353a35cc8dd184a1ae44d0803900763fcc4c246b9850613f40898bf513490a0e4dc803d007e0a0c380464b85061bea312c0bb022a261227ec03d007e13f4141c283120d13f610e8c43137108763b589988227044c10e428396123082089ce97022626e43a9899d007a00ec01f86fb120e23fc58487bf0caa1bd46b241138226191c1418db500950a0e0898283114620d427e89911efe266227ec03d0076435c2144283935a)) (q (ReplayFast.packedGroup 6 0x10740428097155e2b045a68bb9142e07c45fa45d5918622fc57a8b8d1bd6368c4b0441d93f22b2c2ea841d0ce6285c04b8aaf232e10b45a68a5f177203b40f88de305a20fcc4178ebd124a1acc38d91610e9d27e604b86a5885a1a9220ec41d17a1175604b8aaf152a2a8c025866f0baa1db47088a310ff629245dc8a1714be1e260f880ed16ad17560258be1012f2a543398b91158228c44fc805f18d6292450b8a85085a35ec3b587890a26314c5938aa3039622ac3c58ca1138e2ae440f88270d661c6c5c68c2522c2025c3a785d51f7d27e6565867317222b0450b8a850ed62d345e98a491546012c97c8461096a254630b88f0920716a43a747418516498a352cae914bd158e5af898487830f0431e42d38d4a158a09dc06d224e05ac1604079827601e485a8e3c82771e5c3a082ef2092277c1699195094e01e48c6813b1afd1d0671e874108511f7606180cb16451d0603c805a85a728a42cc8a2480f31e5c3ee82d30ea201e43fd87d480f31f743a882d3179a474c71e8755154e1d145078aff105a01e421442d38fba1d5455385ad0b561d043a2871f1c7a19c43398abd00962a3456b915707fe237446f8a0f0b2a20d402481f905a6129a3eec71f22e506ce1e9883681830a743d0881c813739b4042c0851566026c5588a7b01821f6c54c8a8b07aa3f0c09c8aa5141a0bbc5138105156a183c7a6897510cd03060608ab914f606cc3d38a27010a2acc51f8c23105a1f744128b03141a240c54c8fa11515240e0d987a701362ac451380271e4e30da3eec0c1157206cc3d38a27010a2c0237cc2eb020a32d46a740f78c1e075c1568d8301ee2f2434f89f887db479c25684af1802004a0d9c0c101362ac40428cbf07da28fc53d82ef06521f6c7e182c1027202ec0d943ed94f6021455980c11572289c04d8ab1101e234c41488c916720fb455a8d7f0f1e29540f882ed22210fb651380851566075c793810b9532233c506409b8b921be404d8ab90eaa042c3d3805b141a29ec0428ab30df2026c55c875505722ad4513860f02161e9c2308a990b92259c2368a8b154a38f402383ff18ee26b43ee891110ca3eb46658f5d197624cc4fb92e282171be404d8ab90eaa118454c8a7b021628fc15c846d06522a944818a5506ce0fb2085c46102162a62357c75517d9042e5068a27010a2acc0eb8a8b008e1be404d8ab90eaa259c253912b101e232446988cd02162e343c8862903ee37cc11187490b3a2742230c6f9013617243578ab90eaa131c97c808515662a2c8278461156a03cc67546af8b92131c0608ab9141a1d5497c80851566289c53d82ed20922a2c55a83d512a228fc6a781cb16ba23445818ba512321364357872c930b41ec66a8d84920713b42e48085156638f45b0458b8a2641ec4c5858a8b9b43ac3a54085810a1dac53d41078ce61c740838d650416343c5b5901b1a25041e02f8f03121a07a41338261020e0dcc89441078ce6041c5b58dac810b021453d4159913a06f2060c6f9013502163398a0d0b9a021455a8a270df22a2c0608ea517a62a92042c6f90109030655b80c1156a02163378085179a1fec6b48d1b02b1030655b89df15162adc5138a0d01822a9475285cc82b3026c55c40c1956e03043398be281832adc558809b25f22ae468d842d15162a645138a55147e07ec3238a0d101a056475280472076240c55280e1064635d42c8850f07e61ad430b80c11d76128c4c24085956e026c3378bcd0ff635a45068a55010a2f4c5528e3d0d962ee40f88de305a20fcc4178ebd124a34d2042cab90cde2f343fd8d69156228fc506896715324be44068d7312061e2419183211fe22c9c0db81cb010a233c4ce8823106e245c2024d69947e2954506866f144e2f445f18a8b101a1b2c730499782d6265a6b2d2ff0c7d352e034809f87ce027c6b184e882ab05548324d3f97523b32691ce2d19dd196e74f865b1a8134268f68e82843b1a8c3b285610cda2ea4037821c827b0ffc09e4ce98452089c0204cdda1ca021a66ad31307b9330624b90f890b7017442d4cb58a2e2f52652c0df210d30660438c1921c9328e98683dc96bf11ac7e98b5e99270f9492c43ef87de20da647c5c32615310e3d28e6a866301ac1984c33a1de13a2614c08709c92fee048808d20a51d865e98bdd0ec20bc25efcab317be29625fac0ed1b26354a401c40f10052fbe15e84e897d708ac4e04bdb95be1cfc66f82a30f292f662068eb8979f0b6c05c4bab80ce49d41308b2888eb11f423a842497431ee43ce4b81a60a470a5bac0d924e601b25b6c0e11d8d0d261a4864296d731ac415909b0025250e1f384708cbf181c0c590f88bdf08a41158ad48ba309a401181ea8a731c6453443df955e14445604347849e0c460ab88b2861f1a54103430d81e61ca2146c71922e508e63948f5d037b1a6c34c883682bf061c02040a38a6a14c44d885450f39013e207840d009e021c14681e501461904321808d0cbe0724187925c809f103c206804f04722c74337815f01be140c1a384e705ea0f9c31c923a82bf1034027823901720c440af84e902c214e409f415f809e103c20683e702be06f211cd0db247d013e20781e52262028c162804f204202341bb830d23d606f411c81c904160bd211cc06704710a3604384df0146065c0cd85088147004c051828d0391) (ReplayFast.packedGroup 6 0xb5428a8c31079e164485b8add0a110f3e78684c7009602142a4886485ab023404881a9098e0b541758bc502062dea16ac05703520414263804b010a152453f8a7507aa45c444687bf05a900c62a484b5098e43843e78917119a224457a84d10a4a006c1e783d707aa02fc0638a2100622a422cdc16b0c190ef62db8f1c873b233444888230487166c0f781d70486032426b8017056a392c4d7832113d1090e0eb859b098e281c00d8d5d09ae2cdc831869f0d3a18543ee41a98e3e06a412183bd010a12d444a839d151e28445158047019222bc64387a7112e1f4408a80e121da29fa1cec895077a02142a484b50486015c0d484c7073a245c466889103de22fc5038cad04021f0c62048bf83ae3cf244ac3bd010a152425a81a9148628e41ea88bf09a10ef612180570352131c025871b0ce21e9c3fd80f32466245c4668823077a290c51c85f387aa26aa1dec4c71c7e29fa121c243010a152425a81a9077a245c4668891112a17cc3088cab142117ce2a484b50b36290c51c89ff143218542f98f3c912b12d43f445f383aa21621dec1a904860e7604285490619090e0d484c700ae090c38f804b0e3640fc3d38515077a17cc359839c877b03cc1de92c11f6627fc51e835b096642522f9c9171222208c5c68adb131d0e763b68671207e145474386630cca3154358839d00460f0c107808d076e270c2f985f70a750e7628a876d203e104489a8c4b1b760e441ce90cd187d090e2638057048625d4042804b05e219c4926424380ae14543b488948353015c68e81a913f202142a484b5098e21c412185a30282226c57a8be510ee249485287288487131c0d489f910e2294c5128aab03f6090c7ea41a98ce6015c5c880570ff60b244fc8a37010a152425a81a9140a29e42d18cad02fa22320d4c4c70e3e0be40d449f9898e015c025871b0cde0fc412c89f917723b9c1e38a37140a393453c49f980ae131c025866f172121c6337887087e319bc5f183f10ff71db43fd4975946e28142a48a791922293242dca59192228422cdc02f0056135a1edc85b07b513165ef8aa889032ecc28744619ece1d220becb8d10a21d343a482810a5a14bc0be8481000905ee51c80c9140d015e263817b00ae1314230405780ae24944488923096a166c0bd855309a219cc2a98be5189a276a02bc17b0b2e12d4291859b0eaa131c4ba89f91e1a277c6e3805693f305ec2cd8975096a154c4fc86911a321c124fcc5970eaa1d2425a89f79b9e2d6c48b84b51f6d25d62cb84b50eaa154c446889110a2245c85289da91b3243418948bf912221b648b830c8b3705ec43680850b2e12d42a9859b122e2444428852d01e63edc575486d898e012c664817b0eaa3992424c84910dd2196491870b97ca0c322cdc75506190d3e064803882f729f40bd8a4105de131c5078a8d12d6277c0698abb0b36012c55e8a29010a04343078047096a0d3c46c8c99111a224c0e7869d10d6109c4ec887a82f7283c53e8a8d10ca021438d87a7063613343e4882d02f6295c2168abb0e1628a437a8d2c82f7021438d87a70192326c72e8ec7103e0bfc6db8a2918e605140bd81a710921f82432ca7d141e032426384b520821c2c44688970ce610b459c8829119e072c3208b271b324a22385ca0f0e162a3240dc05d1035218e18f8932856f2824508860f056d13f601b804483df07bc51044f5859e334c08a43f18cde2f4443841b38d0e1a24219842f0452089c67d888d0366211c2a58d9c8367262443785a9200d025e21a842f044e2c8a030c1f11ae101160308aa3008a021425a809707e206cc7eb8045010a2a540308aa3159606cc04b8ac705d6316c25a860f12ea226c3ba8aaf1a9e072c27e92f90a2a2f52022ca8500c2012c4318671012e01840d984f5008a1454436486380c2025c6fb84f5836601847eb804a8367025c5638a95146206cc52f80611546285c4778a4909ea14545578f4515da332456544f5812e2b1c54a8061154628c450b88ef149230b404b8ac7152a01845518a5f1462285c4778a4918b6021454292f905de363c4498b0319921dac56587131a66072c60b8a728367285c5428a9500c22a8c04b8ac71aa228c44778a4880c3025c54a84f5036601844c28a850f8f2d7c2d744f58366297c04b8ac700c22b2c3078a17155e426451841b383662b040138a84836717240308acb142e025c563897b036646a42b382ed1462144c54a902b155e465c02389ad0f8e219465d90f309ea227c584906116e607c40fa85e315aa27cc5248b491f3e431a27ac97b14622abc50b80611596025c56384f509f612fc07080eb05c2201c1aa8f5515cd06ce4318aaf0a2606ca431c097158e0184565860f142e25ec2768599152a40ac63b8a8505da28c402389ad0f8e219465d89f7124a31241aa82e101c213ec44f8b0916e607c44f98b83149106ce2b38a8480c328c4338806114be3dfc542405580aa310a030c671150a2d345248097158e075c50b867112f61dac5e98a95155e011c07680611f0607cc062916310c6234c37b862f16d227740d94863942e2abc07682c90fa21e444148835022e088c15690331d091e2669b8ec68d4b0174440441d8c1e218c3c64097950a025c20e86a51595107604b8aaf152a19bc2168a5f146210745e88e11154629245dc8789142d10762168a5f0cde))) (q (q (ReplayFast.packedGroup 6 0x1f9236ccab52046289a2eac7530dfe23fc6088d2515f1163681783128aab1554221452586da0e9216ec2dd1b4913ce48488c504321ef40024043983e08640214109878e3c2a02fc10900be1632193c7c71309017e02f8a5b006e297c527832714a613cc4c08a5689e73cd427943278ce613cc289870d17ba0c9c3b582f0864f13cc1938bdc80bf29343b5805f006e19c452f8bd30a49017e36c86f914a6295c3ea86df011a00dc3388a5f0572006c528805b0f4e1c6c52a85430e1e301402f85d517721acc2ef8ee7041e070c6ab819f09b6137c5948315025e05ba387c03714be163600d858d14a11be652b80370eaa297a36fc0371056297c00d8a510b1a017e01b8a5f003629447938a570ce2017c2b08ebd138e3a7c5d58f991e061a443aa803714be006c5288c050a263c9c3ea805f14ae016c3d3871b14aa393c2a18dcf02fa244236cc4fd00363c9c528452580362942279ca5100360422214c8c3122e24946c085dd0e521cb448e84571369108630b82031d662b221edc6a30aca19b40f388ea8003003400083da87af2d444d843cf8ef20c4a1dec6910d462acc30890970e010e765068a691f5e0d6c15bce5d13f509d610287f90f39096615188f4848310bc2a3852c8433242446288ff171a3aaa100c2e9095e12b48238fe083df350466d41af972e1bd48e384d109a6382c1e8861f0fb906a60eb8b8482f723fc5708b8d00ee24020bbc39f0dbe0e8a0a2c3d51625043e2ab869913b50416040871f235229d4082808514fa32cc0408a7d0b2e2a0450f895723fa372430b86b503f2248c4948c771aae2f9446283231b9e06f45028e8f0f490416040871f2352001c21440f591ae248c42f408181022a0401885171e6a29fc50f8a7503ae041407a86b511922e3459c874f20d2272c2c8889914f1041608786b50209043e79a80f2820b1da453a8a1f0a2e39f40238f3514fe075c30782c912ae34f446488d111a62ce44708c250f2220a48348b650c36193c8308223126a26bc53c83f307f2001494e818102ee021408780bd163e122c44e842f048220da040ca810062145c5268a1f1e6a29fc07b83210db21c8c5a28743083900c653b801b803605140408a3714fe29d40798a1f0be6234c4148611126a1e9c38d8b2f0109006e0bd814500ae172410c801b006212cc5448c7f147a04140d440318036015c10c817b028a03cc01887510b9206bc042854903de08041778259109628ac5088a591552034c5768ac284b3281c5108c7d149e034c2d1904515223dac44f42019472212c52141ef810a152400d817b028a03cc02b84c70ff607bc3388efe83df015c176817b028a131c1e7809106da3a445bd9150835f131c0258e89098e1c6c3d3804b084204147d989ff250228ca00dc057043205ec0a280f30062131c15381ef040206bc2a48725010a012c38d86710f4e1fec266801b105a090e5088faf14b106be38f814501e605ec10c82a703de090c48b873106361e9c38d808500621d4412c82ed1d0e464c0d74259898e0a9c10080f310b6184412c41ef80ae05142e484c70272350c13a401b898e18443f58cfb174a232440f81ef03ae326c00d863084eb131c37a84b318762a246968c7e848722442638201073a32b4508421982f6051407980570e3e131c7e08219010a15246bd919304ea3bfa10cc4c7043105ee02b84c70a2a05ec10ccd7b009505ee02b8fc30a2a05140798085096a15240bd8a39148635ec64c87aa82f702142a484b500ae0514079871f04320ef415b817b19f62324446881f048505ee25a817a856f1c7c02b8031028a152425a87510c222a3c5158a11008e032480889f1190e220c3d3819f112e0c5461387d1002604540708ed684eb12d412c817b82f6284212cc4b5130e2cbc5104219a326021425a8fc3035f1eac25a84c7056e05ee67d80c9111a321a0a2c0571a3a015c01887510e3e131c0bd8a7512ae29e433984b30e1e28140d78105146e032450f82f11772011c16481f11dce082c1e38ff117e23dec7c283ab077e2234449889701d63af45c687bf10a22eec3e886b31fd631cc12c82f90e36021467a85a31abe14b461e8005085e051413a89ed043109660bd805714ea29e450281af020a28dc3398bb91dce0f1c5f888971052096464d41af8966131c0258a81027a02120bdc4c7035e012c04292e113be10b40bd8aab144a294c16ac6b50c2e2f0a0bdd2e10b46050444d889f172e2c24820817b235a222452241af80ae0fc408280568353131c02580850a92015c7e192e105de0f548b8888d0f7e488c0428aab199a3ff40a080e11ada1be2040c0570e3e131c53a8a7f020a0f540258a811f2e33d430791ca806306a426380570ed204140258085096a15240188b4713be19cc28a8c071a2e020478686b5199900c626381a900ae04140258085035e0b541778fc3079e03cc01843cf820a1be46538b4908462dea16ac1a900ae041416a88cd01e6464c53f8ca914e90b560d48057020a131c02580850a9221b20d7c1a900ae1da408284c7009602142a4808d05aa1acc1498295061a2e0c48b89111a5e2e343a489610b2240d428a8b911f861b440d742d5811a024426381a900ae041402580850ed20b541778d511f860a841e786ef0d2200c437c9151020624f21e7c601095e13ca16ac08d012206a402b81050ed2) (ReplayFast.packedGroup 6 0x12bc5d4427580c228fc3b38085156e259c14382751516131c0378cef156628343488adf0c22050c380890111fe30ac43c8ae113562da41678aff07a60f2c02e82cb81ca1ed2143c57d08d21cfa13aca9900c228fc3b38085156e2a2c1de90dd0e7e14f4380890111fe30ac5cb8ae11d6a19b455988bf144d02261b4808882ab05541438061147e021455b84ad0dce1b8400990dd06d6053455c415587020e3c1aa8061147e021455b8a2702aa164413a836714d20b0c55982c715721d4c0048e8c858f07bc5ac42c3810a2adc0308a3f03ae305455c81ef0e7e1a447f3427582aa0a1c0cd848f0b8e16441aa8085156e468460a82698e322ae20aaca2705460e341c3838f010a2adc0308a3f0c161824463853d21de2ae454c87530dfe24045f280090e5229a4348862306ce1ba45598a550cda1b620a6c04d14d101860428ab704d21d4c030412b810a1c0455b40eb8c22021455b86fd120230ac5598ccb17ca259c079830d19da09d48544061810a2adc134812b14aa2cf447f87bf171a241c4358bbb0b92289c0608a99141a018455a80eb154a04e40938b0b1516011c1ff80490d823ea43a540eb84d204ac52a80c105d20534559806300c22ad454c8a0d144e021455b8b3d1212309447f8b8d0b92259c6528a8b1a9e421c1d5804701d6072c0708bb71d921c1c08b81f5017e202c36f81a6829b09a40958a55010a2adc59e890710d624045cb8c2b0b920532030c269025629540428ab7167a241c4358901172e30ac2e480611566053654580c1153228345138085156e259c1ea80eb22b613547118ba7017e21ec43e89bd108e32a412890aa80c304ac52a8a0d144e021455b82e90cda41fc0e58a8b00c2107a095c085156e21843b78085156e09a409586b315b629a451387490b222cf44838b09029a055456981ab080e340a0a6ca27141a021455b8269167a241c4358bbb11fe04ac359874b06c21d2416185c9029a2a2a0aac82b058d05360238f8d0f5e0d1c12689d082570b0c164876f04d2021455b82a70b92259c59e8901120e23fc4848be510d630940a682cb141a055417c812b093e2a2c5138047037610941f983250d220fb4613819f0c0217d408b80e10a1a1b2a192cb3d120e2eec4808be515a61cac22c815718ea2752095c085156e09a459e88ff0b9224045f282cb02aa0be4506890716122eec3b786f123ce1a44569872b02562acc33682c7144d04ae0ab8c2b054e259c1ce81cb049e2754192900310861bd430a86130fa6227409580e524ca02c21cec15712ce18cc22c89d51516172c51342cb862a449c39584af0d22479a0a6c085156e09a459e88ff120e2eec2e48299144e2a2c165814d154a28341a3c085156e38ac0768155039644dc194926485972a2c5138299010a2adc1348b3d120e2eec3738a0d1e0e07c40fd866515690536150848f09da2a2c5138299010a2adc1348b3d121230944838bbb05861dbc2e48967141a38ac0238f0703e207dc0fd89fb156a0b2c08b9137138e067c0a68ab30c12069c0ea853d0fc22b4c34e8846858f35fc55a42c3810a2adc1348b3d11fe2b8480c427599520d1a139d2bd034d09a655c8269012a29541398ab30c220cfc5068a2704ea073c38c8a69010a2adc2e48967002a1c04480890711fe30ac4358ae11f5e020c55282171a462a64545899d19b20f543124269957209cc3b3833f04d21cfc7fc8cdb04c207841618a5505d208045bd8d410de60b8c32e908684d309a413987350ece0b0c56f893d1b0e29540d682e904023d0c2f1848f15ed0b0e0e582731566184419f8275810a2adc38c8a0d14d22d545708faf154a348c54c8a8b1e961c02139c27303ce336c7bb42738e3229a404a8a55144e223c2b28ab482ab2b845c68fff073905460428ab70dfe307c38f896715624be421440eb810a2adc0a88355008e021455b86ff1212309447f8b8d120e2eec480883917ca03ac0c1874c82a30ba416f8bbd03e2038420f9137039602ec26582c7062a32ba075c047010a2adc25c84b712ce0d541b38c0b164229a413f8eed0f5227443bd8e2b03723c1a060ca0d010a03ac4ad8ab1144e2a2c16181cb0182449c84580bb02a903060428ab701d62ac44ad8a271516011c16181cb176e0e7c37f8907177638ac13988ff171a0ba41648967089203040a88caf0a7a0f9c27480bb0e0d054614c82a7062a092c0a889d5108e11cc6f8886e8183112403582730396021455b86ff120230ac4b38ab303d606dc0608913166a092c13a40c1849a03021cfc6ff121230940a7845e8587011c0428ab70dfe242461288ff171a241c435890117ca0ba44b382bf182e0b0c8e1831514d202ec224872b0e5a046434885d70b9e3c241e3874d0e9239544eb8643156505461749047073e2efc0c5915081d70ba451380eb21160afc50680bb039605420aac085156e0ba43a9870682a30ba40428ab70ea61c1c54540eb944e0c548938a0d02aa02ec545844901d6021455b8701008e24246128119033e0142075c5c9098e021455b8511154a2a2c38080471212309408c811501d61d4c65781510abe21fc0d34155941a11242e484c705d2021455b89670586072c5458701008e2404483890917ca2eec6128e2b0ea61cac657824d02aa22ca3a1c60f1bda27d2392c53d08e11c3e1ec82cc8df3054c4ea46df8efe)) (q (ReplayFast.packedGroup 6 0x2ac40c7812b12022f940878907161230ac20380a107e60fbc4b389cb156a1b144e38a8b156632fc1868e0d215215641278a27106e073c05540ad880e026c0c781b106d229a414a835500c22ac420380a107e60fbc276890711fe21ac5c68df3181641b455a89c715162acc513817b015a3c2a0d8c18f080e02841f782a10eca0184104833f011a0a5c94b83a50e7e1c640d8825f173e08ec0e2900a8413021455b86b310aa14e20c7c0611562021455b8757010a2adc1f783f3031e2ad430b86e5144d063e545840f1cf2063c51381b7081e39e40b880611562021455b83f307de259c3818901120e21ac50680471e1610941e384a108a6082455c839f04922acc65f87bb03aa02ac41b424983ca40a2104c3ef015a0eac55940ad810a2adc030870311fe2b845c682c909da0f541e58719015a29a435e8ec7002a1e1c165418f9516289c0428ab707e610343818907177621ac0c790db141a011c2128209017203f438e4209941a021455b8ab900c22ac43818909184a307c15389670176021c63992f90ba610a20c7d0db067e063c5068f0b0eca08248058565010e2acc1ea8a988413072c15d8e2b01720a640c981890749063e19f90db00c202145b182bf010e072c9678a0d1c56066c0c78f8681430fcc1f7844f081e103410480a1080e289c54581f1010a2adc1f7817100c22ac4381890711fe2eec4358ae1141a3c1c6ec8248841301845588085156e2a2c0f8826f051608241488407144e1c0c48388ff177621ac570845f14d20b341ac8a0d0493201478380470492109425089d088bf021455b8329062602d416281cb100a2832227cab503e20fcc20380850c962ada203c061156202143ab8ab687df295478f871d010a2adc0308ab114aa1d5c1f78a2703e21d9404a81cb067e0ba4030809b120e2eec10d8299110d0fbe52a82e9010a2adc0308ab10eae430c823835505c6026c47f8b8d0e961acc8368ab5081e2eca055cc2b010a2adc4b3861113560f2c44e8a0d10f203940559136877b1d5c95b43ab83ca15921c3c0611562021455b84890eae1d220a6cc470599042e1f38bef0c8503ae22b845b0375018653d814d010a2adc0308a3f0b92259c3b780eb0d221b341ce8ab9070e14f4085860915ee06ac404875310561bf4559919312262ad44808f192256444c18884c91d45042e2c8814d01d60e7455c86b3010a042c55b439d8d9a1b3c3b786a915be2ea42bf81ad074a182414a819b0936004a1c3c085156e1d4c0758691010a2b4c55b410b8ea6236a075ca8b021603ac55c8085156e2acc3b78061147e0e741c3873e873b021455b89670a7a15e466d8a99047e0f54380890118562e5c5cd8cd913910e3e3b78e051a7d03ae0428ab7156617243a980ea8217021455b838f15721c64534810b156a1c0430b814d0d66241c47f890916122b846128d472392272c5b28aa507e60fe40f88061147e05344b38a0d03fa29541ce80e1144e011c08a80bb12fe20321cec50f05ce0a5424741fd9d8e397407281fc8217018451f8085156e159410e81cb0e0224045e4810a871f1dbc0a686b3010a2adc0308a3f0b92259c1c78ab50cda417c0b881ab0ea6236c59e8591120224245f28009184a13bc53484070c121bcc29e82a315a61cb451390ef0d320c8c54c88470fc2069c7df8a0c871f021455b87010c2e05343598085156e172448388ff16122e346a391c90c9e0ff43a988db0e960b0e0c2827d0f5d0536095838f029a2ad451382c31572018451f8085156e240448388ff00122c241a3cb8d02ab00d430b87531bda35fc8368dc7030a00120a6c155029a0d1c1618ab90ede018451f8085156e19b482f86e90dd612bc151806d0ea60734534812f11b23c0a1c7c085156e0b0c55c81550ede05341a38809035a0e943a986db0dc20a843488061167a2b4c47f853d171a18242c8848f1b8e2ad43538bb90cc63dbc7cc896c868f2acc1618ab900c228fc513812b0fbe2402163c0b705cd05361618ab900c228fc0a684af067229a400489010255053618a82c31572021455b8061147e0b1c1a38ab310120cb40a64347944e021455b8061068e28fa163c31505862ae43b78085156e018451f85c912ce1ba437783970542289c3a98b3d195e0734480890711fe14f45348be517922c245c687bf0c120ce43958591091e112455282c71566075c5f98fc91746380485584cf11650b1e0428ab70e9a259c3368a8b156a2d046d88d9718ce0ffc37a84bf0302201c32a42c38ede0554192838f15661a8c38c90dd14d219b41618ba9095e1bbc1c882a1091e2ad4513888f11ee2952161c6a30ede0b0c163438f82aa0c943b7838f073a0b0c2fa86e107490e761c7876f010a2adc0308a3f03de1cfc34886110352289a1c7c085156e018451f8387862a289c1a3c1d716a50c963b78325175215f425786a90c120e5c37743258ede0a1c1618adf0dc2377a161c4af0ede437469f86e71fb90a1e3b781ef0e7e2bdc56f42758d121a2c30e844f08fe0fbc21b415580c228fc0428ab704ea2ae43a98155095a02240e68a6882ab021455b827515721d4c0aa835500c217248f38691167a240447f8be5171a2b849638b2106ce295480c82cf1bea260c4fd427582aa0d543b3827523ce07bc35186a915be2acc5d48af70b220b0c513427586aa12b48238a5504ea) (q (ReplayFast.packedGroup 6 0xa2a067c2cb00ca041402f80370ce2011406787510eaa1c6c5e98e3d1576283c55380610c2203b40be40cf819e070e38d8060819f0aec01b8045019e1ca448b88cd0596070c01b8045148228a44078aba83870aec01b8045019e1ca448b8af5119a148c3388065020a017c16b876b17a61314148880f03850b5e08282bb006e011457585970ce201941788bdd0b4a29e2067c523059600dc02289930576150c082805f0c2219c40328a7d0ed635ec5e98e3d1b1a033c0be42bb85760b2e7938064857731b438c8cf700890a464fe8d5314490a2e03c8269962e2a9a104c0d51a89070e51e8d5313fd04261458917105e0414104805e80cb03c453b8065006e01141348e0f0e364be447c81050ce22a6c5048cc91476320402f8a871446257c0308291153a0dd47f88b270d66070c57587490cd21a4449283f30e0a21a408442919ab2203c466862884d3100c032424990323e92032ccc9020a1c6c09c8a23147621c454e8611130e019427e420985a22f5c53c401d88de0072067c51701da033c4ff417d897634c427b415d8a263942082c71b0209041e0b68352820b13f408282ed1696041a0a8c15d02c23612083c10502a20b242534105820a1c7c10491a9020e01840a882f902fa09242cb80610e3e46a4079913912461d248d180610a861c7c8d48d0d1dd62442124d19301e62aec11d8abc82fb01843cb80f30e3e46a4164828b12222e343a4817d1b9504161048a7d02a219cc08382490a2631940828a3684930544339810704920bac5bf908718320b0419987928493041c03085970e3e08248d48105148a11845bc8af2820f082438f806102a209243378f2d23523f5c1348bb904163b9c1f281070d221a9c40480d5026629f45e780b90a86038416e858d062a1cbc48b8af51ffa29e2134c1510cde15842aa826916d62f64689810704161a9c73f80fd0b1909267968061041203cc7eb871f23520a2c48882c905f209243cb8a7d02fb150c53c84bb02f90a2e6e78a7c84930544338851304d2092441586c31a2619844dd42698ce205445ee837306e20b5c401834c849319c43ae8b6b0cca082c07e826907d601ac124426982a241ec2c58331049338642c6423b8e8e03d2104c76902a2009c28b8c31031f28dc793808082a300dc0228151031e006c38d8a770f860bb488888f903e241248e2418f8036383c3e18a7682a300dc022801b0e36018409c8a9714ee3dfc3388a87027a2a7a078c01b09f902863d38a70813710d42178b22810b0b8c28d908680f71bd431388a0802300443da406194f6054455c80a1147e0214030895b156e03c455a809b0dfe24040048a6911fe2b845c68c2b00f61af41408fff164238f452a8355144e203c559866d16d6320c07f8db301fa02e428492cf09be3ba203dc061156202140a88ab912b62adc0788ab50dfe24045f280a1147e37ec4b3810f09de017444087a1103a1e743fc88471212231447f87bf171a241c5dd8c2b053a063c0b8807b0b3e37cc405874d14aa17840c084a5144e203c76a8ab3083619b427d8b6b1549063e0d8859d10dd026e0308151031e05c42c880851572256c0508a3f1562259c04d81b1920223fc5f28b8d0f361d220c7c18f1566021403081511572256c0508a3f01362404615880f144d063e03085c30936063c0788ab5081e3aca0c7c0610b7d03c60788ab902a31c6453480a100c22ac40428ab70eae018402d40f1814228fc030808512b603c453480091202026a094c27d000903c6042806112b6026c0428ab7120e2c2447f8b8d05f2055451340c1850213ca053c0a70eed02860428ab700c2028455282a71562259c0608ab3080e1bec48088ff18562f9457087bf02522ae41868ced2152063c0568559062a072c4ea91c10d96295464582d1037203c2094c085156e030455980610142101c37d8909118a23fc5c68611154a2ac419f8129012a072c67287650d221cfc71e853d1892177c1aa819f181904a652a8085156e018405084070df623fc5c68aa515621c646228a688183101c0d88a5500c202841538ab11c7204a455c80c102a104a60508061156238e45528085156e026c47f8b8d0f7e0ef43a48ab50d6619b410e866302720fcc09441b1810a2adc03080a1154a2ac40d88a69080e218462241b1836209a2078cf5d015620dc4ee80f083632a2c513808500c2256c04d88ff03620824042806112b6026c47f87bf01422ac45528a0d1c72342a078c0f11eba02ac2e0420981422a944b384bd097e1ddc042806112b6026c4848c2511fe2b84483886b05922a945588a0d0d962bfc02387991ed22fe443741b195c20b2405081f30d960b420c7c69b049e244a056c5570d322b4a055c69b063a244a050c08500c202ac55c895b013623fc5c68a8b07de0b2405082a7156237cc0c781b10e3a02b43368c6b065202242c886690e82143c410831283630fbc0558ab9010a01844ad86d90135063e0308ab1010a256c04d88ff171a37cc4808be5021e30ac4b38ab3061a33b48548559049e20dc4ea812b89122b6a056c08500c2256c04d88ff171a24046158c1f156e2ac44b38dc71b020e1c3a48ab5037a26a43598913049e3acc8548ab2815701845588085156e1d5c0428ab707de1bec47f8ae10e3229a405080ab196e3b1a055c085156e164475640a1815a2ae40428ab700c2) (ReplayFast.packedGroup 6 0x2439e409d89fa03c4030801900521e9c004889b013a12ec2d18101153e009c0a0410180c203c404e80290f4e13f4004889b0eea019204ec0290f4e13f4004882d00322a5c013918f00bd019603280f1150d01960328a89003211b401487a714720274546928f09f902760328a89003200a43d384fd004e3f0c02f8a3906b600244168a2115f63c9c5484065803200a43d38065151a13f401387db00be281c51c808186b600248494065806e011400c80650592129c00c842d00cb017c50380ed00521e9c01b80450eaa1e2202bc3ff097633c2018c9c10145006601487a70032020462b805a8033015c01b80450062020462b8105020200a403c8f0d12462494697813915021ad4083809d239221340f8853716922e0c7cf806507661de467c801925ca440c8f584410a7504e6339884d235d0406040807918ae0402083c15d00c2015c540892515ea29e47f28a74820b00a402b808105d600c46d58079199e04e2051c0a30a8214c207ac68919d21a1a02bc08118ae00dc15c804480632a0401b8045006203d433980290f4e2f4c3a88bdd0102015c02d40f5806e011400d8a77150200dc082810701e905f62ce8c76820f041c022415d810229f20a8c123060d041e07991930e8e29fa02bc2eb00ae017a082cc57010300a427e801b020a1d4453b8f271e6a145c0408a8114fe287c3888a370c1e0bac02f8dab15f643244188985161215dc67383f316cd041627e801b14ee00a43d385171e4e1da43868107196a017c6d58105027220bc49289b70b22441c6a4413980521e9c02f8e771d8e3c4453c4107831e13f2082cf351e4e00a43d382c906b626142bb8b6707e62a0453f8a1f0c1e07ec13b8afa80af315c16489850a7a281401487a706b629f453a8a1f03f62bec023892b106220cc36086bf1776231410f82211d1e2cc2014c10500be00a402b8139006e011403c8151020e2aac51281fb0eaa3f52083c15100ae04e401b804500f2041c082805f005205745168947144227f48ee8af502f905760a88057027200dc0228079020e00a4082805f02ba25cc5488a13008e03b40be87cb15ea04547188d97017a0fec417818985a239743cc81f3168505f6492862911f505760a88037008a05744c08a0682bb041402f81fb02a200dc022802901da3a94168882f124a0aac47d41518272041402f805700522a9c55e8a290c2e2a3484c8a0e82731c6c01484fd020e015c0308139155628b425d8151232603cc4c38ac28273018401484fd020e020409c8bd10a2e015c082805f02ba12ec51286b5083a19cc554415d8052041402f805702a2464c3f38b091afe40520a8c02909fa041c04081390ce62f4209cc4fd003600a4082805f00ae04e2083c1070052041402b815102ba13f400d8029020a015c02f87db02731c6c09c8b07153d0546014810500ae2a0430b90c8820f041c02b8037008a01e4014810500be1d545538abd1b96283c3f78a8c820f00a40828057020e05440aeca450c2e14620a8c76b006e011402b80291c360ca417789df0396464c0798b4f0a6e18b44648c0f06aa0e8c1898189177d041e02b8037008a01e401481050203017c53c8a8114ea371c502892515ea4772067c1c504b5019606c879280af015c0328a7f0202033c02b8037008a03cc0149193047601940148a8080cb0194080c0cf00ae00dc02280f3003600a4082919300be1c6c69c8a9912be2a7c5118a9d15d61e3453b8a9b11ae3f0c4f28a3a819f00dc022801b00ae040408380cf1539041e080805700ca033c53f4101806e011400d8029242e019469c40cf806e011400d8029020a017c0678a9f144629dc7078d7f1f86235c3ef8a3a819f00dc022805701e600a48c9810500be0be40328a81143e29d46bf81fb11ae237c5028c2b11c61e44023862d1cd21a2411081cf04e20a743d88b2a80cb015c0148105064d015e032871b0052041468e8037008a015c70788f911710196289806507ca139c4c58793219d0196067810103c649e4119806500520414109831304d63ac2080c1010a2601b41f3801d0f6d04060678029020a144c4c583dd19460402067c0650a2600a408280cf2552436c27384e5020e019c2ba816d0af6323c048823706260dec3398bd307162f72083c0cf255205740368857019e4aa438d81050ce6144c5ee876105e22f444cf40cf8a2600a496a40658a2600a403280b5016e2dc2032c1510e3606446c88195165900a60828065057600a434880cf020e19bc382863f07ce0f9448681090a260a2c189817d225e162463d84e482fb033c15d80290d22041c032866f0c7e2434082870507ca042414583130e322f4c38d813302f90a2e6878377163905f62898191016a2cb44cf85e909c904266b28bb917f6083a083c1070051033e01480cf020f03cc27e40cf80521a4415d80650cde1c1431f83e707ca106413381e906720cdc6b281071b0900a638d8065019e04140148513180900a6067866f057600a40308037008a0b2c5dc81f123360422014c061006e011406780650ac219bc16582bb020a017c3b5833917a638f45dc81f10e823b9c1f28bfb041e06dc145802913fe28f452089391b9d00a6082805f051600a40be85431b9e44e457589111e4220b446089231bea21441aa83630f7a0c4c3d4811b136214ba145c75502fb283c55380ed1b26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c18080410d1e375c47244cd8c420ae408080370e32028417a826b0d2e1a54308823b04421a440698019099a0c54279835d06be13dc3f587e910a623940c380410d1e0c0429a44f78d2e1a5430882210982130c0ae84f711ae2d948628807049113de43b88e309ee14ac293803089ef21dc41c80a386121a0411580a289e71d3c8038923098220e41828beb060513363b2873f19be1604266808f207a12c424244cd8eca1cfc66f82a30c4213340328e12899b1d9439f8cdf0b06034c38c80a104d60a8c1248d0903ea411c74e44cb93621e72262c8771072165c35d86bd0cf612942a2884710de048c18544a78a560c2a018c68f0a5a08ac2608030894b1aec35e86790a62048c08f8af882a319ec0a8848887570eac50b44a18c2e2d92077c0ef0eed11ce08081390976168c11d853f1a0224848e5888d07e62e3417686b30e9d11be1058d708077166401d42dd896a321a056c75901590b6616c82dc88db148c2e344698a461c72230c5230b0d117e2918d908043148c01044538a461612221c5230885111e2918446827f148c09f4061a53e018209ac13500c110fe21f8060889f15c4030443d8aea0182098c13100c110ee2b98060885f10f4030442d8b7a0182211c5b500c110862d98060883b16c4030441b8ade0182203c56d00c1100e2b5806087eb15a403043f18b7601821f7c43b00c101c63a9807087c31b5c66b43dd80d6196a011c0231ac90f5e35789d6877b0c744314003800617ba09ec4bb02790ece0348bfe875735f40c7439f9a3e063a1c5c7531a490e1e1df92f086f718d40c74379a336461a120c4b5048100ae01587dc86ef000c56a402d805a27b21bac7671e710da601789e886a71bec0c7434d85d2454219bcc5904410cce8ff807886632ff41104327970e0882183c3bf230903ee07d8036831b063457142f78a76018217ac71700c10bce287848d08250bc637686e905420642177c2df05d2016a00cc0190ca50bb600c8420851b006414642eb8032464216bc019259d002e00c800a8407006410142d18032387a165c01911790aee00c8ad88573006487442ab80322c4214ec01925d90a4600c92188517006494a4277803245ca138c019200909ae00c8c7084b7006417a425780320bda124c019145d08ee00c8abe844300644bb421380320bca0fac01914b9064600c8770831f0064566415d80322a4a0a0c0190a3d04e600c8aac821b006428e410780321482082c0191c39040600c8aa081ef006452340f180322852069c019159101e600c8ac480cb006433a405f86da2ef402d404b810e30a48e684e6808b0f546b5403780322a0a014c4d109a6031c4f440278a7a3402012c33f00370d143be40198032009400d87db00ca00a43d3803708da009c1ad805f0096011403c8ad7144a095c514404580be012c00d806500521e9c013835b006e011400c802508da1f6c5078a0b0eaa095a03cc02700be07ec0258065004a00644ef801b005211b43d3835b05de034c57683791ab5017e013801b006e011400c802505de034c23687db00521e9c5098abd15561d546de404b8036019401487a7004e0d6c00c802508da00dc3ed804b15ae28944fe8a2907fe03b46f3404b8dea006c03280290f4e009c1ad8037008a0064012846d0fb6012c5078a0b0eaa0ffc6948c4880971bd400d806500521e9c013835b0032009423687db006e011403c8afb213220bc55389250eaa1d32013c037008a006401289df094e006e07880650036006401282ef054e00a43d3895f1536282401b89df01a601144b18a9d1446012c54f810d00c2383c47c8c77085223346978ccb1f5a4184013891112362e34462874d077624ca013c0290f4e3d744eb88470e9a21bc49488c51d1d006e00c802505de019401484fd1f86006c54b8a091446009c02f920507ea0b3c4198813215e034c54f4027804a006417780d3004e009400c8e1105de02143398b7a804f009400c8fc305de146c211402581ee009400c83f1004e00dc022801b147600a43d38a9d25d238fc4128b030d9103de0138037008a006c51d8a9b00524a3c3d34027804a006401487a7004e03dc01b80450eaa3c9c3388f7f23a62a9c507805f099a20b47d740f7804a00a43d38f2700b502763ca873e804f009400c85131af50096032801900521e9c01380370096011404e80251e6a10b402f8fb9157a2a9c0808a28804b009c04e80190ed6012c01b8045004a2f44386807901ed009600c8027006e0274025804500ca00a43d391070b2203dc2b3802500be15a47dd805b0eaa2b5c55381019d4a283a07bc065004e012c01b809d008a00a43d385171f76016c8e9875515ae25ac5538a0f157624d41ff89ad103d0096013804b006e1394271802512f21ac4867409d809600643b585130b5e2f4c2b391170ac5009e01b80270b9200a43d38fb90089009e078809d004e2a6c28980190ace00a43d3805f06b6144c98383dd01c20b3c4188b092511009e07880f7004e2a7a07bc515004e03c450480290f4e13f451d800910020c6c00c876d00c201945a38963153a288c71f92e9008e03dc40f821f1b06017c67d81f5186a0f5c12440278a2a00643b68bd3004e2614983857719262d7a04ec06100ca040404e8a3d148a26e42d1861707c104060308a41157a2a9c507806500521e9c01b8a29008a) (ReplayFast.packedGroup 6 0x63c89380f706720284004892307ea139420c8f0301a63a0c2c8839b095a2e7469d82f681470f9c037818f224e03dc19c80a10012248c416831503ea088405185910b4604e45fb8ec703e9028e1ad86990d3613cc4d18721014508e60fa80310d220ae4101857919de1c6417a80a106b600dc69f80f1095e26fc09c85111f8a138c1cd8497091e31a43628414813f0ecc713409d896a23c202bc2eb02ba015c09c4031806201e4348809d047203dc04f81e51e0505f63368d990c79027e018809f0202027411c80f702fa0a3434880790cda18f41e3826b05120bac1a042898cda18f46358d3b08d2037414484c5060e321421d84cd885a018417b44c59f7a371407f834c851319b40c8828884d701e4348866d0c7a0f1c146826b05ea12d426284d0868304e42598d012396223433e8851099a14b41a0428d8476154c29f82f5031d05f604f8101047605f41468553091b1c640c7428d806201e404e86910cda18f41e3809f02021344446828d013e040411d81c30b2e12d42664239813e1234050810102fa08e2178c591085a05442ee882b093e0bc206ecc8101ba320a11cc23b04720a34080823b099a223427b8101195603c227bc6910a7a154c0c7832f006d13365c68e4919f512360188079013a027c080800704ee0d042b281cb091913168e5888d0cfa3f7a246c23b0f1603c2230c787001621d4733434185ea09da04ec09d01420a3404e80a101a6027c080823b02fa3b0411cc597038505f625a81c2813b09240698019013e040411d809d02fa07d417a8277223105f611d809f0202034c00c8249013a0bd40be409d8c2e088425a85970a7e1fa437b9007013a22a41af835d04a2091c61e852d024a10d421988070f5a002a0bec2490032027c080823b031e09dc1458699006e0ba40698617044205740be873b0aa608e439683bd20da48a4492899d1a5e186a04fc03100f208ec3488037013e063c13b834101421184069801902ba1234124828b027244640fa82e908d238cc159cb8107ce113c8f984e905663292252c35b1b29123647e80d288c33c0c050846103ca0a2a230c66d0216158405082770476118409c828b010e449c84580f11b7a07d2230c66d021618f42468b6b21b21182246c66d18d63b8c0858fbd051610ec104894088c319b45b580df011a02e426f846902a214221a0c09f006e00c403c8691068215843368f030672042c1ee8c6b01123b8c0e2845188c211445b541c59e0619b489781c51efa01b4097831288c33ef421d8451811a03f40678312887720ac178914287bb1584336810b07ba19b431e8f030876484c9808fbc8877024436188ab0cc90f7619c8f030cda0d9c5fd8023019e0c4c07e81331056414c0368eb3091a2eaa1a0c09f0032070c0698277031e08ec11085971b92249449189291a5e231447986190986092430d889d037a0eec078410b87ca18f204fc719006e00c403c83dd05ea0d040508037006201e411d869101e210ec3a8810b0e7e2ea41a1809e8877165c35a86170e3e08846e48ec1124624a441c88e3118a0eec0ae8eef06e2094c123868f0a560c221a2c13d02710d06050871f006e00c403c823b044214f41a28cdf087603dc11f83410b2e03c410e80d3003211843a882a304921e54109815d008e114422bc0470c2e1f2443388d7124643cc327878f0e9e0fe40f889f306aa3db2228c617179221dc47188f319720dc422b84511e0a3aec298822904560ff445b446180f20d1402d43dd843a034a085c01b0216389a1b8c05d0d4105ae336816a8603165c21442fd87ce2fbc6cd42b387c6420c2178f8b055615841e28503210d09be04a81e703ca47941748345132e04ec841846b255218f433680848063188415c803103db1c64050416b9afe034a0afc371041a095c16f40dd82a21b1484d40318c420ae41358621057203740184151885a0fc400940dd8d2e184411d80dd0cf205343f488a905ea14fc296414d896a0bd206ec23b04420bd404ec4b50a7e1fa480388a906ba0d7c0af852c80831d9419f908b012a1cfc17a816b08c201ac06e40318c4200dc08082b90eca1a4426680410e7e337c151853d0e32028417a826b0d2e1a54308823b0442054407b809d05d207d41ad814d0e9e2494491883910ee238c01887e90d02129a0a6c35b05461d9434886b3098a1bac41683dd0299054631082b9006e1d9434880410e7e14f4080871901420bd413586970d2a08840a88319106e07b435d867b094a122449988ad0246210418541ed84421c6405083190f3a0a9c3b2873f19be0a8c29e82f504d6184413781ed107a20e447389230d1e10cc499874e84df0bd411582fb1362401a0f6c0a103da10cc58d88e911ce214c493853105fa1d3a0f6c2210f3a20dc050862112660c2c09281230f4a09bc0f681b71362026c58d8ef90a5905463b286910e7e14f438c80a105ea09ac34b86950c2208ec11080a30492075c1568825103e239c17f8851006210cc340815081471aec33d84a51b720542020c1010e32028417a826b0d2e1a5411d8221062a1ce419f80f700821aec33d8151107e214c051824882a30c24181811f1265028e0eb86bb0d2e1a5430884a50a8a20dc4998151056620ea020c1010d2e1a54308822109e60d741af824903ae0acc020883b1152028a159c8cd104618bc00782b28083)) (q (ReplayFast.packedGroup 6 0x14443e48101172e0a6a00fc03101021a4419782b90146063c095836704420a8c15080b50286278400f81e9046e18fc78183130dce084457b82e7091e1de200fc0b5035a0a840518367044206dc4d8821b002604bc189816f019e007c31f864309be0a3210dc4ad15ee1644884848f0936125c069813905da06566bc815c816b028c07b80f104920a8415183670ede01b4257815d008e02d40e3831308be065470a41c781e2033c0e38d9b0c860b9c08083c701c2032425a8f7a816b07a411b8f030c860c4c10883e3058d028e1b3876f05d20ca45f48c1707460e8416081e703ca06ac15082370626070c01080b48103028c04081c2832712b4210860882ff084c1d1416b8c3a086a040c0a3010212320a3cc27002502060408101096a07d4018869101e6092401b816b028e06ac82f817e828f020408084b50d36051c5cb92f701e20404110885902b9051e01885c9028e00dc34c82210d36211c3f081f50102028c08084b501e609240de816b0d2204ac0c9905f02e2069c1b587c91136248c0ae82d50272320486080f1008e3efc08b80f701c2318407ec0fd03390b5625a85a30e9e3fac12cc3610f49064e0fa84b5049205fe16a80d282d719b40b580d311e6235a0a3c0370256020408081f5028e034c30b8249096a2f0a0acc0f10202432c0ae4147828600c401b876f01e6028c348866d20be06ac0a3825900d9051e01b803101e61a440a341498196220a0a3c66d20be06ac046876f1e06355445583e31c5e430475f412b80621dbc07982210d221acc00c866d20be1bac3748171054612bc244806d028606f208fccad01ed028e08f818f0d321a6c0508081020207d4110835b025615240c9892501461c8c18f8adb1346302c0de86bd0b521e92095c11f031e0ae401b80a1010207d40188691060a05fc336905f028e187430f86770cfe1a44336905f084606ac0b8835b0d321a6c3b78101044205240958adb10761c844488159017600ac07b85f10c7a38bc893806d083604c40b7415982021f0426b41498202088434889251246224441c830b06060524393863d037a0f1c44e80a909ad051e0b882210dee1fa44208925028e04ae1ad830b06060524391812b0379051e3f489250dee210467d888d0202088433d822b15b61c8c3908db702ba472c26983c9028e02a40ac417f860a02840fa835b023e063c34c869b010200c42e480d30032185c91488f3200e33ec37b87230e42235c491888d108236dc181817f04520c2427687af090619640fd82488613040411081390b561f8c423814709a50c1608f82b9006e00c404081010d2212cc09c841d060a006406980a103ea129412443058ede19b46aa905f035638bc64083e8852b04c417b42478a1e038416742398786241208fc0310142020408081f5023e01e410182f506b612d43f489250dee210434b86950e3e1724110823906160c0c0a48123106e211c497875b025508e638f85c90cf608e208fc11f01e108e63f49007124a16a42d38238823f02840fa803700620d6c348871f05ea1884040810104420a5408f823f04a6091c66d83031dea20ec07b882319350a563488031006e0a2405081f50102040438f82f5096a172422e845b049234ac1ad84b504421d3c56d85a90b4e1d6c49689310f4a07dc1668d5b105a187430f8b970f0602fc26b42898d66006433690dc847319ec1148adb0f4a24b43ad411f896a0dc42a5811f032620ec454830b0d0214ca10dc61f0055064e25a8f150fd2187c33f867d13823bea051c83b124a0c141818123023e19ec11488370e9e169c3d24081806e08e40188081014601a40358948814702043488239014607d46aa80d309ce02ec5ba80f70c86072c1248b3b056102063488239014635540ae81f50062144409c80f1010233bc0c7869903260a24677818f097612f425f83f509d202ec10d8b7501ed086e076815d0436209c6128115008e092210dcdef056200b4124408181e2144409c808109760bd40c7821b05131bd40788511027215840699099049102060788511027202042b0819381a62bb4124408181e2144409c806f0672449c040818e814708e40fa80310d220f9c037818f0d361a640518511027203c40c9821b8672449c040c0a1010203da0c9c1f501e2144409c815d03263c0c0698ea50491064e07885110272136c26f83e703ea088431c8193054609240368047028606b40b788470fc2050c31c81f501da172410d905f02e204c40d38bae832703b43b78e130dd61bcc69d85ed0c020e9404482950142004c7d781931066221417b40a3847200c434880a307ce0a24069876f03ea006410d824903f635fc46f8b09106a249c31f828d068201b4136830909c248ec57d835504260e82184c76f061206ac04180a104620fb400986d1258a180a1a0c1ad0af60c261d2860706aa32c2146c76f05461b9c8778d9b035a183210dc6390396034c3b781f5049207ec6bf88df0f22086c3759115052a0e941d081ad1282084a10dc29904350a261f2876f0cda3c0c82f81ab051215ec87789410546084c1d44289a0be06ac046876f0c0e183478790c10daa44d4135c8ab0ccd028e018823907ce01bc0c786990d3607d41108691062a0ce489380a101ee0024491826b01461bd430e861f0cee19fc33e89c1061220fc56d88530e4214ca135c3e700de) (ReplayFast.packedGroup 6 0xa841c88381194e430c888835084ab00c445382b90d22095211bc081046e131c03280310ede1a4414482f3051e2dac1b781ab01fe18245de8db3190612bc2c783cc851f0bcc018876f01021a44147836d07024452147c2f3010208dc018876f0d220a3c37486eb095a0a841c880938126004a147c69100620204263823705120b5400c82f3062a1dbc81e828f05420a4c62e819501e234fc05080c9031e0abc004881f05b6248c17f82d124290a3e032808100621a44009801f051d0bce1448315098e019401880810d2219b4124815d01e2007c02380a1051e411c16a80c91936209c61282ed9f7e04540ba82db8492326c41288e71612034c30b815d251a12d425c84b7094200d400c846085ab1dbc07b82e90402353c8618211194d0a3e07880d30c2e0c543b784ad15ee18240c68393072e0b848f38ea7092a0bdc25a928d01ee0cfc234428980ca00c434882b900f20cfc1c780f7035606340788325019220ac0ae80d3029a23b211bc4c700ca00c411b84ad05221a440188237011e0a2409c828d01a6006414742c78ede384c151806d0806168c850815c851f12cc94d815c851b00c4256876f0d221b0c0f786e90cda0ae2144c2030c2e071c0694237898e01940188691023a080c30b80d3046e09560b6866d1e060b4c8bf42378cda1dbc82f823383560b2a08ec139046612cc08e423380620404119833f224e0cf419d82b90aee0bf2119c101046e02843488031027203dc119857921de0ae411882671e0508ce07b8101046e028434880310102019409c82331a7e0ae4118866d1e06008c13381e88467411c3b784af22fa18241928233035620aa11bc031067215dc00f4233a08e1dbc1928ba904aa1b1c257838f04220e4c16f42318032034c0c7800902ba235c3c0411d898e04e4032808100621a4408e80f7067e080489382b9031e04ac148876f080611ac2d18d550206317437482a10d8d047618a8cfb103e326c078406580620204348811d0572080c032413fa08e0e92032c76f027e123c1b682a1046234fc25786f324de019209fc0f105ea01e43b78139097604fc823846d049206ac60680f719f6075c40f82ad119e0c546778100827f1dbc256849b03de092477a873f01ee0c5467d81d72049047601880810d22047409f80b58ede123c1b682a1046234fc39f84af016a084428082df07263b92118c5eb0e720e9209fc76f05ea04e425d82890b22040c86e82330c7a18fc823846d242606ac81e8ce10fad0476018818f027e19b406982490462047420e808102ba16443b78691051a084410085e7046d0a36040818f027e19b4069824904620474018841d02ba0db407880470b22430c07b82370a7a0a3408080c9096a134c8ae8896851b107414f8468846f03dc09580f10c2e1a6434d80310442007c050831b0012404446b84f30202272c250851107e624cc7a4850b028612a208ec12b02ba00c4040836d01e2011c04680910c2e16443b78691027211b43c090a10a52047446b8101093e03841fa8211003e0b9405082e9001203da118c15d0062123c09c8231002604f42104231827a108a09fc03101021a4409f80d30d6a020434880310ede08cc823818f027e034c30b86990d361644110823100260a8437980f10402179c2fa815d01ee007c1d280a104920c5400488d7124647243c089cb09421d3c09c83f906be24cc20e8807018a130c6e64233895a126c374423181a6108c2dc821b827206de09e815c827f1dbc82f85db035606645de8db30b1e18fa081c66d020504b63b7873f031e0284110812d06aa411c2568af70c122e04036819f01ee121400486c30f92235c49180d32392272c124815d0e9e186c0fc804718e6060c05e89ea825b02843b7812d027e0bdc0db8013088206ac1d286090dce0f020dbc76f095a125457b923c827f1dbc39f818f027e004c2568af70c062e0403680f7090a002436188d701a640440ae86170f0204042888138827f1dbc2e481ab074a0e8c304819d04920ba436a80ff05b603dc0ae89c70272002439e80d2825b02840db812d002604fc2568af6825b1dbc39f818f03560e941d186090c0e0a8c17486e700da03dc0ae90110012040444d8511021604e489a812d0eea338406941b78ede06dc0d5813118bd06de3b78013095a2bdc0368ea70bca12143618936803f007c0e140b5895e1dbc17082e707220e4c10881b70c11007e348832f031e020409582b90062007c19c84af065e028c07b818f0ede03c412480b5032a084424786090c06067c288815d0202011c064931c84230a8414986ee832b0ce425783670ede444417383931dca140430440b5867212bc09c84bb0b4602d4937810381a6185c0ca40b5814603dc0788339095e1dbc1088609033e06ac1c98397016a040c627421186720d9c3b781b70722313c47b8199038f19b482f41b7895e317437792c520e90086150828f0ddd007e01880810d220cbc15c80a301ee0d9c3b780f1003e0e940d681ab0492008422f8313046608d40e3804702b900861b3876f074209241d281ab035a067c05a81b723ce12bc036823106260a5c01081f105b617d4375849f0cda034c0ae86171d9e0bcc09c41b78122362414782e7062602de01080b6816b0924197818f06ce1dbc1f680130d86124424d80d30422180c173815d01c204f40238139022e))) (q (q (ReplayFast.packedGroup 6 0x2a04bc03104421a1c04b868881eb040425a803104421f9c3f4900711ce22a41af868901ea152c3ff426183ea407405041b391c6122a032c0310a7a101c2bc8101096a019403c815d057632542f9414d8de60a8c01b406580ca05340698cdb0d561594336826104ce02cc01b4065829a034c66d86ab0af21d8c0d985650cda35540f18065060e3ef20d9c4070af2040425a803100f2080c0adccfb119217cc0ae414d8c8e028e01b80d30d6a00c430b822101e2028c2038579020212d438c80a1257e06ca051c15d01e21d8c35a861701461c6435182f5014234fc77a873f095e03dc18a82490ebe129409c81f5016a0e6c2888101096a4a32051c15b0146053408040a382b6057403c86b50062185c110871905ea0284051875f098613042718139078e34444d583f307fa23242838b8d167216443c7874f04920d7c403415b82ba01e435a80310c2e4a6c67e8139078e056c15d42c78062057403c810105763b6c2f942b986520c4c22f81c284bb09740348442854b152458782dc852701b4160810d0b350a3e34686890d7610da146d22d101107fe1b086c103fe1732144c6af15a2332a11bc8e705fe1a1c34482d108fe08a43d7423195d6070a0e4c1c30141060e1fd84fa82db0cac1968948808723fc5c685970a86010a0acc087127e07241178948827f3a4c7fe4093a1ce024a098c66b1766338c628884e825b14447a484451f16141c8718413095a1812095c3fd02b9047e22291410c0d04762db87630e7e14442718c6912fe05a428887630a16027c25441199056426c00984ad1d421bb204ec66d10563acc84d9213081644ca048c66d0ac2042c7818267083201b4243930117f637541528013105612b43764081802620ac62840658cda3de47814031803e00da011c66d16d5007e04080310d22019404e8101003e15e415c818f0046040c0958090820715ec2bb8b810a22142482e84450952071c74d409180620274080801f21de0a8c0408579057215ec1fa8691027212ec2d181030166099c594402380620274080801f21de05741fa80650ede1a44256828d090a034c24c905d0689007e04e810100ca00c4040869101e2007c011809106da411c1c1838d095a33bc8f382b90d6612544a1812c812300c401181ab035a1dbc04e810100ca05740489209064a0bd4415846701a6028e2888344812300c401181ab0ede027408080650d220ae40e380910a22141c3018f8b095a104a048c0a30d2200c415c80230356071c06986170ede007c05080810272024400982a1074208c417480f6812304e4051869100620ae401181ab038e034c30b809d0202007c0508081012208c407b82e92382422c65381e519ba0b92051c69100620ae401181ab031e071c0698617035a027408080650ede007c050815d072e028c30191e70a221acc09c878111ae002407b912706760bf2051c69100620ae401181ab038e034c30b809d020201942568601023a3e2c35c4023813a040403280310ede007c04086910c12181c1c78201095a144415c818f208e04ac051811d0c2e034c3368f030046163a051c76f0c1212b482384af01e20e94150812c813b0194018876f01021a44263816d013a1cfc0c780a30c12080425784ad01ee411c1d282a3054201b400980f1003e0b2c05080ff202204c40ce40a382da1a44018876f013a1cfc15c8081035a06ac078801f0142071c051836d208e0e341c49115095a479c24a818301ee0afc1dc8b808147131c16a80f1033e1dbc39f818f00121f241248fbf02b902760b684c700ca00c43b780810a7a028c2038cdb0afa15fc25a82a30232067c2ff80f1050e02741d082e9049203dc0648158813b06ac41580d30c2e03c4263836d0712027407b91e5012a2e049018ca716f60b8a08cc0310146336c1518407096a020429e816d0ede0e943b9904701ee0a34078895101a502ce3b786f31c2617fc09f40a38a7a05b4263806500621dbc04086910572063c051828d0cda417c82381ab074a0e8c15182e904aa03c407b80c9016604e42d18cad2022192444680a107e621446708c3d02361632059c1ab0cda1dbc07f8c831b6632142c786448147063c15c816d00ca00c4040869102ba047c07880b30546095408c80f7014611a208cc4b501a6185c679818e816709240ae80f1008e131c069876f016603240c180a106ce0e940cf85fb023230bc3e64183849203240ae8047031e002418d87c905d902ce07b82e90ee60afc0f2908b0bf602ca08fc0d30c2e14f409c823703060a2435986d30f02235c5cb811f06ce028409e80090806106c5c080f6823f1dbc1d080f105d2047a144c76f090a04f412ac403083601b211bc76f095e12b42ff9047074a0a8c11b806c8307034c09c83ff0966185c29e876f0de61ba415086b30f02235c46e8b971026340427c83c701c219146538183058e08de09e841a8307411c173416d80620204348823704aa092400c88a7031e0c540ae80f1008e05b4195833b014203dc00482db0f92248c1af81830e9d05b6263816d01e2034c00c88a7031e14f418a806d08060a241478d4f01ee0d440649111208207c44468b3923910a3e25a82e901ee0324441428981e2063c18a81cb05120a3c17480f701922f2c820428f896a0a3c1b38468851f09240ae80f1008e131c3b782d5074e03240cf89f08513) (ReplayFast.packedGroup 6 0x10600380570eca0ba404a82f50082025c4cd8ca721860d5403a4041800e0ba404a804107c20e0a04bc2f5153612d400a8aba80af001c0d982f506a2025c09c8057043a06dc069405783660bd41a88097027212ec17586a30e32028411d81010a7e015c6aa83c708e6472c680892106be0d7430e861f111a214461e811f024a002a02bc35105ea025c069861700ad025e00381b30e320d4405080f70476092400f82f5075a0874069801902ba03c4110859708ae185c96f86170b2e088422b8bc911c632e4344822b012d0eb61a8823b03660bd42cb871901420eb407ac0d30032185c07a435183661c6420c835103da06cc20c8351000e1c6417a847f036610641a8871908fa19b48918a67082a299223ec3510e3211ac17a4351800e1d9435182f5154e290425d8e25157a08742b28d551536072c1e3835088331c6420c81ed0832001c0d9871905ea11f423fc21d08d511f638c82f5075a11ae89191f51731106600381b30e3229ac514896b05ea106410e8dcb157a2a3422fc6171c4a1c0426184c1120e23fc5848b8d0c36193c01a84a10eee27ac4c4890288330bd454d84b5075a389455e43ad800e1d94011856506de03fc6d981e90b1e019c71482d683671c640d983ad0366106455d81b31452110e53587010c22075c4b58901120e30ac5e48bbb0c5a0754156869506322a3450784418f42011c40e8fa488331c7c3ab912314da254c50e91ab0dfa18444808fdb17920c3a1d6ca4103db28d43ab805a836703dc03c820304760bd420c81ed0b2e001c00f82490366191c276824903ae001c00f822102ba18b446488d111a62e3447085950f2220a422086bb01e2011c76f8fa5102a205c42e899909460eb2220c74f0d120bec15641b381a6006469e88c9171a2ce44708cfb0e9e418406b84c309820d7c0d9441985ea04e425d80070492075c00f8cfe882b16643ab8bb10dfe0fcc66241d1800e0c545d482ad089207442654407957629644b88a6c87f702241d243f7a10632921f6c3e502690fa630f89e287b7411c04943cd82e20012134ca5704d2283a1c6cead0b220e321e1caab097646ca1e0c98d0c550c263088dcd061233f21dfc5a31ffa416c3a740b1896a049407280bf01610c0e3418685134a0c5c18143b59d8e039403b43b3947612cc51e439b896a381a1c1c46f12790d860238c73022a069c07386de86131a4458a4025804a001a14ed2bf0d1101ee015807b056109ee6a6862c800f001c01b41d38aa2074a003c2f504f61a8c1b0829d000e29dc1c1853f0df612d448088ff172e2e3426887c1061109ee13d803683ab184434b81d4872324244628901172e14fc57e90b883ab0754316438d91fe2b8476380e105ad0e0e1b08a7c87030cdc4a5436186c200da1bfccd916d23a544ce883686c309ec17a800714ee12d41b08e2515010dc6479890086c31a8c00385651aaa0f6c0e583c705ea29dc51b84b5140a3ca40648fcc82d712d45cb8bc910ee21e426a82ad04820c5c0b543518e02247c480853d1792341439f4349896a152c896433588421b1a179c0c70d4909ee17a8a7f000e04a453b41a18a8e00aa0b1c611153904b62d18eac825312d400a411f8b4e11f4296411d830a04a207dc41d0a0d029e074886e814b1efc2598d971e2648bc6b780a68123108c009401b896a3b0a003c01b006e001c14e85790d460bd467780fb01222a0430b827b14f20474096401b806e006c8c98007053a15e43a880a519de0bd407d827b14f2144408e811e814b006c003829d14ea464c2bc875115be0bd413d8a7912fe14440b184e3140a18341e3849f0376287a00dc037000e0a742bc875114fe184417a80fb04f629e428884450506138c0d083bf0101001e052801b146e1c640038a6082973754415400d801a0ed40a540a5814a15e43b182f312fe1444222833521c61a8c011811d0c0d0cd601b857905e6144427180a5088a25fc3b181a121c60efc3068607095a164404092d885e7029417986a319de024417a80370dfe23fc5c6837f1e190bce01b82f3078e0bd400d8a3714fe18448c481d704f62892179c01b0af213a453c80bb05ea1bfc47f87bf171a24045e484bb140a168c7fe8c1114ea29fc6cb8281146e005c1bb40a58e320bcc052803685e71d8c2bc801b12fe14441d982f30d461cfc0b484191b162e3c2b28305895a13fa179c5110af2138c3b181a1077e3f12052cdab0dfe23fc5c6834905e9006e01b801b05ea029453f8a79013f184413d401b80360a743a88511013e348a00dc3510036389c2c082f308920cd401b82f50dfe23fc4848b8d184a23149188a7f140a29f453086111782165c16a83bb0d760c121a8c01b1c4e16041798335006e1d8c17a83b30a221bfc47f8b8d0f7e0d2453f8a75140a298453c835d097630447fe8deb1ade0fdc1bb4349a0ae29e21a0c3fb0b4237a2197cc6f0c650c2653e85971e19006e17a80370e32006c052870311fe24245c68c25118a48c453f8a75140a29f45308b990c22165c5e086bb1dde0eec182c9330d2e287c0ea8ce485fb26c43d442f39c4e0cd435683e7069213a200dc76319de006c35581b595be1aa406c81b50ba20b12176c42f010d060e2d5818285cf006483480d285cb061485f42db8416178a16ac59711b50b460478cc0836700c400582d1045606cc46b42d18c36)) (q (ReplayFast.packedGroup 6 0x178a020c007067e15e467792090369005617a80570e320bd400a812914c90056012800f05ea010404d8701002a12d44af8a0914a23e9c091412594a2223c54f4041804a003c020800705ea3bd4348839d01ea1c0400a890111fe1bd425a8c2b15c218b44af8a0914a2048c10b808281eb001c19f81b704020db4247828681cf292c5018a67013f03b47fe409b8afe001c0db91e505d2080482392032106431c0f786c3210d010617a839b0029003e020809b01ee01e410180250af209240eb803105ea003c25d81391e9202ec60e400f8dee33ec41488c90562003c318409b804a01042bc809f1456284404d851101ea138c1e38a8f1f8a1c041f9924881371c0404f8a430e3229b417a8aa90976168c5088a2b12de240447f8bc910ee3bf443c87bf1dbe32e430f8e4101ce026c3bd852d0f3a115422c81bb151d027e0208007004a0bd43b385790e32049404f8f490a2202ec27183c7030e251c50e89fd0612300c3088c2b179218ac5b48cb90d22074439f418783ae0ac44128b0320cd027e092804105ea061c04f8a2481eb001c2bc87670a2203d456f8737035a3224306848f0dc214920c3c1d7000e00943b385790c221c044808c2b179218bc31683c70d2213a439f80bb062a3452092c04105ea1c644a58a191f6628d44ff8125146628e4023870102460052092c02505ea049404f8a3c824b286400389ff0af21d9c28884e3078e03d43488adf0c5606b4468860d0b2a24ec51c40f58af2001c28884e31e9248243b3873f1a7e0d0c0288467171e0e4c0c685b70a0a31a2020c04100f2080c17a810101ee12d412481d719f6207c46780f08083010417a40e38c221c044808c2b17922e6c1bf8878814f022400981ab0745025e0eb861118562f240ea862f055a0ac41e98319174248aa020c0411456015e0948a228083015c01287190b9201044b78a43153a29b4000c0c9096a349c380854b0a8e24044848b9717923bf461284d51dbe0ac44cc802d0fc21e8c00080e3034e3efa020c0250b921c04480890718562e5c5e4886b03aa1fd40208a3b147212d466c83d5008e109c17984d480831c044808c2b03aa241c5dd8bc90c22075c09480410c5e2a1c65c83d30881015e504812914210106380890118562f24308871f0252075c3178a870c5a0f4c1034025812e015c00380410eca0092020c2f501ea080c03c8031000e025c19f804103ea092438c80a101e208ec0ae80a70b2e33f43f487e70dee22a45818835030e18b476383d3079603a60728032814f0d6c074822102ba029c0ea82271192238417f84a70d1903a635d84331872475434340a7808e029c400882d01d1029e02384c1098630ac41c862d1356072c0e783d3058a1ddc4e080bb061613d411480a682470d6c480890711fe30ac5dd8b8d15c2075461c80e881eb010438c80f481d313042618123059a0b3c0fb81f301d20bf2091c35906ae27144e8907d0eed03d607a81230b2e1d5c0928ead143904962cb87571d5a165c3ab895314da280c37e8b99023e240448480750d7a30ac46283630f4a07541dd8a631dde20da091c5970eae253c50d8a591496280437e86111202242408f8075185623140ea83bb12661a548f7862a81eb2aec4b58a2914ae29ac507835b0e02005447f8b8d15c230e40418e5d03ee07cc17e405785ea015c0208719014208ec2cb80f50246001c04b833f0eca1a8c0be873e8247015c101807900ae040411d8249008207d411082f50e3214fc25a8597014209843f487e70d7a1aec4548241030e1ffc296852f086a0494091800b006607cc0e0416b8f8228b202bc0570082025c38c82f502d606cc3ab85971d5a254c13741b3800e1d9419f86a30e7e1c641a8817d82fa32146aa416b800e1d9419f86a30e7e14f417a8a5714a212d43ab8b991ad61ad41e38d5514b5015e020871905ea05ac203870111fe2e3402b87570b2e01d44d1920512a602a20b5ca5714b229443ab85970a7e12d437d8b991cb2086435d848910f60e4204bc1b3012e05ac11d804103ea0924003871905ea087405085971a12034a0b5c097062e040407b804103ea08ec110871901420d6c35182f50a7e12d42cb80f50aca35540e583c7239613440b5861d0c3e223449182ff10a20c0c3a74317812e01e408080f7008207d411d82490442080c38c80a105ea0d6c29f84b50b2e472c3f587e91ab6232c5d281f306320c5c7ba8368834328cc50c8a35111e291204bc041012e001c38c81a1043a0d4417a846b03d90d465148a5714d6223c55e41a18e3206841a881ec86cb3894537435183421c6417a875722460e04137c0a914c9068604b86a30e320bd45148a41153629ac25a8e25157a35541e38c03096a2e5c5e492f71dfa13542688edf0341025e02082f50e32101c13781ed0e3209bc17a871f0b2e1d5c89183810dfe46ac3088901121246246728bc9118a025a137c719157628a42218a40823f1d5c1b240a98eae165c37f88ff171a1d2435d8281120221dc29f84b5224a30f4296821925ee02a421a8b42812f47bc103405782522a6a020c0070eca015c19f82e9012e0104080823b023e001c17a801f040601e44ac815c827b2a9c55e813d151906de00382e9012a0cfc3b290c307420a8c6c3404180ae001c1748097067e1d94020811f8d4609bc39f4097800e0cfc3b28e3317b5) (ReplayFast.packedGroup 6 0x297a0c7c007031d06ce0038a48835f001c50b41a9800e2a8a0d0c007159506760038ac0831b001c54a4187800e2aba0b5c007158d058e0038a3082b7001c539415386262084284412587ea1dbc2888124829f1a742ab8ad28293156418641458d3e1cac127862c82772cf447f8b8d120e2c24480875302760c7c6fc413b97ca1d4c721860f1bda3c644fa89331b3d049620e80c5060a180a062c51101f502d6903806c812f0ffc05a804913fd00560038015012e1d4c5634097802a1d4c0039163000e292400b8a3124d206a40038a310d2a1a5c54a8701000e25ec480890711fe24245e48bbb184a031404b40eb95c22e341ad87b30e99033637f806f920201960048a60802b03340378065000e2b1c0e6801480cb001c032828b019a01bc07580170dfe24045f280f30e5214f45e481250f8a0cba092c1c31db903ae00386ff12022f24145806f24d203ac308837a81d7001c4bd830e80cb019403740d18c06181c20684af035a0fac25484ea80cb005c26380d10dfa24045e487f50b920192068c0070dfa24046158bc90fea242461288ff120e2eec5189269152a418c0628a17075638ac96e80d107b23574487877b07a6092c3ce40d19c5609340758096818b001c0628a171a2a011c0a740cd80de0334068800714562b1c4b786fd15a6240448388ff1212150c2a6854f17ca2eec5c68c250e560c8454787a1108e20743f08be71422011c63982a91f49048e3df8b8d097602c4172905681a3001c0798ac6819b01bc00b80cd01a2131c37e8ad31202150c615900d13c9034600380cd22c60dea066c06f002e03cc00386fd12022f243fa9269000e1bf44808bc905623b4c0a9825311fe28c44838bbb0d2a025a062c007018a285a04bc0071792131c3d08611103a3e9454a8047040e025c67d4041835a0102019c047006502c65c6848912c101be00386fd12022f94524806f148207b4091807b9b9e070a037c00714321bf4483886b177624045f28c2b1486252c5248017098e17240918ad30e56055c51c806f00e627fc03d86331c560f4c12588b280f7055c1278627019a3c22039c1570c5a400c12788b280df001c51c81570b921bf44838bbb129629242a689ff008e31d401940578542004a022c061033900ce4848c2511fe2e34423879d0fc21ee45f380d080570d3c480401780de001c0158a3b1546005c54d875900ad00ae00380170162001c00b8277006600ac37f8901172e2f245f28bf300e61fd403d402b800e005c13b86ff120200ac019c0071492290451c82770aa6403c4e783d5008a240434e8caf0dea12e425b8b97216213640a98033143102c6563833323162aec807870b120101ee37f80b1120101ce37a86150c2601cc03d4123800e40c452441098642076445840f5864615740a440e383ae092205ac5ad182606046d840b3862a029a058cb9b0df624045f28bf318562df458c8837133a3a8a04dc09b0df500ae0038bc9172e30ac5638a9518b62e6c0038a3124d23e6c6ae8f3d20c60ab422e82530055028e37f88ff0f7e2e3483c85d4813700e44804095883a142200bc01700df040407b80f100f20574477824880af001c55180f3153a058c7ed8a22802f001c2e48057002e257c54e8aa30ea6019637f89e51201005e0038017158e28443a980f3019240041528014802f01943a980f3002e0514503401781e61d4c37f891312022424190832317ca3094202830d2462005c41b4065800e25ec50b80c90e02038c4808a73172e0b740e14057800e292451d8a390ea61bec4808c2b000e290c52480f31f6632a2020c32d07f5005e37f890117922e5c0648017133a13544ae8ace804b001c5424015838629b2007c2d30275001e0038015004a003c3518e991de900560038025001e00540378025001e00542bc8d4a802b0094003800f002a028c03285650cda4824020930103d100b63368108802b001c0128767001e1c6401686a305ea084c04d873f1a7e0054020805714ca12d41b24057800e00943b3800f0d4600b4109809b0e7e0c5417a80951432288c4fe84b50192015a04dc00f0d46001c01287670e32229c66d8375054606ac2ff83a1070a0df204ac007004a1d9c0078719005a1a8c17a86210b921cfc69f80150082068409284b51c4a284c4b9800080830094003800f0d4634fc25787670e7e19b493786f3091e0e5c1c7402d801e009400386a305ea1d9c38c8041146a299450e8a0314c612d406487011a4e240429e854b0a8e2e5c5e4873f09aa0c541e482b5086200b2020c00f004a001c35182f50ece010450c8a2313fa12d40648057062a211439f40579b9a388430b816a8083003c01280070d46010429e88a719b608fc15180b30cda1c044848c2524620bd402b84b5150e2a7c69c845e80af1c044848c25246223fc480805706e2291202bccfb1c4a06bc5484041801e009400386a305ea1d9c39f8d3f062a005405a838f072606ac0c6802305be0c940f886b30e0224044838bc9161247245228b25153d0056257810d05223b940d58397258a11b2007c025001e0bd400a8203006201e40208101096a056a00ac025001e0bd438c8041002a2a745368a11012a296404d8056812b28ac25a896f06b61c0448088ff25ee02c477e8b8d15c21dec61c80831cba07dc3d44057800e3bd41ce9209012a0ba407a893d1b0e)))) (q (q (q (ReplayFast.packedGroup 6 0x209440f8823096e12e447382ff122e118434486870e6210ac115855d13c5025e0828065012e06841388e24812f1d4c5d68b9717ca025c4a58a3b148a28d451e83b30dfe2e5447f8b8d0f7e41e45c980ab0ba903360e080cc820b13b402d85c9020a06cc5228a3514723d9c3a986171ac21bec1fe88ff171a0342082c065012e06dc0d081a9031a056c10e86170e02240448388ff121221e45848b8d184a12dc25c865116ca058c403835f035e1d3c0bc8fbe81a3236c3a58b9306be1eba04bc7530dfe240448388ff00122c245c6806f94de055450e406580ca00dc0e1806503821bfc51b806f0049019602d812503860194050818f01ee034c0ae813900120ffc46b89ca80cb016c092806500f7068415a8701120e2c244e540658ea6016c09285c90dfe241c47f886b171a070c0328a45146a28f451c8a191726259404b40658dfe24044838009161229bc5318a6723ea351a030c76f0326411c1d3405b80c200dc032806100b6040411d81cd096a165c0c7801f13ee2baa02dc06100ca005406880370ac208ec2cb818f039a016c050801f06722bac89c86b30d761af4491874d00f6169409c407b86aa15843368c6b0eba271c2588bab00da01ec3a08313026604bc7be407b85920f34011406580c2073402d81c880c3018453e8061004a01940e680de80cb01840128061039a070c37f890100ca28da030c0d1039a00540308a41033a25ac087811d153601ec0828aa7032a240203dc6ff153612d40ce854912d6240447f8be5171a2b848708463037a1fdc0d8859100f6295a08ec061002a03440e6810f145225ac0ce8a410cda1bfc480890711fe2f945dd8b8d15c2118c27781810362048c52b8aa7023a31ac5ec83e504b906c67ff9019091225a43d24181837a20dc2a68728823b2a343368023141e457c02381f10416087c10481cb165100ae2a484b50dfe00ac64f410f80c207340ce8a410dfe240400481c314d50186030810f0b2e0054068866d039a1bfc48388ff10d62e343df87490d6604740c38dd10b2504760b1818d0cda31ac4e38eb31dc60fcc5d58f990c820f1c78581ae81df4bdc077410f80c2073402d81c302b501860e6806101bf010c37f4061838601840e6805b002a034433681ed14ca07bc4a986ff139e242408e80430d22037c46282f100f7008c07f82d680c3073400a80d10cda158437f890117ca018419c81c31b9e1a441ee810b1e0631ac0448ee3038a0bd2021c5431212309460f8597008608647d881b10851018600a80d1039a016c37f8909118a23fc3df8b8d120e2eec4808be50cda28740f6895314c637ec06f82c9021e13bc03d8847102e018495d8a67177206c4609828103e2202c0c08f5b1bfe1782030c66d0046242c06e80ff085a36cc2848ee900c2137c05c40df9202002406f8a4a841b23fc5c68907161203240ecc15513f9075e0d4800914c906565cb8549195a00e208eca6502b600ec53340e3926641b2068c0d1006e03440e6805b014208ec0c7801f0461037e48088ff17ca2e346fd80e281a3073402d80d1036629045228a351ece1bf406f861717124842068c1cd00b603440ce81a102c61bfc48388ff16122e342ec8d7f002d034608e8abd01a228a208ec6ff01ae037c48088ff17ca2e3419b811d1b92070a08ecdfb14b6038e277810f03b220da06fc2c90dfe070c03dc8ff171a01ea06bca6f143a034637e80c1920e2c241a388fe80f72f042cb8543018100d605580ad108d005e8368dc7023a1e3a00ac259002a03443a880e3006a005c09c84bb01ee092403c81d70062080c67f401780f6005407b8079031e005c288828301ae0284044824903ae057406f80310406203c4698829055a0c540788213008e0e8414c827a81bf0224222882b00260a84628820d052e10346b3823501bd035e00a80f700f2063c12481d7126a209458190a8806b0054071807b01ee01e40c7801701a600c400c824903ae203c46488d3171a2ce447087bf10521e3c4e58d7f006a035c2458b3f03e20fcc0fa82250142065409c85a309761d3c1728004832b0d9c2888507091e0a7c0ca810882a7097c19582650bd6054a084c313173a3d22071c01501ee01e40c7824903ae203c4698829167e0722068c01501a204e400a80f700f200c410180e30976261c12440e3802a01e401881c901c603da068c017098e005407b822100f6172403c818f13ca200401881090606034412481d7101e05744588b030646246468680f10a9a1102068c76f002e14441fa841d01f6034404a4303898e03dc11085c9031e279449188d70a22034c4e58dc707e6318a071c18f0636038c4584259802a00da118c019046107666f9879b0e921d2c2ce825880f7073400a823b0062076400a80f700f2063c03d8917119a203c124407b802a01ec0c741d9802a07640504007800e10ea17ec00721bd0bd6003845085e3001c17842f3800e0eaa16fc00708d10b76003845285a7001c1ef42b5800e40aa154c0070e110a96003839e8517001c63c4287800e0b7213bc00718b509c60038f4484c7001c1314165800e0592137c00722c509860038e84849b001c8e74241800e1c4a11fc007232d08760038f54842f001c1a94207800e47620f7c00725910766003828a83a3001c8b041cd800e09da0e0c00704e106de003897a8323001c0c841b5800e) (ReplayFast.packedGroup 6 0x19b463580131b8a3df41db83071dd103363b7866d18d61584066882b0026008c58e866505420a141098164819b14443b7866d035616e4303850921de04dc0cb92828187033401b8009019a030c0ae834501a5030e06680f70012030c08080f10192063c820888d096a2ddc06940c3802a016c065876f019a034c07b851102da00c400c8617024a15ec87780c310120a8c08285eb024e235c08141279792238c245822504da072c31c89e705610496288816d00a21dbc4be84e3002602241f382a100822e2c0844045950229e40228a74823b03fc1b982e0802f047438082c9120e23fc5848b8d002d047650f9027149903d607a8a76819b033454080cd004a03340658b3d05f2241c47f8b09171a055450f410f8092011c0fc827f0cad040e087864e819b032c00480cd148a040c51e80451471040e0d9875312960be402d8a39167a24045f2810300a20472081c1b314722cf44808be50ea6252c17c8103023b28ec4ff84b5208643846638ec91369033600480cd009a032c17c87530dfe240448388ff12122f945848b8d184a118c91880dd1556048c277818081bb055480a40cd8196002402d85c9002a188406e817100a204740d781b7031a058c0d48701019212d44808d271792152c79780cc823b0be43a986ff12022424612923101ea025e04b8a9e81eb2e5c1a7904080a316e40d5876f0a2201443038dfd11e90376065800900b6172400a862101ba06dc0c680f5035212d4380890112122e5c5e48c25069206bc06481631f7e011c7978ff302ea033207ac1a109da1dbc2e482d302da03d487782a3020a1c042f589071612272c087c3f320b9037606580090ea6040c37f8901172e0374509829b153d03763a986ff12022e5c17c80dd041a4102081c05b0ede0054288816d01ea15ec877880905462cf447f8b8d020a17ac2ff91e70d662c841aa83a10426040c24c905c820b0ea41d28367042503d6288876f12fa3e2c272801308260a840208b8e81bb0be404b40cd8e0224246128901179203244a288cf055e0f4412788470f421f843f981a71f7e0772065c2df0011030e87782a30af6202408586f31c26179c209905c80cb06a425a8d27035d01863a98b3d15a632bc48388ff063e2c245c68b93092501360d08187031a011660d8774805701344a9802b14c900260e1806101ee063c00a80650cda016c050831b019a05c40ae80450a7a0fd420d81011012002409c8f470966030c0658037031e028418d8221003e1cc448b891111223c543f482ff21660fa2004c255031e002441680f50bf217dc0a6404580b60334211806100ca03c402280dd00ca01840c780f70142002441680f100b6033402281391f5e07d400a8037084619b43b781ab06de2ee4303820b1dd2163c1f284df1baa2ca2022c423031e03dc0508009105a0c6c00a866d01ea144408080c9055e00dc40f876f008a06ac17f860903ea36dc257835b0236091c97782f681eb111404a8b6d03e9037601b876f0465033603080a1002a0194336805b019a106c404905f006d0336032882b00c2063c07b8009105a0054336805b01e202f40fa909b0026063c07b8009105a005433684ad18d6108409c8faf03ea199411e866304160bdc2058135175607a459440bd914a020a030c1c300c101c63b7866d105601c40d680bc80e31dbc336882b00e202f640486e90dd612bc79140718ede106c1968193028d0186032805b00c201c451b8a3d03661d4c51a80150cda1dbc4ff86ff1202241c47f8b9717ca2eec5708faf1466286405e8a39177207c41058f07100a3ba414c81cb07ca312c59480d50296198a05ec7bf171a06cc3a980ab147a252c51d83b307162c2c5ca90790baa24cc35e8b2080e306cc3a980150b9213b44ff86ff11fe2e345708071008a28da038c1b30ea628d4519835b1ffe0ada030c05b00ca0184012805b00ca0334030c5c901ba01c40db818702b601840d48271031a06bc0b180c90e02240447f89091a4e2f2464587bf184a39d4797812706c101863808015035e06341fa81870cda241c47f8bbb15c23ebc0da8bb902c607c4105841f1e0e3ba40e5829907ca2ca40d680d5026a2f3c03040718ea62eb400a875301ba2f240048b6f14c6299c37f88ff15c21efc0388a4b191628745019253030644dc05e818880e3241c5dd8a630ede19b450e8bb903e2082c7748a03078e3c1c20f81bb0532072c24f8f0316521bc434881ad0d6601c206ec01501ea056c02281d1002a01140da8701031a10742e4890711fe21ac5c68ae11d8e020c07081f10a1e271c1f986b31056058c0d7874f02e2011c0fb8479139901163368c6b083a008c82380dd035603fc6d9804481eb1d4c5d680150b9219b43b780f5020a1d4c5f28bc9001210142778cc316de298c3c286ff0fca23fc4848b8d184a2f9c50e8fbf140504163a981d7175903d620e83f50a223d244f780950c0e4aa40d68d6281832bdc40440978352288c0608b3c80cb070c03240178c2e37b400b406580ca016c04b818f044203dc06981010142002444d88d7124600dc0ae8105027212cc1ff8feb01ea007c00c861718420a7467d8279044e22343f190b3108d04160c780f701420024491831b0202034c2e484ed003e006430b81050e9e03c406482af104a08dc40f4105831e0c6c110835d06be03c406482af1b9a)) (q (ReplayFast.packedGroup 6 0x1c044808c2b01aa09dc88640d5920e2c244358901185623fc01f81af02d6068430781b70b92063413b824104a208748628695037227643f6887b174e076a02ec05d14fe0174540805d038201042e486fd120230ac78c8053019e298402ec04100de03545368a9d000228ac3a98b3d12123094483886b12022f944b785c90ede080450880f315a64384395853d0ab6157420e831d0c120174547819f110231cc2678ba681ab01bc02080d514de1d4c06d40d58ea6035206dca9f0dfa24045f28e43145a1bf4483886b12022e5c61589730b92284c0798a9115a6011c1ea915b0aba206a014c4b50a9241046b780bf0051035637e89011856014c02085c900de3c6406780010c1e0ba45328d4f03962cdc53140cf8276033607980c98dfa2404615860f17ca051447f8ad30e560c445778cfa816b073437e890117ca07bc6868a6c80df02d403781a102b6058c06480cba2ea06d2064c025003b1dbc00e406f8ea601ba00ec0010a2224fc222801d208e0db42db897d0812119c2bb81e123850076000820105d2144449f90c31fc201ac00e84670422123a037c0cb0dfa2404615805311fe2b845c680b509da0324037802d00ee28b452d92a302f6020c76385a71ffe07cc072886f1dfa1dda064c8ff171a2404615851107ea138c1e380c92595032e05a80c3019a032c53040cd800202d406186fd12020ba403780cd109a2b0a066c6fd11fe2e3401689011856014c4838bbb02762e4c6e98a2b14221e9440a80cd06aa468c59040cd8002430c0f88f5b008e2a3a037c8ff171a241c584806e818714441fa84e50186138a065c957150204ec53f40778276374c52c808300ee18640fe40c981e6464c93d862b23462b6a061c41d088a03ec8e882f71a760fbc11c40b5808202cc04681cd0dfa2404615805311fe2b845c68907161202d45618a2b1d96296205acbe5039a390c05a8abd14b64a8c0a78f5d1be23ffc2ce8af8816b2f94721800514523b2c52b40b3839a06840e88e6e814f073409d8abd0b2e4a8a04ecfff13a502360e68a6f12a6292c5358a6d0c1e1bf4480890711fe30ac5f28b09171a05146f68df3029227d2020c04102b606840b58025043a073437e88ff171a370c3a5805b83e20d541774041839a1bf448088ff171a241c584805b008101f601f81cd157601962a1830080b701bc0008c2b00a62f940e682e901e6464c186805b0e562b0c55d831f063a37b42ab80e280b700040e6884c80830734540895714fe298453e900f1202241c47f8be516122e347218004807f0a9c000402d86be367a015ca530076294200ac5ad1c6d00362a48729122221442974009839a2a9c55e8a8d1b960ffc30b8d60800b2f947ae8df10e85000606582f9002a00b40008009000a063c07b80f1020204e464b81f4800b001401587530e8a061c0d481af036a306c8224005873600fc37f83810b46240447f8877171a1efc608907920ae0a047fe8deb001a0014077886e802b00b40008009002a070401f8257006e1c0c88288ff06aa1efc09f403f873604e40c38a3d14162a5c2a4926c802b00b400080150186016c065876f007e0dbc0d5808f0cda2ee4105858f1e062ca403e80410d9e198a01fc66d1056426c759810d0026102c24b91350c06182c3748167101100b600080150186002401f8065011a050c3368809021600b2046c03703820e0437e890111fe2f9451b802509de06040918a7880cb00fc00a80c30cda032c032837304ae11bc1708ee907ca03e2032c03f002a030c02d80010196057c33681c10ac2002441580130cca3acc256820b08162eac774902f00da027409980d50d2202e407082d906260c54032818f02721cac6f08ffc80cb1c0c48988ff176a061a01fc0c3002a1584000800900b61dbc05981ab019200fc1b5833902fd00fe00a805b0012030c00080b30192029c00a805b0012030c00080b30192084c03286ff11fe2e34570803f011a1acc066408d83560234047876f0ac219b405a857b019e1a44489831507520e8c370819b15ed033e336810b1e06104413540b5901202d2066c0db12c22b6c53340c98356023c3b785610cda2ee416f820b11ea0f7477486cf2426198a059c05b0ede00540618561000219b4065833907ba20242bd81ad184e041400986e11ede2bda053c0f1014204e408981f480cb1d4c0e8802a807f0744130402b8ea6061c0d788bb036900060008037002a016c0618009000200ac0e08a370dfe24044848c252462070407a8024805719b42b0851113de00ac04685b90a12065c0c590db007e033c0f190ef090e01b416f8169021100fe3368f03026e1b72015c66d0a2227bc635882b00262c747be82df0056202435380d5090d00ae336902d1ebe19941428f030dda07a413385fd0211000600a80c30cda31ac004805b0ede0334081808d035616e4000810101e2063c07b8549202203240509041011222446418917005600c410980b30e61000602d8009018600540668001129606cc51c8a3b0ea6152425a86ff007e240447f8b9717ca00e4394825319f6187c42c4001802a040c2dc81ab011a03343b7866d18d600040448c83088e00ac10980a7062a0cb419c84af1c5e0194404872480cb00fc032402b81fe36cc07e4001802a03342e48621005606dc0ad81a9035e00040b1402b8ea600aa081c0cd0ede) (ReplayFast.packedGroup 6 0x1940878f5b14fa0fcc326851118c6236a002c009150202b40028b3d12022e5c0148b3d11fe2e344838b091202238c5f28b97013a172400280090382012478689650d6a185c3c7906d0b5a29dc200827d0f0e10145ca8875092610dc34340ad813a172427680498012070459e890711fe2c245c68f0d0c2e1e3c8368ded0585001604e8005016a00240e08a810dfe23fc5c6890710d617245308b9314f2287c5028a7512ca00541ff8048813b0024540800903822cf4480890711fe24245f288e316122e346128f0d24621ad430b89cb0f1e41b46f68a7d14ea061413e80ad07f21e1c03f87a510ea204465e8437037e1a1c34d81bd1eba08b2034c2d50339019e25d8aec80130b7c004815b0342058c0658001000a00240ad8069013a068410080d1010a06345c0818704e2019a04ec1a102c6073410b890711fe2c245c68ae11d9606d40e681a1043a1d2c02d878e80d306840b1803b111e06d2033c701080623fc84f8290807700ec04e80ce80130b7c0044057800201a403381ad067a0a4a014cc0912bd0086000876f05d20804719880917020f9c2bb91f309d211c404384390c86411c15e83a3074206ac02b4009800a02cc0148753167a240447f8be5171a2b8400480210b9201bc06b80c90662379458584b307161d4c00a803501561af42ea40d780021dbc1fa80d7101202348f981e507ce366c5999127054609b411780db095a004c21190d481b71dbc24283350c05023606b80d51012036c00083e707ca18e404640db80020fd432184e916ea021c257842f0771035e00083f5035a0cf406c816f09d23d941f640d58e2a000201ac753164202ac49940218ea602cc59e88ff171a00248ce8909184a00d4014400980022cf447f8b8d01661d4c00280090ede080401d80d110122e0420182910b2210842118749208e004c35982a10422008414b40d180021dbc1748069035a106c7f08193208d00ee000820105d238cc1fa880917020f9c8f9847105da13a2004c005016600a40678b3d12022e5c0688c09001200ec2a980611555034654b8a9b1a723822067c00105d238cc5c083e7089e0aaa059c2df0165032654f920524ad02ce59e88ff0ea600a427680c90b9200e40598b8d120e2c240028085019e293c35a84a101a10216000841d05d208040428d4f00c632940f3825515ee2e0475380cd885e0bda064c0b3167a23fc5708b8d12022f940148753000a03240668973157a2a7c9518a5b1eba37c44e7859d1ffe1e940de40cd8166001401480c9167a24246128035a4622cf447f8b8d0ea62e4c4808be5006a0d42064c0010ea60ba40648a91157a2a7c5168553195e0c5484582bf0176072c3838a12819300041748b3d120e2c240648063194a0f8c21790ff078903260008b3d11fe2e343a98b93121230944838b091202238c5f28b81028648c403086b51b8e41b4055849304ea0bec39540b385be02ca035c0010a2224fc4a4806b17020cec0f3876f10120a8c7b0826d042a48ec0ac8b75091e2ca4270897d132a1b8a032c03f00c902ce59e88ff171a00a43a98005016a02cc55e8df112022f947ae8ae1107202749518a5b0b3a0d6c7ff8eed015a274a05ac511083a030c1fa8f8b09ca141c1688412816700140148b3d121230943a9923111fe13b404e80b30072295a059cb3d11fe2e343a98b9312022f9401acf5d1be2176401a886e814700fc0ef8fa4813b00041748e3310120aca046c087247500a63a980d6800b00a4012802914fe00a4540802903822cf447f8b8d0c1e241c584890118562f940a280531e32023409d80050d260322046c02914c101ee0da805da3c606ba020c6fd120223fc278887880530104014807a80831d4c020805d158629b452c835b15ca28aa03bc59105210176020802900ba01dc5378a5b025a2aaa03bc0290082017437e890111fe30ac3df80530276039a02ec041005201745378a5b1556467c509405d80ba172437e890118563c6402980cc80df00e4529405d808200a404686ff11fe2e348ce80290dfe23fc5c686b5013101060148041158629b4554896f00ba2a7437f84b3120223fc5f28b8d1bca2e4c05580a280bb00a4020805d1552168c8d188da80bb00a40208aa914da2b0c02e86ff120223fc5f28b8d1726259400a8787116a41bc00085c9098e0ba40798fe115a61cac224831f0abd01760148aa91576468c704404180020ba459e884d120100a6020802902b61c040da81a111fe2b84765816280531d4c014804100de13b40d0815b02d602cc0d481b50c1e172437e890111fe21e425a803880530104276809d0b9200a45618a6d12de296437f890111fe2e34570807700730d6c5c68ae100ba268a014c09d0b92010403784ed016a25cc5378a9f0dfe240447f8b9717ca033c72180290071033e5378a5b06b62e3457092a300bb3ffc605805c816b027459e89011e3202d42e48b3d120230ac0298f19019d02d601f8c2b0c1e2f940a2805300de29940798ad30e5615744ea40a7807e410c37c9040813b010437f88ff171a49c437f8909118a23fc5708b8d12022f94020806f014e29bc55e8a5b153e390c2a98f5d1be6053c3de809c814f1bfc47f8ae1171a241c584890117ca30ac020806f09da183c1938733028a37b405a80a7000a295c582805da0321eba020c06f008201740d0816b0352))) (q (q (ReplayFast.packedGroup 6 0xfc42834003800e05ac0ad8005031a1bf448088ff1856238c5c6809b0e96302c04e808d00fe17241fa81af04de26ac35e83c707a60f2c27184e905a602ec00a878710ea0a3c00182a480ff00fc0b586fd11fe2e34605874b15c2241c5dd890111c630ac0db8647033a37c4624826f1626122435e862d07a60f2c3f6807f0f0e21bc3fe8875035e0a3c113822b13a2076c3bb8f07076a081204ecb8d1782415c0ce818705a6007407581b4813700041aa81d105d2430c5de820b01c2245405d82a4811b001c37e8909184a23fc0ad8005011a17240d7809b036a478c01c409b800206bc1fa876f031a0ba400e82db02c6245405d82a518e60266070819f03260d32046c0070dfa23fc5708b8d120220e40ad819d1be202340da81d115b63b1c6058fff0cf6212401e408d8002001c0ad816b031a1bf447f8b8d033a37c44848c25120e2eec0db80050d2a1a5c08f816300be02340c3823f18920a041aa89d1218607c478381ae811b06740ad8009035e038402381a3022d017e41b893301dd002602f81510059001e00381c105be023404c89130dfe24045f2872902ae2424612890710d62eec004800711fe026c2e48621246229840558a75143e281453b80470ab6211c3ce881710fa1fc45d380a30992187c67d409b800e32741bc40998002002404680050cda318405a80070d22355492380990dfe23fc5c6809b1b563554336874b0d663ef44e383071c8e083a04dc66d016a09547818d550232108c05982f700da0f8c17e4099832239c2046c2df00020014004866d016a158403680d9087a13a41f286ff12022f9404681e51eca3704781408d826a02e497382f71ede36840cc905280e71e7c3f28272800f1d4c003406f8cda18f4923808c800f0b7c003400f80020ba404e836f0745001e00086fd11fe2e344808be500120014336806f18c2001c569872b0a7a0c54007876f005200ac08680ad038e20240d686070c1a16443708955074900ae336841d190203e404682f7026a2022014c0f70089003e004800511fe2b845c6890117ca07bc007826301062b6c0f886b3138d003e00090590e560c5433682e90162422c007907f051a026c95580bb039605dc3838355189228a2003c6fd11fe2b845c6890110722e5c0378005001219b4348863d078e491c0468073019632bc18f800f000e00a40158099037a0d6c763867b0fa600f2003c001001e19b431e924718c231ac2628c8102fa3b8c2668006801f000433680b505d2003c06140cb8d2219b431e9247011a14f439380c304c60d6c8f88ada81870004336863d248e3184058809d2116489c17b8f6f0b8a06641a6409d800219b431e9127191a0f8c1cc86c3013a20aa058c00105d2024e635890b012501ce37e890117ca254c53281ef080a1a6c039408d8cda18f405a876f038e108c0d580b31c5e01b2039c03f0dfa24045cb8caf0df21362037c00500120b7c02cc0010ac2449c33680b500da03647b2808d087a13a427283e5026a050405c8c6b0a06131201ac0f30e022404615808b1212309447f87bf24f6286c5008a4f14b2294c1e587bb0956073c1b0403389ca138c05d83c713562a3c5158c73142100b600082e905c62ef4287836f1b4d002600481c1005a2eb40798c2b14ea29fc2f98a76805b0b7c00481c101e600b437f8913120230ac5f2830d011629fc29e84c70c2226ac03983c70b920aaa016c4c7001213b401980c3005900ce07981c115a61bf44808be50e56055c615808b11fe2e34530831d14fe29f435780f4805b298400481c101e61bf44808be50e56036c56940098ea6039c079800500b21bf448088ff18562f945c6808b00121cac18f831d006600d42a4854d005a2a5c0588836806b039c01986fd120230ac5f2800901e61cac18e831f011623fc5708b8d000a016429e80cb0b9201140378015019e10145858034808b000417482010522108c210834a80671bf44808c2b01e6022c00280e700b203f42a18033008903f600280e70dfa24045f28c2b001213b402c853d0196172407b80f30dfa24045f2872b185623fc01c80db149e29641ea927a81f31dbc64092e7095e119430481ab20bd03de000841d0ede0ba41008609035620ac07b80931fc20fbc83b40f7a2aa1202065c0f30dfa24045f2872b063a0c7c615808b11fe2e348c590590c2232a406540f5823e37c441b83bd01df12243a540e785be1d4c0798701120230ac04588ff15c22f94263891300120c5406480cf81e62b4c06d80cf0485038e20e83f50a223d2432f809481b70c7407986fd120230ac04588ff171a055c0678a59254a00e46f986bb0d7a155c68340cf863a1bf447f8b8d120230ac0ab8611019701cc8018df1023e00d641b84890069032600082e92382422c0e580bb21522a3c515870714210026079808b061a1cac0ab8a6d0c22400c0044033807e24045f285490a9e15345438a65153a00cc5114043839a010c54d40339c8600ca05ac5f1000102ce12a8423052902b63b781ab08460b2a015c02b14ad027607c834c8137283c87d8a0880c3000463584c4809301ac0c3404581362822004c03f14da05144ea4005800a0024012400580122a040028009008a29844ab828b00c10116002800903822cf447f8b8d1ba6241c584886b1776307c5308957008a287c53a802d172601fc502881d008e) (ReplayFast.packedGroup 6 0x281450f8a7500ca201453e81f121de028c3348fe3070e13a2026c003008201fc04180b300c602bc627404380a6005c001802f0082009c37e88ff0f7e19b401680b5008601840268c8118d6022404e80758b1a0bf40998809038d018633680b50006010403f83670166018c913858c80a700bc00b80270dfa2424612923111fe1efc60f8065000601043368561016a01b4041807b00ba013c1ee80c50c7630ca027c0410cda02d42b0806d00f602ac0418061190240bc027813301350116001866d0ac202d412d808d00da01ec022404d952e282404f8a50807b02cc03183f6804714440518022802f00f400182f9002e2a0201ec003007a00b40e1403d80061bf401e81c3009a23fc3df8b8d120e2c2400182f901ba0f0c2d18aaa809b000c0178097007a070c01080df027900f637e802f012e24246129231120e2c24035803d004e037c944403d80d6000c0268041183e00ec053807f0166030c0e580bb0e0e00f2026c8ff171a241c584800305f20764509402f805e01340d4816b0252009a026c02f004a009c026802f04de06bc0b18053036a01d40c6870111fe24243df8c2500fa027c0c3407d808e1dbc00180410a2201441418013184e067c08b8c7301c202ec284829f1e9101d6017816b035e06dc0e6819d00fa1c042cb8075023e240447f8909185623141dd809880a7000c01a80528133075435e83630f5226440e789b119f501360178025004e00bc10e807d009a022e46a8206809b0074026407d805e2e640ce402f8ea600ba029c003008201fc0538367189e2d3c1e740358082020c03f80a706ce313c08e8b4f0626000405b402f81e600bc00182f90dfa2b4c4808c2b17ca022c3958157004e153450f805314fd00be00182f9005e1bec4808c2b17ca03cc18689130116055c013802d0a9a2a740298a22806701fc00d402f8006010417c80f300fa172401786fb1226240447f8c2b17ca1efc04580c9061a14f40ab80270a9a02641278035017613a41e3927b065e00ca01ac0f31226000c17c86fb120230ac0458be5061a055c2a68099049e23fc3df90a9006a00ce508809f155100be017876f01e6000c020851100a20a0c00986fd15a6309c48089090a7a067c6158c25006501f6079800305f21bec4898901183e30ac5f2808b061a055c0e1854d018601f4029c1d5013100be0138753232603cc00182f90df6244c4808c2b17ca238c029830d0a9a153c017409780060be404b40c59c7609a2061c065145100b637d890117ca15240168728805f02640a282451586468c245402d896a152400182f90df632bc6b5890104a600bc22d802c80030ae4000404b8096000201fc03f085103061008000809f013c00040b997020002059d08b000102ae7b28000814f470400040a59fc20002043c0870001028e49f8000813b3184000409ba532000204cc03f13a9025642680008127454c0004091a24e0002031c06300010236840800081072fa40004081977a000203fc2e9000101ee06c800080e70afc000405d858a0002022c2c1000101061948000807b23fc5c689071612000c17c8a2102aa2a42016cb9717ca029a013c1c30005008e28889488037000400e83db011e1b0c20785b70046338c5bd802c802b108404840098ede14441fa80c512fa31a4271400787e236fa002c799257a01ca001c00702b6005400181b500ba061a001c0050006001c0ad87510382073400a801b05be002200dc18700f600040c3818d02d61c0447f87bf171a241c5dd82e902c6006c1df84bb0b460d047fe8d6f1b2e06bc023827f06ed006e000816305d206343808909184a24045cb801b07ea06bc16d8047122a02ec63980990229006e0c381a9008a09dc01340158006001c3ab81cd03821d440ad8005002a06d40e8801b0cda320416f8001031a058c33680b500b2107412a8c61164e06bc38080610396011c48383f3177621ac2128223093e0a6406086f2803706340db816b0e02240448388ff172e21ac5c68ae101063b1c070803d02c607dc0d78e5d01ca011c02081a904ee12d400d8879174e263443e40418a221424285859107e61d3c212847b139900f60c684ed083a025428782d307e606a40d782771e16058a00ac00105d21c04480890718562e5c43580150cda024a00ac163003a06bc0d4818d02d609dc78583f3007a0a1c00d80c7002900f600080f701f6100c12a85fb224e0a8c3b94039800200e40c385a30e0623fc5c687bf0c6e1d3201cc03922aa21841aa874b17821acc098819c807300041748bbd218603840f882a519a20bca001c2df000e0014001815b007206d40e88025036e01640b181a90dfa240447f8839171a2b846058adb1ffe40640418ec70f3e21bc0f987d9134200f43428cfa807300140018007004a002633680b500b206a40588187082a067412a80288007001c012800702b6001400181a9001205ac0c68277096a388c3808901172e0a1c57e8cc7120e21ac615801584ee06340b581b7035e02fc0b18ba710f621f44de83c1108e094459b400982d606a438088ff120209dc00485c9002a06d401c8611008100560008b9705d200a429e84030552136489389a6801306a40c6870111fe241c4358277002a00241c681b4802b06745c6816b036e061c11f8c49014a2c2c4c44009831a002407f81af020e058c78583f30102)) (q (ReplayFast.packedGroup 6 0xc0108009000a19b400081010aa6070c05880a1006207d41ad90fb178e245c359882f01790016010800300f2000408080050a920aec7018893160600644d54005800600dc00180f1000204040028139096600440fa820303864a0405040058006001c2e4801103ea01e40008101083a057415d80f10492011c01885f3119223445708c250b2a3c2c78483f308ee048428780e1022a031c002401180060004004807f000e006c09c82c70a7a00a2003c0210006000415d81cd047601e48b681008003000c01b8003001200042b0866d016a01b400b8059012202ac05981f5000e008c87781ad01e204e4274816f02260f9409980a0800f000c00480010cda005c2b08091015602cc0fa80b500da01640e680f1000e04e40a080ed0226139444580a102c20d542c640078012000402c804f05bd000600180370042000c008800701e201e43b7804102ba005400081390b4612ec00981f501da342c44d88a318561f441248047022a02ec846805c80270104004807f06ce029c16d83a1054607aa000c0110012001c01982830a22014404480130146007402582350001007620683950a1500560e18006802300940108003000e00440fa81cd047601e401882030386373c5759139122e1aec35e8923119a37cc3d487e9136209240e790a88023000c0038037008201fc1b38c4f014e070c5a78035079d001e00180370006092400380a101e201e40ae8047002207d41ad8015027203b457f811309ea20b400c83f5017630ac27483c71355005600880070ede0b7c0714011800e002403f801b05b6024c04382df018200241fa801106da411c00a86c3081610fc24e4011801201fc00d8081014a1de487281990199001e0018037000609240e6823b014203c403c800703ea00740088dbd02710076010802506b6165c4d18925124620bc5f282cd059e1abc7218f5d03e6039441b879d136226f473140118006008401284ed01e209240fa80a106b601e4263801904060574144801d122e233441787e913560b3c38783b101ca004200ec02106b6390c7ae801d124a233441787e9215226ac16783b101d10076012835b181637cc02f4007800609240e6823b014203c4004807f000e04e416d8093017605740018021004a01e4023807f0406025414487c910ce248c7b48c4906aa0f5c040891701c2233408881d5034624ca003c00900fe0f6c04786c3081e338c04991d1010e0b7c1f88007087e137417b4019800600c2004c003006e000c00480d30436000c004801901a6185c00e8249005a040425a8027005e010403f8083007900b600180370042000c00e800901a600c400c8aeb047601ac10d402785be00260e18003006e000c004813901a6092400c8617005a04042598027039a00e401740278006002409c802d020212cc0698617003200c40508027047600e40fa835b245100e6001800902720404259801d01a6034406080b902ba100c03b8d78805b000c00c801d04920284069803b03ea0d6c0fd892b01ae0732004c003006e070c00180d3003a092401c81cd00120284042802d03e900e60e180030012007412480d3014200c400c80270476021488c81f4804f000c01280210c2e04042a990fb178e246448888e7171a1a242ec822b1312268477b40098012073400e803b0386000c12481f501a607ec050835b003224aa00ec003006e00840018027003a0112017cbc303e900760018027005e00e402180030042034c03c824900821dbc307801d0a2200c400c81f51afe235c61588e3215226cc34481cb078e089403984e321de3bcc0a98089071212b470b4039804e00e40018021008b034c03c8101096a152400181012446057201cc003004e00e4021c1390976168c00180d300f204e4307815d003235e201cc003005e0284069801d03ea0d6c8048248805f0084001802700f208ec0e685430b2e000c01080191ab100b60fd835b00322c32013c003005a009c0698031003209240018021004a01e407881010b92183c0ae82bb213a17cc09588c911a22ce447085950c362c7c78489d9089500b60e18027000600840508009027203c403c80d304920574023803100320b9c7a988d711ba2c24471859509162c7c1148475089a21cc49387e2804f070c001802703ea02840e6823b01a609240018021004a01e40ff81fb06b62bec495882d105e1afc6158be5124a3eb43578f5d1be22be2013c0030142000c01080d300f201fc0e68019012a235c49190c500b641b2012c00304410086001818e802f01ec06a4003802e0084016870111fe1efc4838bbb005e00e4012866d016a06d40d781a9036e000c0208163004e027c0548187033a31ac640876f01122c9c0c6809d0396163471582fd02660a6441588090dd500e600b808b005b005c0178021009a0092010c02f004200b4022802f0042000c020866d0ac202d4036804f00f60f7402e863b09ce13a42bd8140805b00b400b8021005e000c0e1803900fe0d9c0e6856101490086010802d802e0092010c017034206bc017800302c600b40e6802100d606d40c6818700ce070a016c017005e058c0d08027005a06d40fd821d049a01a42d18048805b009c00b802f0042087403440178ea6005c0218027005a29da00bc043004e1bf44848c25005e005c9188c1f0cda02d42b08003011a01b403d805d0396) (q (ReplayFast.packedGroup 3 0x4e425980070ede0024002866d016a09540378809035a0b2c07880ad0b22348403880a0801f0034003876f00120014336800100fe030404e80571012071c0d5800e801b001c00480050cda02d40008c6b0066320404e800d05be01040448074801b000400480050cda001c04e8033016a09540154007800600940108001020208ec2a98009000a19b40e6800702720bac25981a5007e345c44d88c111220a0483c8e35129a074c20b8054800f000c01081cd0002040411d85530012001400384b505ba165c00887cf21f6003489c80bb122e046c46088910bbe380c0cf83c71aaa202416f832d02dd0046001801e800f) (ReplayFast.packedGroup 2 0xc01b80210006003c01881f50002040400681390966092400285490b4605740788047208a03b46908af1175e226c44f80a1017602fc5cb8be510ee4bdc5dd804100ba340485987310a5e14b435b81cb075e05cc219824b1e6e002a002c003001e07d40008101001a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h25 h28 h32 h44 h52 h53 h58 h59 h63 h76 h84 h100 h120 h122 h125
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3509,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,(R Z4017 u76 76),Z921,Z921⟩,Z1760,Z2479⟩,⟨⟨(R u71 Z301 71),Z3696,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1130 7),(R Z4096 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1974 7),(R u53 Z2710 53)⟩,⟨⟨(R Z521 u76 76),Z3859,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1442,Z2203,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z703 7),Z3941,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1615,Z2372,Z3324⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z976 u28 28) u52 52),(R (R Z4036 u84 84) u100 100),(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R Z1822 u52 52),Z2541⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3722,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u120 Z1198 120),Z4120,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z2016,(R Z2779 u56 56)⟩,⟨⟨Z592,Z3881,Z592,Z592⟩,Z1499,(R (R Z2275 u76 76) u100 100),Z3172⟩,⟨⟨Z746,Z3957,Z746,Z746⟩,Z1635,Z2393,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1060 6),Z4055,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1901 u69 69) u117 117),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z428,Z3759,Z428,Z428⟩,⟨(R (R Z1318 u89 89) u122 122),Z4145,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u57 Z2081 57),(R u63 Z2824 63)⟩,⟨⟨(R Z632 u69 69),Z3902,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1522,Z2331,(R u63 Z3219 63)⟩,⟨⟨(R Z814 u25 25),(R Z3979 u76 76),(R Z814 u25 25),(R Z814 u25 25)⟩,(R u65 Z1673 65),(R Z2431 u127 127),Z3424⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3647,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1095 70),(R Z4077 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1938 70),Z2639⟩,⟨⟨Z474,Z3801,Z474,Z474⟩,(R (R Z1371 u89 89) u123 123),Z2161,(R u120 Z2901 120)⟩,⟨⟨(R u70 Z668 70),Z3918,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u63 Z1552 63),Z2352,Z3303⟩,⟨⟨Z876,Z3995,Z876,Z876⟩,Z1724,(R Z2460 u44 44),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3515,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z937,(R Z4021 u76 76),Z937,Z937⟩,Z1783,Z2485⟩,⟨⟨(R u71 Z309 71),Z3703,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1146 71),(R Z4103 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1979,(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z528,Z3863,Z528,Z528⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2219 u105 105) u123 123),Z3097⟩,⟨⟨(R u71 Z714 71),(R Z3945 u84 84),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1619,Z2378,Z3331⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3570,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u53 Z1019 53),(R Z4040 u84 84),(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1852,Z2560⟩,⟨⟨(R u1 Z373 1),Z3737,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1286,Z4125,Z1286,Z1286⟩,(R Z2036 u56 56),(R u120 Z2793 120)⟩,⟨⟨(R Z602 u5 5),Z3885,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1508,Z2289,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z769,Z3961,Z769,Z769⟩,Z1639,(R u63 Z2398 63),Z3385⟩⟩,⟨⟨⟨Z163,Z3608,Z163,Z163⟩,⟨(R u6 Z1069 6),Z4061,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1905,Z2606⟩,⟨⟨Z437,Z3775,Z437,Z437⟩,⟨Z1322,Z4155,Z1322,Z1322⟩,Z2122,(R u120 Z2886 120)⟩,⟨⟨(R u6 Z641 6),(R Z3906 u84 84),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1528,Z2335,(R u63 (R (R Z3232 u59 59) u61 61) 63)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3983,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1695,Z2435,Z3433⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3654,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1102 70),Z4081,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1947 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z480,Z3808,Z480,Z480⟩,Z1402,(R (R Z2168 u105 105) u122 122),(R u120 Z2906 120)⟩,⟨⟨(R u70 Z676 70),Z3922,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1562,Z2356,(R u120 Z3307 120)⟩,⟨⟨(R Z892 u84 84),Z3999,(R Z892 u84 84),(R Z892 u84 84)⟩,(R Z1741 u100 100),Z2464,Z3483⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z947 u84 84),(R Z4025 u76 76),(R Z947 u84 84),(R Z947 u84 84)⟩,(R Z1794 u100 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u71 Z313 71),Z3710,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1153 71),(R Z4107 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1994 71),Z2753⟩,⟨⟨(R Z549 u44 44),Z3873,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u125 Z1470 125),Z2250,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3949,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1624,Z2382,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3577,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1032,(R Z4046 u84 84),Z1032,Z1032⟩,(R u53 Z1864 53),(R Z2566 u58 58)⟩,⟨⟨(R Z391 u25 25),Z3743,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),Z4132,(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R (R Z1293 u25 25) u28 28) u58 58)⟩,(R Z2059 u100 100),(R Z2804 u117 117)⟩,⟨⟨Z610,Z3891,Z610,Z610⟩,Z1512,(R Z2300 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z787 u76 76),Z3965,(R Z787 u76 76),(R Z787 u76 76)⟩,(R u1 Z1649 1),Z2409,Z3403⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3620,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1076 6),Z4066,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1915 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z446,Z3782,Z446,Z446⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),(R (R Z2138 u44 44) u58 58),(R u120 Z2891 120)⟩,⟨⟨(R u6 Z648 6),Z3910,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1532,Z2340,Z3264⟩,⟨⟨Z854,Z3987,Z854,Z854⟩,Z1704,Z2443,Z3439⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3661,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1113 7),Z4087,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1952,(R u120 Z2678 120)⟩,⟨⟨Z493,Z3833,Z493,Z493⟩,(R (R Z1422 u76 76) u84 84),Z2183,(R u120 Z2910 120)⟩,⟨⟨Z686,Z3926,Z686,Z686⟩,Z1571,Z2360,(R Z3313 u127 127)⟩,⟨⟨Z898,Z4003,Z898,Z898⟩,(R Z1745 u100 100),Z2468,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z972 u28 28),(R Z4032 u84 84),(R Z972 u28 28),(R Z972 u28 28)⟩,Z1803,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3716,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1163,Z4114,Z1163,Z1163⟩,(R u71 Z2003 71),(R u53 Z2761 53)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3877,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1487,(R (R Z2271 u76 76) u100 100),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 Z730 71),(R Z3953 u32 32),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1628,(R u63 Z2388 63),Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3591,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1054 u69 69) u117 117),(R Z4051 u100 100),(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1879,Z2583⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3754,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1307,Z4138,Z1307,Z1307⟩,(R u57 Z2074 57),(R u53 Z2819 53)⟩,⟨⟨Z619,Z3898,Z619,Z619⟩,Z1517,(R u125 Z2312 125),(R u125 Z3194 125)⟩,⟨⟨(R u1 Z795 1),Z3973,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1656 1),Z2415,Z3415⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3635,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1086 70),Z4070,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1923 6),(R Z2620 u59 59)⟩,⟨⟨Z466,Z3787,Z466,Z466⟩,Z1354,(R (R Z2143 u44 44) u58 58),(R u120 Z2897 120)⟩,⟨⟨Z656,(R Z3914 u32 32),Z656,Z656⟩,Z1546,Z2345,Z3276⟩,⟨⟨Z863,(R Z3991 u100 100),Z863,Z863⟩,Z1715,Z2451,Z3446⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3684,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1122 7),(R Z4092 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1967 7),(R u53 Z2703 53)⟩,⟨⟨Z512,Z3840,Z512,Z512⟩,Z1428,(R (R Z2194 u44 44) u59 59),Z3052⟩,⟨⟨(R u7 Z695 7),Z3934,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1584 u127 127),Z2367,Z3320⟩,⟨⟨Z905,Z4011,Z905,Z905⟩,Z1749,Z2473,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z923,(R Z4018 u76 76),Z923,Z923⟩,Z1763,Z2482⟩,⟨⟨(R u71 Z302 71),Z3697,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1139 71),(R Z4099 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1976 7),(R u53 Z2712 53)⟩,⟨⟨(R Z522 u76 76),Z3860,(R Z522 u76 76),(R Z522 u76 76)⟩,(R (R Z1450 u25 25) u61 61),Z2205,(R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨(R u7 Z704 7),Z3942,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1616,Z2374,Z3325⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z4037 u84 84),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R (R Z1823 u44 44) u52 52),Z2547⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3724,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u120 Z1204 120),Z4121,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z2022,(R u120 Z2790 120)⟩,⟨⟨Z596,Z3882,Z596,Z596⟩,Z1500,Z2276,Z3173⟩,⟨⟨Z752,Z3958,Z752,Z752⟩,Z1636,(R u63 Z2394 63),Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3598,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1063 6),Z4056,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1902 u69 69) u117 117),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z431,Z3760,Z431,Z431⟩,⟨(R (R Z1319 u89 89) u122 122),Z4147,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u57 Z2083 57),(R u120 Z2838 120)⟩,⟨⟨Z633,(R Z3903 u76 76),Z633,Z633⟩,Z1523,Z2332,(R u63 Z3220 63)⟩,⟨⟨(R u65 Z821 65),(R Z3980 u76 76),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1679 65),(R Z2432 u127 127),Z3425⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3651,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1097 70),(R Z4078 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1940 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z475,Z3803,Z475,Z475⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2164 u105 105) u122 122),(R u120 Z2902 120)⟩,⟨⟨(R u70 Z670 70),Z3919,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u63 Z1553 63),Z2353,(R u120 Z3304 120)⟩,⟨⟨Z878,Z3996,Z878,Z878⟩,Z1725,(R Z2461 u44 44),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3517,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z939,(R Z4022 u76 76),Z939,Z939⟩,Z1784,Z2486⟩,⟨⟨(R u71 Z310 71),Z3706,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1148 71),(R Z4104 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1988 71),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z529,Z3864,Z529,Z529⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2220 u105 105) u123 123),Z3098⟩,⟨⟨(R u71 Z717 71),(R Z3946 u84 84),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1620,Z2379,Z3333⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3572,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u53 Z1022 53),(R Z4041 u84 84),(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u53 Z1855 53),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z377 1),Z3739,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1290 u25 25) u28 28),Z4126,(R (R Z1290 u25 25) u28 28),(R (R Z1290 u25 25) u28 28)⟩,(R u120 Z2040 120),(R u120 Z2794 120)⟩,⟨⟨(R Z604 u5 5),Z3886,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1509,Z2294,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z775,Z3962,Z775,Z775⟩,Z1640,(R u63 Z2399 63),Z3386⟩⟩,⟨⟨⟨Z164,Z3609,Z164,Z164⟩,⟨(R u6 Z1071 6),Z4063,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1909 6),Z2610⟩,⟨⟨Z440,Z3776,Z440,Z440⟩,⟨Z1339,Z4156,Z1339,Z1339⟩,Z2124,(R u120 Z2887 120)⟩,⟨⟨(R u6 Z642 6),Z3907,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1529,Z2336,(R u63 (R (R Z3233 u59 59) u61 61) 63)⟩,⟨⟨Z845,Z3984,Z845,Z845⟩,Z1696,Z2437,Z3434⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3656,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1103 70),Z4082,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1949 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z481,Z3817,Z481,Z481⟩,Z1405,(R Z2169 u122 122),(R u120 Z2907 120)⟩,⟨⟨(R u70 Z677 70),Z3923,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1563,Z2357,(R u120 Z3308 120)⟩,⟨⟨(R Z894 u84 84),Z4000,(R Z894 u84 84),(R Z894 u84 84)⟩,(R Z1742 u100 100),Z2465,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z949 u84 84),(R Z4026 u76 76),(R Z949 u84 84),(R Z949 u84 84)⟩,(R Z1795 u100 100),(R u57 Z2496 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3712,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1155 71),(R Z4110 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1997 71),(R u53 Z2758 53)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3874,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1475 u89 89),Z2252,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3950,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1625,Z2383,Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3578,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,Z4048,Z1035,Z1035⟩,(R u53 Z1866 53),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z396 65),Z3746,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4133,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u57 Z2067 57),Z2806⟩,⟨⟨Z612,Z3895,Z612,Z612⟩,Z1513,(R Z2301 u61 61),(R u125 Z3186 125)⟩,⟨⟨(R Z790 u76 76),Z3966,(R Z790 u76 76),(R Z790 u76 76)⟩,(R u1 Z1650 1),Z2410,Z3408⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3625,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1077 6),Z4067,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1918 6),(R Z2617 u52 52)⟩,⟨⟨Z453,Z3783,Z453,Z453⟩,(R (R Z1347 u28 28) u59 59),(R (R Z2140 u44 44) u58 58),(R u120 Z2892 120)⟩,⟨⟨(R u6 Z650 6),Z3911,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1533,Z2341,(R u63 Z3265 63)⟩,⟨⟨Z856,Z3988,Z856,Z856⟩,Z1705,Z2444,Z3441⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3663,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1958,(R u120 Z2684 120)⟩,⟨⟨Z495,Z3835,Z495,Z495⟩,(R (R Z1425 u76 76) u84 84),Z2185,(R u120 Z2911 120)⟩,⟨⟨(R u7 Z688 7),Z3927,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1572,Z2361,Z3317⟩,⟨⟨Z900,Z4004,Z900,Z900⟩,Z1746,Z2469,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z973 u28 28) u52 52),(R Z4033 u84 84),(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1806,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3718,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1164,Z4115,Z1164,Z1164⟩,(R u71 Z2004 71),(R u53 Z2762 53)⟩,⟨⟨Z580,Z3878,Z580,Z580⟩,Z1488,(R Z2272 u76 76),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 Z732 71),(R Z3954 u32 32),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1629,Z2389,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3593,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4052,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1880,Z2586⟩,⟨⟨Z421,Z3756,Z421,Z421⟩,⟨Z1309,Z4140,Z1309,Z1309⟩,(R u57 Z2076 57),(R u63 (R u53 Z2820 53) 63)⟩,⟨⟨(R Z627 u69 69),Z3899,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1518,(R Z2324 u105 105),Z3198⟩,⟨⟨(R u1 Z798 1),Z3974,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1659 1),Z2419,Z3417⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3641,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1089 70),Z4071,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1924 6),Z2626⟩,⟨⟨(R Z468 u76 76),Z3789,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1356,Z2154,(R u120 Z2898 120)⟩,⟨⟨(R u70 Z661 70),(R Z3915 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u63 Z1547 63),Z2346,(R (R Z3290 u32 32) u56 56)⟩,⟨⟨Z866,(R Z3992 u100 100),Z866,Z866⟩,Z1716,Z2455,Z3458⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3689,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1126 7),(R Z4093 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1968 7),(R u53 Z2704 53)⟩,⟨⟨Z513,Z3841,Z513,Z513⟩,Z1430,(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z697 7),Z3935,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1585 u127 127),Z2368,Z3321⟩,⟨⟨Z907,Z4012,Z907,Z907⟩,Z1751,Z2474,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3512,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,(R (R Z4019 u32 32) u76 76),Z924,Z924⟩,Z1769,Z2483⟩,⟨⟨(R u71 Z303 71),Z3699,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1142 71),(R Z4100 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1977 7),(R u53 Z2713 53)⟩,⟨⟨(R Z524 u76 76),Z3861,(R Z524 u76 76),(R Z524 u76 76)⟩,(R (R Z1451 u25 25) u61 61),Z2214,Z3095⟩,⟨⟨(R u7 Z706 7),(R Z3943 u76 76),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1617,Z2376,Z3327⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1004,(R Z4038 u84 84),Z1004,Z1004⟩,(R (R Z1824 u44 44) u52 52),Z2548⟩,⟨⟨Z368,Z3733,Z368,Z368⟩,⟨(R Z1210 u84 84),Z4123,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R Z2034 u56 56),(R u120 Z2791 120)⟩,⟨⟨Z599,Z3883,Z599,Z599⟩,(R Z1502 u32 32),Z2280,Z3174⟩,⟨⟨(R Z760 u32 32),Z3959,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1637,Z2395,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3602,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1065 6),Z4057,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1903 u69 69) u117 117),(R Z2593 u122 122)⟩,⟨⟨Z433,Z3762,Z433,Z433⟩,⟨(R (R Z1320 u89 89) u122 122),Z4150,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2086,(R u120 Z2839 120)⟩,⟨⟨(R u6 Z635 6),(R Z3904 u76 76),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1525,Z2333,(R u63 Z3221 63)⟩,⟨⟨(R u65 Z824 65),(R Z3981 u84 84),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1687 u105 105) u113 113),(R Z2433 u127 127),Z3427⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3652,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1099 70),Z4079,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1941 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z477,Z3805,Z477,Z477⟩,(R Z1373 u123 123),(R (R Z2166 u105 105) u122 122),(R u120 Z2903 120)⟩,⟨⟨(R u70 Z673 70),Z3920,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1555 u32 32),Z2354,(R u120 Z3305 120)⟩,⟨⟨Z880,Z3997,Z880,Z880⟩,Z1727,Z2462,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,(R Z4023 u76 76),Z942,Z942⟩,Z1786,Z2487⟩,⟨⟨(R u71 Z311 71),Z3707,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1150 71),(R Z4105 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1991 71),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z538,Z3866,Z538,Z538⟩,(R u125 Z1458 125),(R Z2221 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3947,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1621,Z2380,Z3335⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3574,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1025 u5 5),(R Z4042 u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u53 Z1858 53),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z379 1),Z3741,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z4129,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z1291 u25 25) u28 28) u58 58)⟩,(R u120 Z2045 120),Z2796⟩,⟨⟨Z607,Z3887,Z607,Z607⟩,Z1510,(R Z2297 u61 61),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z781,Z3963,Z781,Z781⟩,(R u1 Z1644 1),(R u63 Z2401 63),Z3388⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3610,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1073 6),(R Z4064 u32 32),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1912 6),Z2613⟩,⟨⟨Z442,Z3778,Z442,Z442⟩,⟨(R (R (R Z1344 u25 25) u28 28) u59 59),Z4165,(R (R (R Z1344 u25 25) u28 28) u59 59),(R (R (R Z1344 u25 25) u28 28) u59 59)⟩,Z2126,(R u120 Z2888 120)⟩,⟨⟨(R u6 Z644 6),Z3908,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1530,Z2337,(R u63 (R (R Z3234 u59 59) u61 61) 63)⟩,⟨⟨Z847,Z3985,Z847,Z847⟩,Z1698,Z2438,Z3436⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3658,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1105,Z4083,Z1105,Z1105⟩,(R u70 Z1950 70),(R u120 Z2674 120)⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,Z1408,Z2170,(R u120 Z2908 120)⟩,⟨⟨(R u70 Z679 70),Z3924,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1565,Z2358,Z3309⟩,⟨⟨(R Z895 u84 84),Z4001,(R Z895 u84 84),(R Z895 u84 84)⟩,(R Z1743 u100 100),Z2466,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,(R Z4029 u76 76),Z950,Z950⟩,(R Z1796 u100 100),(R u57 Z2497 57)⟩,⟨⟨Z315,Z3713,Z315,Z315⟩,⟨(R u71 Z1156 71),(R Z4111 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z2000 71),(R u53 Z2759 53)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3875,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1481,Z2255,(R Z3104 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3951,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1626,Z2384,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3579,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1041,Z4049,Z1041,Z1041⟩,(R u53 Z1869 53),Z2579⟩,⟨⟨(R u65 Z399 65),Z3749,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1295 u28 28) u58 58),Z4134,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u57 Z2070 57),(R u63 (R u53 Z2817 53) 63)⟩,⟨⟨Z613,Z3896,Z613,Z613⟩,Z1514,(R Z2302 u61 61),(R u125 Z3192 125)⟩,⟨⟨(R Z791 u76 76),Z3967,(R Z791 u76 76),(R Z791 u76 76)⟩,(R u1 Z1653 1),Z2412,Z3410⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3632,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1079,Z4068,Z1079,Z1079⟩,(R u6 Z1920 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z454,Z3784,Z454,Z454⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2141 u44 44) u58 58),(R u120 Z2895 120)⟩,⟨⟨(R u6 Z651 6),Z3912,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1534,Z2342,(R u63 Z3267 63)⟩,⟨⟨Z858,(R Z3989 u32 32),Z858,Z858⟩,Z1707,Z2445,Z3443⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3670,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1118 7),(R (R Z4090 u32 32) u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1962 7),(R (R Z2697 u84 84) u100 100)⟩,⟨⟨Z496,Z3837,Z496,Z496⟩,(R (R Z1426 u76 76) u84 84),(R (R Z2191 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z691 7),Z3928,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1582 u127 127),Z2362,Z3318⟩,⟨⟨Z902,Z4009,Z902,Z902⟩,Z1747,Z2470,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z974 u52 52),(R Z4034 u84 84),(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R Z1820 u44 44) u52 52),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3719,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4116,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z2005,Z2770⟩,⟨⟨Z586,Z3879,Z586,Z586⟩,Z1490,(R (R Z2273 u76 76) u100 100),(R (R u125 (R Z3155 u117 117) 125) u127 127)⟩,⟨⟨Z735,(R Z3955 u100 100),Z735,Z735⟩,Z1630,(R u63 Z2390 63),Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3594,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4053,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1883,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z424,Z3757,Z424,Z424⟩,⟨Z1312,Z4141,Z1312,Z1312⟩,(R u57 Z2078 57),(R u63 (R u53 Z2821 53) 63)⟩,⟨⟨(R Z628 u69 69),Z3900,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1519,Z2329,Z3204⟩,⟨⟨(R u1 Z802 1),Z3975,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1661,Z2421,Z3420⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3642,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1091 70),Z4074,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1925 6),Z2627⟩,⟨⟨(R Z469 u76 76),Z3791,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1365,Z2156,(R u120 Z2899 120)⟩,⟨⟨(R u70 Z664 70),(R Z3916 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u63 Z1549 63),Z2348,(R u120 Z3301 120)⟩,⟨⟨Z868,Z3993,Z868,Z868⟩,Z1717,(R Z2456 u44 44),Z3467⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3690,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1127 7),(R Z4094 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1971 7),(R u53 Z2706 53)⟩,⟨⟨Z516,Z3854,Z516,Z516⟩,Z1431,(R Z2196 u59 59),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z700 7),Z3936,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1586 u127 127),Z2369,Z3322⟩,⟨⟨Z913,(R (R Z4015 u76 76) u84 84),Z913,Z913⟩,Z1752,Z2475,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3514,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,(R (R Z4020 u76 76) u100 100),Z935,Z935⟩,Z1772,Z2484⟩,⟨⟨(R u71 Z308 71),Z3701,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1144 71),(R Z4102 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1978 7),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R Z525 u76 76),Z3862,(R Z525 u76 76),(R Z525 u76 76)⟩,(R Z1452 u61 61),(R (R Z2217 u105 105) u123 123),Z3096⟩,⟨⟨Z709,(R Z3944 u76 76),Z709,Z709⟩,Z1618,Z2377,Z3328⟩⟩,⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R u53 Z1013 53),(R Z4039 u84 84),(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R (R Z1825 u44 44) u52 52),Z2551⟩,⟨⟨(R u1 Z370 1),Z3735,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1269,Z4124,Z1269,Z1269⟩,(R Z2035 u56 56),(R u120 Z2792 120)⟩,⟨⟨(R Z601 u5 5),Z3884,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1505 u32 32),Z2283,Z3178⟩,⟨⟨(R Z763 u32 32),Z3960,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1638,(R u63 Z2396 63),Z3384⟩⟩,⟨⟨⟨Z161,Z3606,Z161,Z161⟩,⟨(R u6 Z1067 6),Z4060,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1904 u69 69) u117 117),Z2594⟩,⟨⟨Z434,Z3763,Z434,Z434⟩,⟨(R Z1321 u122 122),Z4151,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2117,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u6 Z638 6),(R Z3905 u84 84),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1526,Z2334,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z830 65),(R Z3982 u84 84),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1693,(R Z2434 u127 127),Z3432⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3653,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1100 70),Z4080,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1944 70),(R Z2643 u113 113)⟩,⟨⟨Z478,Z3806,Z478,Z478⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2167 u105 105) u122 122),(R u120 Z2904 120)⟩,⟨⟨(R u70 Z674 70),Z3921,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1561,Z2355,Z3306⟩,⟨⟨Z889,Z3998,Z889,Z889⟩,Z1736,Z2463,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3522,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z945 u84 84),(R Z4024 u76 76),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1789,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z312 71),Z3708,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1152 71),(R Z4106 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1993 71),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R Z548 u28 28),Z3868,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u125 Z1469 125),(R (R Z2222 u105 105) u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3948,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1622,Z2381,Z3337⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3575,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1031,(R Z4045 u84 84),Z1031,Z1031⟩,(R u53 Z1860 53),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z383 1),Z3742,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),Z4130,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z1292 u25 25) u28 28) u58 58)⟩,(R u120 Z2051 120),Z2797⟩,⟨⟨Z609,Z3888,Z609,Z609⟩,Z1511,(R Z2299 u61 61),(R Z3182 u61 61)⟩,⟨⟨(R Z786 u76 76),Z3964,(R Z786 u76 76),(R Z786 u76 76)⟩,(R u1 Z1647 1),Z2404,Z3390⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3613,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1074 6),(R Z4065 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1914 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z443,Z3780,Z443,Z443⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2135,(R u120 Z2889 120)⟩,⟨⟨(R u6 Z647 6),Z3909,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1531,Z2339,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z849,Z3986,Z849,Z849⟩,Z1701,Z2439,Z3437⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3660,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1110,Z4084,Z1110,Z1110⟩,(R u70 Z1951 70),Z2675⟩,⟨⟨Z490,Z3830,Z490,Z490⟩,Z1414,Z2181,(R u120 Z2909 120)⟩,⟨⟨Z682,Z3925,Z682,Z682⟩,Z1566,Z2359,(R u120 Z3310 120)⟩,⟨⟨(R Z897 u84 84),Z4002,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1744,Z2467,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R Z4030 u76 76),Z954,Z954⟩,Z1800,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3715,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1158,Z4113,Z1158,Z1158⟩,(R u71 Z2002 71),(R u53 Z2760 53)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3876,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1486,Z2261,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u71 Z729 71),Z3952,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1627,(R u63 Z2385 63),Z3353⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨(R (R Z1053 u69 69) u117 117),(R Z4050 u32 32),(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R Z1874 u5 5),Z2580⟩,⟨⟨(R u65 Z405 65),Z3753,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1306,Z4137,Z1306,Z1306⟩,(R u57 Z2072 57),(R u53 Z2818 53)⟩,⟨⟨Z618,Z3897,Z618,Z618⟩,Z1516,(R u125 Z2305 125),(R u125 Z3193 125)⟩,⟨⟨Z792,Z3968,Z792,Z792⟩,(R u1 Z1655 1),Z2413,Z3413⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3633,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1084,Z4069,Z1084,Z1084⟩,(R u6 Z1921 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z457,Z3786,Z457,Z457⟩,Z1353,(R Z2142 u58 58),(R u120 Z2896 120)⟩,⟨⟨(R u6 Z653 6),(R Z3913 u32 32),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1545,Z2343,(R u63 Z3270 63)⟩,⟨⟨Z860,(R Z3990 u32 32),Z860,Z860⟩,Z1710,Z2450,Z3445⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3675,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u7 Z1120 7),(R Z4091 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1965 7),(R u53 Z2701 53)⟩,⟨⟨Z500,Z3839,Z500,Z500⟩,(R (R Z1427 u76 76) u84 84),(R (R Z2193 u44 44) u59 59),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z694 7),Z3933,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1583 u127 127),Z2366,Z3319⟩,⟨⟨Z903,Z4010,Z903,Z903⟩,Z1748,Z2472,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z975 u28 28) u52 52),(R (R Z4035 u32 32) u84 84),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1821 u44 44),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3721,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1191,Z4117,Z1191,Z1191⟩,Z2011,Z2771⟩,⟨⟨Z590,Z3880,Z590,Z590⟩,Z1491,(R (R Z2274 u76 76) u100 100),Z3158⟩,⟨⟨Z739,(R Z3956 u100 100),Z739,Z739⟩,Z1634,(R u63 Z2392 63),Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3595,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1057,Z4054,Z1057,Z1057⟩,Z1889,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z425,Z3758,Z425,Z425⟩,⟨(R (R Z1317 u89 89) u122 122),Z4144,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u57 Z2080 57),(R u63 Z2823 63)⟩,⟨⟨(R Z630 u69 69),Z3901,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1520,Z2330,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3976,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1670 65),(R Z2429 u127 127),Z3422⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3645,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1093 70),Z4075,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1926,Z2630⟩,⟨⟨(R Z471 u76 76),Z3792,(R Z471 u76 76),(R Z471 u76 76)⟩,(R (R Z1370 u89 89) u123 123),Z2158,(R u120 Z2900 120)⟩,⟨⟨(R u70 Z667 70),Z3917,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u63 Z1550 63),Z2351,Z3302⟩,⟨⟨Z870,Z3994,Z870,Z870⟩,Z1718,(R Z2458 u44 44),Z3469⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3692,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1129 7),(R Z4095 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1973 7),(R u53 Z2707 53)⟩,⟨⟨Z519,Z3858,Z519,Z519⟩,Z1436,Z2201,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u7 Z701 7),Z3940,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1614,Z2371,Z3323⟩,⟨⟨Z916,(R Z4016 u76 76),Z916,Z916⟩,Z1754,Z2476,Z3508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
