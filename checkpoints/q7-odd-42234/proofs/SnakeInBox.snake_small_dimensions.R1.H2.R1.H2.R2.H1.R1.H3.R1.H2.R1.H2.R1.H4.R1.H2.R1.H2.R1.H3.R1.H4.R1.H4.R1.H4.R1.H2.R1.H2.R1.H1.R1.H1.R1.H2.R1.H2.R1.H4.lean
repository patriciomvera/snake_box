import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2173255 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16577781975) (lf 548869) (lf 548869)) (node (lf 3837174995301750325256) (lf 102266661453876) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738221944865) (lf 1843357)) (node (node (lf 46731190509587) (lf 3260685) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452263) (lf 125358687682646) (lf 16040452263) (lf 16040452263)) (lf 126458200178887) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 3293511) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 135801968320663) (lf 14966989007) (lf 132506789404901)) (node (node (lf 87046200935750735069642768) (lf 16107044871) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738221977629) (lf 9076798002144061571222) (lf 69826572574799))) (node (node (node (lf 110512261243017) (lf 2089087) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 117659958689846) (lf 1400875) (lf 1400875)) (lf 7121298999747529801888) (lf 52232909938719)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 126459138850916) (lf 132503030849705) (lf 132503030849705)) (lf 119310502125705) (lf 1062977070777794724)) (node (node (lf 119859250954395) (lf 3195245) (lf 119859250954395) (lf 119859250954395)) (lf 3825655833) (lf 62128917192777) (lf 7449976939)) (node (node (lf 1466533) (lf 14227767313) (lf 1466533) (lf 1466533)) (lf 12953559197) (lf 6510288981) (lf 132507192058031))) (node (node (node (lf 1679517) (lf 1153061708850118878) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 128655343566906) (lf 3288703013) (lf 3288703013)) (lf 46734412161093) (lf 140202699612367)) (node (node (lf 118209782210711) (lf 3326245) (lf 118209782210711) (lf 118209782210711)) (lf 1482805) (lf 129207314784459) (lf 135805324288167)) (node (node (lf 1286293) (lf 1187845) (lf 1286293) (lf 1286293)) (lf 101717107875993) (lf 14698602707) (lf 62129722712109)) (node (node (lf 15369314469) (lf 17046683665) (lf 15369314469) (lf 15369314469)) (lf 69823216705591) (lf 123709622493337) (lf 1974385))) (node (node (node (lf 1187857) (lf 1157564758318907584) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 123158724870216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 436900846807679008)) (node (node (lf 88520954929301) (lf 3309885) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 1712333) (lf 7584161895)) (node (node (lf 12819095707) (lf 17046683653) (lf 12819095707) (lf 12819095707)) (lf 103916399648923) (lf 1761367) (lf 16175177957)) (node (node (lf 11745435815) (lf 139648178307096) (lf 11745435815) (lf 11745435815)) (lf 105015911309471) (lf 122610245066955) (lf 9445818464107210014928)))) (node (node (node (node (lf 172037) (lf 1040491) (lf 172037) (lf 172037)) (node (lf 128105521160359) (lf 117659824472116) (lf 128105521160359) (lf 128105521160359)) (lf 292768064398032928) (lf 1826911)) (node (node (lf 46732801155093) (lf 3211535) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 139652339056726) (lf 35737416622121) (lf 35737416622121)) (lf 48933703852103) (lf 59380608049188)) (node (node (lf 32437673631771) (lf 3293515) (lf 32437673631771) (lf 32437673631771)) (lf 9076626847213796245654) (lf 16040714443) (lf 132506789404841)) (node (node (lf 123708011454623) (lf 11274616849) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187757) (lf 1777753) (lf 61030076833839))) (node (node (node (lf 237585) (lf 69826438225983) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 126456051843126) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933327044768) (lf 105785658228184424664121374)) (node (node (lf 47830836387863) (lf 3195163) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607913) (lf 128658296356966) (lf 132504104607913) (lf 132504104607913)) (lf 128106595131529) (lf 60480119693382)) (node (node (lf 2214830101) (lf 3285391) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 123709085573321) (lf 131407546245291)) (node (node (lf 1466539) (lf 14630469649) (lf 1466539) (lf 1466539)) (lf 1564735) (lf 5973385241) (lf 131407411994831))) (node (node (node (lf 385041) (lf 9445881518900173848766) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 116561118134336) (lf 7315234853) (lf 7315234853)) (lf 97926090784102505085681668) (lf 9371954918371161194702)) (node (node (lf 963870386419859607) (lf 3309863) (lf 963870386419859607) (lf 963870386419859607)) (lf 32989107363860) (lf 1679437) (lf 135805189808295)) (node (node (lf 2214846487) (lf 12214255621) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 5906276420) (lf 62129722662957)) (node (node (lf 99517413531813) (lf 100065759117336) (lf 99517413531813) (lf 99517413531813)) (lf 96114251527134608856825886) (lf 1008925627905638552) (lf 62129722499121))) (node (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 131954818023496) (lf 4228259887) (lf 4228259887)) (lf 56630151012419) (lf 15101321377)) (node (node (lf 101715094462601) (lf 3326271) (lf 101715094462601) (lf 101715094462601)) (lf 34088619008038) (lf 1941709) (lf 7047274537)) (node (node (lf 14966841503) (lf 12080021511) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 48384350666774) (lf 16175177901)) (node (node (lf 127005338443943) (lf 105564391079976) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833775) (lf 15101288653) (lf 9445818464106941382832)))) (node (node (node (node (lf 188423) (lf 876603) (lf 188423) (lf 188423)) (node (lf 128104447385737) (lf 126455917625396) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744825) (lf 53332690034719)) (node (node (lf 83418980840616371454885892) (lf 3326223) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62125695672361) (lf 128657491050586) (lf 62125695672361) (lf 62125695672361)) (lf 3837319124235667931144) (lf 128108474425509)) (node (node (lf 10404368998033204142098) (lf 3260753) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558581) (lf 8781650092566125297862) (lf 128108474212521)) (node (node (lf 123708011454617) (lf 12214255633) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665309) (lf 48934106603545) (lf 110621361578709332567638062))) (node (node (node (lf 368669) (lf 141304358953151) (lf 368669) (lf 368669)) (node (lf 12550791339) (lf 105565599039546) (lf 12550791339) (lf 12550791339)) (lf 5033746499) (lf 123710025162959)) (node (node (lf 47832446984211) (lf 3178785) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827497287824) (lf 139653681234026) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262138234951729288) (lf 495453140528185382)) (node (node (lf 10805813403) (lf 3162491) (lf 10805813403) (lf 10805813403)) (lf 4362543145) (lf 132505178579145) (lf 1071986469458690250)) (node (node (lf 29140078370853) (lf 15301640209) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956091) (lf 5973286937) (lf 140203773452495))) (node (node (node (lf 9961593105864873607174) (lf 17249067201) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992683) (lf 125357211287616) (lf 12684992683) (lf 12684992683)) (lf 125908377215173) (lf 9371954918370892693662)) (node (node (lf 31337759301653) (lf 3309867) (lf 31337759301653) (lf 31337759301653)) (lf 101716973740197) (lf 7315529805) (lf 9076843046387410583718)) (node (node (lf 6375596055) (lf 14227767301) (lf 6375596055) (lf 6375596055)) (lf 864792845495894168) (lf 48384216432660) (lf 16175177963)) (node (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 1794139) (lf 508967238280806448))) (node (node (node (lf 1712273) (lf 3326211) (lf 1712273) (lf 1712273)) (node (lf 7449468967) (lf 123159530176596) (lf 7449468967) (lf 7449468967)) (lf 98531217785703672605851654) (lf 17248821409)) (node (node (lf 101715094446217) (lf 3227973) (lf 101715094446217) (lf 101715094446217)) (lf 34088551759894) (lf 7449747535) (lf 62129454227497)) (node (node (lf 35736342749209) (lf 13422362631) (lf 35736342749209) (lf 35736342749209)) (lf 855786745484361882) (lf 122610110881943) (lf 1957999)) (node (node (lf 15503646887) (lf 119858042454056) (lf 15503646887) (lf 15503646887)) (lf 9371810785588751548574) (lf 1794261) (lf 2023603)))) (node (node (node (node (lf 40134926082057) (lf 17248919741) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 102266795671606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728417) (lf 69825498701903)) (node (node (lf 117110136348821) (lf 3277077) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494582086001678942224) (lf 126458870415456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595147973) (lf 1062977070778040516)) (node (node (lf 120409073885339) (lf 3277151) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 62128917192783) (lf 1049465172316979368)) (node (node (lf 8265006124671624741008) (lf 12885426193) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557138605) (lf 5973401673) (lf 132507192090831))) (node (node (node (lf 1286289) (lf 140204310388959) (lf 1286289) (lf 1286289)) (node (lf 1053944579064430763) (lf 119859250413626) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530236715075) (lf 140202833862815)) (node (node (lf 84023517546408279781031942) (lf 3178789) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482931) (lf 12175256455500821782594) (lf 135805726957799)) (node (node (lf 10805813397) (lf 3277179) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 8855378520966094717072) (lf 1071985919098699946)) (node (node (lf 10773132750418941878276) (lf 15704342545) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 69823350956079) (lf 123709622509769) (lf 8855513644349823500462))) (node (node (node (lf 1433759) (lf 17248952545) (lf 1433759) (lf 1433759)) (node (lf 15906250925) (lf 139650862661696) (lf 15906250925) (lf 15906250925)) (lf 125358554316997) (lf 53332622901328)) (node (node (lf 3246879176145877778452) (lf 3260721) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 846777897163571348) (lf 13758980293) (lf 62129454243941)) (node (node (lf 10805829783) (lf 15301640197) (lf 10805829783) (lf 10805829783)) (lf 4228341803) (lf 14564368581) (lf 130307900350669)) (node (node (lf 56628540203047) (lf 125354526933016) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117047) (lf 14967070875) (lf 132507192107217))) (node (node (node (lf 14295127719955) (lf 3227913) (lf 14295127719955) (lf 14295127719955)) (node (lf 16040468655) (lf 131955623329876) (lf 16040468655) (lf 16040468655)) (lf 127008023060679) (lf 1876195)) (node (node (lf 6789122479188201341064) (lf 3162439) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642841255) (lf 7449731143) (lf 7584161865)) (node (node (lf 53328528777241) (lf 15033171975) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026781) (lf 122609976533143) (lf 62129856929839)) (node (node (lf 26940786647049) (lf 128654135607336) (lf 26940786647049) (lf 26940786647049)) (lf 1581121) (lf 15101239501) (lf 135255098540210))))) (node (node (node (node (node (lf 548883) (lf 16577781943) (lf 548883) (lf 548883)) (node (lf 3837174995301750308872) (lf 105565196386356) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666533936) (lf 1745101)) (node (node (lf 46732801122323) (lf 3293453) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 126458199326806) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 57731139018789)) (node (node (lf 7969822190145161560200) (lf 3342663) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7010591510958326464662) (lf 16040730831) (lf 128108608659657)) (node (node (lf 87046201075363972919820304) (lf 17046683655) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 11658630518499585654812) (lf 9076770979996205891734) (lf 69826572574767))) (node (node (node (lf 92369178460297) (lf 8523735135) (lf 92369178460297) (lf 92369178460297)) (node (lf 1342104577880981547) (lf 119858981978166) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9445602264933595545776) (lf 69825364418639)) (node (node (lf 30238247673875) (lf 3277079) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766697) (lf 128658162139236) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147913) (lf 1892455)) (node (node (lf 119859250970779) (lf 3309933) (lf 119859250970779) (lf 119859250970779)) (lf 35737953542185) (lf 101553310987325458780586000) (lf 7449960523)) (node (node (lf 1859749) (lf 14228267092) (lf 1859749) (lf 1859749)) (lf 12685058221) (lf 53332287332377) (lf 140203907735759))) (node (node (node (lf 1679533) (lf 1153061708850118846) (lf 1679533) (lf 1679533)) (node (lf 4094042157) (lf 131953878499386) (lf 4094042157) (lf 4094042157)) (lf 55530505183301) (lf 140202699612319)) (node (node (lf 100066162573463) (lf 3162407) (lf 100066162573463) (lf 100066162573463)) (lf 31339638464533) (lf 129207314800843) (lf 128108608413863)) (node (node (lf 1548445) (lf 10200743941) (lf 1548445) (lf 1548445)) (lf 106115288703145) (lf 119861130461395) (lf 59930565189709)) (node (node (lf 12148121765) (lf 17046839422) (lf 12148121765) (lf 12148121765)) (lf 69823216672815) (lf 119311307448473) (lf 62129856946257))) (node (node (node (lf 139273) (lf 3162371) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 125357748158536) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 53332220182560)) (node (node (lf 84122774184073) (lf 3211583) (lf 84122774184073) (lf 84122774184073)) (lf 34638441930791) (lf 15906513101) (lf 62129454243913)) (node (node (lf 14966579355) (lf 1187847) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 52232641372183) (lf 132507057823949)) (node (node (lf 12282306727) (lf 98967321215016) (lf 12282306727) (lf 12282306727)) (lf 140200551866551) (lf 122610245066907) (lf 9445818464107210014896)))) (node (node (node (node (lf 303109) (lf 1040475) (lf 303109) (lf 303109)) (node (lf 101716705222821) (lf 119858847760436) (lf 101716705222821) (lf 101716705222821)) (lf 292766964886405152) (lf 53332690034775)) (node (node (lf 46732801187861) (lf 3244303) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688745) (lf 123159932829786) (lf 62125695688745) (lf 62125695688745)) (lf 44535120453641) (lf 57181383196708)) (node (node (lf 32437539397651) (lf 3342667) (lf 32437539397651) (lf 32437539397651)) (lf 9076653869361651826838) (lf 14966972615) (lf 128108608430249)) (node (node (lf 106113677893785) (lf 11275477032) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 53332287348821) (lf 69826438291535))) (node (node (node (lf 368657) (lf 69826371108926) (lf 368657) (lf 368657)) (node (lf 12550774955) (lf 128655075131446) (lf 12550774955) (lf 12550774955)) (lf 9445602263833815416992) (lf 105785658223678075989245982)) (node (node (lf 47832447000599) (lf 3244315) (lf 47832447000599) (lf 47832447000599)) (node (lf 7084346957107568115856) (lf 131956831289446) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769540) (lf 60480119693350)) (node (node (lf 4093911069) (lf 3309935) (lf 4093911069) (lf 4093911069)) (lf 3825639465) (lf 132505178595529) (lf 131407411962059)) (node (node (lf 1859755) (lf 14630920282) (lf 1859755) (lf 1859755)) (lf 35738356244535) (lf 6510288969) (lf 131407411994799))) (node (node (node (lf 647185) (lf 1148553160883421374) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 117660629778496) (lf 7315365933) (lf 7315365933)) (lf 97926681079912863791333380) (lf 8265145767599913156766)) (node (node (lf 117659959279767) (lf 3162411) (lf 117659959279767) (lf 117659959279767)) (lf 30789882642452) (lf 5436448843) (lf 9076870068535266394310)) (node (node (lf 4228128799) (lf 12482723845) (lf 4228128799) (lf 4228128799)) (lf 864792845495992488) (lf 5906276372) (lf 13429734148749316948012)) (node (node (lf 125905692598437) (lf 102264782405656) (lf 125905692598437) (lf 125905692598437)) (lf 96114251522628260181950494) (lf 977398781112287384) (lf 508967238281003088))) (node (node (node (lf 1187977) (lf 3227907) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 139651399532616) (lf 7449485359) (lf 7449485359)) (lf 56630687883331) (lf 123710025113761)) (node (node (lf 119307280507017) (lf 3350935) (lf 119307280507017) (lf 119307280507017)) (lf 34088619008022) (lf 1695823) (lf 57731273269289)) (node (node (lf 8191210140627843104918) (lf 12214255623) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 423386749323493398) (lf 15906676941)) (node (node (lf 127005875314855) (lf 109962437656616) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833759) (lf 1843419) (lf 9445818463007429755056)))) (node (node (node (node (lf 319495) (lf 745531) (lf 319495) (lf 319495)) (node (lf 128105521225897) (lf 128654940913716) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744801) (lf 53332690001999)) (node (node (lf 99516339658901) (lf 3178773) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 131956025983066) (lf 62126769446957) (lf 62126769446957)) (lf 3837319128084159971336) (lf 130307766132933)) (node (node (lf 10404369013426501156891) (lf 3342673) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772813353) (lf 1712209) (lf 132506789159081)) (node (node (lf 7084274890716363292816) (lf 12215001142) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12685107381) (lf 53332287348809) (lf 110621361574202983892762670))) (node (node (node (lf 630813) (lf 141304358887647) (lf 630813) (lf 630813)) (node (lf 15772016811) (lf 109963645616186) (lf 15772016811) (lf 15772016811)) (lf 40686628405315) (lf 140202833862871)) (node (node (lf 47832447049751) (lf 3211553) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827363070096) (lf 139654083887216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262142083443769480) (lf 60480052314150)) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (lf 4362543129) (lf 132506252353741) (lf 1071986469458690218)) (node (node (lf 55528357437477) (lf 15302008932) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211759) (lf 123709622509781) (lf 140203773452463))) (node (node (node (lf 1302673) (lf 141304358904033) (lf 1302673) (lf 1302673)) (node (lf 15906218155) (lf 126456722931776) (lf 15906218155) (lf 15906218155)) (lf 125908377247941) (lf 9371950412022486253726)) (node (node (lf 18143619768329) (lf 3178801) (lf 18143619768329) (lf 18143619768329)) (lf 101716973740181) (lf 7315497029) (lf 9076870068535266164902)) (node (node (lf 6375858207) (lf 14362001413) (lf 6375858207) (lf 6375858207)) (lf 864792845361676440) (lf 14564368595) (lf 132507057873101)) (node (node (lf 30239724216359) (lf 117657945423896) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117051) (lf 51683154018330) (lf 508967238012370992))) (node (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 125358553464916) (lf 7449600047) (lf 7449600047)) (lf 98531217821735768159698950) (lf 9445746397715736690848)) (node (node (lf 119307280490633) (lf 3260741) (lf 119307280490633) (lf 119307280490633)) (lf 101717107957911) (lf 5302214727) (lf 7047258185)) (node (node (lf 53328528793625) (lf 14227767303) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 135804250415255) (lf 62129856929895)) (node (node (lf 127005875364007) (lf 123156577386536) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588751483038) (lf 14698586269) (lf 1859795)))) (node (node (node (node (lf 79790579942186610048679940) (lf 2105533) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 105565330604086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197695665) (lf 69825498701855)) (node (node (lf 98966516727957) (lf 3326229) (lf 98966516727957) (lf 98966516727957)) (node (lf 91882494649641645491191824) (lf 128657893703776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 110514274869385) (lf 1062977070778040484)) (node (node (lf 120409073901723) (lf 3318163) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 53331750395977) (lf 1080992019110232232)) (node (node (lf 8265006124671490523280) (lf 12886089792) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557138589) (lf 48934106505241) (lf 132507192090799))) (node (node (node (lf 1417361) (lf 140204310388927) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 123157785346106) (lf 1417261) (lf 1417261)) (lf 46734412128323) (lf 122610245099727)) (node (node (lf 100615985504407) (lf 3195173) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 12175328513094859710530) (lf 131407277777095)) (node (node (lf 12684894365) (lf 3309947) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 8855446076609906966672) (lf 1941613)) (node (node (lf 10773348923201055662084) (lf 15704662122) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 69823350956063) (lf 123709622509721) (lf 9372026984762365821102))) (node (node (node (lf 1695903) (lf 17248952513) (lf 1695903) (lf 1695903)) (node (lf 12684992677) (lf 116561655005256) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 436900846807679008)) (node (node (lf 3246879172297385738248) (lf 3309873) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 828761849185206420) (lf 1679563) (lf 7047274597)) (node (node (lf 12819112095) (lf 15435874309) (lf 12819112095) (lf 12819112095)) (lf 4228341787) (lf 14564368533) (lf 130307900350637)) (node (node (lf 10846928735012546469894) (lf 126454038577176) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 140200686117039) (lf 14698569931) (lf 132507192107185))) (node (node (node (lf 1220629) (lf 3178765) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 139652204838996) (lf 12819226795) (lf 12819226795)) (lf 127008023109831) (lf 15772475619)) (node (node (lf 7969714099905612644488) (lf 3211591) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642841239) (lf 7449862223) (lf 7584161833)) (node (node (lf 53330676293661) (lf 15301640199) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504365) (lf 135804116066455) (lf 69826572574823)) (node (node (lf 3837174995301750325284) (lf 131952670539816) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356260913) (lf 1843413) (lf 17114783975))))) (node (node (node (node (node (lf 1161964988953313284) (lf 16577650871) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 101716168335525) (lf 109963242962996) (lf 101716168335525) (lf 101716168335525)) (lf 292768064666533920) (lf 1745053)) (node (node (lf 29139004497941) (lf 3326221) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 128657222615126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 59930162274341)) (node (node (lf 1269787) (lf 3162443) (lf 1269787) (lf 1269787)) (lf 9076653869361651925158) (lf 13893198023) (lf 128108608659625)) (node (node (lf 106113677910169) (lf 10200743953) (lf 106113677910169) (lf 106113677910169)) (lf 11658617006051033448476) (lf 9076798002144061472918) (lf 69826438324327))) (node (node (node (lf 109961364504713) (lf 8523735103) (lf 109961364504713) (lf 109961364504713)) (node (lf 1342130966160048171) (lf 123157516910646) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 9445602264933595545760) (lf 69825364418591)) (node (node (lf 47830433718291) (lf 3326231) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030833321) (lf 131956697071716) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035269) (lf 57731273252903)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 101553901283135817486237712) (lf 495455339819909162)) (node (node (lf 1400999) (lf 14362001425) (lf 1400999) (lf 1400999)) (lf 12685058205) (lf 5973385289) (lf 140203907735727))) (node (node (node (lf 112161730035856) (lf 1153061708849987774) (lf 112161730035856) (lf 112161730035856)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 55531042054213) (lf 140202699579599)) (node (node (lf 117658348617879) (lf 3211559) (lf 117658348617879) (lf 117658348617879)) (lf 33538661720085) (lf 119860593524939) (lf 131407143526599)) (node (node (lf 1302559) (lf 11274616837) (lf 1302559) (lf 1302559)) (lf 106115288703129) (lf 1744981) (lf 59930565189677)) (node (node (lf 15369347237) (lf 92369177608216) (lf 15369347237) (lf 15369347237)) (lf 69823216672799) (lf 123709622395033) (lf 62129856946225))) (node (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 3288719403) (lf 126457259802696) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 15101321433)) (node (node (lf 101715094462613) (lf 3277119) (lf 101715094462613) (lf 101715094462613)) (lf 34638441930775) (lf 1679557) (lf 62129454243881)) (node (node (lf 12819095703) (lf 10200743943) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 51682952798278) (lf 132507057823917)) (node (node (lf 15503532199) (lf 100066832859176) (lf 15503532199) (lf 15503532199)) (lf 140200551866543) (lf 999919527894007962) (lf 8892402629997261095088)))) (node (node (node (node (lf 565253) (lf 1040443) (lf 565253) (lf 565253)) (node (lf 128104984289445) (lf 123157382692916) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421881) (lf 53332690034767)) (node (node (lf 83417800140907063963435012) (lf 3260687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446959) (lf 125358956118106) (lf 62126769446959) (lf 62126769446959)) (lf 44535120437257) (lf 486445941139210276)) (node (node (lf 50029725442067) (lf 3178833) (lf 50029725442067) (lf 50029725442067)) (lf 9076653868811560468630) (lf 16040714439) (lf 132506789388489)) (node (node (lf 123705863938201) (lf 12080021521) (lf 123705863938201) (lf 123705863938201)) (lf 12953559227) (lf 48934106603593) (lf 69826438291503))) (node (node (node (lf 630801) (lf 141304358953199) (lf 630801) (lf 630801)) (node (lf 15772000427) (lf 131953610063926) (lf 15772000427) (lf 15772000427)) (lf 4765294659) (lf 123710025195735)) (node (node (lf 30238650327059) (lf 3277083) (lf 30238650327059) (lf 30238650327059)) (node (lf 8855234388183685070992) (lf 139653412798566) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608) (lf 495453140528185382)) (node (node (lf 4093878293) (lf 3342703) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 132506252353743) (lf 131407411962027)) (node (node (lf 1017911383730471076) (lf 15033171985) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 35738356244527) (lf 53332287234073) (lf 140203773485263))) (node (node (node (lf 385055) (lf 17249067249) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 119859653066816) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 9371954918371161194654)) (node (node (lf 1253401) (lf 3195179) (lf 1253401) (lf 1253401)) (lf 32988905898004) (lf 5167996997) (lf 9076870068535266394278)) (node (node (lf 6375612447) (lf 12885426181) (lf 6375612447) (lf 6375612447)) (lf 864792845495992472) (lf 48384216432660) (lf 13429720636300764741676)) (node (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405495) (lf 1008925627905540248) (lf 508967238281003056))) (node (node (node (lf 1319057) (lf 3252619) (lf 1319057) (lf 1319057)) (node (lf 3154468903) (lf 117661971955796) (lf 3154468903) (lf 3154468903)) (lf 56630687948871) (lf 141302345490593)) (node (node (lf 119309428007063) (lf 3178821) (lf 119309428007063) (lf 119309428007063)) (lf 30790016876566) (lf 5436465223) (lf 7584161893)) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 51682885550102) (lf 15906676909)) (node (node (lf 12282355879) (lf 116559507521576) (lf 12282355879) (lf 12282355879)) (lf 7084410014100092207262) (lf 15101288605) (lf 2023651)))) (node (node (node (node (lf 581639) (lf 1702429935492874298) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 131953475846196) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728441) (lf 69825498701911)) (node (node (lf 117108525703317) (lf 3195157) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446953) (lf 139652607492186) (lf 62126769446953) (lf 62126769446953)) (lf 3837319128084159954952) (lf 130307766132901)) (node (node (lf 102815008792731) (lf 3211615) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 53331750412365) (lf 1080992019110461640)) (node (node (lf 8264866511433774596240) (lf 12482723857) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685107373) (lf 6510288983) (lf 132507192090855))) (node (node (node (lf 630829) (lf 141304358887615) (lf 630829) (lf 630829)) (node (lf 129205167055019) (lf 116560715481146) (lf 129205167055019) (lf 129205167055019)) (lf 1613893) (lf 123710025162911)) (node (node (lf 84022336846697872777953286) (lf 3244321) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282405043) (lf 8560262142083443753096) (lf 131407277777123)) (node (node (lf 12684861595) (lf 3195259) (lf 12684861595) (lf 12684861595)) (lf 3825541145) (lf 132506252353737) (lf 1071986469458493610)) (node (node (lf 55528894308389) (lf 15435874321) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211743) (lf 119311441764553) (lf 9372026984762366017742))) (node (node (node (lf 1433745) (lf 141304358904001) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 128655746220096) (lf 11879686309) (lf 11879686309)) (lf 116561924391109) (lf 1843297)) (node (node (lf 18143619751945) (lf 3211569) (lf 18143619751945) (lf 18143619751945)) (lf 103916265447573) (lf 486432745389113412) (lf 9076870067985174806694)) (node (node (lf 3468267126628559306774) (lf 14630469637) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1531963) (lf 14295916741) (lf 132507057873069)) (node (node (lf 56628003282983) (lf 119856968712216) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372719) (lf 14967070931) (lf 508966138500743216))) (node (node (node (lf 1812111379) (lf 3178761) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 126458065109076) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 15504023779)) (node (node (lf 119309428007061) (lf 3293509) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091751) (lf 6375989323) (lf 7047258153)) (node (node (lf 53330676293663) (lf 14362001415) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026805) (lf 122609976631447) (lf 69826572574827)) (node (node (lf 1384489) (lf 125355600674856) (lf 1384489) (lf 1384489)) (lf 9371810785588483047582) (lf 1794253) (lf 1859763)))) (node (node (node (node (lf 79791760533807327459983364) (lf 1941693) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 109963377180726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197695649) (lf 52232909938767)) (node (node (lf 116558702772373) (lf 3162391) (lf 116558702772373) (lf 116558702772373)) (node (lf 106114751783085) (lf 131956428636256) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035271) (lf 1044961022799544484)) (node (node (lf 102265185861787) (lf 3342687) (lf 102265185861787) (lf 102265185861787)) (lf 4362543159) (lf 62127843418185) (lf 1080992018976014504)) (node (node (lf 1368229) (lf 13422362641) (lf 1368229) (lf 1368229)) (lf 12953559221) (lf 5973401625) (lf 140203907735783))) (node (node (node (lf 1679505) (lf 140204310257855) (lf 1679505) (lf 1679505)) (node (lf 3288703019) (lf 125356808634426) (lf 3288703019) (lf 3288703019)) (lf 55530505150531) (lf 140202699612375)) (node (node (lf 118208171548823) (lf 3227941) (lf 118208171548823) (lf 118208171548823)) (lf 1499315) (lf 12175328519692063703115) (lf 131407277777063)) (node (node (lf 1319069) (lf 57349) (lf 1319069) (lf 1319069)) (lf 106115288719529) (lf 14430150867) (lf 62129722712165)) (node (node (lf 11611218085) (lf 16107044881) (lf 11611218085) (lf 11611218085)) (lf 34638576148527) (lf 119311441666201) (lf 9372026984762097385646))) (node (node (node (lf 1695919) (lf 17248821441) (lf 1695919) (lf 1695919)) (node (lf 15906218149) (lf 117661166649416) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 53332622901280)) (node (node (lf 3246879176145877778440) (lf 3195197) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 846776247694688404) (lf 15906480331) (lf 57731273498697)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 279256166205571098) (lf 14295802005) (lf 15906726093)) (node (node (lf 10847144907794660253702) (lf 128653061865496) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 140200686117023) (lf 14698569883) (lf 141303419363561))) (node (node (node (lf 29138736029715) (lf 3195149) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 119861129461846) (lf 16040452267) (lf 16040452267)) (lf 117661570236615) (lf 1892579)) (node (node (lf 7969822190145161576596) (lf 3227975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617327796375) (lf 14027448523) (lf 62129453998121)) (node (node (lf 53330676293657) (lf 15435874311) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 9076798002144061571270) (lf 62129856897103)) (node (node (lf 3837138962656239321096) (lf 139649252048936) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 35738356260897) (lf 15101239453) (lf 17114783959))))) (node (node (node (node (node (lf 73733) (lf 1144050110474928310) (lf 73733) (lf 73733)) (node (lf 101716705222823) (lf 116560312827956) (lf 101716705222823) (lf 101716705222823)) (lf 292768064666468384) (lf 1008926177527169180)) (node (node (lf 46731190542357) (lf 3162383) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 131955757547606) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 59380608049220)) (node (node (lf 17044376608787) (lf 3195211) (lf 17044376608787) (lf 17044376608787)) (lf 9076653869361651925142) (lf 14966972619) (lf 132506789404873)) (node (node (lf 123705863954585) (lf 10201735192) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187765) (lf 9076798001593970114710) (lf 61030076833871))) (node (node (node (lf 109962438246537) (lf 8523604031) (lf 109962438246537) (lf 109962438246537)) (node (lf 102816082665643) (lf 125356540198966) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595480224) (lf 105784551419033653416149022)) (node (node (lf 30238650343447) (lf 3162395) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607917) (lf 139653278580836) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906181) (lf 61029808136231)) (node (node (lf 1946378261) (lf 3211631) (lf 1946378261) (lf 1946378261)) (lf 4362543157) (lf 114912858317001) (lf 131407546245323)) (node (node (lf 1466535) (lf 14362484822) (lf 1466535) (lf 1466535)) (lf 7084401006900703232156) (lf 48933972287513) (lf 140203773485287))) (node (node (node (lf 253969) (lf 1153061708313116862) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 109964048269376) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 140202699579551)) (node (node (lf 117659959230615) (lf 3227943) (lf 117659959230615) (lf 117659959230615)) (lf 32989107363876) (lf 128656686547147) (lf 131407143297191)) (node (node (lf 2214846491) (lf 12080021509) (lf 2214846491) (lf 2214846491)) (lf 101716973658265) (lf 48933972254741) (lf 62129722662989)) (node (node (lf 15369412773) (lf 98966247473176) (lf 15369412773) (lf 15369412773)) (lf 96111964126363120197550110) (lf 1008925627905638600) (lf 62129856716849))) (node (node (node (lf 401425) (lf 3195139) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 128656283091016) (lf 3288719399) (lf 3288719399)) (lf 47834057990211) (lf 17248821471)) (node (node (lf 119307280507029) (lf 3309887) (lf 119307280507029) (lf 119307280507029)) (lf 34638307581975) (lf 15906480325) (lf 7047274569)) (node (node (lf 14966579351) (lf 11274616839) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 51682952798230) (lf 16175177933)) (node (node (lf 100617059377319) (lf 102265856147496) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 15101288661) (lf 9445818464107209818288)))) (node (node (node (node (lf 73735) (lf 876635) (lf 73735) (lf 73735)) (node (lf 128105521160357) (lf 125356405981236) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744829) (lf 69825498701915)) (node (node (lf 83418980732527781374738436) (lf 3293455) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605737) (lf 126458467762266) (lf 35737416605737) (lf 35737416605737)) (lf 3837319128084159971396) (lf 128108474425541)) (node (node (lf 10404224882845128286226) (lf 3211601) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 16040845519) (lf 132506789388457)) (node (node (lf 123708011454621) (lf 12080783412) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665325) (lf 5973401685) (lf 110620845065368920025317422))) (node (node (node (lf 368645) (lf 141304358953183) (lf 368645) (lf 368645)) (node (lf 129205167038635) (lf 139650191573046) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 140202833862875)) (node (node (lf 47830836371475) (lf 3326235) (lf 47830836371475) (lf 47830836371475)) (node (lf 8855301943827497320592) (lf 131957099724906) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560226109437932765320) (lf 57181517430822)) (node (node (lf 270233571774644244) (lf 3252619) (lf 270233571774644244) (lf 270233571774644244)) (lf 35737953443865) (lf 123709085556937) (lf 131407411765419)) (node (node (lf 1351717) (lf 15033573472) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 6510288921) (lf 140203773485231))) (node (node (node (lf 647215) (lf 17249067233) (lf 647215) (lf 647215)) (node (lf 11611234469) (lf 123158187999296) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 9371954918371161129118)) (node (node (lf 18143619768341) (lf 3244331) (lf 18143619768341) (lf 18143619768341)) (lf 270246767524872212) (lf 5436448837) (lf 8781695141208057757862)) (node (node (lf 4228112407) (lf 13422362629) (lf 4228112407) (lf 4228112407)) (lf 833265998702641304) (lf 5704810516) (lf 132507057873125)) (node (node (lf 125906229502117) (lf 109961363914776) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 1008925627771322520) (lf 4169459615997977296944))) (node (node (node (lf 1450129) (lf 3260675) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (lf 98530627489893313900199942) (lf 17248821465)) (node (node (lf 88520954912905) (lf 3195205) (lf 88520954912905) (lf 88520954912905)) (lf 279253966913847318) (lf 6376005711) (lf 62129454227529)) (node (node (lf 53328528793629) (lf 12885426183) (lf 53328528793629) (lf 53328528793629)) (lf 846779546229620890) (lf 119311441748119) (lf 8855504637150434525356)) (node (node (lf 15503581351) (lf 117659019165736) (lf 15503581351) (lf 15503581351)) (lf 9371810785588751548590) (lf 14698586317) (lf 2023635)))) (node (node (node (node (lf 1122313) (lf 2105581) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 139650057355316) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728433) (lf 53332690001951)) (node (node (lf 117110136316053) (lf 3227925) (lf 117110136316053) (lf 117110136316053)) (node (lf 91880723694654925561987088) (lf 125359358771296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119310502125765) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 3244383) (lf 120407194837147) (lf 120407194837147)) (lf 3825655861) (lf 53331750412361) (lf 1080992019110461608)) (node (node (lf 8265006124671624773776) (lf 12483436602) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12685107357) (lf 53332287348761) (lf 140203907735787))) (node (node (node (lf 9887797121271134814212) (lf 141304358756543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15772115115) (lf 117660227125306) (lf 15772115115) (lf 15772115115)) (lf 46734143692867) (lf 140202833862863)) (node (node (lf 84023517438318590189256710) (lf 3277089) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550840499) (lf 1663051) (lf 128108608643271)) (node (node (lf 1286299) (lf 3219847) (lf 1286299) (lf 1286299)) (lf 106115288719541) (lf 8265082710607389065360) (lf 1062978719843958954)) (node (node (lf 55528894341157) (lf 15436226662) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956087) (lf 119311441764505) (lf 9372026984762366017710))) (node (node (node (lf 1695889) (lf 141304358772929) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 131954281152576) (lf 12685025453) (lf 12685025453)) (lf 125358017413317) (lf 53332689952801)) (node (node (lf 2066179465188917542920) (lf 3244337) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 846777897163571364) (lf 14027432139) (lf 1908841)) (node (node (lf 10805829787) (lf 15033171973) (lf 10805829787) (lf 10805829787)) (lf 4228358203) (lf 14295916693) (lf 15906726117)) (node (node (lf 56628540153895) (lf 123155503644696) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 14967070923) (lf 132507192107241))) (node (node (node (lf 1812127763) (lf 3211529) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 128657088397396) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 15772459235)) (node (node (lf 119309428007049) (lf 3342661) (lf 119309428007049) (lf 119309428007049)) (lf 105015777091735) (lf 6375989319) (lf 57731139051561)) (node (node (lf 35736342732825) (lf 14630469639) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026797) (lf 118211661586583) (lf 62129856929871)) (node (node (lf 26940786663461) (lf 126455112319016) (lf 26940786663461) (lf 26940786663461)) (lf 9371806279240076607646) (lf 1794205) (lf 1728691)))) (node (node (node (node (lf 79791760605864921497911300) (lf 17181802684) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 116560447045686) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197630113) (lf 69825364451415)) (node (node (lf 116560313417877) (lf 3211543) (lf 116560313417877) (lf 116560313417877)) (node (lf 106114751783081) (lf 139653010145376) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906183) (lf 1062975421309026468)) (node (node (lf 119857371906203) (lf 3178861) (lf 119857371906203) (lf 119857371906203)) (lf 3825655849) (lf 62128917192781) (lf 1925227)) (node (node (lf 1400997) (lf 13422960712) (lf 1400997) (lf 1400997)) (lf 12953559213) (lf 53332287332425) (lf 132507192058063))) (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 126456320278586) (lf 3020251173) (lf 3020251173)) (lf 55531042021443) (lf 122610245099679)) (node (node (lf 118209782161559) (lf 3309861) (lf 118209782161559) (lf 118209782161559)) (lf 1532083) (lf 129206509478091) (lf 135805324288199)) (node (node (lf 12684861589) (lf 139269) (lf 12684861589) (lf 12684861589)) (lf 106115288719513) (lf 14698586323) (lf 62129722712141)) (node (node (lf 12148088997) (lf 16107315312) (lf 12148088997) (lf 12148088997)) (lf 34638576148511) (lf 123709622493385) (lf 9372022478413690945710))) (node (node (node (lf 113261375897744) (lf 141303419248833) (lf 113261375897744) (lf 113261375897744)) (node (lf 15906349229) (lf 119860189937736) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 53332622835744)) (node (node (lf 3246879176145877762056) (lf 3277117) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 846777897163456660) (lf 14027432133) (lf 57731273498665)) (node (node (lf 10671579287) (lf 16107044869) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 972894631594852500) (lf 15906726061)) (node (node (lf 10847144912193109417990) (lf 131951596797976) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 105015911309487) (lf 14698504347) (lf 141303419347177))) (node (node (node (lf 46730922074131) (lf 3244301) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226791) (lf 123159664394326) (lf 12819226791) (lf 12819226791)) (lf 126457663258823) (lf 1925347)) (node (node (lf 7969822186296669536392) (lf 3260743) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 14027448519) (lf 7047028777)) (node (node (lf 87045020344130017658339344) (lf 15704342535) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738221977645) (lf 8191327264458147414166) (lf 62129856897071)) (node (node (lf 3837174991453258285064) (lf 100067638165556) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356162593) (lf 1843405) (lf 17114783927))))))
set_option maxRecDepth 524288 in
private def p2173255 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fd2605c7ff07b22f0a604c77b0d51301e23286ae97c30f345f04c0583d61b32601c2bb07c60daa600c64517ff1ec44204bfd88f21b2a5fdc27f00bd2fe622d86a897ab0e745ea4bf78c5a16025fac76900892fce228869c97e31e1435948a79266229a5f7c47903ae256a5e0c7fd0b5216bc4a88bc112ad2fb60b483f497d7191402f48a9926e22a2593cb2707b20f344b08be9901a252a593c94117ce252c4068811102625844ae89550ffe214442188450f5e2c9a5f3c2bb071a0daa5f2c2a908512f8e1c9836a97c30aec1834bdf83d6256a5eec6e10d552f6e31d84c30bc92f664a087fd07a60f6c1ee894b00be2044322895d10a22c1c4204bd7901617ac4aa4bd59282214440f86030c0a2f4e3b6804497a31ff45e04bcf8f3a210a5e6c6e917792f2e00680090a992f2629e8582978f0f4c5734bc5856a1fe25e1c2b5066e0c1a5e0c53d0b6618cc2c04bbf9752251a5dec00b000e07fa5ddc63f0b0d2ee65ba894e976f073416b4bb58db62e6a5d9c2a908551b1e4a086c70c8a2126323805e8d8f25042c3847b0d8e017c1ee884897631dc43664baf8c6a017a5d6c2cb128d2eae1cf80449753002c00482ca974f0ad419c8308974b20344b04ba38a7a16cc2c086330c5a2584405895497430d0c0e68216973f00340038b8b129e124422d86d10cea2e764ac8b9b801a002c3454b998c7a161a5cbc4630d512e5649788c69727253c5c8c47916e92e3e22884b4800324fc0068007000224f4028888b10da23f42398490971b1d5c40f4b8b900200340048b8988f22dd45c3c54d12a12e16236856509f61aa25c1c45b0ac92e0623c86d096ff222c5bec92f11f92dee232849096f31874236856496ef0cdc5b84b758a7a16d42c14b738f3a1fa25b6c00d000e2db25b8c39d08552dbe1ce881e96db1244276849496d713940224b69888a1a2a5b3c0cf05d52d9621784cd0972112c482893311d92d8e34e869b09ce1d940224b618d3a1a6c273845496b314345ac4b5f8f66143402f4b5d846e1ce25adc79f00bd2d66141805e96af08c41b84b4b8ee62a625a2c22706d920ee1f383e500bd0d8615f83611536203c54585f5135e17dc022839510762b8e115836890772d141b08a9b101e2a2c2fa89af0bee01141ca85f114e2202454f83d307ce0f8c1f28a4f00be2894593822b06de17745a5883b0ff620c454c881f0e761db43b48a97156e2a743b98ae296970ea45a58a9916ab19f43fc4b4b96a62a5c4048a9f16a22a7436c8b4a96a719e43fc4b4b90122a7c5a88a9d0e7a2d2a5a8c7a3169f21344204b4b901e2a2c2fa89af0bee01144048a9f1696205c4268a9d0ff21dcc0d18261050e1f325a5c4eb101e2a2c2fa89af0bee01142f88a7110122a7c42087710a1a1e8c54e881f0e761db45a58a96969b02cc0588ae096971b64355868703b2111422389ad12f20c7417587cb0142148c2c3890d14fe2194059888700a12d2639e8b478ee61f2a5a2c3611536203c54585f5135e17dc02283950bbe2d0e115836e968301ec2a54b3f835e0b1a59ec2c7167706bc34f4b398ffa0f9c323884a966f0ecc0284b3580f60b2a1b0c23706c12cce21f8686966302ac1754b2f83ae0ba2596c4e90e612cae40f882d0ff12ca62c4857d15691ca63948833103d2c9e321864100bd2c9604182c896471fec590c67b0ff12c7e42187ed0e612c5e43380049617020c2a54af7800a06dc57b4361935e0d8458b87f506de2c2c54f880b15162c761cb8395163717d40224b0b96160d8458b87f506de0dc44d783e7160e2c7439a4b0b86c22c5c3fa836f06e226bc5858a9f07ce0f9402f84bf16352c5e1b08b19135e2c5c54f8b1f160e2c743994b1f962e2a7c1b083e7057e0dc258ec39715d12c6e1cb839500892c5e1b089af10162a2c58b8b0b16330afc1b74b0b872e2c2a58bc737161f17dc5744361935e2c3c09a8361023619fc5898b07153e2c2c5748b0896271ccc39c825f09ba01121b0cb0f026a26bc5748360961f26bc33f8b1302320afc1b48b0f162b2ba43994b138cfe2a2c4058a9f057e0da41d48b0f07c60f4c3998a25149e1cec3a88757063a2a7454b8b118dda0ba45868688961f05844d7828300be1eb42848a9f1612202c545811915d10d86545880b153e0dcc1b0838d0726293c506867f0e661dc43cb87a7153a2a6419386e10d560b1c586c1d1035e06b2585c9af10162a2c1ca84c100892c2633f8736960f1ebc3d6805e960b2224581c037160321a443e4aff95322bf63b986aa95f7218c0024af9800a2bde01b886315eb24cc43d4af3800a2434499886295e31bb43444aef910e24cc4864aed857e0da2575c4650d512ba63af875d00892b9e15b838706d52b9623c857c95c71a1c3e585130a222b8c2228a6095c7116c23b86a915312b860ec8adf800a0144433893711112b76444805095b7204c51d4ad983ce017c035806d130e2b5e1a0810095ab116c3574ad383ca1b42568c1eb0da12b3e3fb8097159b06fc16d4acb812e0b6a564ca110dc22852560cabb157a2b040e68ac794362b1619889e4958729d43708a7895832af418f831d039a27a255fcabf14fe16ac52e4abf8b2a16645304abd861e0b5c55dcab914360c9c4ff4ab9862e0c745014ab7956e2a843708aa4956f1b6c3768aaa956b2ad4536859514e12ad62d0858f14fd) (ReplayFast.packedGroup 6 0x170c4a785c112ae2eb460b895f10aa30c44b04b63801a001c248466d8cce254c5d68671061e02843368947064e0c5c4a6894917c2252c5b1894f174b2dec4ad81eb17430c2c1ec8ba496c719c43368ba1128d2b6615e83068cdb0c3c00089430142250404b8acf01fa157c09e84e5008a072416f82db08320ad44a6831d1291199e338830f0002250c05085b70a7a160456c8947012e199c33680fc95b3028400089430b6e14f42c185810a16116c5d68671061e00340038327062e25344a48bcd129e2b6407e80950922250436b86f30df21b9c4ac895f12b619d40e08b6295b305742098ad8979b19c45d0c31712920c9c4a6830f0002250c050802102020af420983068ccf028400089430b6e14f42c185810a1619c41878941012e199c07f80fd0abe00840ae813d09ca017c0cb847f08ae107c0f48ba0975b19c405089410b122eb44a885a10b1e16944ab8953129e2f344a2831f06560cc44a48947129a2f0c1eb83d500be2fbe31884750b092f365d689510b4a253c2c789530b42255c2c48671061e00044a180a1128200840808b9f0cda061c0c88585129a11d418e805f129207b45d34bad8b1219c41878001128602845d689530b2a16644ab894f179a0084207c945063e0cac1988949128e253415a8bc3012e103c16c4bcd861e00044a180a1020203fc0c88097129a0c9c4a34bad8b1219c41878bad128a0cac6218946975b02842c4853d0b0616042858671061e00044a18941175a19b431a80fd00be025c4a38327062e25344a48bb987aa2b6656c830a975b02842c4853d0b0616042858671061e00044a1894112ae16ac4a78021020203fc09c815d012e065c02f89470826078418b830b129119c600580090ce22eb25cfc10101fe04e404f46718002250c00680090ce216242a689510b82170c4ab894f1852305c5e689608ce300044a180a1128200340048bef0a9a254404b8b9f12a630a44b08bf701fe03f40b68bb91882253c0138b7b12b61394338813d12ae011460b86630392257c28982df0f3a0a9412f87090fc93106000894308a200844ac89450dea2e6a5fbcc41179b21344af4b9f801a2fbc004854d12a200044a18667188e0cec1a38949128a2f345cf895a97df00044a180a117de254c2c785950b3225444ab894f012e21644af8c4101fe03f4010819117ed31060008943068a0d1c5fbc94d186e25125f7c0a117de25442d0895717ee2554405884f12c12fbe5f78c411885314e36b800b000e0cec1a28347129225344a2820303fe0a540eb895f0e02256a628c1d10da9313e2c78bca989b1c445ce4c4b8dae00044a18345068e25344a28c3712be1c345ce4bb982da157c29f867112aa255c305865c8ccf00044a180970142250429e85830b02157c24c850b09ca199c23f84570e0a310c013834501f604f45dc4c4983a20ba25bdc00d000e1b9c5bd4c478002250c05080970a7a03f42c0816d0cd2182432e8956988b096c0224c438002250c0508941012e14f407f855f0b06126c0134c418002250c05080970a7a03fc2c080210cce253c2d58956987700340058c3b12b230fe37a868a977b07443664b9f814200340048b9f17262e1a5cfc0a1177a07445cf4c3d8dea1ba44ac895b187719d42288c39838e1a7261bc00b000e1bec5934bef8002250c19d8949068e2514050800b000e14f45c985830b02199c4ab85ab129e2fbc0ff4b0f961e207a613c67b0d952f0629a87950fc12ee60ae8196964f0a5410140018142033400080ab12922ee4187832d0666251c4a682b518162584593880d1016252c4aa839302320b642f8809c977300040558949178202840058009175a30a44b087ff019a25040048007184e25345e580df12a205f44ab8bb907d60f8c1f4805f1296213c31b881110821eb44ae4c29901625545e58c28986b01441e388e5911a24a44724c3383a21ac2615c1cd0e1e1a6a613c3d917862efa46ec93711b92f665e5895097ab1b845754bb9856a2504183830d067207444a28023177a1bec37f86f50dae257c4a789590b7e14d45c74ba38cee1fe2000c0a112a60004187832d06420ccc4a38949129a20145f08bc312962f645d2400192a602845e08c27129a2ee44b08bd91746002c00480070596037c4a38149178600044a44bb99746002c004880b12aa15041658c31128d2e8e0068009185500064a98c27129a0334006800b0012001c165854d01be251c4a8853d1746255c618896117aa256c0008bb910aa257a5eacbb517aa2562618c80d1012252c4ae8c2f856e30b633f87f8984f00340048c2718571ff44b0880b12aa1534614c5f112a1309e0068009000e153406f895102fa30965d189569843073438786770e9e1a6a5c9c6e90dfe2e4a363c34317c900064a9853d02da25044ad8bb912be2e444a78001004a25141a182a90e1210a410e83db0d8d000637f8b6d177a074c0004bb9982e30845dc4bb386862eca5c9cb9312b5305e00680070df2305a610c00d000e116c23c8c21129d308e15b838705ad2f360eb8bcc98431be42484891923a21ce02888731121307e20487c70cc13076290866098371fd43994bf78a822fda60cc3cd0849305e290849497af18243304bc18b3a02844a985af1782255c5eb8960982b1d8c0224c1384fa0da2608c6191055303e2288698981b1d9c3f54bf58ece)) (q (ReplayFast.packedGroup 6 0xe845d54bdf8f4207bc3664bd9867a0c125e6c5ff17a6207c3008baa9793136c2624bc3908221141ee8b58977313a45d7c60100892eb62728454974b139422c46f78dee2e944f586f114c52e9637e86ef13e92e4e3d087e88def1bdc5524b8996b62e1e3b6894e96f719d434e4b6d96b61da44a74b5b903e0e7c4a746f794d21bdc4fd4b1b8a82255e2f285f70239253e2fb8b1a927f1e8c29587e88ccf0f64422440f8692064408041df8142103c4a68667128a077c1958947063e25246058961061e2f845f4493d8b8a19ca335c39d05b10a6e23b86ca83bf2efc00089430cd6254c5ad8667128a2e1c4a786ff189e25440508941004e103c4a68345012e03fc2e08957005e24fc0058007127a07fc1018b7b16da305c133829b11a6219444388c300a202cc0ef4b878002250c207894d0cd6254c5ad8b87189e25442e183450142025c07e818501fe199c4a28baf12b6002c00381ff03a230a45c48b9318761b5425487f30abd2e4e4a087b30f62017a5c4c4a318752e1e333894516b62e4c5ec4b5b881e25340008943068a19ac4a980a10b1e16544a8895703222f7a335cb5b129e199c4a286ff0cd62e1a5adc001128616f45ad89510cd62f2a5adc667128a2d6c4a3832b17512d6e207894d0cce00044a18345188519ae050866b129e16942d58c2512a119ae2c4840f129a199c4a280a1128219ac18f832b1292251c5e183d707aa017c23a8b750b0a254431885a112ad19ae00680090cd6153c4a8466b974a00044a180a11722256c5dc8ba91292251c19d8bcc881f199c4a28331000e002c335894f0dfe07fc0e880a116b6251c2078b8912920ad41844b898002250c4a086670cd6009c0508945129e1bfc5c489530b320cc4627895116b6251c04b840f01f205b4005800704060a544af800d0922116c5bd895b03fe07441738c3d080a1b541b987f505b1103e2078667128a19ac4a78b8912a616645ad894700160cc437f800704060a544af800d0922116c24a851316f6256c14381ff03a200044a18c3d0da61f9c6298bac97132e2433389450cd6253c37f8b878002250c050800d0012001c248845b170e16dc5e44b899282199c3358027129e25141988001128602842c485a50b5625444ab853d0b022ea44a380970cd203ea335c66b128e199c4a28b5b86622ea2335c667128a0cc400580070cd62e244a98b5b175e256c5e589511726080c14a8c40975f00044a186e91736313c4ac895108a2170c04b855f0fee071c16d4b5b9712254c3358667128a0cc42078001128602842c7859512a2255c04b8bdf1726061c5d783311282002c0038c3712be1c1c29a8203050e1fa43d08b5a975f199c4a280a112b62ebc4a482b50612067416d4b898cd6199c4a28331014200340048c4b179a2e244ad4bcd8cce25143748bcc989719ac00089430b7a199c4a28331014225045d28bcd12b62e4423c89510b0616142d087f312ae18c431a8c3700be257c3d081ef188f1c1c3664bcd8cce2514050800b000e2ee44a482b5179a0c22335c667128a0cc400089430016001c19d89490cd6254c6278951172607fc10181d7052a256c620c95f0e0e30ea61ec79d185330a44b04b938dae30f25c5c5fd008919ae0008943067625243338945066202843358b9317722e2c4ad4bcd83a207fa5c9c667128a02845c98bd88cd700044a185bd067625243338945066202844a08ba51772256c5c8847912a2160c2c285a10fe630dc62589570d9619ac4af4bb98cce25145d7c00b000e075c0ff4ba58002250c2de8667128a02844a086d717261bd437d86e912a225644af895b0b4219d423c89570d961614335c7a10f3e2eba333c0a1179a0c3c5dc8947064e253418b894917c2252c335894f0cce254c2cc8ba497bf025c2e080fc979b2efc5dcc00112860d1c33389530cd6253c6278951012e00340058bb912b21bcc3454bb9839a2d8e15c82da959f0eac20246678002250c33385890b6e2f62333c001014225043338acf128e2f345ef8327062e25344a48b630b06160428586351772017a5efcacf177d2f365ef8acf8cd6253c56789510b4a2f2a567c00112860d1c33380a1012e2b3c07e86690b01199e335894f0142255c2d58bcd1882251c623831712922d8c3338582988f2efc620c9571882311a626c13d17e9311e4a8866b129e16ac5e54c41979a00044a180a11282025c56780fd0abe160409e84e502ba01140cb81c907320b7a5e6c00112860c3c1a38bbe8cd702843358947179a310418b8949057a19c2620c66b177d30c6140821c97ef252418b8ba897bf251c5e6c00b00120c3c165466b8002250c33585890b862f625d6c73b0d1a2562335c66b12a600044a183470042028407f80971743313c4a8466b8002250c0508021068e16f407f809712a219ac4ab85a1179519ae0008943014200841a385bd0202061c33586d7189919ae5d084b30cd616125d0c94108ea017c0df81e183c2086a5b1c7f70ce3078c184466788b6199c4ad81eb0cdb0af4184440f881e25445d68bca8ccf1b9c5b1440f8ce20c3c00089430142103c5d68671061e00044a180a10cce254c33685c3129e2f344a38327062e2dec4a6894912b62f840f58ba112952f3600089430cda170c4a7866712a62eb40508bcd12922e9c5bd8bde979b19c418e894d061e00044a18acf0cda) (ReplayFast.packedGroup 6 0xe740fc899a96c703340da898f035e268c6498373073a266c650807b16c532a63a18ca7888e1a1a650c58903f226bc2dc899f193711142a641f9866a05f420581f901bd324e01c809d05bd3246646854d00f60b6a62bc07100de1cec39e8c5698d70e4c6354c8d856e31aa58bc37305ad0be6404881113860f8c4cb415585f226dc0aa89bb162e2f5c64889be97af1cf43768686962f1b5c38486870e7a26fa0aac2f9136e06bc4dd858912c62504037806b00c21a1464989bf02aa264c0f58219042a1c2c187833d06720d044cf899b131e261c6218443087206dc4d18b17134e2f5c0bb803710f62194431800500fa15a424380da82ef05dc04280d897af258c4a08061014a0014431886510f600dc042838105912c5e4c385890b6626bc2e6c52102fa198a0aac6850d0610d44db81f512c6250464689af02aa20042e68b17061e326c4cf8c43087214844d187d50f9616dc5eb8779130e07740518c9f800a231464ec93710cd326e038806b0e1611e42574bd784821624341868512c625040308c43088614844d187cb0b6e1ddc3ba8779130e270c17480a707520144443886510f600dc0bc8bd6962f06bc037806b03ca08522e6cc8d135e1a144db81af00de01ac2e68c9d043e1c2c4cf8c43134616dc64c89868b9b1a1434189b703ea06bc2c48963128201bc035806103a2086410a870b061e267c62184430a42268c3ea87cb0b6e0904135898703ba230c432887b117200dc0dc808502f203620aacc8d135e1a0c34289b703ea06bc4b1894100de01ac03089a7162e074410c82150e16267c2e68443087214841a487d50f96266c120826b0eee077446188c5118e2194434886d10f6219c4458037000a0144083c17b0162041c30b83b502a92c5e4d381af00de01b40358c9b014202ac4c38b17061e0c5c10f80f9131e1c2c04b85c6962f269c0d786850b121a0c64d80ab130e02c405980a1135e258c4a0806105d20ea464f83470692263c4cd81b7076e0ecc4e187fb1942329c1ff8bd70f96148428c899f00a2170c44489a310d210fc58b4bd78ee21f1c5eb884a994f1f343ea840b0eee133c652c17b19472c140284ca187520fec1fe87cd0ee2212c304865c993f0ea44d7806f00da01ac10f80f90e1601ec4cf85c70a42025c3ea898f05920dcc1fd84211335326e4d389af0b12159c30486151386326c64ec30f05d9326e3fd806f00d6085410f86bd10960ea41784c9986420bb264bc45b0ad132362c486830d0a26dc0fa8c8d0e16267c6218443134617042d98987134e0c8405582ed0156258c4a080610ad2121424387d50f96036c06e824104d604a40ee8af5806e2bd44614c8d886a06bc2c4807100de01ac10c821f03a23232649c2f9136e1c246494c8d991a11144cf85c50b7212bc4c389a708b632560558568992726ec648cb7318c9323e1238241081532364d1830f0b8216cc4c389a7191702ac17642f993760be44df873d0ee61b640d785890d0e1f3412081f512c62504037806b00c21aac35487cb0f9a074421684cf090a13b410a830f191621a4433887d11de001401b84490102152a645c26712c6018444488c511aa23ec02881db052e11bc644c3b5159702cc17542f993760be44048aca990f05d41da8408959721344e142f993761b6c17c86851595316e037806d064e0c5c62d899a95972b2c2f88c85901e26aa63ac08505912b2e2c4854913451ab6044854c85f306bc037806b0d0e10d4356899f088a268c63a830f042a0744355830f137601bc03687710f0a270c17c8993063a0c5c4cd8b71131d0be618787ff10860f6417c899b064e0ccc4c78acb130d31d64dd81af086a1ab44cf844513461624037806b18ea08540e886ab0d5e1dc43c28465090a270c4d385b30b6e1ff44d78987108621041d4860905d2264c1ec899b190305f43304c75937606bc21a86ad133e11144d1843919021dc43c289c318ea1abc23289a70b6616dc3fe89af130e210c1d482e913260ce419e83e3131e266c4cb817d19070dd42024c758f0a270c3c38771035e1624642899318ea0ea46438349130e320c1754c758d4e1e144e187870ee2258c4a0806118ea211c3fe8609134e2d342b54c8780aa014c1d483ed190e263c1c982b70ab60b72643c99312c6250403082c1069a0bac2db8b4d134d32163ff884307c631aa640c5890d521aac22d8465090a121c23189a70a7a16cc2db89af130e32044c9833d133605f433080dd0c12028440285869903320c06e8c8102fa263c1a1899a9907258c4a080610146029c5704c8192c6250403082eb01ba036c0a5807d15c11ab6038806f00d61c4c3f48219095e1dc40e8845b0d5931fe3b88c7d83a21aaa63dc32718f30dd41634c77969a264a63ac7710ee6210c42689be98e720244dd4b7380e201bc4268b7298e31cf46214c6f8c2a1592636c70b0d953186630868698d720444cb4c6990f600da633c6a9136d319640489c298c70f4c2134c438de6310a630c435095d2bee4328afa98bf26dc62ec4650ac9316e629899298b302242a54c578fd626fa62ac6ed137d314e1ec8428989702241644c43888a1a1a5edc54117b531062c385810b7211fa61ec7f90bb62f22482c933120930ee26c8458986f216c6148603175530a640f860517e90b3616582cd061e0dcc2154c25867a2fa60f5821c9757))) (q (q (ReplayFast.packedGroup 6 0x182401e803913862cdc30385410bae176468289bf19761d44038806f1a221f9c3b8872d18d6266a68ac1b50d1531ae037806d10560ea44068c6a8e5b01bc03887510fce1dc441583a907620edc4cb8993057620143fc872d06e1344668887510fba344e33f87309a231d44038806f1a1e1dc43f5881b10b6266c415880d07520edc4cb899305760daa687c07100de1fa440b87e49a0b00f401c8b370c0e19942a089af138634144c988051a1e34346394d0f9386199459b89af007a00e430385411a0a264c30489a319ee267c4d986ed101226ec40289c31a1e19ec3fc82bb101a265a687c80513861824038806b007a26dc3bd86ab10561aa40e88459101a0ea422d8997095a0aec2b8830c9a1b19dc685c2bd0ff134164e189a30c123412684c73b0d0d341e23c89b69a0b33dc2d0880d132e20244dd856112c601842a486590a32340c4db877b0dc220ac35586a904de0f14216846f16ff2dfc0284d03900219ec680c2bf0ff133fe2d18cee99fb02241654cfb83ae1aaa67bc59f19d7148432c4ce7836a0b1a66bc7570e6133263a887be987b01b40358b77817e0cfc0804b718b5231625aac67b0e612cde332862d10db26ac434c80b1385219e037806d061e0c745b8899a90cb261c431c0bf020120f6037806d16ed199602b80530cca19442f586528ccb268c4d3860900ae014c33289af0c96339c2e885d916aa1fc43ff87fb107a171c2e489b710ce0b04066858b12c625042b385650a92152c039842d000a218c4328893011a04a432e4867819a264c2c5860912c62504036806b00c2263c18b85670aca15242a580a100e602cc216846d00f603e457082e910da00144cb886706d621a41c68889166e266a5aacb550cca339c2e480cd1346171c02980570c9617444d389af0c1201b40358039057e0ae415e809f132e032c07c886d9326263c2c58963128201c403580610ace15942a4854b00e602cc22d842d086a022c00284af10c621ac432886d116222ac4678111187a0fe40bf865c987b264c4c7831713360d2c1d583750e261c2c174840306ba26fc4db81d910220a4c1124b5599ae1fe43328ce70c1233ac5aa86790c12268c4d38665135e162c4db8c5d133e33dc36b885119ce01bc03685c91992335438b8349085210ac41f881d187933264d989b710a201b403589bb1992055467d80f906920cfc4c5899303ae1aac390868899f701bc036805301da314c0654ceb99d61fe267cc1d7131533de038806b00ae00f42408459095d33d6044898e99d7268c4d389af0b8e266c2c5807100d6159c2b2854b0a92196432e807308b610d421684cf02f612bc33f86d71376258c4a080610cf200144d9886302aa2194344887b0e8a00da332ccd71346269c304807100da01ac3328ceb0b1e15942a5854908b601ec21a80fb095a261c4cf8cd9011211942228993131e26dc4d987ff056a19d43fc4cf38202261a678c7e90fd61e743b089b70db626ca674c58f00de01b466c854b132602245bb898e99cf268c4d3858f19d6182402b8053135e1944674899b19ce261c66c854b13260224605898e99cf163c036806b19cd33a62c7806d00d633a4677c17d0cb933b614a820099d702844d189a70c12337a66bc05700a6175466b865299d3261c673cb4101f5339603d808905b2263a671c59118b133860298039023d337e2c7856699bb02842b34cdb80da01ac02980fb02060bdc0654cd98156159a66bc5d5007a00e430386330a8530f602b8cd7035206ac61e873099af015c01e87350bae131266ac07100de1e5c3a887e699a70a543e64cd18ee21aa2667c45b095d333639e868899971bcc5b44cc98ab601ec2c48cc2998f067410e4cc5886a1532661c54b134533060f886d4997f07c43684cbd82fa307265dcc73138532e626385e4996f213440f4b998ffa2e6265ac5210f9532be29087d4995b0ea41e08c6b884e0e344cb41f98ee21aaa0aac9bb02aa262c6358155131606d44c781af137607e46574cab88861a1a648c43908ba12420fcc55b03f12d8e0558ace83f307e40aa898b036a263c0d789bb0b1200e44d18c8d195626bc5b18c9105b611144cf85c501392d8e4dd8155131606d44c78c8d035e00e45b18cad1967027416e4cad937605544c58c6b836a31ac4c74cab934632342b081af0b1219542e4854b00f60b6c5b1c0f518d60b720fcc589134e07e42db8b6313461a142a441f9835e05544c581b5134e07e46568039013a05544c581af036a269c0fc8cad134632cc65589ae996716242dc899f196311142a44cab934e16240aa898b036a263c0fc81af195532b64c389a71316263c2c485b50b66267c4d78cad06a20e742ad89bb195f323416e4cad80320c3c4c7896300c20b8419b82b5133605f406f80dd00f601cc16e8373080a102c0a7828901722284436888b00a2145c3314cab930e0c3c15c82dd06e60e741c9881b13360d444cb817d100a101432e83a90762182442289c29943075c3574b638b7a16dc4cf8c43134507e60aa898b036a263c0d7858903f2261c2de85b7133e268c2228b63192701ec2a64b6380da01ac07c82df014202fc1ce83931326266c4cb831f159f0eac17541f982aa262c0da898f035e162419a8b630b6626bc6498373073a0e4c0fc899b132e01ec0be82db056a2b3c4c94c939376323416b41f986e6) (ReplayFast.packedGroup 6 0xe741c9899b132e0fb42a4854b086a349467a86770f71358e16688691abf1ff44204d25838e1a7a674c5891961172e4d585530cde0b342e5861f138633a44d18d5f13261ffc42283e31026265a67ac7710f3a1e9c4df8cf51a9226cc6b1898b052a1f3469284029ac701bc035870503d6087410c8339035e31ec4c74d499a9226ea67ac6d70df21bb437d899f1366262c2e28b7b130e073467a4d5f9356187c4e186210c3a16242a585491abe26dc3fd88410f4e32126b0c7050d31357e62d8d5f1ac20ea442387711ac6158c17386b09ac716244b18061128215a4232846b133e17144c3807f15c20bb26b0c2eb12c601844a085630156261c2e2899f086e2d343574d5f98ce1b844df4d5b85d62d341744c5b861e316c433c867131d355e445805099d317ec2a94ce588ca15a262fc6e715d5172e4d585cb10d120f638086988faf0ccc190832d1336264c41e898e8b97154c2e5866f061e316c4c7858900da01ac2fd88671346264c179899b0666261c2a5856700f6028407c45cb8aa619bc2c482cd00da01ac2b28567014217ec4d1854b0a9201ec21a85cb0b8a03e44cf84451ab2119424289b3136e19d43fd8841108a1dc462f89bf0fa61f2c39d881f0d3210343828d571335172e03d89a30b12159c2b2845b0ac201c403589870b96336467480cf011212bc4c9899b131e1ffc15a8841108a0ea4202840906e6207c16e8ce50fae083c4df8d57852a262a2a9c58913560b3401c803d135e181c2a985b70b86269c4cf860b1016270c68dcd270aca26fc232884d18be26dc35ac7fb1081154e4d786b50aa5317e3ce8c5e99e31d8465b4c6780e201bc36b8cf08aa7202c4e189870aa626bc1668c67137e162462b89a70b6a1ff44cf858710ca3564290845b0b9a198c249884502fa034c1d4899b1aaa346a633c80b1386261c2a989af0b120b344268c57134e16d43fe899f0b0e21046ac845b0ee21e746334c578c16336432e899302fa1ffc6ad46b590d2154c2c482cd1aae16d42db8573133e261c6ac88650b9a21144208d610ff2357c4db86b50f4e19d44dd89b318ae05543444d6180a60bec06145cd909a21444df85cd1335357e6ac89870142211442083a90ee235746aa899b02fa1aa4331848b01b935760508d1b85d6264a432c8651a36264c6adcd551335356636b86e70df226dc5b989be9aaf269c30589a7014216242b34d5590a2199a6a9c06f00da0ea41d584291335354630585669a9f14843314cdb93260c741d482cd19b6353c4d38d410b01353e038806d00d616543058d190ace159469389870142116c629899e99b7155c29e8cdb134e261c3058d189a9b14f45724d4b8cf226ca6a3c4ad133d33864268ce09a7f08dc1b44ce1903601c40358057137e34fc3f687f10ffa1fec1b4836b134e26dc3708ce11a8e26ec3b9819f0902213c40b85f113462ad45ea8549133e10d434f84ad136635260aa8ccc9a8f34fc40d87f106d61fb44168ce10bbe2d726a2c2d905ba07341a84d3f90360b34029803910960afc1b5811f0bba34fa6a1c4350a91350605082ea9a7f1fe402b80550cfa19fc3dc4d3d8ffa160269dc2370e6534e60da898a9a6f02842b54d35835e1a22699c73b0d3534c63048cd89a3b34744c54c5398a603ea68ecc25136d345e11b873698d71c4c4c5466587520baa166c2cd0cca015c02985f10bf6192a5b3c05301ca030a432c06d00d60c3c18b8321131e261c2db809702050b36166866500ae014c2f885fb0c9d0b3663589bf0c6626bc332860900de01b4693899f0b6a0b3443289931a2e261c68c85af0642266c428842b08520dcc1ce83a9131e19745b382c89a2f19942da807100da01ac08081030af2314e2ae84ac90cb01b403582f31336346443242f380de01b44288c52859b19943048633135e31ac4df8d27133e16d43fe853d00e201ac68b82cd1a3a34c45ba84ad05e611443fc867d0e2d34c636b89bf08b611e44db87171a1a34be4dd8d2b8ee61aa268ec33d0682266c68c89869a2f18cc4d78c6b137e1994304807100da01ac2da84b5096610d4228855d08b615e423c89b301f626dc55b89870b5e1aa43438b058f861962166c633135e31ac4df86650c12349c4cf85b50c1218cc4d78c6b137e1994693899f132614f468b89871a3216bc4cd86590cba214428c851f02f205cc695845b093211e42af807b059a1c4468e834e859b26dc36b8963128201bc036806113661c5c1a186af131e07641668051036e2c12695c7fd00a6030c5ba4d178c1218cc4d78c6b137e199401e863d061e349c4cf89930ffa14f4038806f00da01ac02b8d1716ea12b4050843508a226cc2628bd7137619fc3fc82bf03520bac4cb873707520eac40b881d084e266a68bc30f132618f4037806d00d6015c01e845b0af211e407d84c5136e01ec04b898f05920dcc69587111316345c0eb8851084e34b61d482e89a5726dc36b89bf0e2e0d24354899b0ee21dcc1ba89bb132e34a633f8b5c9a4f14842d586589a4b0dcc691c73b103d348603d8d109a3b34743324d1f85721fe268ec7fd0a7a0ae45a94d1b80da01ac187831d0666264c4c380bf0b6e040268cc5af19dd345e1a5809706a1344621a855e9a0b06d43444c85990a26ea635c63d1356213459bccd50e5b203c4dd4665807a00e4332872d0c6618f4303472d8cca)) (q (ReplayFast.packedGroup 6 0x15c01e87fd109a335463386b5108a357c4db83a90ee2154c4cd86a908b6161c33283e3098e2c6a332c0a1132615ce18e82ea8aa7357c3b887fd108a0f644c986a90cca116c050858685a30bec2f885530b121f0417d896300da01ac03080551282015c4d185eb135e336c4c982d10fda1fc440085730ffa26dc3de89c30dc21dec40489bb0e5a20ac30d86190d521aac2a4854b085a01ec570807300fe0bac4c3830f01f11cb617d83a907820edc4cb899b195a0e3440b872c85a3154c1688c410cfa26dc3708d4a988319fc16847d78752264c037806d07820edc4cb899b071a10840768c4085a30bec2a082d10ff20b3417d8cdb0fae154a6a9c2cd19c221123ebc9930a82161c0508053018603b415f89970572263c18b82eb0782354c1d589c310a2266a168c2fb0bd626bc4d185530b1215041668057007a116c168847908aa267c37c85210ff20afc2478445136635dc2f284c70eae1f5a6bbc05300720472168ccdb05f6154c2a082cd0ff226dc370845b00ae11fc2de849f132601bc03586af0d5207440eb87710ef6262c4e1821d0432357c42882d10699336e17d855319b635dc40285411a1535de4db86e10cfe352e6a48d4a9aeb1f1c2044d65888a123a66dc80505f6150466d4d39902226ea697c2bb0ff133e63b8873299b719f46854b678ee21f2a396c7310bbe0daa2a9c55305f61504166872d13862d9c2bf858108b6200466d4b678e5a270c16682fb0a8217ac4d785f1134616842a98b67100a15f422d8c09136e11e44cf8521057a123c5a984451365336e60489b696cf028439689c305f617ac4d785f113461684037806d13262d9c40089b719b60bac1d483c1076e265c4cd838d084231041a48cf905d9336e036806b061e0c844c38c579682040a5b3c9930e5a270c037806d00aa014c5b3830f063a0c7c18b899b1316263c1ce842107ee314e0df8c2296cf264c05082eb1326028417d854100de01b41d483c1076e265c4cd838d084231045b382ec9883014c0614b678692262c0eb89b70cfa3402396c2cd05f615042f589af0be2268c2a987fd1ace1604050872d017e264c332899b063a0bac1d483ab108a21a667089968ccb21444228c5b0cc91cb62a08053130e1cb4061486587521022396c0a108b61ff42d08d55133605f4199866301b21484044899f131e11e415a89b70ff219fc69745cd8ee626ea2a9c6f91882267a17dc2cd00e201b401c803d1356154c17d86071aca21a217dc55313560b34038806d00d617ec4d7872d137e202c4e182fb134e182c2ca8d2718ae267c4c385650ace116c0508c5285f70b344d585530b9a26cc40589c300de01ac01e853d0ffa21942c082fb136e353422b855f00f619f43fc81a7057a0ae40d08b67131e085469c82ca85f70b342a989ab0b9a26cc2fd89af0e5a26fc40589c30a7a359c22d87fd0b021bb435487710ee6212c42089bb10a2266c66d82fb185935364008d4c9ae706d416546b5909a1e7435a4d7180e201ac02b8b37890212ca396c9ab0e5a202c59b89c28e5b1cb44d54d6f80e201bc3b887850fce1d444dd4cc980e201bc02a80571a1e33243f54cad80de01b46564ceb8b2633aa6b5c0fb130d35660f286cc9a3710d42484d078dae1be45c7899e8d231a443fc45cd9356346c2e689bf0e5b213443445cd935617344cf872d10d13106038806b0dae1b8468384b28e5b346c40b855313560b34038806d00d600e401e8d65135e181c22884ad08b61cb44d3886d8c1616542b2472d88a21ff429e86791881173668d872d0aa626ac166807100da00e401e886d1aca21444d78607133616ac6b587fd0a7a212c2c085cd130e02fc66d4d1b8e5a154c4d582cd00e201b401c803d0ce6346c3034b8f80e201ac5c74d1b90d201c40368673135e01ac6af89a70c16165468d899f08a22e0c2564c858a42123a396c72d1ade26fc3b88553059a01c4036806b00aa00e402b803d190a1cec40b87570ce61eec3dc89af0c0e35c46ac899f0e0612d26b8c451133e35666ac8cb49adf015402b86770cea1ee2642c9ab190a21a26b6c61f0ac933a62d28548990b154c01e803900da01c41668d650c0e26bc6428ce9136e1fec4d58d6d0d321c0c35d899f0b9635aa6b6c553007a00e40368071059a359430389af190a33a44db87fb135611442aa899f0ff235ac2be86bb03421a6a6b5c06d00e235944d789a70c16346a674c72d0aa60b34038806d00aa00e402b803d0d461ef467486071acb213c3394ce980ae1cb402a86a30f7a1ee44df855313560b342fd89af19d2267c6b2847f0aaa359c4d38d698c16349a6b3c7fd0af935964cf89bf0d321a7c38d81af039a263c693860b134e1ff429e88651ac72cd42af4ce988a21a7c02b803d033e32362628736990b16542d589a7133e1ff429e845118831fe43ebc1a10d3d1cb64d58c850f2e21a22e5c53d0af9154e4d582cd00e201bc02a805300ae16242a9866f0b96269c2d985b90b76268c4cf898719d226cc6b188690ffa21143968cd50f3a1d843f58cb713762dc44c7839d07260fb42a4854b191a10d403d8d250fe61a4462082f705b51cb633785b3134616e44cf82cd19d226cc43487fd108a1f5c3ab872c99eb19d40e687050d391f5e2dd89870b66268c3eb8b71131d1f5e40f83a90b76261c3eb85b31346162402a805300ae) (ReplayFast.packedGroup 6 0xc126e0c3870716027a6dfc843108a143c0b3805e9b7b07e44254dbb980e296a6dcc85f0a6a1fa26dbc6150acd36c64d186151b6229c46dac18f10be14d46d9cc150fd52ede19e82bb070e2eda6d8c9a30c2a187c5388a6f10be10941c583890bd201126d7ca7513461b5c56186db0dd21b9c53989ed14b60aa4210838b071230546d6c0451b57113c34c4da98d56159c0e880a10605369e42d84289b4b0dc41b481351625368e1878317140e36861c384209b3f1cec3ea4d9d8eae1cca6cdc73b0e6530563b28c149b3308dc1b84d97852e014420388d29b2b21445244d9388de234c47cc93311f136463bd86aa9b1f07ac1824d8d8de2334a6c5c1f106190fc6020803f0edd0fbe33a84770da10c2e1f8805907dd0c0e18587f1060530164018c049b1311942b54cbf8cfa200c65f459b8156166c2b44d8781b603640be89f3003229826c2c2bb06d20dbc1f0811e9b0711f427f850d0fc936061f08b589aff18143018044975f17fc5d74d7d8c2619846bdc4ed0ac935e60208043074d35de0b483f29abb162c2a44d498db61aba687c2db05ae04fc04e4cd587ae02ec1834cc989c614da63bc3ab05d12bce2228a5e91fb070434d48b587c632ea444c7a507ca210a43ec2a10f4a1fa2434c59f196120ee02f883b10d121ee1f588698c8e2112203c933110d05563d38d3a81a326cc1668155136e034436b86ed137e1ad468789c30f2a31ca068c2cd05f617ac4d789b7007a17c44d18561156a01c40358549080e10d422289870b92267c25684b508b61aec35f870b0e0e152c2b48565131626fc06780ab01a218544c989c31aaa212c4cd83a918d5101e4db803d05f617c44d185610bd62ad44d7807100da01ac2a48435088e111421f899f0a9601ec43486151386101c25680fb08b635e2434c07b133e03344db896300e201b40358061128215942b386590cba116c050807309da052409484af01f211c4385830f11f623f44c58937125e21f444a88b5006e02340bf872d83621ade1bf82c6880f0bec16687fb0d6a26fc6a4867b0f4e210440b82fd8e62176c35b4155807a0bec2f889a30ac217ac55a89af1366258c03089410db635dc2e480cd02aa152421f854b0d522e1435785690aca09c45a680730c2e0be602880b5111a24a44514155807a116c17d85f10ac217ac16689af156a35dc2e385c913661b6c4d1807100de01ac2a48435088e12bc2a58af313860bf44268cd50e2626ec0aa898b0d121cec3f387710d56075c4c987ff05f2211217ec03d05f617ac4d785f10ac22ad44d182cd1aee17242e3845b0e5a266c4d986db0a92111c0358071086a12bc2a58af3138601ec235846d0d46258c0378061128226fc38b88690ace185c17e86ab03a2222463b8215035e1a243a4803710f624cc4438051051a1f4c32b840698ef258c030894106820d1c4c9898f01062b82203c1d10db6258c037806b00c2250410a81af0d121d243e4803710f624cc443805104de0764204840713260c9c1b98cc9131d22260e8806f00d6022c4c78347037e085217ec07b0db6258c037806d00d601844a087710efe0144444893710fa31dc33187c30f8e1a240d78d5d006e04b4045840b131e0c3c18e80f9042a264c17e82da9abb06bc037806d00d6323c123830f063a101c07c821513260ea4180884a98ef01844a0865702f600dc3a482930fa921a603d82fb0bd626bc01e846b08da17c42b08ab5059a258c036806b00c22504050856300e603e432e830f068205d44c98ae10d560ba43b883a9075621a44234af380f626cc235846d0db61a8c4b1806d00d601844a086150ace1964050807301f22bcc4df87170ef60d0463b86aa95e7120c4b1806112821f0457985248e5b0bec2f8803d0ac217ac4d78ab51aee171c2e486a3134601c4036806b1aba270c30a85490ace10d405084af0a9601ec07c833f0692264c39687169abb26cc36d86a300e201bc036806b10a2316c2a58d7b0a9201ec21a84af0e2e0d2421480f905e60ea46ae4d7b90a233540aa86890e7632dc1b9839d058e263a62dc851061e316c17989929aef26cc6bb89a29af302842b44d778d461584038806b00ae152421a8445133e35be24084ac9a9b1cec6a5c2950fa9351e038806b08b611946a34cdb8db21a1a664c2b505b132ee15d830c995b1e9c4204c6b852a1022433c6df1a291f5e2da8d4c8ae726bc2f389a28aa70ea46a0403d934e154c4e182d1137e0154029803d0fe2200440289930e5a0fd440489bb0ae6206c4068d3f132d15ce4e1872d13360edc17d85eb135e17c44d185a1136e258c03089410ae51cb64e182fb0bd626bc2f889a30b4226dc4b180611282216c6568573999235bc43386d71056186c30c86a90d56152c2a4842d00e62b8201ec9a70e5a0b444df855313860bec4c98541059a00f42be858701421f5c433885b0ae6266a433c2eb062e219a58dc31705d500f62a982d1137e00f44db845b05f617ac4d785f11346168402a805718d61dc43df875116361aa42a486db086a26cc33b8698963726dc22d8b1a98d7343c36b89b708b6015c357847f03ae31aa35bcc410ff100f617d8541059a015c01e86b70ff20afc6bb85e5098e1d443ca8c4183521cca35bc6b70d8a343a58dc6d70d511cb64d3855319760bec2a086658cfe342a2a9c2d1137e0bec2a082cd00a6)))) (q (q (q (ReplayFast.packedGroup 6 0x235c2b08ddf176e369c538885114f61854538838d084205b432e4e118ee629dc706c2371b49379e0e887111bcd381e0d381a506d110661808a1f11ae10646eec9d11b4702ac703441991ae377c20c8ddd0ac22edc1548a791b4e29c44288a7b1b4607446c881e514e9368e4288a7b0c2a202453b8da314ea19ec5c186d09bbb10641548a791bbe0c0450f88d70e1629d46d18a7110ae369c53d89d1186302ac6184da38602287c4288a7b0c2a30c43bd8d9105ce20aa20cc301143e235c7068e1106e60e1c20c8a071b460b1c6ee81af03a2087c17680211c2702ac4e84e119c1a377c1808a1f11ae1584210816d176e382c10e885114f637340e88d9114ea07a470789d101563262707c9a3030a017c23b880914ee19ec3d486ca9c1b0c0450f88d70e2629e43858a75134225444b9885114f630246c8846d08d62d346184e0b802e00844e880ab06420372704c7a71095381e6188dfe9bbf377c6ffc85114f5377e05088d71863217459ac56114e22ad46db48d78602287c4d18a6d11ae29d423c870b10022b4c59a86751bc21b4450381d103d20c5c5f58c3114f6376e17680a11bda161a5f5c9a305da02845f54b3594da235c53a84790e162b4c40089a3166a30c453d8ddb0b06161c2de85b91bbe0a7c6f64ddf884610a41c5815d0329376e5368b3511ae29d4385830108f2376c6ef4df58ee21dd46ff4b3594da235c53a84790e162b4c40089a3166a0a7c6fa8beb8b0e2fac6f68a7a9bff309c53b4beb90662faa569c8010fe62b4a6facb35082e29b446b8a7510021c2c23c8301143e02846ed89d10642030c0af836b0fea1b446f9c1d105d9376e2de80211bb312cc25884df08b12cd653688d714ea1c2c23c885114f62cd46ec880113460e3442e8dc50fea1fdc368858703d237b26ecc8d714ea2cd4180838d1bb6108259ac70b0042331a46bca6d13462cd446b87111bb237fc618c7fd108621146fa8645004220ec14f8c309bb3268c6ec82a310a237c453d4beb8ffa2faa6ecc7111bc2281c1808a1f062e37cc6ec4e05901229da701c6ab1c031df43bf83c980a223941e44df38b7a008407f810100f6107c16581af043d235e53689a311ae37cc6fa8dff94f637e46feca79055237ee1c684229bf31dec1c68423050e348c3e64df79b760daa6fac7fd1086211428786470c6620ec14f842308520e2c0ca4df391ae21446f98a7a95df149457780509be7268c6ec82a31be137664d1838d10ba37625f5cb3917d6212a6f8c94f1bd137b64d18ded1016017c31f8a6e9bdf1fdc69f4ded8c7637a64058a6e9bb30afc6e24dd78a1e017a2bfc7ef0afd37161b58dbb0841235e5398b3514da16f40108101030a37642de80210202107c46b8713043a087c0e881af1a92116c6eb48d78b7a0084080841f0602287c1fc89a112a229e44288a7b0ef6120c0fa8daf0e8e1d246c88c0903a2076422d8215035e1a2c21a842d089212b44788513125e1f4c46b8296966b0c0450f8a6d014237146f08a07166a0c5c17681d11bd2377a6f5c373167d37a638880211bcf070410d4b358e220c0450f8de1140e028459a89d1062a0bb40e88de6966b378450387110b7a008418b82ed03a2087410d841f035e2cd40814de79bba3796061815f1bc70afc1b54ddd86e6105c6ee4de1839a308a6efc38d1bb610926ecc0210b7a268c1c68423084a0a7c151818b00be011423a85271b932e942564dc59b8a37246ec4ddd858e06bc10b4ddb82b2030a6ecca7b071a0c04061815f1ba60db26e4c0211b9229e41548713198f331c10f4dd78962375621a868a9b9329b401080bd14e6371453d89a31b921fc41c6836906d6375439e8a77026e08bc4a7811e9bab1dec6d74dd3901208dc53b4dc99b8a29ec5368809101629dc537867f0a8234026e2ca6d0ffa268c4288b0790862114323863d160e29bc6dac80f14ed36be34487cd0d5606bc6d74db18c7a212a6d7c2871b5b074410a4d898a821fe2180c9a305760cf46e287ed100620143ff8a7514da29ec1808d890dae2b0c36d86e71b5e0aa45398a5b176e36c46d68db51b91374629a818f1b6537260b689a314e219842898dbb06d60e2c20c8db29b77055c09881949b5b0aa4010818b043e30540e58dac9b5331f41814da7804206442e281009b130cf4180830303a237144028a6d100629d46dd8dc5100629d419e8301060607443ff8a7b100a29b43f682bb13462edc6c886ab14f21dc43c282a90e2636e453b8a711b4a18541178da702da198428987e90fca10643a9836b026201125dbca6d0b122ad42ce89d10042103a180c33d1b8a2014536880314ea1fb405083011b121b5c56186db0dce36bc1548a7314b605b410e8bb70042005c50389d10b3a0cb406e4d899b92371418080a1067a1ffc53d880514da200c53a89a31b5229e415484290846056409d8389008a374452d85991b12185430f8a710bd229ba6e8c713043a00840624da99b8a200c53a87ff14f62014536877b1ba236a45758a5a9ba303140af8be69b53372419e8dc50ffe29ec4028a6d100629d40108dd11b5218545388dcf832217146e74dd18b122ad40c88dcf884a37040814dc99b92373642d8a789b9337143ff8a7b100629d43bd833d100a29b46e48da90c2a372e42e8a709b93217455a4dc78f9a06bc14382149b8b0cf415d8dc383c6) (ReplayFast.packedGroup 6 0x1dc40428a5b0b561484331816d08420a1c3ea873b046e2faa441c0371236220a443c38b046e2c4a364caeb14e9107e42586091a4d10663f184e30fd10f166f08a068307074405082ec810b10641a489d10686281c1808a1f0d9207d41fc8483061e2c1c53d841f01561674175897312a226841e183c5010a16742b340858c2a188c028888d110e24a449988b710ea007c06d80dd010a060a20fc419061e0d0c5038301143e07d41fc8483069227443648b0714f60e34536841f14ea1c2c23c8ad31002309c60d85b91a61309e1038d94983720044d184271b7e36ec3fa836d0d961b4413e81d11bb5107e536841906921b2460d87f1083e29e4154871313460e346df85351b821faa20fc7f1184e07d41fc8301143e120c20c830f069227441a18a070d922c1c53d89a3071a369c5398711083e109c6e98dbe883f1fb4143820b083d374e4d18dcf831e2f326d3cc091b2236b40ec8687085a369a60dc1f50602287c20c830f06920d0c50386c9183629e424183f913a22c1c6e2ca7b101629bc4d18b6c9b830e345fa818f084d306e5368c2703ea0fe41808a1f09061064187834913a20d0c50386c9160e29ec1c68c1b0b72370260dc3f913a22c1c53d8a71101629bc4d18c1b171229ca60dc9a112e6306a6e0c6a908b634c6404880b14ee29bc6f7862d0af9309e0fa83f90602287c2418419061e0d244e88343140e1b245838a7b13461dc46988a7508f21c2c40086d30d96309c10387f514f236e41c68dbe9a631dc43c2877b14ee29e415487130ea21f8a583c355134225444b988211b462c1c2ce80ab05da0bac1378d310ff629d4354846d08d637040a583c891cb23940284dc181ba036400f807d10ee327664e80049b7f37dc2134da787f226844a88dad0d121a1c0db87cd0f960a5c26788db089223d648d88f49a6334c44224b07934629b43fe8b069b471dc442188470ffa1fec3048a6d14ea167405582ed0d4e15aa364c301143e10641a489d11b46106420a8a6d0d921fc43fe83691ba629ea364c6c910a229ec5368a73101629bc2a08e05057e2e8a609c1151bc51b2620c8301143e0d244e88da30d9210641808a1f0686281c20a848303ea29b440087fd14ea304c6e68a7b07f226844b9885d14e2306e6c988d698271b243fe8a7b100229d43bd8dcc8d9310641808a1f069227446d186c896030a5c01b8b0111a91b263648dcc97d7306c1b448f1925e23c2364ca6d0d9210641878301143e0d0c503841509060fe40fa89a112e6214453d8c2710ba29c44058a6f0a82364c60988d714ea11e45f581d11b2b19f436848d79b22076446b4c1394da309c24181f5134225cc13188d714ea11e40f486d10da61fd460948d791ae30226c9c80b14de268c39e8a7715da3186117894e984f1dc43bd877514ea29dc23c8c26905309a413382e88d9310641878301143e0d244e886c90b3a02ac175885114f6209c2b346c98e2629e43858a750832083c1808a1f0686281c20a841b0692120c1fc81f5134225cc536885d14e21b2453d8d9118121dec0ec845b101629bc2a088d7105237b46f28586966b08d41b448d78d121a1c3e687cb036e10b414b85191b2520a64d1873b0e7a29dc4a7823504c11b261fc8d9488330c0450f882913a2106446b86c9166a05b41c684248d9320a44e888d70d920c0450f8de1140e0c540558de705d92cd62ce8e0a90530c0450f86c91bc2281c38884191346008459a87ed062e20a41518c61008a113c699c1c10d3931861c5818b08492cd620c8dcf14e200841808a1f0d923784503871111ae15844d18dc1062e20a414f82a31b7e2cd40c58185008a017c2278527095e116c286884318de29ea59ac42518a60dcc03d82c89053108c6f5821e8d93106459a88d70602287c36489d1015616741908c61055229e46d6828707f20d543e68d3314f6159c41482ea9a671fec6e28a7491df24dc4774c618602287c211842906e60e1c0b68da7140d1b2659a87f10fda29cc20c80211a660a1c1548a791b5a375c6d787d50a261a240d7821b0d9231826e7c0211b9d36be53a89a31b5e1dc47084dd791ae158420c8b351b8234cc1548a791b5a0a1c1808a1f07f20d54385820d14ea201c6118a07062e1f346e2c821134225cc3b888470c12159c2b280b30d4e38041744dc18042373c55a4dad8e762ede1c6881e966b29cc20c8301143e235c4d18bb713a202ac6d6828705520a7c1518a791b8229d46ef8a7b175e2cd26e0c9d10b3a0c0450f89a31b8a37e453d8843108a18e46eb4dad8602287c46b8bb713a202ac20c842308520dcc1c3816d140e0c542ce8da7858e0bb470581af1b592ede53984190602287c46b85611a660a1c154829f14f236fc6d38bb71b8a29d43858ddf14f6383c2128dc118a5377e42187710f4e1f346eec73d14ed371653889a112a225cc6e28a7b1b223024236846b169a2cd26e2c9a112a225cc42188450ee218243e986ab0d5214642358b4d0acd36fe20c802111ae268c0508dbf14f6373c59a4d33804210641808a1f11ae0fe41aa89a112e6108c1b98387140e0c5c16381af043e0854385871303a229d453c82ed1b220ba40598e02883f34cc3e644199b8a107c1808a1f11ae377c20c8ddd18a7008407c441988321fc46e2841706d604cc629809e9b8b106470a87f1134621741c68dc49c2b)) (q (ReplayFast.packedGroup 6 0x36ce1c68301085536be23d86d4822b045404283d314f6268c1e783d100be2d76404880b14ee29bc33d87a909862d72583c15101462b8208acb07022a02141e98dc49b4f202c5b68a6e9b471d4440f4d9789861cc26cac18b0855335e28785010fd12c3e3f185030fd52c1e04283d314f604544d18b07081a202c5378809161e29da583ca7514f22b0c04283d314f61dec08a838d1b5a207c443c9a30f9a20241438a77085604f457443c5810a0f4c53d89a3079e0f4441d805e822b216c042811507a6268c1e783d100be0f3450f83a9110e1c141e28b071b9531be62486cc960f19d453c8a7b160e335c23b8a5b0df214846374cd798921b42583c6750ee21dd46fa8a770a0a335a443ca731b9629e43768085022a0f4c53d89a3079e0f4402f83a9110e296c2908b0718df202c3e5880914de1cec53b8c61898619ec3d48730960f02144d183cf07a2017c1e98a7b022a296c2d58b070ee21dd40f28a77186319ec36a4b0788b611ec6378a6c910f11dc3858df51056202430a8a7714da19ec3d4818e822b02141e98a7b13460f3c1e8805f022a29cc41dc9a31012202c53b8a6f0cee1d5c2618c610e6d045642d81148b370084259411594ea02141e68a1f07a629ec4d183cf07a2017c27583a907f207d44d0897314f2045452d8dcb07df1dec36d85210fa61f2c6c8882b048a07640c4c61b1b2d045653a808507a629ec53c877b079a268c1e783d100be0ea442e8a711056045440586090c2a29bc53685410b7a11d40618586822b20ac40586090c2a29bc53684750a8215f2042c18914b62c1c53a8115010a1be46ca8a7883130e344d1883b05462ebc4d180850dae04544438c31031220ec2cd82a914f21bb45398675040e0a7c1f787f111fa0dac3b58b89026e181a1f7c3ef171a1eea2cdc29f0f621fec02f859b108920ee4d18085110e30c408a84271b2a29e4376883b1b9e29ca6cac79d0f2a34fe7028a7a907730c44d1883a8313268c4438c31022a108c212829f1a7e29ec6ca818900be1ea47024d95986210942118085055229e43768a731346207c5c4876b027a181a69fc7b10ff6017c0ae88449863216c0428a790dda29cc44386750dae214453d88fd0eae38125fec0210205221e04286d7134629d4618888707160e240228ac30db60aa42988db314e5221e6188a75010a1b5c4d18ac30db60aa453984271ba220ee2118349057e36fa08ac0850dae20ec08a8a5b0df21bcc53c8a730552221a583c6e7010904561c68114831f20045fe4115810a1b5c4d1818f05520a7c1518a791b460afc1b586ed14e619d40f281c10d9e2dec23b844f00be0454022418f9076021436b89a30846109c1a48b07057e36fc6dc818f14f21bb453986751a7e36540224b078dae29d456186db160d368e5618084878b0c3c18b83c490770e3442d8c3110a220ea6cac44f09d21a6269fc2bf06d2094c69f483b94f229ec41d8e049b2720043fc4d3f8cea34c60e5869a989b0afc69f4c31810a216c5614c1b8ff6210a583ca73110f1d843f1483b8cf602144d186ed14e61d5c5f5873109b608bc02286c9857e04dc1b5459b857e106e0b1836a810b106c4d1808514f20aa41c684270603313440f42138ea61d540224085810a296c180841b1346084c1c68c1b14e2202453b860109172ba440f43c9845e0da2109c08514b60f241a489d10b620c0420d89a30ee21dec3ba8a7514ee19ec1c6848b0426081c36687f1103e0dac09b8ae889170e344d184270916063c5748733045e2eba245c42702da353c53843c9879229c44d1848b05462eba245c41b1bf50f2620d83c91bf9101e20380508793021452d841b0a420f243e982871bf50f260428a5b0a421954180841b13461dc43bd877514ea29dc33d83c9050e0a8c3ea873b0e620e34212813d09b6253c30343c99346221c211430194f6106c1808a1f010a296c583834913a216c41e48a71184e29b42cd8cd908ca182453a87fb10890f260428a5b14f62c1c1a489d10b620d0c5038301143e0c3c20d8da3134600941fc8355134225cc32a8c1b14f20aa441d8a6d01560bac176826f03a20f242458373058e06bc10c87090d91122e6df84270fe205b442280dd0c12122c2b5483b8ffa211444486451075306e2908dad0f952c1e20d8301143e021460d8a07062e2c1c5388c2714da30c415189a3175d30c64d1842308520dcc0c882c713a200940d780ab1be60852613c7fd0c662112583c41b010a296c1c68423084a0a1c154816d160e29e260dc41b010a296c4d18387056e37845738423084a29cc0ab828705520a7c0b68a7900be2c1c53881910c6e009442287ed0ff636b46d74b078b5614843e986610ee21824423441b88363732463c6a705d1222e139827105d1106e1808a1f160e0d244e88dff083630c4536441b9bfe021452d8b07069227441808a1f082a106c42e85b1134629c4290888b10161f2c537873b1b2629cc4a781cb04c208bc702488b8a420c3c4d089730ee21e0c3bd87810eea29d453b88010cf6198c0b98051111624bc4638c1b0d9a1b2c0e8845b05da034c2494c1b94ea0c3c0fa897304121b5422d849301a6077417643c99836185c30983c8983719842b5817308c20f22589cb3f0d412c1e0428a5b10a229ec1c6885d14e216ac2908b070fa60a1c210816d0cc52c1e1c6877514ee) (ReplayFast.packedGroup 6 0x3ad640689fd0656394c74689c31382260c4b08b891d672a9c6ff81b50d160b2c223843f01062be2758c37502293abe52c83ab145d3ab640180bf1d5716f423c85829d53018c03382029d4f09ac13881fa9d4716847514ea5880e31a422385509d47101c6ab8c691d422c2c4354ea188761522713c2eb1116389c05b4e67900a399a74fc4350d3d3a76041854c9d371dec5294e99954a1dd45514e978f9a1f2c1458e0e9d2b1bc43444e938cfe08b43994e9186ea3a3e0ba84049d1b0df4745c08b05913a26715880d1d0f17c453d4e8582ba109a741c6cd033a1a72740c6770eb61a7a73fc6750e021a6a73ec7470a3e1f2a73dc75718e539e60da868c9c5f17d42fb8e2e9cef1d5c5c68deb0d3d39d61958e529ce7168c62c4e718e9600dc4924e6f8a421dd43e54e6d936a25f46514e6b82fa0372690c68b1a420b2a734c53d0b6e399e05f85809ccb075456f4e6386ea0b22730c40711d9397e0d78c7a9cbb1db440f4e5b8a36196272cc7610fc1395e14a84029cab02fc1834e5386f606c41634e5191f223b2727c295126d3936557852114cd392e225808d113623da724c3c1165d391e14a832308053916286847c9c8733645164e418eae1a6271fc6fb052a32ba71ec741160538ee14587d29c731fd41834e3786e60b1a71ac521092538ce03480650cc138c630286031c5f2ba45d5881e935726ac02f40058896001447b4e2d887e11c2715c80d10262a52714c3a115d1389e4508d569c4b05fc711c871116d388622385489c3f282c3058a089c3b3874198832713c538764f4832b1405386e70d831f065627fa70dc9e3062e27925e6c37517993866406880b1471385670a8e171516187c53f4e178c1e185453e4e15953e2a243058a94845308a439a4e118a02142c2594e0f8a3e14646514e0b81320e6c16c4e039c06279419a89c89c070c8418f89c49c03058c08f4dff954e1bd44fe4dfd82ba06526fdcc15008a37e6229869e9bef09f414081ac9beb07bc36a4df3846e084c3994df184261cc26f7c7070d9537b60be865e9bcf142c2404de587620f0450d4de3901228aa6f0c9fd155a3284517464d8cfe347a324c64d00b619226efc7dd0fbe1cc26edc1670189375e6eb85ab0b62275a6ebca610b5e273a6e9c16701952d2e5a58a9a9ba30ae416c402780d6009a6e7cdcf13ca0c6c4e24dcf865e0c644e44dcd93aa02ac5114dbb9b7629fc2ce89d69b9706a426287389b8b05042af4dbf849a1cca6ddc5950b5e274a6dcc6cd0daa127c38e4d8b941a16545044be78e66067c34f4bcd8646339a49dc3ab0632100a49cc73104a61ce249bc17d065e102a49ac3ab06322cba499c1b30d1124c642e8bcc925f163462e49298db2302248dc8031b1523ae1e68be6907709d441d401d80c6007200dc0630035007e031801e803b003c00e401b801e006a00fc00f003d00de4758036800b23ac00248e991d623a2460c8eb1181229647588a4913723ac44d48af91d622ba028c91b00a1242648d89089203246c480488192522202438c92910e121be494886e922324a448848ff925223fa479c92911e5236649488d890d724bc43548bd925e22f2450c92f1141225e497889690f324bc43c488f926e223a490c9371241241e49b8906919b24dc46648bb926e22ea44ac93711292236499888c919724cc46548c39266230a44ec9331139205649c8814911f24d440a488d92622052442c93b102901464478050910322340284037910a00da43fc87f006d21c64408036800b21c4002486f90de0012435c86b000936ce3bd8e00969b00445a64ae180262b82180c06d06012db642d8b6c82ef0c940bb4bd58ee62f526d3c6d91b212f3e3fd8bce9b170af46c5440d900610326c7c8031b1d335619f8cd497c70adc5f14d058dbe3412633c84d18cd2f7e33e8bde982f16ac60b40b7802202da14cc067053105fe032817e830301940c0408f8012023a048c00901210a5e03382968373002c0dc41bb801606ea05cc011017102d600880b483bb004c0ee41db8026076a237c01508dd11ce00a847288e30054238444b801a112a5b2c00d16c9112600684488a4701a4291401d800e007200dc007003514960348524803f001c00f408d8012023241dc06f107535561a18de0999301c46644b918ffe35525aec801172114de03885368a7701c429d453980e214e2156c06f05590aae03782aa856301bc15842b380de0aca0c9c06d032506660368198833701b40cd419580da0652157c06f055d065e0368196960f01b46dd48d789b2131a443c59d19b120ee12682ae881b0aec6c7411582fa0c942024085810a0f4c53d89a3022a10342088da6881b045415489a307df216c6d943c58042040208ac115010a0f3450f83d314f6268c1e783d100be0ea41e283ef061e0d2420689d1103e1cec41d8801166229b241dca7909d626844a8897314ea2b0c41d877b14e61a1c6048d9110560bac2168b0687df0f1404283d314f6268c1e783d100be0e3440f8b5d0e7629e453a8ac30ef6221a1e2cdcb010a0f4c53d89a3079e0f4402f8b5d010a0f4c53c81150fda0f3450f8a7b13460f3c1e8805f09d60ea41fc81f5134225cc53a880715860f143bd856114e60fbc6df8a0711ae202439d880b1b7229dc537822f1b83130c39b4dbf810a0f4c53d8411184607246dcc9a31be1))) (q (q (ReplayFast.packedGroup 6 0x9dc157504790961f744225045867e02fc5f0504387c6212a81fc7ff207d410642a903f87b2210a81ec8c503b540ee137903a95eb2bd40ed503b84ce100a778c6771de140e63808b7aa06f05f468c90358cc613bc292503380e62be2818c7c9081540be1c982dca05b0a54815c5210fa540a61f28368a04f119c64f81dca04b0dfc16390238482100a810c08300f1407e3058660a03b00c41c0840b1a9e0a6280dc381203305ec20250178b6e14f42af50158e121b32809c311159d404611a8370a01f3acc00d500d89ee1aa2805c28307e932261888c88836306c457c4e8b87023a2a311c623201311842b24c8386220eac64150078c16221a2d3c5a7193540162d4854aa0070e0c800c87111bd3ffe5a685669ffb10bc25c4ffb96fa11c27fcc46d0d513fde05985669ebf1bc47af4ff587a63fce1c683689fe30e7416e4fef84f20ab27f6c60910953a461d78e9098970cb46254bc390a22f0a608c78118213fae3c0862310553fa62c7854a9fcf102409584029fcb213c4204fe3899e15227f0cfdf080a04a42a54fdf825a152a7eec5bd0b013f6e045854a9fb31f4c1ff86629faf14647614fd5887e2b7a7e9c28d11161f327e8c1e707aa0c0a5b3cf1b16cd3f3e0db86b69f9b08d43994fcb876e0ba27e4c7951d7d3f1e1658fc58d0a15427e1c1790cc53f060b4816306d93efe31b8b509f7b05b407c4fbb852a07ea7dcc2951f6f075c0fd493b852a24ea7dac4651a553ece2c88cd89f63040c07f8159032d3ebe0b085e49f5b2c2c0db8fab81163cce2238f329f53162c66c4fa782c20fb23adc1b70d111d663ad875900893e9627f84809f4711ac2368ade9f430e8c1d2804496d7207c1d183a516d5311640f869b028631127cfc6090ac93e7609b836e9f370dac12883709f3309b41114f97839a1a6a7cac2950df61f4a7c9c2eb1ef60ed42034f91867636ea7c7c3e306d12b6e1b08ada9f1b07343ad875905ae0b6c09f80449f170d8451d4f89802a2c0c7bf4f87868a308a7c2c7fd0c8a1ec44254f8390ae309a7c0c15f01853dfe27b8f7d82a62b727bdc2eb04de0bb27bcc7111eef00842584f758f2a1b32673c32b19cd114e229883c9ee701a4031849513393dc60da86f50d1108fe11f82249edf1bb44fa4f6d811203627b5c08901b53da6041886a9ecf095c1564f658b1e15927b1c3251895224644886269ec3141423e4f5f836a33327aec90d0a453d3e3008f4e9eb710d46494f59801e004c4bd8f57836a07fa7aac06900ce1f4a5e9c76b17a53d4e75481b513613d46220848e9e9b0b347a64b77832216ec5bb4f4f89160e7c5d74f4d80da01c43394f4b802a00442b44f49806e244a73cc4470e8e39e27a3cb8d074224c277cc6751df13d1622085489e872f345464f41811235ca572c5b915c93bf615e8efc9e7f0a443ea4f3d865e05f420440fd81fa3b2a79dc5411e7316f47334f378e921f32785c67b0eae1c0c775cf0b0e653b7e3818ede9d6721e443f40fd901a27f44e0898312c20cac7948a7b1cea3bac07e8eb29e6710fc57c4e898cb2053433140fd901a3ca47448f3301f93bbe08285e481fb203479480fd0c121a0454f89fd14f616847758e750656270c4e0898312c23a244308ab30df6205c4088e2b0a962dc42a48ab1129e01ec4f084350cee3a040d7819f058e1ccc39b83570ee23cd444189230e9a3a5c30b815115120bac7778a2e9e6b147c26987ca81fb203474480fd1e67216c3b08a5918f606bc4088e2b156217d433b869f0d3633de386845481fb2a7c4fe8a7b16e216847758e75065621845598f3307f227844e0896119ee388c32e865914d605b428f85bd10e222dc0bf814b05d628bc19f80bf168203f2799c86107f22acc54f89fd14f62dc42d08eeb1cea27044b08a891c46159a798c5f11c293cbe0bd865c9e5b11742b24f2b90222ac2794c80d10263c9e2f88a949e4b01cc05b4f238cea1c6a780cf0103013c8629089ea9e3f14f429f8e149e3b39a44d24f1b80d2383a78cc0ff020204e40cb4f1783a2369a78ac8170e61391e1ba8e469e271d3c34c4f11912e023a787c69f1e1b067c39b4f0b833e1a6a784c51f0cb13c1e38086750ec21a6a74fc73b1d3d388e32e8659029205fc28f8e229e0b147439f87ca9e0705fc780c881116d3bfe0f986d49dfb07b41824e35802a003c71a89709df7286c42d8a2c9df31c0c0c74eef8a82201405f85810b0e16f428280271dde11fa77bc45b09253bbe05f833f01f2104c7774ef580d20194779c5a10cc53bc63ab869e98eb0df463a4eef817e246a776c06900ca198a775c32b1d193ba63c18e3a9dcf135c29b4ee582fa10124c7c98f00bd3b8e73286aa9dc316545444edf8cea303a76ec0bf100a0c1a76dca750ef629e276cc1530c262b7276bc6df0d153b5644e80b49da701cc2b345178a2e1982768c805017e2b62000c009000e000406d4ecf88a21a82734c8051cd101de03b85669d9b13e42b24e899d123b2e4068a169d9328543bd8a109d8f284c3ba8a14970f2e1c40f4ec582fa271a761c5a1080e2b742a58549088e10fc634808119393b0622284909d7f1c1c0c74ebd88f2161a744ce89101a2a7a75dc15105d53ae633b869a9d6f101c75acd5710d63a846344e899d1238ac4068811156227f42d08eb514b22f3463d8aa7035e1d5c33b8d430d3d) (ReplayFast.packedGroup 6 0x445e036806b0b1e351c2a5856900f6028407d5115834a0dc2314c873123a18a2889c33d1b1d3476037806b0dae1b8437d8d1c9d9b13ec7665111838e0b72593c019065e2c9a887c42d0ad1443601b891c99671fdc659510789de13ec3e5510585720b72568c70515a143f614a840a9e9b0edc5984f498112261a73dc5eb05f5383e37d8cd2999f333c2b24d53848a100a104c30d04120c1a683c1d10431034633c80d099e717c417d4ce180e201ac22884ae998710d45b34c63886a114462acd5d134515ce17d803d0b2a163c2b94c098fea1fb419e8306976304a47a4852496e7243c2924b678b4215221fdc07b01bd0816037806d18c5060e02b805500a615841708c6b040a266c1a2898f0306262c18780a913861fec4b1806f00da01ac030894116e621444df8f4d0df626bc1fd8373084e0ea41e982e905d6265c0e881d3014202cc1bd837d01f6383c03d82cb036a07dc4d987d30cea2ec21fdc2e118d60c3c036806b00a60fec16446839aa6265a102c0a9138615841708c6b03060fe41a58205135e2d9c34189a296cf16542b0806d00d6014c2a583fb80f60fea341c06d00d6014c04b83fb819603ea0c1c0a91386060c4d78205909e3d320c1c0a91386015c02a80530ac20b846358347131e0d244cd830f0d06060c1ba899707020dfc1b98c8916ce03445b989bf061e1fec33a83fb0e761a6c1028ce1106a1b321fdc96312823f4c78d87cb0faa1dc41fd8c6e96cf2dcc4df87fb12c6250440f82cd0e7621047e98b66830701bc036806b212a0b240d7807b0432060c07d468380ae0154029856105c231ac1a3898f061e02a44e1806d00d6302405080fb00f61a0c4d18b7318aa26fc68389b28d07163c6b582cb086a1a0c0d78b7b136531ae036806b00a64422604c0a9138601c40358b73137e1bb437c89b3133e2e3c25989a308b60a2e2c78568815330244db80a90b1e16644d1899f01a21c0c5c740a99ae2267c05490fd1e5902a6883896312820a2c039886b220e0a2c87e807301510a2e73d8c09136e330c06840a9a20e028460489b71cf60344382898b0516258c4a08c9d113e02a2145c06d00d633ca054cd71133e30244db8e7b01a21c044df8623220a1c144c586d7220e258c0308c6b015200646ab8783051620ac137820098d7264c050806d00d6261c05a8101029e052419f8c6b1335441673d8c09136e034488380a100d601b4055898701f601ec661c701137e35c44cf9105198543ee1e18783105539ee60489b71cf619ec6394e7b81a239ec88380a100aa014c02b8699086a442c4c78d6b1346015402980570be243ea6b5c06d00d6153403d80891ad5442e0e3869aa213032c08046d38fda1b4a883c05500a6015c82b8db7135617ac4d7510585f6179c4d791038c2a349a880c3350032036a87fc32b1ae53b8e40187f89ae335c40684cf3861e0cd46794d71981226dc038806b0e062e3c25a8d43134530262b0896300e201ac030894121fe43f488080d118ba267c60489a319be159422d846b08da351c25984350e221c342a6898b137e3b4c3bd882b029e3b8a604c6a30ac235c43868451137e351c60451018b1e16544d189af0bce0bea87fc6a300e201ac02b86d70dce2cdc4cf50fd8c2a26bc029805500ae187c2f589aaa1f7202c4d550f98d0203426d0c06f00da368287bc3cd21ee04cc57350f7866e0b6287ac2a90fc543ce1c982b706d141d63fd9074a1e30bb405882e9029e1aac4458fa2a1df169465850e985b60b5c09f90e8a1db0adc16b838f871e0e4402250eb857219e416d82d70d361a7409f84e721d3097c02250e790e624b2872c7f106d60dc40a182510089438e33c869ea1c313a40a18044a1bf0adc86550dd8262047a86dc601175e2fd486cc395103d435e0f486cca1ab0f7442250d390a21ecc868c3db1085433e4c9805ea19b1f5c5ae81670185432e04b82d8a1930034005868c98a30ba43b88c50a18f026408f50c58b163cba861c31105d1430628f9088a17f1fdc3f78305061205940624fa5896a3e9425850bd8ee6284a85dca87146e391c52550b993c628444ff8a03126a280285bcb2f150542d62538bac98cf00ec01c83d907c60e9a62acc6718a942ce1498ca2a16310b42b250af8ffe1932856c05500a6015c29f85650c1626aa855c143026e0db27d6cfad0a9542a62e180faa14f136426250a584ae0aba851c3331dc942863b886d4a13f0504303855d0ab612b284ec2a30429426e2d0854aa13304f40ca5097826e047a84ac317058d3df62778f7ca12719ec40186d4a12319ec3fd86d4a11f19ec846c8010da9422e31283bb1055422630a865895ef111c21f8af6a10b19ec3ca86cea1072e1423584bd0865420683f90852102420a843c56909ee159a842c93315f1420e7328add03f60914581508183aa3a9c3554f4f90ba3d3a83fc1b315f141f619e83cd081941ee19e8302a0f302ac06c50778cf61eac7e650758f4e210a839c84d108541c60af80c4a0df057c08f506d8e123012835c85b103d41a623290678c161592832c1d101420c32472c8e50795418e14781b303f54186060830c9c6f38dc40f505f87b23e0a82ec3a91095416e28984aea0b3074410d50578c3e159a82ac17d01b1414e1468f1aa0a30f8c421504f909a2112333c7ff0ccd41363cc8730a0971eb4320884aa093)) (q (ReplayFast.packedGroup 6 0x41e201dc03b1cde268a01dcc6321f226cc0688c391eb6264c2b98c6321f226cc0688055007610d42a682b900f6071c34d82dd19420e4c4cb8239075631240d64c639cf626bc7ad899321f226cc107899f01a21b5c388870d0e06262c4df89b7052a075c0fd85cd035e318c34f4f5b8ae63d6c737d0f91366083c4cf845101a24674737869ea33b43e44d9820f133e1144068918f137e071c34e86d70e221c0c4c589b7052a17328cccca118e53d6e4d190f91366083c4cf80d123321b5c388870d0e06262c4df89b7052a1734737919d1eb61a7a2e6c73b194217343e6519d856a39ec4d782db05ba0cec1b98937130d46664d190f91366083c4cf80d100e201ac8cc89a70a9210d434e8699095e07348c78ca108b611e44c589bf137626dc37d8d2aa333268c73d8561056a083c4cf807100d6466419d85c91a8612d28ccc9a321f226cc8cbc1c721f226cc068869d1eb60b6a89ac1c71a1d38de18882c6994b0edc0eb90c298cf39ec430881e98cb05d465246958ffa14f43fc420f99e6268c107843519d1083e34a89a718ca26dc40080d121f226cc1078699231e26fc37c8e7b135e148439d869d0f961dc40ce86cc98cb034487c89b3041e1a648c789bf0df239ec4d78521194226ec39d8b468d2b034487c89b3041e1a6465089bb0d2a26dc2b0848318ca034487c89b30d3a1fec068805708fa06743684695841e43e44d980d10d32463c65089bf17aa26ea107ce7b222e269c24190f91366034410787050e0226fc63386951c6e26ec8cb89c30152171c0d0819f0e661ae489a519781a21e9c8c54e37835e262c73d89af0a42120c068805500a6015c737898f0656067423e880913861fec36a87711f2a266c4288e369cdf43e40e389b298cf1b5c10790f913661c144c58701137e034434f873b194226ec73d89af0a421f2c6a58e6f0ee2266c4e188510ff60b34420420fa22e269c36b90f9136603444db8c67137e083c7da89bb0d3e328687c87571365083e73d89af18ce120c38d89b7222e269c2c990f9136607341078ca1232e270a650c05700aa014c4c7832718b6266a107ce7b135e445c4d385930dae26dc2328c67137e148487c89b309061c6c0e684930d2a06bc10742fb8ffe0aec1f18304841f015c02a8053131e0b2c73d89af05f617c4331820f01aa261a633d117134e26dc23286d721f226cc3878c67132632844c54c67a31e445c4d389b72332270c3ff919d109a32dc1668c671089467687c89b3231e0344692519b8b2631728ccce7b135e164c8cbc61518b9465630a856aa3270ad440280bf06760c228c8c805017e0cfc56c518fa1f21d844d9518b833e1cca8c4c1c10e35445e2b0803c9d0743e44d980d10eae2f9a73bc5bd0969316602b805500a6263c73d89af0b422c2c2a290f9136603442b08c591aba261c21a9117137e463c4e18e772316266c3f791910eae26ec8c490f9136639ec4d780d113161bec14a8caf0f9a267c3b88773136e1c0c7415191a1f226cc73d89af01a21a6410786d713160a5465787cd231a267a8c7d0f91cf626bc4b189412112430430a8521216200128c5c05700aa014c4c78e7b135e168462c8987222e26fc6ae84351cee266c8c590f9136639ec4d780d113161bec14a8caf0f9a267c3b8918d0eae26ec3b989b70ff645f438181a70d9946363b890f91366034434c869f0e06067c4db87330b99445e73d89af1aba10d42b0854521f226cc06887610d321c0438689b70b8e445a89bce7b135e168403089410df60a546a58caf04063f8c89b518b9cf626bc6ae843500ae0154029898f0b4231644c385610a8a43e44d9820f0eae1d844dd918b137d083e87c89b31cf6034434c869f0e22083c2e39120a31739ec4d78d5d086a43e44d980d1231334cc87c89b30e221c144cf8bd5136d39de73d89af1aba10d44288205132e43e44d980d1102239dc4dd420590a20e341024e6f8dfa39ba8c3c0a11b6d309687c89b300de01ac3828c24a30b43e44d9806f00d607040d38218a307025c1a382daa30307341a182d6a2ff1144699517d8ff61fe28bdc3b7218545e6123824303f545de22d90f9136601c40358465133e114425685c31917322c4c351759f5a1a228b9c5951aa145c60d28732a2df067c16b516d803a0802800d00107092fe65fc84aca2d711a435451699e361f528b3c0bf1815459603d82dea2c702845ccc5411731458666f89a6a2bf220c442515d868e170c04b8bfca2b7101420582690531456636d8688a2af021c2a5515583b61aba8a9c057090145461b98c02a29f21441f6514d991e1a22856ce7b135e14f485689a6a1cf439c3c9514b8e7a1f2a64fcc9f03b52f661ec8bd8a29339ec4d783a907c63ac44cb51478e7a1f32666c6ed1999311e3fd879d188d451626990029b430cdc6d051438dda34d247ac8f511b54506122824b081544fe2688662a27b090c14c513b87fe07ea28bc6190a2d44e61238688a26f2c0c43b801ca26b034402a805300ae202c3fc853f135544ce2a088050ff13db60be83331ed944c60d78cca9b6f162c6db512f8e9231a2896c6df19f544ae3ba8d8ca25301bc0358cc6a24f07447e54d2f900a34ba892c7bd0e65448e0a785669b430f346d0512180da01ac01c911f813e040a88ec31d05dd42ce14690b2a23702340c0814d1da544662a4858f0079) (ReplayFast.packedGroup 6 0x18487c89b3041e267c01c870d137e1c444c5829500ae0154029803b131e1ffc01e8987126e45241ba8682807b43e44d9820f133e00e4381803d05a2268a01ed0f91366083c4cf8039222e269c05489c30ffe018436b870d137e1c0c4db871113160a5402b805500a600ec4c785cd01a201ac253869f035e068463d819d132e0f8c01e830c80d7445c4d38e7b135e43e44d9820f133e00e42ca8703136e01b4035807100f603ec05085691a86351a038c9a71cf626bc87c89b3041e267c2ca870300e201ac2a6843522a612b2054d0f91366083c4cf80390e1a1c0c02b8055104235c201cc06100ae0154029803b131e0c9c0c180c900c2015c02a80530076263c107899f21f226cc068803913462e3c67080a90b12116c65089bb18f62024856899713860aec3ff87f8807b39ec4d780a101da36dc4e1819d05f500e673d89af21f226cc0688039137e463c34c84351aba00f201cc05700aa014c01d898f03060b1c3e082f3019201841fc805700aa014c01d898f21f226cc068803906e60dd44cb82bb03f21fe42a981c1033e06740668d8506a644cc85f41f980c20dcc06483f90ffe07e4633455380ae0154029803b131e01840648375132e0aec1bf838106e61f04179818307f243e44d981c1033e262c7c791370e76319a179d0f91366034434d81f98e7615ca0c1d0f91366083c4cf80d1035e3d6c34e40c9841e267c73d89af019233cc4d181830b7a269c631805700aa014c01d898f1326018418880c9041e267c67989a3030616f44d390f91366034434c873b18b1060e030803b130e015c02a8053131e264c18880c90b1243e44d980d1011233f40d78cc50d39032673d89af00ae0154029803b131e264c107899f21f226cc038806b096a12cc5c78435134616840fc8479134e060c0648d6a83f343e44d9820f133e2e3c038806b096a10d4037806100ae00ec25983f900da00e42408963069a07e404f80fa83f303442bb857b230a1fe2037c06100ae0154029803b131e39ec4d789a30b420fe41a5854d22423d22030c06119e6268a030d0f91366083c4cf806113161c444cd805700aa014c01d898f00de01ac0fc89bf05e60c3c18b8c5b043a264c4e181d103d634746c889b685e7266c030898b21f226cc107899f0e2207e44df806f00d6154c4c98c25067a34744db82f3043a270c0e88d908aa739ec4d790f91366083c4cf87110b42015c02a80530076263c068806f00d6154c0d7821f0d3a0d2421a86ad130d154e02b805500a600ec4c7820f133e01bc036894105960b1c4c3807b06e60d246298553084130f621a86a092c743e44d9820f133e1c44894494180ae0154029803b19fa263a102cd430d3102a6107899f21f226cc0688c0e80c301844cd81f9137e02a44cb8205194234e22b9c03b18b200f2102d0f91366034488c869883f301c4037918f10b61faa054c99b040a270c03080a918e643e44d9820f133e39ec4d780d119421a6476f803d086a3152054c7c11386018487c89b301a2015402b87bd101226ec6508eea80c3015c02a820f133e43e44d9870d0e063a0c05490f91366083c4cf805700aa014c01d898f06561c0c4db8e7b135e07d44cd896300de01b40358061128207e44c9834f03ae0bb417480a10752053c4288205084e265c1b98e53077a0b2403d807301f642a42c485bd1346269c0458ea31f460b36309856483f30b345c840a9a1f226cc107899f00ae0154029803b131e0cac38189b70dae266c05481f91346114488b89a7018a15cc8bb8993187a26ec40482f3138530f615e90f91366083c4cf87030e1a034402a805719421a7c0cf819d06121ffc8924573a1f226cc107899f08a21c0c4db870d137e1dcc4dd8ca1231907e64c3805700aa014c01d8b71131d02a64db80530076083c4cf8e7b135e01b4035803905a2268c04f9121015203e42de80a10196269c6db82bd13860f643ff830503a207e47f642d1841e267c87c89b300e201ac02b8451222e170c6b740a98076083c4cf806d00d600e42a2809f224203e42de80a122c100ee01d8c3d131602a4198899a815331ac0508c3d13160b444d380a90ae6159a635c03b187a262c18f89931b42265c605880d138530f601d830f041e267c87c89b300de01ac0e68711043d0b4601d820f133e0c7c19a8993130e16f461e40a9807639ec4d7861518b6270a01dd0f91366083c4cf80a90e1a26fc16880a921f226cc107899f0e1a26fc38189b701a2467c3b989bb194200ec2288d248077269c8cf87710076266c05490f91366083c4cf870d137e465c38189b70ee626ec0688ca10e661c444c5919d1326075c6358345191531ae87c89b3041e267c06881a9038e44d434f84a718d5467e01d899b01521b5c87c89b3041e267c8cb8703136e1c444c5919d19f6264a8cec33705e5466619b83d9060945de0eb91770d61465e87c89b3041e267c381870d00aa015c741c9c31ae31ef46b888091d0626ea6b8c20f133e270c2b984a71ae200f2054c03b133615cc107899f21f226cc73d9117134e46744e180a9233211444d185c905720d148cb5199a1f226cc06891990d31467688b803b1336083c4cf8e7b00e201bc036806b223212d41ce8cf310a217241a2842aa23343e44d9820f133e3d6e22884352232268a737c3c105d100ee01d803c98c710d46ae4c3982fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43a601c90e8a1db00e487650db8072436a875c03921d52f0e01c8bc29e9f00e47a74b6b80722daa7d0c0391f412f4e01c8bd28eb300e43ac448b8072122a718c0391c613d1e01c8f469f1b00e47c64c45807231125c3c039170d38be01c8e2e96b700e45ad4dfb807237ea6f9c0391be5383601c8e0c9be300e46f843ef80720fba60ac0391829360601c8d80975f00e45d74da580723692109c039042530a601c8c28977300e45dc4bf580722fd261bc039186d2e2601c8b88926300e44984bab80722eaa5b6c03916d9253e01c894e96bf00e45af40238072008a012c03900492d6601c8b58808b00e40224ae980722ba284bc19f06de058484b519d858e0b2c345812d09a621fa8cbc6db036e1a2412582c6a31f1c1c3cf918d88ee1b3a8c2c6db0d0d218e1a088628be71d4439a45ef807217cc2f78044959b1fdc5664ce58b323392084c87f0212355a8bbc37122c304d408f5153868239528a4c853184d44de01c8fa1103e44ce12e82dca253210c7cbc99b061935fe01c8d7e89cf00e40e68f970d3a139c874512595660edc52b50f98fda1fbc7e845398ce6138429c50ad807218cc6138d5f07ce2d640618584871f00e41c74dd181260d146e8405f8072210c420820f02d20fa402f4b1580722c52848c57d0b0e16f40614b1d80722c724d3c03910060c2436889a70d9940ce2848fd38a8217945cc8ee5826e3dfa74ac3e506d209f4425441b82d2106a5c5c0390bf22e2a58fc3b71055031e01c80c7103a2ba409b8b1f056e08dc1b74b1f80722c7c83f80c70ea242443ab8a3d15d2050440e873b05720b740d781bf1d2a279a063c0391dca2c7c40f839320fe38645228fa109b60e8c5d78d7f02860e7433f81210e6e1cc413e87ad00a63f4c0cd90330ffa1ffc41c80c702d540ce422864d0c8e150a7e9c039163e207c1c983a3175e28ec83f8e19148a3e8426d867f0e621dc439b819f057235fc51a85a11dca41d451f8fd316820b6a7e9c33b068e3f4c50c4ee580722c7c40f839320fe386452283a3175e28ec6bf8a351f42136c1ce8a3106e60ea4689877105061eb43d38a3f00a60fac50c867f05721cdc0cf85a10a9601ec16d830f1dca272c1a38fd38d06279a79bc2931e6d2c7e01c907f05820d547158813135225544bb8fd306e60e741d18fa1028620745268d7f175e132426d8a6f1516168458f83a9215a4244689877105061eb43d389ab151e0fac3708a230a920c742a5840508061aa4175817b052610b48194b1f9c562c7c4098e2b20ea2a3c2d0897712aa26a41aa87710f2e1ebc3d6909113561b842a4854b0d561aa421690f9108a1ff43ff8a7d144644865c291198756445e18e8d5aa1f305144aa89a90c12191c68c8f2f0cb229f428c85671da62b8405a808d217b225444f50ad80721e5c33f8df09fa700e4409907f09161804545860514de0d5440f8751212205040928b8d151a1cec8568a23102625dc4aa89a90b421bb43448549035e10fc22382df061e152c85e89f106860d1c52689d507563f4c68c817d00fe0bac8838c8f02a23ada85ec30f102625dc4d48e2b0ec601cc03f82eb05da27541d483ab03ae0d1483a8a52a15b0ad416e82d9035e0ce474a89f0a123290c4098a92a0ff00e42fa85f71f42122a7e8c03908a21a6434e8dc509d209740224fa38a0a1312085c039098217b4022407996063274040810b00f12e063858b809bef07046fb4f8f8f66212a7bfc15f02393df64048a169eb71c043664f4d9016285a6b2c5a50de635927a4c7030d993c0e23a857c933f1c4c4cf4ee7864227fa755c80f14253a0e4098a009cf714643e54e798372076c46188b89cdb020403c4e659022284a711c811140137d64098a0a9b97075c0dc451d8a3a110c2474da198d23f4c2034d91832219ca6c2c4ab095e35c601085c89adf18dc6b5c7a31081351e38987ea9a7300842564d1d99ba0c3268bc2a7085533ce4068a0099c3202450943c189fa3b9a178c3c105e132ce0ba8f1a9943079410d4c8b83e61b32642c50b00791b7623286dd0d5131ce26d84c698d7162c305865898cf28f40da89e698c705941f64c5b807221144d3884098b3299462ac6ef088a167c6424c25942a42f45084c018d521b7c36c89fa97f713f426b853a971f079c1824199832e066409c802101fd2bde1f489ba938719144dfc7ad108126ee3d78842936f0a0c3dc49b3890237624d7c2770439269e0b28b589347008410f499f804208724cdc28100a5265e0608580909300e4424432986523d024c9c53d1965262e18d8f4c930f0c5459847b78e8a1d6a369c03902660112367c6d30d9d1ed63da805d0f6d258e7198e2292831bbc65a4763801641fa396c00b15ed1a0e3748cfa8b9b00547d1457b802639922bbc0651e0515ce3fa8dca8aa7256c73644a786461cb2229c76308a50bce3788e7885a3167c72d429b8dbe24ca107c7fd180107e60348f7c830700547bf40d190023aaa064c67d1be902a633f8d1680e31e9c848406f867a3f42036c2bb1f1d01ae282847e80c312c427f84b480af0a6c029405580721ec45af803d0da1014e01c805e807b00e45fd403b803a080a01cc06107f200ec107899f21f226cc06880390dae1c443868703131638744df89b7052a173401e899303ae07ec0d7869f086a1144253806e807b02a44e18e7b135e) (ReplayFast.packedGroup 6 0x27f468a8aa6a4ef49dc540527f95662a1c30a8a9ca4fb2aac2328a68a4f727ec5528f71142949e615182609dc33b8454f52778c2a2a5a93ac2d705ba0d1c04e527394e629dc5eb8a78a4e33d7c4f6459795022a1c5eb8a848b2349c42c889d10b2e29c22c8c58b0b22275a938ca7f14da168c4e9526f9496295c5238a5317aa2952936ca11141228545098bd514092ffe3fd8bfea4d728545098bd7141d49a64008582a4cf2b841745265808a13046f8526382ca057c1b8526182be032a92fc85f1b21497636d86aaa4b71c346075259877a0efc56e5257839a0d0c16f49318c0224c292ac1d524a71e2435552518c6a493e318805287ab0a7c1ea8428a1e30e8c3b4881ea05f0adc8174b7f83ae1aac27c90f105da0ba4445846f029e2dfa926c7990f36014a8dbc045236a46da925c1bf1941492627291b4927b14d449e51f18cea07948f8418f8cf61e9c0c752478cea1c140e08b60a48b072416f52439ace160423d9241817a014a807c17b02fa403a91fc8e7079548f604b9016996732cc204523b8daa1b3c33a871ca47319d438286cca46f0cc472b51c588f2471291acc3b095d48c63239230a46721343b352318c8a014a8d9c675236548be1f58639109548b633a87031fa148ae53f8a5d244714847ca4849a446017e322805f106e20cc4249227857a07cc18685790191017e913805ea4530fa40295227a44619143d98848a447488c4259225a3f2246a911c3e907d6474a910c845243f0fa490ec3eb00a5486e05f85bb0afe309c6af83eb16b148661c0840aa42f02fc90ac33f0605484e3d290729e0716d4781521191b6456a907c1e7061948360f38302a4170d048fe52098e164632903c6371fc9481675889daa40716a47b6518d8f624632900c70b23ff11e465f51fd87d647ee05d8302a02b1e7480a51f9818246fa8fbc5a90b4a273a830c3eb20c147d623d91f387be0f840294ad18cea2b428f8c7050da147be06083d7061947b65be887ea3d70cf42c251e984ee1f9a8f3c73d1b19479628791e382d20a0c029428fa0460a3c10151e187ae0f5402951df8cfa1b528eec07f0ec51e863d587a900a51e7e3cf87a100a5476e03d80daa3b322f443f51d781820fac48d51d5856a0ce46c751d383e219f402987b11b5d474615a83390b09473e1bc8f1aa39b0e6c0ca487590ea007a8e5c14101390abe10e821b04aa0aba8e4c7ad10952e3e15a8339171d471e12a82aca38b1c2c36751c389fe11f26c1c2ab1b0547061f48304a37f1ec43d98052a37b009c2e380fea37711d42bf51b98f360a843f24f51834e068410c4e559fc63d4240ec81d1ca946de04982d89cab0b640498bf48b0b07ac40183088aff15fc2c24bef8b8a0ad44029193017e395466a8bef007946d61cd839900890f261ca83c8a35f213c61351ad86720ad487451aba356273418e89c8a3570ccc1908a1aa35327741998a54985320444078a388ecf30a43b3917ea34b0dcc1ba8c03147d45fe40f86031f41437e40183e91f1d1dbe1ce87f105ae207c12e84e90edd425e3f9917e9feb0a5479e4e7f86e606fc16b47678ece3e82722c6cd1c8a1b42119c23300a538060b4863707b6014a6fdc809150937e63fb81c307460b722aac53d0a7e29f42aa8813146d36f636a86cd0e0611f260ac7b310852fce0f881e30e352c4658883a3074a37e2588c7f70aae0b722aac53d0a7e29f42aa91a8961b0dbc0b0811e8aab14f429f8a7d0fee2c342aa91a506d1155629e8b11150215545f987f70a7e2c347fa804507520f8c1e98a211496425c29e853f14fa1fdc3f991a506de06b409981d121bd2c3629e8b11150215545f987f70fe60dcc1c78a09182a0ea41f1835f07a628845258e37161a430a60ac53d16222a042aa8bf30a7e1fdc3f787f3072e305402281c504a21a6c73f81ad06e21b5c54181d11c0236f25f9c53d0a7e1fdc3f787f30082010c6fd81af033a067c0e38bf314120dcc84a8a2107c60c348378370a1bf0b748618a089feb00fc1158bf386d20dbc1f3811e87170e2c1c48044916f22dc0c04555a35614f45438b11150215540e28d7e8aab14f42fd8a7f0fee46b47fa8a4b0fde1fcc0d690df0aaa1cec3ab8bd3235e2fcc54283970a421dc43b9836f06d22974541816107ca46ce38180568aab1fcc2aa869ea3630e5c1ca8044a35f14f439d87571a962fcc54289ef0ee607945414d9d8fe636728d6c22b1afd2fce29e87f30f961f34290829514ba27bc3888bf2a1bf14f43f990dea35714f429f91a914f9437e36b86f921bd37e63f9804517a637e2588c53d0a7e29f458891a990162a22588cb11234f213485f8c28962314f48d3853f0fe62a1c588873b0e7a2a1439980a90f5a2f22588d1a70fee2c441b490bf872a35fa588d1a70a7a0f8c51083a9150e1fdc85f87f31621469e29e853f14fa469611b91a3901e2a128d0c0ad1f25436e42c90daa1bf2fcc52e50bf8a7a42fc510831721be282285fc30f0a7a1fdc3f790bf14120cac19389ef1496078c8cfc3cd060942fe187853d0fee1fbc8cf8305217e0f3404b8a4b159a0cc44f7519f861e06740f18c2313de0cc452550df861e0c741908a4b13a60e1c86f4d538496354a811c24720452b8e08f804502c20e545714e299c5227d43748aa09c531b6c37a89f6807300e471450e180724382872c03921c9)) (q (ReplayFast.packedGroup 6 0x4cec59753878bb615249809385902229da9c1c3a326f2441403d855114ea27b449a8a1ea5ab0ae496a5381946a4b7c51b537f94924b7c5254dfd867e37f4333537d8176014a9bdc22d04c14de615a92faa6ef279c51f868314314dd64068a3aa6e70af41865371901a2902757ceaf14892eee2a08bbaa6cb4d94520536f901a28d214ec29d04c1392618f8e48a6db08cc0d6536b9476185451b5369942e0c9c52c4e9b9d36295a9b3c2b506720b5a9b2ca33147e28dc5ea8a42a6c7290c9b0c811155d4d7e5418cd913b54d765428cd913b94d6e4088a36a6934d24029535994764d5e4088a9aa63328ec527931914494d563e982450f954bce9798a6d0b3a27429a9ca5321fa27da9a8ca1d145a28a45158bd514414d3e1a580f8a69b28dc5108a4b075642da9a5ca1d18ba28a2098c13102394d263fb87ef03da0c329a3ca7514da29c48cd8a5a95ff2bfc54d53459c6626b29a1c7af00a547668ec81b8a683295c1d58a2ca6774cec50f52ada55a27d299fc0c900a54cf605885cca5a74b4c50c533b8756292299cca2714562f5c51653378f66032299ac34305b54cce398827d0e6d4cc618b832d13914cbe4068a3ca65b4ca43bd932b901a290a994c80d147d4c9e0de821484531ebc11453258f5e4c4a991c1bd03594c8685480ff0692065a98fc0590f79069e15181a9037a069c1308415042938263fd8e08a63b014c0f38305061a0d04062531b83920b5a98cc3ab06b94c5e51883b714314c562138423068a4262989c67f04661cca980c67f26014c460af930f834a0c32616c80518594c363fb87ef061a0c1419d8ddaa6170c140f68052a61328f41d88a50a60b0eac52852f5a5ea1dec3ba8aa8a5eb2aac3c28aaea5e309ec13b8260a4e749cc96f8596a5cf20042be52db944e0c5c50752d7845e1cda950c5491a7d0ac62f882b0a52b2a1430a8a9aa51f200468050b58cfe34022f6c053249a130c39a45598c7a4a3a1fbc2b725b50ac62ac83f70dae2e945d6868f0d2e126438187110e1a17b42f58ba5086a0ac41b3c7f70bba0d8e4a7839516850ac694a929f216a0ac41b184c30e6e0d9c2f24363a53e1ef439983631746201c2bf929d82ca014a158c3cd05614a5694a92d716ce34fa94ac3cd10c242e64a78395170d17b65d28bad0e1a1c44381869707ee1b5c25485ed07ca0f4c158c2b1129e2c7411782608bdb17ac2f649438ee6334a2f6c3e325e112a631e90b887ef4a8425492e30d1e4a7c34b84e5086a15641fb853f0bb617545d687310e6e126438187110e1a1ef4973822d008a17b498243f789524b8c347929f07ee179c2f792f502d237021fbc559254212a4971868f253e0ea421a8bad09321c0c388870d216a4a541fb81650afe201c326929d25fe4b7c4a15295a52a4bfc96f8943151142d62eb87310a1e1ef22acc55921694bd695084a925c61a3c94f85f10d2e139421a8bad216a126438187110e1a4c141fb81650afe4bd4403864ca60b4a5497a928d10c241fa950c4a925c61a3c95085d7107e1cc2950c5eb25414c061168736a54317c495084a925c61a3c34b84e5175a1c44386930126094c1e1ee8052a60b2e241d48435156a152451a89ed14f229247238a06a6034c0432687f70bb64be43988737008a20d41288b8ca6070c7c5975301906241fa968c7ff17894a8625492e30d1e4a7c2a087fd217215642f7858102ca370285ccbad216a12649474b9f8bda0112254c5f125a24b8c5d690b509521c0c38892b102d218f431788370c822e245c38b6b06e60ea490f80cb069642e45cf92a0a5ff28d44068a7aa5fb202453d52fb85ba0b5c19d809ca5f305040a182dca5cf016c97352f786724b1a968c5f125c61a5c34786d7175a42d425484990e061c4438692d125614bd655a80fd0a9228d2946c2b525194bce2d4858f13a54b4694785eb25a24bc655a84350a9229dc53c8a7513da4aec50f4b8990a22e22968c5eb156a17dc272843507d60f643ff81971a161fdc968809f013a3e84977c33b05ad4b461d492d10a9229e453889ed13a23fd45244d9190ae3642976c33b258d370611680530cfe3702975d1b505b147a614191e8a5d307ac36a52e780ba0fda972cf7f0bc94b8e2f88ba4a5c31ffc68552b7854e4ada96fc58f0a914b7609b816102394b6e1c782dc9d8f3b1c50b52d989b2115285bca21216e27ba96bca9d15322a6c51292bb13e54b568da82dc9287203451b40018002250a969ca37110e272a968c0fb05ee040a967c0fd14894b361ba8c4aa597202452a52c980ba0fb2963c2b505b54b166338a00a58728bc18b8a16a583290451e8bd714854afe1a382d8a57b0d844048a671552466c5424f419e82277295dc1d715f94ae615a866aa56f216c3f352b1a5624ad640692b390122902958cf2b1489477e40091dea55f299c2d28a76a55b0a5452852ab87ca4aa61f38052a54f2a9c5588bd715654a964048aa2a5433874164920525420224951ca1f165e27b2950c9c5165e272294fc28304f61cca94ec9fd142e0cac4fe8aad165e28ba94dc13302394a6615e8ee2a52f1fec36a81a70ff14a562a088050af9481654c8a3f14a6481450852939486295c50a8a9d1d62277a948c7730d054a3e2a08d66a51b46d4945c33705ad4a260da89f8a50f0d1486552858a9229ea940d281142d4a0e3458aa6a503) (ReplayFast.packedGroup 6 0x19c20445ed9a121c7c95e87c10bda26d44ad89f7154229d42fa85eb153216844068e21147e4f9c50881b506563dc4163824b27a517b62f692bd1a121c6424187c10dae25144ac89b114e617ac54b85a10a92196426793f1176125162fa86d70bd64f744f689f30b42203471089e727ce278c4a28b6d13d125162d0898912ce251438f87c11e5e0c9c8cb888312461d2c8c2868927e72c2c39653dd8bd617d438f84830f821b5c40693f31342254451a93e7140e4ea49ee8f7106620b1c2538ed70702134c73853e79f420adc063894f0fba08bc9f385f2a7e73e2c3e085a1173638849ea8bb10cb24fc63c593eb89da1aa25d8c94f0a96197432c823b17614fa62768658a7cf177c1b753d5a68a26842d089ac9e770dac1b4811927c917b695e8d090e324f542f68fcd265117b62f68fcd1de720344f345ed8bd617b4198831f066a2db479d45ed9de617b49eecb6d149117b69ee8751101a2cbc51a8a1f0576253c117839507920dbc1ef81610bd94f761d483b1076e28d450f82bb27e13da60be85af227e198c26791849de717ac7b4806900ca3bcc4d64f698dae4fa49f085eb09064fac0d98ed7087e3da49ee86150c32186c6ab8b7d08de4f9a9eecb6d149d3da614d93e117363da46a993dd27e628329f5c5eb0dae4fac7c5c80d1f154fce1d483b114760adc9f8c3c9129d4fbe29286629e7718245278a1b139a185479d8a4aa7db478498553eba7d24f845cd861927b14fa60ea878d0d554f9e41186a8a7cb08bc02253e1802a004c35753df931a0cac7a953d5a57a342455089f50bd649dc2a08fcd147a03f45b68a51126a289c97dc8050c993f363a8894f045e0e5433f82bf189a41347e6836f02c2014a950c1132041342695e93d510124f842f892a0844f1b5c21a8d09044d4a864fc8aa9154625744bf89b9058229dc2f58b6d153629542d08331101a3cbc52092fb10561e2c3c692a127be4f8a950c5a1088e4a829f1cb0320023a3c56e52fb856e0e4c1d4939d21e62f8c08c819f25f54f8640489f915524af4551895d12fe26e438c84830dae17ac5b68a9b14aa186430d83310be229dc9ee88230d56075476193df9aa60a6a9eec3310c3618641dc93d91aae0a6c0d98245049621e4101893700394f6e050857ea7b3186c76153d782f6198a27ac4f51ff912e62d780de886310c425c493d90be064449e53d5a57a1f0436b8809137225745518a1313f23dc40da868b0be2134c53b93d30476253a9e9c32b0e96248c441919d81160b2a7b4c1b506561a2c21f8f71094e46747b482ca859f022c1c082cea7a327d467d8a26a79f028406e51f7a3ee27442d88a5aa79b28cc2d28a34a7970cc419989c4a7932abc54d8e4d0f954f1e2f58860a78b28b44f2923714354af695e85f717a54f0e4fc8a2b19f62aa29e0c1c10d3d3e360e686771f1a1a7a9dfc587093e16029ddca05062e28729dcca07062e287a5e2c54117894ede1958335138d2cee59d82caa75f1a4c11353a38ef61a0a1c4c38904a60da26b5c6411ad54e7e0e5894ea57b19e495e53958a9629ea95ec4a90d3e07144a75295a57a202494a534f90122aa28dbc345236d3f363cd8fcc973f4a7c59a45e98bd22e7a90ac06b0b0d4136261904c9f370f3490a46c1a75e16849d1468fa5f24bea254c5f109ca11647cd8227095214fc34785ef0d2e0afc9cf86c127293e6e11387031759089e2f882271749379653a92df15051ed640493b6844f089c25445d59f424bea252cde51d5d1266013934e81eb3e8407a42b193de2a0c67d8a20844f0ac44a7829d276a177c113429d8fee17747cd4227853a1ed415f84a50932253c1ca868f0baa0ac459583690a22089c9df4cf794e2148452d47b58be22eb21c5d3bb15090a7667b86970d1e17c42ea84e50562253c2fb85eb072a2e1c430829d08aa126425293b90f6a4efc1c58510a77f014c08d93b499ef17c42728cf6a77b27b40eb8a1ea7774b7c53b53a587ee0adc12793a4a7730e2c96b53b78c2a2a121c5c5df27690db61c5836c968b0e545a24bc5900a2f122eac2b1095213942ec90e50baa4edc22c82bf273d4ede2ec85ef276b0afc7cd53b38a1e1eea9d8c2b70ff13d064fc8a131e8229da14ec38b053a01129d7ca5b0b5629c260ac7fb18294c169828a3c9dff200c77f53ad945e33644f053ab8e7a1dd44a053a9940e06d44f653a7942629dc52a8a9b1eda27729d2c38f06d10a76113829ca747169453052af94ce2aa454292af18b92b1e563831d063e27a29d0c5010a1e1f9a9cfc68f0ff1366615f8d988f0b27dc3c289f8a73b28ac1db8a54a7370afc11b805302360dc29cccaa3142627e451581b521294e5e285850f0da94e5611581aca24b4494516539394a60edc51450fd955e295487e89f8a7230adc1c3928681eb0b7407a82d6a6671cc499987bca71f07cc182538d945a27947238a1aa7171dec358538993c633ec4ff5387926a27fa9c1ca45155a27f452c8935145d4b8655089f714a62f3450852d594a60eac51444a9a5c61a5c2f88bad0e221c3425485eb0be210d496a92ff01fa2d9c51d52d58bd617dc4a785f109ca2dac1d1886105724b5416b8345013912a697185f1175a1c4438185eb0d2e1a3c21a84a9156a4b829bcc3a326f14b865c485f7129e17c49bf9381270638749c392e1269a4b7c53a89ed143e))) (q (q (ReplayFast.packedGroup 6 0x1f346958287051a116ca108e86a847230c2038c8903b550864c1896113823b0c73989e10042085425683410b7a28bc6448a88820f2acc5588773154e1cf44c1896113820b042f88a7b199a4a9c65487cd0f9634ac57e843f051a0a4c28c81b9117222fc46188f915f6101c44181db020e11ba78bca5920fe4da46e38f16a83f020c3964f179d0e2a7c55385a120fe285c4c189c11e2e2c2c5228e8d18f650763968548a82705240c04189a57a0624a0992a4a8170d0c0df940aa827062495e82130e2e17aca098861101a28f49f9cdc71e2d4fbe344872d0d0d089e57893f30d0d06269f78189044e17c44a7875f2839089e113818927de17c4a0ecce1265a2dc4702541b8b5e16a4538532d90122772113c94f0bea4af41098717044e4cb2a0cc9d10b42275aa0bca0d0b5e271a996c5eb0be206249f7821310c23c5c38cc719101a33cc51d8e7314693c5e2fa91b1103d062695e82130e2e3c5c0c49413269d371e2fb8ae897f317d44a7822797564fe20c4d419044e1dec95e82130e2e1c5478b85eb0692008436b8bf90312170c5cd8f551b4e24a4a0b81d11b8e1cf454d8a850c2a36dc7fc846b105602845a683a920f628aa0c4d419044e4af410987170e2a3c5c2f5802103112fe62f580210b7a0626996877b07f207d436b85f10bea253c11d8e050b423d549f08da717f2144c29d87d30cb213ac1338188a65b2a6c39e932ca8334af410987171e2e504ea0994189b8f1dec6e38688a833253c3af93f8a82f02149b74227a57a084c38b87151e2e089c94154138bea2eaa113c95f137a17ac36b9413044e16242de927f150e159c354846b08da20340508a430d5607445a68f9b1459089ea0985eb153a0d2401086d7282e1d74574818b0206040404a8133014229e411386a91b6e116c54384ad17b614eaa0bc6d7095217d44a782a30d561aa40e8845b042a12b40cf8bfb0a76140c39a54138ee24f664a7875f1d253c5e78b934f04264f64a0b92bd0e2e1c549f78f1700424bd4941880d0bea504c8d8873d14814f6678b934f257a084c38a85c5282e1c5c78b928300424f6439e8bf9101a14bc8d88a40a82f3c5c9a792bd04261c5c38a93ef1e2e4a0c2f58861103e1cec97a8021282717c44a7823b19c2505c996925d15e216242de80130016504aa0bc96f133225345248a4f14aa16846668fad0a91504e4048a9b150a1854844908b1e5e20ac1dc8f1aa823096c12b8214a7b34af410987150b8a1c5c010932d8ef61b5c3e5851317f31b5c3bd822717f1398e1938e629e2f4fbc95e82130e2a1c5c36b85f1129e17ac11d941128260e5412b932b1e2e0c3c1a08bbf265a4f6278bc0211e2e0852a0aca53064e284278bd32b1e2e4ca2a09c2130bd621842fb848aa7b33d54406896d147e28ec5188a3514321aac1db8b1f03b24f62a08c2130bd621844a785f704b6122a9eccc1127b14fbe95e82130e2e4fbca07c343073a253ca06c1c9280d502e1ce940785720b5a9fcc2a326f54fc62e28347012606345fe53ef8bd617c4109886120fe4fbc95888091f160adc4ee8a770b5e17d44a7854b00f644da9f7c21310c241fc95e8717068e17d44a781c921da4ac2942c1c900894a0e4048aaea4930ae491e9249250d4a0603d8fe8963b08dc0d64aef8cfe06b23cdc13902760b6238cc80d13951a3e08c92748bdb16ac53d84452509084e5b68212859f0f3462642138bda4af45538213059e17c42fa8fa10f350b3e58e82138bd6084c2f68a45153e296495e8aa7155a1b5c2f8894f14f608ec2d0879b059e32a438c86d70b42260c4b089c10f82120c38989fd066249549f88aef02f60de4331868f08092bbe6348b03080e243c0ba93ee8f3729ec5228a59142e0dd43cd42cf953e29ec2d0823b148a29645538aad059e1c666588a6a859f2a7c36b8a7b0b422a9c4c1896113821f04241871313fa0cc449a8a2f059e111c7b492830aa227840d7807b25d90b3e1678f2f02f60de4331840509de0eb4347c3af15dd0b3e15a888312461d2c34481af0d1d084e10985ed1562296495e8aa7130625844e086d70be217d44a785f70bd629ec11d8a9f0b4232a438c8a1726d22c2c6588a6b0e2627f494081b5087e0b3c57c47198bda29ec2d082b70e320dbc12793d396820fda38cc5ed155a4af4553835514f608ec2d086d719520b04a0382b7020a4f4c9fc8718a7a70b0436b85a104760d544c1896113821f04241871313fa0cc492a93f127a605ec097840500f60ea49d253d398d22c0c9f18407121e054c9e953f18f0e1aa427b93f0a80f25844e08fdf20011e6e50b936921de0b1c53581b50e2627f2109c237057e31341b781610232084c3cd4e8582d23a127e6c27b06d517b695e85ed0e263f34a035409888a3dcaa03c5eb0be24a94360880914ce32c453b54059012299a9ffc43f0a913f3695e85ed27fe3f34997540386ea0c9c20153ff8e2617c49ff880d280328cc8778a34a7ff1d444a78395054a4dea6e1c2bd1b854ff60348063134a119424953fb89f213c46b253f9839249d23cdc67f209a1e6a8b2c1af22c91e6e029879b26254dee0de937aa7ef006c24a53f58692064421553f19e5e4f9e32c8b0309da243c9e953dd810e0362706c67f057e38327fcc78b1ff14f4e56e852502ea197a2f6c5f10bd934264029044976308ec022494580ca) (ReplayFast.packedGroup 6 0x1ebc3d68771042607d438f88210dae1744104942b28c2122c1b9835728fa2aec5df823b0e3e17446e081450212283c508898d12d228345038a0913fe37943554109977e516c63d810926764d041d585491eaa289c4b58fac82130b24202810904490d6616483a907da10141128145021304a408443578ffe4882104c81b129e1d7c2f8810704ca1ebc3d6871f0426208436b85d106ae2ad4a3e820915762efca2d835926760eac1d789ff06b72c2c9bf4359977e08ec3b88359128a283c5088a1512d228345038a09131e27fc3558e7d170a3f840a281d91945082640d8107105a20d44a7875f0bee082415e8b2a86b3500c1ba8c7b050e06bc13082210e5e3bbc1ae42098fea1cac972820886af206c1328107105a253c3af823b0be21ebc3d6877104261c5438f88210dae17449df80a100a6051406080bd15764dec143947d177e4bc417583bd05da4cec9a0835706b60d6498280131eaa1f4c7eb9318a5e3289450f89ff1ce62722717c8511c5d37965c281d91d8504265df9485128a100c8118de5141e284450a8969140e28240dc828d1c422e140844de5a04625141648075022222ac4568897117a21c40dd943f12fa29d4a0f8de492731fcc4a785db12713a4e97883ec84cb041ca3f87ed1d265222112c37528060894132835c9d27253c40b8e92a6ff4dfc50189ff0756521a9bfcbbf26fe521c63d933b07563a2c2a48a2712d62644396537f94a2294c4b7899914364dfc5245489929e17dc24582511629521e11d8bbf128a52140d79487141e284450a8969141a281c50489ff1aba38845c28fe10d0a3682a43c9450476500c1ba8287080a0b24130812904420d7408888ab115a225c438943f1542388453a543fa7c250fc750886ea87f29cc5388f69011d08965df8945290a408c1128a0f142225a45038a0913fe38845c28fe1287e0baa112d023128a500c1ba840505920d74094822511a2233c4658883117a234c0dd82990e8e1a1c223843d14ea25cc5369121143d516e5288a5312de266450d8a4914064dfe525937f170a516aa42c94518f6283c5088969140e28244ff868b170a10fc88b548383924d9aa40c28d1d4551fe42082fd902e0bf2a3eca3d129628fc4ca8a3b146a280451888150b420c9c71091971d1621c2a3dcaaf13f23e5452a547986760312685c6791a1551de6698a30a8eb016c02c87b8a8e722cc0c0547190ae43526cbc7ad1b2d51be1ba835ca0671434819546d895a51ae270853a9f6f279c7db8a18a8d3072c74054678b9a1aba2acc4750ab14dde9bb8a3f14861dcc5205465898624e203cc07915b951863fe94611089518e2358b4ca8c30a0c2a0921516b240cc0295229a8be48a4884545f82b60594080522fa45e48a203cc0790e921a2412087cca8bb02247e352eb86864baaa2dc43f1f5a0c5c16383571ab52cb62608b2ca8b34efc7bf8cb8a8af0af4182545598ea3c6aa29c2a3084151461ed93069a73162469c92f2a08f1ff4781462f8f4a0f6c42342138426041c3178faf909a42e2317c2130e1a041c7d786410c8618bc3b0884d196e253c2fa82570a6e50cc3f34faf84264ebc0838761109a51145c48cb7253a253c2fa85f704b61a7c3f687f3208e50bc2638fae8263055c0985387a70e278aa27c1510c51513685b89ef063e2882a25c3311cea3a447468ea2a89319dc5f352bd8ea24af2a23c27b0bae17caa22c84d0f2e1d4495e8840a8871ff46d84109917a0422109cb6d042551061d48846a0831ffc82053fd936a4ff44ce543f8166328aa1ed0f1129d084e08382132877253c3b48395196d50963a2829aa80350ec5315381928a2662821c4752121339e3ff9042842717ac08394250be2084ca1594010e26339c304863d0be2253c11d90f1287a4e02a18cbcd13d94e069ea8a3d129625b45188a3b270228d45008f2f088e10fc6b5cb0b15f1339ea008713020e5094109894f0ed243c46b587ff196e0dcc9cc8811147a279c6738a009ad7041ca12929d280235ac109894f21e208ec38985f10dae50ac42090470f4a0ea4a18943d9022284c52a89f9179a2a8aa18ce1d129625b451f8995148228c451d8a3700a628d44f38a011fc205145c292551d454a765a887ff286135ae2a087fd17f24efc6b590470f4a4a72a1bd437255d50ee5508c5d150150e67d68c7aa86f2044a1aca3f146e317451954338f4a014aa00c5f104265002a18c05b00ba1e8c1f68846a85f047465c5401a80220445518a7721de299aa00d401147950b61f48842a857162455a85590a8218f43fe8c5b0b01485631e816502c217943fe93bf242950a61a48428a84f0f947064af78ffe2bda109c75104254af695e894ea84b213408342138426253a17ec67f05f94af601f87970fda2c541288cb69b8f1fc416c4bf98c7a357a2f4c3dd0c86211a109c1070f2e3a4a0c4ce930bd1041e1098189257a2ab438b81f50dae17ac54f810707f22fe47438ab315621dcc553873d130625842d08ccd28424a9c3e6843f04820a5c46988d515f622ec58581b897f3371c5fc54218efe1aac13387cc97f3041c95e821317f21c5a841d08315f53c5e4b185669d131dfc3e18e8915b9041e0c485eb153e4af45538aad04262acc38a84830e2e07d436b8a5910c23c5c558873d0ee6041c50b8bd715e249743e58435035e06dc0e885130a32)) (q (ReplayFast.packedGroup 6 0x323c32b87d49d1f0ebc74754a598f606bc1938e910dc20dd4164808b010625d44d28953292e45ac5408eb910222a128b5c6e1232e4fbc3a38ea318d21df48b58afaa947022c7f454a180ca019c205549f8cf21a7275cc7571d7152763ff8dc303c60fa4157549b8c2e52660ba865ca92f1dfc81d86aaa83f1df456e44bd8866159430984bca107020c7109197283e00dc634890b2105523ea479197015e3a8a3c6c3b90f1a20aaa4ac6db1c42465c5c28c69080e524e3c4949183b21aaaa47c6db1c42465c73893eea8ef19dc3ab869928ee1a6aa46c3751c6d442e33b87572215522e5508a9915562aa4a428a64a0b7116c82d4e43815636da2c8c591150e277c93f8e42a6bf4d7c514548994da29244e88b63143d521e5278a55148e521639e89408a6f1fac5878536a8ff17d43b08c449c27384c53646eba8fe1bac37189faa8ff29a437289eaa1d7071c875547d838e2d82a3bd2d91e1951861ad884aa8b727341d589c896c70c6c5b15059835e4162a2cc1330139169e04485a6a883294450d89e903ae3d5a777ceef148550fe5408a0913de3d7c5425439941e1cf4509542f941e278c6c68a02a85717d44a78fa104ba207a5c3cb870bea3e82a07ca77150a36dc54d53eda6562aca98fc05b263d4f0653d8a8919c627829dfd2f50ee62ac289ac2b922694e1e2228a6aa58f06bc03d92c6a6ff0ad49f653778ffa357c9bb88448bd351d42f45377a06626da772cee50bc94c6639f8c68a5cb022ca0f48c1918206e21abc0b105d504262f58357275e04243f9894f25771db495d52dd929e205c0e7869ea577071434f52739022295290aca4328ee279a7ebd3a704cb20447b6411d942631ec52a41098426042413294750bea17dc7eb811d0bc945d640889f88e570a543954f6d947628d45008a311eda272a7ebc509098d3bbe5558a57145a24d44fd4e659486279c91b8a309bcb2a1459889dc99732a6c0be89dc8d2328fc5218a3314823ed451b4359839a4bda132c5eb06ae4ebc4a7876d04ca073c8714265820e084c08485eb06ae4ebc1ac8691129e1db42fa8b890dae4ddc65c87ed0d3e06bc1328a5714a627a450d92bb14a932e6083884b06b64b7465c4691929e1db43ff90e3057a1a421acc94f0eda4ebc0e590e286af084c38b8109020e1b5c1ac853f0a822ad477785410a7e1fdc0fa894f0bee0d5c0e483a324e90d5e55a92731bca0b841ab435984261c5c08481070dae0d6473288510be2518455a8eef90a217c44a79273073e503c7778d231022284c0068aa3137225fc8ba8a769ccb4854109810906b21c5408386d70be2253c2fa85f704763f5c7324de5a4e637947774fd7a0663f5a90ac2e106b2084c38b81f50e2a042408386d70be2253c90a8ab524e60d5c1d1948286af0d5c408800d154626e44bf8a1314ee50e452a52158bee17d43ff903328b13a4e54e8a7914ae28547b689de9b6328f46668a4286b3084c38b8109020e0d647498db0a243295418e8a2a9f6f2a0c3b98a869d2721441a1876f108136c61ac82130e2e253c1d181c926ce08ec2f88109020e1b5c6d88e65956a49cc7328811001a2a8c55489b912fe29dc52a8a85145610fc8904e65801a28f44b68a3f1486265451d8a351482286451b873d087e508457e8b851d862d3430b85669b63253c3fe8d5f1b62485440b8e929bcb39949398fb71bca4b261d59147902228aa1acc1090426041c2f883590e76205ca158bf924e63bbc7328811228d356e53a8973134229b46ad8a1ea28f00345518aaf137225fc53b8fad15e13ede9398abb1cca3edc6f2c00d1bc93ede1ba8fb686b7016c9644359820e0d644288b5a86b317dc2fa894f0be2084c0848715020e1b5c2e8835900ba327c55d8bbf26323f5c55a92731cca0d6c6f2ca5714a225bc4cc8a491bca29521add3191cca0d6c1ba881b28823ede202894518f63edc1644fd78ffa516264fc7ff07d2212a1acc5f70bea17c4109871703ea042408386d7193e50bc9728abb177e485455a9273228e17c498c894f0ba20d6c1b9881b108e3994408835886b70d6c7eb8a1314222854504846d1a5548563fe92151b614c6651e896d1486265451d8a3514822804518873d0b422c2c74593eea5cb1ffc1f5884a993f253c2f882130212041c36b85d100b613ac64f8abb07da211ca21881b156a49cc0068fd7228f295c528896f1332292452a8de514053f5e777800d06b6283c508898d12d2281c4ff8a09087e44621adceef06ea0b247eb933b075e0d6a7ebcc7b06ea25142028fb7902204a4551897f283e29da777c00d147a25b45218995146a29045008de59f5a333264fc6d70426042438b81f50be20b841ab81070ffe212c1d488411036253c15e87f90356068c13082871022327a6e0ca0f184a451c50a4c9f9426500c52a472ba80610247628a0c86af28f44a5896d147e290c51d8a35148228043b985a10e7a50842a4925d161610fc64f41098426042438b87570cee4ebc34f819f0e6e176c10981090e2e041c5c486770eae4ebc34f81af038e067c39986d70ee238744a7825b16560af4112826514a627a467d8a1a84cb31ec9c38a10844b28fc52189e714620a547db410982124ebc3ab8677278104262f581071c5e0424104c94f0bb61d7c9804109820e0994084907f105a1932084c94f0ebe17dc2f8810704ca) (ReplayFast.packedGroup 6 0x5cc78d559387d20c32279c4f31ff956463fd958cab1f133c32c558d8e1607a433e86ccaa73289c9829538ab1728543768a0eab131c5c01184aeab0f1dcc57e87cd0482372aac2c3db0f5e211a740c1cf1d01560e3ff8664ab0322f46e5557f8cee5472abec8511c6155ee19d8306aaf31d5c98955778dc21b9c5344c5f9542298c62f8a80987b073c61e5575845601b2ab9c679038a1a6aab8c6db0dce298aab7ca651532349c555556d82ea42caab5c09705bd55a63ff8d0aaacf0a9410f825d0fc9559615f805304624aac1b455638dce1abaab0c82f2a21557e5508aa515fa2a8aaaec1e524714f2637c8a628def1fec02d93c88d271bdc93d44a98d2612a2aa6c05b2a99556e5128c77149d556615f95578cfa45f2aaac6432a8951865288a5513d23d7c501542f9a4e299a7bfcbcd13dd131e77284c718e601047bf53c9aa9a212a790c7b128c11bde37b93c90f961f34a1792ad1ebe3c844f955538902541aaa8c6771fa153ae029899b29d526be1ad83ed007a26baaa7c3ed107e55360b08c72aa9719045ff554987b6305286bc7ab21ad551e1748a2ca5734ae452a554580a611f499b554387ca3e3aaa0c565144154fe285850f0d9554f6a948a76aa77159454355399502289c4c389d8aa6f285453c8aa513be0ca44fd4f419e8229e2a9ac22f0eaa1ccaa99c46715f554c639e89faaa5f14242828cc086c70afc1b14e5794b2395c4fe552daa4e00f45ac86ccaa570a0c3dd552995362abca948aa29e831dd453b4dcf94aa373c7a04941944a28744a08a26aa53315453355278da2266c36555258a12141436555238d9a143436844ff89fe19caa90c6e519a53d067a08aa2aa3f19dc11787590e6d547634e825d0d31546e1e98844aa3325744bf89b91945545e4ac897b1362328a18ac31519f9545615081e70439544e51d8a4f144a24d44f94fcd9f9a0dbaa88c6791a01543e2fb8bf4aa1b0304029550b83a206bc10c5509aa12296c2d189ceaa13167c2d689d0a9db15042be858100d653b2a83c4b30962137c29d5505947629c452789d7259a28320ddc8b90375540e54b8a9d14c231c454d46fd946640b44f346eb8dd62aac4fb86fd14c931ce63985e4aa031cf4a5c8d8d13d553fe54c89db1ce6284295cca9b155e299c95c89dca9fb0c4418c89e2a9f728ac5138a29144a28b4a5c8a1ca90f295ca438a50a9f350e450a54f786220baaa7aca2714561cf451654f393fe286c5129203139153c6404939ca9df17dc4a78bd31a6153b67c085e4a9d709e410e54e987be0aba338c0bf0ce1539e09d819492871b944a154cba71e532a298c5310fd5539629884aea0574a444e2438f856e0e3c87682d9039e024c02246e38dc640aaa71d38f20964e6aa70d0b108e1537e14a89fca9bb0ecc1468408a9b7148485987d2a9b311ac354487590ea0372a6bc3e7108953560bc865ca9a3534433054d382ea1982a68c82b07fe1f4a9ebd3d71605533e2328c54a43305ec90c54cd851a1f32a65c05307ce532608d8d98a98f130c3d68d28a8471b6435486ab298a11b4a1188eca98b1b6457586a91cfa11ac2244f378b161b642b2846d21821e3484584071e6e31a2a61d2e5058d4ebe1ce942b05ad175e3ab81c722164ebc34f42298bae253c40b8228a87b2134a1e4f138cee3c4aa60c3e9171d52fe36c873d128552f65a68afca97732242e68564a41b0d049065447a88e484a775c7571dd533263f48cc90fc526ee1ed89baa9731dcca4254b78eae5122a5ac77314ed3d8e1ba8f63179a2712a59cb0b27dd138e271853aa9630a8c0e594aca95f113c022547189f613bc3e8459b8b8a14d42cd4c0d8a623032a13ce2116fe3f6c5814b7f8e921d6a36fc6df16fd4c462c78faca45f0084917484990022122895c73d2255175615a85d4a57316b465e5227857a4c42807c065201d44061f492269ba316c4880439b8736374284bc711212d43de3e092b89983200c66049c38ffa270a1c8c39121ed2fe63d38bf90cf641d410787fd1082191c029827b0e724a7c26e803d1f461b52a10c85921e22eba9f1c5ff1755499e17580b30162499a6d0d0c91b41420636f9080a6f325149f1501d82f6407278bc58b1e2d3a5e7aa8e969f5b00347d6472ba76e1caa6adc9511ab54c8601f9378a45f170c9904e558ffe48ba2c6c58d1ca92b8e5718120a2531ffc894537f866e4dfa6fec6d92841107620e8dfca6230584988500f800e403a913c7b3244d4a5e33e9296a77f1be465752439002490a89bc043226d42b63fe90aca183162c86052dda5ba2e1a94ec84d25394e9602193a4a3a71ffc8e94bef86762fba28ec6ef0a393f4e31e8fd280ab1fec02a538f8f5e509a95dc63928e14ae635193bea56f200c9c7521b8ed24ada80ac7fb20292b964008ae4998319f46604f038a7a3c0a7a4c6751e9141863fe906087ab0cf41ea51ef8c66486a5ecc7ff17b1454e40291ee9bef19e46fb5069900a454a2c9c59320d13e3e3fd8f8e970320045c050f7856a43da6f9c67f1be512961aa84a48c5f215431744f58cf24aea266c4cd09e9437619b92b895a3200c5684ffd899a3ff2869c7fb21a5114e33a84529e8f21747a34ddb82ae43722bac5751bb5438612f90e0a95b0d244d154ab9e6a112a761c7491da6185c7448ec3075a0a34a54c7d30cae1022a53c2410492)))) (q (q (q (ReplayFast.packedGroup 6 0x2a6c52a8aa90ace15948cd8f2f014211b4235889514560fa49a4867925a1178e8f686810c7a03240f782c10be22ad413186090bc629e44de8981153a295c5558b850ace15948cd8f2f014211ac44a8a2d0ffe0ad41f48307067633bc4ef489599b202cc0588add112a23bc046854d2b1e112a2f1c63d019207bc2f88ab50c12178c57fc56701421ffc15a83e9060e0c3419d81d115fa2bfc5298d1913b5178e31e80c9241e17c455a860927aa2f2c8f681ef04c64d444d1881114320f942f1882f2171178e15b85e316a5268e2b285671796518c24182c11532294c9af8f2f297a14643bb8f950fa627dc14381cd0e220d1c4d154bd8ace02c40598cd91e96159456e8d57112a2df40468471216215329a8cab51e9615942b3926f2b724d4405994b928c72e14a318afca9733cbc53282d108c2570c3a08552a41f18f406481ef0be2182453a87730d5211b423589a112a22ad457e81d10ace02845a694bd143d47b631e80c90be22ad43048ab727aa483c541895314da29fc5428a871f6e292c540859729723cbc695914b1cfa1cf421f85190f9a11bc14991eca41f17c430480c9156e18f455a93d503de0b0413186411d3a23045e5856519be116c050920f15524cf451587ff056a0fa41838b8f06761c5c2e480232a0d4cf6059933ca41f07bc907958d0c8619041c99564a41f032455b85f10c7a2ad430481ef0582230466f80a10aca2f2c9ea920f15422e142358afd169a074451394bd8ffe0ad4ac9520f81922adc2f8863d156a18240f782c11182337c050856508b62f2c1318e9d27aa2f5c21a843f16ae50043ff82b507d20c1c907833b0e2e172401184b0a8032044957ca3f14322e14a5e48c194e229dc5248a7914ea29cc39e8ccd17ae1dcca628cd30f9a23dc14988c09d3b4f54a81926f280255bc9578b9b1f6a159466f8f2f19522e1493e846b0e7a1dcc57e8cd30f9a2d3457ac29315e903263d987fb0be218f455a86091d3a03245424e9d83de3a7431e95d726b557664088a30abaf17c431e8ab50c121fec3d980c8ab8714842308caf2adb55b4330555b946638fc4f35437aab628ea841c81114753a761f282b72b8523b6235846d06223e4c64488ed0b9a52ac74e41ef8c7a07bca1b84830be22ad430485d11cc6420c53c8a87155e295c50a8aab1022159466f8a4307ca178c31e8a8712be26f413190b9105e566451695d599124cf2ae9cb032b9b3f8c32c50838c7a420cae695d1a6b62a12ae6c1ef2106573437095cfab962aa2ae6d08303de17c431e956126b2182455a8bcb0aca3d2c9ea95330c12337c13195cd14aa2aa4520832706ea11b423592cd1d1e0b2488c808305f157363048cdf0142572c57e846d08d620445a695a51431572e4088a3eaac34e1451a53e7910a526c02850838be218f40f785d10c1250dc24190831cc532ee0508a5315fa11b423581d1169a32ec50d508387ca178cab090b89cc72ad41318ab71d4a4d8ca9993d51cc629dc4ae897f150a29545518aa914820474a51832706ea420c1644e63a7aa394cae08ccd17ae4f9c4ba8a3714964b9473153e79e964c42752d3d504c60f946e08a791302257c54e8a87155e295c50a8aa52a76528c71087b727cd37069ea8ea5140e284c4b48947141a30945018a11141e28246e08e7d29b21aa4797846d19be0a4c8598c692b8b02bc57d4ea586aa4f544108ea514ee25745428aa32946457e5bf8e2122bd3a969ea8e531d4a25645408aa10aca337c57e846d08d602845a681d1144e32ee3ff8cba9d4b1cf45eb87b71952432421f84f3150629fc7db8a4b1a56452c797851918d223e423744f3999a1cf48648ca90f6e2f5c1aa8f4b0aca337c97294a30e5a31a405788cb120a3a94111877709e5394e4b98a7114da29245398a750e7a34145eb8773284507beae287b30ff650dc2f8863d1ca607bc7a455c1902228f2729ce5326c556364088a429ca7182455a93d50f665634ae08e532a67388c5094e5384c6394c4ae897f150a29545518a41023a528c2b2832706ea06dc7108c6916063a441648add010654ca729c2631ca61c2c0f486cf08b615949ad4e539c3a57244ac897b150228f452889f5218a3a44729944b1e361ddc7ca55c9999a204463340c98aca116c06455c194fe570438581e90aca116c367558d8f661fec53b8a0714e63d7cac689ecab8f159453655c587ca0afcae1c5e32aad570654d8a97141a3d7c4f954378be218f455a860916ae5554a1b55bf98862a92adeccf714f15556320863d0ff65552279c72509e61a1aaddd57714ca1be45554b5787ca2d164a785d91689178e3fb85e316ad3ed65368a7914b63ed453a55b9953229c4530892f14fd540ea818a70ab6f016402e87fb1c1219eca9655b581ba2612ad9d099084d42a601090a8ab6319f402b55af83d64632acdd59b0bc93dde2e18f76ab5b008410c55ab8e0e084aad4c79d0e0e1b3aad3c3e903da0a12ad2c7ff07d207b49b955a386820084a8a55a1931a3d4c4c44b3780422cdaacfc6f513f554e6a9c8a0ea2674384899559d80b6130c4ab5331869a085a699c7111a65483e1f4920e9dcf4cc477389c6aa3b1c0c33a951cab37141463950e3a8ea058442543c586920f12814c1c721c508c61189028ab330aec5a95597a22e1dcca6c4c39864230e28bec67522f931f63b98c7cab2b) (ReplayFast.packedGroup 6 0x2c0ca5387490d1145d602e85610ff61ecc13f864307d20ea4351826300b219f436a952d2a8a116c36b84832b220a2c00881df22ea28644c88a27278a2b747108fdf257b0ddc581517580220c7405880ab1fc225140288d57119221e400e82e903ba0a3c75b4b838ac203242f88ab51f1e09fc3d987fb0cfa2e0c36a4dbd8ac203247c783e904fe0ea435a95430be22ad45128a9d063a0bac0598dbd08b6159406495431f1e09fc6de89ad12f209ec3d987fb0d46098c02c805d104219f4a9686d708fa420cac88a9b13e61ccc14a873b28e2439c3e64dbd80e24d62320c561019217c455a864114e1190e33a8dbc8c8317c48698a491f1e0fa450f831d0d6a29e44b989a10ac209ec13f83a90f661fec131805900ba19f436a952d08b61b5c59882eb016619043fb8565035a11f430981af090656446ab89ed10f200ee14a803a8c831ecc7c7827f0ff619f436a90d32a8601742f8847d2b223d2468f91ec8193190c32080c900a545ae2c58cdf105e159217cc58b218a0c9c1ba8e8f18960b2466f8565010611b417c80b5075a227c81295d2905f02c4236846b01662b84370933d0efe1aaa09cc373246d03260648e2f027118f641785648b8f29b49af8a348273032409c92bd288d04e6064867f027108a6236846b2232542a09cc0c9285a1ebc3218641027255e455b4139827218f42f8942d156a182411485c722d652ec525516b819208a48ba85f10c1218f49ea826327ce0054a5d8a8312a629fc8b58a86a977337c05095a4a7cf4f54a9d85651506254c4ba8a7f22d72824797832706ea31ec74882c9035e020c8b58a8126831d5c75c84a90d3d171e06485f10c7a2ad4a168609271e4f5438f82631042174451d896d146228fc51b85c708da4f9a114c5f10c1218f49ea8263297a08a4525894d1436294c417d33d19bd08a6a5e85d1104217c4304863d04c6032438f938f27aa4194114895f150e2aac516934108da11ac18e9266845300542e888210be2182431e826301921c7c9c793d520ca08a4541895314fe2884797831d07560ba4175934d0d4e33bca5d85e194ba0c744a9837505923a44a52807322d61c445404229802a174441085f10c1218f413180c90e3e4e3c9ea90650f5e190c3208bcb298208a4236846b2232542c83f882f0c9a08cc2f08738aa17337c55d89ff06ea312c1648e911da60be2114c6091e5e337c5e5826314520c741d582e9016202cc81382291421531627c87caa04f00548128e47204e3a8aa60c01515322894236846b223152f62e888210be2182431e826301921c7c9c793d520ca54ec2b295411506254c4ba8a7f14963cbca3194bb941208a6114907ea8c70eac18e8e91204a3a8c3be86a8a0cb25b451f8a37143215942b3846d01663bf64478adc827303249c7863d0be250b455a82630c8218245388a6d149229d45618a3526be1ffc1f481390fea19dc240906508ca518c52d8b8f1dfa1c5c19d85c900463762832c56b20ca1aba09cc5f10c12098c31e8a6d271e28d49af8a4922ea518c09c517587d218f40f69174a8c726844a88a07064e0dd41648e911da617329afca491342254450f933b063a4d7c17554478f5e511aa16c0c90cf61ebca16943184f617dc58a542d819208a483a5175a61a4b42664c3771e352d165a28c77144e27fc5e689e4968b279c9628fba883b0c7417441399f3e29b2064c63d02722a140648b4526b504e60648b6d01922d149b180c90272182413185f10c7a2ad45ab8cdf014210749ea856517963324554933d145533260648139014210745a28b89156e18f42f88ab517bd107642883db0c8619048de899b04f20c0c5ad85f7083a43842134bdf902228fc23592ae968b0f6c5a24b5787f217c45388a7714f229d45618b8911eb1dcc539873d199a2f5c3e68afd298a09040fb88f5052d04e686980c9819218f45ef821302722d5c66485f114da28dc5258a830f4a2134a1e91bd141228841ba83ab18964c0c4e99175004231ec86182a12a1533265ef863d0be22d5c0648ab50f4a098c304884d287a55848de8cc912ba26e452a8aa9142628ac66f80b1297546f63ff942c999317c430480c90f4a18f455a8bdf04262d5c426943d2ac204e424187c127aa572c84195d9237a15942368f4b1796098c7118f2f1022332451e51bd9cb23dfe289865899931b6c65487b7006e2c0c4898add0a4a534a09cc139287a032209ccb5701922f7c10987a50c82213466482a104ee484c3f687ff28fe04e26e9c81114692f7e3fd80c92aaa56ac5ef4dcf9efe28222e3cab50aca28da09cc5f123da50c41a581391022373a09cc0270c7a17c42e386432212065c09c8dd3237950c651e920f94664b1466551ed949228d45399431140d178e78d8d4a83df3d7c52840c98c7a03240f785f1156a18248f685e31506254c4d2897514da29fc5428a871f6e292c3708afd1a5607446778b87106e20bc90782b5060a0cec68c89d2a41f297454186e1150a0ac40e68711241e10d4a4f520f8a9a01ec817935a99df3cbc29082d10dc6118cab645e3a3da18f406481ef0be22ad413186090bc633bc55586e913f6483c555895f137a28b42b3935fa67a1592677c6d70dc21bec4fb8cef241f1ffca604cefa6be22561a390ea8bc707bc8f686810c7a032416085f1156a098c32186410c12178c53b897f1372)) (q (ReplayFast.packedGroup 6 0xd5c38f82291f2e3d2c5e583f900b2017414d86170c2601444428d85144e3884a678a1d01e60ea4731830f066246ac4f289af804226ba079c5f110963c543f88bfb187613042408fa111ce12ac2e480f301ee0b626c2c613075644640018eb4897b10fc25e429b8ba2208413185f10ac22ad4320801b01921ebc64f83570e3e3d2c5e581090aca3cbc832845b08d611b488c8a2726963884a4d8add21662c0c3a4868705361f5421a89e50a2636127cbcf4b136a28fc5508a291c420c741d58b6318ee0bac4ed81d1016602c475a85651cc6146423084f91f2a1f4c53289f7050e00841a3821c9cc72f2ca168adc86af3d2c5e58a99135a28eca60856505162e14a27422997960d5c73182291f2e01944c68991190626527cbc6130c2e0fe455d8f4b1796014456e88851f2e283c91a89fe9f2f3a3463d94a71d4508a67a583f90ac24d142b2822920c9398e1fc8abb1e962f2c4d68a3b152e283451294c11d1a0eac35482270f8a500a1abc3f9157626d454c8a3f145228441d58c7719123a341ab8eb5204e159257fc13926c619042f88561156a006c09c8ab71e960fe4131805900ba03242e895cf170a2bfc4dc8a9b14822a8ca678e631f2e185c56e93490ffe327c4cd83e928030ad4182947906194d265e583f9224228ac91ac3ab288d3e5e4dc8bcb04c6016402e85670c7a028451587ff193e0fa415a8f969cc7158455a8ab7170a3d2c5e582632976398a57fc01b0be2158455a864102722adc2e883f92b9e2e147a582630ee62bf47aa9359246a0b0457f861700a222fc4648811147a36c439e8d8d2b0e076a57fc7731eaa34ac2358bcb07f2159c57f9400a46b158455a8ab70ee63d545ea8b851e962f2c1318e630c2e2b744088a3d284e28022bdc2b7072608c209cc641027219e42bd8c5f98be55dc37086e91b7a27ea62fcaab0df21bec5328dbd13ed15ee09c83e50192317c13e867921e61dc400d938f06aa158432085f1156a098c2e88bcb1e9648d49a494d9284626f454e8a150c2e184c3558aeb294622043548a69115a158c6de8113204215ec4fd54239eaa53647a5868104c62bac5c2836126a3185c43988f729564b7a9a4c263136a2aa454c8aab1422185c30994a324fa29946de89f7263b334c7ca87411e3549f678294daa46b17c42b08ab50c82006c7a58bcb02720f940648c5f04fa19e487990b9105a1dc49c782630ace15949a280a124fa48d49a486ab263a24ac516534994565754509531d8be2158455a801b0c824e3c1f28bcb0ace15949a283611e5e032409c83f918be1dc485c882d04fa43cc33c8f4b014249f491a82630d564d444958dbd13ca54847ca874129363c6a91ad34515322aac5088a29191248d293ec05900ba4d24acc52359e5e2aa45e58263297236f44fb84a71e363e5262fd0b907ca48d209cc01b07ca4e3c1fc85610c8217c455a826300b201742e88ab717963d2ca118771133609f4879813919222e14354845b29760d8475287ff05760bec18680c5263a03b407487172a0e49f4a808c5ea97726e454d8aaf1546284c30b942715b93a961fc8abb17963d2c6488aeb0d522e141b08617297626f475254bb8c2e0fe455d8f4b17963d540288add117e52ec513942713fd52ee7aa85631e962f2c948947111da283aa38cccd284e529c0dc4c91936a2aa45508ca91921508e1f280c9108e48d642587f122eb206c1184ea5945a2a9450a8e9da9465252648caa915322a8450886170c261edca518ca2827315841318e9d09063a9200dc6410be2098c5388a75003629247178b6d171229dc56188f514f1006e32080c90272042400d87a50f2721343c982772a1e1f8a00dc1390c820324084801b192217c451a87af22163ae464f8a07035e523450f4c918be255825abd4d92231006e2f88641158604e451a80c902120fe45388b570c26268413189730c2e355c43c8a7512a2158455a805d14e62e0c3d78c9f143e522499d831d126a2d8c88c8c772546006c64881d10902296c01088e71e2a09dc13d821903461ce278ac84710961fb478a48e797f648d209cc2630be225cc4d08a7116ae184c30b805111ce190453a80c9271e0f943c98ac3170617c49c78a7707ca1e4c53c877306aa098c4108bd514b61aac8ba827d0cf236f44f693bd252201b41e58138a2eb0f942f88c9f10964ef47ffc7ed1b7b1c44a774b8394ea29dc53c877315860fe45388973134229cc460873d1ebe508c8c24b578be219041318b83149238bc5b68b5697072e0c32085f114ea158455a826301920fe42e38c9f0f5e55825c1c6410be229d406483e50f262b0c53c938f14ee1dcc35483e50f2629e44d089510ac22ad457e81d11256287c3ff82bb1a3924ae235846d1ffd1e4e3d2884d108d19062f88561156a098c02e80c910421a8c3fd8f8f2a861ecc35a90d304fe09ec320864317062944527899912de25345188a570dda38846de845b08fa159430b861300a22b7449588110f26295433d95b70e662c54385873b024a27a43e68291160536f60389272970717c42b080c91f1e550c32086b5156a36f48ba8b82a88f3884a1651758c26185c8699174a85b3f849e24eb58c26185c18e8bcb1e963f844a2888115ba101c4568111267a3ad411ec377080608f41ae53e7806a3ada9e2c94521662c0c1bb8402a67b290c51e86ed1c42) (ReplayFast.packedGroup 6 0x85c05080f70b010d36064805d04620a6c1328e2f0f5e327c5ef810915fe2adc00d9443075209fc13b8dbd0ffa150451e805900ba19fc989873b0d12310c3fc864d035e4b145198f51042e00841a64dbd8ffa15042f8810914ea292450f831d260627b417580a11732160423f85bd0942087410c834d0bc307244a7401b81920a6c5ef823104ca2bfc55b85f10f5e327c717801b14da29fc5438a37149628845408a8307560c7417585e105d135c661d8bfb11ce35c425545e187564c0c4f7831d12ea26944a9826300b2017433f823326262c5439d812519b61a24621844720461784ac0887e97bf032414d82650f5e3e3c33d9430978b291c62a8a5091af281462a8a0e844f25e454b8227141915ee51a8a3b147a3154519429b8d6a0a6a132c23126c6017402c80c9046215ec2a08dbd12ae235c5fd8ebb17be4ddc428810904ca290455486e1204e527c33c8bc5035e0472813caa9193e1dc41f487fd0a8217c4354845b173215f405080bf274e173c5c7958884cb017402c80c9046215ec2a08dbd07d2327c4ab88d717f61dc475d8bdf26ee214408487fd0be2572c37086a908b62e642be80a1017e173c2578023171e09926dec23126c608c42bd80c917be4ddc42881090ffa150402e8dbd153629045548a55224228ac1d5930313f20ba417581d101422e642c0847f0b7a12844ee8cb91d6210245098287037e08626dec2310af62f7c6de901d8dc2572a6dec0c926ee214480e8811147e28c46de8a18a03b1ff41d4884b10221dc408487fd0a82016402e8a3f143234ac341845b13ce2e642be80c301d603b4a754ff7947628941d58a4e9b7b0c746de4ebb8ffa15042c484c70b0136f669582eb08b6458a5efc57b0ffa1504118805900ba03242f88f8f0f66434c1f4827f098e31cc5cc85812536116c23c85cf17be4d8cab08acb2a792f7e33a92391a3e04c424c4af58dda4f22565c81111a5266e5238c7114a1234e5198c71147915ee118801b2ba108c61f280c904621ffc15d9175108908c64cd80c92a860a6c11883610af615043fe951107ca510c3b8805d01924e3c2a087fd2a86016455b86a908b62e642be9091018653eca43871501d603b467d94eb13f24f44a8089fa8af703242bd82311576234c00d95430536266c1b085a1271e098c4a989a512ea2a145048a4b150e28847db86e10d520ac47458ac5150219e46de8a5d0a4233bc782846326aa3e2475d927c958b1b842d0873d2965266e46980c90af6550c14d823107ca4e3c00d805900ba2a0c54c8a53142250543fe94430ee2266c56282bb061a028405f920313b52b162a08aa904c628a47459511155625f44da895b156e2a846668bd70f6e452c73e872d18d214648d08f1a91a717c4064857b2a860a6c11883e5271e006c131805900ba25444d08a7114da29d453b8a07149229e456185410ffa510c1938773133609f435486ab08b62e642be80a10b12234c17080bf05f601b44e8835306e646c40be817703ea132457a840a91a71dcc354845b0afa16241938973134225441318059143e424434182eb14b60ed4231840724fa234c80e49af85161a9c176490b99521edca518b028edf2f2c7ef8c69049644e2320ca990dc22a7231ed351125512f630b8ff682730c74562401b8192190414d8139204e006c5c48aff077f49cc518401b8c82409c064829b0272006c52b8a431c5e4d8200dc5f10ac22ad4320801b204e032414d8ab71e962f2c084813904c6016402e85d1077e1c7c3d78e2f193e294c5188a4f1332294450d94cf1c422e14523876f01e60ea498189e90c7a185c439890b097a0bac18789af235512f630b856301621abc25e8ae08c7b2f2c31e476f943626645e58a031576509c56e925915950efe06483bf17be295455483db10a22e44422884714561dbc3b88683068627e25efcf4b1796098c06490832b962e143b98bd51a562bf47aa94d911aa4d44528856717222f7a1dfcf4b1796098c0649235137229045518a551552284ca138b91170a2b7451580b3077e2c6a91acf4b2bb20f6c42888470ee22d6c7aa88110e7628fc5008a3d1b624c448c250278192190414d8139003615842f88ab504c617449c783e50af608c45298a4f133225bc4a68a5714aa409c370877317aa1a045c28d2b29b232ec832d35119bd409e2b08ab5156e20ba118c3e510a20e3442287f1046120be5e58f4b0d222e141b08c9113722954a5d8b910ace15944178a2a99233d2c5e5877317aa2bf4a6c8f5511aa29449a8856717224b6c51382e724cd23567aa8ccd0e7a32a43e681f704820a5c58088d529461e4e45d81b88d233d2c5e589b515522a845088c9109e50a6e3d282130f2504e609c829b15fe1a449b14aff80b201743d795788d23190409c829b15fe032408483f92b9e1a444089027035e071c08e50278036527c7cbc43525bd1a462f88561156a190400d8f4b17961b843408263132a1a4452084830ee62e14a6c93510ace0284ad292ae95ff03240848a3b26b2442c75c8e5f14190a6e00d86410ac217c409c8ab504c6032441085d1156e2f2c7a58aff0f5e327c1ab829b137a2aac5218a2d063a31dc6c2892b0ac90a6e2e8882104c617c42b08ab50c82006c09c8ab701922bfc3d78c9f06ae3bb42e882630be2158455a8641003604e40648109156e2bfc3d78c9f1042))) (q (q (ReplayFast.packedGroup 6 0x2ea450089e30e5602ec48d4ba9928a37940a282e119921bec14a90bb1c8e3e5414884091fce2f2c51d865702fa341c66f8b0b1da922de7118de519921bec14a8f9519a60a447aa84d11ec62ea41ba8e8d075a312c438840b1e3622da7b1ccd30e760a5433a8a3b12963f6c37e8f1b0e0609bc34d8e97835e07ea5e6c95112e629c451a8a0713da2f341ba82951cea3e541d6840b1e36195c7974d59956a1fec02984eb0f62212c8d983a9128a2c944f58bcd1bca35645008a0d140a278c71f902d052a1cfc3bc840902ea398a6accde513d6251466482951c8e48dc2048fe7179628ec1bf81752ab61bf439f87791945332640889e6979b28d45038e4713d92c960f59238869b09a400d80c9069a0ccc1938331179a0fac5928a131d2e27e2592c30f0be21ad45928cc9056a3a5c02989f52a9633340d7881b05ad332670e898f141e35646388a04979b0c3c3fd884b0f62014c5e682b523aa0c1c05d89c4979b38747b189c6964b29cc50389ed199a06bc664434d8be209a41b180c90d6a1fec55a801b069a014c0a283eb10961dc4592938520a6204454d8aa3179a284c8ea82b513f23fd44ee9091817655ea829cde50ff60fac4258771028a0eb4408895d15362a8c5e68a1323aa27e4a3d8d8d0e923c6c0bd8fdf21f92f365e692cd13f227747b1c1eb2415379600a80110ad225d2592ca351476252c4b68995148228f4376873d1952452c90a87cd0a3247548598fdb14010d362f88ab504d20d8c06486b50ff61a8c00d84eb0f62212c1d48945069a4e146f282b526ae3a5c59288d3102227e44ae8aa3052a48dc7fa8fe11c4210241b9837713ba21fc6348175067621e420382d7035e080c75394db00393a5e35a85f1037e33226f2cab5128a13ac9ac881112ba25fc5098fe11d224094a4094029ab307ac9044cc9856a47440f592f726ce0ce468780e3214a08521a6cab5128a28d451d894b12da28dc5208a3d258236c47108fe1069631c421f9023006e185c48184710ac909a61b180c90d6a4d8c134834d12822b1a1a6ccc9069a49ca148c74105221f32683d3191d2d2d162038afb0162421a1a6ccc9228e17c455a836304d2032400d86b50ff63c84029834d19924b2463b81d11a0e1dc44a0935918ee05147f08811168933261b18a3100360d8c06487fb1e42014c0a28a19148225b44a58a3b0be20d3455a826919923f8417481d11282279c37d81d31a0e1dc498e4d078ff6190a664c6750ff60ea442587711282279c37d8cd30dfa1cec3818204928319d438294ee869b17c41b1956084d30d8c06486b526c617c41b180c90ff63c8435a8ab5003609a4ab08053028a0d344bf89b915362a145208a5514562a8c89083ab0dda38841748de51fc20744565894114ce2d14010870b068e0aba5a2ca55075625fc4ae89f928f648dc0e98cc895970eac4458ecd1cc50d36aec834d063a22f64088a18869b006c06487fb1e42014c0a2826905820d343b895c10dda1cf4666914b1eaa234c84187cd1b1a1464120828d1aae22f40dc434d8be22ad400d80c90ff63c84029884b2b820ea40a288d321064d6c1a5cccd20461bb439e90c9195225147f086f716061de47668adc84d317c406487fb1e42006c55d8bbf2ac20d2c3b8834d00a60514a998269148229541ba93990e162d12134d5d91d1609a48128aca968b0efc55d8bbf1d1609a48128acb148228ac6f2811d28060ba401081af050e341a565d08315961bb4ae04acb91a6570437bc73d2296414c3e642699fee1bdc37688d304d229041d58a2a91a70054008828b12e91bde9828a2684d31cf48a587b70f9a09a478d434daac242441a68053028a2b2c1d588d314810d2e2f895610ff6006c064884b07520fb40a28acb0dee55343f994612a660d2c5928abb168a074436686d51b72128ca2f95391ec6572452046f78ff61c2c37b87f31ab12b2e55a956115ea540c8488acb227328149358445141d42464cd8a5495972aec71a894515962a1452095291546299ca0184611c420a3473150279ce6274a4f5c6f90df627aa7b7c73f0e8240027adc7451d77408c3444aff999a06bc1b2cb41205d0d8e57f83630bba0d926dec445199615340d78cf780f640ba60bd02f05ae01ec1a38c3913a10d961b2955697bf2c94acf8aa4964b1bec7b74aff8ff6032442587b10036014c08d836292833d5460b844518aa536c23085968bc31ec402944a195ea2a943798a68869b53d44a0429b957238d433194dd0a423c6c52e94a31409099653b8cf7229629ca118c8511089089e51a85a1147503de33a8f5a803708c402e80c9053609943d78e2f193e2f7c084801b0a821ff4a2183a904fe09dc07b8aab14ae28b4981831d13f60bac0508b990b0211fc25085bd0432178494940f7869a032402e82310536099471787af193e2f7c57f8ab70036510c1d4827f04ee36f406487af288609ec13b827f07521ff42a0810915fe327c717805900ba17c433f9313162a1cec09287f90c9a068455d80f7164a544ca8282271ea200843604b2595762efc1318b2512de266450d8a5114060bac9818cdb16fe4fbc2238b01015a45a2592cbbf128a3aec4b589ff144e0dd459293ee9d7725143fe854104c6017449a82e905d6004c0508b990b02116c23f9463094208644f14227935a089a07bc1a114524b8490282eb1ea2) (ReplayFast.packedGroup 6 0xd9600d804f0dce1ba436b82cd097a2f2c4de8a6913f6165c1d48fe105d2074435285690156277c01082af068e0d9450a4597853a2ada279c6d713f62adc4ef84f30752430c44a8a1489e72adc42587ed18bd0d2e16684bd1796524c1a58a57133250f47d78add1406242c528434b859a12f45e585f106961aaca6c8cfb28760d542e889bd13f62b745a68ae111520bac1d48385142a0adc1c98be3037e1a3a1c2d4a325410d2ea1d89bd0696285415b8393137a0d2c50a82cd097a2f2c4d787230156277c1c281d70d4e2d344fd8433068e10fc16b81cd15490e160588bcb28cd0d2e16684bd1796528c4d7834b05ce0d968128ea286972f2caea86ae809f50ec555404d8be229e4a1d8dd2800708e42f88ab5009a29dc4ae897f13722a6c5428a551456448455486e1097a0b340278a4107562d5c88c888b1fc22b2c00193e6859b11b4166404f86aa2aa452a8a9b1042174402782d183b20ecc174404f897a26e44bf8efc809b08e42f88ab5009a4d6c027901d11a6420cae588bd051f1dcc7aa8b8529b22bf45ea8bcb097a07645a68add19be22ec9a8873d199a509cac3404f8f8225444d0897314e229d451a8a49143e2b0c3b98b57009e184c9af404d8f8208e42f88ab5003603240268a6d14423edc54186e10d0627bc6958afd03a207645e684eb051e282416881cd06c90b463708d2b0f822a042cb873d199a31c421f958708de240445f428f94961f047db8a830dc229fc2f88a6d04da1a0c4f7831d12ea26944a98e8b158a3a8c54085f114da0c744ba89a512a60ed46438b1b050e029c0a889d319de297438881c12b5909b614987410f9901363e082390be22ad413682b70726013455b86e10df619045298a2913ee073481782d700f60d1c61c89da809b09b43e082390be22ad416886810696234c1b0804d14a626649378a1b0ee62baca6c8afd170a07649a889a2809b0e4c15b8ac10be22e841a583610d020b041aa8821051e1dcc57594d9170a3d54279882f1fc20e1402694971ede16321c2cfe11eaa4d4432e81750bc50a3e1c982b7158217c45d0834b06c20b041aa87c1003603244da8a29179a12f4275828f070a3f842c6873f0e8240048598402870b0e4c15b8691024a05ec7ef9353039a49d2147c4bd136a0e4c15b82c106aa03243b8877915ba355c46e88790c7a0ea47f088c1246e3fd41c2824b051e38fc00e48c193ee073416b8b31068e276a31ec84b0fda350c96e434b87260adc5388a751492287c57e93bd039a305a168c26d05821f0411c85f1156a23044698bcb05a2294c50d8a510ee62bf40ec88d485a317c416087c111820e4c15b82d109d60d2c18e8abd29ea34d4513434b97961f041b082c106962f543b98afd09e653d45138af11bfa54843e682931cf113ce3b98f5515fa536469584bd252207644958add05364d421a5caff15410b463e0801b01922f3214dc8bb28e109b611c85f1156a0d2c34084f3179637941b0826d14a6266450d86e117aa1dcca6c8afd170a07645a6906484db08e455d80c90be22ad41a584f306c237945e586810f82006c2e8829b0dae1b8437c86fb159228a453289f7294612f45e684eb1ffe0b4414e83a92186409431e826d0a9210d45b287250e764e7c350463d936a3a8a14ecfff129e0a74a8842d189d626d406487710ef2212c6ab83a9172a0b4214dc239157603242f88ab5069613cc1b08de517961a041aa801b10423324275829b1eaa23944768a1113fe2f5469594d915fa076431e48ed9fc23d542758bcb11da28a4a6c949b0b1a1cfc3a08d6a91db3f847aa8bcb097a49f42c690250e7e42cc01b87d3081223dc32b8549216252aa472cf55179620bc25e86911fb63fa4508808129b22b8457e482f9eaa28a45ea94d915fa09bc9a88cdf029e2392348cf55179612f41d985e395ba163439f8e3c8b1b3d545e587cd0f963f8c859429b8192006c2f88ab504720d2c2798de506c233242758bcb0f821dc43b98779184a26d45148c892946355c5ca87210bc627dc14d8a651ffe212c1d482d183ba430a14dd4a319122f2c9df829b21662c6c16885630b19178e25385e28537120c9df829307fe0a6a279d0b915761f042f88a75143e2b0c3b98d2b29b24a447da846d1ab627b41d487110cf223f415f8bd3103204641b5434b8be22ad43e082390192174455b8b830696294c4178ba914350d2e2f88abb1bca17441b08ba10036032466484eb06960ea42798f550d222a845138a0f17aa34aca6c8afd07662d3447646918f821cf463887cd051a3a946e044f384e61dcc348434b928a0d2c5509597144d0d2e4a28fe106aa3334654834b2046013430b84f326f133263e08bcd8f72014c08d83e7109617d48724b838f822adc53a8a49143e2e0c5d4c773292108e600d80c90ff608e44288363908a2ffc983423981921ad41b1823926c51cae15a909084730d8c11c83be869b1de471d42698c2e337c0a48660847309a41a682390e560ccc1938e1d116e271a11cc26906c6006c15a86750be207c40e381ad264208e2395c34d04d20d8c06486b50be22ad43958a7712ba25fc4dc8a9b150a290450994a3259a3a444ee88b713f2391c73a83ad1d463c6c766947a916f1fec56881eb164a482c5af472b8be22ad41a6826906c6032435a87fb003635640a283eb1282212c3b88bcd116e)) (q (ReplayFast.packedGroup 6 0x3c5408487ed0902014c0a283671dd62adc469823d044a286c5128a2d1432289ca678a1d01e635c411489ff075a4e32112c5d10be22ad417c8003019251147178e0910963c5400d8053028a1fb4084848106ce3bac55b88d3047a30ec5fd8821023a089452b8a51299e291c25780f31ae2005c55d9441140508962e888210be22ad417c8003019238bc70494451e2a042442587ed0902006c029814506ce3bac55b88d3047a047438f831d044a0e141d58944870b0c741668bcb06ae0ba45ab81d90d4e36142b24225a88a382455b8f150902042471785f1148628f4a678a3301e635c4962822486af0eac1d98efc823b293c7fb8357063a047211ecbcb136a294c51f8a2925aa2a8418e8fe11c424ffc17580b110de085c456811104790d9e25b8ab512a226845388a4914ea28d450f831d07560ba495182eb03b202c42e385cd0c26356c21984351c820d2e5398d710872296a17cc003298e0be41f3836485f3000c1a587ed0fe20be43d68d9721c22cb479d42f985f2000a1b2c01b00a50d2ea71800285f3006c9cd429b833a52b2147ca21062e282211cca2d062e285210bc87f18d221ac5a280b11ef504760ec82e880070324001804f023a2db49b1411d8192000c02795d10be2006c55a82390192000c5c88b8910a21f042f48ab7009e014c275810907f2573c9f0811d14ee25744dc8a9b14562a8ca678a67042e0ea498189f9051e1fc45ad873b129e37f48b58fe904ba52ec03d9334851f2e44515804f137225745c488510be22f0c4208d710ee25364933830f062e255c50987f7275d085e42288470fde14244ab411da7c21f043b98afd210604745e5828f29ea289c6fe88d4823b287ca4988f4809f21441e9838d108a207c3f88389129d000e00187ff0036032408e804f05362a1a027c2390006047406487ff05f22d44027936281d30ce40df81e326ce429410b404f823a000c3ff80c904720be45a8805b009e17c455a8ce707c61dc428685030bc603a437495770b2e27ea074c2bb07c61ffc2f88aeb0d5629a40e882fb061a0284749834101d203b425984ad09521c5a17cc0c900361ffc1a5921d209d0a763ff8a790537413c5a8921c809f2aa402795ca823b0a6c08e95d084d33f9c659411d85360efc2f88ab50472000c14d95cf05c2032400d810906ca13ac9ac838506ce290408e829d000617c4064823905c20a6c0848ab52b9e006c1b284eb26b20e141b38a41023a0ad437088d300b61f0455194cf1c42299c17c83a904d21aac0e8838b061e0cc48d489f909e70084157438b8dc2536471089b917963f841c590b31cc6102420181d519723fa41b989f900f64afa1c5ce211796185c7478cdf2b8a1dba134c9b909d61f043bf8269061e0cc48d489f90042527217cc7ff109631fca00411d93722ad45e586e111a6284c08e832706ea0be40d784f3293e10d41c544f38f82525ca5d43678dc2032408487c10ee634ac57e845b03a220449b284f306ce1f043ff85f1147a36c439e8bd7229606bc90a84350a264d9c97b8ba709560e94073809c89e7204450084eb26b21b843b994d904da3d545e588d32946526c2c6873f1ad50e162f8829b2ac10d9e2f8894f0bee17d40e785d486cb1f041a5c7ff0f72487c425429d970e253c40b8c3d25bd09a673181751aea09a214dc7c100061ffc11c801b019217c467383e305761dc4a3a87b90a1a140c2f1829b141229b453f8a4b15061b8435581d105f60c34050920313a60d0407480ed287e27bc279922a853717c400d80030ffe0f8c11c87c10192339ca3a85e30f7213ac3b88ab506ca1b847aa94d906c20a6c524896f129a29549378bd51a5632ec66f834b0d020a749a8925513d10d2e3708c910c82294214dc5f1156a08e400187ff07c61f040648ce728ea178c1b287710dc23d5415d83551042174414d8a7714260d2c1b38b528697528c4ae86e122be2a8a14dc5f1156a08e4001801b0ffe0f8c3e080c919ce51d42f1836106ca1dc437094d91eaa1ee427585030a1a0aec1aa85d117aa2bf49f081d105f60c3418780a1174218f41a58cdf070a49b414d8681053a4d4492a89e285371b849f08f552872283ca908dfd05362b721c2c6e127c209b4a6c8f552946163439f8af918d2229c1c2463d8be21b843e08fb5140e1a3c31e80c48d1f394c53986418e7a37f231ec0e901da13ce25984a909590d963e0801b0192339c3dc84eb0ee20f8c17085f114ea2a645548a53282a28441a584f306c9178e87981a5280113ce3e086f90df62adc532829d13ed0d96a51897d136a256c136858d24fa1bdc39f8b0310fe227c4788b0b19c64b7c05a910f29550d2e15d83e30ffe185c0ba8cdf0142053c186840504270dcc703404d839a0d1c16b4003847217c455a801b0192000c0268a7712ba25fc4dc8a9b150a29545158aaf22422aa4a1e82131426528c166943b148213cc63b901315460764a47404d80060134543943b26b5013600182390be22ad41a588bd01920424026801b2106572c1b28bcb1bca12f4ac6943d1022265450084f32bb23a2ca4a8a3c89e74a74426947f0fda1fcc827954f10810d2e001834b287628b21a5c00306960d9655d831d287a295a1a5c0c90472000c02785f1156a01341b08de506961ba4373943b14ae29a44fd8ab70b2e42e41b283a9106a076417780ab09e5) (q (ReplayFast.packedGroup 6 0x532c029814508663f4c5dd857d17f630ec05080bd0b1213cc2e791ab2b12253c40d823b26f62efca828e931eda0a1c3e9849f023a1264a79801505d62b3c17681d928b65154501411da6760472219c2fd022e0324a228ab70006510c3b88e2f0036532c2a087fd00a6116c21984c70af71264279c5410c99131e05e8fdc89331264354849fa5aa481224cc6a9147d10ce17e847e8717544c54c43858d5229d217ec003022e1ff43d382fd17f10d9e5278bc514ad0d9654b90ef14c10be62bd8a42826355c435441178192000c00d8053022e15040b281612b362e6208bc0c90036000c3fe9443209e1ee4912801b0006510c06487fd209e1ee442288510ee20be42a080530be2131c6398b990b0204c408b845b08f21b142e78367013e12644a08365102254f21b3c2b91b110d9651d8a41148628f4a428a3286af4aac62642f98192006c00180530236150463942d3a986152209cc19f25f101e63bf94908007000c17c8079019204e43f9959c847b1eb471784c31e2a0d6c3ff8841057a016c09c87f3102e179439a881b253608960cf82dc82731eb4a32894e823b29c45248a071d62274203cc00301920be400d8079146e04745c880f31496042409c86770bae3ae472f8a08827317c403c8a6d00060324a228a87003604740798a830dc22e4402983eb0ffe212c3b882f90212292c53f86ab0d52074422d82bd061a0c1405080bb027217244e98bfb1876480c2558a0924560ce44f7411d80f20be451b80030192288408e8b890cee292c18e8c7703a2089408485d71d722824114c1af291908963fd87a70c85047617c8079146e288400d80530be229b400180c9288a2a1c53f8ab5150204740848a83044a0ea41ee8fa7289a292c2408cb114ba52946b88a0905a620d483f422580f22a04064800305f229fc00d8053144217c455a9445150e04745418109146e29b47178a4b063a0eac85b848119622974a528d7114123c5483f882d0412193208eca370ff638243d3867b07ba292c18e8c7703a21b54366847d0e1610cc6e740798006032403c83650cfe1ffc08e85db2b0504e61048ee4823b047410485e4823b045c9138ae90e6d03ce90e8e0880f3000c064944505f217c455a801b01e61e9c0848079171219dc3ab8eb90d32067c21a84810e6e014c0a2854906cd01e60018e2f00060324a2280f30f4e2adc00d85f1156a0be409c88d302121dc438f88210ba201e450d8a25132228a45168a19219e289c16686dd0d56051450e81d1023a0eb46fe81d513ca089418784f3235508963a48e2129b20b345e594471fc22be47618fe8823b17c455a8a25144e38840a28a2d13222f2c4698add1aae101c5ca876f03b60cc414a8d8d08161d240bd8b0280f32f2c08e84bd044a08a44cc8a5714a6294416694d90d5607645a68e2100f108a65e5811d044a12f418e83ab128a0e1411e4225897a265451f8a31059a53641ab9116827317c43d3877112a226844b98a35143e29d4354846d16ae38bc52440f385f2000c06480f3044a08a40848481027219dc775413985f2032408480031c5e006c1f68fa705a605141d494450be22ad455b88d30716286c5128991145228b450c8a27059a533c7108a1d1ae2239c09c89e5002e398c14a81d504010e2e2f88ab500060324a228ab705f20424717801b1f4e0b4c1d488210ba204741c58a5714a62944a678a47260635c44f4438b8ba220842f88ab505f2000c0648e2f288a2adc08e801b07da3e9c5e588d302120b4c0a283a90e3e0c747f0894507160e1400d83ed028a174411e411d823a2a621c5cab7156a28ec51f8a43147a0b34a678e21216628cc6b888e713ce005c1a5c1d7040108a6001867b0452000c33d87fb044a03240798e2f00360be41f6815b18c60ea4a2285f1156a0d2c50d8a25145a28645138e2107161b34365845b0aca184c24f81e50271127e4c8894912d605147f090b32806127a1c5c5f1156a089400180c9288a0be407983a91c5e006c1f68c6302b60d2c5168a271432289450d81450b2e11f41c5870b0271165e00183a900e2079400182f914321fec0648e2f288a4e3424fc43313fd0e2e4a4896b08b611f42b285690e16184c4f294471fea227c05a80730a950d2e33d87fb028a38bc1a58a4f14a2127c174838b1779127e2198aba871726644a6896f05d20bac59881d10162273436a845b08fa127c25185650e1603ec30989e900f6074c7ea854c869719ec3fd831d18de0c7433d87fb019238bca2285d10dae0d2c1c58c7705d6074405886d508b611f42b2870b1d6a20a40e9888b081227ec254c6570fa50e2e18e81450ba20e2c6248070886724e4326438b863a28f47108a430dae25146f28fe11796116c23e85650ad231543858613015602c44f390b31d6a4cf40e9887722d90d2e18e8a3b286e2d8c0e889d70daa11f424f84a3250203ea112c0c9000603cc717801b05f20fb47d382d3096e05141d494450be22ad44a889a114e2292451a8a1f063a0894084848114ea31dc17592a303b202c42e385cd0c262d342198435296e0d2a169c9390bc908961f6815b18c619ec11282298eae51242548eea844b19ec3fd85f1143e28d4524831d291231dc0e886d50d9a11f424f84a30e1603ec91491ed05a624e459140f380060324717944505f21c7c2f88ab5003620842e88e091096) (ReplayFast.packedGroup 6 0x2a4a65ec9db15562a6465e8a64961b0adc1c98b0d21e533be708950699930adc1c9881f17a6071c97c4cbb82fa16b433141058c66041265cc3a3103d32ce531873d14cd32466ee8a7298ff0b2c163812d0496400a639c2c70d121a2c165812d04964512637c84f0bae207a62fc75718b319dc7874c3d8ff630e638286750da1309e46e8894982f093410c4bdb8a6a1c4c2594bd98e1242125e6c3d906052f161d490c2977b12ec2e94bbb807e08bc58a4ba990b6368a5ccc3b705d620ac05086090d52116c2bf4b898ffe210442186371ca92e1e2dc84790afd2e0e0cf883b0429139e15a84e696cb20042bc81672a4d2d6e3a08f3e96af034475f80bd0f3d2d4e0f58705100219d4a918b25057a246c6fb950c968b0e743b0906a9687139416e92f90aba181a596c673032704f40c94aff80f6025c9ca4adf8006288c5268a9315221e5c8204acd9352000c4e04acb8c2a182c562ca2f0006288a560c3792579298665c8a549367463c02949af949e27cc4eb832f1b0d268e1b7836902c2402a252ceaf094a4c5a4adcdcd14f9255e51183b7149925060f38bd8827704ec0ab81969273290c51e8929147d242e8928a57142a53dc51649019012202c54848f5857e2d0a476d31b008923963a3912e91bb1d7c5d748d5839e0112460c1eb1701117e22f846315bd22fe216846e89471a243e6824103ee4762013c4a3004d22f631891ba912b207c1ca8bae90df43848bf482fa58e15323b7c16701cd1946a5894ae89bf19d46028ad107ae2d620f0c04517a636aa065c0cb03c2170c26f464b90a20f7421240cb81960d24049818b18a507860658021069203fc04b81e081cf192c00186508197039c065924903c3078426f472389d2181a0f0c3490126062c5fe40cb81960ad40f087230126137a391d0dd019507860738349012e2b342af84e525d5032e0f0915d030a032a0f0c1e10195041e001810683c3078439180e70692008402d818517fa024c24081650ede1c445d284e109591a3e2978dc889bf06fc15c839d24e9078639180e7069200840f0805b017a0614875915d1365078607383490042078426f882f00a611d4347482f853e06fca5641e181ce0d240108097037e43ac0f080530d1e11d46ec472386920084391476fa36a514c02247238e16492a0f4c1e9053e087238ac60b0bd1039e1a480e7037e0e7416f46f78e2243aa362c34905370aa4389829b133d1a4e02e8059053e087401e842089bf0d240108bfd096612c40c584df0d2346d492280448d1f032c321c1bf03c6086a320c0030c96211a31ec6750e061a622f4c58f1aba21b432c843520b5178e281850f0ce5175e2ff8fa08bab425caa845c783ba23144648c9d00a2184c23385648b2f1fc43fa92e88ae706a43fa85730e66137439c457b906620d40b545598cee1d64692451d8cea364a27ecf8b0b423812279c4bd1511127e045812b059112660a5814905d5125e7b889f8886706dc57843859496163c5244367a54a2a9a1b2c00325610bfe53d9387154d0bf63aa8dbf0fc50be60e7869a855f4aec029429d8ff632b2132c7af193d03ce70483e901e508f63ff83e3108904c64f483351399045e8838d7b0f95042614a81d31e021022082cc270506357a001c5eb000503b618b91972946388416684bd194503ae0c2942881d31e948de40c98d96079438e404f8cea1c04365401baae21aba001c0030036013c2a09568809f006c5c4811700060324027903306b6510a027c01b00061ff42a095108037045c00187fd01922d4400d85f1009e1eb426189c317b6412ca638e2f1fa604144a7881707523e9c11e845b08ea11ec11d87350d822adc11082f901d20d9c1b2946f11ae2852074ca71053a292453995bd14b647b433184930a3a07d4807404f8be2045c00187fd01922d4402d8541003604c40278b9101d604244ab850509fa30ec5cc857d014202fc2c485cf2b1203a47eb40eb8192013c00187fd07c621144a7881b2ae9013e098811700061ff40648b5100b6006c027903326ee453ca21404f8262045c02d80030ffa1504064804f20861ff42f885cf29d9013e08b8003009e16f42ac404f8192045c00187fd16a204c455b85f10a8253ec132804f075203ac5cc857d014203b40738b1b22720e4c15b82d881d717c43fe80c916a2540c360845b2a7a12646958a6919622a92027c11700061ff40648b5102622adc38a804f0a82006ca2187710a1a522c3558b990afa33ec0e8894f01d603b407393a5055e1a4c4fc953113e9099655b8a7714ea29e43b982648263045c0018f8508f61ec45cc813105fe477a098c00301921ff408b954b10a23c842a09558823b506ca0c4117822e032400d80030a821ff402994cb05fa042408e8165173216044a7847f092e55fc06480030a821ff400d8053022e532c08e82fd02ca2e6423f84c708b60fac1ee9445156e04c43b8857a82634f6408b411d8192000c08b94cb05fa04243fe811d0cee3ae40d08d88823b000ca2187710192045c17e9445003615043fe80530be22adc08e80c11732116c1c28131098e0af4279830d03a21ac4a7f41318192006c001811705fa510c3b89445156e014c08e80c11732116c2f88385086604c424ccaab18b22a82219c1311531047617e81170192511455b85f100061504a2187fd108a205c3b88e2f0036))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x313400189fd1da320244fc4ddb9de63b446ed87f10576279c07e8ef310a22e44421850f01ce06148214ddb9de6414c07e89e7071a376a829c8510ffe2e4466a904b9f6a210a6edc8eb1bb60932819c9e31c3a0c3c70d832d10ba40ca126c2bb0842412c1268368a0970aec156827506d140ce4e2819120663bcc821c429084a3bcc12b8fef208627f43ff8842a0872034820c38d13cd3bce1ec83cd1de627f2819c9c50322345e5d7839f1a2d3ffe3ff866725763ffa31bc7ff07b22e4495d88430c6e09e4029502da0821e8c3b78ad89a4b34944e8501d875a0ebc1bb91ce9dc719ec7714b438cee3bc49a08b42a0231974aca8658a007264c6974dc9a5ae2eec28490a68e471c8c40f43a5874a37227ffc63700a521ee4e18af710f6014a70fca091c3e18540018a169fef19e4a3e483d8cea20f27eec7c12b7a1f2a7ebc3a91fe93f562eb884f1b252dae049833b05b115663ab8b8d16d6050c2ac4d939b26207a17cc76d05f118e631b86389fa7516416c4fc1908651d47dac50f01cd235646a82d69f5f10942158277055918e631c80529f4f142c0b380529eeb07ac38482bd1eea3dbc1a089e10cfa0af4401830d01421b44366845b0f3e0304544859d0ad13dd672081eb10061c2433e86d10d9a36049584f6f83d61c247a18d8e9ec70ce48ea8f438cfa269a79fc34123f5391633e8e449e77429c28487329e4308dc33b86991dfa429c054409181ba037c03980908d7b067435e869a86470c8c6b94f158db21df49f587ca9a6b016c69a4f0f993a10f45814ddd8e263772780c2b706dd3bf63f98eeb8e66142439b4daf8f5236ba772c7f30a821376399873909ba131276ac5050e713b0e4208843111205a40294ebf87be404275ac2950de207ea757c05b00ba0fca251c6d916fe1d242514e639cc629c273aca6910d22a920b0c36f06d205841fa4dd99a562a42394c7291f8137261f8881e9adf283453f8ce313ad305e50a89c7141a280c502879b8a4232ea1c4c36b071204dc02241958f36065258cc23716312f1642987ef1add2d960e88bc48fb306f460b93228d1f49a45b292e686a316249798e75100247dc75a87f306a21c0c0e391f11df21a6c01187710e7612cc28987d91dca1f2c37d89c50b5227b21a8c58925e639d48fb811d1d6a15044008ec306a215fc45e863500a63abc99f43518b124bcc73a91f7023a3ad440087f31bb21c2c3fb868f03e2067473c8ebf06a11a3e75a858925e639d48fb811d10021fcc6ec87071dca3b0c38580230dae15043fb908d0d1e030c76a937f0a52372276ac7a10ee2008c6e485131da93b964ef85a914f13b56a3d87cb0fa61cf4956468f8ee2008c08e91f725e6162402d8059018205940af87bb0d1e366422c84c5095a144c75f83511a1e3c3439d87cb27d93b0e8fb85891cea4bcc4008eb50fe6376408e8633170e3b0c84691bf02ca46ba761c1f10d7a030c0b2884a9bb3376436881e500453afe1ce885d103e472c8998bae9d6b047497988011cea16242c192e702ce18b4318863300a619f40618eff1d5f1eac75785a91a7d3abe4f0880b13a93a9633a87031d2754fca934e798fee343a73ad2f308f247da2f6c5ed1519398eade86589cbf204c51a4e558fe20b5a705c3d106d1371e3d5805297b30f4402947e9841a10aa3f2c0450c0e0a8c9fa4755837e4d9a3a9c5870b0211e42e745ed8dda2a4a2f4ca8d1522333454945338686382c8da88ec82171d44085441988060ea470643c18cf61e5469d410b8f2a1c2420c87e3054a1f840858e410cf61cc426b83c1008a3afc29944198e12106433d87510f2a1cc442d810b153e390438485e914d60f043f291b9050e0a943a980410fd2285c3aa813721ca0fd402d85ec8fd301043f88fa125f205041058dc68bdb17b44a78aa7214e3c4a3aaca59148a1294a0145ed8c0a17b23a9c7510f2a1c24085867b0e6217a41e087e5054a200402284bf08fa07945ec45e9821620045448e41145e216c52c831d0ea219ec3ca87330e1214cc2f489e100421d4c1528bbb049e129462495ac8ea73b8454487510e62011493284d909ae385466745e98ea21cc426d804517762d8c5224533951228bc01f853313c202ac6bf894f14f6385466f4533807e00845448a9f1afe253c53d8a951c2a17a220cc1e51c75042e42c8419054a1e5438485330cf607945ec810b0ea21cc2299c7530a661f8220cc7090f2a1f8c20c87550fd207943ca867b17b2042c39c47e98e121e543f485350cf606945ec86cd1002470a729c19f0431042e0858fa29c83200c0f587091c7538f638b946b096938ee33d8f749c5f20344098a89000629f2711c329150137e642b95489bef29cc3768a789bbb56b49984dcf86763b726e0c8530c66211a5edc5c500422f6a615c761185536fe406881316a729640018a4c95a30fa41f595af00a5218e1a386f68333008473380bf10c605740cc466d90022c945a981eb15a22d640b2866c9b6300440098dab85da25aa5f2c34917c9368e2ca865c981f1c4460749bf80a618dc4df4d97912a364e3008bd29b1319dc3ab8d878d3231162728c449b0b1f142054d7b8c02122a6b8ca4d1e8627c26b5c7350fce14b42624d5b8e6a17fc2624d59a96a29e21adc35b1086143c42245579afe155c6fc4d3580ba0fd2692c445139d341e415880b0ef6) (ReplayFast.packedGroup 6 0x49a42be80bd0cfa3a4a966c0bf25930af42c252c7889a157a960c639108d306e383852b0fc12b9e42a879d07a6306a1c8c391066e0f345f0906f15cd38e63f68e38a57b16cc23d857c98cb196432e84d118c94ac63be87c327ae3a22346cc6911ca06dc34649a7934e0c12957c70b020d4a863c58b96a5370cfc8164be58322217c5f25293a8a248c44224fab9fd215245858faaa4ff116c43646ef8c36534a2cfc6ef0a42167c30a86230aca534433095c30f0605d420388e4a4eb11e42a0862d25cd21be43791b89ab728cc2c98a36991b064419f842897831c4c43e48dd91ba0d961b2905291bb49cc522884f000623745d785ff178228f433b8b8d1ab609443d68c8c978317ec51a9273148a213c7a78d6b148628c40638a0124de2864188894b132a25b45e08e8b1af6356c1b987710f4e1ebc3d682c9147e014c04186a927de525c0a288e5080e11a457d52738bd63862937c7ff137d356e6bd90e11af6000c5d7860104a2356c58a87ed240d35ae00187510f2e2ebc2ff8d6b1af52f0636b86ed0db61bcc5218a3f146621643a88bc097331dec5cc526d8be2386208bcecd022d47360f5880326e5472e2908cb50faa441c13584069817202c52246c7855221541ec8c0b08461b1c0ac91cc88470f6419e8422a34b0aa429a87130fd645de3b48bb8a2c7072c5d74b11838e2c428a5c635017a2e1a835c7ff20d510ce3a4843289bf1c1426f9112a28b0d042de8198a26b020c16549bf909e26fc57b863910893c3e7878686a1c71bc414a8c871fce09a420388e51a95429651386ed1459411e2da8fd09f7742c42254e678b76399a244c48509121522084c31902112be69f08af881db163c07644a3806a128a36cc6d9284d299600191628dd71bac5324c2d857a30b27a2c16321c53afe376914a983b16947a2458b8b563072166c58b059919c615e86708b47168ca6a4b7f8db22dfa6fac20923952dae15a8b6a80f31b6403c4dcf8a7a411a5b0c2bb1d7d2d5615a8dce964f1e9c5aa4a6593ee276c5328aab164e294a3acc32f1f75064e23a85bd0afd048e3fb880503260c240d28307243e048c3ac87df87c637d23acc7591df9048e3fb880503260c1c1f5800307c6048c18495a52462487c1ec83a9033a06940f881d10a7a1fcc020914505ae1f7c45e84750afe16f45a89135252646943708afd21491f7e5b0845517e61a7c3ef912ea28b1fdc4028193061256949188307243e0f8c1ec83a9033a06940f181f103a20dcc09f82db16a244d48a28c2524d9451600191451cca45dc4fb923714a545de3708afd077e391c4fc51358eae3bf20c9c7f7000603040c983e305f606948bb8e06832714f405f91350326272c5008b71146915be90f91ae8327030405f85750ade1fdc402819310964c2c3d68df4a4db284456486aa9beb000c82941938a7a000c40283d9243e064c40989d48327000c9368df524de213c0c98fe4a4df4b347398a4ea4db000c4098a6e8d5b16a435651a5942229d44ed8a53234a312a2c1c7fd0afe160c3238645221d2b6619f8ad89fff215c57b8ffe95af008456b526b8c4249960598cdea2eb45d44ff46e595061b944f7523980f6028407f49bf95ee0fac4df52358dca352a915c77b19f5471e21591c7084948a60e8908ca1af435c90a5227900a370a912ccf3142d487640692d2a42b014c3d48056917b16e445e4b0d828235fc2f8824f1619484e1ce881f028250ac12e84e9177235fc303520b89d21094211813d04b201128e1c5610caa182c8e1927ea40b13a440f43c38786222c4154d5d8b2a15946ae8da30cb242c40bf84ed116247ee47c84709f7b01ec7de51f1812643728e3c277238d47b60019144a39f025c86e412b8256368a8e5c6031afe1d7c980822d1dfa13128e1c003152546ee04b92eca373181424551b3860e040407f945f012a065a8d0c1692a5946460bd8660a2ff1e7c367517594060edc50b4acb944a2b2c510516d94ba2a0453f8a8527562a1a8b5ca55101229628b4cf7d142543666bf876d21b1458e15d83e3047a210c28794750f7209f48bb806ca2c30e5c08f515f92022ac44078a94a2bb18cc6af4d25aa1239cc2a48d2513b1453e2a0910f23ca36648b08c4c8327064c2f1514782b614e28a2ca932273203c557512f8c8a1e8c6af51179492293c73989cca14b429454d510f84663b9287ec7ad2685439690f847b1981433e54b8a9b0e7a2a7285dcc7114bd40ce50a9033141d42968528a76a16f01ec1ac50a593ba39cc509509183ca2e0277fd231276511f633d847d1dfd42162858cc09f7f3efc90e905a95b3014c05d83d715b135ae12882571ad5420e02d80590f7d41ae7df905b01d24872832ca4d076228e282dd2130c72413a82bc84302d22102829cc291482204c548504388b212aa820c2b7072640bc1b78133161940ce5028c71140d40b60c8885f08553bce0f891929dbb03a47ff4ddba066278c19689c51c3a386c1878ddb1dba279c07e83d91de646444f74ef38ffe0f642b0902d17213b7670e8e1b05760f347f9830f1c36278c19689c5057638741e6903313e63b744f785951de627c40d2830305f6028482b89fc9de740cc0018e1b1c3a03f44f383cd208640cc0018e1d01fa41021c4c4e921c20e226edd03313c60cb44e28e1d1c360c3c7798ddb000603f44f3838d2087)) (q (ReplayFast.packedGroup 6 0x5322743c78719f539867d08c9305b9325628c860d0cb12cf63fb911091e30bfc2a440a5a9aa029457c4439900a2dd2120cfdb1e6505e67158a4482e70ae4335416f8d1606bc882409b95661bb434080e5153e2bc434381af086a05cc21c85130a421464535809b142e0e7412089e102f219744788f310b6a05ba478c0e5073a09044f0915714f51d4e400875282df0ae416b8343004612b425a84790e2d026e0d789c1130606d47d689fd058229ac09284350dda29ec79385d102de14f42da855f1afe180c151809b192a008422d909e82df17440198a9f1382260c5448e1510da42c46d18e87089205bc6fe8e6088732acc37687cb0faa09ac0188af1035e0fe44e089830cc619640bc816f220e278402888db052e3dc450b839d04830d1457f82de82e72acc3768af1035e1a1c07283f9153e27044b0898302e600d4264843d099e39f4ac786630faa441c0a6826b0aee355c02888db052e3dc419a81f7142e21ac9468a2f01460bb20b9cab30dda1a1c57881af01ca0fe454f89c112c2260c21c81b5036e27f4120887f0a4221e400f81731f5a29ea0b9c52114d625844e0887f11e210d43768545089210b459e807b02e6278464a82a31afd32561a48021295a085438581d10d5e2ab20b9c32d02e52cf62f88a9510da2a242aa85b50abd05ce2908a6b12c2260c06d80df014205cc32b8f1b216237f45448b5d155910e655986ed15e206bc34380e5153e285c1ce8b3d20fe28bc7958439085a0ae4535928705ae27841a18de1219a32545444f2b835e0e7483f8a2f0a8a1bb44e0896113063cac1878343068a27f44f081b30ec621fc05188f105da11240fb8cae9e5706bc1ce907f145e151437683f9138225844c182df00f6025c79589e110fe23c4224852104821d8c0518dd0a0ff0ad49454f2b847635fa59ec0e515661bb43438a7b087e285c578839d14f6152c0d789c1130601ec16f8343068a27f48ee89e081cb03945228b3d1c553ca639d863c9d0f11c472884489caf1844a4c4b3d967a0394430907f06c9348e28c87771d7d2cf60728a4510c22a7c50b92cf26d22cf47948a7a967b291452c83750a8a31ec16481af01062cf45538f2b175b3624778871117592cf652c8a451d1a31ec2d089c113065072072cab3167a2a9c0728ab1153e21844e0898327e62cfc53d85a10a92395c2a580c7142e0b4c97283731a462bc272bca59061e4da419982b707260b644f080930e452cfe85f91b8967b03945588861171a15641b991b1142e4da42728b3f1de10396430871f01ca2a9c85c915e91c31fd459e40e58e3e2964559868111c2285c15b8393074a207c274804504ba44cc12990ed208243cc1b7830f0be20ea45eb945901ca0d1c72b48e18e7a1c7c4e08983064e2f5c578915f01ca0b242f892e514f503961aa80e51d0d00ee0da86fb065614e4441887f11c221e401d8382a56f200c95b937d060d4c664068a38a62f19fc947413f84b604fc0225313874a1c8a985c52f089e12d2983c6771d721d5c0cf86991e773cec39b4d6f9ade29c2973c4351de10cbe0be832f01b94a3e39987370a121312927c1a50da144de1b489a302c209fc36650f7a3e60da2372c05d00b2194a158c6e5056143a63cd89d89c7b2a4c3ba8a90905f20bc3454a1d95422a8c3b98aa49273401c50e45dda1ee2ab22eccde1101a24e207ac7950e6503c63408dff0db6042c55640e5800603949278a1681cb000c340854505fe10d43e083f906e6291415b85eb129e17d44308cb9226e50ac874825300f60dbc7f485d90bba516454480f5068e03c407280d1032638f2927c0030e7a27044c1838115e21cb42f58a9f22fb16845854be98e162fa289fc0bf0c6a39a4037924e84831f2c3ea824104d62c025a9c60b0c2a2d4a7ebc70b18093b0e2328a469acf0afc8be4c179afe0e8c6bf81cf220a35fc2ae84f497f316bc3058d51019e368a29cc74915e1145630685150cb1092e40080d10b7a02f475292e6841f27fc4f1820f1422092c8ba9302849714e450589e3041e28444e389ff04962fe25a7c7fd1abe210c1f2923084971dc44f18a11140624d4500824b109e436c6138c248497280c4f18a0d049634643fe8609169e212c7eb8a1497f31a0c4ff4539841e28444f1800322ea4c0c4ff420f8a72271c50189ff041e28245b18a011e9a1fec1258a0d109e4c043d887b3131718e4a6b80528497401c504420f8a72271c4ff8a0329fa278c4c6894712d2083c50a82950df6262c5fc8a0d282e05f47fa83b507660eac49b8c170496359c09694d50c121f5c2a58a069acf400478d913f1a95092e23c86fb22f2092c12381d119a601c43b88a131df233345074bf9909e2fe4755498b9e9a14e2107c5391e9a20043ce884d041e2fe476183648a73282c29c89ff138e000c50b898b140514e65058a09000645a42a08003142e19ec9478cf289ff18cc6b384ff0a714c163bf941ea28f016c8a35301908621041f28638a5d727540448a6ea5d3316c5e844c78ffa48c46e784c700a5190e0108642932f18c47814635900a18d44cb52e18d5e09c43544c5b98b615f296ec33b21954b5619e92d3900a19c26a3c85f055214d46a352cd90a6222495ec6391081443640092bc8c4f1bcc24a41df82a2077c8868626a2ff0f848bf47bf8fc62c3c3df526986824b32749c80115a6) (ReplayFast.packedGroup 6 0x14fc4de86fb0fa61dd44e087fb00ce018c75481fd061e0c7c19881d1132226648f083048a7f1f3c33a8479134a035c29f89c1033a311a29fc53f0b1216fc4d686151c6514fe916853f101626a23e7c6750e0626843b08699086a11e496f89a48413071c4c640d781ae2634195802b009600b40248029008e0624a8c81f500ce018c0348b5d0dae33544de8f530cea1c0c4ce820103a236142498f7308b610d434f873b0f9e1dc43ba82092475361606b898d06562d7436b8f530e0626742cc93230a3a26925aecb5d137a3356195802b009600b40248029008e3c1ca8b81b50dea3aa25aec32b0df63d4c33a827481af08cc5ae807b01ae00ac025802d009200a402381892a32018c03280df130a0b5416b8345067626644c88945076e203c5664233861e0cc411982d696bb2d744c283351cf12d765ae899906620b745f7c37329412d761a2866a81af035c187831f06620cd44c88999130a0b6c590c2fd135a4cc43f189a517de267206bc02b009600b40248029008e0624a8c806300ca39e403d9331134a1f8c4ce80d70fc6267499889a50b12025c4d085a1135a49d440789a885f3024c17c81e081af26141a88b5d0142035a3f1c5a50b624cfa378d4a11331135e2fc91b485fb16842d7859513422c844c2427580ce01a437d81ad035e367c34d42098ff627020d6c6fb1d5106260d6867b031226c475c87571b1206bc34c84350412266442d89bd0df609d44c6832b1d5109d67a389ad182e2d9c4d0420987f206b40c489b11b1219ec3ab8eb9260e067c00187330f2a4f1a0c4c275137a1bc434081f500ce01a40c4899904120bf43ea8f552b421cec6c2881e85fb0cd418f832b130a26444c691f1073a122a104c189133219ec42e82fd061e0cd418f832b130a26444c691f1056a200c86e839d15d21fe404b82d70412067c30384db0e6d0bf60c4899910ba26b413a89bd0de21a040d6867b03ea019c03180690faa3d54ad08ea904021cec3b88d85035e074439886cd0d9e136c72a8fa31dda0d142f88350831309d44de86f1035a19ec033806300d20fe419894a106e61f547aa82010e761dc440f81d10e621b3436784db0ff63e8c0c4886084eb06b40fa86f504ea213442d89c113320cc40d6806700c60194100840903a20edc71d8803132109d633d87950ea21ccc39887e30fc20bf413a84d705562dd65d58ba8835b06b418790790cf60cc419a831f065626644c28991131a0e741cd82b505ae33540cf81f10d861aec58a4b21a492269235fceed135906b683c802b005a011c024804b00521afca8b86d703ea019c03195a104023aa40d681d1035e264415a8b210e3a2dd416a82dd266a4d0416b4b7596ea26942ce933125da26125bac67b232611e41a886d516ea03043d04b218e0e2c844ce85990b6226948c98984835b1afc36b81f52b423aa40d781ad057239e616e82d586e60b52590c6d70cf6018c03487950e0e1b5477b899c85ab5284119c39d133106b636b86bf03ea568415c807b0dae3aa40d7806700c608040e886bf03ea5684170802b005a011c024804b0052545c83c8065219a0b540d680df130a025c4d08fc50dae019c0348c43133a1c1c3ea89bc835b19ec99889a51b5e2c8499185551cf206b44ce89a1046616848a589aca19b1b5c75481af00ce018c10081d10d7e07d4ad09079005600b40238049009600a4a8b867b05ae4cd49a09331134a36bc9a18097130a16c4866899ca6874cc44d2867b13420d442d285a1133a26b48a5936ca68301ec36b806300ca01a406f8985012e0d144d08999188626743838d4b13794cd603d806300ca1a149a080df130a025c99a53418cf64cc44d28daf268226841a885a50b4226744d684792296371c36a5341a66219ec2aa87f8a66316742c7933ea0f300ac01680470092012c01486bf2a2e1b5c33d81f500ce01a43f888030d7220044c889a5063e4cc44ce8707137a3d543ea95a11d521a140d78d8505ba01ec83c8fe90b3a4cfe4d08097130941e603d9079266b15444d04d8580ca0dcc1ce8d8513314cc618f802b005a011c024804b0052545c0fa806300d21664ad08ea9092a06bc22289a120f20b7487092f921431cc439984db04a2011283cc06500f6025c83c89848d7f1b5c3808703133a1afc40188011322269418f859926691afe35f8701137a1b5c33d806700c64cc44c6832b040207448508f54a6631c0c4ce87010dae4cc499a85a50b564cf64d085fb13594cc619a933113094cd64de867b00ce018c0348ea9092a06bc21a8d9f0d3d4cc635f8331063e26644c882b519aa07c4361c67b0f421b5235fc703133a1b5c35f86bb0d86116c33d93310b324c8c4d287f91b5e15cc0d09340a663018c0348492a64716942cc855513414c86405897681e303c43768ab28a670ae42994fc98cf63f2281ad0350cb94c761a2902ca6372a7c2d08a7aa5d316e493a51a18552217c64642af8c66215cac288570ffa270c1574f3b8c661ff42d992e89c03210c70088408c8354fc8d042ad884e0ab47f7805d00b21902110c2211e7503d633d80f4a51b1c2487a51dd8c2a1982876c9c1217f1dec3e9509f86560c5c19689891322261415483d9191941fe4d884df13693eb6001897689231bfc2484f3190ba38c2728c44b1ca211c2120c5a1161609042a44f2b868241c2793c05307c2))) (q (q (ReplayFast.packedGroup 6 0x1dd437844b986721bda1e5c98505fa07f406b898900c601941e593cf23a10f2e4ce82fd00960124023802d005200ac2a986e727f90bf606b898903fa162417e89850b5e16a42d8859d135a26844ce89a50aaa18d4402899700a62e3c1d491e127010bf615a80d7131212e406b898906724b4a0fec0d7131207f44d682fd13320ccc18e8327130a26444c682b50f9e16841e54925935a0194034901e8d231a443b342fd83fa26b418780d713120bf44c6832d062e26144c88eed0b2a4b4c4d247678ece3d52474c0d71312165496a89a485fb07f44d682fd0f9f1afc0fec0d7131207f44c8831706420c744c6898513321f3c154839d26391f3e06b8989019626f44ce86f90f9e1f8e49889b08f9f019c03487d50e7a3d3c4dc41fd83fa26141968333131a26643bac0d713120d2c32dc1c9175d07f60fe830f01ae262426b898d064e26640c8865b137a1a447aa87710ece270442b83d907aa4b023b3c77101ae262403180690eea1dec4dc89b503d6200c33d86d5180a116c385849313391a4606b89890dda1b844d889b509bf0af426f465b861e07f426b898d064e266406b898910be2f9484f83cd0bfb0c4c4e04533937226fc4e044e78e22139a26bc0d713124b4c15a84d70bfa14cc4d88ff70c87035c4c486d70e0a4ff22fec0d713120ad426b85fd00f62684033804b0092011c016802900d200ac2e280210cb6153421a86912a2e190c389870b137a154c3ea8f550ef61cf44e0926f1371190e06b864313111a46388930b039a46b4350465b81ae262436b86428bfb035c4c481bf25d914ce4d0899d0de6502226bd18303922e2a0fec30f01ae26240fe899906660c7419389851322263415a92d3097326942c783cb934208ce0df918283fb162418780d7131207f44d28233133a4c8c2d885a5130a268489f8991062e26343f185fd0bf21a42119c0d7131208cc4c88317064226340658984846707f44d280d7131208cc4c2802116ed08ce06b8989065a16a44c689a10bf214ca0fec589061e035c4c4859d0b1e16644c289a1133a032c0108191131a040c18b8095132206b60f181ad0bf201120d6c2a3264d062615181e3264d035e0c481fd06560c7c1988335131a26444cc89850466269406b858f0b2a26844d684d725b9035e11989a5035a019403480d723ba26b206bc1890662266419a898503220c7c4c8832b131a0c3c06b89bd10be0f2c1c38c1887970c4c0d640d7835a011c024802b009600a401680d70aa61ba413a423383120cd44c2831f13220cac4c681fd2326067411942d58576467a0c4c189035a011c024802b009600a401680d70aa61ba44de82758ef63d520c4c189131a09d4a1089ac84eb06244c682d5008e0124015804b005200b406b855300ce018c374820103ae264415a8ea9035e019413a434b856a0e749454189808e0124015804b005200b406b85530dd207d40328069058256840c48991069621644d686630cbe16bc2d085950c12261478e89a0869706b41a589ad101a265485c90d91352183c9ea434b835a436c189c80d132906b61a5831313320cc44e081ad137a011c024802b009600a401680d70aa61ba40fa95a10ec22fbc65b434b938206b44de884d28421d9c4d68ef513410c4e4e081ad137a2134189830f03fa0cac19a898d130a0e7440e881e862706b44de89c1186e268418989ad0b42011c024802b009600a401680d70aa61ba4033806300ca01a4100865b03ae18245c88990862706b44de89c1109a011c024802b009600a401680d70aa61ba40fa942120d624c470d95a084131ffc15a9198835b270402380490056012c014802d01ae154c3748069035a213c1048999066252841b98d4d103d0826015802d008e01240258029035a2b347a7880f2a3106b64e08047009200ac0258029005a035c2a986e900ce01a44d681ad13322144104898d0fa606243b8903f1321082617e8eec835b011c024802b009600a401680d70aa61ba403380630662082410081ad131a0cc402380490056012c014802d01ae154c3748ea9035e26b415a833100c60194a50837304eb0b7416b807b067612e44c242098662011c024802b009600a401680d70aa61ba4033806500d23aa40da87d31a960624a5084090ee60dd43a683cb11d224920d6c1d71321062602380490056012c014802d01ae154c033806306260d2a06bc1ad13321f3c4c6820901ae1fdc015804b005a0124014804703125464033806904ea26f437d8f530fa652843ba83751382359c4ca42758f9e263413a80d6835b1f3c4c680d7035a26f413ac1a119a906b63e7898d0412035c3fa806700d21bec7a98275035a1c0c49881af133a26b42d587d51d3e3dca590c8510a7d1f3e06b8189056e0d92104c0d703fb0cac18f898d056a264206bc02b005a011c024804b005207f4a8b86f527be07f406b81af005600b40238049009600a4a8b86f51d520c7c1988335132226644c290dd00f6025c590854b134107f60fe899d0dfe035c0d78ea9065608220fec02b009600b40248029008e0624a8c81fd0ff614fe40489c083fb14fc0c480d703fa19d46f7879d138200ac025802d009200a402385bf901254620fec1af137a1c0c33a86fb03fa200c4c8831f04e907f603380630da207440fe453f81ae06bc015804b005a0124014804703125464033806908ee) (ReplayFast.packedGroup 6 0x124014804701ae262414289b50e1609d471d95190a7e14d438588530f3a21f495e42858a62266413a83cb135a24944e080d713121a4438981fd00ce019420483a91dea268435f85af0b2a26144d285550042131c15087a51ca60a12492c091132207f447f43cb933202444c881fd0796270447fc3b712890f2e4cc869103fa0f2c82d48f390a64b3444487a313151a464cc89bd0d221b84048899100ce01a43ba83ab076e26544e0884f0fa61dc49804691937a1b844cc8091132207f403380690eea0ea41d583b7132a27043e987d529421dc43b9873b06e6212c4dc8beb0c1208bc6bf93d48a6309d4033806500d214c44ca8691137a1b843e987710ef627041e988431096215c304865f13591a4606b898900ca01a42fe898510b630dc8d289ad2836198a2fec2a911fd14c634885fd17560e84298469190b621444de8439138114c606b89890d2226f438982a917ea14c2348c6e11eaa1dec4098acc8bfb035c4c4806700d220344e08851103e1cec2fe88510e260aa4180893f28a2109a189c1cd280d09d613a83130b7f2b34409899486270c4c13ac0d71312012c0248047005a00a4015827507521dd44cc83cf07a20f4c02989c111e6267434889bd087226d438584770d9e1ea42df469184ea1a441d4877513320f4c4e090db16da26b44d4860f1c6523ce1d4877513320f4c4e083cf07a2014c04888f3100e202c4d4892516da26f2492c06700d21be43ea88090e7631844dc48f38fda012c0248047005a00a401588010aa610e44de880913724934a9a88f28d2324944008690924b09d41d4892512831dd44cc4925808e0124015804b005200b42a9858904ea02441e783d107a6014c4e08807087226f449289ad0c6214b492f89850b62267406188bc924b035c4c482a90b5616bc4ce898511ff0d244cf427584ea23a221cc06700d210e2479c80b129e26a2474c1fd27020e341c48b21189a26e23e7c06700d21b9c85f4389871a1fc41c4881e8eeb07f44a242758122264406b898900ce012c0248047005a00a4034802b03321bc41db89990ece09d44ce85ab0b3216c44d689a5130a20045f28553137a55dc85f4767812226440cc86f1076e266406b898900ce012c0248047005a00a4034802b134216842c785a9135a26944c2880117ca154c4de84398ef61b843e94275812226440cc86f1076e26642c480d71312012c0248047005a00a401584392a2e02e461b89ad137a165437689a5100209d42a946f193821ff4348c9a50b2a163c99e44398e2243e20ccc04b0092011c0168029005606644e08acd0ffa1fec4d285530872249442788948ce3136c8d844398e76019c034843913621d842fec9bd0a671b843ea44398e76019c03486db0faa203c4de87511371066635f809113220edc4cc80b98fe221741c48894812307f406b898900ce012c0248047005a0194014802b0122263405c8999033210e4a50840906e60dd41d4899505760dac29985fd138219c440190db0aa626f437087668ce3035c4c4806300ca0c141868341035917f63ff91af0bf914ce21c80d71312012c0248047005a00a401581eb0aa619c44de86e10a661d9c3ff89c08ce302e44cc8091131a07f4a508375132a436c0cc4533808e0124015804b005200b406b898903d6154c0e8843903321b843b38afd0a6517f61828f2b061910e621c89a50b1e26842fd81988873066421c89850b52135e2fd89a08873201406b898907f70d0433843cb875225120ccc0b901ae26244d68eed0b1216bc2d585a10b2a26144ce89a1134a0d0429e8198835b0284ada40b9857a035c4c4833d017226b41e5858907f610e44d2859d0b1e16644c289a1133a06440108bfd012a06b221cc0d7244e26221fdc3cd07b217f21e5c3cb138202e44d683fb079a0c4a1fdc091131a07f41fd869113790fee06b898900c601948d0898501be022461b89a0879702e44d680d71312250417ec63917210b6e05f9069087239a428591e0817302e44c285af1dd902e64748eec8123035c4c4804b0092011c016802900560ce415a82fd012202e44cc80cb133a0b6ca8b862713420e7486542db80c60bf406b89890672024405c89990196267403482db092a10d415a8d551f1a0d9216dc0d71312024405c89990196267415a86e70de641fa05cc0d713120ce417e809109ae26b40fe82b500ce01940348661294210241b983a925ba2d544d089a518d61f3a048c2fd01ae26240fe806300ca26141fd898505fa0b0417081fd00c6011c032802905b626741e586270ac2037c06e809100e642f405c42db930a0bf415a80d713120ce417081fd00c6012c0248047005a0194014802b09061bc447985530db60b6c4d280df01ba01cc3ba48f3856a035c4c4833903d647543858f4285b70b040fe80d700c60124016806500521b6c06f809100f6224c44c82db118623cc0d7868b089211ac8aa46f18de226b44c282fd03fa035c4c4806300960124023802d00ca00a401580df01ba01fc05091d10aa61b6c3ba89a5117738cc30587cf8c2a2b323bac047009200ac0258029005a035c4c480a123a2154c16082e10ac2201405c8ba7113e228c0e888bb11fe1abc237842d03721a2a37bc1bf1a1d189e0318069088a189a1fdc9b107f60d62378c98505fa0ad406b8989067207f4031806501be01ec16c81fd06e6)) (q (ReplayFast.packedGroup 6 0x2604348833312de189c1f946918026003c00880151a92036c85b897a8c87004c00a85b112e212e41f9447d866a0c7c23e462786861c3c87545538aa625a400980151a9225ec9f086d70dc21b9c374898112e2259c615876110b207343fa8ecf0d4225e44b98435089e1684730461f879626022fcc3b72239154e2a9898327c21b84426898085b70af416d45538aa625bc1e5885b1301154e2a98979079621644c04553864e36c400a80131a9225ec1578975100a154c4b985550bf234344bf45f9802600545f845bf92ce15b637493e08aa7208432a8015002635244bd82c1055e25d40088bf1240625fc4b2867707f6259c07e86e912da1ac46978771046e36721fdc80507f511f64b28b5512d50abe9f0847d12ee005437086db130225ec15787651e9621b42c78979171625ca157d3e10db625ec37489670dce25c423e8977055e14cc4b98ecf039600544368b8b12f114ce2b085328a7f3b3c0e58d7e8a6311f44bb8011002a14c2299c58f1bc914c630f856c89ff2fc44bf44d78b3a3d2a23ec011002a000c4c1847d12f216548ca447d802200542f3828b12e510e600980152ac50fce6a4897a8797004c00a86e127150abe36b93e085431c0c33a880108f21b440ce8b7a84eb1c1c5c98277179d084e75783f3050611f20fec2b503d63d8a0ccc3e71899035e49c8a5c80cf387c506404b8dae1a6455b404980b2016c87b8160808f1c4c87a402d95965502015d2312485001e01280071d66007a014c025000e003c6514025804a035c4c4802b005a011c024804b005209d4a8b80670db60aba048c0030c021f92033c02b005a011c024804b00520244a8c880900ce26f40488365033226643ba83a9004a07f410994a083332704015802d008e0124025802904ea545c01281d110aa2b9c1e9855324ba1dc442186f1033223a2048c1fd004a074404889910542265473785be854307f401281d101222644696802b005a011c024804b005209d4a8b802503a20f2c2a9925d0ee23832034c38d1751019e015802d008e0124025802904ea545c03380690faa1cec39e89b9005600b40238049009600a413a95170d221dc401281a50cfe1cca13ac02500960124023802d005200ac13a89bd05420f2c2a986e1087226e433b8f550ee245c221cc275137a011c024802b009600a401683cb0aa61b8463e80248797009406b81e513110a8601280d713120a84157c1e51369092e23c824a85431cec13a89bd00ce01a429942858dc22d1a13ac27509ae09d42a2828512622662142c02503a202444c881fd18ee2514492899507521d9c47989c084eb26b406b89890e1e3bd41e589a1134a1554150899d0cf2411a0d6c5b508a2425c6e2406383821a82012c531135a17ec0128285133a09d406b898900c6012c0248047005a00a4034802b1342169431389b10e0a30e433a845b09261be429f89bc804b06b44a08285133a00942d889850b4a26849918589008e0124015804b005200b42a98643134a14c44d68191055e18cc5e884ff1b2218bc05e852d00a50abe06b89890692270421c89bd055240b42fc8baa835b0a144ce80250b6226149918589008e0124015804b005200b42a986e70c86269429889ad04ea02444c8806700d206b44de82af1332064487684ff90ae13fa157c09113220ea41db91af138106b61d480d713122f944cc83b7075627044798994804b0a144ce8047009200ac0258029005a154c3738531135a09d40488991055e26f40d686bf138223cc4ca87cf07520eac01289988f9f02444c882750a6226b415789bd0d7e270432189a50c660a144ce86e700d2018c0fe849308b625141758999014200942c38bc528a11afe15789bd0a6226b440690db11b90196463882a804b0a140fe899d00d2018c249845b0c86269429889ad04ea02444c880d7131201945f282a910be261401280df043208740d78343131a425404483731342109c2d986690b9506b602380490056012c014802d0aa60abc4de8643134a14c44d680d71312041c4d4870f2a2e06b4319880b13810abe142899d0dce07f432189a50a6226b413a806700ca3d543e787710ee627044dc8633055e212c43289988c870a144ce85990ac209d406b898900ce018c0258049008e00b401480690056190ca8b86f327fa124c22d8e450e1226f434887d50ee21cf436a867b1371190e142899d0b32158413a80d71312018c0258049008e00b401480690056190c35f84930dce1be44da89bd0cea14fe71d90150a7e546235fc0d71312116c2328c39136914c6142899d054316ac77641ad934a0a144ce827503fa018c03280690de6189c24989a108b6172c2aa85b7035a161a142c0d713120a144da82a1135a0f2c4d2867d17010f2e2ca88ba8543035c4c48285136a1c2c0338069054226f41e587710a62016c02c869113621afc33a87bb0fa21cec3f1c84f188a18f235fc2a1137a0f2c3b8869113620a144da87a7138202444c881fd1e8e23fc4cc46918dda3d52298c2a1137a0f2c06b8989050a26d438582750a6226e433d87ab242914c615089bd079614c44cc877100d23afc3f1453181ae262414289b50e161a44029918d0a611a463d98531924a27021e5c0d713120a144da870b04ea019c0258049008e00b4014806900563d2436695170cf61bb4a8c873d0fa90a86015804b005a) (ReplayFast.packedGroup 6 0x4c007802b0b3216744b88965188e26041f989670df633b21f9c70b00420d04a4e402b85e200547a58554802b0bc421c8965002a0cc4193896712d206fc8dd401588722594015897506a2260c2f3801b12fa200c1788011002a17042b4859912e248b41f9896703d60d043858ad128ad10e601584d712e900ae1a88983087225e4015896506661aca015c01b12fa200c17885b71cd24404015443986a2260c00d897d05e218cc5e8910d23f2030464f805286a30bc40078011002a0d444b3853112ea155423e89790b6610e44b2853312e237442d8807b1a221242299c01b12fa4ba4990443985e216cc31a801b12fa200c21c80bf03e2014c15e830d07be14ca23ec2f10a6215544ba801b12fa11f42d585af12e23ab44b2447d86a2259c198847d0d66259223ec2f10a6215544ba835112ce0cc400d897d0026003c00a83f31d5a19d44b886ff0aa611f22f3c9790b2a0aba2a9c1af19da12444c084350e021a7223ec013001e1bfc0ff43f385e2004c007897b0dea3d640ff8969035e46ea1a8c01b12fa0d448e8896907e625941a08585057614ca1f9c3270d6625e41acc5fb05e10d461a8897105e20d644b283330d6617ec4bc435985e2005405f89750b320abc1f94351803625f40f5870b057a0d441ac847708fa25941a08f43256d11f64ba82f1002a0ccc359859d07e725e46b685e712ed0d6600d897d0e1607ac40186d10cf61a421a8c01b240225f2178c01b12fa003c008897308fa0d444b386bd12ca16a4178896f06661acc4bc88d301b6154c400807b12d217e44b581eb06b247448ea897b01820fcc4b884790c3e471436186310f3e54aa2fcc47d13060bc44b78013002217e2178c66d05e225ea336c9730d7a25941a88967003625f4009801111a60fcc4b89201193225aa178c35112ce25cc00d897d05e2234c19e866c8d7b0d444b3847d130625cc00d897d0026004446986bd24d225bc2fc896a8d7b25cc00d897d06a2259c469856d12e20fcc4bd83490cda0bc21f9c5a5001e00541f942f192d636c41a8896708fa260c009801105e20c5c4b68d5512d10d4623e898306a21bec4c086ff12e225cc00d897d11a63f24348c80912fd13fe35e86d086a325cc469801b12fa0d4418f8335065625ac4b28ef312d10d464b9801b12fa004c00781ff035e13fc4b5835112d23d642a989650d2225bc6768f0713011a4600d897d100241144b6847d101a260a2a9c00f002216a47b5435188fa260c1a88533901a25b21a8c4ff12d6003c00981ff035e006c4be80110a662d541a8896519ee036a299c01b12fa004c00783cd07be0f844b7805319da11ec4c0879f198111f62a9896708fa25ac18f84fe88fb004c2a98967001e14cc4ba869112d211f44b9801b12fa1afc4b886c712f21684378897b0dea07fc0d782b50a9601ec3b28707130233b43a74765803647fc4be474f9fe225ba378c4790ff619d477c87030f62475ca9346bf8a6625d42a989670d2225a423e8973003625f4009800f0b4a1bfc35f81ff12f206bc1e589810a9221a421a903912f511f623e833107b225ba363c633170e437c06091d28d7f1a444b489730b4a15242228fd512f51a462a989670a6625d400d897d065621246d8455392e6154c4b4853312ea006c4be8b7112ca49a44b583171b610f2e37c83ca8c87006c4be86d70e121c2c4c083cb12e1187e23c870b15a62b922a9c53312ea006c4be855308f21c2c569861f12f218cc572461f803625f429989750aa648044b5856d12ca0c8435985bfa81625ba2b6c70b08f216f4749455392e625c42d285530a9114ce29989728aa7006c4be8435088a33d44bd43f38de63b02157c011002a15ac6a886151f5a260a00dc553055e25d400d89830c3e15b44b283f30b7e36c433385d581d248c22dfc2af12ea16fc4b3831f065625ac8b389688b7f0abc4ba85530b7e25ac18b89690196189cab893e08b7f02fc2ea866687e715b44b2801b1306000c4bb82af12ea25bc1f9831d064e25ac4b48b5507c6204c4b643f38ada259400d8983002600543218d4912f613fc4b585bf055e25d41a08123228a0fca27fc01309fd190e4b7856d12ca187c15789750036260c3fe8553002600448f788f312d625b41d5911c8adb187c00d89830aa6190c2b6896f0d661a444bc46b3801e00442d78e6a8d230abc4ba801b1306187c8a4801b1306187c15789750ffa0ea4348896b07d60fa49188b5100a51a462a9801b1306187c321801300220bba2b6c5530036260c30f8643002600442b6869107520f64177896a8d230abc4ba8013002a1acc6e0456d8aa6006c4c1861f0c86004c008856d12ce1a446d546b38ee21aca348c01b13060f644bc85af0aa6187c321800f00220cf4154842902da0372321c0cd06420cb4199833512d625a44b789671dba1b1a30fc9810dc24f822eac06f24610f2e24185ab1c69006e30f83cb12d6006c4b283210ba9006e1e5896b002600542ea8317063a0c7c4b4896f12ce032c313801a8bab004c1e5896b09ff004417644398c62399a1f9c43912e10f2e157897507960fec2df43cb8b7e2594009801507e625a46a483cb12f616242d885a912e225cc38885d509fd0f2e1968013001e004400a8d4912f60f2c5f880db130225fc044870f0cee1d3c4b9925b12e23c4c3738d1a87e7190c00980150796)))) (q (q (q (ReplayFast.packedGroup 6 0x6ce32a833115260a541fc86f512aa1c7c39e8943199a1f546698a8f03661dc471e877901ca1fec56e884280930adc16c82d7033e3c040248133023d2c963c085f896431dc47f64b03853a190483a4b0180ba01640734aff8bae122a57dc5ef172a076a57ccbab24f12bbe0b48c8495cf11447d24ae58b7e248c3a64ae18e7a294256ec3a904d1231e0bd8175118d099e13388808a7f1c44302853e835b1c440d6853f97a614fa568c6451b9d2b360df92f695830ad496e49c1868e49124ded1c3150d13d627a8d7e90eb1afc43a49b980a2236c14c49b590061b32350c69f1e461a824d8c4071eb926b640f8603175526a620489a584861d8a4d0c17510e1267e50590f3147126764018b249333284c18b8a2a932f1d0c4954995954e497455649918efe53324c6cfe5235e1ebc3d692a8931708dc5774989838e3e1a180c3011765261642883d30711260e2e686a893032a3c4bfcc5d14bd25f63018d7f17563972352c62f0b390906203859c804b1a946e5868a801f003c0128240814b0094052497b804a389201dc025007525e6012800f25611a36012868c92ef003c0128c6483bf00940ef4975804a003c7d54973801e00949824971801e00948e5459f804a003c2cf496f804a003c787496d804a003c871496b801e009461a44a3804a128a4b4c0251581259e007901c91cb00944724965801e0094a594945801e40420d8c025001e06c222fc00f004a117a4a0c02518e524fe012800f21cd24e600780251e65171e00780250b8d24ae0128c7e924b00948ec48ff804a24aa10bc00f004a085a474c00f278918a600780250c510426012800f02110b4e012800f05a509a6007826891a7009400795c281db003c01280ec8b1b003c2c648c7801e009493e48bb804a499a36cc0250db12246007802529b5220e0128af8800b003c0024881804a2c0243fc0251ce121f600780251e6d21ce00780251d3921c60078025216521ae012800f25c9219600780251d111f9e012800f27dd1f46012800f22311f3e007802528951dd6012800f11211b7e00780250dbd1d9e012800f24b11d96012800f1b411d8e01290008e9f003c01287628e5b003c012872c8de3009400793108d8f0094007908083f3003c0fc46bf804a003c7c94183804a060a2e6c0250b991af60128f888d67003c0128ea28aef003c2bb4697801e009475b4691801e3c6a336c00f004a389a329c00f004a3b62321c00f193918d6007886a8c5f003c57d45f9801e009456e45ef801e00946ab4407804a003c20345e7801e009443945d9801e00944404051801e009402845c1804a21c22dfc025110500de01280368b67009443f45b1804a2c0a2cec02518d1154e00780251b6514de0128b4c8a6700945704531949e2d4c52544d78a1e194a1c3c3871c150aae3f391e9055512ae1c98f9d0e4512469948aac8137026c5534439838e2d0a209ca371eca28d2119c003073a214498941a38e1619ec86b4173900236bc6e340ef8cfa347a065c3430625006e00d80ca80272154897801281c719f45ab40cb81960e741a282b90465032e1ce8173249210e415c80e3073a05cc2de80cb068a19ac16b80ef01c2068c23a8193033a3844280850f095a1a5c8ef87168347038c1a2866b01c20e7416b81850316032c0b9924908fa16f4327857f0e46116c23c8413038e067c71490f30bb1038e07180cb068a205c00a40e3819605cc924847d073a0d1415c866b05ae024c303804309c2139426d80e30922068c999915e89230e7406583450cfa11e4400819d033e1b5439b8fef2a561082071c5bd08ea067425584ad01c6064c28781c70e2e068c8464015873a3ebc00a8cb888fb0e741a2847c82e7032c1a2817300060cd41ce801b08fb214421c8723103e062c00a43cb83a607644fb439995b62a2a0b9c3cb02e617bc1cc82ae88a704a46ae417380360f2c0b980cd07f22db44a7823b08a62ad44068f8b129628dc51a86150a9619740948f171485114e0e18f8682e72ad41a28aff02e510e642d839b0e4510ae06389008797006c19a83ca87e7202454843cb868a2ad40bc82b70cd601ec57f83598a9637a20bcce1902f10d464098a44866b0d1404b817285e327bc37d8a868037217400d42af85724a1a00dc39d01960d140c8801a84670b5c0e1894e8037508440f8015885609647d740138c5e014a007c01512de0bc400d897d001e0d640098edf0466260442d84530e0214dc1538d7e84670d644bc801b12fa003c17880131dbe0f2c4b8402b8df232d2009c00f05e200463b68d7e801f00544b7800f12f20bc42f589771e62203c4bf400f802a25bc178800f0022259c19a832b063e25944b491cf12d5004600d897d0c8600444b28013005625a418b896b24d208ca015c0150b7d004600d897d06420cb44b581fd12d1003e4bd801112d2003c6d84013803625f42ca802a801f0bc400d897d001e16bc2ca85ab12ca25d42aa8ead12e1003e009800f055e259c37a8f56855f00544b782f1003625f461b8981079625c49008233855e25d2008c00f00220d444b285af23b600544b78013002208ca1a8c01512de0bc40098011012e08ce86e8daa805725d42d5856d12e1005600a896b063a36c200ac2f1002a1fdc0158331064e0ccc4b3896904662592015c01b12fa0bc400a81f10aaa1fcc1a8898307f2) (ReplayFast.packedGroup 6 0x2a3a63ec4d30a9131d630f8a5e98e702cc1758c6982a6337a5decbbd10292c7615f8b1c80ab1c0c33a8c7100aa0f9c634836498e31fecaae4c698ff61e9caae420b884a082c2134c6588a254746bf4c6183821c146504c4780a248fa622cc150c7131064078a2a987f310434a4c399026286261ac6af25c22bea615c6910cc130662198690960719ec3fd8b0297e30ad477146678ffe412c3334bef8e0219025a8d3a125390d7e1f383e500a61e8c3a88bd116a2141c1af873497a31d443f6873306bf0d7c40f4bc5a22a0c32444c7fd225e2224029923129ad2ece3b088431cb21c3c15544ab800604e61c982b70e4604e42554131a79604c25d3c3b5093210125cac7c512e6052e201814b08152e4e2d89472822b0c741649025163604542d980731e212e2e1fd89da96f71ebc9184b778c16368a5b6c813147d2d7686d83648a2b00d428a8e7d0e8e147c3ea86590cc609ac308817d052e014446d4b57a2c63ae25a9c3491b292d3690d8bae96771b6c6a98eba965b284c04489dc965701cc1754ae380a618c45964187830e02ec0804ad7a066284a55fc7a721ca3822093c075024e043a189c31319ea113c8da45479dae151c191498b83c6262a4dec5e7122525a629180371225237e69a84dc900f000c33d87a70d9a1b2c23b81a509b90cbe1f18e0c8033006419747d99ece10923b3c2b922211afe32b840a8d4b26f454e4135826a41ba346c871081514ee041808b0d4903ae1ee80ea89eb35943e18c4289c3295c18e8a2c89030d14ab5444d9c620adc2f88d7f045e0f248208411161a19aa1cccdc928d10e0e4ea8a39065a31d212cc26f029e25aa0ded57d02f1069e718881702ad065e30286031afe17c48d88ae311e9055e3018d7f0be208b498b4095812a16540ab818980060e620abc0950b2a3e2c77040959b762ad455f85890aaa02540ab8d8b0572025c2af8451089a2a042aa80970abe10d47d082dd257e06bc61f89ee82af288418b818902ae27bc54086f512d1055e0d38a21062e0624540848107062a1c3768435004203340de819715061a2c12c81af03a235fc0ab83492139120603d81bc87071c4c21a8a21062e062454080cd032e2a0c36d868b035e06f412c81d12b5a0a946bf4259862e1b6c357925d05d20bb444584f9029e086e79288a10bdd065e6bf870b004207945a3834902af292c51081572152028493094f720260ea410d4157949600fc0b6819702b6055c641821ba76a28da0dec44d086a288418b8189150212040de8a8307062a1c3768bd70c0a0b2454280450cf61a2c0d781e50042086cad6834904b2292c1ba8a3725c637221c1ca21037a2a0c18b8189090200842268605008a0a947a881e50cfa1f620dec3170312120422681bd100e181402241bd862e062454086db0d461204010844d086a15544a98a872aa6016c27582c91a42465c8c281af0e761d1c2f88a7d0c0a15746bf922f037a028434685b10b820bac35f88df0ece0e0a240c43515021c4c38592af150e2a0c5eb8a85230a1cec6bf867f1b920df67178a36837b0e041be8a4b146e13d457c41a794420c5c0c48a810aaa157c03d81bd034e12049578a7d0cfe468a240c0211eee018433e8480834f288418b8189150215542af807b037a00846e281a7096a018427080450a76201e1528021062e0b241b982cb035e52b410c8a4b03a245ec5448769196d06f66b989ee834f15542af807b14420c5c0c48a8105920b2c0da89ef255e29f46bf81a70ebe468a0d3d2af0e1600841b981bd103e0afc51b81a706ea292a2ebc15702be040227ac22f234506f653e83730ff2201c40f8b2b10a2292c1ba8a371776468a0c4c55508a2157c6e2807b0cf22f4c59d4095956a15546dd8abf0b12025456b8d8b031206f438686791fa106f64f78a81036a1bd419585d6831302544f781bd14962ad42aa8589169a157c0c484f515012d3604a89ef157e2ad46dd855515ae362c178843508a234545404ad78b123e4415c809721964bb42af81430386113402241bd956a15546dd8abf0b1206f46c582af012e4b1c8da41bd837a2a0404a82f1156a16244f7832b12d306d42ebcdd50aaa358a0decab5157e114427a4189866236ec55a807b012e35cc6c54095957e36ec2c4834100422d3455f89690e2602542eb8ab51b7616240de8021068206246bf41bd8042065c56b906f0c0635fc1a081e3037a0854a088b8304b24c5c47a836492d3025455a8dbb157e16245a98968812b36ec55f8ab50b12025409e81de92d300841a0896900a6079c5a38045089a138425a4b539b762afc01083410b122d36a2f81e31e7d25a6010834112d201140f18b478436095410e4969889a149c25a45d78be22ad21cdce110ede039c0ae810083bf0d045fe414d94fa2a541db83310caa21645498295081205345978a8f1002077c3c187810ee9077e1988295076e3f9c37d8cd31f2a0bac6a984d109de077a024c33b009106ce0d98a4d068a0e7400a839b03221c8a0d9ca9313e22a3453781b315162d1c54a85d70eef2a2c37a8955103e35ec5d7873b152209741298cd31a9631c4654877720821dc42918a391712243c4b4893b14452d1e4f88331052a2a345a3912b08062a441b98d7a836727c454681b3018e2a425a3c3f905820ea44ab90650762267c15a833b072645ba56ec9731f29)) (q (ReplayFast.packedGroup 6 0x1bec2f686e113e22674547452d812229341878331064e27c450583930cb60b5a074c7c1152a25544048d0715222a3c849867b03a207ac39889f10e762ba43ab8d4b246e049454691790d0e3dc426787628173143c8f187710c1202e40748a950c6618e441c87a50f661ebc5478a9115261b840488a4d14fa255426b8a8d0e7a2f546c68a5f13e214b451c808f14462f5c75f925d0d5210d4289845b11fe17ec69c452d8e7a36344f886e112aa01d45058b8f14461aa475f84ed08d61f4226bc091149a3f546cb82a7941601d451c40e99c3202e46138900817320cc42c8a95120205e428787710c1202445268b1f144602e4074805302c6366205cc80510064c7c26b409181220a9c8f2885d0172169c04882a70a1e14b437287bb184e05e2296c6690b4e0a9c048925104f214b421346698cd20a9a3f5ca930df61be437085ed13e2297c54786751701169e153809110ae20fc31c82790f5e2a442d38669084d1f964088a388b4f0e3461442a7854e2a5404880b90b4e215c2e390fd06ca2614a8d45c79e9e51d22d3c2a711550e7e9f2928e854f2174153889526310a9e3008ae907e502e68bb80b914be351c4f8853510be17ec5d78a6f073e0a9c3f586d70e0e2a3c2e38a0b01221dc45b88cfb13aa4a6c51140b98b8e282c4988a8d0de602e44f881b50bf62da453740b992622a342e38a0b0bf61f9453785a713a90246048885d1e9e233c05c8e0122bd233e7a7836491870e3498c48b7a6322a523f2c85d0bf618045d785ff073e1f92048c85d01222a542968d7b120114b61c68178879f0f3c5ec409187b20f741ed8a2300a63d3c2f08a91151e14b4549929113e2215c8ae8a7d07b2288c1d485c7141617ec5d785ff130e0e7c04889d48a5b14b45a648ab8bc22a5240eca7d1446221c4ea47cf8dfe1ba437a8a5f151e319454643138f820c4c2f645e18ff6215c6fc92bb0bc23802189c6fb0df227c452f83430625171e7a7885d0b8e2dbc5d7862784a641041b245c790ba2dbc12e8bb8883f29bc5b48a5e832b189c4f84159866e0ad48f08421032a05640ce830287071ffc6e1435d8ec232dc27291b0855f02c42e642ab876a17e2132c6e1173108862d085af14de0abc4ea4147989a2a4209ac36902230dc41cb906e81d30aec13e828116c20da409a830c811f213c3ff926f2602299442287b30c7101d61aa83f900ea419454a83ab14461ffc1d683af075231ec0d7832706ea03a43e0895506ca26fc5458111011e102c647829513e2051c54682210c1208fc13242219c12088454742659e5e30aa11fca8b012a16bc1fd89d4844327c451187ff12aa212c13291c90ee2014c35581d115f6076c79f8f1511860e0c472414795163ae43888a5f0b56353a088c6d71d7217b2047c07507fe0c9c1ba82c902520d541fc9065152a0eac51187ff06ca26fc54583ad075e0ea463d81af01d225540888a5f011e27c46b884a71d723bc4348870308a21f4c5478a6f0efa1f3a047c35507f201d48328a950756288c3ff8365137e2a2c0be89d502da0c9c1ba82c900f60d040ef83fb18a6162453e80a1011e159a088c5210fa61dc420f407598f606bc1938375059203a41aa9025080a100c72389f1051a20441b2823f151a19dc75c87571de21b5c3828711151e297c03a822106b901d6094814700ea044445688a90bb225cc5cb423f82da04a41ba89550dda0aac11f835d028e01d408888ab115a229c31a85c111ca10f434342ab8dda01ec193895511a2233c46585bf11ca1a1c223843d088629bc31a8a5f00e601f456789d51446170c0ef41f78ada2752074c35502f22a4c1aa81f70c1203a45458633055629f20fbca9306ea0d54193881d116e288c1d582ab174e31ec1648c77159e4094201903b03ee01cc06785c6916f0d541fc8c98903b0d541fc8c831932288a32bc7d30f9a092426885b0811f15843048a3906ea0c9c54580951c2a3a3c30982ab1526023c1d483ab14461ffc4258771103a102c0be865713aa3f647ca86e10bda27c445b8a8e903b28e41d58a23075a0c9c1ba8a8b059201ec1558a931d1e158404a83f9052a0a4c1ff89f1103a0494a51838314de198c1a0852114be00842e18fb0903b2a4c4aa86910cc5023e1938375059231ec80d902508063ac4146805111a2023c03a835d102208fa047c40711262554359808e855728e41ba832707f21f04155860902f2326435a881d14462a3c54583ab174e0b449818613204a26e4201481d947221646b58c9c855728e4074880d15162a5442c8d6b06c903a651c881d055620340748a94903b158440e48d98ada2a3a40eca3906ea0c9c3e08c7b059220347488a9501d2288c1d58c77159e40942018eb103ee40ec03985c7816e0a6446c88a2855719541ba82c114460eac18e83f912aa29f404a8e8f18f60b2463b8403035e3b4c0e881f720760a1c4f885c71bba25fa074c84d0ffe03a4421879706c903a6426906b151603a41fc8c99246229f43ff921f107e140464f8a0b246643c415a8a6f17662a3468c89d5067620743f082ab0e262bcc96f4c9f87f2487c1d4884d14720c9c1ba8403050e2d443a88c9d90222a4264cc7ff209e4a7490f4bc587c62f141f187ff0caa1e8c8274bc58ffe41ca3d1c3e30ffe0aec3d18fb50ede058c5e24c8587c61ffc304904e98ff1bd436d89f11c82) (ReplayFast.packedGroup 6 0xedc17580b913e2053454780e905a2341c2dc815114be4a843ba414d8b4e03542a280b30c3e297c8779247151902e606a8091149a01245058a95076e06cc6528a8f07e619ec400917b03a236bc03a8a390ac21f04613814d163e1dc411b830a8093024452682a713e20cc40248a230dca02e454781f3152a255c59741f383e61b9205cc0b907e62a540f9c5a70122293415389f1036619541c9884f1faa1ddc54640b981aa20040248a23054e27c42b080b30122293433d8393131a309c54a814d163e08dc626877111bd012604880d5017205e41c9804907ee2a346648793151e18045d7866f039e07cc8014793817203540bc8393152a135c1f943f7854e27c405c817907262a540488a4d036603543e083f7151e135c5488e3d23cd135e40282b50cf607c411b8daf21ed0fde15389f1017205e41c98a95056a024452681b301aa1dec6c6873b0e7a0fdc54890f71dfa30b205cc091149a0a9c4f881b3016649bc7ea80b915222a34a5f8a8e854f03542d3854509ae073415382b506720fec68742a783660a9c54784d71faa2a5404880e90cde10aa26bca8d09ae1b9651c880d152a213c063905289af0a9c54781f5058204240488a4d0366169c2a282b70726196c817904126ce0b5c03d8a23157a0d1c03c89d528b216a41cc8be307522cec1fb86891e2a1e4c2fc43f783661cf4548839f845e2eba0f9c10901aa06cc05987ed0fe619dc0f9857c873305c405380d8854f169c06a80b30c3e297c15390ef15190a9e0e687051faa3ae48af410981aa06cc05986fb0dc21be44f88c75151d03560848a0b01aa0e6454640d581aa169c0d986ed0e8e329a06ac6e50b4e29f42c78091149a06cc3e0839f0bda2a3408482a70caa25547f08baf25be3fa411d843f0b6216cc459889707ee27c414a8409223601fc06a874f04050fde2d38a7d1fd201ec0848a0b175e0e8c2ff8091149a135c0e4936707ee288c6e68acf14711b962d38a7d012229340848a0b06620ccc4f889d509af2ebc7f483a300f627021cfc10914160e667ea8a950b4e29f44048a91175e4b7c21a8e8083bf2eec5d7410982122a342ff839882130e7c0848a230122293419385a7054e06cc53e858f1fc201d42a289550866167496f8fe919c61bc4222807b25d60b1c6668a5f007622342e289f11fd60d040ef802101fe05b4050840919be1894438439f8b4e29f42c784c90732388454643998122293403a8a392362364c4278a9510122a443ab86770c020e7a084c091149a0c9c2d382a7036629f42c78fe100ea28e432a94f71912261c86180b1204a1b942648fe323620e64a0988b111661eec6c9884f152a3fac4048109080e2a444f8828d0f062d5c36b87d28733024452681b300ea28e437285a714fa0c9c153902529ee02c4644858f1fc21024a6e829513e2135c54a8feb101217e454887bb0eae19dc1cc8bae8f771f044aa8a8d0bda1d1c4b744d78b4e024452681b314fa0c9c2c786e5054e53dc0588fe10f82213c26b8a8d0bda1d1c3f346e58b4e024452681b314fa0c9c153902529ee02c44c38c890b1e3f843e080b30caa25542d888b31fd20604204840529ba21c41628feb1d9a2a5442784d70bda17a44c1829d151d18c659889d487cb053c63442a781220a9c1d4884f152a255c83282bb07ca2eba099c133205d0a9e0488a4d0c622ebc1ca83a3054d18c61d480b3175e18c440f8d7b108a094c54887f106d230a2318c3a901222a544ab906505760f961e4915e84eb03042c341f388b63762067d4f706e646c420282c9174e13240678129172506ce0488a4d1526436c51c8075036503a65268a23063a1b844ab877b163e1aa417582650ac629f205cc803109e2ffc91040b381660f9454a40b381d229f40f98a5f0b3202e442980b30c122f3c4c041f38c62288c0488a4d063a02e442986390a6a2f0413a89f1151e075c63b81f28c6302e442986e4817318c41f28a950c7202e442791bd15291b9631c80b9237918c65118091149a0f9454a8639152603a453e80b30c12255442784d7182a17b454786310bf629bc7b28b8508d623fc3e88afd1472309c54846318b1e169e2fd8a6e87eb0cec5f19459205d0f964048a91101a28e405c80b31c19044615d811121ed06cea108a0a81d303a40488a4d0366282c03a81f3a1b628e20d9c0e910b218cc2158a9481d318cc54a9319152618cc54a9251016603a45118805057606cc1868135046a0fca0d9c1d103e62a3c3bd8bdc81d318cc54a8091149a0edc31892510172182458f830b046a38f2059c0b90c12024452683a901d2017413d80b303662a541fa8a2306172c7c6838e3d151e19ec26e41b3812229340598a9301d209fc30489550c6620dc1f483e514fa288c51c81b313e2135c546830b14be166479685a7151e159422d866980e20d922d3c6dd0efa1f42185c091149a28e403a8a0b14fa2d8c4ea93f115fe0d920d9c091149a01d450581f509ae2d8c4ea85fb036502ce07483a9061620dc1f48a230166297c29a8bc104ea14b64f89303151d02ce074830b0c6629f41f28a3907d2288c0488a4d063a098c30489550b322b3c05980b11e5a18d480485ee861703a40488a9507ea436c18543f587be4c62074c1690752024431c89ab1aee0fd4283850b01d2436c54940e9857602445268355017218243e0852d01d2))) (q (q (ReplayFast.packedGroup 6 0x26ec94941bd985206f454842ad82f221446148a91052f1d5c5c68bab09b6139462c42338c56176448c422190a21d5c5c68bab09b6113c62c41f3a6aa0a5a0d9c85112f906563be886481972a3433b8c0e802b06541a58015033a06ca00ac19501960cdc0f98a95002a2a440df8a9300922a2c1ce822114fa38540fe8a8f1006159c0508be102f107f63bd8d070ace0ea40508da8832b005454881f3032a113445b419587f20054548839d00922a2c11081bf152607cc51181950cf61a8c54a82c114de07f440082330a9601ec7f8819d033e20346d7899f079e28e2119c2b7263107f65378049151629f470a8fe9097a336469384531b45065651181f3152a005454881bf15262a3c0ca877b03fa33ec4f841fd83fa01ec00a8a9103e62a540248a8b073a088470c844d06b107f61a181f3152a0e7416c82b71c3107ce00a8a91026b214406340cb832a0c4c54986d703fa27c437a8b45151900561ce801500921c7c06585e9101206bc54a88510466207c3138d7e8197012438f81f2802b00545118809152a0d2c86e8851242500560658135147220341ce804914fa2a544289205168a207c60b86070eda050409e9257002a0ab423e830f075218c209accc910a204d2153c2d9250229ba009c7fd10aa004c91887a521a1004e42a87fd21aa004a065c0490e3e032c0f9c1f306c9082642d839d060107ce42d8c370271032e404804915162a4c104839d03e61c7c54a87fd2462214440f884510821cec1ee877100a62ffc547802b2522297c4f88ad1019608ca104c80900b2012454a87fd07b621441048279108508261ce8851262907ce38f8a23100a0e441b24195951e06543708a92832b2a3c36d86e9032a2a320dfc39d175106ce402833705aa082445b415f846e3bf20a6c06d19ce08d4918413590122a52084c0e915221f943fb819681d337d4084957d149a03a433f8135141601d451c8d0110622cfa09ac0c710621932084c179167e01240a681a710c103a608480e9026a2a4c0a6c75102ad04d654a87c11c3238346268d99263e4582084d57d149a042409a822d1afd042618781090662288c1c189f0826b057c50581b31472053454680e9151e012433f82b90d2a025453e81352afa29340df8df50c9906fe36d8b85109a2a4c0248a8b12aa20b43ff8733162a288c39d8125075612f43e89185167610f43b241b3846e43ca0afc0e9151e04d44268a932afa2934410814d151a1b6c33f871f00ea0c9c51c82bf1c1a313434a877121fa0dcc3548a7d028a525c23685d9102904d659f886f147204d4505414d8eae055a09ac0752afa2932074c0e91bea1e9c33f8b23252e06a476a857281d3012454a867f01d20254400853d037d03a607483a900922a5433f8135029a288c0af81b314fa20040dfcd01263106ce0248a8b0cfe2a5407483a9101a185451c882b046e2cfc3b888170e65057e3f785551e3e1594415845b18a1053694c85551e3e1594415845b0ee2330209ac049061e04245118803057a07c494c83090aaa3c7c66e4109863a0c8418f8317149a27544f88a0b073a06fc24040e9952a012498c82bf1c1a08dc59f87951fe6218205cc049151616ac04a87d714bd02463fd809100be02e452683d910a241d4548804910a20f64333816311d630a205cc09100921fec02f8b01017207c40748a3905760c340b38fa7237e3302074c1f10172012404887fb00be025453e860900ea282c15a8d1c81ab21345e740b98122487c41f908481670f644288bcd02ce199a048c0b903d627c4048833101a9024605c81eb13e207440488a390ff62e4435a8a4d152601d437d829514160ad4059884b03f60ea417a81af162e48da05cc0b90d6a2a4a05cc0b901ab2e4452640b9812228e43fd807514160ad405c830f06620ccc18489f113aa02fc0df80ef2376150a05cc091147201d450587c10ff602cc425921f017219ec14e80710d9a11dc2828b270e721d5c40c819f26ce1c7205cc0911472012403a8a0b056a1fec059884b075202e44ea9193067629f404a83090142325c66040b980922a2c03a8a0b0f8205f47fa840513e20dcc4ce9367035e17a2059c049151601d450587fb12aa1dc43d887b3243e014c8ea872b13e227547ca8ff512ce393a048c7fb00922a2c4aa954305760f8c11e8ce70f621e740298a93028a475c53e809503e20bec186830f0142057c05d8c0313aa0dcc20a8a4d02fa0e4c8d88a0b0992421c0bb868c809302445268049141601d451c80b9016603a406a884f235e2ffc95540e9812229340d98049141601d451c80b901aa1f0405980e9144604244ea85bb0ffa26348d78fe528ea0ea45ac93db29ed04260248a0b012229340d98075147202e406a87fd0b4e02cc0668c4b06e626344278a911b2642b454685b9217503a605c8091149a06cc0248a0b00ea28e43e083e3011d02e605c8109151d02e607480b91446169c0248a0b01aa02cc5c380bf0299042606a80e9152a02e45118109012229340d985a70092282c03a8a3901661dec09a814d96e2275209ac5b90576201405f88bd0afe47cc22d8c33061903a652f8091149a06cc0248a0b00ea28e405c8a23057603544028a950b4e1f044048a9121de2a343ab8ba3046e3c8477e8bf323e604d418640b9952a04240488a4d03660124505832701aa15843e0865505c2) (ReplayFast.packedGroup 6 0x8ca23dc84d095511de15b87ff06760f8c5b58c0320de0c1a20fc9390a910c160248a8b0b42388400a8a4d12aa024419d8a8f060a29f48c98b5503a20ea490f925d080a100c6a984eb02ea05ec1358240860b024454787ff00922a2c2d08e21002a29344aa8b850836107c1d48307060a02840e88cdf1642497220fc4031aa63f842ce8407207609ac92e441b82ea0f94202401d996240d400e84010405105604887ff24660e4c0368c03033e40bc86381991e890fde00a8a4d00922a2c03d809713aa16bc82a43f3ab1e11220aac67502a90f4633a835f8ff61ad45f780d4866f2fac1178d7e82cf168479787e681cf1e5c4268751196e0d7c42191b1072e1fb426d8df081971f3c36d80cb13e102e640086ca802b059c54780b901ce29f41c88a95002a0cdc4068a39071a0afc20d433782ce2a3c05c80e714fa0e4440083f300922a2c327847b0a1e013c7528477152500560b38a8f0172039c53e8391002a282c0248a8d066e2a4c42d83d10c9e1e7c1fb89f10dea06d47b8873b183630dc20f43f785521c2466b43d190b6059c54780b901ce29f41c88a9507a20aa44618e8487a3059c54780b901ce29f41c88015141601244f880fd1ee236b451c4337951a059c54780b901ce29f41c88a95002a282c024833713e24c647af8a9107a2193c28785071a510f460b38a8f002a282c546833713e23d7c54880b901ce29f41c88a9526320e341e88c4c866f039c53e8167151e02e41c88a95002a282c4048a9107ee288c18b8179071a0cda1c8d0d32461039e05c83f302ce2a3c02485610c9221443fd80e707522f3c421907515261dc47da8a9107221054546873d090217b43e6448193e2059c5478091050e03ac40e4415817201242b0864902ce2a3c3fd885101ce0ea44218fb5028a2f3c549801514162a2c0488a2307e60fe40d984148723012405c85610c9221440b38a8f01ce0ea483a8a910ff6210c3b88bcf152600545058a8b0122288c1f983f912aa1bec1488f5f151a06cc5378fb308f9039e00a8a0b0092059c54780b90ac219240488a23062e0ba40e8839107a60f74073850b0cd10e461c88015141601245458167151e02e42b086490122288c4c387fb10a20fcc1fc8955179e210c83a8a930ee22a4437d82911ebe2a340d98a6f08fb528c78b439182ce2a3c02480b90ac2192404880151416288c58d895b0ff621441f989f106920e4442190751f6a06143258453871a0d921c8c167151e01242b086490122288c00a8a0b15160c5c17481d107ba4794073850b24121b3c52f870919d62a4a05cc167151e02e41b18a9510122a4470c82cf871a0b3a0a3c1b5128102e60a38a7d02ce2a3c1b18a9507e600545058a23062e203451c80b9186e216c1c88a6f07520f447b282e90f3e116c48081d117a230c205cc0151416059c54780b907e60d8c54a814714fa012454589551526114c23e8a8d0bda0c5c1e184bd2112197428c840709021a44472875a890304ac09482c888fb0fcc0b38a8f00922a2c63284779a4e297a229c3f3002a282c0b38a8f0172051c53e8049151612f41fc841594de3ecca518d271ab90f2e348897b0cc10e460b38a8f06c62a54024880d147230dc1c8414782ce2a3c1b18a95028e288c4068a390796457a0a3c04902ce2a3c00a8363152a105407e8a39079a0e340a3441582ce2a3c83e8e1887e7059c547860906c60fcc8af436390a2434c3fd836287e718240b38a8f00920fcc70a885105390fce3048167151e200420a8a9507e64c6220ac851195902e60248a8b0b4202e453743f7900219ec0f58daf23c20af488943f380922a2c70b838d07960b3c51143cb871a059c547801514160c5c19bc33718990ab6400867b05590cde400867b07520f3c156cc491b5d059e00a8a0b00922a2c0b382ad14de168419b856107960ea41e983cd079e2a5451184eb062e202458d82e9152207641f9861b0bde22845858b71016d0fce1d4838d1752341a1e5c33702ce0e341e587fd152a051e404814687970cdc02482ad02ce0f2c8af838d10a2210ca8d923104fa42ac39143cb82ce0ef61c68c4c8723216c1c686c90e450cde0248167066e0e0c54a838d17520fca1c1c85b071a0f4c4c2904f10863ed474287db176d0cde0b386a300920cdc5488809152a21441e989851f82546a19bc0491526059c19b8359152a38546834359871a21441e989852a36210c3948fb4866f0ab45378a7d00922a2c16686e10b42059c1c68355002a282c1fc895507ca154c19b8a9510a22e3454686ab0db209bc2fc433794fa0ab4537804915161b841fc83e502ce0d542a994d9059a25546db86ab04de14dc4b542ad81d20ab2189c609104e172c2bf880501422c6c51142ad82ce457c0dec38d10a20f4c40f8d7f04a62bb20b3c04915160ab454686db02ce06f453781a7152230dc5498521169106f61568a8d02ce111402481bd15150c2e29d854c837b16ac2a44167855a2a3436d8015141601245458955037a29bc2d0830b14fa386454a885106261b645c2832114460f645c887ff0cce210c0a281670ee217e435581d503a241ec4f8432180f203b2189c015141628e41568a8d00922a2c0de8a6f0616386454a885114fa30a45488a5f0d460fe44aa8a9315be1d443cb831701da011c1de83cb05d10c2e6148a9102f22144180c7fd1386)) (q (ReplayFast.packedGroup 6 0x1b40268a0b002a293403a8a39064e048c54986e101f1048e678835d0e1e0dcc58940f995220154547804d14160054526804915162554695877304da03e453781230e7e147c14241238b423f6c8be859d0c5e03ee216854881f31dcc69580491516005452689550a7e297c2d5852108c6231c3314097809a282c00a8a4d00922a2c03a8a3912aa00fc1cb8cb7152635fc3708d2b0ee629bc13685a10a92152c2168f350a7501b60268a0b002a29340248a8b00ea255439d8bd30ec2049454986e11a561dcc30f828515fa09b428f859d119624147cc84310e4901565488015149a0134505807514720f440488a93144601b44f880f90ed62f4c8d880970df2297c02a8c710f621ecc60989aa812f03e45e98125002a29340248a8b009a282c39d8a9107a22a4c0488a2300da27c43828675064e255404b8829052607943fd86d10d9a2d7c3b881450d221f2a07cca9107a22a4c0488a2300da27c4382867511f9025e54883d115260244511806d13e21c1433a80970e7623f204bca9107a22a4c0488a2300da27c43fd87cd0ee25572036c04d14160054526832700922a2c4aa84a70df60a54643806d0e421de46a592190d2101b600a8a4d0df601245458cd324461cec52f8c650c7a330c537404d82de05e407c89f100da288c0e4876700da288c07c89f1002a293409c8a93052a0cc437d816f009a40bc0d781fb03ae2a3c0bc8a8d033e17a4344867b0f4e366a026c17901f227c40368a2303920054526813915260a54198882102de28e41b2804d18ee2b3c1d584ab126a0744050840913aa2a3c0b687fb0cf61e9c0388db90d9a009e01380fa80db03e44f881391526025c0bc816f00da2a341828a3906ca12ac33b812313a90c161c98766827305e404b8049109a031c09c836480db0c144ea8015149a012454580f913e205e40b784ab1c9e28e41b9902f033e01b2182c0f913e205e40488a8f0dd20ad400a8a4d012e29bc198816f06764bb416c81af06e60c1434440f981f205bc56640f980922a2c04b8a6f0b42288c20a80f90a9110560bc816f0092025c1608015149a0ea41d583b3076a267c51c8393205e06bc0e684150bd2213409c44159472208438f8199046a223c4d584eb0bf103e604b8a6f002a29340248a8b14460c740bc816f0b42255417580a1082a0dcc1c98fa1174e10142018365185213240b6817d02f6031c4ea884d068e314c07c8a9314be005c1498871088a148437c849315ca531220ac2b9012e29bc0bc88211446105451c804d151a0d94063884d15260054526804915160c74175816f12aa0b7495f81af13aa14e40be80a3080a0de449c4415812e29bc00a8a4d00922a2c18e816f0b420b044aa8355056e40bc95f81cd13aa2a340be8e21080a10241218fdf0ec505e60b780491516025c53785a1002a29344aa8a9502f210ac15b8393205e218416c87c1061e152c20a8957099e4afc0e689d5151a05f40438d1921de38843318405081218641218626899f005454a89571446457c3a8817913e24c0c5479077033e058220ac0491516025c53785a102f2005454a8a4d02de0e4c15b82d9061e15242a58e2b0582255419c833b13e227540be80871a32198c41384cf1e7a269420243f78b422d020b7c07b02dd072600a8a4d06e60e4c51c83651276031c4268a9282df01245458097213629ba04bc04915160054526810902de025c2ad89d50666346430483f70142072469e895b082a18aa0e4c16f1afe05e48af8b0d045e41020b7cd7f0c0618140b7817922be08bc574931682df305c5469233152605bc54883650e7a450c817416f9afe04240b78a39056e40bc9d28415164607241d4852d144505be38f92331526180c7d08d7f002a2934024863114fa02540b789d509562d8c4f89483144505be0248a8b002a2934919949b182e17b454988211afe08ec3018fa1151a04244aa89c113e20cc40b784350abe170c52f844319d6488c71f861312f21a14753893e82df48cc3018fa1182e17b40b78a8c8c63305c91985ed0c063e84546863113aa48f421a816e8c6348cc54986031f4235fc25589f103924412315c179215e0d92313c5b116e5187e370877d1cf5169e32c856509da25da2b9c67f1a75141633e8d2e88e702fc400858723ea246a177c2ef11262cac046812d20310bbe44e84071e4a09c417742a7856a3e845b588ec83a70cec15a8fa116d62352091c33b25a2048c2a1404d85722a546788a930a0a275402689f1002a293414a833100922a2c4aa847314fa02541538a230756321c63b8acf126a24ec7f381d301622a3c1bb86910ff619d47ca87f916223b3434b8a6e854f4b7419d82a688e72a5428289d5009a27c400a8a4d08e6297c17c8a8f126a288c29bcb55243e02fc322819285f319d428e870305f22cf2239ca950ffa15846788a930df60054526833100922a2c4aa85ab0a42488c3b88c170cc61964537817502f6182427d884b0c560ea448a891d122e23a42f38b7d1d4211043bf8473091d14166788a9300922a2c00a8a4d12aa16bc199817d095627c40e682dd26ce2d0c03d8a2315222d8c1d58a7d18ee2b3c06f839929ba10240e880a3002e0a1c3f582190e0a1c445478a5f08be34aa255c015149a0124545817d0b5e25547fa8e4f07520eac4b38a230cc23e543ff8b2089031bec101423389de) (ReplayFast.packedGroup 6 0x283453889f30652275a048ca7f150229b44348a5c80eb05d41dd8404809321c4188840b29ba0dfc120401580922a2c02a915f01d20052026c1af1de1005602a915f002a29340268a0b00ea28e40488a8d046e01548af87570cee01345058015149a0c9c02487370e6614248538ef10d3206bc1638373171a1f74430409180922a2c00a8a4d009a282c02a915f00ea28e44aa8139012221840078b3f14dd032e5cf87370e66058428490f681230054526804d141604e40488a5f00aa457c03a8a3901f2132471091b114de35fc11780d50196015400a8a4d00922a2c2da85c31c2a34644ea40cb809a282c00a8a4d064e042402a915f0ea2348407a80cb151d035602a915f002a29340268a0b00ea28e41178751035e06d406a4139864e3f3a07cc7c10122297c0248a8b002a29340268a0b064e015454a80971012255443f859d0b7e00dc7b888db122627c407c903713aa04e40b783bb12ae0ff420383fb1afa29f20b7c04915160054526804d14160c9c02a8a95012e25542ce87c114be04e40b786270dde101a0b7c055152a0124545861910563b343c588d914f904e602a915f152a012400a8a4d0272288c72083fb151e38543c6413980aa2a540268a0b002a2934193804907860b4446c8e1481f327c438987c1009a282c00a8a4d064e012454582c722b606bc0be89d5004203e420182870532087c4148341144503e600a8a4d00922a2c0be89d502ea01548af8a9512ae0ee47208c7f07f6101c5478ff914f9025e80d88271e5d024602a8a951012457c0268a0b002a29340248a8b00ea28e4193895521de29bc59f88610f82025c2218d7f01f208ec04840f980aa457c00a8a4d009201345058075147243bc5378b3f10c21d446bf822f10361bcc3448f71035e03564f882a504c1025e00a80550092457c4aa8a8b149a01345058a95101243bc537807514722cfc43087c10de60c9c3458687036e024428d8cbb2112196424789d514fa116c2db8312812321fc3a5901b02f6248c1dd83b90a2e014202ac04d141600545268049151601d451c895500aa2a340488a93234e21340738a6f11122a442d08a7d1c42035404b8a5f0de6111422e87b70615035600a8a4d00922a2c0268a0b00ea28e40488a93109a222453e91a714de16840738a9100aa2a3419389550ad215940a88609190a1ad45118873151d025e00a8a4d00922a2c0268a0b00ea28e40488a93109a222453e91a714de16840738a9100aa2a34193895508b62f145118c8910e62a3c06a8b652b51024602a8a8d009a282c00a8a4d064e0124545807512aa10cc376809717ae1cf421a816f01f205e40ca859d035a348c09c84070ee605d4547866101221f1c6438a22835b00545268049151601345058075147216845378197857e065a0cac04d14163d7c4f88015149a01245458bd70dda39f428f84432b1e1dcc6f68a5f012a07dc5474179809a282c00a8a4d064e012454583811d160b24537807b1e5e04242c4855e8273232c48282231ffa1c9207cc015149a01345058055151a1bb404b873d02de2f5c219807502f203e409c87711196241411184cd0e4905e602a8a8d0dda0054526804d1416025c39e91070c1205bc7af8bd7086601d451c85f900a2233448388c90446133439287710ee6339c54781dd14461fec82e90c282df1de4a66413980aa2a343768015149a0134505832708660124545895502a603e480d87711cfa167204bc055151a1bb4410804d14160054526832700922a2c03a8955111a223c04b8a8f027223941c0901b02f6525c2058b950f921aa40c1865e8273025c547804915160054526804d14160154546882100ea223c5488dfd0c3e17e40a2817521fa03e432e80e98b4203a453740f9809a282c00a8a4d00ea28e4304815102a6339ca7b8a22812f25540248a8b002a29340268a0b064e0154546882100ea22340aa89f1110a24244478a910dda10cc04887fb1446025c07c813914be12dc2d58b270cb21cec266868682ab06d47b890ff058e04b447241398122288c3fd8821002a29340248a8b009a282c03a888f111a2a4402a8a8d064e10cc4aa809701f2297c2d586590c1238241d4901b0b3a239422184d481f319ec3d387fb009a282c00a8a4d009201d451c870b0346063c36583e714fa025422d8f9f1c11025e0268a0b002a293419380491516255428c85210a3e297c2ce81a3203605141d985f880ab208400a8a4d009a282c03a8a3900aa1c7c0738757111a223c549809702aa2a3a04bc7570cee0124545809713e204e407c852114be303c388820514dd03e637080491516005452680f90cb2198c14681750bf225cc806413980922a2c2d085ab012a29bc0d68a5e81f31b840268a0b002a2934193804915161f543e98973032a321c11f8a22812f01345058015149a0124545807514720c9c4aa84a700da0e042ce851f246a3e543b88195177616846bf8a6e80db0a5437094970816052c0bd869115b901560268a0b002a29340248a8b00ea28e4193895515220154547806d012e03e44f884a70dd2495409c8a93234e21346788a6f11120dcc2d08fdb14fa2c2c166841b0d2d04e60268a0b0dd2495400a8a4d094e20840248a8b00ea28e4193895525221dcc57e829514463e540e8826905761ffc1f18519188e0c340a5906f22a103e65488055151e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74425184350a9a0b0c3458a510382139a251c5c5004212b42978529170646c426e40318c2a128a017c031005d18163ff8a64849b0f3412645f790a226b21c1c0130705023e1f1808e89ab214426a42af90020aba2fac7fd10f500fe01f951e8ba3174430341218ba2048208fc5d1023d150e2e88542898b174426240158bee00522efc5df0029046608c80148237046c00a45db8bb600522f8c5f1002917ce2fa80148bdb18fc00a45eb8c5a00522f4c5eb0029130e26180148bcb18ec00a44c1898200522a0c5410029175e5da887286330c644b644a38ef621f2017c02f094517366eb8cbc85a70b4c164400b8016195a2dbd0c912dd15162a28d24849b0cfc12645ad9bae26ba2cdc11d1ed916161ec86668af7050c364456ba79a50d223bd21f2251100e6ff8de08733100c55a4003800611da18dc31b073115a602f8abe8a771fec403452d80862be2004c0090a7505a60b491468363002c0d8452b90ba345a28bc7110ca1003600689388a13002c4924005801a0012111c7fd04450a9e19d82a68707436c1c144e7857e262a047d0db011d0ce619c84e682e719ec0b94387856e0e1a26ec2bb21ed131e29e84c689ab0e74902447da1c2482a140c2811dfd112642e91a48887200c645440d909e18da157c67b1b5d09de38894b0847b19e46994213972208f20fec84f1711079e33e90908217039c085405f8ff6017a083cabb09aa2aec70e8a03065a27340f183fb1496079c01080bb061e07f49b481070606028414585fb1491041e13b821d020e0aba0fec7ff238102ee501832d139a078c70e8abb061e07f405d8a4683fb00842e2818703f902ee1878abb1c3a280c19689cd042602ec9644213861e2aec70e8a03088645ac187832d139a0fec241844303d6200c1098a31081a1b0c6c08f611a51084e1aa8213057a363a221c1eb089107f60f5802109b9078e70e8abb061e0154193832d149e27340f18a5303d607f41cd8a470b560fec298844314b2112617d84ce88870fec52581eb1012295422180a101761e842b5845b2125110e2c282bb08632034518439b80421c2c22141fd9576387402a832703c6294c187843107361e7a0f1c055064e078c5258055064e07f20f1c44900aa0c9c52781e32336291a224c055064e14c40fecabb065a27341fd8e1c83c71a8c02a8327065a273470e8abb061e0fec0108095149614c40f186d7020e1c4c3888a5714a207f452c8b7f0ace1ffc05084490b860af48d94449949e253423e8a4883c7387455d81e30891135615d84cf9b7e28c2224c055064e0cb44e6830f157638742248021168e0af418487ff26d2133640584ab929e0052224c3fb012a028429885671495015670e8abb061e280c19989c709aa0254504806700aa12ac2678a05004213349b484dd282a112450a8ac90ace07f440680a1255e2804a74830289bb1c2c22195151365133626a8abb0ffe282402a8067012a0c3c2b380a1099a0c22267c4d5099e282226acabb1c3a280c19983fb138d133e50685ab0ac2019c8cd8a111c3a2aec187856701424b2202ace1d157607440f5941500aa28143738c0680ab387455d81eb282a07445018333138e1124564805526d23b2435540558ac2000c02a8abb0ffe38745018333138e00845068095061e354405084cd060e0fac78c85c3140e3fa47de8b76899b000c02a82bb1d0512ae55d83270666271c05d830f23fa0c0c1938abb07c2489222ec5e500290e6e193839b000601540738445901e29521cdcabb064e0cb44e680bb00b20c3c9b4880b002a2034518880907c2295471c8444855f202c00a423d909a08f20b5c7132b46008422e8a4f07f60254525839b0a620abc289852b0cc2014c0b680bb28be175c0b542af80421c4c15784b300b6116c69b8f1888bb1c4cad18021030e14d42cd88590956014a224cabb1c3a1c4cad18021061e112422e81870a6a166c42c898f095714343f09567177111761878abb1c3a112422e9369141a0fec6c58a09244a2024509875109560abc3cc85728957144c844445d8e26568c01087ff109a3efc1fd839b047b08f464c44499c3a008438985c50b7a170c5068a09140e112450b80030e2a0152224cce11576387438995a319e6202c00a867f088b1d448268f26888707ac15e8be9168e41246c744318e1230143fa8f6e885702fc90640b98cf602e220acd5310fd100e1fd811c87a31ff423a921f26e50a762c486c108ea410a12bd231106e2cd2073c7970ea232dc073829d1755039e42683d10ea2039c3cb800302860e9c12b825116a22f242f943d18ea221343cb881f1f420a7626d8d1284f7000c33d829d0c7209ec26e42af8e262cda088c05900ba0f8c15d8003062644a413e8110821b1aac35481d90b9900960ec8391055e11b423585e7080e23dc48988b90a461f2c9aa88e5004a04347368448872301e44c1435d9a82161a189c7ff20a10c463c8830b8bce24b207ac1d101e90a962e18ae6850b47cc186426d956217c4407801481ab035454b42698fb210a211fc39106c5088e42091bd24610816253869083ef32cc53441ef800601520e4c57b21f906b60bd89a0803327d44ec801914c506563f491c682f327a40f78a5482df292c80389cc82c32a046b48a62821313a426d873481f343f480540f58cfe2c72074c53d216900662d6801881ab) (ReplayFast.packedGroup 6 0x3b348fd407790da354428c851f08e223ec32185b100e601dc0bd812b025d12d60d287330e721d7428384c4841f01540158a050436044432a81e30e161fec23c884913fe083c2de867d066e15fc99b9230894701540158a050436044432a81e30e16182470f8479109227fc10785bd0cfa15fc19bc0a1017a0bb48df9228843707bc7558055005628143fd81ef0cf61e9c0c786cb24fe28220d0c4ed08e223ec4818907114a02d403b85d3101e132c25d418783de01540158a050e0614ec755402b83de3aac2d581110caa078c50180550d46251c0f788210e3e039c50a8521030e1824308860d1c3e38241d4802b0e76354c0d08a0710d23074331817b15c9068602a867b0f4e30fa015d3bf00560a3449f418781ce349c50a414f88e2023444d890281d33f9c25140638a4216ac2c581a1232205d425a405588c628340c38063141e28440f78813140201544348593140e28243fe80e880ab1664050814f0ee201520a7c1ef102628042318a0d00c6283c50886db128e497435481d1066e182c2ca88ff13fe1ffc45a405583de204c5008463141a061c0738a1500c6283c02a8a110db6251c3be877f029e18243088e1f0c16339c2f784e7066e27fc50386af05ce426c2d08549087e2cac31a414f83de204c5008463141a061c0738a1500c6283c0888a0300aa28444a3821b0b2a21b423585a707e605240a78c1e87e725cc47783f3160a46122d3c86d08d6165484d8e571da6190c4b9421b830e039c50a8a110efe1df42318a0d0222280c0f78a0909ce281c84d85a11cae33fc10d459983de204c5008463141a061c0738a1500c6283c0888a030e3e284436d882122e6282419b86a925c21dc43be84e7140e426c2cc85a10a9210fc2238e570c1225cc2ec88a9120e049c5de459983de01542318a0d22e628243fe88131402212c67383a905d627fa273c7fd09cd0cde0f788131402281419b8463141a061c0738a1500c6283c50881111406251c50487fd0102281c273c5552169020684d85a10a9210fc72b846f09c6240c47c80810bce23946fe433788b6118c506818701ce285450881ef09d6187c23692ab0e76282419b8a070b42325219bc7fd0c0616d48d885cb16f60cda271c46f0c8623ea25ac40709472394657446383de3a0c4278c27030d01560c38111157649bc02a4163909a1754109406383de058c03143bfa076494a1abc787172d08060af835680c7018c50681ef109e365c74140638222280c50a8ac91422251c0f78063140a164c50481ad0ee230943ab86770e6230fc96c9448835b14842d58f950fa60a341008463034218442f788790cc606b40be8f3527ed080629093551f2a16ac249848f1e6a403c33141a18a42198472d81ac80c7044432a81e3140628545648a11128e07bc0318017077e278c14a81a1141202540338201090221b40ea86a719a609242d341a180c62b240888a03142a06841df802313c6005c32a81e3142233b40e881d713fe02fc1e8857f2b4a48c21dfc3bf047906861df823d0341018e0f78ac90222280c50a83bf0caa078c508894700c616240d08711094616f42da89c7140e05f484d8e57192a198c04385130a3e12bc438845b0812102c69583a912ce0dcc5098c4d1401128e2c486551412019c436871508b6281c25785c30a2632044e341a18222280c32a84830d0228440f781a11412019c436846b0946170c68c89c68947282432a80670b12281c2e4909b18d615247978fe3019a11467698e4a834304445018a1513c60a541df89470b7a128c10789c706a63fd449b83a912ce0dcc5008e0705f5018e1df865500c6114450a8ac91422128c28984ad08b634ac50987570222280c50a89e3052a078c33b89e31de206bc0cf81fb0e6607440eb90fd034241844ff44a393c604445018a151592352c7ca873b0ee25124612445183de0efc32a8a09012a019c436845b1efe12b21dfc43508a22d9c50340638e22195403084b509c6018a0c3c1c1142505ae7738be51c3504460b58111142905ae0f7816381ce3aaa088c851030e28041e9898510862114287816b11d604440b1805282d7061c50083d310a22614422884303de05ac4078a1316f60d6213fc1d117b9070640781ee830f204c0f7416b82d60f4c467416b8f8246bc49881870bc22824ac5816b14224e247a78c24830f07bc2f08857108e171c87e8eaa82d727fc31c8609053e061c1a4816a830f18e41ed88570c1210a40c8816b910e271a0a8c7cd09a21f4a083d19304fe2d5205dca031576387419689cd0946078c55d8e1d0176280c19689cd020e0c3c0a88a470b8a05aa0a8c1e315762ae4501832b065a02ec52981071c3a27340c381c114b216643738c5d19ca188c0a88c3483831ffc07388f3077d061e22d83fb17b63b0c52541079406078c55d8e1d065a02ec5298107148e295c37089cd07f6292c57587710ef607f452c410794060cb44e68e1d157602ec0f1830f0382041c0c384a387f6292a0c3c5c50042061c02985610bf610d42518451070a292414592390a99128e27384a314b1139e5298a570dc218e466884e68bf7158429484ad096a14346f3871109cf128c52c8ce7099d128e5298a511252295a0e0c1c10bf6078a0e0ca571576078c501832d139a0c3c70e80bb14a61b8422d83fb070a29246df8a31011e29648b58e9b0d56)) (q (ReplayFast.packedGroup 6 0x4fc7738e1b020615b401e8a2504722aec02d8185031628a4961877b00c24b6c37085bd0ac2008423a8259095a14042bf80e1202e141c9dc4259843e04fc7738e1b020615b411c8abb00b606140c58a2925861dec030843504b20a3e0d3933884b32aec773805b031604fc96181031c3615b4514821f047206143bd806108b211d477385bd1c36008429384e5095901863708ee70b7a386c0108abb061e1c4428b8f7900c2116c029829f18660872081c03d1596025402d816d0cba289202dc21f047200f409f92c315760fe402d8a290dc21dec15292db020602541478acb0ace20346d38ff904b220aa081c4291dce386c010830f0b7a040c04f813f25862aec0d3829a854b016c2148ee71c36008455d830f0e22145c34982a50b7a0f140309240854b386c3888ee7007a28940108095051e2b2c15284e7199d016e773803d1c3615b404a805b08b600b202dcee71c3615b4385821f007a008418784430b86442402d9506888704fc773803d1c3615b404a8a2525860a3c3858021061e4ee42738db7095e028421a8c9318a510a609f92c30843202c00a440f89861cc214dc8091331087e55d8e1b1dce0c3c14d413f9dce386c0108abb061e04fc15487130bfa067410f413f95763b9c09f816d047200f45128e1b02d64b6c852840f143e55f40e08998881f07bc55d85a10cba2ddc304850706c628a20b5c18b0e222f4c251413f807a28940f7813f00f605ac84d93b882d700f470d8abb061e170c1e280a102d60254221828e82d7131c301829f07b62eac210413f807a289470d830f17fa314c2de80a122e60a3a01ecee702d600f470d8abb061e064409f819585462eba09fc85d085100f62e2830f1c36008455d81910206103c0b2849d0a26386c55d830f0a5e14a4029829f007a087410a813f10ba0652289c5c5004212cc256855d0e222e9224ece1b004217141878abb0322103c0b2910908ea15e4029803d053e087424e885d0ce505ae7738e1b157605ac49e8bdb15de17f2283cee7051e16f470d8021090625244ff830f0b422dfc28985070cc613bc28f854b01160b0c4b280370d161f0c481843f08de1aa2283c5a11dce0c3c28345138b421974283c16d18ad13fe7738e1b04724ee42ca9103277600842b2845b09ce1dec766878309fe12f4514870b1f2e12ba27fc5650bde2df4a70854889cf144c2ca93b918d607bc84492c288872b2c2b340a58c160292195c2c10656376a02bc5dd1565013e380867510061e7c836804f0886015c6c1438f86760e3a088c1eb20f5010e4278d93175e096c0218111090a1154350428190a22e441ec82230502485a268c70f0945132e40f85f32361128e33c88fc890b19d43828d3088c7516416e44578cea1c0c4008ef908f213fa1fac5410a390fa626890888427213410987a306250e8e33c8d2e85ab0f3470382d4864b04dc08f81c3061317cc02242dd833e3c02112c39321e62f8ca2c822485671504077c80101dd09f604483251f8a33f213dc7530142480a120c5ed0bca014a060c0c10ea507b640f85f3175506ae202819382f605d4120405f86760ad42a5856700f60284976819d061101764078aa88033017c00c873b00560ad40f78ab718de025486791ed030e182c0c9805d061e45cc436800103561cf43a487471552277423580a4835745cc3058ab7143a2a8c55089d929b21d0439f80a483271cec63790cf056a0cec02ec7ff03de45cc05087df060d006602f81630e7600ac00c83e900b2017413e90f306c9017639d805918de041c3ff83e9171e008c38b8263156e0ad442588430c1221440cd93cb03da0c3405085710aea15e467787f91bae07dc00092b9094617341ab805d08ae010c0d582b32b4d01766eb855f1afe01ec11d89770b59016602c805d264900660b1805f005648c42b0873b0ffe07bc5c8804104f61dc43dc84eb0a1a064c63784630a7a3c0c2e58587014235fc0fb8dd703362adc15a83a30eaa156c9e582dd035e1bac35483f500322a5a1fac3f50d161214243866301ba275a231c12f03362adc08e8b9d0946120c25d83f508c645042658aaf13be2a743a186632136021c31344cb8e7a2aa454d80810d5112ee4078aa2894704bc0fb950310d243a473a4193956e02fc8c98e690326074409781f721de557a13dd2310e76010413d4463a3520ccc39e89de87eb298439e89df02fa2a7213dcce706c9066e52b8ae114a901063ff8041024314f43324041a4de17d49188b910ffe0ad40f7827b0f5a43f441a90610e560304183819d07ea19fc0d28737098a01040cd8121039109ee91887ff056a212c90f95830fe63bf4398819f045a12fc97c8044843711d42c340f393d627ec37f8a6880bf03cc3ef805e841f487c3d890e48257213c095405f80561ffc02f855701dd017e02f87ff01de150c0f74187950a1cf4540412f992229e202fc05f1f0a3e3c8eb805281e700ac39d867b0f4e1ccc3ff82b50ff215a4097921f01e60694986412faa5e2c9a095c7fb188a2112088c7030cea1f8a03bc6ed0e9224ca015c02b08c6283202ac7a70ff6213c903827b20e900ae02a86a30222280c4a381ef0caa078c0158a05030e283c10d86d70e0e1c2c50a89e30946083c504809510da116c4078a130cf61e9c03881d120c601dc85886870e7645c203bc86d00ee46446a58f9511ca) (ReplayFast.packedGroup 6 0x20245518497142519f60cb83a9273a179615b85e4830f061c54346698cd229ec5598aa71512285c95386f115e119be1f28fe08cd337ec8b5928309064a94376866f1c0a163c3e687cb21160a347f186688cdf1bb47a08ec70d121bc43434669822e26c2333d0f3044a067c977462b921a18aa332c3470042492a1cfc2b707260e7c0654237900219ec15b839309ae18b411b89a28b4b0fec51743ef832e07cc53d8a6b0b4a0fbc2a4464f948a204c2f443ef8bbe193c33b875703e62acc53584351de21a641f791888903002c16343ef8cee1d5c52c84351de20a3c0d7841513fa0a54240848d07dd195e18e8c7689eb1b7423284f48c9f07cc3274651a1de29aa26bc39309ad193e535819714f61694478464d8e3e1a8c2f4926b0c97222c49f4649900a15046864155880e055457d463f87922eba31dc40710e223943e64639880e23942c646378b1a21c43a4863192d21f4a316d3b11c1a34d411b8ee48c572394312c52310e21f52311c80d146508c61cb82308c3f1894932460791ca16c48118af0807b2ba401e460387be36922fecbbb1a5213048d88231008917ee639888b06170c2c3c745ed8c42052466f45e596aa08922efc1f30bbb2ac440785e88bab2ebc2a585cd839e33da2e5c4a10d12332c0fb45c78ff64aac3d893008abb204c6ad8a3e837735a40f740a38576498c186407d80fa028c06c406d8c8618bc03681ba881f16ac0d6877f0a421574207858a8b8b204c51e45c39026290a2dac56d13f116b608b86872b1e1d921b8c1ef07c60c340d28e0706e20e5c7a2811e819301c43d380c88b3307bc2cac80f1535162e0c986628af3203c53345718cba196464a851f03250fce2b2846b07e6054c0ba8c1e8abf23943a38979203605ec1c090311fb115763a38caa8ab705ec5bb4557901a4daa2a6c26f132914ee7628a028a5f202454d45018a02293a152c2a5023649321cdc34107350c9e26c91b081770c9c05d45278a7a3cea28ec81311b9145e26080a88a2716c41554507902628c2280ca9f076228ea27fd0b10341139e3a289328243201409044c7886229620b7ca1b02de293a257c19921fa2eea256ca9f14b227842218d18893b202c1a84197832e055e6bf875f02ad116640583c4832f065c1b244438c16183c5444059950a2a1c541894313dd010602c80408853316c69e441594b20cc44fe440f8efa2e5a1f7c9fd033e33e47ca43c5901e2ac20a9c15322450e862428d7e86db29544ae87c108290c5e30885f885570ecc1554115864e406c08a42e58c1623fa171c68914e50b0e2608736854b04646f94141828216f4010911e81c34f8c070429b845e4b5c1e785df06d90a3e33a8d6084ff08d43d7873284b31aac35481d908bd08e63c18b24843f19ec3d4840e807b00f4398421d88b6235a01ec4c1008900e601c803d062e00ac50b8103901617c201cc03d062e087c11c93b91c3600ac50b80391dce040c1478a0d043a1dc47638ec90cf61cc412c856d01724b6422d869911ad087601e8317157600ac50b821f04722034500838d2772040c12c880b0be60874118829a843b386c01c84a3008a4b6c55d803d062e386c773830f0546087487793ba843b00842b6821d04fe2842147c03d062e00ac50b81f3901617a2081c21f277209642b08239007a0c5c0158a17101617a4506828f1d9200f418b828f1422168436b8e1b0056285c0fa8abb07f2040c608882b0c362f7435481d90bde01445be88db03e603ee07d846e83e714840f986e2851f168470d87050e164b6c65893ba820700f418b8e1b0056285c1718bdd14221c2c08193ba84b300f418b802b142e087c9dc8a09101617a450680671b6e13fc172882a843f386c01e831715760c3c154802b142e0fbc679406185522fd442d806083cb07941574039843e00f418b8abb15d200e412c828f04622802147c02b1d9509660158f4c8463046458c421f807a0c5c0158f7d1331065601087111ced01861d08b52807b2aec70d8ee700c200f451682a90e1e0654517885501d61d8442a82a921ea2c3ca19419580c200f45168abb07f23bec3b0813f901607b201ec03d277606545128d2700c22aec1fc89ff065a00f49dd813f032a289410f92c31012266440585210b561a044a48e1b034e4ee400a85f30cc608c40228129198a51a2118c61b1822202429085ab0df2198c0bf857711621e0c4b8935515ca134c674421f83de00f49dd89ff032a289429085ab0df20184196894915760fe40d988512772349c3318c1d0c122b2c3088fdb1abe25ec3b89354832b2aec4988060827f018455d8931007a4eec55d8a251a4e0ea43048acb104e28bc3fe823081c321740ca93f480c300f49dd806125864b6c55d88091332069c0704103904e349a030c061007a4eec96d8abb03de21440818a2510d2287c8dc880f1331040e55d885100c23b9c1878191084a0f4c02d40e1a1de4ee2030cabb071a016e50c8813101a2b1201ec03d027e4b0c55d880d071a286201ec21f04723b9c01e813f2586386c01081030ada16f451486e10ef6038402d84350d52116ca36405b843e04fc7738e1b020615b411c8abb00b606140c58a2925861dec0308259051e287a12ccee71c36040c2b68a29007a289410f82391576016c0c2818b027e4b0c3bd806125b61b844ff85a10d160b0c2a640e1843e))) (q (q (ReplayFast.packedGroup 6 0x45c51584bd0ec905c604a9503094250149418e212946315430a88d282cb001c0b980e482a73a3409c896518fa21fa0a5c13910fd04c60a98c4704e6153207cc1971a7d034e3db859c800f001c2f481f321b60d42067c6ad13c100962628736800f034c0038025019e03e4324927306a1033e01280d3000e0fbc25280f9019e04c49398a2f155a4c0c4fe413187de001c07c87570e22128a067c6770eae16e477c870308f2200415087a91d72033c22784c51e1903e61b2802581a6001c09887570cee00940a5931f02ca03e494f8d2f02be1ef20b2c5e9189a0e5c08f8d988263001c069813108b215041d1413187de034c2dc8007026200e40b28ac6826317748b5928302620fbc06985b9269e09946f1413187de034c00382a1089e0afc8d8813082cb0adc1c981970e22218c0e68d4528b22f8c7808fcd1a6a2fb441d81a500a608640b2857f093608f2098c70308f219d4400924f226d034e1f7800702e208a4069836503021d5c25c813103a6113c8144181a6d202ec67940d382e2001c1f784830caa065c0f9896114b229ec5598a890b1e08a4522824303ca2ab437085e916f206044fe829501a618842f695211f2a05443188d530a460eb44de41818cee1c4419c8eb9142e06bc63c40d38efe163c5bc86e1052a18842f68407116224340f3803506ee189420582490302080c3ac80d30d4e0a2a0f3c59d03ce31f491a41e583ca17a2121c3650453065c0f98a7b1512163c5598a59000e1a041f784830caa17a42ee871f004a1754556814b142e1b845bc8771045227f414a8e0f1f2a0544291890f1242129c3a642298e222d5a0f3cfe312d1079633b87570e06200c31e8eb9089e3c34a9284c482e7065c7024171800e0fbc0b880392356218c5634171800e0fbc2ef817102e6296451781df0e061c449c141df948a442c75c8229142d05ce9398171800e177c33b87570e3e1a041f784830caa065c2f4839f004a07cc5568a5914f62acc5448a2f142e1b842c78e8b18e60b445bc8407121a247c0a587710b1a31f43a6852326a9052e33b81de804b001c33b875707de1c0c31e8eb9089e46c415f819f0195001e0a58007004a0ccc0b881f3082a0fec4f04171800e0c740f98a2e800f001c0a5c1f314b1033e2a085eb0af9001e00380cf0c9d037e23c908e819f49cc003c3ef0bbe00940f281970c5207cc53d8173155a033c00389950d52074422d80df142e052c5b889e082970aec40280bf117a0a1206fc5b90bca1b3c0f3919307be1c5c01187bd0a5212ca003caad154e29ec4b0835503ca120c32a87710efa1dfc0f38a1708663a2c30e800713fa0a5419182f30296022401d400783ea0fec4f085a902e2022406f8e21000d079e2f282f707be4942067c1f3154e05cc55685df004a065c53d896107de079431484830caa28bc03c81e7132a33ec01789fd0486285c74582cb0c6218741438145076a0bac06780a1015a22f400687e700a61a2c39d8235035e09845d742cb8d523c54234874700120b2c342854e8487065c53d82b70726196c81782d700f60d1c80289e083cf07cc55383ef0bbe00940f281970c5205cc5568a2f00f229ec4b084830caa1dc43be81e70c3a0ed424c8ba705d6102412180ad0f8a00348c241e7824a2ba42b9417383e62a9c0cb8a7b07de177c01281e50c5211e433d823703ce285c4fe81b51d6a0744846877102e6334c8a5827d13c10bde15d85e507c20f7c02988bd0a5211d405f82f70a221bdc61d95888c5307cc55941e58b721b5c55b8bdf08f219ec0f28ad30d1d151e0da854681731b5c55b8479017113be204913d080913b627684ef1ec900960f980250c9d18861bc840b02523fa230ec4070d8600d431545ff86ea0b4a0d1c5ff054d00960f98a59004a4da420a831d07261b34517402586aa07cc0cb8aa715661bb45448a7b0b1e29644b085df07de120c32a8621004a28bc0d18aad132a2e14017862913fa0a540ea86310cde1872314c6ed151229ec2c7802f170a28bc4b084830caa07d43678a170c5238847ed85b1207918a6146903b070218c230ecc471fc21b0a0d1c19715661bb453d858f14b225841f784830caa17a4401863f1c42068c31b84eb0c3a045c8438f650e76028427690771f2a014c4fe83e12399068e0a285ed0346537a012c19707de177c0f98a5915662a9c31086ed151229ec2c78961090619543178aad132a1aa4a6c8079170a23fc0178e2118e6085c3148fdb004918be0cb8ab30dda29ec2c78a5912c20fbc24186550bd249ac710863f0c6e187408b90871eca239405884670c5d18fe33d819714f604945748fe9073e022c50b462186aa1bb45448a7b0b1e258438f84830caa3b3431f8a2f0c9a2ab43bf8621142e17a43678e2113fa0a542f68407188e3f8431546218efe1bb45448a7b0b1e3b344b084331fb63884361859d111a18842f68cdf0f8a02bc3f346cf87261b3632d93668c9b1dc41aa86ed0b1e258438f86a30cf617a47eb8e2113fa0a542f6893f04e609c47538fe1246e418c0da87628bdb0f942f684088c7f1bb42c789610caa1934556877f1c4231cc203862b1fb63f8450b83a9056e18fa364c67b10061c2c0f582bd134d18c60a886308d8717e420385b111ca111c66d46b587720a34a4b8fe702a21d8a34acb7f12e91a4e4f693a91d6909f62d4827c8d1b) (ReplayFast.packedGroup 6 0x202c2a080d1040b3f6c10c40d1900227fc17580a10ea6161c068821c805b001c072800d101a059401a85a103ee00c4430802d100603a44ac8a8124ee28f4405908b10560aec06083a90772283c66f90c501420c340f58bdf13ea0814a6840e98b4200c4003886101ca1bb440580c103c603a43768e7d04861684130882b1e5e0eec1dc863a84c31bb473e82430b42186c70f8249812e209c10cc871295100b600380e5005a289c93b8b1e805b1684018800710c20394376880b0182078c01680e98c321464a68402d9cfa090c016882b1e5e0eec1dc8638805b186c5658e1f076e03a2006c165006a16840fb80310cf6001c43080e50ee2003410c80c703c600b44ac8a0f1046203451e824902e20a4c1bf841884931e0c3c08407104a05d46ba86ee805b1e0c3c085a1005a1d243a387c31736162a016d0c90059080e22d8cc0805b208c41287830f0216847108af120460922006c1f7000e03943c187810ee2059401a85a1006219ec430802d001a289c1db880b063a0304507917b204a406c0e880df211a1284531845b0a42123c24986ef088200a2006c801000e03943c187810ee205942d080310cf6218400689490406078c4ff84331046209471082498326307a101c031000e21843168c39018100363c18781076e202c18e80c1001a1d243a387c50812064c056cbf7128d003618e83b70dda1e0c3c087710b421a8c864820310463cbc710841d15e21a1c17581d12046003406f8193015a0124502402d83ee001c07287830f02059401a85a1006221840168a2715020edc405831d097a43047f080c12a2e4094507402d8486001c07287830f0205942d0802d0e921d1c3e1858a8487313c4a9402d8dda001c072878102ca1684351803110c243241218a21005a2b2c8608f2f0b3e09244ff843302e21a1c47c8e2c8493202c06042438dda43243c187810b420edc18e88231e5e2bc434382eb204600340b880ad080d030600a85f31f42122a01ac1f702ca00c433d800710c203940cb8a731bee00d49b78239143e0914405854104861cec83b821f0482014c23980c08487383c1218fdc848b254404a8a6d0c2a422c41594d1018e0ee473e851903c6281c2fc8433012e16c211cc951076e0c7458f8c110c36031c5038e7d01d3406c0248871095100d60cb8df714e607dc0b28031000e2184072803501d208e450f4243918227b211cc7830f021dc44a8823d0d82296cade82390e921d1c2c5423d88f2330211cce3f13da0fec3cd89d081d3065c00380e510c200c40b280350f061e043b889510d460edc18e82390d82296cade86ef080e03a43e2820284732004018867b000e03940cb847901be203463681d1146a08dc3494203863a1e0c3c085210b5638fc3778051119207747e540358f061e043b889510cf602545368615006a287c1018a5b1fae031c50393a908662bc43a387c30453064c33042038c2a1e0c3c0895100c500d63b88615101a28d45dd87830f0225441db880b063a12f401e8239080e049430388e5006a16b20fbc165032e29e45528031000e03940fb880d1486080c11b823d045243bc5344229900211e411487ab0f52202c12080530a8209d211ec801224a242c405882b014243bc2a086091d7a29a2101c0e5101a290c53c85a112be1c7c43086a5150e20ac06383a9224a285440182bb19be4314050830d1c4204e40f5887f1ee227ea0fbc165032e29e4018877103ee080c73a822983e2037a101c197000e059453c85a110021dc4552895f006219ec351871f01ca4494270820303a209c436a80df08b629a46b293fb2b7e146c1858d530c363cbc43f420389c24494aa341f78ee205940cb8a790b42257c018867b0d461c7c003886101ca1a94543880d148607dc10c82030e760fa40f385651e5e078c22d887f2126092412281d103d607ec4fd42198dae30145ef420390061dc453c85a1154a257c33d86a31c4215947668f2f08b6424c36581d103d627ec38e83310906418c2d888fb166611c20fbca2d09c23d940cdc4f90bf505c67978f090b3900c6018800701ca218440581e506c905960038f8b01c903e652485a1149d00c68b58365000e03940b8928300624bd44048aa917ba074407c81e32242464c8d440f9800e03940b892f5156e2e7494180310ac23e2c07c85a110122a8c5548bdd005e1aa40b28a131d1621a436c88fb03360eec1dc88270d2253420cdcc1101f505960038861056e079c1d284e9008a152c03d91328063001c072817125062adc5ce809502ca14bc4048a8515462aa430a8f2f006105c61b2800710c203940b8880b099505c6003817101ca10845e9417182e20d54003886101ca065c10c81e703c6381410190cf29f24a942d0819b25061cf43a3895d04fa277404b90ef05a607dc01d85b4843305c400381970e760fc410184e90ba20aca101c0e50d1a38141b380e522d23e2c40490ef1ce6299c2b689dc82e3001c072880b02e1079e1c9881e82e3001c430817103cb132c0c0c01517a505c60038861002a17cc8d8881f008a46c40b28007012a03940cb873b04a607940c082bb06d205c41d48e9924ee20aa0b8c17122d50796022825d27a505c6072916903021a340b88669073639cc9964171894245b486481708303039404a8ce1007245ac5fb83671bf605c433492831c42528c21986ed1012)) (q (ReplayFast.packedGroup 6 0xd944b08a8909e6184c0638067023704e44ba40c780622964517831d032e29ec0038a9f0b422a9c7108ab112c2002c3e08dbd018e37fc4fe811b02f63f8481a83b31379046e273851301a70c741758f5b0162107a063ca6b0e0e07d4063866513c1031e0be80ab10e902be0be89a9214500c640592cb254a065c0038031018e381429785a11e5e002c3e080d31012257455480af1c42046c509813910fe34147688e7307f6277208dc007032e00c40638e0500161f0406983650a5e202455486db0b423884057854112ba3cbc40682c10cfa17941ef8241019646a453080e996761d8c20240af800e00c4063819700161f04702852f10122aa43c686db12ba16847978a85281e0b3471080e9142604e443f9519015e059a074c197000e002c3e08031018e034c2978e050b420d944048aa90f1a503c5428e2101421b6c79782bb101a03a441586ab07520744112833b060503a61608aa9104a03a419891a90f0a03ee2f982a681d30b344ae8b3b2a321d8c20d40d39c0a0d941b088090b423cbc4ae8aa322424e745158aa91c4220ac59d83c30f164c0c2df80d2818f45ac9528031001a05cc063880d01d215044048505148103a62d08031000e3cbc00587c1032e090c4048a8506ca503c2b280a11c42116c0748a1321de04e4533887f0e0e3dc44fc81eb22fe4732074c5a1006220247108007032e503c050836505763cbc00591d1012e0e4c4fc83a907be0f8437a833106da014c621868914ce06bc8c782f505ad031e06385a100161f04797880912ba44849ce8a2b10560acc3b88a131c4204e47e590ef10fe07445338f71238a27e2063c6a300161f042d08809150a44849ce8a2b0aca066c415409785760e4c3334031901645ac9528197000e002c3e0800d018e00c40f18d3f0c2a208c404895d14262aa436d809680634a9400686190c36031c0cb80070c1200c42a08e05104603a441388050b420b04404895d15521b6c354845b0b0e032c40680a1235227745308e2101b22cec20280870ec503a600587c129e24a942d0880912ba44845158aa9167644b41688e2101cb0144069c19311b613ba065c805232602fc0e88ad50b0d031e95280310a8218240058007032e0acc0f18173101a031c404939d14560bac87780a114ce038c3a940c78a0a031c1fd8ead241d031e3a980a10b3501d665480d280631ed4006c0071f15002e003886101ca002c006880b03ca10c2006c00710c200c4005802f0ee2362436b81970ab2078c3ab8b8d02860dcc33b800d01ca3e2c03a880b101a07949b78a43044e252c50083a71fb608ec128825b1dd62eb43de8e6504c61a447ec402f8eae2e340a186772141002e0068031000e21840728197001625345248a4f14ae2944529880b0182280c016cb7f001d002e0068ab700621c7c003886101ca065c01681e3173a3e2c06580c7023616840178aa1141e3f6c074882b29a21e341dd80fb0a3217e4348887100161ada074c5a11fb6186430d8827204a03a4146899102a22b92074c21901d103ee28f8fd881d3545c438935506fe1afa017c197000e0394018871f001a00b40f18f8b10c22adc06580c7023616845ce8e7d01d2158410e8e7d0b422e7430c861b0492186c30c8e7d0b4220345ce8a1124ba24a401786b50bce162c481852101f5046e0f1880b173a29cc53a8a07048a4dbc11c8e7d086649744948541143e074422d88050576046c3c6882b07520eec0aa830d0a3202fc08e94d08237201430486190c36161c59480a1017e27440be817701ba21c401483b90811031e7c58ab7173a29e45528aab142a168492e80c70ac2025c797878d105638841db919701a316fc43f88c91ee2076a04bc5a10d52186471090ef012e465c2d8887f11f622fc8c240c794f21a94543878d1ff2031a065c00701ca00c4006886101a21dec405880d019628fa068c00701ca00c4430880b101a290c065c0150be646c424540c78b421a94543919b1e5e38848cb862704510036018800710c203940cb867b02ca00342ac8d890dae1c0c38280fd006a1dc440581e514861bf451840358eae1ccc398819f25b23bc2006c165006219ec003886101ca065c006894d1492295c52886ed018e00d440580c103c6280c065880d21de250452381b5118227a2065c6ed129a14c4525882b1b6e20344a083a9014206d48e689e8818f05940038197001a292452b8a51006219ec43080e5143600d4405880d018228c40f18a03018e15042fe87ab0f52014c120811b08ba17cc393872f23620afc06540c78dda39f42d0894d0a62292c87d8fb3097a528c4a081b7079500d60068007006219ec0728771101a28c440585fc805b00c40038861018d00360fb8165006219ec00380e5032e00d4006880d005a081451e823703c6034457a8bdf11822e048938a2681a3283c4068a3d0cf6202c2a080d10576098412082350f56180a130c47304f62762068c9590b42289c1db8b1f01a2086679a8548840b00b40068165006a16840fb8031000e218407281970dda202c0608e7d04322e6c102821d9056534479783bb0772146431d42058dda39f40f185a110161504413861b0c32081430d86190c1233cc23989c70a761d4c20480a127ba21c210cc6ed0b4202b410c8b1f1056534479789ff07760ee460c42198dda39f40f1882701a3186c30c86090b42) (ReplayFast.packedGroup 6 0x28f45008a3f1676003a069c0af032e001c05181e3015a034c5248a4f14a2280c5299197001d034e0578197000e028c0f180ad003a1c7c00587c106c2034c412882727260ee41db9175143e289c7ed91972b9a0346068925c81a7001c1b0801d001602bc05181e3015a1c7c3e080d901ca034c51389ff01c71b6c7108b3b1fb621fc4b240d3803a002c3a8871f0f82019459782eb05a2034c028c6190c36176402888a311b613bc0be80e281cb02b45508a291422388403282e905d63f6c81285b110fe227c4628f711ce603941e181dc81cb186c071cf250a9503660038361003a002c3a882a5015e065c05181e3015a1f045398a1f14ea2cbc59d82d10127024c069c82b018f1dc42b940938126132405ad1b1163102be0cb80070146078c005801d015e4dbc252871f0f823e2c4068a19147a01948778a371f9228ca057c01d00161d441e040a3803a002c04384310016007404384a5032e001c3e0803d26de0b047c5880d143228f44a58a3f063a4c0c20e81d91c422cec049882b1e5e1e2c0c981548127186430d80e4810f0a941c98f01002a17cc9f2403d801600743a887950cf61ccc00a822d007901f6405931a803b007403e880b156101f6407801d832e001c00e84fd2635013e53b85a1153500761b28087003a024c043800700fa2a6c0cb8a7714aa2ac44ae800b003a2a1402786151552028c5098f65218a11b42328a670f1a526c06980b513f1028e2f98d19071e2772043c36500fa001c00587c11562065c53b8a9b273a28ac8908065150a00740438aa9012e4c0c4fc4087857e0fd2032c6150c3e20ac7b28ecd11160194185404f8ec2013c783407d803a021c0498365101201f404380a3155a2a240038a9f14b22584005801d015e285c7ed82cd018e24bc53580d313fa1ba492a949b0bf2129cae685b081a71c343b084a2818f0b347ed89610c2e025c4fe86e924aa02d625386b2815f00542f98fe90b9a0112051c00b003a1d84783804f06c9024e2a088051a15013e33a8701100607c4ab9819f197e26d40278d810145021e03e801d0016001c4048a59153e021c0498a171fb62ab4517831d05a2258404b89fd0dd24c0c2538cfb076a1e1c35940978ec21342049c00b003a1d842a484352051021e005801d0ec2350c41e407d832e4bf203ac80101ed00de48885248063090405e8586803b00c4558880f032e00c453d8007153e16845538ab114b2258400587c1006e3cbc04381e3142e01f455686db19521edc2df85b111b601d400e89fd1ce627842d289fd0b421f04a498299190e17e43c383570d5229ac22d84690e2616f40108009198a12c203aca7b12c2168479786db00ea227465487b70f822a2466f892f059a29ac313866102ea05f40c9801d0bae27843c489fd145e02d4010925d0e260d0482c913480fb00c40438a17000e078c0cb8a7b14b22a7c2d080371e5e2a9c00580930a8201f437980e280fb29ec553896102721f0400e89fd1eea28bc03e89e10ada194203ec5a102fa01f467e872d0d59024e0188087142e001c0cb8a7b14b22a7c2d08aa712c2046c5444087806e065c0188a7b000e2a7c2d08aa7156229644b0800b0f8203641b288111c4236f404b8aad0db602bc544808702fa278404980cb13fa28bca12925519f61e1c0c940af954e2ab436d85a11c420b047978961059a02bc4f0809313fa509492a859d0ec6106c20340af955a0b342d08aa71c423cbc4b08fb3026202ba04bc197006229ec0038a9f0b422a9c558803701b238841b28a591e5e258400582b31512337c7b28097145e4eb405884f30126031c6ff89fd08ce35f43a780d305ce44ea06cc19714f6001c54f85a1154e2964005830f082a0ccc18e89e1145e3dd41538aad0db6032c544882f0aca10d417f845b0e260084a7240cb8a82032c0838240810f0d5453d8aa70db632a416085a11e5e2584330815101d205543138e87145d00de0cb803114f6001c54f85a1154e2ac452c896100161f0401b8aad0db632a41b28811010e078c8b48fdb0f6e01d42df801d11b627f48778e7313c2036454483fb145e524c14c8c87080e1e1c80640d98db616847ed8075114e1edc65485b30c2e0364089878925c253642b190210c69021e0038a9f14b2002c0cb8087082a0ccc04989e0810f29ec55385a11b7a204455686db195218244b087c1010e278404989fd284a495406c8a890a82032c517840327fe1b7a06cc617059a179c0c989132069021e1608a7b154e2ab436d8ca90b4225840be9157010e05443b185b115120efc32990a281270adc1c98347257e0b5c04985f32509021e1aa82c10a82158453d8aa7155a1b6c65486090b4225840be8165100a179407483e107be021c029855101b20bfc050821a82cb2a9c55686db02fa054465485a112c228bca49816502aa16c40fa93030306100a0b2c17d010e198c18d823282ab1d8c2df921081d30b041aa85e5075203a20a8c745229900de0188aa71562001c54f819714f629644b0800b0f820d940a88f751bfe10544fe84e7003a025c50b401d8b4238847ed90ff036a00dc2d98089058e244c43c801c812f200c53d85a1154e025c6de83e107be29ac3cf87072b6105460cb803114f6001c54f8aa7001605442a082b322d243bc071ca6b1ce6038c4f0415180622964517819714f6001c54f85a1154e)))) (q (q (q (ReplayFast.packedGroup 6 0x152421f854b1796388487780cb01a200dc5438c950e9202044bc86a8806f182c803886d18d6156c5c28ed305ca023492e88990f8600da068d0ef15562a0c64a87490c1621b48fd817081972adc34440b5807a062400340a3800e0adc0f78197014502be0038075056e00f40cb8a49143e02bc01e819714e2001c03a80e714f237dc0f78c9514920c744a88393056e066487e82c10ffa2d3c12b884b0752021c53a8079167615c418c8611080e22e405a874711ca162c3e48fe6816b06e4171408787260adc0cc87fd21fa2d3c12b8e9500a62c8c0438ae9040102be0738df7143e0c7453c8a7112a207bc536860b097a33ac8b980b1015e29d41f98390815f07bc051c5431645021e1c982af033a04cc58c4003856a001c0cb839307c6000c112407d87260adc0f38bf525f204dc16e4075807a001c0f7819715b60d94407839314ee426c03d902f05ba067c19283e721e500f6003884f007a01463008afe807b001ca10884f00670e940058364801b07f409587b1243d002e63781ef07262ebc12990f31e020f9c08f4007801a001c0cb807d001500765388a0d152e27cc2a38a9880170144003803d001600743a88197006629ec2a4843500ea19dc34c8ef10e1e067c9678c5f1dd619c426e407594f62a7c50b854921363f6c52c89610e3e1f0455380f11c4221ac0a5868880a300f4006801d0016001c0cb803314b229ec54f8051082a0ccc61089e1154e43bc53580210e2601961fd8715151101460cb803314f6001c98d800b003a1d442a48435205200340198351032e001c019931b001a29ec54f8a59154e388484d807b12c200f415a801d07260b6419d84ad13c2135c0be915701d22ab201ec051003a00f433b800b000e065c0198a5914f628bc98d8a170a9210d47788f13035e1c3471b803506e60192028c00b003a00f46108ac7001a1d4438f87c1000e065c0198a5914f62a7c517931b13fa152472b84351de220f478981af155a1b5c38681d714d607fc0fd8487091a0a2435880d30cb100f6006800b003a001c0cb8051102600f2028c0390e3e1f04405896114b229ec54f8aa72636285c84d80f10116020c16985490e5a0dfc223887f0d1100f60068c0b001a0074003819707260adc0198a7b2636152c03d902f033e0dbc4d1813702121742019c80b001b00740058007032e003401e805101fa00ca028c75109a100ce0cb800b003a003401980a3007a001c0f182bd00ea02545228a31147628049b58a37020e526c51f878d00a101d62a08805174501963ee8b8c80a328d47ed8a3f129628dc2b595cd059a1c342fc8eb90b6206bc35b4033832e002c00e800d006600f40288065101a2962032c197001600740068033007a001c02880fd0e1e20340ef8a2e80a3001c0f184a5003a1c7c00587c1032e291450c8227129628c451a8a3b140240947458fcb05d601940e88a3700ea28fc98182d113ce0144387882b28ee1e2c24195cd0d66189c37740758f2a01d201ec6770ab2442c3868ddf09824b6474080868067002c00e87510a2e007400582a50169003600e800b0146131c005801d01461c7c3e08007032e00344b08a7b154e4c6c52280f10066078c0a98a168067001c0068a9f032e29ec00e8aa701e2002c01e80a3148a02bc556931b01a2032c1d783ad00663cbc07280e30cb213c43544033814629141d683af154e03c4556871f0f8200542f980450476034c35484f70306101c0718921121a00cc0bd874b188640d2069c4fb06210346006803d082a0ccc07d89e081970ad40608a7b154e03c455680d1103633fc4f0833b01960b649408a8881a32a9c0788aad1676028c52280d90582258438f87c101a2265435484f701ee038c0ea80d281ef185c08d8a8881a30ad406080f1155a1c7c00a85f310360114068826b081205f44f0833b03860b5a068c4fb12c205543c88617124e2a242d880cb1ed22782006c00b003a00f405182e10e3e1f040038197001a0ec428093090772089c4a58a3501ee28040838a3f1fb62094710813901a103de05183b1146a089c1d880a301ee28fc36d83bb077204c441286a901cb3cbc9f480e3802a17cc5d88154801b002c00e80a30e3e1f0400380e5001a044c0a881e3101a168451e8a011296038a0a8c11301ca0034005801d007a001c0a883310666203405189e701f6272a0a8c0a3101a05420aac4070b422ed4710859c82a30b042d08a3d12962cec71081310f1a20ac797878b0ec606aa098d36b0237150497d41138016007401e80a3000e065c994810781461e5405782bd1dc615049b58203082503de3a887950cf62fc42ed873081cb002c00e80a3032e4dba057c7510f2a19ec720873101fa176c5f840a38ea20a9428b80b4810f0054022403d800e065c01e931b01f2021c4068226810f065c003803d01264c6c1db80868127287c2d08a24810f001c0cb803d2636021c2d08f8a810f001c005801d010e078c3a882a5032e00f43608ab51f924c6c3e0895114e229cc50f8a75140e0b445979197012500f600e871f00161f0400381970146258452c8a7b153e2a9c517831d007a2ab405784a5148a2cec49a80d90bfe034e71080d281b305ec1bc840481a7142443f9158815f0c744b0871f06aa021c50b8fdb232e221471085be8147001c0cb80a3015e034c252936f099e078c0568f8b101a) (ReplayFast.packedGroup 6 0xcc0f18007005607bc02c802910260d94407803712ba2a8c55790ef0a96299c596808b011215242b682d3088e00ec4fc40598d46000c01981e3000e00ac0f781971b6a015656d880f12ba29545518a8521de152c96f8b0b0c16022c223843f0e5a3d94163837f18d616cc2768ffa808306dc1bf8e368067001c019926f011e0d92019c00703de016402a85890082001c427803301021ff431991af22ba04141ad89b707da318c0ad857f0ce614d423f408180aa001c0f7819700bd00ce2c48007109e07bc0cb90db00be46bc8ae8033215a4aac2f18895031a2ebc870811f11e9017e6da858f2345015600381ef00aa016628e884f184d01561b2800700aa46bc1d4884f22ba18cc0208003005602ec0f78197006e4aac55b84eb0a1a2e746da8fdb101e2abc5158aa3155210cc17580790d860284053857f0b76277202ac0410006001c015865503de065c5ae8ab7173a36d47ed880f155e28ac5518a85155213d4935807916f2187452a4041800e01540208364801b001c0cb8849001a2ad2005c84f28420e940054041909e171c0954037909a2222019d4751671006630683168007001c0cb80030066006401b811d0a6e1b0201bc589000e065c42791af23de15bc08283eb23ee14a457140198066000c1608007032e2ad41c292f328423f5401b81fd001a00643b881a30082163c02c404194e627b46c68a788067000c0038197006600dc08e86c1156a03e4049804110c6017c3ab86770102089c1d580b48083065c0018007006600dc07c8093063a1b0408e85890082021c11383ab159e028406580b58716168405a40cb868e0084080816d057239fc20240878082001c0018197006600dc55a87fd023a039c1c982b7033243f45a782571d2a014c33f8b191a5212fc25786d317f64afc38b829c8083001c0198037032e000c04980f9156a1b043d3808701be089c0e88656806f213c02840338006001c0f78197006600dc7ea811d0d8203e4049886300be010411383ab016a16842ca40b594ea4c0c4f640418006065c0038fd50d82047443180410162168454c89f3153a2d2c34140b194ea27b46ac868280bf0a8422782b91f420be201bc0330006162400381ef032e00dc027c80f009d0106003819708f500de00387fd109e50846378633235e457408283a5175e10a4005825f04ba0d6c1f68993136e452c0b440338006001c0cb8ab5109e50847ea80328007001c0f781970006017c3ff82b5006e1d5c5d180410a8502be5298a831cae01d2051c5311496159c32e814900e9023672b91a300eb15242a5860b10da45cc6358bf9216212240d04073946228dc5218e570c1621b48b98c6b1ad22fe427f405f800e000c0f78197006e039c3ab867700be01d4039808122161b5c2a484351de206bc0e68eef10262b1c5188a19147e3ee44f34073800e07bc03a8197000600dc3ab805f1faa039c340808d22162b6c84d8549086a316477884b7039a2b1c38d934d090621b48b98c6b0c162ddc216814900e63f8c2e981290896204c08788af11ed02360038003006e3f541c982b7087101d60cb8007000600dc3ab805f1faa039c33b81ef12a229c45248a1f14f22b0c53a831d00ea02048858a352676195c95181cd0e223bc4ade8a5b086a123c35381ac81031ff41c98201276101d60cb8007000600dc3ab805f14ea3f540738a49143e0c7453c8ac314e225440f78a6d10da45cc3058b7908d60b9470993470fa2218c51a89ed07260adc14a8e971685017e33b87fb0f4e2c9c39981a51e924b64814403d9f6e0ac201bc029000600dc1b283f7060900de00380031faa1662014c19714ee070400340038052001c03a80030bea205c0204003816a00dc00381ef0052000c3ff88130a9628dc3058bf900be272a01bc197000e07bc01480031cbd00a600381ef006e171401b803d000e01d416081ef032e0234283800703de30e400381ef01ce2b6c2a4843f1cae152c5e58e2121de1c7c41080af0ac21ff40148ab70b8632545b68079010217e42ec86a90146204c45489070ee20ea4093884b0c122ef2014c31d000e07bc72b8e2121de039c3d380b10dda325433d87a703de204c519818f01be1c2c0e881a513ce0ba458a8ced20c60ecc09280288163290c534865703a2037a057ce57179602bc36d85c3102628dc30591730162169c1c840af8a9210fc2a590ef0b8632541be900710da45cc2ad80b1029d023672f81ee806f00f4003807501ce0b040f7819707260adc0cc90fd006e25645288a97154a29cc513831d2136152472b8c95011a15843fe8b4f04ae021c4258ab715420ea459580a3085a138c3cd82ef04b1028e18e8b2b0d521abc177853302fa455c21d8871081102362a48a512136058454084830c16401c2ad90b12b9a114201bc075000e0e4c15b819921fa00f405790ef006e293c50d8a47213601ec81782d9035e0c3c04687fd169e095c0438e951096294c02983a922b211d439d820106b90236057803d006e293c003807501ce07bc52b909b192a286c0b785311496028c066865d097a294c09480790aed00de057800700ea039c1c98037010e2adc2a5807b205e06bc3fe86890e7608046174037815e00f4003807501ce07bc16080b51c422f2c2a4854b087e01ec81781af01462adc01b8a2d159628845148f2f1da614e44414037956e)) (q (ReplayFast.packedGroup 6 0xb4440985f9080e22a409380a702e21a44a8c860b0cc63cd4269866d07fe1f52014c003032e001c01580bb03de0164014806d058e06bc72f80091de21d5c00383e3189a0c9c054406d800e000c015819706e60dd451a806387c6313202cc009032e001c0f780030056006401980bb177e287c53a880f14ee1d5c5618a79102628d402c82c7035e3ae40638bdd035a4ef43888a5a80b300240cb800703de000c0158019006602ec5df8a7505a2203c53b875714f20dcc1bf85710c1629b4020c7fd04025442012c7570cee00bc5d787ad04a2009201dcd970a39006600480070cea0d7c00f86a3000e002434081ef003200ec4248041149e295c05a8a4a808300ec020800710920b840f780190d46023401940418012001c0cb87570f4e01045938f0b25b100ee00381ef003200ec2a484350082111202ac61109321972024c89f0bf202dc7bd403b800e07bc001802b0176006400488210066152421a804118823f6c407803a8083002433a80070eae1e9c5f3403b8a92395c84d8bcb0d461a045578b2d016a3254542864b00761bec37c89f90ada299a01dc4351e6a21c444887cd1e52299a019c007003e062200cc197000e00cc00c80090cea001c0cb87a71df200d2019c007032e29e400f8a71001219d43fd81ef14da182c0dd856514b6116c38186cb0f4e36d200fc007109e00246cb851d03dd00762c18b7b0afd00260198007000600ac0cb81e300121ffc00f811d156a03e41cc8163017e212400e85a114e64ea44f68a7918f63ad411381d11169007e001803303c6001c0158041003e2f2c7ed803b14a2294c7108b0b0a921b6c4b2872d010d00ee00381ef0066000c0f18041003e0024015803b0092039c25d404983de2a5c73989d90a922c2c84d8aa117961ffc5528ab7102628f415d83e3000a2a0405f9069061a27d495681d1094e1abc0fd842d058a01b2002c5490c16466c85895cd000900ee00f80330006078c0208009000e00ac0f7803b000e039c0b1821306c900ee7108fdb17960b8455b8adb1ce621a458585490e5a10fc63d880f02720b4c344887f0076220c4fb8b8b015d007e0cb80330012001c00f80e702c629dc1098dd2803f065c539804114ea1b6c0198a4914e2000c0f1800905c2001c01581ef104229e400f817b20360e0432e8c95292e18444098c46803f065c0038003005600cc0f18009008229c45248a7914e607bc4a88a750db610cc207804914da36d472f80550b62007c0a290fd065d01562648e7d23621dc40a6401f87c60aec52487ff10ee25cc35581d105f60c3405080bf13a20d4c0be80dd03ea007a024ca7314ea1b6c3ff81ef0c1645cc1f980a10d56074445a8e5e808300241708033000e07bc35180410092294454b8e5700ea212454040498082065c00380090d46000c01981e3005607bc02480e702c60152024c6a305c200ac0f780590f4e01245278869148e08f405140498f4e1c7c01581ef1fb638845e586a305c2208402484330b3a1704453890510262b6c84d8e570a923254093843f177a18246738e09041e01ca02cc05914aa295c4cd81790736445a02cc1ef17960124219800f15b5012635182e103de2a7472b884900ea2a1a020c197001200cc53981970006078c5248007008229e442680e70f3a0c4cab0404194e207bc00c804100e2116c436856914d901060e881eb0d2500666da81ee8013000c019800703de065c02c8009012600642d08ada803303e40738df703c600ac2c4811d156a1b040208a7505a229e45398a71283607bc72f8049003205ec1c09095059206bc031860d0a32197a031c5610bde228479280f505d901260f781450c2205d41da8c8721fa197ca7b87c701421aa422d858280330b4453c843314e22544241856100321d1c5788f15230a06bc2f7843d16fa11bc07a86ae80331a442d8801912e6197c02487d280831e9c33d8479066e160a004c0e703c600ac0f780ad00122adc0208fdb00c6294454b8a27154a2a8484d8e57192a0b4458585490bb217e44568813024e1acc053c37f058e529c321842f0ba5018e0208fdb156e38840318a4f213615244b2886b010f36fc495406395b604e40074041956e29c45248a1f14e629d453c8041081e018c168817b0ab6406c1c08663081632541da87c70f9217bc354918516fa22fa031c2d1008232542b886110032101c348855f0cc61f542db83ff08022cac164404987fe100408a400983c6039c056802b03de018c7ed8813161615240048a5114ae1cb43768940801307bc56d8549102600ac7ed87a70d4602b40738e570012289c5528a3d192a02d454080a710421c7c351864b1e6a021c438804905560ff424040b5992a1524305886d1ad242c4ae68e5080132b6c2a4909b1c4210fc09c8008814f02e457a40638cf61e9c3fd81e301ce02b40f78a711492287c5398df7102628d40318a6d1672021c1d48e091f0a453c68040878f4e2ce433d87fb055a443c680406381ce29e433d87a70ff607bc305886d08b601c436581d10d26107438583b314b611840314059800e065c01980590103013c0f7405980b2000c0198007005607bc0cb808100522f2c7ed8365101e00dc52a8a2b15462aa45858549156e0104710843f110502060f18db517962b6c407805514aa28ac5518a8505a203b202cc033000e07bc0cb804f0006) (ReplayFast.packedGroup 6 0x2a944af835500060fe401c8a15101600dc5ef814713f5001600292a5000a0004001802d00b6006c7c39391035e33345338ccb14ed016e3768355007201665cd800307f220248b49289128100b60028001000600b400d8f87272206bc2e58084805b001401c800706aa3e2c00186ed1736202c2f8808507f245a4007c941036e003a002c00500d62f7c405823100320232002c001000a00b401c400580d61bb41aa800100060fe40168b9b000a27940a389fe805b000c1c68f87033e0e1c1928f00800b001c0358f8b0dda0d540018b9b101617c41188019000a00b401dc08713c500b6376800307f225040da802d13ed006657480030cf6087c2f9829b00890006000836500024cac000805b0032001c5ef8001007601645ef880d13ce202c031922b0921018e2a0867b00c500ee701800307f203f451e894b1402319c4a040018002378c01d80010032001c081880914ee2a6c4ee808110160acc7218a8481032f7c033d2f5278500ee00083550032380c00183f90076257c5528aaf13f6285493d81b5132d00ee00c80010006040c00692a522d220244fc832913b9000608180011016027a019c3bd0005000600c8103014600ec00380190206035430a800100ce49dc53689ef0652274a000c0070032040c06a80a7000227647398a0e8003001c00c810317be0474701800106aa000c1fc808f014e00ec00380190206035430780330101029e01d80070032040c06a860f13da00cc76d868314e900ee00c81031016027c01d9536813f000c1c682b7018200542f98045045e0f2478084111fa500ee0038103023a00647018bdf00020d5400183f9014600ec04f80a7011e2762053cfb313de388c50440a3944e287c4ff89c90652279204fc0070032040c5ef811d01aa202c701800100060d541fc803b00660234040808f938e051c4e2408d95421dec9e8408181020ca4043cec90d062842040ce7313c500ee000800307f229cc50393a91281006600c8071256a01c40818007023a000c0428f8b010218549418dfb000e040c08e8071000602147c580810c1200ec40580ad101245a40438aa3005a2aa2043c5410072047438584790ea602847c0845d11ce005c40489dd165a036a040d28300e702b401c88091456277450983c3189633f42d18247128901c60358103000e1c62035c80b006d00ee0818003007601ac1a192b500db000c1ce82b71846118c335406b80760d940018007020600ec56b95030a8a0212004c80900122a8a031c8011a3d0176405803700b3155c90e404b8a8215f42c0806b00873e0422e403b800e040c405803726ea203451e8a3510d228ca01bc003071a00542f98ae927f20112019c5411a0500a64ef85af1539009e9db8dda804b3d3c001400d801a29ca00fc00301c24bca00ec003073a460200cd40b0005003653b8a07010a49c2004cc4314cd001e0018f4f0bbd001650f8a751db620343418a35010a27b2001c01f0012001c0068cf10286001400181ef032e2ad42e880371af1003600c80050b12002400381ef032e00349378757023a2ad436080bf003a0f4423a81a5033a2c2477884d9098900361b2800700321ffc0028197011e0aec08e8ab5001a02fc1b84019800a001c0f78197003200944098226804b00640048003000e07bc4278d931af2009400c8027000e213c00281ef032e017c3fe91af22ba0d6c4db40278012001c4278d93032e43840214019800600142c48009000e07bc0cb8019023a2ad436087fd01021d5c33b827f246254442b980a902be080487e8bfb255613141ca8397017a366426c81e1013e15fc09d8195004d00660048007109e365a002c0050012001c678814306e61d840738019000600ac05d81ef032e00a432a85d1099235e401b8db51fb62c2c02e880f058e048c54289f920ce11ac0d84029800a001c0f7800901ce2134407803b153500160018007005602ec00481ef032e00145248549086a00a450d880f14aa3bc40d782c706e6018c2834029832e000c003802b017600cc0f780051492152421a8a57192a2c2c00c8a530012203c52a87571de206bc16380550052141a020c643009100a60f7880f14aa0d541b9894d0052010452540298dc2419c23588bb0aa60432002c1970006001c01580bb00661954004868103de00a484d8e730106152421a804b00b21d5c33b8ef1035e31ec1638373171a01b40028063146e31644e580bf09b6174409b813d0392462a036c007000600ac05d8033001207bc0148549086a016477881af058e0dcc63d86770eae012c1708019015e28fc1008d2e80b3001c02587ff000600ac05d803303de00a42a4909b01062efc00486812272325402c86e1101e00145968a8506ca02fc15d83e3061a41a40e889f90d5e33b4216848709c5016600381ef00320172025c003000e00ac05d803303de00a42a484352136020c72b8fdb177e006400486811042016438f87570cee3bc402581af18f60b1c1b9837f00da01c40398005143201045104073992a0dfc72b82d10d6501c664a85492136020c7398a29016a192c0248f350b6101b60038003005602ec019800903de00a42a4843500322efc02c8ef1035e0b1c1bf837318f61d5c33b909b0106395c7ed8a2d1556290c168827f0d2e13ac0cc805280b3152484d80831cae39cc7ed9139192a0174370880f1456))) (q (q (ReplayFast.packedGroup 6 0x1e8200bc00115662a9c003801715621cf4136931b0135005e0008ab3154e1bb450b80070072258400183f9002e009c4fe4017800e0004553801700864c6c53d8031019a1c7c55986ed142e28bc01c8a9f12c2000c1fc8349006e291474690ef14d600840258a8909e60c847108aad0e1607a402680670e761d24472821f12f63f1c0298d7d00f606142038c5301423dea033c1170c961f32026c287198d012e0108a451d1a0d245598aa7153e25842de856d155a026c8cb80790e8e16c47e3807b17fa03fc0b680a1163619740fc8662808717c4018c00115661bb450b800700722a7c4b0800307f2055c53d931b1fb6426c04185490e5a204c4a0402da8ba026a00bc00113c2285c0038a9f1ce600460ab8a7a800300040088017005a074c40585f2805b00040088017005a000c4c492b4805b0044001801700360d141ce8001000e305c360880b007e12ac74081cf086a0b7c03d855126dd005e000880b002e4a0c01f932a802f00b400b8103101600440008007000600c4022804b01fa4bfc021880900ce4dc499487570099010e304804326d5019e3bd833f10560ea45ee81d1242e0c0c8c38a36809b0cfc10f91e1057a4ada025c001101600c4008803b0005010e2a08f38806300b400b8103101600440008007008603f4022803106c9010e00b880b0002007600e804506c90076001875703da12ac40d93f8802f0074941801d256a010c0168103000e005c00e880b002200040f284ab102e012c55a80930b42115c058404b8476202401c80ad1456284c4fc8a770df6012c30a8a850a82092c033404b8cb219741e18499093e1a42021c00307f2001c00b802d01e6040c360801d00860044066861b0c32202401c8a1313f229dc7268ee90cc6127c2bb4043901250ba00bc80b0022000c000803b003a4ad401c8103000e1b04056802d000600441a4801d101600040f280850956205c24281cb054614b40d28215002e20245098b0b2b764bd45158a671c9a2aa469387d30926186c414845e803b202c000803f26560004405803f0eae040c0088007003a03f497f937513ce089c50c80310086350c31e403580060dcc5d582c7089e0132018c03f0cee00d4519947722061c6c51b87ab0d761ae43d08541006100fe3ab8003095617cc01f401d80060d2400e803b84ee12aa00ec03700061d5c0f686770d8251dc31193750a4200ec00e93f9095500ee36b801704224b9c24a401180220004001803b038e0d2a01dc0110076202c95a80458576016411584aa8077001c08180110002202c002803b01fa4bfc5008b71139500ee014871100e23ae2014c4ab0be61154a34401d80062eac20b82c30982069478682148033275c5068b7114e100460089283020600440038029145a277c2c88a790002005450a801d13f6202c04f82b31486392455540158112006418a40118002040c008801510160d94001839d199201b415b841106d651649d284aa802b000c008839d000e000440584ab039e0ae45a14011800e040c08e8015005a012c3da80070206004400a804500ba01ac01d89fe80d74bc45b889dd2056276a02ec0b1143d012e404807314ed0116405801500020fd415f8364802b0044081800701fa000c00087571016380c25585f3007e279c50c801500874e8c994403f8cee0a6c261803e802b03f408e801525fe28044e58cfd011200660d78cc51de1005600a801880230004008801d85720072008c0070086025402280111f161ed40354011808a001c02180010a7e4ad494a800100220e82022c00700ba010e405800100e2001c021802d020604740358609008a202c000836503ca012c38888170945012e2e7804b102e17cc3f684550d3d01ae0408002808b00b402180070006011408e806b0c1e020695a8073010901ae000870500d601c60e584aa80d719d40c0869a808b200400080430a7a544495a40438002011402181cb0999010e00081570cee1d5c0038ef11d721c442e792d926661cc4287850d101615fc2a08042808b1d5c147848509ca1084022405b81fa0cac0a3402781fa051a000c0272506009c000880d000a290a013c05b0002009c15a80030696067c02c836480b7009c02d800100060d2c15a839d16d62ba40cf81c31612136c8db405b8002000c01390dd101617c400a809c80b3000c1e68ff2804f016c952880d0dda016c013916906560162013c05b00060004035836500b6009c00080070006342440585f110122aa4a078da7014207447cd406ba0fa4aca02dc05b265e0014000405b901a016c0038001004e1bb4016800500060cfc1fc894b140201ac19592c5128101ae51a822712960b840358a3f0ef6369c36c88e307f64dac51b882b07ca09bc1e3406b87f61b2451b91031465016e000800524d9009e0008027101a28f400292a4804f001c376805b00d6009c07e805880d7001c02d800110160d94001833d071a0f344758b070232514c184405b800e040c000800300e203f41678027258a4bfc4e58cfd140100161678002800300149958001000a4cba007c335000500060018001001e0d1400d839d000a001c93686c1101a28d45198ccb22ca326a016c0071f15003e003800500721bb45cd8f8b005a000c1fc880d1402003c51a402da4da00160029283000a2a940008003005a006c2268f8714d244c453c402d800a) (ReplayFast.packedGroup 6 0x9489c8003000200542f0802503de006c003805f0019001e0018001002a0094003401b8002005401280030bc221447c187fd0a4e18cc8ae83dd001a2f0c4db85890a0615fc6c880c2802b00040f7801b2272007c00d80010006001c00a401b803e0004001957d002a006a00fc0010056004400181ef07f21a8c11f8363012a182400f80210e76433ca7a81870bee221c5d0812f1fb644e48b980b50e92258a010c4bb101e125a00fc7fb00060d8c869885103de1e9c33d9057096a4e5c029401180060004428801107b21ffc00e82fd081a417c95d806f191a031200ec00317221ffc42883d91086143c00e801f28ea1ee47da842b053e0f54a738422803f000c428833d07b22e443ff88430a1e17d487e876f02ba11f41838c09084a06a439b84db17550076001833d172208fc0f580b2802300040f780112272006e000800310a207bc180802506b2170a008c003000221440078011002a00940068589003e3e0c3fe863322ba0f745e1857f136e178c0c880c2801b000400a8025000600ac0f7801b001a3f6c4078aa314562a145548e2116f249ac5bf80792a3100360068e5e803700940018f8307a60d9200acab7000207bc00a8b9d0036013c000801500722adc5ce801b005607bc6da909b0a92204c25d800307f221ac4a0401b8072000c015885103de0fe4180809506b2397c2e28e2105a6006c51086951451006e64a8b0b1ce63f6c02a801b16ee2a0c36c8048803715dc4bd807906f628fa00ac189000100460078001000607bc2f0823f06c6182456d8011002a1c2c56d8c41012a203c53b8a8526ba008438a4015812233ac2bc40118ff6000c1b190d310a21e9c581867b20ae1c2c029850b0191003e00080032afa001e0de8364800b035c4e7400180020044003800f000a000c1ce8a9f14f6426c03d87668023003c60b8004801f000c002800700022acc553800f21ba01ec0088a7b2636152a008c003069606bc86e839d158202646668ab10cfe2ba46bf824f04aa3bac0ac400f80022acc55386ed000a001c517801113fa0c7c0078a7b2636005400d8aad0136075c34187c50be607ec15c81af0d0a398200dc015000e0004007931b14f62a9c517801113fa0c7c55986ed000a2a7c001801d003627840138ab1254e32a4273843f056629ec4b08a8909e6455c10b40278002000c002801d0036278400a8007001e4c6c53d8aa7145e00444fe831f156625840318a891f6602ac5988e2122ae0a2c7bd80770d7900760038001001e005e98d88f114f500560038001001e4c6c53d8aa7145e00444fe831f1566001454f8961000621a484d8e2114d6152464a801b087e27848ab807f0e9e333400a8aad013601e436387490c22251200acab1145e27848038a8900f60d440018033205e0f3c0ce82ae801f17c40008a2f002227f455980050006003c5569291156211341a8400f8002001400a800f13c100560008a2f000e2a7c8038a890aaa03bc0024011800a00440018343073a50342554011800a000c1a18001000e2a7c0088a7b213601ec33582b706a100460008aa7000e2a7c5598003002227842d7809b0e7a069c5584011801e00160008007002200549678045002a00440008007259e0aec02c819f142e000c1c68005153e005c53d931b1ce615244f084350cf2093434f818b17a5005e0008157078900560028011003a00040038a9f142e0014008801514d61c4429f8a7b16e227840108064802b00045598003000e2a7c50b80050022137c55686e10b56164c544801513c234241a840159566148455681f512c2000c1fc8e731f8629ec0ab8ab100ae2bf49aa87d31e0a099a008c0050002001c5598a2f00222ac400a801713fa4b3c9488aad0cea009c38180290d3607142554027800e00040028011004e005400b92cf15662ac44fe8a2f0072285c2f8931b14f6000c37d80cd153e25841fc8a6b0a420d345ad80291a4e198c24c802d086a1104350897b035e4672016c48f0aa213dc04585768053205c0f24017802a009c0008011156228bc0028a17000e2a7c559896100060fe40fa801714f64c6c0148aad00ae1b84a49802d007629aa016c5210dc63c149aa8fdb110100a6001802706920014014802118c100a600b92470009009e0008a17000e2a7c4f080150be239cc53d40178be2005600083c500230014000800700061d5c33b8011259e00fc0ab8a7b2636152421a8ef118be067c26d8eeb0ba20f3c85540118022033400286770eae000450b8a2f0072001c54f800302ae29ec98d80150076055c01440159566258484d85490106325402a84350d321c4453584371ad20102008c005000228bc50b8007153e27842d7801500210016000800715662a9c016931b004e00045598aa70dda001c50b896100060fe4002805b13f900160008ab3154e001c0168a7b2636000c00b8005067e285c4b090ef14d60fec3648a890d2a2ab2016c005002e00045598aa7142e001c54f800302ae2ac439e8f7113fa00b453585ab013500b616d8095013500160038001153e285c4f0800514f60cb42d7802d154d00160038001153e27842d78ab3154e0014013cab10e7a026a002c001000e2a7c00b8aa71566001496785f1142e278419685af0dda258400181f502421454544886d22e6116c0508027155a465c23580a4804f47ac2cb811107ae)) (q (ReplayFast.packedGroup 5 0xc00081ef10a20014003893100a2002c28e40078006000400284d503de003c2e88137178e0d940028003026a0002002c003000221440f78007000a00340088019002a27ec5558a2d101e1a0c5578771005d0066001893110a20f643ff8585108651d46c482210e350056000802b0006001c4988005001a0cac008809503661a040f783f915b6006402e8fdb161639cc62080150c1600f45424019800200ac006832b000a001c0018851171a362401a871a80230004001885103de0c0489c80030002214418087fd005600341958007126200441ec8b910502088c91886450c8e426413c842706e62eac87084e511c211dc33c85750ff10046001800110a20c04015800d06560014003893103661a040f783f915b6017484d808b0112020c0088609002a3102008c3010ffa004200ac5a1192a152469395cd003500360008003000e24c40d981ef003a003400a8a2d153a2a1c53c86a51f52277c89c8003036621446c4802f21fa2eb410680ea802b00040038003126200740d9800d012a00e4340802b03de2b6c00a80190c16468a00cc6590a3e349c64a83f9003239cc7ed85491616310400dc65d00aa15dc0bf8f7b116222cc44e88ef1f7602da00cc08506c9005601c8003036600ac4288b8d1bd62eb2006c001000e003400189310366162408e86c1069205ac0a08bfc801b000c000885106021ff40068011aa360d92006c00300022144003893124620f6c14f8609060207bc00185950cba05b42298426800b00040018007126206cc015885103de434c11f8363000a0b841ec801d0b0a05140ae8269067e00642e48023012a1a8c0068075204d00363048a6d1cc61594381845b19dd00160008007001a07bc89c80030002001c0d9893121a608fc1b1801107ba0012008c1ef00a63ed42858543252d001600081ef0056000c00381b3126208fc1b18609001a2b6c04a86590a3e1974056885121a61fec0088005019a1a8c34083f910861dc47da81451b6a3f6c05a897b13de2a141788290800b182404a8675069e35bc69380050cba1c0c0b6864104d10046001800106c6182400381b3047e24c404a86750ff6434c42887050c8254fc029815d002211f487084270416081c34e8c3d086a116c2a495c68023000c4288d86801b000c42887a7005d001e000800310a2001c00680110c0a0d92008c011001a000c000800717221ffc42883d91086143c3b8802b03de3ffc2fa957d15ee0d6456c8015152e29cc73989d8802b00542e480230e2e300422d8cef0aba035200aca9914ea39cc4ed400d8002000c0038b910ffe21441ec88430a1e178411f876f1235001e00081ef002a) (q (ReplayFast.packedGroup 4 0x21fa007c00310b61d8400783650006216c14b400f976e000a006c0030002003c006838d079a23ac15d800b1c0e454c2bd811e801f000c000885b001a0f3447582bb00b20e24007833f20e24c3a006c3650013000c00080e7001201a424e40078002000c003800d0026009400b83c480270004003800d03de00941e2800a800f00340018001000e004c54480158706039c1b240138002003400480130006005400bc38306c90056000800d00120f14009c003000e30dc0df80e7021629ec50b8a9f155a110c9e0892f0d8a29aa006c80b0013002c00040078002002404b80068013082400140078002000c61b80130002004400180070d8a005c00080071016000c030885b03d9001e00980070002004408e8009001a005439d8bf5024a006450b8aa714f62ab436d89648033000400880070026002400680150ed2133200ac00305521c4c42d8c0d1756011c3df9083050656ca006c00305521c4c42d8c0d16e900260008011001a00544058e050006000442d81ed0e76002200ac0030002216c3a8813e8027000c0008015186e004a00ac00303220d2429540138002000c224801103e60032008c0130005003e001838d05a9003650b8a7b05fe033a003c0010006001c11f84590017000c42d81ed0ed212aa003c00310b61e543a8928c8003) (ReplayFast.packedGroup 3 0x800916ba000c0028001000e06fc1b240078006216c03e4005800a003c0028003186e00140058005000600540088003001a00e400383f910162a9c5448961142e27f46ff8a7b036a4b7c24e844706aa24ac3444011800a004456d8013002e4c6c36085a11f92381200bc013000a00444058a7b078a3f24478401395b6001400887c1001a00e40038e2908b21c7c00985a1012625445038a7313da29d47b893a903ae219c87f909509a645e4096887e8027003401c80050022116438f80071c521f045ce880b154e285c4fe8a7b155a3f6c7108d05232e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173255 : (runProg 6 (evenMask 217) (s2173255,get4 s2173255 0) p2173255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h58 h59 h60 h61 h64 h81 h110 h122 h125 h126 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2173255 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3039 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z976 u148 148),Z4049,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1601,(R u126 (R u110 Z2371 110) 126)⟩,⟨⟨Z428,Z3376,Z428,Z428⟩,⟨(R u71 Z1155 71),Z4125,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1798 u67 67) u97 97),Z2541⟩,⟨⟨Z578,Z3649,Z578,Z578⟩,Z1368,(R u71 Z1993 71),Z2674⟩,⟨⟨Z761,Z3971,Z761,Z761⟩,Z1493,Z2219,Z2814⟩⟩,⟨⟨⟨Z187,Z3211,Z187,Z187⟩,⟨Z1004,Z4067,Z1004,Z1004⟩,Z1634,Z2395⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,⟨Z1196,Z4147,Z1196,Z1196⟩,Z1834,(R Z2593 u122 122)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3811,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R u60 Z1385 60),Z2028,(R u61 Z2702 61)⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z3993,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,(R u126 Z1523 126),(R u60 Z2235 60),Z2839⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3258 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4085,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1704,Z2422⟩,⟨⟨Z519,Z3496,Z519,Z519⟩,Z1269,Z1886,Z2629⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3900,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1409,(R u121 Z2102 121),Z2757⟩,⟨⟨(R u81 Z875 81),Z4013,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1547,Z2262,Z2859⟩⟩,⟨⟨⟨Z315,(R Z3315 u124 124),Z315,Z315⟩,⟨Z1105,Z4105,Z1105,Z1105⟩,Z1751,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z554,Z3603,Z554,Z554⟩,Z1322,(R u110 (R u70 Z1946 70) 110),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z726 71),Z3937,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1460,Z2170,(R u126 Z2790 126)⟩,⟨⟨(R u81 Z925 81),Z4031,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1572,Z2313,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u61 (R u57 Z3116 57) 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z986,Z4053,Z986,Z986⟩,(R (R Z1612 u64 64) u160 160),Z2382⟩,⟨⟨Z437,Z3384,Z437,Z437⟩,⟨Z1168,Z4131,Z1168,Z1168⟩,Z1804,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z583,Z3668,Z583,Z583⟩,Z1372,(R u71 Z2000 71),Z2680⟩,⟨⟨Z775,Z3981,Z775,Z775⟩,Z1509,Z2223,Z2819⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3231,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z4071,Z1034,Z1034⟩,Z1638,Z2406⟩,⟨⟨Z481,Z3443,Z481,Z481⟩,⟨Z1207,Z4153,Z1207,Z1207⟩,Z1841,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z3823,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,Z2042,Z2730⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z3997,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1534,(R u60 Z2239 60),Z2844⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3262,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z4091,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1715,Z2429⟩,⟨⟨(R Z525 u67 67),Z3505,(R Z525 u67 67),(R Z525 u67 67)⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z1905,Z2640⟩,⟨⟨(R u7 Z691 7),Z3909,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1418,(R (R (R (R Z2138 u41 41) u46 46) u58 58) u170 170),Z2766⟩,⟨⟨Z882,Z4017,Z882,Z882⟩,Z1558,(R Z2272 u124 124),Z2875⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3320,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),Z4109,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1758,(R u110 Z2465 110)⟩,⟨⟨Z561,Z3612,Z561,Z561⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u110 (R u70 Z1951 70) 110),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z732 71),Z3947,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),(R (R (R Z2194 u41 41) u59 59) u171 171),(R u126 Z2794 126)⟩,⟨⟨Z931,Z4035,Z931,Z931⟩,Z1578,(R u110 Z2357 110),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 (R u57 Z3123 57) 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z993,Z4057,Z993,Z993⟩,Z1620,Z2386⟩,⟨⟨Z446,Z3390,Z446,Z446⟩,⟨Z1176,Z4135,Z1176,Z1176⟩,(R Z1823 u164 164),Z2571⟩,⟨⟨(R Z602 u5 5),Z3692,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1376,Z2005,Z2689⟩,⟨⟨Z784,Z3985,Z784,Z784⟩,Z1513,Z2227,Z2830⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3244,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u81 Z1041 81),Z4077,(R u81 Z1041 81),(R u81 Z1041 81)⟩,(R u1 Z1653 1),Z2413⟩,⟨⟨Z490,Z3469,Z490,Z490⟩,⟨Z1214,Z4161,Z1214,Z1214⟩,Z1849,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),Z3865,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u60 Z1393 60),Z2049,(R Z2747 u125 125)⟩,⟨⟨Z856,Z4001,Z856,Z856⟩,Z1538,(R u60 Z2243 60),Z2849⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u126 Z3294 126),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1091 70),Z4095,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1733,Z2433⟩,⟨⟨Z530,Z3524,Z530,Z530⟩,Z1297,(R u6 Z1921 6),Z2644⟩,⟨⟨(R u7 Z704 7),Z3917,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1426 u124 124),(R (R (R Z2143 u46 46) u58 58) u170 170),(R u126 Z2781 126)⟩,⟨⟨Z898,Z4021,Z898,Z898⟩,Z1563,Z2276,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3327,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1129 7),Z4115,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1769,(R u110 Z2477 110)⟩,⟨⟨Z567,Z3635,Z567,Z567⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u7 Z1968 7),Z2660⟩,⟨⟨Z745,Z3955,Z745,Z745⟩,(R Z1480 u125 125),Z2203,Z2806⟩,⟨⟨(R u81 Z939 81),Z4039,(R u81 Z939 81),(R u81 Z939 81)⟩,Z1583,(R u126 (R u110 Z2361 110) 126),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u126 Z3199 126),Z161,Z161⟩,⟨Z1000,Z4063,Z1000,Z1000⟩,Z1629,Z2390⟩,⟨⟨Z466,Z3417,Z466,Z466⟩,⟨Z1186,Z4141,Z1186,Z1186⟩,Z1828,(R Z2588 u122 122)⟩,⟨⟨Z616,Z3754,Z616,Z616⟩,Z1380,Z2019,(R Z2697 u124 124)⟩,⟨⟨Z790,Z3989,Z790,Z790⟩,Z1518,(R u60 Z2231 60),Z2835⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3254,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1054 u69 69),Z4081,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1696,Z2418⟩,⟨⟨Z500,Z3488,Z500,Z500⟩,(R u121 (R u81 Z1251 81) 121),(R Z1874 u5 5),Z2625⟩,⟨⟨(R u70 Z670 70),Z3870,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,Z2060,(R Z2752 u125 125)⟩,⟨⟨(R Z866 u17 17),Z4005,(R Z866 u17 17),(R Z866 u17 17)⟩,Z1543,Z2254,Z2855⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u126 Z3304 126),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1099 70),Z4101,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1744 u66 66) u97 97),(R (R (R Z2456 u46 46) u64 64) u176 176)⟩,⟨⟨(R Z550 u140 140),Z3548,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1318 u122 122),(R u70 Z1938 70),Z2648⟩,⟨⟨(R u71 Z717 71),Z3925,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u61 Z1443 61),(R u110 Z2154 110),Z2785⟩,⟨⟨Z916,Z4025,Z916,Z916⟩,Z1567,(R u110 Z2306 110),Z2888⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3353,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u71 Z1146 71),Z4119,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1780,(R u121 (R u81 Z2523 81) 121)⟩,⟨⟨Z574,Z3642,Z574,Z574⟩,Z1359,(R u7 Z1977 7),(R u60 Z2664 60)⟩,⟨⟨Z752,Z3963,Z752,Z752⟩,Z1484,Z2214,Z2810⟩,⟨⟨Z963,Z4043,Z963,Z963⟩,Z1587,(R u110 Z2366 110),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3040 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z977 u148 148),Z4050,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1609 u64 64) u160 160),(R u126 (R u110 Z2372 110) 126)⟩,⟨⟨Z431,Z3378,Z431,Z431⟩,⟨(R u71 Z1156 71),Z4126,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,Z2557⟩,⟨⟨Z579,Z3651,Z579,Z579⟩,Z1369,(R u71 Z1994 71),Z2676⟩,⟨⟨Z763,Z3977,Z763,Z763⟩,(R Z1505 u62 62),Z2220,Z2815⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u61 Z3225 61),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1025 u5 5) u17 17),Z4068,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1635,Z2399⟩,⟨⟨Z477,Z3427,Z477,Z477⟩,⟨Z1200,Z4148,Z1200,Z1200⟩,Z1835,Z2594⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3816,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1386,Z2033,(R u61 Z2714 61)⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z3994,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,(R u126 Z1525 126),Z2236,Z2840⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3259 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1071 6),Z4086,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1705,Z2424⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3498,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1283,Z1892,Z2630⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3903,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1412,(R (R Z2112 u73 73) u97 97),Z2759⟩,⟨⟨(R u81 Z876 81),Z4014,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1552,Z2264,Z2862⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3317,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1110,Z4106,Z1110,Z1110⟩,Z1752,(R (R (R Z2461 u46 46) u64 64) u176 176)⟩,⟨⟨Z555,Z3608,Z555,Z555⟩,Z1327,(R u70 Z1947 70),Z2653⟩,⟨⟨(R u71 Z727 71),Z3940,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,Z2188,Z2791⟩,⟨⟨(R u81 Z926 81),Z4032,(R u81 Z926 81),(R u81 Z926 81)⟩,Z1573,Z2315,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u61 (R u57 Z3117 57) 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z988,Z4054,Z988,Z988⟩,(R (R Z1613 u64 64) u160 160),Z2383⟩,⟨⟨Z440,Z3385,Z440,Z440⟩,⟨Z1170,Z4132,Z1170,Z1170⟩,Z1806,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z586,Z3670,Z586,Z586⟩,Z1373,(R u71 Z2002 71),Z2683⟩,⟨⟨Z777,Z3982,Z777,Z777⟩,Z1510,Z2224,Z2823⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u81 Z1035 81),Z4072,(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1639,Z2408⟩,⟨⟨Z484,Z3445,Z484,Z484⟩,⟨Z1210,Z4154,Z1210,Z1210⟩,Z1846,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z3824,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u60 Z1390 60),Z2043,Z2738⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z3998,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1535,(R u60 Z2240 60),Z2845⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3263 u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4092,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1716,Z2430⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3517,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u6 Z1909 6),Z2641⟩,⟨⟨(R u7 Z694 7),Z3911,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1423 u124 124),(R (R (R (R Z2140 u41 41) u46 46) u58 58) u170 170),(R Z2777 u62 62)⟩,⟨⟨Z884,Z4018,Z884,Z884⟩,Z1560,(R Z2273 u124 124),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3321,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1120 7),Z4112,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1760,Z2470⟩,⟨⟨Z562,Z3613,Z562,Z562⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z1958,Z2657⟩,⟨⟨Z735,Z3949,Z735,Z735⟩,(R Z1477 u125 125),(R (R Z2195 u59 59) u171 171),(R u126 Z2796 126)⟩,⟨⟨Z933,Z4036,Z933,Z933⟩,Z1579,(R u126 (R u110 Z2358 110) 126),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u61 (R u57 Z3124 57) 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z995,Z4058,Z995,Z995⟩,Z1623,Z2387⟩,⟨⟨Z459,Z3412,Z459,Z459⟩,⟨Z1178,Z4136,Z1178,Z1178⟩,(R Z1824 u164 164),Z2579⟩,⟨⟨(R Z604 u5 5),Z3696,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1377,Z2011,Z2692⟩,⟨⟨Z786,Z3986,Z786,Z786⟩,(R u126 Z1514 126),Z2228,Z2832⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3245,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u81 Z1043 81),Z4078,(R u81 Z1043 81),(R u81 Z1043 81)⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2414⟩,⟨⟨Z493,Z3470,Z493,Z493⟩,⟨Z1215,Z4164,Z1215,Z1215⟩,Z1850,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3866,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u60 Z1394 60),Z2051,(R Z2748 u125 125)⟩,⟨⟨Z858,Z4002,Z858,Z858⟩,Z1539,Z2250,Z2850⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3298,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1093 70),Z4096,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1736,Z2434⟩,⟨⟨Z532,Z3545,Z532,Z532⟩,Z1298,(R u6 Z1924 6),Z2645⟩,⟨⟨(R u7 Z706 7),Z3919,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1427 u124 124),(R u110 Z2144 110),Z2782⟩,⟨⟨Z903,Z4022,Z903,Z903⟩,Z1564,(R (R (R Z2298 u41 41) u46 46) u173 173),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3328,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1130 7),Z4116,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1772,Z2486⟩,⟨⟨Z568,Z3637,Z568,Z568⟩,Z1351,(R u7 Z1971 7),(R u60 Z2661 60)⟩,⟨⟨Z746,Z3957,Z746,Z746⟩,Z1481,Z2206,Z2807⟩,⟨⟨Z942,Z4040,Z942,Z942⟩,Z1584,(R u110 Z2362 110),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨Z162,(R u126 (R u110 Z3200 110) 126),Z162,Z162⟩,⟨Z1001,Z4064,Z1001,Z1001⟩,Z1631,Z2392⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3420,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨Z1187,Z4142,Z1187,Z1187⟩,Z1829,(R Z2589 u122 122)⟩,⟨⟨Z622,Z3756,Z622,Z622⟩,Z1381,Z2022,(R Z2698 u124 124)⟩,⟨⟨Z791,Z3990,Z791,Z791⟩,Z1519,Z2232,Z2836⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3255,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z4082,Z1057,Z1057⟩,Z1698,Z2419⟩,⟨⟨Z506,Z3489,Z506,Z506⟩,(R u121 Z1255 121),(R Z1875 u5 5),Z2626⟩,⟨⟨(R u70 Z673 70),Z3871,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,Z2061,Z2753⟩,⟨⟨(R Z868 u17 17),Z4006,(R Z868 u17 17),(R Z868 u17 17)⟩,Z1544,Z2256,Z2856⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u126 Z3305 126),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1100 70),Z4102,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,(R (R Z2457 u46 46) u176 176)⟩,⟨⟨(R Z551 u140 140),Z3550,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1319 u122 122),(R u110 (R u70 Z1940 70) 110),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z720 71),Z3927,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u61 Z1444 61),(R u110 Z2156 110),Z2786⟩,⟨⟨(R Z919 u17 17),Z4026,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1569,(R u110 Z2307 110),Z2889⟩⟩,⟨⟨⟨Z421,Z3372,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4122,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1789,(R u121 Z2525 121)⟩,⟨⟨Z575,Z3644,Z575,Z575⟩,Z1360,(R u7 Z1978 7),(R u60 Z2665 60)⟩,⟨⟨Z755,Z3965,Z755,Z755⟩,Z1486,Z2216,Z2811⟩,⟨⟨(R Z973 u148 148),Z4044,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1589,(R u126 (R u110 Z2367 110) 126),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u121 Z3041 121),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z979,Z4051,Z979,Z979⟩,(R (R Z1610 u64 64) u160 160),(R u126 (R u110 Z2374 110) 126)⟩,⟨⟨Z433,Z3380,Z433,Z433⟩,⟨Z1158,Z4127,Z1158,Z1158⟩,Z1800,Z2560⟩,⟨⟨Z580,Z3661,Z580,Z580⟩,Z1370,(R u71 Z1997 71),Z2677⟩,⟨⟨Z771,Z3979,Z771,Z771⟩,(R Z1506 u62 62),Z2221,Z2817⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u61 Z3226 61),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1027 u5 5) u17 17),Z4069,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z1636,Z2401⟩,⟨⟨Z478,Z3430,Z478,Z478⟩,⟨Z1202,Z4149,Z1202,Z1202⟩,Z1837,Z2604⟩,⟨⟨Z633,Z3817,Z633,Z633⟩,Z1387,Z2034,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z3995,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,(R u126 Z1526 126),(R u60 Z2237 60),Z2841⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R Z3260 u125 125),(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1707,Z2425⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3500,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1286,(R (R Z1900 u69 69) u97 97),Z2632⟩,⟨⟨Z686,Z3905,Z686,Z686⟩,Z1413,Z2117,Z2760⟩,⟨⟨(R u81 Z878 81),Z4015,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1553,Z2267,Z2863⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3318,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1113 7),Z4107,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,(R u110 Z2462 110)⟩,⟨⟨Z556,Z3610,Z556,Z556⟩,Z1328,(R u110 (R u70 Z1949 70) 110),Z2654⟩,⟨⟨(R u71 Z729 71),Z3943,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2792⟩,⟨⟨(R u81 Z928 81),Z4033,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1575,(R Z2328 u125 125),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u61 (R u57 Z3118 57) 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z990,Z4055,Z990,Z990⟩,Z1614,Z2384⟩,⟨⟨Z442,Z3386,Z442,Z442⟩,⟨Z1172,Z4133,Z1172,Z1172⟩,Z1812,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z587,Z3689,Z587,Z587⟩,Z1374,(R u71 Z2003 71),Z2685⟩,⟨⟨Z778,Z3983,Z778,Z778⟩,(R u126 Z1511 126),Z2225,Z2824⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3242,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u81 Z1037 81),Z4073,(R u81 Z1037 81),(R u81 Z1037 81)⟩,(R u1 Z1644 1),Z2409⟩,⟨⟨Z486,Z3446,Z486,Z486⟩,⟨Z1212,Z4157,Z1212,Z1212⟩,Z1847,(R (R Z2617 u49 49) u179 179)⟩,⟨⟨(R u6 Z650 6),Z3825,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u60 Z1391 60),Z2045,Z2739⟩,⟨⟨(R u81 Z840 81),Z3999,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1536,Z2241,Z2846⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u126 Z3292 126),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z4093,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,Z2431⟩,⟨⟨Z527,Z3519,Z527,Z527⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u6 Z1912 6),Z2642⟩,⟨⟨(R u7 Z695 7),Z3913,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1424 u124 124),(R (R (R Z2141 u41 41) u58 58) u170 170),(R Z2778 u62 62)⟩,⟨⟨Z886,Z4019,Z886,Z886⟩,Z1561,(R Z2274 u124 124),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3322,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1122 7),Z4113,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1763,Z2471⟩,⟨⟨Z563,Z3632,Z563,Z563⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u7 Z1965 7),(R u60 Z2658 60)⟩,⟨⟨Z739,Z3951,Z739,Z739⟩,(R Z1478 u125 125),(R (R (R Z2196 u41 41) u59 59) u171 171),(R u126 Z2797 126)⟩,⟨⟨(R u81 Z935 81),Z4037,(R u81 Z935 81),(R u81 Z935 81)⟩,Z1581,(R u110 Z2359 110),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u61 Z3129 61) u62 62),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4059,Z998,Z998⟩,Z1626,Z2388⟩,⟨⟨Z460,Z3413,Z460,Z460⟩,⟨Z1181,Z4139,Z1181,Z1181⟩,(R Z1825 u164 164),Z2580⟩,⟨⟨Z609,Z3752,Z609,Z609⟩,Z1378,Z2013,(R Z2694 u124 124)⟩,⟨⟨Z787,Z3987,Z787,Z787⟩,(R u126 Z1516 126),(R u60 Z2229 60),Z2833⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3246,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1045,Z4079,Z1045,Z1045⟩,Z1693,Z2415⟩,⟨⟨Z495,Z3471,Z495,Z495⟩,(R u121 Z1246 121),Z1851,Z2621⟩,⟨⟨(R u70 Z667 70),Z3867,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u60 Z1395 60),Z2054,(R Z2750 u125 125)⟩,⟨⟨Z860,Z4003,Z860,Z860⟩,Z1540,Z2251,Z2853⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3299,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z4097,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1741 u66 66) u97 97),Z2435⟩,⟨⟨Z538,Z3546,Z538,Z538⟩,Z1307,(R (R Z1926 u46 46) u166 166),Z2646⟩,⟨⟨(R Z709 u143 143),Z3921,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1428,(R u110 Z2148 110),Z2783⟩,⟨⟨Z905,Z4023,Z905,Z905⟩,Z1565,(R u110 Z2303 110),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3351,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1139 71),Z4117,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,(R u121 Z2516 121)⟩,⟨⟨Z569,Z3639,Z569,Z569⟩,Z1353,(R u7 Z1973 7),(R u60 Z2662 60)⟩,⟨⟨Z749,Z3959,Z749,Z749⟩,Z1482,Z2209,Z2808⟩,⟨⟨Z951,Z4041,Z951,Z951⟩,Z1585,(R u126 (R u110 Z2363 110) 126),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨Z163,(R u126 (R u110 Z3204 110) 126),Z163,Z163⟩,⟨Z1002,Z4065,Z1002,Z1002⟩,Z1632,Z2393⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3422,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨Z1191,Z4143,Z1191,Z1191⟩,Z1831,(R Z2591 u122 122)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3757,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u60 Z1382 60),Z2023,(R Z2699 u124 124)⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z3991,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,(R u126 Z1520 126),(R u60 Z2233 60),Z2837⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3256,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1060 6),Z4083,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1699,Z2420⟩,⟨⟨Z507,Z3491,Z507,Z507⟩,(R u121 (R u81 Z1257 81) 121),(R Z1876 u5 5),Z2627⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3895,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1406,(R u121 Z2093 121),Z2754⟩,⟨⟨(R u81 Z872 81),Z4007,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1545,Z2258,Z2857⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u126 Z3306 126),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1102 70),Z4103,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,(R (R (R Z2458 u46 46) u64 64) u176 176)⟩,⟨⟨(R Z552 u140 140),Z3599,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1320 u122 122),(R u70 Z1941 70),Z2650⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1449 u25 25) u157 157),(R u110 Z2161 110),(R u126 Z2787 126)⟩,⟨⟨(R Z921 u17 17),Z4027,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1570,(R u110 Z2309 110),Z2890⟩⟩,⟨⟨⟨Z424,Z3373,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4123,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1794 u67 67) u97 97),(R u121 (R u81 Z2529 81) 121)⟩,⟨⟨Z576,Z3645,Z576,Z576⟩,Z1362,(R u71 Z1988 71),Z2666⟩,⟨⟨Z758,Z3967,Z758,Z758⟩,Z1487,Z2217,Z2812⟩,⟨⟨(R Z974 u148 148),Z4047,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1590,(R u110 Z2368 110),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3050 u124 124),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z982,Z4052,Z982,Z982⟩,(R (R Z1611 u64 64) u160 160),(R u110 Z2377 110)⟩,⟨⟨Z434,Z3382,Z434,Z434⟩,⟨Z1163,Z4128,Z1163,Z1163⟩,Z1803,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z581,Z3663,Z581,Z581⟩,Z1371,(R u71 Z1999 71),Z2679⟩,⟨⟨Z772,Z3980,Z772,Z772⟩,Z1508,Z2222,Z2818⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u61 Z3227 61),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1032,Z4070,Z1032,Z1032⟩,Z1637,Z2404⟩,⟨⟨Z480,Z3441,Z480,Z480⟩,⟨Z1204,Z4152,Z1204,Z1204⟩,Z1839,Z2613⟩,⟨⟨(R u6 Z638 6),Z3820,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u60 Z1388 60),Z2038,Z2729⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z3996,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1528,Z2238,Z2843⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3261 u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z4090,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2427⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3501,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R Z1901 u69 69) u97 97),Z2639⟩,⟨⟨(R u7 Z688 7),Z3907,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1415,Z2132,Z2765⟩,⟨⟨(R u81 Z880 81),Z4016,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1555,(R Z2270 u124 124),Z2869⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3319,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),Z4108,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1757,(R u110 Z2464 110)⟩,⟨⟨Z557,Z3611,Z557,Z557⟩,Z1339,(R u70 Z1950 70),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z730 71),Z3945,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R (R (R Z2193 u41 41) u59 59) u171 171),(R u126 Z2793 126)⟩,⟨⟨Z929,Z4034,Z929,Z929⟩,Z1576,(R u110 Z2356 110),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 (R u57 Z3122 57) 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,Z4056,Z992,Z992⟩,Z1617,Z2385⟩,⟨⟨Z443,Z3388,Z443,Z443⟩,⟨Z1174,Z4134,Z1174,Z1174⟩,(R Z1820 u164 164),Z2570⟩,⟨⟨(R Z601 u5 5),Z3690,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R u71 Z2004 71),Z2686⟩,⟨⟨Z781,Z3984,Z781,Z781⟩,Z1512,(R u60 Z2226 60),Z2829⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3243,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1039,Z4076,Z1039,Z1039⟩,(R u1 Z1647 1),Z2411⟩,⟨⟨Z487,Z3449,Z487,Z487⟩,⟨Z1213,Z4158,Z1213,Z1213⟩,Z1848,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z3854,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,Z1392,Z2048,Z2742⟩,⟨⟨Z845,Z4000,Z845,Z845⟩,Z1537,(R u60 Z2242 60),Z2847⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u126 Z3293 126),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1089 70),Z4094,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,Z2432⟩,⟨⟨Z528,Z3521,Z528,Z528⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1918 6),Z2643⟩,⟨⟨(R u7 Z703 7),Z3915,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1425 u124 124),(R (R (R (R Z2142 u41 41) u46 46) u58 58) u170 170),Z2780⟩,⟨⟨Z889,Z4020,Z889,Z889⟩,Z1562,(R Z2275 u124 124),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3323,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),Z4114,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1768,(R u110 Z2473 110)⟩,⟨⟨Z564,Z3633,Z564,Z564⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1967 7),Z2659⟩,⟨⟨Z743,Z3953,Z743,Z743⟩,(R Z1479 u125 125),Z2200,Z2802⟩,⟨⟨(R u81 Z937 81),Z4038,(R u81 Z937 81),(R u81 Z937 81)⟩,Z1582,(R u110 Z2360 110),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u126 (R u110 Z3198 110) 126),Z141,Z141⟩,⟨Z999,Z4062,Z999,Z999⟩,Z1628,Z2389⟩,⟨⟨Z463,Z3415,Z463,Z463⟩,⟨Z1184,Z4140,Z1184,Z1184⟩,Z1827,Z2583⟩,⟨⟨Z610,Z3753,Z610,Z610⟩,(R u60 Z1379 60),Z2016,(R Z2695 u124 124)⟩,⟨⟨Z789,Z3988,Z789,Z789⟩,(R u126 Z1517 126),Z2230,Z2834⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3247,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u81 Z1048 81),Z4080,(R u81 Z1048 81),(R u81 Z1048 81)⟩,Z1695,Z2416⟩,⟨⟨Z496,Z3472,Z496,Z496⟩,(R u121 Z1249 121),Z1852,Z2623⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3868,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1402,Z2059,(R Z2751 u125 125)⟩,⟨⟨Z863,Z4004,Z863,Z863⟩,Z1541,Z2253,Z2854⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3300,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),Z4098,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1742 u66 66) u97 97),Z2444⟩,⟨⟨(R Z548 u140 140),Z3547,(R Z548 u140 140),(R Z548 u140 140)⟩,(R Z1317 u122 122),(R u70 Z1935 70),Z2647⟩,⟨⟨(R u71 Z714 71),Z3923,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u61 Z1432 61),(R u110 Z2150 110),(R u126 Z2784 126)⟩,⟨⟨Z907,Z4024,Z907,Z907⟩,Z1566,(R u110 Z2304 110),Z2886⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3352,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1144 71),Z4118,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,(R u121 Z2519 121)⟩,⟨⟨Z573,Z3641,Z573,Z573⟩,Z1354,(R u7 Z1976 7),Z2663⟩,⟨⟨Z751,Z3961,Z751,Z751⟩,Z1483,Z2211,Z2809⟩,⟨⟨Z952,Z4042,Z952,Z952⟩,Z1586,(R u126 (R u110 Z2365 110) 126),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨Z164,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z164,Z164⟩,⟨Z1003,Z4066,Z1003,Z1003⟩,Z1633,Z2394⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3424,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1194,Z4146,Z1194,Z1194⟩,Z1833,(R Z2592 u122 122)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3810,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u60 Z1384 60),Z2025,Z2700⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3992,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,(R u126 Z1522 126),Z2234,Z2838⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4084,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1701,Z2421⟩,⟨⟨Z510,Z3495,Z510,Z510⟩,(R u121 (R u81 Z1260 81) 121),Z1881,Z2628⟩,⟨⟨(R u70 Z676 70),Z3899,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1407,(R u121 Z2096 121),Z2756⟩,⟨⟨(R u81 Z873 81),Z4008,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1546,Z2260,Z2858⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3310,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u70 Z1103 70),Z4104,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R Z553 u140 140),Z3602,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1321 u122 122),(R u70 Z1944 70),Z2651⟩,⟨⟨(R u71 Z723 71),Z3931,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,(R Z2167 u122 122),(R u126 Z2788 126)⟩,⟨⟨(R Z924 u17 17),Z4028,(R Z924 u17 17),(R Z924 u17 17)⟩,Z1571,(R u110 Z2311 110),Z2896⟩⟩,⟨⟨⟨Z425,Z3375,Z425,Z425⟩,⟨(R u71 Z1153 71),Z4124,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1795 u67 67) u97 97),(R u121 (R u81 Z2532 81) 121)⟩,⟨⟨Z577,Z3647,Z577,Z577⟩,Z1365,(R u71 Z1991 71),(R u60 Z2667 60)⟩,⟨⟨Z760,Z3969,Z760,Z760⟩,Z1492,Z2218,Z2813⟩,⟨⟨(R Z975 u148 148),Z4048,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1595,(R u126 (R u110 Z2369 110) 126),(R u121 Z3038 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173255 ok2173255)
