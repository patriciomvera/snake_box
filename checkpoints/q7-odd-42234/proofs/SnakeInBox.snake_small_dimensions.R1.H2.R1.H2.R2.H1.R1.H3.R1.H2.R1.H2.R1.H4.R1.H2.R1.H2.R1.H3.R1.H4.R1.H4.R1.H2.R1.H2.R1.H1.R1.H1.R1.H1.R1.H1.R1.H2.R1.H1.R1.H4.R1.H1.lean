import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (node (lf 129204361715875) (lf 12482723880) (lf 129204361715875) (lf 129204361715875)) (lf 113812943986883) (lf 140202699579599)) (node (node (lf 270353) (lf 3342673) (lf 270353) (lf 270353)) (node (lf 3557187619) (lf 131955623329876) (lf 3557187619) (lf 3557187619)) (lf 13758980293) (lf 131407277777063)) (node (node (lf 972865490711134344) (lf 3539325) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015911276715) (lf 8043744303020015894674) (lf 9298240007368016167084)) (node (node (lf 12953329823) (lf 14630469639) (lf 12953329823) (lf 12953329823)) (lf 140200551866543) (lf 122610379350219) (lf 1728691))) (node (node (node (lf 565253) (lf 3277089) (lf 565253) (lf 565253)) (node (lf 7315365933) (lf 116560312827956) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154308) (lf 122060287901856)) (node (node (lf 10403111059) (lf 3211615) (lf 10403111059) (lf 10403111059)) (node (lf 11363464594523139899412) (lf 136354072559706) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989323) (lf 132506789388489)) (node (node (lf 102815008776339) (lf 1089576) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311925) (lf 990909030104334484) (lf 140203907735783)) (node (node (lf 11476983971) (lf 10200743953) (lf 11476983971) (lf 11476983971)) (lf 106115624206496) (lf 68725718605909) (lf 16712007896))) (node (node (node (lf 684626317392527492) (lf 3408183) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443769540) (lf 15772442819)) (node (node (lf 117108525670547) (lf 3539303) (lf 117108525670547) (lf 117108525670547)) (node (lf 434201) (lf 16913350780) (lf 434201) (lf 434201)) (lf 1712209) (lf 129207851638955)) (node (node (lf 12684861595) (lf 15301910628) (lf 12684861595) (lf 12684861595)) (lf 106115557138589) (lf 9076798002144061472918) (lf 9372026984762097385646)) (node (node (lf 125906229502117) (lf 14630469649) (lf 125906229502117) (lf 125906229502117)) (lf 46734143692867) (lf 139103053766813) (lf 210015244632158))) (node (node (node (lf 647185) (lf 3195205) (lf 647185) (lf 647185)) (node (lf 62125695672361) (lf 139650862661696) (lf 62125695672361) (lf 62125695672361)) (lf 129206509461699) (lf 1062977070778040516)) (node (node (lf 5838725143) (lf 3252619) (lf 5838725143) (lf 5838725143)) (lf 8120705049) (lf 6107603027) (lf 139104396091627)) (node (node (lf 6375858207) (lf 10200743943) (lf 6375858207) (lf 6375858207)) (lf 69823350956091) (lf 119311307448473) (lf 132506789224625)) (node (node (lf 126455045701766) (lf 10200875032) (lf 126455045701766) (lf 126455045701766)) (lf 125908377215173) (lf 12913148743045081579550) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438178) (lf 14362001448) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486189767) (lf 14967087265)) (node (node (lf 1319057) (lf 3473749) (lf 1319057) (lf 1319057)) (node (lf 417811) (lf 119861129461846) (lf 417811) (lf 417811)) (lf 14832771277) (lf 9076870068535266394278)) (node (node (lf 32437539397651) (lf 3441023) (lf 32437539397651) (lf 32437539397651)) (lf 855787295844221098) (lf 51132995510293) (lf 9298240007367613317292)) (node (node (lf 12953329817) (lf 15435874311) (lf 12953329817) (lf 12953329817)) (lf 1144019871287689374) (lf 121510733373595) (lf 16712130775))) (node (node (node (lf 1613957) (lf 3309861) (lf 1613957) (lf 1613957)) (node (lf 15906218155) (lf 126455917625396) (lf 15906218155) (lf 15906218155)) (lf 1477224663142137864) (lf 6778806339)) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 103366241173668) (lf 15705342052) (lf 103366241173668) (lf 103366241173668)) (lf 7449862223) (lf 1117024664621465828)) (node (node (lf 837756402579759250) (lf 12483338298) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810909) (lf 52232641470487) (lf 140203907735727)) (node (node (lf 8338730055520019054755) (lf 12080021521) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6644359235) (lf 68725718556749) (lf 208915598770236))) (node (node (node (lf 630801) (lf 3359035) (lf 630801) (lf 630801)) (node (lf 11879702695) (lf 138550948364346) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443769480) (lf 59930162520101)) (node (node (lf 117110136316053) (lf 3342703) (lf 117110136316053) (lf 117110136316053)) (node (lf 991297) (lf 139654083887216) (lf 991297) (lf 991297)) (lf 12396716465226540220432) (lf 1062978719843958954)) (node (node (lf 14832378013) (lf 1917061) (lf 14832378013) (lf 14832378013)) (lf 139100905971885) (lf 136903762043093) (lf 1657386792662171728)) (node (node (lf 8412526040113556504708) (lf 15435874321) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042054213) (lf 16980353229) (lf 1720444884026638398))) (node (node (node (lf 1302673) (lf 3375433) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645356941328) (lf 125357748158536) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1053955576194228418) (lf 1062977070777794724)) (node (node (lf 963853893275631750) (lf 3449251) (lf 963853893275631750) (lf 963853893275631750)) (lf 33539064487963) (lf 5839151171) (lf 130307900350669)) (node (node (lf 14966595743) (lf 12080021511) (lf 14966595743) (lf 14966595743)) (lf 4228341807) (lf 16711884953) (lf 1085498367919390896)) (node (node (lf 3288670247) (lf 109961363914776) (lf 3288670247) (lf 3288670247)) (lf 8412670170696942895236) (lf 17114587355) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1916968) (lf 1417261) (lf 1417261)) (lf 127008023109831) (lf 14832836817)) (node (node (lf 1543675923) (lf 3424599) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 131955757547606) (lf 12148170915) (lf 12148170915)) (lf 15906611405) (lf 9076870067985174806694)) (node (node (lf 50031738707987) (lf 1105925) (lf 50031738707987) (lf 50031738707987)) (lf 855786745484361882) (lf 12544200348022960848916) (lf 69826572574767)) (node (node (lf 3422871587) (lf 16107044871) (lf 3422871587) (lf 3422871587)) (lf 35738356260913) (lf 120410684874907) (lf 1144050661371723990))) (node (node (node (lf 319495) (lf 3309867) (lf 319495) (lf 319495)) (node (lf 12684992677) (lf 138550545711156) (lf 12684992677) (lf 12684992677)) (lf 128107132035271) (lf 13060754226330580041762)) (node (node (lf 46731190542357) (lf 3424613) (lf 46731190542357) (lf 46731190542357)) (node (lf 103366241058964) (lf 139653278580836) (lf 103366241058964) (lf 103366241058964)) (lf 16040730831) (lf 1117024664621449416)) (node (node (lf 1946378261) (lf 13422862408) (lf 1946378261) (lf 1946378261)) (lf 106115557187741) (lf 1540282755446259734) (lf 140203773485263)) (node (node (lf 55528357437477) (lf 12885426193) (lf 55528357437477) (lf 55528357437477)) (lf 15235326147) (lf 14832853205) (lf 139104127525053))) (node (node (node (lf 1417361) (lf 3277117) (lf 1417361) (lf 1417361)) (node (lf 12819226795) (lf 117660629778496) (lf 12819226795) (lf 12819226795)) (lf 1486237360290627659) (lf 1603336999258325028)) (node (node (lf 7822230218758660702340) (lf 3457393) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362510377) (lf 132505178595529) (lf 62129722662989)) (node (node (lf 8117414157133615939732) (lf 16644087928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298023808194401697948) (lf 14564384921) (lf 1657386792527724592)) (node (node (lf 3154452519) (lf 16107044881) (lf 3154452519) (lf 3154452519)) (lf 112713432342723) (lf 9298154428528259072156) (lf 140203773386943))) (node (node (node (lf 1433735) (lf 3490121) (lf 1433735) (lf 1433735)) (node (lf 132504104607917) (lf 136352864600136) (lf 132504104607917) (lf 132504104607917)) (lf 5167996997) (lf 61029808136231)) (node (node (lf 1677910037) (lf 3187075) (lf 1677910037) (lf 1677910037)) (lf 11584825526706189451290) (lf 14698586323) (lf 139104396091621)) (node (node (lf 12819095703) (lf 12885426183) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 52233044189211) (lf 811059)) (node (node (lf 32438747488291) (lf 125354526933016) (lf 32438747488291) (lf 32438747488291)) (lf 47833655337027) (lf 14967038111) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3162395) (lf 1089541) (lf 1089541)) (node (lf 3288703013) (lf 17046683688) (lf 3288703013) (lf 3288703013)) (lf 8486466157489772093574) (lf 122060556402896)) (node (node (lf 82814444134824463330082835) (lf 3391835) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837768498751226002) (lf 125358956118106) (lf 837768498751226002) (lf 837768498751226002)) (lf 5436465223) (lf 136905372803303)) (node (node (lf 120407194837147) (lf 1187973) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504349) (lf 121510330671253) (lf 132507192090855)) (node (node (lf 11208532131) (lf 16912449543) (lf 11208532131) (lf 11208532131)) (lf 869299194305052832) (lf 990912328639266970) (lf 136905708339416))) (node (node (node (lf 1368199) (lf 3375413) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 15369789603)) (node (node (lf 83418980732527781374738436) (lf 3408231) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228177943) (lf 138553901154406) (lf 4228177943) (lf 4228177943)) (lf 14966972615) (lf 130307900334251)) (node (node (lf 6241361941) (lf 14362386518) (lf 6241361941) (lf 6241361941)) (lf 139100906021045) (lf 9076798002144061571270) (lf 9372026984762366017742)) (node (node (lf 88255274378863047984037892) (lf 14227767313) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14161633475) (lf 121510733455565) (lf 139104060407996))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 16040583343) (lf 15705047104) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 130307766132933)) (node (node (lf 47830433718291) (lf 3424627) (lf 47830433718291) (lf 47830433718291)) (lf 8120606761) (lf 16174948553) (lf 68726792429645)) (node (node (lf 4228112411) (lf 17046741118) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 14564368585) (lf 132507191877809)) (node (node (lf 6912598055) (lf 16912449553) (lf 6912598055) (lf 6912598055)) (lf 125907840311491) (lf 69825364451407) (lf 140203706269886))) (node (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (node (lf 1080969475564863632) (lf 119860995244116) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 6241755205) (lf 1612349146650951718)) (node (node (lf 720660063086346376) (lf 3416479) (lf 720660063086346376) (lf 720660063086346376)) (lf 105016045559963) (lf 14430134467) (lf 139104396091565)) (node (node (lf 10625473221738958618640) (lf 14227767303) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115691405471) (lf 12765570287955625000986) (lf 2023635)) (node (node (lf 102815948431523) (lf 136349643374616) (lf 102815948431523) (lf 102815948431523)) (lf 56630687899719) (lf 140202699612375) (lf 3178761))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129205167055019) (lf 12885426216) (lf 129205167055019) (lf 129205167055019)) (lf 118210990497987) (lf 140202699579551)) (node (node (lf 401425) (lf 3375445) (lf 401425) (lf 401425)) (node (lf 3557187603) (lf 136353669906516) (lf 3557187603) (lf 3557187603)) (lf 14832738507) (lf 135805324288167)) (node (node (lf 972865490711117960) (lf 3359103) (lf 972865490711117960) (lf 972865490711117960)) (lf 105015911276699) (lf 1744981) (lf 8855504637150434525356)) (node (node (lf 106113677893785) (lf 14630838362) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866527) (lf 122610379350171) (lf 135255098540210))) (node (node (node (lf 1122437) (lf 3178789) (lf 1122437) (lf 1122437)) (node (lf 11879686315) (lf 117659824472116) (lf 11879686315) (lf 11879686315)) (lf 12101424440460528091144) (lf 120960776274080)) (node (node (lf 12013723795) (lf 3244383) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 138553095848026) (lf 103915996995733) (lf 103915996995733)) (lf 7449731147) (lf 136904835899593)) (node (node (lf 120407194820755) (lf 12080021509) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311917) (lf 990910679573102740) (lf 132507192058063)) (node (node (lf 12013854883) (lf 10201735192) (lf 12013854883) (lf 12013854883)) (lf 106115489988768) (lf 51133398294557) (lf 2072701))) (node (node (node (lf 900799099506311300) (lf 3424567) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 15704997946) (lf 7449600047) (lf 7449600047)) (lf 7969930299079227113608) (lf 15772442787)) (node (node (lf 117110136283283) (lf 3342701) (lf 117110136283283) (lf 117110136283283)) (node (lf 991285) (lf 17047568510) (lf 991285) (lf 991285)) (lf 62127843434569) (lf 1071986469458690250)) (node (node (lf 14832345243) (lf 15435874309) (lf 14832345243) (lf 14832345243)) (lf 139101174472885) (lf 9076798001593970114710) (lf 9372022478413690945710)) (node (node (lf 810742502000967812) (lf 14630920282) (lf 810742502000967812) (lf 810742502000967812)) (lf 55531042021443) (lf 14832804045) (lf 210015244632126))) (node (node (node (lf 385055) (lf 3342661) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 116561655005256) (lf 62126769446957) (lf 62126769446957)) (lf 129207314800843) (lf 1062977070778040484)) (node (node (lf 118207768879251) (lf 3375481) (lf 118207768879251) (lf 118207768879251)) (lf 8120508441) (lf 5704933443) (lf 132507057873101)) (node (node (lf 10805829787) (lf 10201653272) (lf 10805829787) (lf 10805829787)) (lf 8523358271) (lf 136903762026649) (lf 1085498367919587536)) (node (node (lf 126455515504774) (lf 98966247473176) (lf 126455515504774) (lf 126455515504774)) (lf 125908377247941) (lf 12913288357382577569822) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 1053944579064430763) (lf 14630469672) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023060679) (lf 14967054545)) (node (node (lf 1450129) (lf 3490133) (lf 1450129) (lf 1450129)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (lf 15906513101) (lf 8781695141208057757862)) (node (node (lf 50031738724379) (lf 3473791) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844221082) (lf 1531274456545771588) (lf 1957999)) (node (node (lf 7084274890716363292816) (lf 15436144742) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1144019871287591070) (lf 122610245066955) (lf 17114783975))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 11879686309) (lf 15704948788) (lf 11879686309) (lf 11879686309)) (lf 114912455614661) (lf 6778806307)) (node (node (lf 46730922074131) (lf 3228003) (lf 46730922074131) (lf 46730922074131)) (node (lf 103366241173652) (lf 131956697071716) (lf 103366241173652) (lf 103366241173652)) (lf 14027448523) (lf 1080992019110461640)) (node (node (lf 981871590655615122) (lf 12885426181) (lf 981871590655615122) (lf 981871590655615122)) (lf 95507501207548606221221916) (lf 1540282755446358086) (lf 140203773485287)) (node (node (lf 1351717) (lf 12080783412) (lf 1351717) (lf 1351717)) (lf 97322144410151951708749891) (lf 68725718556701) (lf 208915598639164))) (node (node (node (lf 630829) (lf 3391803) (lf 630829) (lf 630829)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 117110136348821) (lf 3375473) (lf 117110136348821) (lf 117110136348821)) (node (lf 335897) (lf 138555109113976) (lf 335897) (lf 335897)) (lf 14027448525) (lf 1071985919098699946)) (node (node (lf 12684861589) (lf 16107044869) (lf 12684861589) (lf 12684861589)) (lf 139100905971869) (lf 119311441764505) (lf 1657386792662171696)) (node (node (lf 1026919682631049348) (lf 15436226662) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 55531042086981) (lf 16980353181) (lf 1720444884026638398))) (node (node (node (lf 1433745) (lf 3408201) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 126457259802696) (lf 106114751783085) (lf 106114751783085)) (lf 1053962173398221003) (lf 1892455)) (node (node (lf 963857191877664902) (lf 3473785) (lf 963857191877664902) (lf 963857191877664902)) (lf 11584834534455804051498) (lf 5839151123) (lf 130307900350637)) (node (node (lf 10671579287) (lf 12080701492) (lf 10671579287) (lf 10671579287)) (lf 4228341791) (lf 136903761928345) (lf 1085498367650955440)) (node (node (lf 3288670245) (lf 116558433779736) (lf 3288670245) (lf 3288670245)) (lf 8412670172895966150788) (lf 14967070879) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 3288703019) (lf 16107044904) (lf 3288703019) (lf 3288703019)) (lf 7896134315035445444742) (lf 14832836769)) (node (node (lf 1812111379) (lf 3473751) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 136353804124246) (lf 12148170899) (lf 12148170899)) (lf 8707854109071898132676) (lf 132506789404901)) (node (node (lf 10404224882845128286226) (lf 1089543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1548349) (lf 1531274456545656852) (lf 69826438291535)) (node (node (lf 6644097059) (lf 16107233392) (lf 6644097059) (lf 6644097059)) (lf 11806208975238779502624) (lf 999920078253867210) (lf 2039929))) (node (node (node (lf 581639) (lf 3522863) (lf 581639) (lf 581639)) (node (lf 15906218149) (lf 139650057355316) (lf 15906218149) (lf 15906218149)) (lf 128107668906183) (lf 15504023779)) (node (node (lf 46732801155093) (lf 3457381) (lf 46732801155093) (lf 46732801155093)) (node (lf 319511) (lf 15705358438) (lf 319511) (lf 319511)) (lf 13893198023) (lf 131407546245347)) (node (node (lf 4093878299) (lf 14227767301) (lf 4093878299) (lf 4093878299)) (lf 139101174472891) (lf 12617996332616565440534) (lf 140203773485231)) (node (node (lf 55528894308389) (lf 12886089792) (lf 55528894308389) (lf 55528894308389)) (lf 13624729795) (lf 14832853197) (lf 16980476124))) (node (node (node (lf 1679505) (lf 3309885) (lf 1679505) (lf 1679505)) (node (lf 16040452267) (lf 119859653066816) (lf 16040452267) (lf 16040452267)) (lf 113813212455107) (lf 1603340847750348836)) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362510361) (lf 16174948559) (lf 62129722662957)) (node (node (lf 1302559) (lf 16912449541) (lf 1302559) (lf 1302559)) (lf 9298023808194401632412) (lf 136903762043081) (lf 132507192107241)) (node (node (lf 56628003282983) (lf 16107315312) (lf 56628003282983) (lf 56628003282983)) (lf 117111478853827) (lf 1826911) (lf 140204243271902))) (node (node (node (lf 1695879) (lf 3539273) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 138551887888456) (lf 864788446912544912) (lf 864788446912544912)) (lf 7315497035) (lf 1612349146651181126)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (lf 11584834533905444192282) (lf 14295916739) (lf 132507057823949)) (node (node (lf 14966579351) (lf 12886007872) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 51133398278171) (lf 679987)) (node (node (lf 1342097980676988962) (lf 126454038577176) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56629748359235) (lf 17114587343) (lf 3514795)))) (node (node (node (node (lf 73733) (lf 3195163) (lf 73733) (lf 73733)) (node (lf 4094042157) (lf 102266661453876) (lf 4094042157) (lf 4094042157)) (lf 8486466157489704943750) (lf 999920078052524192)) (node (node (lf 10134659219) (lf 3440987) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 126458467762266) (lf 1482805) (lf 1482805)) (lf 6376005711) (lf 132506789404873)) (node (node (lf 102814874558611) (lf 10200743941) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860085) (lf 990910679573217476) (lf 140203907735787)) (node (node (lf 11476967587) (lf 16912539772) (lf 11476967587) (lf 11476967587)) (lf 106115624304816) (lf 999919527894007962) (lf 16712122600))) (node (node (node (lf 1630343) (lf 3391797) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 117660227125306) (lf 3288719399) (lf 3288719399)) (lf 128106595131529) (lf 15772475619)) (node (node (lf 99516071190675) (lf 3424615) (lf 99516071190675) (lf 99516071190675)) (node (lf 1396149972701069334) (lf 139653412798566) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 16040714439) (lf 130307900137643)) (node (node (lf 6241624093) (lf 14630469637) (lf 6241624093) (lf 6241624093)) (lf 139100906021037) (lf 8191327264458147414166) (lf 9372026984762366017710)) (node (node (lf 99517413499043) (lf 14228267092) (lf 99517413499043) (lf 99517413499043)) (lf 15235375299) (lf 139103053766869) (lf 139104060407996))) (node (node (node (lf 918828892453732484) (lf 3391811) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8781505959783715651750) (lf 131954281152576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 130307766132901)) (node (node (lf 47830836387863) (lf 3473779) (lf 47830836387863) (lf 47830836387863)) (lf 8120606745) (lf 8855378520966094717072) (lf 68726792429613)) (node (node (lf 6375596059) (lf 1187847) (lf 6375596059) (lf 6375596059)) (lf 4362592315) (lf 16711885013) (lf 132507057856721)) (node (node (lf 127005338427555) (lf 16912621692) (lf 127005338427555) (lf 127005338427555)) (lf 125908377182403) (lf 69825364451359) (lf 1148553160883421374))) (node (node (node (lf 927837191354318982) (lf 3178833) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1466419) (lf 125358553464916) (lf 1466419) (lf 1466419)) (lf 7315497029) (lf 128108608643271)) (node (node (lf 7969714099905612644488) (lf 3441021) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399648939) (lf 14430134419) (lf 139104127590605)) (node (node (lf 10805829789) (lf 14228185172) (lf 10805829789) (lf 10805829789)) (lf 140200686117051) (lf 12765561280206010400794) (lf 2023603)) (node (node (lf 129204227498147) (lf 138548666662936) (lf 129204227498147) (lf 129204227498147)) (lf 56630687883331) (lf 122610245099679) (lf 3211529))))) (node (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 129205167022243) (lf 13422362664) (lf 129205167022243) (lf 129205167022243)) (lf 127007083520195) (lf 9371950412022486253726)) (node (node (lf 663569) (lf 3391829) (lf 663569) (lf 663569)) (node (lf 483379) (lf 138552693194836) (lf 483379) (lf 483379)) (lf 15906480331) (lf 128108608413863)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 51132995624981) (lf 9298240007368015970476)) (node (node (lf 10805813401) (lf 15301640199) (lf 10805813401) (lf 10805813401)) (lf 864796144299262110) (lf 121510733439179) (lf 17114800375))) (node (node (node (lf 1220741) (lf 3195173) (lf 1220741) (lf 1220741)) (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 1477220814650114056) (lf 1859683)) (node (node (lf 12013756563) (lf 3318163) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 139652607492186) (lf 99517816152213) (lf 99517816152213)) (lf 6375989319) (lf 136905372803273)) (node (node (lf 120409073901723) (lf 12080685108) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311901) (lf 1761367) (lf 132507192058031)) (node (node (lf 15235080355) (lf 327697) (lf 15235080355) (lf 15235080355)) (lf 4765294659) (lf 68725718605901) (lf 68726792364093))) (node (node (node (lf 237585) (lf 3473719) (lf 237585) (lf 237585)) (node (lf 91277957943850287122169894) (lf 131953878499386) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560226109437932765320) (lf 1876069)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (node (lf 532521) (lf 136355548954736) (lf 532521) (lf 532521)) (lf 62127843418185) (lf 1071986469458690218)) (node (node (lf 10805813397) (lf 15436128358) (lf 10805813397) (lf 10805813397)) (lf 139101174472877) (lf 14564384981) (lf 1974385)) (node (node (lf 1026915284114751620) (lf 15301640209) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 46734412161093) (lf 16980353237) (lf 210015244501054))) (node (node (node (lf 647199) (lf 3211591) (lf 647199) (lf 647199)) (node (lf 62126769446953) (lf 117661166649416) (lf 62126769446953) (lf 62126769446953)) (lf 129207314768067) (lf 1044961022799544484)) (node (node (lf 118208171548823) (lf 3408249) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 5704933395) (lf 132507057873069)) (node (node (lf 10805829783) (lf 327687) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 16711885001) (lf 1085498367919587504)) (node (node (lf 26940786663461) (lf 102264782405656) (lf 26940786663461) (lf 26940786663461)) (lf 7822338331541218279556) (lf 14967070935) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 1053944578930204834) (lf 15301640232) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007486173379) (lf 14967054497)) (node (node (lf 1712273) (lf 3359063) (lf 1712273) (lf 1712273)) (node (lf 3959840787) (lf 126458199326806) (lf 3959840787) (lf 3959840787)) (lf 14832738501) (lf 9076843046387410583718)) (node (node (lf 32437673615379) (lf 3506559) (lf 32437673615379) (lf 32437673615379)) (lf 855787295844155546) (lf 1531274456545771540) (lf 69826572574823)) (node (node (lf 2617548835) (lf 1916935) (lf 2617548835) (lf 2617548835)) (lf 1144019321196232862) (lf 122610245066907) (lf 17114783959))) (node (node (node (lf 73735) (lf 3162411) (lf 73735) (lf 73735)) (node (lf 12685025453) (lf 131953475846196) (lf 12685025453) (lf 12685025453)) (lf 119310502125765) (lf 6913024067)) (node (node (lf 46731190509587) (lf 3375461) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517749035156) (lf 136354743648356) (lf 99517749035156) (lf 99517749035156)) (lf 14027448519) (lf 1117020816129425608)) (node (node (lf 1286173) (lf 12885991488) (lf 1286173) (lf 1286173)) (lf 106115557187765) (lf 1540282755446358038) (lf 131407411994831)) (node (node (lf 55528088969251) (lf 12482723857) (lf 55528088969251) (lf 55528088969251)) (lf 13356277955) (lf 12839352759550854397980) (lf 1711436585126035516))) (node (node (node (lf 9887797121271134814212) (lf 3440955) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 16040468655) (lf 109964048269376) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 1603340847750594628)) (node (node (lf 6641530511650192507012) (lf 3408241) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 991273) (lf 139654620758136) (lf 991273) (lf 991273)) (lf 132505178595533) (lf 1941613)) (node (node (lf 14832345237) (lf 16107217008) (lf 14832345237) (lf 14832345237)) (lf 7084401006900703232156) (lf 14564384969) (lf 13577312605488510795824)) (node (node (lf 1368103) (lf 1916945) (lf 1368103) (lf 1368103)) (lf 97926090784102505085681668) (lf 139103053717709) (lf 140204310388927))) (node (node (node (lf 1695889) (lf 3424585) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 15705112648) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 61029808365639)) (node (node (lf 963857191810515078) (lf 3506553) (lf 963857191810515078) (lf 963857191810515078)) (lf 11584834534455804051482) (lf 6107586627) (lf 139104127639757)) (node (node (lf 12819095707) (lf 12482723847) (lf 12819095707) (lf 12819095707)) (lf 8523341883) (lf 9150562459341049888920) (lf 1085497268139327664)) (node (node (lf 10920688686960707141640) (lf 117657945423896) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8412670172896167501956) (lf 14967038159) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 3522835) (lf 1597603) (lf 1597603)) (node (lf 3020251173) (lf 16643981352) (lf 3020251173) (lf 3020251173)) (lf 8486430125394151096454) (lf 14832771233)) (node (node (lf 3422724115) (lf 3490135) (lf 3422724115) (lf 3422724115)) (node (lf 12550824099) (lf 138552827412566) (lf 12550824099) (lf 12550824099)) (lf 1695823) (lf 136904835916005)) (node (node (lf 10404368998033204142098) (lf 1187845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738222026805) (lf 121510599237829) (lf 69826438291503)) (node (node (lf 3422904355) (lf 16643981319) (lf 3422904355) (lf 3422904355)) (lf 106115691421857) (lf 999920078253867162) (lf 3080313))) (node (node (node (lf 1122439) (lf 3211569) (lf 1122439) (lf 1122439)) (node (lf 15906349229) (lf 105565599039546) (lf 15906349229) (lf 15906349229)) (lf 119311039013061) (lf 15772459235)) (node (node (lf 46732801187861) (lf 3506533) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228276263) (lf 131956831289446) (lf 4228276263) (lf 4228276263)) (lf 14966972619) (lf 131407546245323)) (node (node (lf 6241361947) (lf 14228168788) (lf 6241361947) (lf 6241361947)) (lf 103916399665325) (lf 122610110881991) (lf 140203773452495)) (node (node (lf 55528894341157) (lf 13422362641) (lf 55528894341157) (lf 55528894341157)) (lf 14161600707) (lf 16980353243) (lf 16980476092))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 12819226791) (lf 125357211287616) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 128108474425541)) (node (node (lf 7822230220957885309060) (lf 3359091) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8120705077) (lf 14027432137) (lf 68727060930637)) (node (node (lf 2214846491) (lf 16912523388) (lf 2214846491) (lf 2214846491)) (lf 9298010295745849426076) (lf 119311441666201) (lf 132507192074449)) (node (node (lf 6912548903) (lf 16643981329) (lf 6912548903) (lf 6912548903)) (lf 125907571876035) (lf 69825364451415) (lf 140204243271870))) (node (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328720) (lf 139651399532616) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5436448837) (lf 1612349146651181094)) (node (node (lf 119307817394325) (lf 3375485) (lf 119307817394325) (lf 119307817394325)) (lf 105016045559987) (lf 14295916691) (lf 132507057823917)) (node (node (lf 14966841503) (lf 13422362631) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 52232909905947) (lf 203416228479026)) (node (node (lf 102816082665643) (lf 15704719384) (lf 102816082665643) (lf 102816082665643)) (lf 47834058006599) (lf 17114587295) (lf 3547567)))) (node (node (node (node (lf 172037) (lf 3244315) (lf 172037) (lf 172037)) (node (lf 4094009381) (lf 105565196386356) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 122060556402848)) (node (node (lf 10403094675) (lf 3277149) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 15705260122) (lf 33538661834773) (lf 33538661834773)) (lf 7449747535) (lf 136904835915977)) (node (node (lf 120407060603027) (lf 10201636888) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860077) (lf 990910679573217428) (lf 132507192090831)) (node (node (lf 12013838499) (lf 17046683655) (lf 12013838499) (lf 12013838499)) (lf 106115624304800) (lf 1810525) (lf 16712122584))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228259887) (lf 119859250413626) (lf 4228259887) (lf 4228259887)) (lf 128107668971721) (lf 15504007363)) (node (node (lf 117108257235091) (lf 3457383) (lf 117108257235091) (lf 117108257235091)) (node (lf 532533) (lf 16108044400) (lf 532533) (lf 532533)) (lf 16040845519) (lf 131407411962059)) (node (node (lf 10805813403) (lf 14630821978) (lf 10805813403) (lf 10805813403)) (lf 139100906021021) (lf 9076798002144061571222) (lf 8855513644349823500462)) (node (node (lf 125905692565667) (lf 14362001425) (lf 125905692565667) (lf 125905692565667)) (lf 8338874188302428700867) (lf 121510733455517) (lf 2089087))) (node (node (node (lf 253969) (lf 3457347) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 5838675991) (lf 3506547) (lf 5838675991) (lf 5838675991)) (lf 4362412057) (lf 1728595) (lf 13429734148748914294828)) (node (node (lf 4228112407) (lf 1105937) (lf 4228112407) (lf 4228112407)) (lf 35738356244527) (lf 14564368537) (lf 132507057856689)) (node (node (lf 95668720124038) (lf 17046683665) (lf 95668720124038) (lf 95668720124038)) (lf 117111747322053) (lf 69825364418639) (lf 3162371))) (node (node (node (lf 1187857) (lf 3211601) (lf 1187857) (lf 1187857)) (node (lf 434227) (lf 126458065109076) (lf 434227) (lf 434227)) (lf 7315628109) (lf 135805726957799)) (node (node (lf 972865490711134356) (lf 3473789) (lf 972865490711134356) (lf 972865490711134356)) (lf 103916399648923) (lf 14698569923) (lf 139104127590573)) (node (node (lf 106113677910169) (lf 14362001415) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117039) (lf 12765570287405265141786) (lf 1859795)) (node (node (lf 129205167038635) (lf 139648178307096) (lf 129205167038635) (lf 129205167038635)) (lf 56630687948871) (lf 140202699612367) (lf 3178765))))) (node (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 837765199746654370) (lf 14227767336) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393167559) (lf 14967087321)) (node (node (lf 1187977) (lf 3424597) (lf 1187977) (lf 1187977)) (node (lf 417827) (lf 139652204838996) (lf 417827) (lf 417827)) (lf 14027432133) (lf 9076870068535266394310)) (node (node (lf 50029859676187) (lf 3408255) (lf 50029859676187) (lf 50029859676187)) (lf 102816351084699) (lf 46734814781461) (lf 9298226494919463764140)) (node (node (lf 12953329821) (lf 15301927012) (lf 12953329821) (lf 12953329821)) (lf 1144019871287689390) (lf 121510733439131) (lf 16712130791))) (node (node (node (lf 1351813) (lf 3227941) (lf 1351813) (lf 1351813)) (node (lf 12684992683) (lf 125356405981236) (lf 12684992683) (lf 12684992683)) (lf 1477224663142154248) (lf 6913040483)) (node (node (lf 7748434236364146507923) (lf 3342687) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 126459138850916) (lf 103915996881045) (lf 103915996881045)) (lf 7449731143) (lf 9150666052579048063176)) (node (node (lf 120409073868947) (lf 12482723845) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810925) (lf 52232641470535) (lf 140203907735759)) (node (node (lf 12013887651) (lf 1187880) (lf 12013887651) (lf 12013887651)) (lf 5033730115) (lf 68725718605853) (lf 208915598770268))) (node (node (node (lf 368657) (lf 3522871) (lf 368657) (lf 368657)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (lf 8560262138234951729288) (lf 59930162520133)) (node (node (lf 117108525703317) (lf 3309935) (lf 117108525703317) (lf 117108525703317)) (node (lf 532505) (lf 138554572243056) (lf 532505) (lf 532505)) (lf 12396576851988690042896) (lf 1071986469458493610)) (node (node (lf 12684894365) (lf 1916933) (lf 12684894365) (lf 12684894365)) (lf 139101174472861) (lf 119311441764553) (lf 62129856946257)) (node (node (lf 1026919682161262724) (lf 15302008932) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 55530505183301) (lf 14832803997) (lf 1720444884026638398))) (node (node (node (lf 9961593105864873607174) (lf 3227975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 91880723694654925561987088) (lf 119860189937736) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 981897982156300482) (lf 1062975421309026468)) (node (node (lf 711652314142883974) (lf 3424633) (lf 711652314142883974) (lf 711652314142883974)) (lf 34638710399003) (lf 6107619411) (lf 139104127639781)) (node (node (lf 12819112095) (lf 1105960) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 14564270233) (lf 8892402629997261095088)) (node (node (lf 2751782949) (lf 105563317338136) (lf 2751782949) (lf 2751782949)) (lf 8412634141899923931268) (lf 14967070927) (lf 3260675)))) (node (node (node (node (lf 1597575) (lf 3260687) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 15435874344) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127008023044291) (lf 14966988961)) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 15705227350) (lf 12550840499) (lf 12550840499)) (lf 15906480325) (lf 9076870068535266164902)) (node (node (lf 50031738740763) (lf 3539327) (lf 50031738740763) (lf 50031738740763)) (lf 846779546229620890) (lf 1531270608053633044) (lf 69826572574799)) (node (node (lf 2885984291) (lf 1917063) (lf 2885984291) (lf 2885984291)) (lf 1581121) (lf 122610245001371) (lf 16577781975))) (node (node (node (lf 188423) (lf 3244331) (lf 188423) (lf 188423)) (node (lf 15906250925) (lf 136351522422836) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 6913024035)) (node (node (lf 46732801122323) (lf 3391845) (lf 46732801122323) (lf 46732801122323)) (node (lf 846776247694688404) (lf 138553766936676) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966989007) (lf 1117024664621465800)) (node (node (lf 2214830107) (lf 13422362629) (lf 2214830107) (lf 2214830107)) (lf 106115557187757) (lf 1540278906820018198) (lf 131407411994799)) (node (node (lf 55528894275619) (lf 12483436602) (lf 55528894275619) (lf 55528894275619)) (lf 13624713411) (lf 12839492372788972978204) (lf 1711436585126035516))) (node (node (node (lf 1286289) (lf 3522875) (lf 1286289) (lf 1286289)) (node (lf 11745452199) (lf 116561118134336) (lf 11745452199) (lf 11745452199)) (lf 1486230763086635074) (lf 1603340847750594596)) (node (node (lf 7822122132367603810436) (lf 3441009) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 991257) (lf 139654889193596) (lf 991257) (lf 991257)) (lf 14027448521) (lf 68727060930661)) (node (node (lf 14832607389) (lf 16643981317) (lf 14832607389) (lf 14832607389)) (lf 9298023808194401697964) (lf 16711885015) (lf 1657386792661942320)) (node (node (lf 56627600613411) (lf 1917073) (lf 56627600613411) (lf 56627600613411)) (lf 97926681079912863791333380) (lf 139103053717661) (lf 140204310257855))) (node (node (node (lf 1302663) (lf 3457353) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 131954818023496) (lf 132504104607919) (lf 132504104607919)) (lf 5436448843) (lf 56631493189671)) (node (node (lf 1253401) (lf 3539321) (lf 1253401) (lf 1253401)) (lf 11584834534455803985946) (lf 14430150867) (lf 139104127639725)) (node (node (lf 14966579355) (lf 12483354682) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 1794139) (lf 811091)) (node (node (lf 1400875) (lf 119856968712216) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 17114587351) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 3277077) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7315234859) (lf 16912449576) (lf 7315234859) (lf 7315234859)) (lf 8486466154191170060422) (lf 14564335777)) (node (node (lf 1812127763) (lf 3359067) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 139652339056726) (lf 12550824083) (lf 12550824083)) (lf 5436465227) (lf 128108608659657)) (node (node (lf 102815008792731) (lf 1089553) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311931) (lf 119311307415701) (lf 13503521126143398363182)) (node (node (lf 6644129827) (lf 16644104312) (lf 6644129827) (lf 6644129827)) (lf 106115691323553) (lf 999920078253801626) (lf 136905775456473))) (node (node (node (lf 1237127) (lf 3309873) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 109963645616186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035269) (lf 15369789635)) (node (node (lf 83417800140907063963435012) (lf 3359079) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228276247) (lf 136354877866086) (lf 4228276247) (lf 4228276247)) (lf 16040714443) (lf 130307900334283)) (node (node (lf 4093878293) (lf 14362001413) (lf 4093878293) (lf 4093878293)) (lf 103916399665309) (lf 122609976533143) (lf 140203773452463)) (node (node (lf 88253503491431971867082756) (lf 13422960712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15235342531) (lf 14832853149) (lf 16980345020))) (node (node (node (lf 1679517) (lf 3522881) (lf 1679517) (lf 1679517)) (node (lf 16040452263) (lf 126456722931776) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 128108474425509)) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (lf 3557105689) (lf 16174948557) (lf 68727060930605)) (node (node (lf 2080595991) (lf 17046683653) (lf 2080595991) (lf 2080595991)) (lf 9298023808193998979228) (lf 136903762043033) (lf 132507192074417)) (node (node (lf 6912532515) (lf 16644186232) (lf 6912532515) (lf 6912532515)) (lf 117111747289283) (lf 52232909938719) (lf 140204243140798))) (node (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (node (lf 1080969475564880016) (lf 117661971955796) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 6241787981) (lf 1612345298024710182)) (node (node (lf 119307280490633) (lf 3391869) (lf 119307280490633) (lf 119307280490633)) (lf 105016045559979) (lf 14698602707) (lf 139104396091597)) (node (node (lf 8191210140627843104918) (lf 13422878792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405487) (lf 12765570287955625001034) (lf 2023651)) (node (node (lf 129204361732267) (lf 131951596797976) (lf 129204361732267) (lf 129204361732267)) (lf 56630151028807) (lf 122610245099727) (lf 3383707)))) (node (node (node (node (lf 303109) (lf 3277083) (lf 303109) (lf 303109)) (node (lf 7315234853) (lf 109963242962996) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 122060556337312)) (node (node (lf 12013707411) (lf 3342685) (lf 12013707411) (lf 12013707411)) (node (lf 4094074917) (lf 131956025983066) (lf 4094074917) (lf 4094074917)) (lf 5302214727) (lf 136905372803301)) (node (node (lf 120409073885339) (lf 327685) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 972894631594852500) (lf 132507192090799)) (node (node (lf 15235063971) (lf 17046757502) (lf 15235063971) (lf 15235063971)) (lf 869299194305052832) (lf 51133398294605) (lf 136905708339416))) (node (node (node (lf 79790579942186610048679940) (lf 3359031) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (lf 128107132035209) (lf 15504007331)) (node (node (lf 99516339626131) (lf 3506535) (lf 99516339626131) (lf 99516339626131)) (node (lf 434217) (lf 16644915320) (lf 434217) (lf 434217)) (lf 8781650092566125297862) (lf 131407411765419)) (node (node (lf 10537361557) (lf 15301640197) (lf 10537361557) (lf 10537361557)) (lf 106115557138605) (lf 9076770979996205891734) (lf 9372026984762365821102)) (node (node (lf 125906229436579) (lf 14362484822) (lf 125906229436579) (lf 125906229436579)) (lf 1613893) (lf 139103053766861) (lf 69826438225983))) (node (node (node (lf 385041) (lf 3490115) (lf 385041) (lf 385041)) (node (lf 62125695688745) (lf 138551351017536) (lf 62125695688745) (lf 62125695688745)) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 5838659603) (lf 3539315) (lf 5838659603) (lf 5838659603)) (lf 8120705065) (lf 5839167571) (lf 132507057873125)) (node (node (lf 6375596055) (lf 1187975) (lf 6375596055) (lf 6375596055)) (lf 35738356244511) (lf 136903762026697) (lf 132507057660081)) (node (node (lf 1035923583015338118) (lf 17046839422) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125907840344261) (lf 69825364418591) (lf 3187075))) (node (node (node (lf 139273) (lf 3244369) (lf 139273) (lf 139273)) (node (lf 3959857203) (lf 15705210964) (lf 3959857203) (lf 3959857203)) (lf 14027432139) (lf 131407277777095)) (node (node (lf 972861642219094152) (lf 3506557) (lf 972861642219094152) (lf 972861642219094152)) (lf 103916399583387) (lf 14698569875) (lf 9298240007368016167116)) (node (node (lf 10805829785) (lf 14362402902) (lf 10805829785) (lf 10805829785)) (lf 140200686117023) (lf 122610379350227) (lf 1859763)) (node (node (lf 102816082649251) (lf 12080021544) (lf 102816082649251) (lf 102816082649251)) (lf 98530627489893313900199942) (lf 140202699612319) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c47a8c6518f2222e18987aa8fe71fcc4458c6497db2fb46324b5983662d62586c9bb0b3a174c044808700d2257c586810301d52c3606b89bf0152137c5864c7d97d6238a639cc7311c531ee26f8c7698f302a405982ab135531de06e852c98eb220c639c0dd0fee22342964c71811a022c38d86e10ed131be132874a98db17a430f4c6b89be142a634c4ff0251319e38587d298cb137c2864c638b6a1eda5adc4690b35215e3c68b5a8feb1fd442b4c618f5a2b7656e88b098bf0f1c3264c5d89d21f7262dc1d50ced31664ad891500fa02ac0588af88fc323cc3f0480b9016019a62bc0dd0a5d315626f89be972b02cc5ca47fd8ffa0132629c5d30c3d239e56f88e698a3137c059850c8fbf0f2432647dd8fbe1f72627c35906260e7a626c3f90a55312e18983a3136531263ca80b311da2dc42864c4786421eaa622c3c90c9a2db42854b9189ee2e42463c0670e2e204445288c68f8f0d843e3487591e221d21a8c3af09020faa1a7c35100aa0d3a621c4f10b2931063db87b50b9e2eaa61fc7ab187b23d461dc7f712062bba5e1c4d71785028e05180e696e70d1c5b94c398916121c3304c378e4a076c3444c33986630d62e486fb0f6530ce5c68c318f661ed42e58b72985f2c8c2334c2d8fa61f5c1bf8b2c9857124402d85cb0e0d30a624683e4984f1e3c00a840f0d0e1a3439281dc984b12341f54c238e4a1daa60ecc190df61bf460e4c218c66199260fcc190df21bdc60ecb0300b6306e1a387b698331ecc3da83451607170458147f198021fc260bc5670c4130561a182aa98272c743ca4c118eda303e1268762981b24cc6048b9a9817143c604c8850fda301e4728794980b2424601c7ef0f2921be469886e96cb2d943ca4c01859a247a5ffc6cd0cc12f565b488e4970708c402d4b4986c61f0a459c70d17c11fc64a78bff18021fc449182bf123d1fc63c289570f1224dc5ea891b0ad2035c48a89110042007400c8b491266137c2878b83111224ac3f88189116604045fb804298032f5459f891a97ff2f545f4891a97fb1e9c5fdcb6311e92fe63868b7497ef1a8c34e8bd697eb1fdc45b867697e71c6c5954bf186c61f125f7cb530a552246474889097db2c1c2954beb920a22325c1cbd512362fa41b185690f3a1e1c5a4894312662e6c44188890fee1fc448188b317ca2e0a5f4c5690f412d263bd8915003203245a482ab04620ab25f3cb4b11592f9634c869f17ad2f8e265849297c30fe43394bdf8c6a1e0a5d8c49b17612f76147832d05512f565ea82cf129d204e45387eb80ce1fac4094bd581ba2f525edc31b05d92f663bf86c4975f13dc5d74bd792862f1449f4bd5975a24da5e9c7890f392f4619c87b8979f049c1884bcd8de6016a5e5c3430f6d20ae3fa882a97931c4c3e04bc796de2d125e2c021003e2d625e1c6f30ed92eae37b8baa97832b744434bbf8e1a2ef631386729777189c33b4bb98c4e1c3433a4bb78e6a1f4a5dac40b0d0d2ece12a807a976312743e0483b91f220ea5d7c5e50a792eb63c4854f0f3922be47c88ae97571be402d4b378f122cda5d4c70d0f852e9e2e183dd0a351fbe3f788e6903323c440c4ba58f8a12a43e14ba3851e0c2a40dc8f310352e863678b42894f14ac25387c0973f1c3c3e04b9d8fee240c3e24b9b804200745ca4b998e4e134c3b44b9787c6016a5cac4df0a1d2e4e18b87aa972317dc5c7c4630b352e3637e805a971723945c4c8f911ed2e1e2a4879c970b1e242a785ef0c4214f42a084f9095a1e64218841497071f0c386894a9703154c3cc4b7f86f62bc25bec7ed11712dee2fd854296ef13c45bb4b7988ca166a5bbc5b10b292dd63fb89030f852dce1a2805a96e31fcc4454b6f8a1e2db645988d311112dae4358b6991f222125b3c7890a9e1e7a5b2c7c311c62d8e482890296c31b3c49f4b5f9696238a5aec8e711d2233a5adc5f90a852d66313865090931fdc42448718fe621c25abc6e70f692d561fe852b095219ca5a9c89111d22422433c8e110cd2d4627785470a7d2d3e1a183a2969b0d0c3da4b4b920a22da5a4c77b0ef2147428f82ab029e2d1e246805a968b0f243284b438c4e193a5a0c785167f15a43ce4b3d8186147259dc3e30a2e0abc1a08b39867e016a591c48316452cde27785490a792cd63328663091e1bd402d4b338cca198c24783e4965b12ec5964b31840a1b2a597c7870f052cb612c807a96571e143e94b29890a08a402d4b2783fe0c42592c4850b312c8e24287b296431e0417e8594963f1c9c3e94b1d915e23e44724b1b81c2037c5724b1991a622f258bc0a90a192c563c683830c061f6a589c1270b292c463f888b2961f0f242854b0d8a5a1434583cb0711192c2e24886c2961302bc2864b078fee220a582c1c30ccd2bde00181b515ed2c0e2df805a96030cf457a4aff8d8a1b2c11a848500b52bf612a81a89017202c3ffc04d0fc71f8c3ff47dd8fba000a57dc64108ca1b2257cc00315ef01343ee88f10ff920fe482883e95eb1bbc376805a95e7118c2fe859295e30a3c196830a95df0db43e14aed8d9e2bae19087a895d3102c29c4ae788be0ef2572c1d703b22b8e00180670fc223cc4054ae19016019a56fc7a715bb1fbc47d4adb87620ebc3614ad98592296a56bc0c90a3d2b5616682c914052b4e4d182c713652b4616182c91439) (ReplayFast.packedGroup 6 0x96a6d1c3d50779368637486c3090219826cfc16f0615367637186e500b5366e57a87b49b3307f418448099012019a6cbc4570d85365611482089ab70fe46ad4805809a22944024d938baa139c2954c039806233a6c8c7810615363e30b876c9b1b1d94245876a99431e2465047e18fc2000a3f1c267009a1f8c41a4bd997b20c226c5c3130611218647988609b1315943d04d8786661ed26c2c56b0f41360e04e813f01a507260cd81c89b03068c0d083089aff240c3a54d7d96a631da6bdcbfb0f5135e611283089aef1cac3ed4d7583ae18bc33a4d73840a0c2229dc7790a7535c614783089adf0b044f54b818f122e026b6c7890f3d35ae3c685ef0fad35a61ea86609acf100c29c4d6589ee1e0a6b1c2c3144135860c0812502ed356e6ad86729abf1b3c3d44cb38d9e355245bccb3116d35762738a789ab71dbc2974d5989b21daa6abc9090f8135563a587a9171223326a9c3df0cc12f36188830902822bfa380c6f517991bfe37f80590e0122ee47488bb0ce93546142836d05d9353e02b80550e05353627885bb0f6e310c1c4c593046a0504591805a870f0e2403a83869a970fe43ca8c7d0a610dd61ba8d498bbe1f126a3ccb515dd35163b88d0f0f85350e33c8d119a2222ea2e7c253041117362e785cd00b535062e485cb00b534fe02b8059069934f615682a90296033a69dca43062e2962599cb3300521992622c6271889235e46b8774976700e45d94d398e520e043ea4d37807209540ee4c7189c22c3a5c2cc711a621c9c394871b0e42263c3c4807b0c061f5c0b38171170934d634f86689a6713dc2ca4d318bde3382697c4ef0a921472696c99700f534ae2ca8597077211a2694c6271565349e0a0859896fb0fe43ba8b7d0ce520264788808993f0ebc2344be78ce62f9c3264c81804a052c5d54ad38eea320429548f7804a00a42904767939633f44ed888513ae271c67a8ad30b3a16c44dd84df0f2a2f5447283c911f226dc47b87a70d9e274c34d8766911b327c4464b6d8a162db43284d2599ee14aa442cad30b6a2212691c31b11f61eb2690c7850f31347e13287509a2f16c456948ff8c4e331245ec1d50cf1221656985b113b633d468b89cb0c0e0234044859d1376137c31085690aca268c4db83f91a3e274c45e8d210ce618b4317888511f2223c62b47f381661fcc47f4885910a23dc285850d0f4e0f1436b8c589a431c2c3868b2b13bd22f626f88bd11a6224c62b4d1f9396137c1fc8d1f138e0234045869f0eda1b7c4e74d1f8792142c44288f910d6109401e89a69a3b15943cf4d179a2e346e3c3879a95bf1b3c56f488791d2221a68cc3070f05345e5698cf50b3a1a5434c869d138e274c4db8cfd13b61b3c2d889bb09be2b7e1e4850b15be221a3f6c7490fda2332689c72b0fa522c647488b09a1f343c4854cf599ea344c4eb8d158a9e26fa5dfc6c10b351fde36787f7177d21b6474886c9a2726fc303808d01120b3c4d185510c41211e42c88469a2323a448487c29a1f2c643394d0d8d820c42685c70d1a13272c683c63b139d341605281289a071e3c009840f01ce150a680c6270d9e1f7a67fc70b0d8933f62da8ad299f70d643e14cd18e42334267cc3f90a5619cc67bcb191125333e14c878291cf1b3c4734767811a022c3668ccf0ecd2b4e5698cf58c0e33b2679c70b0f8533c61478bde99df1a543444ced811a022431048d191a62342675c7850f392f563ca8bd50a1533a63c6853899cf0a4c3c14ce589de14e2671c3610f8533863c687d299bf0fe45de4cdd8dce273a66dc70d07f232265f787c095a732244eb85691346014c027855b0ba22b4c5a782c113552d3e0458089169d2b4e64489d70ad22b4a280c011002a140266cc6a10ed90ae615c8678901b203403348e791ce1e5266bc3f90a5d2e2e5c5879499ab1a4c3304c89809e014c64485d119a715746414c89858632244d54cd18f161f4a667c719139d333638587689997004c0938b5a99930e6456a4cc78f02119457d83070b3519fe330867f07793316367864c995f0b244eb4b0d8f4e1b3c4e34607995e181c4eb8785161a330e2ad879c998316743d54607990632345868089010e03243038102997f0c6c3d547f7916e1fdc47a87a68fdb1fb447b87a6997b1a6c35089cb0c4e271a657ccaf161a01b403485b10c0932be5868caf13ae2e1e3c48b86995f32bc5864cbb992619e265cc62718b532de5a588f4996b1d24481c903196724144654cb18e821b0a657c089010e0b0c16789ab1346152c656c0c9020532ae5fd87aa99531e9c5fd87c0994f1c3460287c09663190c5984ca581860aba651c1b3168532862ab879c993f1fdc64ec8e30f29326e38587c0993307943a54c978d2a1d02643c6cd0c992f4e0ea8674961b2c343038c8717a6275a64ac1d50eea19d45becb7d11ad210e474884299272424648c8e91175323e4868b710a15321e6438c8d858626aa645c63b0d85321e6438c89811602241648b4f1365321e5868053009e17942e84c858c6a273a640c88f11f2235a583c4df07f20f242958b070a1531fe046808700da257c029891908360fac2224c7198e2273a586c60718fe275c5868c8119070b3c4d14c818112021c0804c7f9376021c58680890202268c3ce89bf09be174c2ce806d00d21dec3c2860518ee16d444689db0fee)) (q (ReplayFast.packedGroup 6 0x1a6c5da4e418c5618a43f04e3f89c613943f04e3d8342081a71dc56b126138e626f8a969c6f2054456864e9c6b1554205853e9c6738a44df4e318792194a717cb631b9138b63868a5699bb33744e34c1b8b82306a715c64303f61b12714c4df0a59389e26f88329c4b003c0058038987730ec4714e238c6a1bac3334e21807a10a270fc6330d26198a70ec8af1a9b06cc32943898f6e1ecc1c48594986337c42df85c11861349e2dd87b70f6608d427888f71a9a349c37386fb00b605040a585990a4212d464f4d278b761edc3d9823509e223dc6a68d270296016c5918599013a372a693c23509e216ec47b851d0a42157c24783e700b60ebc6934e1b8dce2b0a283c76f0a0e194270cc70d15dd385e27184e50fb938564e48989101513b627688949c27074c0e78ae29c2319943308233038530be3738c2f0b9a1eca617c6fd0c6a1ed411882270cce1b1436483db096e30ba486c85d121a371a707cb530f81383634f86629c17241c3e04e098c661a543c386869c0f13cc1ed83bc9c0b0dc41b7880a9c071e1c4a64e01921237fe14288329bfb044457c4dfb8ac61e72618caf5186137e645c8bd29387270c007800b001a22626fbc285112937d613f88949be71e143eb4df18f661edc1a38af49bdf22544834ded89ce14b26f5c2cd058627fa6f4c1f70d8d379e1028bcc9bcb032c1a082aa9bc703742984de1859e0b344f04ddf8e02016c1f186669bbb094c12b81a89bb7076c3484dd9840a36743624dd79b3a1b0a6eac079096a1b2c48c82069ba700ec01b853e9ba305cc0754dcf9b8e290a6e6c4b9083537266e38dc89b9705bc0944dc997e228d24c7c98f1579371e1b687c499732ac450c8cb91575368601380250559340e3218ccb85221e0a613c4f30c821e0a4cfc17301d9266e31e8686932f0aac15882910389010e043804293270b1416389e0931f1b3c554498b8a3e053428d4987852613d43c149638c0e16e44b1498384ea08bc4bfc2230d8925ee1d783d712d5257e008829312bd25de02b812892e7009c01282b092df00ec01c869092d71b0c48c870892cf199c489c19b1225258e2c085bd1232016a4afc0c312bb0ab4155823103892556278846508ba16041f3851a929b1a743cf494588ca0ef249ec55f12631a8c3cf49198d8608a43654913844a070a488cadb0c6a0f8c23386c2920b06c45a148f98c7a309a479c4f91995005e4a6801691e324e447948e9926a23c2470c92d11d1237e4aa88e091bb254446f48db92b2237246cc94911b5235e49888d891ab249446b48d3923a2352462c94511a522ae4a088c49153248445548a5925222a244cc93d1149225e48c889890ab245c44b4035804600d2015c9130055072600c885480f7009c0e440438046010a020c0230081006e03f802d0035003e007807a801b003403d400b801601ea00bc993002d23ce4bf801691e325ec00b48e992e6005a470c99b002d237e4cb801691bb267c00b48db931e005a46cc977002d235e4b5801691ab258c00b48d39316005a462c987002d22ae4b38016915325bc00b48a59306005a44cc95f002d225e4ae801680e301c400b406f80de005a01dc03b002d00e601c8016806b00d400b402b8056005a42ac911002d01ce0398016806f00dc00b404d90aa0132001c8550005019e45280669007231440147e9918a1fa23f3c8c50fcd18c647086308fcb23843f2482791c2209a43bc8f310ed20964798824905b23c4416483391d220ca44ac8f911ad203e47c880e90bf23e444c484b91f2212a40ac905102921664828896848b2164122409990b20262427c859109d201e454880690bb22a444a43ab91a60eaa3bac8df0ee9216e46e8774906723643ba481591aa1dd2408c8db0ee918c64558630875721741d5480f90b60eaa403c85f0755091641982448133205404c40679022019a401c80f00cd0136403804c9003200402647e990060132001c7e900051f9e3f380028fcb1f940014b3b80522cea5f3c62717cd19fe31e867e984f003c6134b1b805e2c6a572c03115c9332e0078d02986f13fc6654c2d807630b2263c6351b4109a631f8c3682f3020c1344081810205e205cc01d0171099e0418266836f007c0db41b9803e06e21ffc03307fd0f3e01083ce879b00841e6403f810a131a00dc01b007d132604284c8816f007405b41c9844a0722614c029185130960148c24814700dc051441b8076106a209c03b0825105e01d8416883300ec20c4415807610521f4c02907d1010e01a804289b7023426d40cd804a0332068c02501a1033e01280ce81a700940694275811609d2139c08b04e509de045827684f3022c13c418b8112062a020c03500812cb601d8b2c81cf00dc07340eb806e03aa074c03701d1078e01c81e283bb00e40ee40ed806e03b21f2c02907c9035601280d48397009c0e541e1807207820efc03903bd0fae01483ea87cf00a41f343ed80520fb20e2c0270389071e01381c68387009c0e14d83804a360a64fc481193d0d4601483509b8b118c2c94dc388c61b226e0c35916c936fe1998c629b7b10443484dbb8c3e18640c4856c9b73118c3614db78eca12c43b64db5845e0e8a6d9c41f0e9136c6231863b0e5a1b0a6d7c463097d36b61b987c2976b1e3c5da483d91d220f26d5c78f0f0536a62ea8a789b4f04f41ce4da583ea) (q (ReplayFast.packedGroup 6 0x189c3678033083e129441488cf119a22c46488b89168619345e28bb90f4e0e941e6886507fe149c15a43cd88f2063443087e1079a139415ac2b5106520a6386823b0f82129420f80330f863bec0b086270d9e3b3c3a4880910f620a43268b1111fa1e9c23b803e9053129423a803e84771c3431386cf1212241c48588b119222e244688b430c9a2f145dc8c990f4e1ea4767874b043a063423c823b02761ffc40288351052099c57581b6883f1c3431386cf083e1f04484890b116223446d9864c883f0fe43868efd0ba60fe438686cf1dfe1d2420f84c1178a24dc58888eb11fa1e543d3894f0b3a153c30c4eff80661c3431386cf119e233446588b117122d8c5a1864d178a1e9c3d487c3043a0f1c09d8efb0ffe3b5277ec6270d9e3b3c4de88cf119a22c45c4864d1a021e9c1df89b90b3a13bc2a2851a883f00cc38686270d9e1d243a584c5083e19344568b1116c623f43e187a70f523bec76a813b04361ffa77dc70d0d9e090411e8bb9116e1d2a77ccc2d0a713bde39a87da9deb05ac0734ef38c7a18fc46c4ed5894a37960b08ae0972f147428f814f172d2ce66f28b389d33196c32e84929d03003400780369caf06240814e4d810a01fc72b4d6d8dc22afa697c5d5151515c626b8622875309c41cf41f189c215e20cbc2710ed102e613f8ed506360afc4d2891f12ca284c1b680b90ae2065c3ca8a15075215a42a785650f8a3b2c5d289e1141228142ef85d50166019c0f8883111f623d441e8849054239741754197863609fc47288e30fde2e245b18cbf1d5a1f142d485ab0ffe065a2b8ca070aba156c4f082db142902e64b2891f134a0c6c13f80b91bd628541d487c51d961f0c5d2870b0e1a2844507857111f623d441e884905d60bb40ad880300ce2b8440f88311cba0a8418c80af022a17542708a09106639046b68a0c8ae318ec18d87a90d9a1b3c50686c50d2a3a021d4c503123e269418d827f1212241c41e8b89109632fc3d48ead05d60bb42d085a90b561b3436781ef14161fa44028a0d1d3228420cbc84d12120bb47658ba502b62b8205cc965123e26947268a15017215c448387c30e1a283c078c7870f3902e65038965123e269418d827f0f8a2424483883d11222e244258cbf0f523ab417582ed0b3a04d436a86cf0b5a1fa440288010ae6044440b88291066065c0dc87e505420ea405480b91a5e03c42988a089c9b259448f89a51c9a1f142b88c069c9b0c6c13f8909120e20f45c4884b197e1ea475682eb05da1b5436781350fd220142d68817105215cc419819703720a8416d80b899131c3c1fa8c8896eb0a8472682f0921f2dd447a4571863609fc5c4884b197e1ea4756857105da1b54318c1350b5907c626f831b04fe32fc3d48ead0b5616a436787e910021ffc40f8ae11d96242448388911066212c17582ed03e204540ab80010a5e0fe431845718bb6176418d827f197e3ab42b885a50b4e0bb43ff884f15c2243c7654ef18b4a169c7024eef91ea21642bb4eed909e240205cc111021602e276ac2bf1daa285a775cb7110b53ba60c4861c9dab3b54773c2bd14053b9626f8a069dc712ac26d4ee1846a0d3276fc42f075a0f9a409c4f10b6214722f0c8130bc13b761d984b308253b6e2e587b69db3187431184af09b53ace64888911d653b5e3e0870d15653b565088921134e3b0e6f885cb1d853b4e1df80a90a1d3b4658888109d9f0214041874e9d9b02240468cf50c3d3b2e1b78ec98e221f0a5c6c6fb171933b66768a9d12923072763c1450c453af61e2842099db3af431a86e7004e00a4333460799da022404686070c453b16277851c9d8737c46cd83451a813b062e287b69d7f00cc017852e9c9f00fc0268880863309fc18c8e4e9d7b2d5c1a38c32976b18cc5da4ebb83020e7a75cc45d09b53ade16c82d114b93ad62ac85b109e23952574c54d15d13ace1fc8eb18ce61dbc2954eaf863e1eaa753c36d1d4d3ab618e8eab8dae1ea264ccbb90d9e32645a14ea9877e31aa464c31d0f511c5e46487169d4f1f0c4848c911179073e31781cf0ce93a961d78ea389020f9a750c5951cee148274fc1f305d53a76270850a9d270fc47494e9b8c661aba410c6271575020641080809d33207c418863515f61b2422e8d0f03560a840578505022a20cc0318e97832e07ca74ac4810b31343e33186670d460f921fbc71307ee343c5e44e9389d214aa130c2610dae1d2a748cbeb10d135b634a8d6c929b1e1c4a64e8f89be14aa4a6c56b12993a361b087c49d17372c2cc4e898abe395273cce790b253a1e36f86609d0b199c741c9130d913a0648986629cff0afc50a4e7d8c861e0a73dc03d084939e60b785989043200c4104e77827e02740664bb58d2e2ed273ac6e70f7139ce0f786c49ce307cc1794e6f863a1ea410b82ea9cdb0dc41b78ae09cd71b6c4824e6981820542733c9ab0016003c00688d49ccb13bc28f489d97f61f120abc157012e045211fc23f03e516b62d687e91139398e16089e09cc300344544e5f801a237272ec18f042a07ca72dcadd0f51024604884eb0a59396631a86669caf10a44da4e5587c2146a729c4eb012e14b2728c3db0a35393e05a82a09c9b02bc08a4b0989ca2c22725cb191021129e2ee84a697df17745f78bc89c931e1c3484e47945a1c345144e458f6e1ed437e8b029c87) (ReplayFast.packedGroup 6 0x2e0e0028b82972f00145cb4389800a0e22722c0051c8930c60028c309833001460c4e25800a38926efc0051bbd37c60028df0985f00146174dd9800a37626f3c0051bcd01c600280709baf00146eb4963800a258a037c00500dd00de002803680e700140394039800a00e26e9c0051ba500ee002803a92df00144b74701800a1c026a0c0051a812f360028bcc9b3b00146ce4d3d800a34f2620c005188130ae0028c2a975700145d54c1d800a3072619c00518652dce0028b72983f001460f4b03800a2c0a594c00516512cd60028b34960b0014582405b800a016a57fc00515fd2bd60028af4960300145804f9d8c4e2052636c08d011231b27cdc14f02860c327ccc48f07cd3e5e2ea87c09f2b12042334f93828204a27c8cc050f893e3e6028aee9f1b08941034f839f061ee27c5c3c917a93e260a2839e9f0f050c0954de5893637927c1cf8311b13e1631d878b0d213e0e00286ef112e2bd4002834b1a821eda7c0c63b1d871e3c348492d800a3b0a1e6c3cb07860f321d2c771012a1f043e186730cea0e940c8824112593dfe0c5861e900f2d541fd8451100d3de629784a50a5924165a189051ef13df61ba88089ef706c47bcc1ad15f1380e2b28e029eef159479f4f758c761cbc79d4f518e561f52710c03d1ea238827b9c4150a85175e06d85d71c513dc61fc83c91cf53dbe4688c6e9ec700f47b14f6d8bb61f127b5c5dd17913da611d80169ecf139c2ea852c97632ec42644f658ff2006a7b1c3f308493d861b3880a9ebf17543e24f5d89be14ba7adc5931eb312f436141df84ae077a7abc265064235527aac1810c353d4e14484e5112910a62148f51884a12642644f4f87822be2798c3c91e621f7a011c59d0c31001601180049e9b16843d54e6589c216842864215842a2be22a5c54b1cc93d2e25286729e9309641c54f4784060e0418843f58bba0fd42954c7d98fa31327a2c3c30fc93b563e28ba50bc124b63f08ed48047008c15e892c98eb138462885d518e93ca634e8f289e871ddc3cc4f41857e22a279fc6a50f413cf60ee869099830c4c6604f0f88f21e9a755c0930225395e1938eaa92a331f4297491d89e21482011c023000900962d487a68047009401182c1058624744a889258ad2395a428c7790fa50016002892486571fa4428832a9b4317fc2c949738bea1f5a002c0051b4124861bf87d691ef20544714019865a0c22004c47508ee31aa003c13b026e3192002c0190012001c002892111ba23dc16188e1124a3c3c4b94019800a002400388df0032229414788d512423b8e16188dc9913177464449418312187430f85671dc524a63bd837b005317a43eb4019803224a44728b890f520c4c18d8f3c804f2e2c3d440198012001c0028019002e1dfc014802712813cf64b989249e77080c3624949971225243d349598e32390a4a4cb69112a191c28540198012001c002892111ba006449cc2c311a924d60c483a292530024003800512421e5446e491782ea05bc186401980323cf247bc009000e001449081358592237200ccf3b1292256400c8009000e001449088dd12e60c4c14789290686237c6038009000e00143c08b8910961eac6a8859d020a23dc2ca89350b42226200cc28f12520024003800512e60c4c13d8781122e00642e98f3d0686237c6e38909120e22445c4884b1cde1eac3d48d510b3a04d423e88f70ffa24d440c85a11132055c2f28e2912713cf60048007000a248446e82c91259252679e85ef0ef6252279ec77b1e7a25264a487d29e7b00940118005133e3cf448e80ff0c1a03e279ec009000e001449082cf11b93cee14789290ef60d641b6895912921f5279cc6290c561f7277cc77b0f0217bc77c4f378e1a355279ac77b0f393ca679480169e670b044694f318ede143a797c8fb0f513cb607f817f01d93cae42d885d18ad2486002800700121dec3ce856911a60b2c4904f2984762312793c5d517e13c9644a8f23911e31da790c6890d223c7e34e841292931c6c4a44f1d86f61f5a78dc67701b6384a78cc6cf002d3c5e1e58f1587862be24a0c6cd0d9e199c4a04f13902a23d2788c4b50b313c3e003800506860ccc14c4ec58a8a3b12786c6eb0dd2016a785c0c905553c2602b80550e0d3c1e2978e9199ee19da256c3f9007a315c7488426876b0ed4256841a9e0b0fec1fe8ae29e070d241a5805a968f1ed43d9834906962d1a5c1c7b50f66198c0a78b828b9b0cec19e85cd00b6123c3d94f019a4e16ec3db87b306760cf4247805a9dff13642244efd875a106a77dc4d90c453b4627388329b6722544204c9994c20d6c5254af78ef60c2c188822706ad255618582270621218653082c51431214e0b1861a906f2e8c18782511b2912763678265120e242c5c488d1093a1d422becc6f115e233224ec6cf0f520c8c19283170f4e20dc23b8065092e126424e849b0b5a1ff463784e71032233c466889110be15f408980970a6520de3d487a7064a0c8c23b8e4e905313c440985b11cee16544aa859882d305a40c547f787921384293ced10c99107e315828110650f360d78af687230c9c36d87a8856b18ac140889484771b3c313870d04761f0c77d82b50ce62f9c3fb88b91922008423c88af1712233c5a187a91d9e1d2c09d821d100a0e4441b885304ce328c1b6832a856b1c3411d87c30f82)))) (q (q (ReplayFast.packedGroup 6 0x31fe5e08e64989331fc4724b4f862e1ea2029c4650b25014667e808d0112181c30f85d300a2014c4eb82cf134615442b3855d137e26dc4dd87950d9a022404388e511c622bc5b48beb1c52035c07c80a91e62337244bc6950f3504ee1608e6680a7181c2b489a3134e01ac034806d00a60b5c7334053969e0b744d9405199fa1eca027cc85138e013c4eb80531376181c3ca88e5115e04ec02889db19fa18942a68896963b0ab404d8d3c912f26dc3ef86cd0f650ede1db84148277013c4eb89bf0f2a238c5f5813b01ae014c4dd84df0a5a174c02889db19fa0234044861e8277013c4eb805113b633f40448087059e0b2416189a3136626ac4e780f90686190c32080bb1f05014e02789d700a2276c67e877d00d601a4036813b0762014c28e89cf0c86225c05e80c313460b6c73346b98f2a2c74328405380a6321435c813b80d201ac036813b1386013c4eb877d00a2276c67e851b0a42273c31d89cb0f2a238c5f586430c82225c05e89a30ab215144db89bf07f2139c62b46b78dc21eca09dc05113b633f43be8521139e190c3208897013a166435b87b280a3321402789d7027633d46838c8d1376167426f89c700a62f541e489b71fd20234043852500da1e544728b89139e190420d84430ace268c62489ab16d214340548d150efe01443d58313038a0aba683c66b0c661d9a646cd1702752c36093830e8277321409d89ce8d7315647f0413b809e275c3ca88e516d2190432188970d7204ec3bf877d00d601a4036895f12ba26ec054809d1cca3f5a35cc04f191a275a09dcd07009e275c58689df190a271c2e9808d0116272c11d879513a6239447188af17122d8c3e087c517921c2c4e7876906b21dfc312895b00fa245436686b90f4e1ea4326864f062604ec10e8479061238144d74c7d8f2a275a586c607161a1e8c68489cb18fa26dc02789d70d9a1e544728b890f4e3f642ac89ba9a130144029863b0c661c1a63ec5d3009e275c035806900da17a476689c309ce31f43ca4b0d9a12342c58689d30ba6013c4eb808d011601ac034806d0bde26fc3ca88e317d617a44e1876909ce1c8462689ca9a1326dc4d3804f13ae181c2b38fd0961b013c4eb877d1a12146c4dd8b0d1fb301ac034806d0b4217a44e14d098ba6013c4eb806b00d201b47ec89b70bde26fc3ca88e317d617a44e184e7189a3422586cb8b139e18d45864fd99fbe013c4eb806b00d201b4367879511ca2e243d385e90ab23f644e14fe38d9e3f8a68ac643139d342e1d883bf009e275c3be862500a632144e38fe907ce34544e98d0b0872269c28e879511ca22bc32881b3139e26ac32180c3112d345602789d7077e18943678c130c99342e046808b0ed9013e0278fde98ff2e2462ac5a10f4d013e303855b1a0e013c4e986450c0e0234043805313763fa462a89b70aa61a9463f4c55809e274c4d386070792341c4e58625011a022c62a87690d9a193445a88710a9e15a44df8f71134531563038d07139618943858885011a02242a7861f137e174c359c4df19f1013e32288850efa014c02789ab18aa3f8435989bb0a42273c06186430c82225a359cd070d66276c36789cb0476277c62a89b7110a1894035806900da3f942d08c6d138531fe63f83b7088931562b286068d67013c4d587450c8a22143bb806b00d201440298b4f0f661edc38186b3067231544ef83850fa9315602789ab110a1edc19c89af0f661b345a789b31a16338c48588d118de269a027c9cf0c76013c62a47af996e1eba62ac9cb110a269c65186cd0d9e1ecc4ed404f8c0e013c2b289b6809f181c02785691345013e02988850c0e19140278c5513760f2445a8b710166143c26f8d1498ab1df42af8fe10a41013e45a8b710c0e156c027829b1fd626dc05489bb01aa0f242ab8c550a1d3fae2b5855f01a93fa61d883ea9fcf049c2cc4fe587923f8e3268b1111fa1e9a7f0c3b107cd3f7e4e78635138d3f76457888e9fb7153c3034ecd937e17bc7664def89ce37bc7af4fd98b4226ea7ebc595138509165b18b9e83a30dcc388825f03a209127eac4f31ca13f4e1df8bff0f4d1a3e3bb868e9fa30b8c4d14fcf8202040c04d80ec9f9b032428e4fcb88923bf42254fc98dd20f6436184bb07793d463c58f509d472b6c7514fc7829a30a47e2c013019d3f0e10286c89f770ab4154814b1f753f0614782a91f7f0cd419b805a9f7b0a4431c82ad0552198c332814b091e3eee11a805a95fb190c35a823315fa2f327dcc38104061ccc3ed87770d893ede101830904b21b12764c30f0b1e1b2211ec23d1d913ed63d387ab0daa0c7c3fe4f1b8ef60c2c188814f044e016a758cb4b17d63ac429585310e261dbc27484eb1e353ac65a58beb1d613ece31c8666900712440a7805a8263217c2bb81f10f8a128c0ac80930262090c401880d15c2207c3f28e4102260a2c44a4faf9f5e172c6a08bab1f630cec3da4faf8f6e1ecc19e8baa9f5b2bd41a587b69f57148432f82ae9f5313642ac861898bf1b6462f4fa78b623b127d2c021003e194a7d1cf53050e1f927d0c0c3019604aa788c4f11e22310a223c9a3001a003c00588d2876b112c1da84469f3f052c0664b47887230a2002c005168d3c060028f008b9b00142e64b39800a2ce2781c0051e053a060028e80971b00145c64f0d800a3c326cdc0051b35) (q (ReplayFast.packedGroup 6 0x2663ff87e1015a042404c5037852e0a5446a50358e6e1f6a819c61d0c3e153426d4fed82d63fb2818c6930d1140be1e48420a05b1a5c344502b827a187a814c11f061d409e0c48620a04b20b43fe4eab8af615dc0ad8eaaa0470dfc1be8e66a04309c41d1501f89be0a1447b501d91f6221c635501b82e2029a80cc6cd09821d8a80bc36d050a0aea80ac4db0c31404e3d38bfb17e1404611d8a2ca01f013c30781871b3a1da2806cce317f62d3a805c54f0a712f9e1e48be6a0130db4803c895120e1f2a0cac19503e540162ef87c502ba14ca801c04f08ca117408f812700b62bf40385001969e3ffe5fd8e8c918f2d8c42c87c50f8215dc12184a3118d3ff61e48ffb87f22f9a7fcc4df18893fde1428a1a9feb120c2344f139e261e9a7f9c2bf14013fc62cd8593028604a27f7ca450d9e28fa7f6c0a102513f2602787d71f921f4a7f5ca2d144228a46808a1e9d03013c0058e809fcb189c3264fe181a6040a7efc14b06ad3f6e3008fd98e621f4a7ebc7330fa93f4e12c873c9fa3013c006800f0016237a7e4c1711659389612b873b809e3892229c64108a51a3e027813f00b51a2e347868a8e731ce403c873a9f471dc47d14f7b803e3dea1e6c01f07993c160198f0481730a6c05c4e138062384a229c4531f9101f61d8807c9c2b250c70a4dd5897a37526f2c0851bc938d63c78e349bb718fc6ed4fc38c863f0a7c6c78519853e163958f849d2f085c74b4e078c6e381a71ec24f1c790236259808c9f07066c7c64ef581423bd2779c63b1de53cc63988ab29e47013c006800b001e2312766c04f001a002c00788e09d63013c005800f001a25ba5d9c04f176538960068e249c670ccc3db4dad8ba6371a6bec1ab077e19a268bc011037e34f268ac2950f0533d6277878299a72da46354cbd993e164a657c1990d19320e489830887730ee42334c7d8d3e1e6a63cc7ff1bc931ce18d87a898db1e2c3c14c5983460772627c1dd1897068c3c14bff8d2a1e1c3cf49df89be2b7a4edc19b0389275e2b0851c93a702a415849cf840a1b1242bc4f710ad272e38d837b0fa9271e19187a8831b18ac0c6864e937f0a5418442418e2a1f0c120897a93772e2c3d549b789be20524d9ccab0f8526be1e58bd493570714154497b8c4e19d24adc1cb035124560d582a891770d8c31381d51a2219d2303c62705c3075445d408d87661052045c28f0f05022627385d51899021e2d385a50ffd01f61ed897a80a31d04362404f809e26ec303855b19a6275a027c2e10c0e15a44eb879511ca2da4028859d009d01ae3e2815d0a5901a672b880a809f021c4d982e10c0e15a44eb8567009e277c3ca88e316c61544281808d011602246dd85d30f8a0d641d04051809e277c17086070ad2275c2a889bf010e26cc02889db00d617742ef806913a61e54046808b011223944718b8916c61e9c3d586cd06261da4036c39f0e1633ea034c04f13be0b842b489d70aa226fc034805113b6256c03e89150f2a23944718b8916c61e9c3d58221000e1ff4683880880d7181c02789df05c215a44eb8087136601444ed87950116022447288e317122d8c3d58c4f0f8901a602889db0b5226ac3d388fb11ea221c42c805113b616a4170808d011201ac034806d135e26fc67a85510c36174c2f289c309c215dc238850a935f0b8402889db09be0f144db85670c0d26ae02889db0b520b8423d86070ad215444eb89bf134f137c5ea4325864a22162d587aa878b16a41e2850a810f32bc02789df06c602241708569010e013c4ef8885011a186c2e9810101ae1f144848907112238cc42f8b890112221404682e10ad2186c2e9804f00a2276c1c7806b00d201b42f2838b138616847a68c47172607c418989ab135e04145d143cf8dae098c3a5404f85c2022404386071d9a15a42b384df13ae26dc1e78795139e23944718b691712217c5f5850d0152013c4e583f90a5e035c07c404f80a2276c027806b00d201b43c5872b0fa6174c2f489c3134715dc3d3844d0d9a1b0a1e7c05113b60234044859d1fb2187a170c9a317fe0b844ef86071906137c4d1805113b60234044806b00d201b444285650c3e31b44db85d31fb2270c79184df009e2da45c4850d0a163d343d383bf07920f141e083130d9a08844e38c590cc21a544e58c7907f218bc13d8ad2874b25241e742e18c0e320c26f89a3011a022c0448d1513a60b8430f85d3074a1f04385876b134e31cc63e49a79906268c4ad807d122a159434f8699136e271c4d389cb1ee21d9e1fc8eb110d10e96641808d01120b8430f85d309be35f44d142e180a2276c4d1808b0112167444289d7074a241c5c482e118961eaa1d2c5030c0e320c29288850ada34544e984df00a2276c63e859d12b60234045807d122a23944758b6917122c64286850b0f4e1d9c36689cb0eda1da465e870b074a225268ac9a31a2a2ffe16789d68ecf19ac027859d0ece1e9c285869717fd345602889db1906181c26f808d0116022444285650c3e26dc2e98cdb13961e1c68a89b30f360e8c1d0869506260d644e387c50d9e35ea68ac2c71345342e1c581a10621342627e87829a0f1c446d64cfd84361d4206dc0db0bbe14b2253cbeb16c6129a589c4ff162533760df82ae990726fc6418fdb13ad32365f88c859212241c4438b891fa6142a5ffc3bf17fd) (ReplayFast.packedGroup 6 0x1e443c1512996c61f14561512797aa2afa887cb6913ea2a3c5ca8a7e8d4f0a5403c80150bfa1a9c3c2910f0c721a8c32e86950f06078c27881a907ca0c142408596a21f17f43538785221e13c42c984b70fa5443e00a85fd07d60d441f48487222a10e48874f6f94b23dbc50851258b2e0be43dc46a78d4e197431c85fd052a01e45db81e303520c142cb8595096e2142891cad5157d44861579112a23f197431c8295002a0f9424084870b2e12fc18284170d0b1a140d446a78bfa2edc353911d886e446e21c8618a2330b044fc51178c9a2aa25dbc78b176d44562c984f107d60fa4243842f097d444e55f8a2b05aa2962888c5eb02ce186a887d0d10c3110d621a848707c944363c7853e8b5b11dc2d6510b823e052c1874f699ed222aa884c05b08ba375a883c28f0d8a1b8c6ce90299f7e40a2882c2550715440e0b580a101d9440655c85a1153510861fc84df084221c442d50ff80ae01641aa50fd8086040a87dc2970621014e27e80529db70da41b58ae098673b6c61943b78a7e14f425c83b6a1a7003486950f986921be43da50f789e23c4464f8598a1eb16ec2788e450f661b9c5c6814102963c442cc8c9f0a4143ce3b48247044609ca878c7771bae367475150ef98d6142c2708a88a1db016c8518540a1d712348514c1789b2305a874c78305220a4c01d50e78c663cf2872c293052243822a5c0c90a9537f60858dfc9ddb3bb417650e38e521f52870c40f0075437e00788d8a1ab434486a50dd9c4a1a3286dc40f0d21436626d8622a1af092c3b450d582ea12f412c90d38016003c46d50d1897a05d412c800ca19f1cbc3968e80a19b1c8c3928e80a1971dac3b1822f04e543264138800a18f119482450c584560aa2861c2651aa943062078411001600ea85fc00f0016003447850bda0e23ac433d877d0a8511260208448a177016c1f1851aa17318fc31e8036a16f34f40678055038942d61158274a1671574825851ca16306fc15650af855a0aac4ae8e99214542b60218100a15707047dd8666821317ac08450a985260a4446d50a789be2b4a852c491214a0e7c0a4805b04520c341848163052e16d409550a5892208bc02d81431f360c2c123829504ea1b841044ebd80123af24a8c4df12a21e522a0c0c5055514ee29d85408af716842bd50a386820cfc02d509fa13e1652850c4f11886427e2c9811f08ba016a84ec77d0d96246471e509b89fa13fc46250998f361e742b586aaa12f1e242a48ce49b330cec6cc42cf859e0b244f341698c4605a430c4af985e60bbc145828d063e0c7457c509586861dec15487b5179608cc24887028def1edc3d986f71e053bc60df8666810f23944718b8916c63b2c0438ef10e1e17643e04ef186e23ab477888091f69021e4718b631d9623945c48ead0f8a2e942ed880915c2021c7da508f8ef2423c3948727001a25ce1bf8972a1270104221509184020032847c77910a21f540ba85f306fa0032846c2c31445422e0d0820b00f23774844c6910d121a5c20950878e6e1f52842c331065e016a841c33d0676016a840c77d16621b145808235090a1c2283fc7790efa1cd43ed84b90d213bde3bc85f31ded299e1fc85d514cd41f61fc8ad2a0f707e41845079855a37aa83bc71d0e3e002a83ad0750c82190c45450758d861b24129871d1cc12bf63be877715d1275e05e89d6809f013c57e4803809e200a78dc04f1e353eee0278fba9f83013c7e04fad809e3eb27d7c04f1f5d3ef60278fbc925b013c4964005809e0012780c04f1e01173602785cc9e07013c7814b8d809e2e32676c04f19d93c360278f0c9b37013c6cd4ef9809e3be25c1c04f17052e5e0278b968713013c1c44e45809e3912693c04f1a4d30660278c189bbf013c6ef4df1809e37c2617c04f185d37660278dd89bcf013c6f34dd7809e375a006c04f0019002e027800a801f013c0074701809e1c026a0c04f1a812f360278bcc9b3b013c6ce4c81809e3202620c04f188130ae0278c2a9757013c5d54c1d809e3072619c04f186530b60278c2c96e7013c5b94c1f809e307a581c04f16052cee0278b3a9653013c5944b35809e2cd2020c04f00812cb60278b2c80b7013c02d4aff809e2bfa57ac04f15e92c060278b00a0e708841954f87861e0c240b68f86a0e3013c39d800b001e003401d868aa0df1b84363506d809e16f42dc805aa0d703240a381491e161e0428e4b3981922ce2834c6370c722372833c04f1e061ed411982ae9cbf013c0078e5e9a5b013c2fe85ff1a594196564836314b5418e3bb87792075418630e86210912136a7dfc04f1f7d2ce60278f0b055a2ce4118814f06a5417e11a8233056141760628996a0b7013c34e8445088215ac0205059809e2bd43625057809e0cf419d82f900b62c0c22e85969cc3013c0078e60a0ab12dc829c4f70b36215c2c9905182863fb2073c0e70a7a13bc27d80ce81cf026c0734d9f82ea367a827c77b0efe1a344cd904d84ae0772825c04f0b86171c02d47c98f92324c4bd50498d921b0c1298206a08f013c006800b001e2292820c6c320821b1a822c7770f9a1b0a821c04f0e36375c36387d52083190c81fc251040d40f60278fad0f6530c60278c30a077013c1f08e550cc219944c584910466016a81cc4b30766119a230c01508c20822084c04f08ba016c2db81190b29))) (q (ReplayFast.packedGroup 6 0x46028b5c5d30d5201d41df8ac1131e1a9c12a825912b60d648d286910ef6257456187c51212241c4588b891bd645ac51746a7813a1a9a8d2d19106a20d641df86250efe18f4038809d215e2b0c3e28909116219346f58aaca3470d448ce85930bd20e1a8d0c24b04b246443b4519f81423bd43538102a33b13f427f8070a337263c3d4519984762b128cac3e907da004c4bb5191886e121c1f65185890e1da2625c05700b20d4a4adc42f075a0fa2105c20b12b6463c0068c4b232a46148c851958c7219748b751919896082c4ad918f001a0e0487b82f909e2327c2c985d3023e0a54125825104b20d641df9191228646548aa519794aa0c845135195a28600548ca86ab07ba016c0dd8236a32b1a943b4848707cd4646625895b09e2082c64f8593231e00341c09138a25344a447151898a3a03248b8c2cf157d312e105895b231e0034128825922e218e432e86c52312327c87b8c4b020a05043dc855b2321464e16089f6a3232ecc00682510c7206a412c829104f61b148c845358a6a104a8c8c3592261463e0ba816d188546361328a54a317061c02d518989e2004428e86a721ed461e4c786530f5228fc18d8a26a2e345c48c2c64322f545c603a895b09e2005400890f702521a9c02b8e8ba2da0f9a4adc20b002a3a2c4ad86390cba44fc8b7800d024a05d42cb8c9f08ba08141f286c50d2e1a843a0516f852a09548a0c1ff035144fe1c083830019256e7458295041600541ac83bf07d60d441f480591f8610bc89f8175001a2ecc0ff8381228245bc352918317a245c44ad51838ba646066948ac315521f1448488b10c9a45fe4c78ac0a2df05d4006838122dd45c63be87b905f216628b7cfc3227145062e9869d226944fe7e18295224a165c2c98125060a1df43bc800d176609641c081a91bb606ac8a086a515862aa45608ab3222308ec55e4e8b802a0044888877d0caa0fac1a880571d16164a888c20b22de10dc21c913f0cba1a8c8b88c9f22f64444006517d85b627928bdc25904a21b128b8cc4b22e205d40068bb304a206a414891799bd645de50a9175857e28ba8b9ca19159a0b6451951718b2e04640068bb304a206a43c08592a27f082c8b7842f087200541df83eb06a244bc02b8c4b0022003409482590d8616643bc8ddb0f3a34a40d5913ea2df00541f483e50c72197402b84811897312c897c17502da165a625c011001a2ecc09482510b321e040d446a7827e04a2105c0770d4e01e41c6912f09e21a9c03c8077002217f457985931e22115425984b70252015409f820b189645b621c851c97b709fc5ed516b931e31cc5008d4d147d312e278801507ce18e432e916b18962cac3575131958244c4472884b14562f6c5214c4b8f16312c348516b8c721a4c89e877b0fa544be00a912f08aa12ac25a911ba2360f928b4c0a914fe302c55f516781fe04040a280d2a2cb2a0426f8a90a2c713dc674512f8d4e01e403b912f0719458628784df151d457e51d84df1471455e21c842f0a7144be897865d0c721a9c03c8077002a00442fe911f0b2604a43c0805700aa0f9421784370d2e12fc398820b227944be353807900ee005400883eb06a2015c094838d223f17f42cb50978ba644d2353c079052a1a9c84b8f11060a447c31c865d0d2644f288fd09709e21a9c00a8359077e447c352869907ce12047e1912f0b26174c8ab915d83562b0c8ac91479a5222c48a3515789e2164c2e98fc31e220be414a9156a2b72f748aa515992121f128abc69906b20aa48aacac30f8a24248a9c8b11552453669491378ca228ac0d98a10a23f1a9c1ac9137223e174c25a8fc32269447e84b84f1002a447c2c951478ca22aa28a0cd29227f2aa435c8abea26f00542fe912f223f115489f50978d4e005484b86a50d3e0fa284bc5e70d4e425c00a86a107ca1204349865d0c720a5403c91410b2d44563ca8ab6a12f1a9c00a83511f8644bc89c80150d4e0d4489783bf07d21a6c88f877d1f8634a41ac8597222a0c1438591370356425c3e1890911621fbc3288795155944de14a8079227944be2fe87272229447e7e185930ba617f489b5097959a1ae45584ed783661ae24a0c07900ee2f741c546a7852a01e4897911f1e2213c418291430d4e18e432e913c8d4f0a54897911f09e2450c78882f90f721a9c1df89410ba612d47e18ac11a52263c55e8ac3228e3b5a4a0d12f223e13c478882f9023e0c14353807900ee0054008859308aa12cc1f3805b212e10e421d851d229a06ec06689410715454650b82bf1461453e50c82bf1465453603c8077046e09dc1cb8bdd1f9e03328a1c63f165d447e89791430d46179c88f514b87f229b28a4cab507f229ba8a1d12f0d4e00541f5835107d2121c217869d0bce450a694cd291551451e48491179162445a897c295225e18e432e91471e2213c41f083050f0606a434186aea28f179c897911d223d451621b8618a2873f0c39c84bea23f450c32e86390d4e0a5400a83e5223e12047e185970e720c1434081a8a287197431c829500f213dc3c185950f1e4506182913d83c606a2897c015225e3c4489e84550b1e44fe255911b07cd44f689784f10d4e3f0c89c8592a2772d8c76b8ac2a273174c89bc359226b2b0c3e2913392121fbc898c795157d44be2f3801507d20fac21c84870c3144b62f38592a257) (q (ReplayFast.packedGroup 6 0x1a7400b823b1e45435646d80730ba6456a65ed18f238e174c27883591d4a47442cc870b097a4354182800f0d92235c8dd86250eee18ec79187cb121232445f08cbd217d46062f491dc93af47742e991d909e225dc14f820b06b209641bb838104a245ec8c091d10efe049c22e8ea5061e10e44eb83131f7e1474060805b06760b3c3529151229e1f144838b890f52478c36791e594aa0af451351e394b6478615e8a2c859f0b3c8efd147145d47768ec918f09e225dc14f820b00a62c4c8508c430b2601c4455807303fa0be475287b91fa2477446d91df0d8a18ec791823b1f52005a8efc8db00e201cc1ac870b23ae2d9472f51dd853e25dc6218303214207f4278859323ba1ddc35e87d2a3bb13c436291db8f9a1e0a8ecc977053e082c1ac8351225e3f9c6e2918123a21f4425e800f0ba60fa403991d523af1a9434e8740a3a31b0c363877d060a16628c0c25915b601c26e2c5930b2e1df418286c892ef25dc8c0918f053e19548bd8dc5071946ee0058b9c9b8b46048c7829f12ee195410583e107c617a4278917b188637140948055027a40fc36291bb0719325e34f8c96a377164c231871b2333136c30f5181853e25dc32a917b041646040ba8dd5001e37a435181750016003c2e983590bd247528c0c29f12ee19541058053223a37a26e2c4ff1b8a002a89ac16d00de13fc2ca4de9a38637a41f24ea3827a186a4bbcea304160a7c4bb918f226a0e328adcf911cbd44d6105829f12ee463c2f4910589e2164c2ca8ea50d4e45b2751c20b053e25dc278825904a2092c4cf8adb1d4611740388439086e275c28e80c30182016c0e38237234605a2820caad159a2b2c8cc8ab692ef0d44897899f12ee46ac2c98dd5097a3fa402c904092ef0d444bb800f0b320fac3be8de980b241224cfc2591bd2410214fc20b053e44144cf83db21ee049c46c4b9d91b6174c8e8499f84160a7c32e91052376460432a8359077e44d434a86a30086470c7f3915b07162f7446c84fd001e47242cc85d30bee267c1818d8315862e743c188690f2e03fc88d515b9fce456a89ac20b053e197488291bb23020d6489a91d30ba6471c8ea800f1282472a8eac8dd1f22236a8e9cb13235e47228e8c7c5180a23728e4cb13167a164a8ddc07904a2092c8ce8c9f1fce166403882f9023e0f648dd51c7801612d47f3c4ff1fcd44d62f4838123022c4c59e915aa20b1ecc8c0910509e244d48e351b595661c3455e5161a14632961498ca4a23729b45088ab3151e46d44fa5105a23644148c0829f0cba1954105838d00f2467464f91c70d3e45843bd91d10b3145868e991cf0ba646041c68079193e46741ac83bf2392428c1ec807105260ab405485e514fe2b0c3e28909110e45828e9d181071a467474551d18d4e0ab48e7d15d1585471e88d9181071a01e464f820b233a0a7c32e91c70ef6166435391cd855a472e51582c3157d471e105829f223644e48e351c985621a9c2cc51c7a3020e348ce86551d15471639f8eb0a38712041d783e4a37b1e54898ca47159a02e4517511ba20a460414f865d04160d6488d84f107c643dc08286a7237a1dec3c291bf2262470613e8a2aa37b0a7c32a820b0bd23a2a88dc37d0caa46248de87cf0b26327c24083af0956446a8dfd0a3055d46f68c08e8b0bfa469a882d105070d46ee11b805aa373292456780b9146146de51d80b9144546d61fc8e7aa20b17a488251b1946a0b14500518989fa13fc46c5187a2be28ec63b89e4a30301dc64f912ea2d709fc18a82eca2bb28ac05c8a42a20b082c88284fd09fe46740378384a20b16542c9816d193e3ca603c83849d171e0c2ca8593014a2cf214fc20b1e5213c48c7829f21ee049c59e8593220a0ddc74551059e5213c414f820b21ee049c59e85930ba60be408f8305231e0d641df916b07163d24882824b00e20eb41e983d70762016c11b91811c9245728c0c6b122aa46240e3516b8702456e8d690de9d17179c86f4cbd8a92374a59ecc9f075e01ca14fc7b31e52463c278820b06b23a2c8ad838d197a44d42e983bf0d6210e41e98071167a2b0c56087c5120e2e2448488b1230e466c14f8a2aa2b73a2c794918f071a0964125915b197944d62ad9134a24b10bc8925135a26a14728add15521ee1a9c40951558c161da289ac6a721ed32f679484f100f232f2892c3ad08253a2e2f48f2921ee05b435384f10b2612041d78e8a9e5345ac1a88f29226a082c892912f0bce469a794d13522d60d44897820b06b245548d8915b1e5246042f3800e9e7b1e1c79e51818ba60efc8c083e8a367002c00b4f2986a22c4c2c984fd07d2237c46d8f291155456e105916b226a46c48aa8351225e46441ac83bf0d4a1a641f483ed09fa003c02c8593097a07142e9876922b609ca8d8d15506a20d6484b8b130b2646be27e88d8a2ab0d4489791ad234d44d68b5835104160d6412c8255070246742cc8593024e0be4181913500e1451e15e8a5ca26b0ec44ad83bf0ba644d47248ac322aa1f1415489090356451a8d4c2c9149d45ae105916b06a244bc1c68351235a25dc8d451ad8bfa164c8d5c4fd09fe01ca8d4d11f234d25de007800b12ee0faa8d3c00f234b002c46c51a3872a188a8b5c7b322d546867c987b8a2d701d41a8820b233a16648ca85930ba60d641df91a10bd2468c8b591818d3a) (ReplayFast.packedGroup 6 0xbe4182922d212e0ddc00784bf0cfa1e0a84bc38b049608dc0d5917f1552425c329522d8f1e14e28edc4fd0b360c0c1c0800f23b612fa915c64d115e23343a58abca27344e4914c3810bfa003a90fd21f0b62082a913c59b06061e0a911c1fd0d91487e105848d07da1a6c1c38dd5075e0eb48c8922108720ec427e92230b360c1457d83030f06448c813921f0f21489652c82df1421488e1c38dd5075e0eb48c89221076205d489c917b15b61c74007522187020e0c00785fd0e4e12fa6eac20b0b623752662cab11592331456751d982ea476290fcef50a75487614a81c6a43717e48b18b2d19c1486651882c113f5485e2fe87311b5d485638d86c4a2c717e48b14cbd851e32f26eac20b070e12346128c290caa197434b86a11baa16dc02d92110601484e0fc88d8a42345ec0fe86c50d92118c3a051b79456311c52c515b96060cec7224dd58416309461486a10cba19541c3848d07020dec13b8dd50b6e016c0fe82f50d8a1b243e6858517bd3756246830092c7269c47443019f82472a17ac30105ea08da1c3c20b091a258c32a865d070e45ec6ea920d22b5375600a89d71baa05d4007515ba2b60e1c4b1865522f6082c8db84f10b0a30a436186970d42463c3a051b7841616c4105851522b60e1c4b1865522f616741df8c29085e1a5c3508b47071a05c429d8791225245cc8c09131134e46da907c9a7240b46dc54b4b478b021b0c25e87408a2b14545a3515b870e258c32a865d0416123490289d722b648362d88d0ea40b16043e886c2a2b70e1c4b1865d0caa082c246859d077e275c2db85b100b630a45a3843b086e456c26e84ff0b0a1b240fd88e917aa23728adc05b22f648148ad817102ce0dfc08082cea413291c65f8a2ea2b745ec1c28dc3204e456c3c1904508c6408c1608446a40b48141c2902721460aa41588293019d48160b38620a2b70a646828b8f0015275e27e89d6a2531e0c681829300dd275e009846522b50e566148b47085e458a1c3c9630cba082c246859d077e0e540ba912907b64814904869f0bca179c2db85b5001e016c128824b046e275c8518386a417286451982d713f948261ca92052271481e2db805aa40b17a41ca5129841616c41ca820b12c6197432a848d1852343c34b86a10bd2174c1ac9205225246f2902c57f0bca44ac148829311b147763bd82910526374a1cac20b072a004c27e91dc93af46e48c08ac3236e31ac44388fb13ad480e5d98690a40344c456191cd236e02e44d38a20a3ff32fc51551fda1460aa28fdc2d7145d1fbe3f787ab159628c416d89fa8fdf23ec47a87ef16c61e543e18acca3f32a144d38a94a3ef05340a782ae872b082c2d88394a31f01dc8c749d7945632fc521439592c6197432a820b091a30a45a38d0f086e1a841ca89d6a39b28e48af8bd493af12341c389d723ee428c154809f2399275e4eb91f7a2ba45ca4ebc2ad13ae473614888d8a35306a4038518194722a1c05c8a20872b16d42468d0f0b3a0efc2db918101520e5426e84ff019e409c5608d3b23510e568ec86a70b36327c25b8079070a18843e98189072a1dec15480d4a35346a45428bd5159546a63d588fb110e14448d48a82a30312342db805b23021e048e65181a3b246041c2862103120e5c1ca82b1046e083c0d3907923eb44645175181a3b201e4128824b06fa327c11b859b069e04a405282ac93af0a4c15649638416275c8c081750b02267c4b18adb23d712f4007496393ae082c8c08581133e05d48fa906d1b8612341df83e7086e47dc1c685bb02ea16743e885fd12c6002c7e8862523d622aa8fbc175071a05d43e88197070947d62468c251fd200546ea800ea303082c2d891809b8707ec00686431b8547ce18d8317143947c6053806ea3df28fc5c98a5493af082c2d889d6a3db428c15550d784b2435a8f5cfe3002d47a600791e7801a46928eec3af22b525de8bf8976a3b301dc0b68c9f0b35275e10585b513ad463e03c838ca12f22d45888b7111d61e545418c6b1525275e105848d07da30941a8859d06b20efc4eb918f23b2425a44ec89d15854766352869d1d8d474669d87aaa31f082c8c0cc2509fa0d44009915b853e166a763cac122fe2d966948b649d2b2a1454a89a715952d963d3911711f5275e009829f09fa17a42cd497797121e9c560429f828605b4094420b86b2082c14f897713ae195432e917b16ca0f6c278918f07c20f8c64b8e95238e01cc8dd869f0d2a136c3a086c503fa0c0402d8bdf0f2e3b1c28e4e95992e13c48bd8b132142310c03981fd05f20c0c362823717be1d5c33e8740992f13c464b87d10f9e1b141808782992f13c48508c4303fa0c0c36287cd17bd2d9614f89d70caa45ec4bb820b06b23a545b28175238e325c35183d51739325e5b2817512ee0a7c4eb865522f63a5410583592386474425e800f192e46ea5b2ce95053e275c32a917b0cba25dc105835900a62c4c6e2913500e6236c22e91c31a1e1a5c3508e5f1e46005c3868b649d2b275c32a8977053e3a543e887cf23a21b142c5830117bd3a564bb838306f60a7c4eb865522f6197410580531626371403988e108ba343c1648e5e997b3efc15749d792ee476427889d70f720cec19e82f91d2a016a4ebd18123b2463c4bb91dd13ae471c14f820b06b232f41e988ab00e6236c46f90d50d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc10587d6a11717fc03a80770cba195464f85930ef21e0427884f709fe1f6c037873d0d2e1a041f281a900b2422a943c5ff00ee082c3eb87791b4216542408c9f0e361af2815c3870caa082c94384f107c60f842f48c430b264a4c94b8af309b64a648158128a533002c08e926300b54a5e2f492770b254a561908a34a52717a493b92918e361f62947c2c91d99369e0a08da6a51b0fe462d5287841617a4943928b8ef21f5a944c12900ae04f41f28439086e186a943c5e90b2644748e152858f0237748ce4f8982963e22941c055023a4a060388206a4ff060c07d527d942a49ee1628a5ca4f3470c6f4925d001949de64f92530bfa1f62864d0c9036d49d6605813917a923de47b8794a31b463450652719d62376c4b7510f81be3c1286ac09b006d0e1e1c38b6596ca1eca44eca2b0f2a443c4724387913a0e1c3be84f109fe30941f583e923220d4402b805908721b0c3649049198b2084429c5eb247d20860949091097a165a1c3d1eb070e17ac9138595087210dc4294387870e331493890d52082174c1df8820a4e7497422e92470d8a07dc927525d8d86094c36450d5913a331493885e7070e47ac92e86b108720f74939800b001a411c869836d21a949ce31d872f248e1b140fb924f0a3949c68f58593220a0d42937caef147d33168f585e9244e164c2ca8439086e0d4430d8163220920863ca88e511c633144578b63104249b67b4870d1b8e29127b4cdc71481331647288e3115e2d8c3e088209827002c6094821956220846624c139fa23c8c0068f6921a523fe60988fea4d70b0c51648ff801623fa934d24700e123fe7e88f23001a22ac47f8016a4cf01d43a086bca4cb01d43a052638e6607dc3625261824601ba92fc6cf18e535de3c58d76a4bb18ec6d88c2507d60d4402c86c91cf242448245231a4621f0a672c5e519c9496e30f81630315496611d8a5aa4af17943c8525589be149a929c4b7193d0e1e44e838716ca1ada8c5c36314690e1e44e83870efa13c461283eb07d20d4402c86c30d92412438e90910bd644721c3d1eb070e462c73c8ea50872060477d525194962b3c519831b05e1462e44e918b0e3e41dc38e924d801a490e45482cd11b9462e44e9249086e10e41c3924307ba3bec0cb918aa48f190c922d0910d89490e1f5835100b21b0c36386431f62081a1c3d1eb070d490632181fb0d9148be73c845d0d7a1b062f58c428d7b0464091924300b50e1e1c3889d24921a6c217843b08721b049178e7906a21af428e85eb0b2a04fc04e8fed02c614ec080879122520332917c6c1113a492421c922f07ba491428e522f86a239e2360c89d0d821c7c83b871d1fef398472f82df1d991b0644e92490d360e1c2178439041648bc1ee851d2496118c92692510c861b047fb924703c2016c136825aa45f25041f5835100ae164c2cc86c30ba604146828fed0c4a1ddc321853f248248f46e78dc91212241c419922f22bd49162f59244a4a31b149269091249e07dc923524f80b6081c0608070a49b032c061805b1c5604d2925c59324721662924cea50d5a1c6464552478016398472f82d91ccd49162ca91050d1e0274921ce2b00dd04d609a88e0a4830fac1a88059189616640e291d98d4e0aba7fbc05707d6147406380cb059d373e13e8ff6913b476444e84f109fe30941f583e923220d4421c80571b9e48fe2cb8853025148f6566923b859a286291cc16f0d4d48de3928fb0913b22748ec8dcf8ba6373c5615235859a2842919cabf0f2a238c5b1920d0f89373e55f879511c62d8c6e74f2d86da29224afc10312be3cb2918c36d148522768f58593113a0d42917c84b23e63542914ca3f06c22952913cea507ce12342c9520d94860d8452c51d984160e1c3bc8028a27306cc5184b658b7630921c3c387087210dc5b24fb184de1da2763c00b02512d962f491eb0c31250656582cd142d22762c9910500ee327a1c3cea507ce123417ac5e90b25082e1ac820b091a0e1c4a082f509fa0ebc1d683b122724764763865d0d3e1a545b28739240e2274007838b065e179c2cd84bf060a130411b825d1f622b0a256cab514de284c5489165095a27da7d8d1b50f86242c468874f157922762ce8359243e0c4c17c833b0b36174c560889d0f553b1e10585b1070e0bd489c84fd23b20ec41d78941041612341df83ed0d4a1a7427e8b65241a16747d88ec6a43b179c25f520d86b22c0c02d811f2306166a5b2c4fd24521e1491342f592820e1c105848d17522d9490686550cba1a5468784f120da0bd4908520d841647ae24685b107d52d96105848d12822d9432a865d2419476e00688d885eb0e041bd878504ee0bd43c14b65841612344a08ba9070e16741df83eb07ce14642dd869d16ca0a3c7df82aa96cb45fc5b291509bab0a3c90e4ba98d3e1a941f349419baa2ea432e838709fa44e48ec83af041612348ed8abf0b6e016c8f5921f001e25046f5521f84a2092c11b51eb9f7e37aa8edc4fd06f648a42cd82f906060aa48894ba9870e375489c820b0b622ea289cc3b1075e13f4364917b15b60c142cd817523d52ea610585b51751425e53f8a8f134e2afa5d4c3871baa13f48ec820b091a0fb421c9191243e0ec41d683af0b3a0d641df917f227216dc02d91db212e2d944bb8ab9158e2b3c4838ba8a12f476c27e859b0606) (q (ReplayFast.packedGroup 6 0x3d4278809b0d2a1a7c32a8513104232c47454fff94b20b145084e8b89e2197487b8e7924963ffc1a782b0996349747ad8cb09043026c32a865d0d3e1a8c07a83e309e2208464f8077096a12ac74592b30a2e0ab2959c51d1f9a032c0c5861a9fff13c432a90f70f061a9c3cb851c904313c423184db10421e5c28e8fcd019605a2410c9871a063ffa07ac09b0d461a5434f865d0caa144c1058d0f1852208402c80570d46470c614869f0cba4acc8e786a32386028434f865d0caa0ab4925877909fe033c3ce80f5074209d4123824903524672959c0570d3e312c8e792af81420aa294acff31435498e5078a5705a228a2907ca0d23ff0b1452a51f5a32628b27ffc8a9058a2382289c20b0052026a1c3ca07149e0b4451040a18f02166473c8d0480531e14014409b814216d4050838701361a5c289409b81420e1c04d86a10a250e567ff8b9281370e540508515091a16741c3809b0a262adc5668ac50e1a2b2c523865d077e0f84541913122ae29748518aef1212221c63582a915261e048ee515797262fec671409b872a02841c3809b0a2716c4614409b891a167432e83bf07c2144c27b809b1bd6179485192b122ad026e21b842f0a2a2b442f291f50a76053404d80cf01e618828fac4f70bca455c8e6c77b0559144e8fa91cd059247e48ff80a90f2a23944718b6916c6144c5438a7d1c322a028ffd0a3056147e652789a714a147d69079180a24f1eac8f992951435370e8e88ac0872b028428a848d070e197432a820b077e16c42f48c29072a10bc21b8dc30b622a0c54984df0b6e016c2f4859d23f2409c31087d703021dec8fa912721460abc93192170016033a8fcc5b115062a4c5658a470b3a297480ed01d1725370e24685b700b616c42f4859d077e4abc8fc86210fae1de43bd8ad5030247343ca88e51712370c93b91ff23b2166a6e1d263242e370c85f800b12c54ac63bd82a8a55f167418989bb12814ab61628a6081431ecc05052ab9d1a38b43e04e139c2619da954c0b919c62872050c0a1253748d455f4c9399262bba94bc76107414a262f38618a50715747e6527989ee17942c9525b8bca165c30c855124b549b61618a2a9d171dec1488e8aa49b13dc21b842f0872179430d853b030e3fb42ca523396c648343e15231948a02e451651bd8bd6165a5bdc4f716f546a63bc8e78a0ef29041b08a569c7346d43ca88e316c648c26efc1731bbd37a69198ac29bbf05ac2cb42f19c722a1a09ad26d0f8102861c3865d0caa082c050813509e20f8c7ad8de905e241dc36292471bbe46f462150778e3e41dc92642f19bd20e1c32a813505e2028432e91a89bd30e1c09a83e31bd202828ded1bd032e089c138924f8c1e0e7a8dec207249e09bc8aa851ca35313c47ad91a90d8a491c8de8ddf1886458428e92731d9a411c1b091baa2c3182c8b04ddfa506377c0fb8ec6a37b13c47ad92470d8a434c46d9273048e07dc28e91551bbe047462151a98e3e41dc7fb5161a1e61b126f4c5eb18861af40b187550c3d04d61c380a10d4219548e183e51bd21b0c36484870e3a4a8c84840a185e20e1c32e8655026a028434b8db124f20f8c8de92891b621a5c26d91a909e23e9c3bd91611a06490a944cdb109b646a427887830cfa491c7d39161237e032c09488a511b64a2462151bd870e195417880a11b621a5c93c83e309e217ac62186bd0cfa44a47d351a989e246a48de913111c62d8c94d85d3252d46a68d482a8a4f3470c1f29279090e4a8a952c26110154a8e2f5859702c6187a050c0a10d5d4a8609e8d04a167031c859529ba536157430c4f5b88c63d6a7aac26b046d02869508387086e10e417886551eaa4a8c05085e50f221e0c95292a785263e9a952cfa721520a44452928986da2e72050d12d070e0f8417886550b2a02849448791014a1e0a951d2a1086e10e47aa838707c20bc432e86550f0213fc951908b08c6179c9448596a54713fc9215293859a22a2050c3df252613dc21784390cba19542ca91570a761dec05080372117424484552a185e20e1c32a911d0ba617ac2f285e70f224a843c191a9237a44c44718b63252d4a8627f858b253f49747fb4f5988c63d62716ce2d14b5499e93386a6a53b3b348238e8d21a54a6e621861f027a496a09ac2f1070e195409a929d0d2e36c494f83e325350d561168354a53f0f9493c84870bd6060430f529da53a1aba410d1c307ca37a436186c924ba015c008882100ee1d0294ec13505e20e1c1ef929ba1463e9e6f59130869f05046824135870e197432a8c4b069e04d434b8db107ca13c48d48fa6a52f372494b51a98ef60a44149912923513e9e27887830cfa1b14113805b01960ab209acc4b05e20e1c32e8655026a3e9c1f25297859229827d3c4f1069e312c89692871f4e0a4414991a980e23fda7d3c4f10f0646a43c880c31f4d4a4e27b807724ce17ec2ca4135870e10dc21c834f05e2195488e86230bca051c3c88353044e1b242c587831a060a4c09a5287a25a17ac9338594a503229405c88d4a25b118c89651a9a11642441139280a1171b1471291a90e813d562f58f54a0572a3463b89f29b431f6c929859685e3082c81585ff2516368211fc2f1047e0bb26d0c20b205617fc1c39287211635dc03a865d0caa36842ca848102461af403786bf25261dec89e5293a056) (ReplayFast.packedGroup 6 0x4aec358924912ba179c006923722e14aee35c809b16ca10e428b92b70d59484e2e99212a56f19741f18cbca55f2afc952c9f505c6284294fc36314b1499e5b18f5197e229625b2c6b909e2147406180cb1f9a026c1058f5124ce2d9434d8ea507ce489c73c8487253e237446982e311514a7e2f392a5001a09bc0b44b658416026c35c84f10a3a3d445b286b0a4cf13c428e8f5116ca1ab2909c8dd11ae234c46288f101ba352a5b2c4f10a3a030c065828f07ba2d927a8c0c301960a3c1f18b659f7e016c90983088d73026c10586b9091a30946148fbf1746049c93346b98d7210e41f4865d0136082c5b28fe7051e3d4469ec5691a793d46105809b16ca1ae421c83e90cba2f7432a8f5122453fde2f38fa29ea346f47f38bdd1f8601cc94f46b98136082c5b28ff707d60fa48c8895b00b21ae4352869d1ea1368609285ff1b413d467f38bd1051e00a48de913b1f8634a439c921d182607fc1848313065a2b0c13c91b51566096c0e68675218a22e45c4919a8d733fdc1f486b907d6016404d820b16ca3f9c14791bd1ea24abc1968309256e01c410452b7851e0cb4184819b17b94abe34d8279223a179c46c92a5851e18fc00681db03fe096c188867d0b1a1e0a7a8c09b04162d948de927907d21a6c1f5846d1fce2f441df8db11ea218ec7e18f75217e236c36186c911ba23a4454802b0392215400b88df09be1c2c0f7879524ea23ac47188ef11a22d8c25381d106ea4a927d1c00d22823774124876891ff1634188480791ba01c4039806f11fd1ae61df809b04162d945e88fe71fee0fac2369279237a4abc8c88807256e49e45548ac314fe2a3c26f8d29157e29fc547879511ca23ac47186b924ea22bc58c8b6317d6129c560801f0c9a3afc4e68ab30db60dd4476c2411015201e2b78fc320ea237447488c5115600ac0e4885511be23c431389a70f2a137c35c85ab11ca23ac47188ed03622004026889516322fac43c88071f454abe7fb86a8a37b04948de4ff78136082c5b2828f0caa19747fb869f0d2a1a8c6878059090e4abc154512b85fe07fc6d0911f22554abe5ee8fe7051e00a493c9287255e4aec2cc52afa4f2105c0148739243a2f7414792bd0bd6163418892af039a45048ce8208a57b2f7401492791fce0a3c2cb92bb85fe4abc0e681a911b14abe56191b522d329645368ab3151e10561fc84149fef197432a809b04162d941478ff70d2e0f9402b848717ba45a492d512589ee197432a91252509496e32e8e1f0caa026c7f3925b0c324a8c2f39125253e4a143c18683255e4504470807106c646ea8a0d14100194abe46d914121a54a163bc9271250a47128b4cef718d944ae2ff800c9def1e2c7f385e91dee165c6bb9035024a476a7fbc09b051e082c5b292af1fce197435083e500ae2f7495d848700b219541df92791fee45a42f385eb11b200340ff83110b1a44aa8b4c59309ba45a414782ac9fef3f9c884925d0e3a4a8c7fb52bb8d420f9424392b78bd2186295ac71b22114abe04d820b16ca3f9c93386aea50f3f0c03992738d8649743a052678cba0a3c1ef8fbf197a0c245d1868f242707f49094b65851e12041a88fbf0cba0c245d18cbd024e1a3c0fe81f91679026e07a8b65013548fe278924b0a3944ee038807300de304a862cab9155e2b1c50b8a5f215f1c3445d45138ef6473411882aa853308ec51f409b81360a642ad881301ea47ac27885130d4a214a289c09b0532156c40980f523d613c428988539d4a492a289c09b0532156c07a91eb0a2610dc42990af0c4637260c48dc9229d42be2898853198a4ad494a4cc5943228cc1688a6090a70a641ee809b0ab6204c10580cb00b6214c851879d07361dec862485381360a642ad8813019613c407a91eb1f9a10dc0b4429990a6026c07a83e90d3a1a9421c83512322309428983bf198a188c0c482991b93350c94a4cc590a6026c07a83e90d3a1a9421c83eb00b2015c1a89191184a144c1df92b71b9e0a64662918124f218943be92050b26137c2e9883312123722662ccb10d86412436484ff19893ace5608abd233644ec47a4853813603d41f4869d0d4a10e41f5805900ae0d448c88c250a26082c7598c4b10a64abc0cf81c49d6710e43ce911d0ef21dec9258599215e00446e54853984a0d441f5805900ae312c13c92af038a066c0cc80110d92214c91f87390bce096c60942999562292c5678abb1592189c367828524f20bc429340f581ea43d407a809b0d4630a43d940f581ea16c414c4d43817233964ff88218596278a20ac3631a850a6607a83e309e2026c35186950d3e19542898821053210542ad8e8b0a3910562ad84f10a3a13c47ad84151d661e246724ff397a627fa759c4f11eb6499c62185d309b64a1c31181870312033400592730e1648148a787c112123acc05c8ff29d67287c7598a288533208407a83e301361a8c34a869f0cba19542898299256f218495a8a429d1713c492590f7193e01dc353429989e23d6c20a82990f12152467242998ab613c47ad851d24ce310c2e98e8b013e0a640d386c50e164ada95cca17058a297a95bd20510c2372448492b5146e3acc52052b581724ace4ff9281858a2872745c4f11eb6147426d84f11eb64a1c3118145031602f4845928111b5208607a83e30136197441090a305620aa428b8f349043))) (q (ReplayFast.packedGroup 6 0x1a7c04d86a51d4a3f9c4548169057e235244ecf7d113a01a404d81690416496c859921320ea45847fb83bf253e12048419213181649d44035161913a42cc83a820b01363df492d9213077e45847f387bb100d45867be889d216641d4105809b24b6484c1df858f0f720c2c14b8806a0eb41d4105809b1efa496c90990b300d205a48b052139f86163c28b5161a2c23fde7fb8d0d8efe163c6865161a53e12041a8929f0b1e41ec18881fd04061afc02d8331249248bc8e350759efa026c1058d7320e9326e95a91091936434a6b9c2951ae541d644e90b30d5a10e492d8f7d00d2026c0b4820b20ea12042c7830b061a0a5c0fe924900b6061c77d4c0ba53e163c28b8f5b05f60c440fe820300b6052c6059285238d0bee14b82fb00a301c4028512ba4e6163c83d830aa167197432a925b1efa2274034809b02d2082c8b0912b0d4242cc14a82051b0206a2859d0750902163c8e1830b061a0a5c0fe805b0bca42cc90950759fce39e483a88dd05b22352895cf7d22c201a432a8f5b24b6227404d8169041617a4939858f0616145c3bd912aa2c3195492d8f7d00d2026c0b4820b25121a8494f84810b1e470c28b907b253e163c18881fd0d7e016c198814b22c2147294fc59905fe1b22944c65524b63df444e806902d2026c10586af087210dc1ef8f5b0bd249cc2c792890a2f0a5428b5289a2561dec18881fd00b6051c311528582e6029a93ac5ff052e049c7a391c69dc70a547719036a4b7496c0b48f7d013601a484f81fd0b2a04942c98463113a082c354927506122f646ea8757046d49d65898b21065e08c492486431bce3774006525b81363df4034909f03fa1954362865d0b26118c44e820b24b60c2411b8757049a1d044948276a4b73df404d80690b26118c2ca8125213e07f432a86c51c4a19740b48b1316420cbc6bc924995a2237291bc2730ed147c68da87c0a2e31ca47d8516796c62b0c7d1d1b51b334a7c3e1489d8136082c7be8db11eea3e8c6cc889d052a08140069145824a0c426ccc69b249122767be863b00d2026c0b4820b113a44ac31d877b0cfa1ee46cc86c3067a120402d513980d2026c84f833b0f7122767be8fa3013618ec034816904160efc3588439113a44ac3bd867d1fee1b1424083510b1e07f402d851d02960c2a895cc0b20ff0a5c3c1489d962622727d1cf7d0c7601a404d820b1f460a546f3867d17bd3e8e0348f7d01363dd46d8816904163e8c7fb84810b1e41fc3bd830b0622089c02d8331029644940b991f0a24b399c15e8ecca0ff2f7c83dc29718153fde7f38c0a9f47026c0b48b1318153df60b491ca9e8312e425e86909def0a5476bc63f228238760ed800c9af307e40d44b278ef60a5435c4069813605a427884ff00d20d444ad8fc31e822352034c4f100d2074427f877d0136082c34f86a32386256c014928692b705a4342ca2b057e28420e8c6950d3a0fa2034c4f100d20d4427f809b02d235e404d806903a21a1427883eb00b205a41f481cb08720d448c88d2912b646f45934da1a272285a593c7810efa4a247d1495b89fe0efc46e88d511563b5c454468583a201a435441d189e201a41f5805912b60d448c883e909fe026c0b4869b03962c9c3dc81d10d0a35e67e18c0a8d0b46f427f87790efa1ae494285e70d092c9e03484f102d20fa434d835109fe026c1df91cb1f86227646e88d51156237c00b88a90f2a1b3c70e88e48d7301c4039806f2389074627883510136082c77b406989fe13dc278877909ba1df404d820b077e1ae421c83e5238611b444e86930f6601a446e88e90056072442a88df11e225bc00b88a90e161e5493a88eb11c623445b182610ffa3bdc46d84a71a0e3df2034c89d0f661a4c04d84f10d7210e48e191bd07ca11b421a865d09fe1e040b4820b077e3f0c59391250bce1a1418481ef157e125427b84f109ba1e5447288eb11c623bc5c4886f16c639345608a7f145626344a38a8f157a2844561927506ea0744034489d89fe05a4605809b02d2197435c843909e210d48e184f7237a1e043be8fc30d5e3fdc6dd91128ecf0d8c52b46b989fe13c426e8169077e1ae434b80430ece05a435c84f10d2e0f94243805723861a4c32e84ff09ee1e0404d820b077e3f0c59391bd24b644942f3861b031222748bb46859af21e043be8597097e0bfc3424d798f021df434084bd03520bfc2cb4b278f021de43be8da1164e360483f9140964f1e043bc877d22560c440d4858d0d021f6a35cc65d09fe05a435c87b3164e302e49c88dc964f026c27891c3237a0f94243805900ae13dc3c0877d02d2082c3578b2706ae3fdc6dd4b278f020c2c2c686188d7313c421d84ff09ba05a41df86b90ecf237447488d5006e302c059916711a51ae63c0809b041645142f385eb0b1a2c9c0064517840a0c420b4c09b04160a3c35c8169091a14648368fbf1af232f21f3ca8f139a26345368ab3128e27d45088767223505a604d86b909e2145c147855b1026030c0b48ef3165d05a635c85170ab6204c06180cb041600a42789283013645c45e8907b1d4a0f9c9138e7900b2121c2f39237038a2f740b45237851e00340ff8309065a05a283dc28f07ba1a947df805b20f644ea8b8c65d07c63f025b2c28f065a3c2a28bc6b909e22d9421c809b0a2e4adc91383e7090e3a9473c828f2506) (q (ReplayFast.packedGroup 6 0x44ce34a869d07d9445e34f86a507d93d5611386c882d317940b44dc3a10a0c320b4c169041600a403485b51b86445c0b480690b02174c246859d23d616c41d891d907da497434e8ac323e225dc4834dc382d21a8c34a8655222e01a42c085d3091a167410585b10b6e179c2f5860907ca016c939800f002a2b0c39c91f1120e2e247aa8dc304d60e7c0f0822704b53d567aa9136a22f05a4034848d0d3e1a942d883ec9f2728141628a4c9dc7094c1278ec2999f16741df909682d308340b480690b3a0efc2f2909697531e44667420d8b6201a20b4c169076201a42c0925d23b105a6034820b013605a4106848d0b063c6c2bf8f9307d62ea414b8ee29f27160c8368dcb12aa0a5c46c4dcb852a07e4188420d80d2082c04d8169242641ec24685831e3615fc1888ba903fa41b4612406980d213f41d787b3041a164a1e8cf3d0d550c062b18fcc856f156c30e420d8602082c01483d1056e01a41d783b112b60c04105820c936f033c4ae420d9f2647641d784fd00260efc10689b70d3a16641eb9168936f01d44db42799a52445a106d1d9075e13f400a80130d2a48fc39c85991b9601541068279226548fe1eb85989f270ebc27e801307b63e4a8aec4bd0e7d3e4e2cc8e792496372c7c980551586265c8ae51d98bce17ac0075195851e0cb46ab43d180d213f41d78e790bce003c1d8895b04160c040148599023e0adc1e884fd005217941d883bf226e174c8b487870f060a3c8c18f511585460e8bf890911622aa4759ceb3145545a65618ab323062aa4862823b20c944de1ea8695158646d45598a1103aa45a27adc24d04923922759cd4d1421355e184824707350f467aa801507a20a3c1968bdd061208940e243d187623d542e98015038e0f443c3878305fa1e74306839c87a33d543558eb307a20c4c6ab4f558cba0f646d2d0851aaf3d5402d43d79b4e372a15bc7b300d20c0415b83af09fa17ac352869f07ae26de8ca859887af156c91f42b780d217ac2f3800f06020ebc27e8599023e3d6c10580290762497434c869f1a52179435285d3002a0efc6d2860f0c1a0f5c1f68059038a355c4db828f12ba02a45618a7f151e137c287888316c62fac40a87c5056e38a24dbc357061234a413d8aa9226e29fc54789b71159355e1378bdd0ed21c2c6ab43d7877e0f5c02d826d03ea1da438591d903164a0c6abcac322a6355a8ecd0850f3a46863bd83089b4b0ebc27e8599023e00a434c85eb0bce003c34f85d307620efc6d291910c461e5c3c1828f05fa2b0c92d915312123d426d2c699002a156c1eb862300b607843b087551b490c0603483af09fa0c042c94c79847a086c63c4de99f264762180c069075e13f400983011bd2166473c91a0a49b2afc60291f0a4932b0c8f88ff7921222447fb4de98bd237a2843c78b210d37a603483af09fa166418083b112b6492c10592491bd24934560917f157e1e544728b891a7734ec3d4524d8026372c35884390876493492b4de9841601a418084fd075e39e41d8895b0b32004c7c98dcb027a37a292dc5e7073e09bc007524980260ebc27e85991cf23e4c32e924924962b0c158915ca4af2afc881927f1bc1492600983af09fa16646e5813d1cf23e4c6f4c5e7001e48bc2e98de8a45f09bc1cf513383c2096a7fbcff714d90c062f4830098b30bf43c1430180d20ebc1d8895b09fa166473c85d318b20c0456191331ea146167df830886030c048c2922f2109461608f83010bce003c105918500b648be1e886b0a30b07d47aa8dd59baa0c228b0c7a922732b0c93388f4860319741ec8300a24b0cbc7aac1f51ea942ce1b18a5ca11729445278c7b13cd41d62e985e5157e29b44468ff794fe2acc5478ed789be313262cc069075e0ec44ad84fd0b32047c73c820b1dae3fdc1478c59065a2b5493e4c5987620c2462c8f5b848e3d6a62cc01518b208227fbc069075e0ec44ad91ca98b3003c257822306121dec62c8f409daf01a41d784fd0b3239e476b811f04163fdc14786ad07a2016c7df830903ea088c00784af895e12f43b44ff780d20ebc27e85991cf20ec44ad8ed7023e00542f3800f0d5a0f4402d81c703ea09b411b908522253d6e0fa8253230a016a76bc11f09fa197434983d900b6179c00781f504da08dc17e92571751256e27e8e791eb64974007406980d2256a68cc89d14552ea632a8782913b0b044fa4069913a01a404d820b1a323fdc58985930b2a427c89c8b21024a0bfc1188df309022ea4231809b20ea190c76b908aa0eb12045d4846300e242cc362865522c13fde3d9820b0136484c7fb8d19113a00a4105809b242601a483a91251fce4a7c8b0c63b2275449683a820b0136484c44e806902d2120425a858f1a1a0d44752908508721a7428e82fb02962bdc3c150758416026c909889d00d205a432a86950d463d6c94f91c305f612042c7831117be42140fe879715ee052c5cb4d19913a01a404d820b1ae641d43dc8d191626164c84f807100e607f45ec802921671d048eb86951d493466105889d005241d4105809b1ae6227403490b3224a3f9c2cc913b0f0e18ec68c86c8a24b163c752830b0d3a0a5c89d50b3a0ea082c04d8d73113a01a40b486550d2a1a8c7ad8cb1238612042c7830b061a0a5c0fe820300de016c13a91250ab63e2440950758416026c6b98ff7913a) (ReplayFast.packedGroup 6 0x1d5424987910afe1e0a5cec5d30c6a3ba417d800f00162e741ac879511c62d8c64d811f066e2e8a16cc6351dd20bec4b38afb0d92163c16c81750a2e41ec18842d9801a002c73382d9115100f60ae86351dd20bec034803d1d7a04948bb828f0cce07040df8bb109ee04242cd4f7d82e23df27b9c29711b93af60058e5e807b057431a86a100d237ac33381c1037e0a3c7f4803d17632ec427e84ff00dd2ec63c88bde807b18d477482fb0e8a3c8c007800b217e215445488d700560fe43ca88e511d6238c5b4886f16c62fac7b58edf09ba13c48028f7311d21c2c38a8ebd0d8644243f58e950b220cdc4408bb1084e00f42238185018a05427f4c4f71dbd3df60a680a69ee723ac58c88bc9e771e041884ee98e3e3cea76fd09f1d2b16cc9034e938aa2409a73bc08d0a8536960078e811ee50bee231871d0d85057656182fb0d4236940ae8abe9c270ddc917415d8ba605745594d4b8b62146a0aec79511d6238c58c8b6317d61f145e489cd128e29b45478a111d260fe46a5815d189936962f282fa82bb05743b784eb1c250bee17d84f100d216c45bb8b130b26146c290855d1cee4a948348667038206fc347845911b9333e22f80729753117c0074b7b8c6e18e446c45cf8b9e43ca4bbc59b09063efc1e8cba3061e094410442fb85f61a844bb8b7b1b76135c2698d2b023e016c1e891ca96f725dc17d92af0aa23ba25acc19700b525de17d8b1300d225dc889828f00d2489483487830cce13f40df88dc92ef2c4c3bb87790cce164c2ca811f222607040df88f380b6116446c48cd9596297c16a8a30887308c41ab43d183822f7217dc5b30b6e016c8e5825d83823f02105c8fb236d026e118830c80d303cc04d8069091a16c489941698d3a1a5439f83d08137082c079816901361e2c3eb420d89fa003c092859a813701a42da816900d2123412e820d0136004c27e83af0b36050c09481630b6246441f684390c41083610682fa8cab2e241f5d1b715810bee12e8069091a3b7c07981690b3a0efc1a88fe907da0fac21c84fd245a16dc667805a84bb01a42d880f30d261a5c32e865502d201a4246859d04160efc8e183e50026005427e83ad0b36050c02d825d1fda04a403b807502c60bec74a88cd15f6089c11183991751233639f9201157e3694873877b23f90bee3c78b7a84bb016c27e859b2446049484b922d0aa223ca079c0690b6a03ca07acab7142a2ab45ac8a2e81e7082c079802904ba0834034848d01ea0fb41f584fd002610e48c8835102d2166c2db82fa84bb0834034848d01ea03cc88b83eb09fa46447f483511dbe05a42ce820b077e166c2db812500b6488c39c84bf001e07d439c917f1a522b0c4bb91b5156622e44668675039a096c12e922b0e962aaa667d223212d03ce034848d041a03d41f584fd02d216dc1a8859b00260fb421c919101e60bee09481630c4103ce1068069091a03d40798fe906a216dc02d9223199d03ce034848d041a03d47f4835107d605a42db805b24460fb421c8edf041614ec35484fd0b363bd455f8c1701e646146f540f580d216d407a420f8f12150a07ac20f041600a4034848d02d2083417d80f509fa0ebc1079117002619542ce820b0b36050c094805b00ee058c9398f7d1f8f0e7411683a09efb218456091d1236a48cc47a4dcb8f2e41824a0c1430b35083e03485b5041d10be1b68c98841f0bec07a83ad075e13f4009820d02d201a4246859d0416166c0a1812900b601dc03a8163041e414c217894115f6089c111839f077e3a545d4cda51506291c52e901d1525250639e87d8885f0bec07a83af02d20eb4107905309fa166c0098069028604a40b1820d0b3a082c1df91eb0fb21d5c1d08dca841f0bec07a83d50d5e0bec07a83af09fa05a42cd801300d2050c0948163041a123402d83d5075a005432e86550b3a082c1df820f15b62bec38587550eae089c310839f085e3a546d28acd148e455c52e442f82863fb42ce85430aa21dec7e38941055e499c893420f8b36050c094807500ee123402d859d077e083c3a1842f1b9609c411b90a31751372e55f8da5859247e2217c48d0286016c7f6853b0a8618442a8877b032e1da47e3822d22410bee10582fb005210ba4b1c7810b0e2552217c2fb0caa08340b48069091a082c1df927f087210bc21b83d522c6369490b8fb90b3a16dc02d92230b12372c4aa829712c536962ce9096895b088c1cd42fba4ea197432a820d02d201a4246820b077e0bec3518d0f238613f41d6859b0286049402d92231f8216d40a1801301a61ce4021851522063df48428da5001e12fc26086110c2a03ec1cc84ad04ba446c3a791b51585446e467886d2235459e14782a89efb167459ecac1236e459c47a45158f12402a17dc20d02d201a4246859d04160efc17d805b023e053c7cd8f1b06161e0414a82970b362cf42328463040614546e9896380de258a17dc20b00d2195493a927f07aa0bec7be49639cbe00344b190bea4ff1abc93ac69f00d2123493a865d1f8149d61068069091a1a848e1816907ca13f42cd81430caa016c91191caa4cf23d45b18ad122e642cc3e1525b83aa281a92bd0850735452e8a58678a47f134c90e5185997a0a3c1129184a3d71c6c56d42fba44607f42c484631b96255417d830ca2d342140fe8d73038e44de1389085046d)))) (q (q (ReplayFast.packedGroup 6 0x23444838b8910862b2c4ea8995129e1abc55f8a15017249f420e81d504c228bc80b86750cf2035c31682cb07de27e48dd8a9307fa038406f8f050fc21f7412f887d1f6a1d2c3a7847d007d46ee7be84f70aaa46ec29f877b239530ee487909b221230ec3ca51cb8cb61ba47dd51bb8c6a199c8dd81c1037e118c82451c7818a0ac28ddc4f70c6a41a4333927323ba070422e90ec987730ec8d6870d059a283a8d6c2cd14254696316867295af13c456b51898a8610cc29e42b987f20ae46ad509ba5361b7c31a890f1efa45e433381c1037e412422e846500b6426c50a88dd09fe0a4c08e80bf0f06029c3c880e322ef0b2c4fc509b9efa45e494d86df0c6a199c0e0890f037e412423291770f220b3445484ff19cd231684d8ce711894076278901ca2ef4124232845d00b613dc16688a90526047405f80a701c6378280ec0cb203911d63f5888108e933fe426890905d61f0c0f78cfe89930c6c13f82ea88eb109421384750991458e2ef87caa2b713c42d89282a2130b345004f7d8cb203ca487c03d0cb644243748f0d0dd63df44874e59861e1aec72c4f7d823e0a3c7df91f7061e448435d85d31cb1243e01e91091e1a1bac3748f7d121d452e84291210ba6396435d8465061e23cc14a9242a25744840a3843c922f0d8c52f490f823e1b348958ab7158a2b345658a2f0e1a3a5448790852242174c72c86bb08c6370c48b83771d79243e5668a5d0b9e243c575512b823e2b448428e952242174c72c86bb08c611946e1830f122e0d641bb8295237539667f385990f0213f4187830b040a3962890d09f0b2e1e0435d830ea237051c30f51138f8a1f04832870d0ecd44268e5803d0cb62f7489150ab80b242aa859d1b50f850cbe197907584520c227cdc55d01993df601e865b0dbe1a8437a86f30e021d743ad8f7d1f36421408f839b02ea0ddc83a84f120da1664788800f08d13e6e842811f099a3e6c2ca84f71b753e6e0a483a29efb3f0488945cfa1662b32266d06d188512be1de807085ff3df401e80690cce12bc0df82ff07020e0c26691c71625133666790de85ff01a433384af037e07041478f7d0d4200f42668fbf065a00f417f83110412173c8ce847f0b310bfe093812505fe333c0f090df0e5201c412d84590ec23a62266c28f07a20c24093811f0412333c02d919d00e21e0c22c83bd0f1a1062257c0690cce3df401e8913095e070c7cd84cca1cf09f450f928d13fd3e6e0e1801112263e6c1c0837b05f233ec139911f0e4e12ac3b44f9b83320a54188811f024a10e4873800d0bfa3e6a873c72904de096a257c913007a08ac11881bd11e6333c2578cfb87020e0c8734ccf999e46b2257c91311e6026c1848cfb02de1dec2578d3921cf397c84bc2cd1cc141ee0068208963f17f458f4f7d9efa2afa7cdc7270fb13df60348667007a37ac0e081bf1efa3efc19684890906173c3ca88eb16323e6c1c0838304e61da45968727244246927cdc28f0d420c440938583024a1f5c3ec878d0e161ca43938a8f1cc23c8c0ea914a9efb0a3c1e8811f0b06161c02d878309123df41c0837b0f9a48da7bec3090fb21ca410444cd852a0c3c184811f07020dec89f805b04e61c9c266876899f70c243bd87d69817456c3d9403d807a2c362da87b2927316d43dc48f3852e2c3201ec069007a23cc31a8f9b19f624e483488db052e13fc0938f7d1eb249cc22e8c0b22f605d4869506989fa3fa267dccfb1eb249cc22e858f08ca237414b90531817302c7df830aa0a745ec0ba8ebc9f3718d414a8fc3040a25dc22e84630d8a06f402d8741023e45ec28b4cfb99f613f427f88dc99f73fa47be88dc927323cc31a803d00d224e41478667038206fc67d8fe91dbe174c7ac927308ba16042c78fbf1f6e367c5d191c71cb30d648ea4cfb89fa13fc84d9287002e1e5422e85910e1a238c7df8b6319f62e8a49cc8f30c6a00f449c8f5924e61194605835922f605d400691ba98173d6493984650b1e162c2c0845d0a2e302c895493991e618d401e8e5909fa13fc94384630b2224e410285170d8a45ec3a0493989fa13fc49c4e5980d200f44798e590c6a3fa47be928720a611742318205037a1b1484f805b0e8245ec7cd4f7d852e049c2bf8b130b3648448bd845d08c6016c7be800aa0a701a47f4807300e21d0436281fd1dbd3fa623283bd0d8612ec93949779f8608140d484630d8a095c3a048f3958600f48e588f31fd225da6e0cbfd0f8525de32b86390efa3f0402c897716f523ce01e8fe9239601a4333803d157e46d46e088f2a03b41b42904977851e049c4bb8b1291e706fc8c481bf051e15fc0e0901d0b2a164c08f88f2a03b0a3c2bf859d12ee16243ca828f0f061abc4728b890f222b043d583130612082403884030779401631b88d89fd3174c9264c9b9d2a16525d8c4fd0b2a164c08f845900b52e7674a85928aff049c58989551d2910f674a815c85b30cbc6c08d7882bb187c21e861c807b01a40ae863505f63ba401e90d30bd618d417d8ee921a604948b9828f0cce07040df8bb109ee16545ef859b08ba119402d8f1b1efa236a01ec15d0c6a3ba417d8069007a0b6475e812502ea17ec28b8b9d051e2e8c4aa857e973b05d4333809b9226026c0e142d9807a057431a806905b20a3c33381c1037e2e742fd8d9f0aff0cdc7df910908ba) (q (ReplayFast.packedGroup 6 0x2472944c6272511170657a85c116021eda944cb43079a19328bed17d14354a160fe88f2a4ff16fc84187b49c1737d4705527b824e01ca93ac5bf0f65031e06388128f732bd43dc526788aa116420d524d923242828eed05f20d943ae2aa854b21d60f4c8ee50eb8a96477c8758f0a99fb00fc67e489f858628a22d7c04d113e16ba01ec2050351001e003803d0d5148f60a281470555359e3bd8d6723b9484e2d984d50c3147ee540823b1509479e548823b1529001e003923ca32b0ddc8ca51df8ac23f328b4c6e31789452e0e2819f03362b726bcc2951af144ae14a830ea2371d6c88d8baaa18f0944185505384fe2052640c4551902124a807c26f0e3e403a634c59318d2165a640c753097d31960548c64988316ec62086b70f662eac640814121ee2472814c60d0312424a80dd1d923cd3f968428377073d393600880ce9c2f26e41e48e4c8a632c6c2984de3810a01fc4de83f9084d21d61fc8de287e7421416f41af8792189c4578b89168a485c1c88329035e1ff440088751c2e114444a82830fca0fcc4074fb198be1dbc1e240f58dc601a407a4f7389e2146a464c6db11911fee5f08a8e88531fec43e801b08513d8603984689a673a5430c861f030a04f4699856c9d6f190c17d8eb70019274e0d589d29e2b005432090c69d6f1c7c9234e598c82119448c4de794822e4c52b4d6d823e3a5488d9120978b11747e1457f852e15fc80d800a95bb1fbc22e86c8921f190423282fb1dd208323f7c28f2052016a20fc77d0b0a488a07ac4d71789001e00380f51ada001c55f8007083e2b2c01e80f50ea61d7436686ad0dca367437187ef148e400452e8a151d2a061c77d856713f247ec1a083a28fdf28542e98fe524f5107e0038abf000e03d43728d9d0dc600f43568a15083e047c74a87ef22963ada3f7c28f1f7e396220fc5d3023e3a5489540f5800e2afc4428007157e00f4356841f01e9134613e8832883f01a464342e38c860a546f340f595ba00f43568007156e1fbc7b08a8315962ab43138a1509a22a4c26f82e3121222c4735921701e90b8e3e282e306da291a07aca2f155a2adc31389d5132a253c48489071162107c4198b8901ea0a0c1948f1485c7136417190850f821f1438583590ed23f9490982df04de47647b944d189b217942a6890f09a2188438f81811d793d8600391de99273f0c6b9845d2109305e14b857e8fdf174c5178acb142a13641718eb71fca3c3c385871d0e3e324c75e8a4703020c6c1b6815d182e16743f74c93992645a275bceb7145d397e1b28f609b8b1c4c1fe867295bb001c01e8aad156e189c50a86ad15ba49f2170c2e11211324e1bb83791d79134638e84d1080e36ba56ec4d915ba291c64985eb0bce3af438f8fb0992713641718fe50e16324c5e94add89b20b8c7df8cc11b8a17ac2f38ebd20a6080c321864111e62372177ce6b15ba271a0cac8af109639ac40287ff10622b840ad82ef032a0bb26e2cfbf19820a3c9268b1300a6371446e84630c860814774830f024a397a926ce9503fa2bec479830f11ba16247e150a1a0da4282003c03d0d5a48d4003924d0dca1d6c6ce906d24cd452e08f914aa2db41b4278901d019645b2933c5590c460514409524d800e01a401e8c05990e1ab25acc00b1cc1001e003803d246a1ab4166924d1406301426c82e30f821c2c5ac85b7030e3bec2b38de0a49b0e3c56a5237979238143e24eaf8b563aba919d0a307392d666ce8b589a971c7c1378377201e0e7a660cfbf051e0b7e1858309023e352a003d235110a00f491a86ad000e283c55c87950ba6330416f8a569983238c5b188e5171213641718fe50e161d5c38e871f0f863c8c1ac8181073e330430f42e38dc601a45e2400785c600f491a86ad059a285c503879509b2269431385d30ade239447188af16c603cc5e282c914063f94787870b0422001c3e149c78db6271a4a2c641128948be3858bd2a457074c38a897aa44311f43264fe589b23c3c37281969e1f016c0c3843c9a9707f402d4bc58dc611742f0c5b3092509065c488af0db23c3c7f24161806600c433b40078c4e2394457921711c62d8c4758b1904822f145c48b690f7e05844bd86730062129400385e085c700f435682e3141922162da86b685c7174c26c82df05c629544f88567204d0ca61948884990f13c42ac8d4a81e70efc64380f293b708944ed4f61864a3d82003c5df15c21ffc2d580070f55485e1e586d90c9947560c48c16a377058c7d4c13d031539d626c854d0c3124e62d88fa8921f13642a685e5032e3a5430c42d589ae016a01ec90f183a24e4566890f1efa29848dd86350dce00f43338e7505aa28ca8ddc939158539d690b8e749273243c7be91d5237618d437386672442285449686e714ba24e490b82d1145d48867be890f23761b9c31a866723aa24b49104e7583822c0c73a52218dce24e4568921784621b9c31a81bf1e06117482451bba3762afa903caef148946ee8dd91d51c71480603b85eb1a554756487803d171a0cf42e0811f23761b9c55f8c05216647548f851fd94b22af48fccc6f142147ae5e98ab2a3ab174c1ac8d910b2946ee48790c38de22c32487c90f2479426e2d585a90ff93fa631a84651fd2014c2cd81431e1930ee18b90c2921f30ec55b909b158a1c344878a4715de24246488d751216) (ReplayFast.packedGroup 6 0x48d61be837f1d793bb61428317169e0d6c7764e279c4e2a4a917c1c10ccd489625b8468a443296c1628a12a3df16d41c44b0d8dce2c328e8c2310282016a89ec6b50f65447e2da8851071111e623c9220a12f289c3138a28886710cc91a4fb9897612dc1de80729e5301dc03a873c887b01dc7944433800e3ee439986a90c6a0bd435784331efa425c88f843d21873c3435a85b7218510f627e84ff00de1ccc31a86671f0606f4364845d00b605ec21e511fa20a388c0e08deaa12f002c84b50798c6a199c7c181c10d9211747874fb98d523ee431a8f7d00ea0c1432d8f0d0dd616dc08c910500a6165c3c084ff0d7644f40374fb9800e1aa431a82f50d5e10cc7be8fb90ef21dec88f865b1e1a16dc2ca86a720f1447e31a86670d861b14182845d08ca089478c8c9a88671cc42318ea31d2a10ca6dcc7311b71441674a81090b25430e08c8596a0ab1de47dcc7d3000d3e7625d90548caf1dfc32b82a8860b18d41824f19a48e4a640384ee9837e01ba751c46312311aa617a86a89bef09641bf8d39a08e3c8c007800d217e002c47488ab050a137c7ce4c0b88c625aa1a9caff044e0d4a602c16702e204025add1ef0f4e1eac7f786cf062e296a585c00b001a3c644554941a2ca37da32ac45d161512fe1be837f1fa110ce2678077097e447c63484331d450bfe02b849118d10bd6003865516b6301400382f516b6302c32a894105fe18d438d86df1a71250632a8941000d34e67dc890f0d8a3af41028e7696b7001c2f48655000e0bd47be8b5b157d1ca63948cfb86fa1f625adc71b20de1f6232ac2f516b6302c32a85e9000d302e3788c0a8cab0bd45ad80071dd2195417fcd3905fe1bcc3a98c3719f61f6269cc0070eee18dc31c8d391cee469a32ac00705ea2d6c7748727163e1f6442887770ef60dec17f87950cb61c04472811f0b2a16748fb86549dd318d438d86df1f72243c36282fb040a39dc00592929cef0e0c60b806e85f718d417d4b5b800e17a417a90c305ea3df40038e770fae1ddc3ec87530eaa1d5c38d866715821f64393871b0e521de48478e951dd22d6c1188eba9dd33ba43ca508f8b2a187c763c163027a3b1a80fc1630d4d39de00382f51efa41bc80f8e770d422b541bf837d220a13f427f908f11b144165ad8dbb0b26135c26992b696b73a542db85b30dea09c45cc8b5aa1c7120c2cd506f8e361b7c696501f85ea3df478ac5b118853ba64728b890b3a4742621cc43123a05b43534d2d8c6a45ec182c6c51f06199a17ac30505ea001c78a8c059a5a2afc6028d9d023e4412602c2030e520e047748c050d8d3c5617a80071e2a0bd4003830507020e0c75e89418e4e2c7c4288777157e118c739894115e52b46231924c860b0bd4003830520de407c69690e3157e1b84568506f85ea001c18292251a5a1f4455f825120de160435b5225800e407e55f871b0dc22b443e9430585ea001c182922506fe0df475e8b1f0eee134c95e901ea44b17a478a501f957e39ce6ce82fa860b0bd45658a47156e2ab4313800714ba17a473b8a93060a2a0c26f8e731e2b1f6438d8abe9ce70c5c1ac82851066213447d82ed1726041455f859d0e3621442ca4305800e17a417a8305157d2efe18b8b8910962d3c17586cd1ce50c1638d8a471596297418b87d90fa63c541ac87771b3a1b14361917b177e07bc2328305050a0bac2ce884f12021eaa17ac007244a0bd469485e9203e0dec559879511d62c649178a10a03f001c9648e7705ea34a453f8a8f0f2a407c521522fa45e1f62964c007244a13c473b82f515522acc54785e90b6224e42c98a6d1d4a1e544758b1919be1c2c95787d906f63432963c9c91bc626d2912c2f524494b16006800f11554b0e5348aa714f63b5c545505394c6299450f84df20a54b065208a3b146e457c62652bf94fa29dc66f8a6296b73b1c0078b5aa56f2ea4234521b8592297a73bc5e909ee35ac3c692b70662486c58f87290a9a3692198c5f902e205b4198859a8a13142432843318f1a462473b42f5800e0cc43ad8d9d05ea4af62f485b722db061c30f4f158b7a3c52882cf470ef634e282cc38105c601c2821d1f30f513c562788595023234ce8828d0d89e216543538520977f015c02c904295a34164568495b8c8211944ad49cb8efa049c5df88f28663001c35682f506621c6c9578eb722da3c544e58b1f0faa0df468649cb8e364abc75b87770d8a40fc2f487d88663001c38d837b139634cc3bb877b0d864ad422e833105bd2b4658187b285eb0bd456852438d8a1dfc188505980aa1c6c3bb9059044e1ed28b6c71b0bd213643e987690eee25fa699c0070e3638ac0fe8afb0d8a1b1c2318c0507020e0c686c00b248530163bb8d0d0fad0bd60038d3309e230146ce86e50b7a40748b68ea505e9407602a901c980b01a46028d32a5771dec15552b78bf23382821d2b52086016a957c37f0bfe1f624a2c4fd12890c163bc87cf060a1652952c383227e003c00588e8a08b038c01b50438eee11748214d33800e1c6c2f480f50fb221443e987770ef634cc8bd86c5208a0dec8518f83055134ce3ad8d9d0dca16dc699843d027a1652822c71b0bd21f4c3bd877710a21f64822917b0d8a119418292a50b290c1635e830507094a9674a8227044a0aa294fc5bb09e21edc3d983391e06123c242924ba496))) (q (ReplayFast.packedGroup 6 0x10cc35183051efa23047868cfb1b4a1c343758e950d9a444451b900d1a8e2934260916ca2231c343518cfb2222449e51d915f140227941fc81d518ae33de67b8678a2231c343518cfb201a351c260861f030e37e650182cb13cd345e1488d169b4b284c16589f699f715a4062818521f90c1621986350d46010c7be87790ef61e5c7f490ab2396199c0df904908c61174182805b00ea01c491e80bf023a3f3c673c0eb014d230631a866720d207040df904908c60c148ce8ce700e10c163a083048aa733ec5578023158e37e49568acf0e1a292427b84330f121aac50b8553231214e406b83ef177a230442392b699f737e495691110046449c55443319be633ec67083311fb609646d252ad89ee10cc3c480230d5633a62a991891f9233a2888c0231bf24444893c6ab09ee10cc3c485530a72100c6b391891a0643544ae4df9804610cc2b78df912a627645638aaf150a2a5489387850fa61c2c09c8a73253315943ce5127a24e2b0209cc4df0792337c7fd88b90da61b4409c512780462b3c21986ab044a43126fcc0231bf21bfc0349297224e2aa294bc4330f0a00a43e98f291fa62cb425886ab2132159484951279bf2008c888d111158537e62198df9224e49be6d08a55168247fe16389f085670fe493789091122324429782b30cf1449e01184330d56283411291fea2073ff451b501f8d9e407c4978975136a29945268b1b062e098c659501f8d9e34041e48b111ff623f45a78a50996f1b3c51c8a4f257e32dc5a74941948a2a448b2914913ee315c4a0888e9bef24846fb800f001a002c456801711ae34044744f7180ae016422e85b3220a31a26fcc02308661aac2b28ceb1bf122de63788b717a537e621980230d5608946fc42998532292a6fcc86104764882112c5650f3a484c3bb877b1e1e428c15481bb044a08cc1158afb0d8a1b241cd83a322760964231818100150b8617087c09bcf284c4a08df89b431e146f987d306fa0dfc3988bc180164b1214cc29914890ade8888aa8804710cc15b84330d3e008c55386a514d629f41e48ab9141e010c9648a8d12be15a43d2879d0ef22f042ce85950c3a440c0bf86a701fd2f066358bc11bcd257e16589f2804710cc15b84330d3e407c5f980231562189c52586a514ea286454380f525920bc44af92d71465257e1788a871562189c50c8f712559008e21982b700462a14219869f155e189c3528a731492407c07a92c9152a137c4af8db32571257e5188da104fe4b52011c433056e008a1a9c0c90ac6257a0d7c4f11bf603242b18fcd0a2641b2011c4330d4a4b24011869f141a0b2c4f887a523fd008e21986a5203e4b240d78353004606565008a3505a2286a011c6a50046281452682d1143d008e1c3862707923cac26f8dcf032a20cc210856911f6130401191269e57282452882d114450d4e80f81af236210cc80f86a5259206bc7c983530a1328241628a5086a70db431383f9259a4a6438583530a122784294c2851e55142616582c513cd0d4e2b485290f3a1ddc1a985b7030a18720d7c62708661a9496480f50ade142449389ad1476280451c915f12da28dc1fc8bef1ee2286c0d788b918b53dc685189d28a13189c21986a5259203d46d98f71140a298c8298a1f115a23d441c827f063606cc65f850905413dc66e787a525a2065631383f910d60f2426f8bef25b220540ca8883172a27fa435ca07057e28823d2c6a5008606242b481010c423f3c0b89296832b137c1e486271ee221ac43488af16d237d45a58beb17ca317c3268c6b12d226a466f922b189a16ac3d287bf03294b664f189e125af09fc0d992d5902a22b45a252d38b6e034a6d9c6270086428c35492d313d228145318a6501ba137c14281d51b66405a969c52925a328245e3c2cb13d91aa60c4856902023f3c0b8839c8a53189c1fc86a91dca137c9658c5b11822c64423890b0a52371a354c62713a61aa450349d387922f1c13d8815115a220c5a289d30a1d2f1e1e482ab055202a40d58bc6a59f066401c52cd89be4932772cee514114ade0ea901682732da409c8c6aa5274a4c547514d8792453280fc4330d3e1a9496492b7056f13c42d88b770ab60adc80f851ca5970db451c41398272143a95bd2b7151d4b263c4854f11bb13dc5d78539011a237295bcab3252734a494952999a222f82294ca3924b60a1415d852910214a4e53f8a6d1486137c1fc86a9142149d603b80570b661154634524d949e0b1450351758e6248d283cc22b04620e7a58dc2850c4e137c40887750a4e2c641e583c30ce619d46ba83fd03b22c6c04c8ae0a0ab0dfc8f44f1589e216ec1c44cfb8f1a338467d87d68df71bec93a45af9e2a1f6209cc1390b5d414626b90a29f3b3ca495746a9850a392c62d443388661aa455f4cfb9f3a3f4a46ec59320a2166a354c433000e1aa43bc88dd0e621ccc75e892124f9237682a86a988661aa47be800720f2014c57985950b26117467d87331d7a048c08c88dc99f7001c83c859308ba16545798053252610cc3548635249a3c3408c8cfb1d7941e694984330d523df417a800725321cc43998ebd0d5e2854861907922e94a6621986a92526001c94c92b7255e3af295bccfb000d4a6631a8ea31d29237646e805b037a388a949c43324f9493635e8f191d7937fe6ff88fa8cab1df42c2865512d5) (q (ReplayFast.packedGroup 6 0x193438590189837027409f80ce962f09ec3b98b17055524864908ace97cf189c58dc3c9079924865308ab105e22e4c3138dfe918b0d040a692ba909b28a45108a2714463fe450f47af9fd62ad20aec9ff18de2872011c02302ba16d463186fb0f661b9c5c684ab8282051c69585970956187a182ce450df63c0a0aec023060a16d463187b3223608d421d8d3f069a1c0c0a081470b2e187c231815d09b510ee63185b518362dcc591848b254631a2219c0b915610f36775850a86a30f245b6430580460bfe2da8c630f663c0c242848b25460bfa112c1391832306c1a18bcb212a2c0c84c809f8466417c04f82a8841f28fc50090af146904e687c8b030ded025e15f8a0e8047025c0118a29027210cc3c280290fa63cc43c287d304b23c8c4908161857a295a011c13908661e1404b8023041e3df4351816100521f4c12c82251565027e04f80ce844b18d43988f230832430c4a28667037e2312107c4330272025c0118029168227cc10786ff00d24a5a107c7850fa609643988f2306fe0b1c52b4139812e04e45148023012e2aec05c8a408273025c5598023012e10cc09c8f7d0d46083c507830519f6257a09cc097004610cc3558a0f044a0b1452b4097804604e404b843b0d0a10cc35181610f0a1f4c7be87310832251401487850fa61cc41e682590d460d441c2816720c215a420ac2bf1cc50d463c28921168200340058351088d0f364ff902325010d4616b88a8812f025c21981390d464b2204bc43302723df432b843b004646e421d843302721a8c021802306a208ac92688611fa6481438680970172280451b8a3503aa10521a8d1f5066206545258a370e1a449a198ca1b1a8628ca115c5690312418403b8fce812f137c50d8a331c8e27fc50e8a1f124625a44d491f320d20d84806915707f224244838d450dae1b542d58891192220cc42588010a5e073c31682ed012e1f920cac0b9241504e609c81950b62321c21b861f16ee058c69940f381e6195a0cac139086613c42d886571a663a9473c4139804610cc1158785027213dc674816189ee10cc3c28330827310ec115802302724544219816124de2aa20b0c433252a373c3c2835110d637cc3e983590e16065436786270f5e137c2938833102a22542b292130042213447d88ad11723c3c5d0816104223fcc18d8bdb19461eb44d285ab163604341e647af94460afc50443518c4e1e145228c671bcd04e611584330f0a008c2b7835112a627645638aaf150a29cc54a8c6702710d4621d822b08660d445138aa91b42154e15e8a5486a308ac21987850876008c3d785530d9e0d4451d8a39146e0f246338ffa86a30d441c345538f0a319c2a947af845610cc3c2843b00461f4c38585530d9e1ebc51d910314711ebe011843b045610cc3c287d30e16154c3678df306fe0df46e78df7096e12c495e8c690b3a1ebc5f38a2314ca0c6c6308d0097cf189c26f8ff91066348c50f47af94424afc18d87ae832b0e1c8f181951e56137c8f986cf0c4e410c6aa88fb116232444198ba10cea09fc0f289fe8aa7189c5228a9122ca29bc5168cdf04fe392a1a8c6cf0c4e410c47d88f511623404829429fa3ce08ec8fd8a6f22922f9a115cdc90866008c21d85530d5615949098f0f00aa08ac612835100d2004c27e859b045e0a7a159d09314f629a45588a8b1b6a137c15950938c4e08ec3678a8714ea0bc41e485269b9310ec01186ab0aa637240ae50698e1a4aa27e9d231159108ae1158fd29fd72a445408aab1ff229ba7e9c43b0046473a794c95313b22b1c5578a73152a3aec09c4ee98172289a75dcac70e1a2b3a6dacaab0e1a2ac2665c07724c90a7e11a829e994b3fac51348d389221c22256c26b04b50a7e14f8ebb025108ae01186ab087610cc74a8553095a071c03d82330456067c11886c524820e6c25b825923ad154e430923122a208ec90744ad8b6e3a5421980230d5615943ce87770ef21dec3c48553095a275c834822f046a0e6a256c4330b663a5401186ab0aca44ec256846308363294469822f046a0e8a469c8d304d645ec1d04ca58312185484948d38d56475c4c18c130d8a060411383a2895b166c4b58123095a08bc11a839b04b20e32256d2730d92463c11384ac8aa707ec0d481e30492095c12a8aff073510ee219855308763df432b48c18c72332a182cf7d1e1a0c14460443b8aa610cc01186ab1b6a4ab4774878509e2340c32b806907ba0f4c21d8709046a08cc1a98ca511520b2c4694db59b6a154a774c6ff00d2195a6dac0230d5636d403483dd07a61c2411a8233194a44ec1488fba9b6b10cc32bc4f10b62155e2ad851a8aa7155c21987850aa63df40118ee900521f4c7e98f29096212dc21e9275257a1e74851805b18d2195c0e086131b6a199a774c55708661e142a986a31efa18d496480290fa61ccc3988419128a4adc1c290c32252199c27f8ee8a56f1e145a089211cc3002c73091cb8596111a8d9c00d23654626851923d0739155e2ab84330aa63df40118fe921571a8c3bb87790ef61e5c8558e950b26444630c90a9895611fc26d4fe994222cfc46ec2cb13e9155e21985530d463df4011820f060a42a44608a171e1a0b2c67d89fa841f18d43c484f711ba3fa489487830aae43a4051820ea153008c2a98f7d060a23043758e9500a6444485491caa223) (ReplayFast.packedGroup 6 0xd747374fb58e1a382a0dac6d3036a2d0a1adc36d06b504c627081309d033ab47da4b27852e2c9a6c3c78f1d011ec63d88d86a0730d0482e404f852a013a2bdc4e10af53f6e3c68fda985f43d46174c35a1f2350437b4c33986630d45b94e3f8e561e143e985e90c7617cc3ea81751766392475882510d9645ec24290388263007409840999c7e0262482cfa5120915fe093857e992f18d464b4d6d8ee2439a5f7c0551ad909162ee824487fb0ff45f750298c1e40a23d2c7a517d12c9e3bf8b269aaf0ddc6ab43d1851e0f4216cc29505b142960b5919e9827003c6094e819d0242f2840c20521011ec63d890a4a0071aec801506780b2419a82ec05520b9013e102804e906f0a3c41b4b0b801e2c2a84cc5eb2185424e02c91369d1701648c245198a323a2a834c1752269417e14a9140a09f00548274d678f02359a82cc55d018d40de27790eaa06b1ccc82c49d793ae014a574c78f15d140b6319902c9fe71e2c81a4dd98c863762217c2e5085d37fe1c78dfe8a5317942944f958bd2447a7b9c5bb1ee514d625c853488c30a44858434f80f2118217ec2fd069d2d9e0b192a0910b0a3c81b4803875e3e521c4c23510050bfe10a8abe85f71b7c17d4215804608544428b67186216d417f8c630f660e2469f8af50ef205040a387990b2e187c2b2846309b539163be84fd166534ae4fe82c714c1326e242870296cf0854255c5b505fe318c3d98235087634fc255834c910b08544428215183e04e42da8c630f6634fc5d581470282187c2698d2a886b391437886710f6618dc5818231045a34d421a876c8ce31bec3788b82842b008c5b3821500463fcc3388be90f361e843bb87790ef6159464d90a30b66164c8e19053890a198264dc2a90556070460d8c9a98bb27ac1658a0689d713ac62e4fbd837e3ef280cc66f0575246e24686608ce308540118be92432008c5f490532032008c5f486711236415650d82c113c9246e0118be90662008c5f490550ade417c8c984df058227cc4d0891b0ce5417e5f4920aa0ab35bc51050198046407c80c50539446408e16089eca03f2fa431a86df1d060bec330856509b23bf422450199456008c5f4889c8ce71c341b687c3120e212c5c48909063630fc2d585a90ce5402e1628a169ff7297c15e8a309ff30b145074ff380463fae5f48993932637e2339ce570ce631ca7d4c61f1f52165a741c6350dbe198433191c31d053f2615e8a229e573cac7a2c9e705822872798c7790eee16542cd8e9523861bd43304dff9bfe398a795c2c713e938be15e8a209b6718d436f86610cc6470c0e081bf2091368605d82aa9a8b06fc5994c4ba4ba3e0c36442b39c5e23d210ac2b3042a2abc5428ab91492008c2b78a951bee36245398f29050a250626f8627189519c60118df68a5313dc3c4854f0a7a3f248054215842a0ace3c4854f00461e7a10ac671004608542948aa71b122aac51f82850566368455445298ce2008c2948a4114723fbc14c8a3b0f0a1f4c6c4870b220514a62948a7d0ce208546d98a6b156a2a3426f802317d22acc4a0859d15bd250601189f3058228a43cd87790ef63dc42ca8c1b23d914a633880231b661e8431380230ad2250411d8df70a51085610a8d450ad22c6a339c7e9100a207c418835b90860a146a8883305d6055c74b81d9202d08563398671004608545208fef053228ec3c287d30e163ff451b85651482348414c42158ce619c46d98f2b128626244e48ab514ae2a3453586cf09be0f244ef8b4f0b5616a447d88b1110e38c4326850f0ee218a43158b4f11ea212418b835b1dda0bac04982149e5736cc339867100462fa43138941047614a43c280290fa61c2c12c901f02a60e12787d16504760bc26d9c5651a8b008c3d04cb794b60b1c4fb46738ce2008c51c8a7d14f62a048fd8a4f0c4e1b3c54383170f0a1f4c3d4870b11f623f465b88b1192223442b2864d0ce61d241df83ef09821102630ca2915cb283c16b89f292431db43b586e50e8519c601187a10aca153c2b48671148228fc4f28a3b22be28dc31383f91482280406e81d51e0d19c633889208c9702cc18d827f09be205444188f510722e54639864b054119c601187a10ad219c4422c95f141d19c601187a10ad219c44f882cb141919c601187a10ad215942a78d450c4e14a4949884515ca31843388dcf0f3636cc725c7791ee131861658a088ce3189c26f877510b62254423885d120e0db406e8aef057619c42974ae5850a3182422c933137227ac5318a7725960a141fc80dd108a496c15d48458c4e21044228843112a2c6448484e909d637145dd837515c935163c2802917e62c7c39490548a530bc453a8a9713fa0fe42944c618c4e27a44f684df1897392c630492180461e842b48921163747fc52a492180461e842b48de71242295c16389f292431e842b4854f0aca189c787879b0ef21dec3c28c4b0b2a16744908d45050a0b1c5288a4d09be2c6a6a2c9e7123625844d08d4513d93c3e3d085691dd737fc50e8e63858e278a6ffc2bd0582279a6fbc7850f35379e52782c713d518c6737863105d937268fd8a7a9a8b137c3138b9322ae0e5447d87130e2a177c4438833101a142c145828d1e8934ce26f8d239d1a33a66fa89069897306c15582ad18964742633c23100b5318626f862710222c441e48cdf0842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65621d8195017110ee70d8ab0822b1dc42f485e70bd6174c2b784a9022a250c4e48f231576295c55c823920ee0e5480087c50b5216ac4838b89109639bc2648283900a20c474b41158ade174c2f484a90536189c14183c101720452219ced714e5106e66d8a6c822b12a454b899d1592255c4ee8a61159e29d476b8115111e2e2419243c1878210cc34f8e83241a2a3c20d8a6c886748a45458a6908371f141ebcb531dad0f065588ac30d3e3a0a141c5e91eee02e42f142818dbe14ba0c7c01b0bd217ac2e9818f14fa2a345208abb09be37d44838281050610ec55c428394fa2a3426f828306530f3c572428394820c6c55d827f102a23d46fa89071392250c4c48ab518e6382c3d583291cae1f1423e870f1c090a067468a56831f006c2f485e70bd6174c0c78a3b22be292c8238281147228ec14d8283146e0fe46e790a68507457c1c88a450e1a1f0426889088503292c51c829b0ade0a042da87b30f6e08d41a68147050628dc76b889316320f044598a4487831b84521428394960a6c0ca83d6850328d411c89ad124e25b4524841b146e0fe476b90a707fa223c448828105062da448483c50f8a0d9c3f58ae110f21f8422883c1101d106e14d841b07af291438687c107ae242220dca3514920a6c29786cd15d623ec1ebcdcf1065063e00d85e90ba609fc0c785b50f661edc11a84e5183a30c460f8b731936123c2458a7f0866179c2b2862323461e743bc90290b32106c00983d689cb139429542d385a62942295c52b01720bc2169c2d313d914ae13f8895120e218421792210e1a1f2a272c5b50f6e0a6c3d98235069a051c13f86e114fe0654219ca8f09be216c42e82d19dae29b20cac5651df5063e13f801b0bd2179c2f585d30536063c1688195152a2b3c26f885b112a21744838ed714e60e4475d8f2d0f950e461e786a50a55065614d85eb0bce17a42e9818f05a213941c88195086618c490244338d4610ca0cacbe9032918c613f84df15a60fe48a48fb514e9065614d8194872309fc7878815112a23d44838cbf065231cc1c885a90d9e26444a589d1246e2b22272c29b031e0b4413f83cf09ca408c26f885b10ba3b5c318869f0d4a29a2318c52b09be216c569885d07f24b0c80f8a6c8a57159426c850580823f2a1e7c1890ad2109c1e744e589ca1a94811827f09be2b4c32583f913d11396811827f09be250440a889511ea241c65f8329072216a47bb8a75136a24bc4ba923685a30d748c082d118ba138e0c48569079f010c7e742d184de1a946ac871f14fd063e13f856f09520b444de8a97126e25f45288a95072a0d8418a85a90b563a344848907107a20cc5c4884b09ca138c2828e6f05d60a84400818f0fc90b4626f827f05360b4442d8815112a217447a89071dae410c94e86cd0a5614bc1e785e3857a2982297c6a509b23042295ca4d1d1a29d2254c27f149e26e44998a87150a0c541ca836120023a3423e89071712212c318449b9f061b1221dcc31156510d61be8fd6884f15ac79f435d8016003c1ae43cf99d24aaa1afc00b001e003446b435d801a23a217fc6350dbe45ea168ca5f152a34cc56742178d3e10d47a18670837313a41fd8ad2803708540118ab720ba06e410b8ac5148e15bc3138aad19da2b2c55f862f0c5a18945498a8309be27544a7801b0ce62b3200dca4706362a4c54184df132a253c14d856f0f7a4464077818906ba23ec436889119220b4430e861f0ace130453883f91dae14bc213815f01be1f943ee88a30ff2178c00d84a911790b462db8e951e1a36e491a90790cc5085e3128627155a2afc6968acd0dbe291c2b78ced15960c6c13f8217107a0db467f42178c4a189c5568abf1a5a2b3436f8a470ade33b4565831b04fe2a4c541829b042e0b444fc91d51d05085e4418887109223ec10b41b9a0ba08540dc8aad186608540dc8aad20ba291c13f8a931506137c55b8acb063620543ba883311ea20e442782ff157e18d41af8acd0f521b3410b435f8c6a291c13f84df102a23d418d829b058227e41aec1890f524824366859d1b72187430f92350ace136c72587d685ff08545418a4704fe2a4c26f8775109e205441c88f5106606e45568ab700460bfc31a86df1a5a085c56642d181662e546be82a0842f2424523831b04fe26544ea894f053615bc3d4920906523dac67f85a91c0a39b41b8821f042e206c5ba41b9a0ba08545238023037210ec60c41b984fe2a4c54184df156e26544ea894f15960c6c40a87751022225445688f5108e213c58c888f03722b143679217036a1eb42d587ff25122d5476d80df057607645ed810d15c106e65418a93128229c48ea911882af159c0bf861c822b18bc316862709be045436b82631d5a23ec47e88f51122234442481b90a5e14ac16881570e1a4032168c4a909361d320abc15f0bc62284453881b0fd6055c1ae916a837319b41e74115862a09fc08a85a9015e06e441c836117f1045618a827f09be311c47d88f5110e22444248b090fca2074417823f02ae04540ad852c83730c5413f84df015e1fa43fe8839107a207c41687dd10922fac47d823f02ae394c7bc835e815f1ff440087dd104e02bc15082d1037134b636f871b0fb21d8c3618d2d09b2470a82ec215228d0d7e18a87a9172611f413f905d02b60d7c8b5505d8bc6228445387ff0fd6) (q (ReplayFast.packedGroup 6 0xcc453e490da18a2b3a45ec45d1f7d22ce38488d31649229e2ff8e7691471bcc6a9489d80ae2272450c6630cca123c7e0489d80aa1c1201ec635051e06fc01e488b9f7e016c08f83d0909f0a3c7df8fc10556070460d83d0908f18d4374845d24ba49cc6588b4708a6166c0939286907b0a3c7df8fc105560704062805a90731a8c6c2482f8c6a0a3c0df820512ee1bac413c6e90fdd207633380690cc508264aa820887f70fec8d2481b8d3e14aa40cc11f06211bee37d90828afb15f4651480fa4fe1eca402c3830ff11dd63ba8297024e3d1a3fcc1250a2e01d42ff87c71ced1f2e1c083831d991f1e232820c8eeb1ccc10190350c821194365474d87024a92338c70b05c514c63208d0888771194102806e85a708542f585e70bd21a7c7bb87a11b66183430582d304de0e8412c876a85a71d0c1c6843a850708542f585e7044a17a42e9828318260b4c53e8a8d15762a9c55c8ab509be1b3c7b48909120e22445c48c770f5227cc18981890746092c1ce42d38472089416985310c97479c54545318662137c29846318c4e401a298c18f1b8e189c3178909138a24fc5068db51086224464881d50e9a19e4070910e85a7089454b82f1159e2ac456482d30c4e0a143678565112a2054293879d1432223c45c88ad077e1ddc3bd8c7719722f4c5d08ac313fa0fbc38581ab128a40e48e682a915fe02ec10088da866337245434283842a17ac2f382831e4613a45594283842a17a414182150bce17ac19890bf151e13a6137871f201e0e8c85180f51b190cc610a8f770bd2174c26f833105a50f0685183a2866318c43138a69121a3b5a182cd9d0ed10b4e5588a750c4e0f02141cf7714f6298c5438a770ba60fe431389331372371c0c783f7121213a44488c910a622eea09cc2150bd2174c5148a23144228cc09c82831c8e1f0448488911dae287c3518be906610a0e1698a2a827308542f48a331452023c2f585d3144e04e4516823b146230c45154139a12e288451184df079e02bc4f1408f842a17a40478a411436457c51c8a35149604e414185d31476291438687c11212224476b8a370d4631dc5f489e4850704e434f8f771b66290a09cc2150bd2292c51c8a410ba628fc3138283027216d43d98a450d9a1c3445b8a008507290451f8627149626b44938a3b12da292414c8f77146e3b5c583888f112216a41fb8b891212271c140ce5f0f89023e140808f060a0a0c23ecff914ad0a0e338864b042a174c23e85e92556241c4258b890ee2179c2f5842f249a1dd44de893714a22a5485f8b93169e0c5c1928e6f047216a414182ea8eeb174c2f492ab121222442f38ed71ffe1f2c95c842f0ba64aac483884b1712242444888430ee239bc3ba87c68f971a8c7c947c78c5e18b449589711362296c3a680df0fba1f9474085a90b5620023a6c76f0e991dd64258b890ee21dbc31285d317262d3c18b8bbf0b3a1b34176874112b649cc33181050b1611740e081bf00b601c405f8293014e035c3a6c5330cde405a338c2150ba611f492686310a11192e34f8fea88fb08542f4886086b71594498408f850208542f485d306b629f45468a571576137c0478ab90b6a40f4694818e811f29f455382150bd22aec54684df0bd6179c79189c9128626242e98395200216742d485ab0d9a1b3c36d87fd156a2acc75b895b00e2023c79c847c86b70a0410a85e90ba649341ad81390b6a40f46948ac3236a2a3c26f842f1c021f2a1adc35b0a110d861628a0886b708542f4924d0ba615bc26f864b0ee2189c52a8aaf1562271449f8317072a40041b08e8d0b5216ac48489071712212c73787fd103220b41ad466da4b22952325d24d042a17a42e9863110c10a0610a85e90bce17ac2e98923135228a45108a1d1cce28cc11c83610c961dc4313862f212e28ac5868281146228b47238317072a40043e386d70b5216ac48387fd109620b474f464b842a17a45198a230ba62884318c4df031d14be3eb91750fa514ae31a8e8689cb2864264c2cb13f911f65208e011ed110ee34f879b0ec61dec37991890e01089660e8c3104490f06142907c869b0a44038432996d22e2444a888b162d063e7008dc6815f0a14792401b8ade006c08a8a831526253c4ea8ab7148e137c2f585e70bd23af45668007015e063c3138aad157e33b456583150ce62b1218ac26f0dbe1c7c3b2418f8bd2001c5498ab70bd22b342f585e71d7a137c2e9818f1f6a2b120c7c4df1bea223c76b8a7104de356438f8abe815f045400d85e9148e2a0c54984df156e174c0c786270c5a18bc5568abf161a2b3452e8361062a09fc4ca89d5129e2b2c80083951d1a11f42d58909120e20f45c4884b1cde02ba0c7cacd1a46297208ac01b0ba60a6c2f4818f022a28ec5208a391496189c51f8a4305a6291438687c11212224476b8195146d0b4e34f901e85030a041e041158bd2179c2f5811505a62aec19480b885a7189c169834d087602e2254c6270ede12a4545443b85360f3c1c8869f1d0622721c8c9f105ae28321a6c39101710b4e3138ab1032a0a6c021920b042f06242b48fce832b159435187a0822b17a42f385d3053604542da8c630f6608d469f834d028e085c0ca80b9157506563b786270876065426d86230ad20b4c26486e708362af2264c6270ede12a65558cdb14d1085e10b86b71a51) (ReplayFast.packedGroup 6 0xaac32582c1143e289c7fe8a288c97192c546498f9626014c89d82050c860a542b7833108fe0fcc6498bcd1ae6122c366870b06260cb430c8db90ad20adc79788b106af0b0465242b793e627dc11d89f080a3013c31a8847019e014c1f282b708c6136c30f861900a2061c3cb865500b5014606782b708c6211c021822b00a21e041f9837906ee398215bc053162618d494389e30b2d033e42386350b6e3a5478681fd2422488c2c48dc2809f203c2b780cf06ae37e4198847f009e2b0c15b8ab2809f1dec3bc8777009e16cc74a81fd12ee3d241c59211131e400c4b549778ef61ddc16f8f1b07121624364404f9626164c896909f1bbe00340278fb7046225da6fcc3570ef61de43bb80cf101e37e47008013024e305c589859b071616cc03c84689c03203c06783570eee1de43bd8df9167a164c8e18e011afa00543bb81bf21562cca700c80f06ae033c3bb87790ef637e459e80ed1c02236259ec59d0b663a5412e8b3c9c031de43bb85950b2647245d8811f08be19546e590ab0f2e010c0c58d8301fd37e66fc838b22f61bac76f4df9908e305c16f8cc11396311c28b811f1e1a10e46874c4791aa0af447049cb88ca014c74a838924450d5e067880f0ade0d5c198847f139645fc5618b7b216624245368aa9079209e24e5c56f066211fc4e5877d0f0213f427f913b040a311c7a4838b0d9642042c88cb8988f13fc27e877d0a2e0b8c6b985910e160c4c94386cd1b721ea447a8b630f862dee3b3906506c6311a4e5c56f066211fc6518ddf052e2c4c3c1859d1396255c5bd4ddfa276190423280530b660fb44b589451f7210626dccabb152e29d47fe8ab08cdb19b452b4c47847629521abc0cf06ae3a546ef838b188e1df48ce81bd22dd311e1ab85b3188e033c6ef838b00f230dc2ce880f1b71377e1ab8e950b3a311c4078c1712c636e667488d90c6e1e0c1478b3c86af311c0678b131b721df41ab91af071645bc0df8d7d94b20af451544cb95d628aa1abcdb909fa105c3c08b13188e1ce4067880f11b2372408f859106ae0c240fc81ff00b60034265921c86af13f43be83131afa0d5c21c8b9500b2343a6bec1bf1c8a3df47d986cd15862b046be87a89b93165c4aa8311238607fc0cd800d1f6611543824db9988e33a42ca811f0b262c4c06780ed11b218dc22f84590f06136c147861f1b06010c0c5856901fd311e31a8c470b6e3a54786841f244607f49088ce908c616242329243182e01c43a04c478c6a2c4c0298051188e047c2c88f0d250d311e0288781108e014c1f28635019e203c2cb846309b636cc1ac8f49071645ec8ce8cb91e1a051c30d8569188d36ce31a8517198225541888d858d762c12028c053162618d48968595213e33a45ef83070dd60142067c80f0ade01dc09280cf0eee1de43bd85950b3616742d98e951e36470c0b38dcb0caa0cc423f898f22fe2b0c6be87a6931f48440fe8389061d195633282330cc1033e40781250ade033c198847f0caa263c6948ac3236a35f48cd87a70626167458991bd0b2a480422c84dd0f0201bc185830f03360d6415487c3121222c4419827d194935f647a8b631f452d268da8b489ab304946ac91bc8cab033c03b80750e82203c15787c71afa361432a85b30b6e3a5465181fd227623cc2bf8fbf01a936161578125162644bc2ca906908761e04840830e9afb203c3e382af0ade033c198847f00ee01d43a085691aa6167432a8e95194607f489d88f30afe02ec5bdc31316f5354e0b38077225e3ae430d4b7b86622dec5288a4d14b6277c52a4b7b8f5623ec45882bd194911fe7948ab8819f203c092807716f61e746a98d7d06b2059c4308df9236a1f0c4838b891582033c897920108fe187a6bec125182e03a40bb8613237a165490091c308b21e04242806f0622066c7d94d53901e2dec03b80750e82049415787c706b2311c03784ff052e2f7a623cdf910c218d414a8205105e1b1418786cd0626402c3d488f516c61f0c15e8e468f8f0abc0928c170a2e01ba157c07500ee1f1a067c59d0b6616dc74a8c470f5630dc0678a2b06260a3c0e082ae9a7f04948de85952402470c3be905296f715a40bf8d3f008630142b4817f024a305c0bb8b7b1aa61e044aa8e951bbe356630d847f2401354e2b480430b2a1e0c2db828f1fc134fe03b80750e82049431a884709b6186c2db8e951e1a07f49089242901f16d4631880f1c660cf4841848b1646187c30c91bd0ad2062a699ca29146628c48088a269a47095c3654d1594da0f2453f4947928e26344e6880a9a1324fc4c289c5101500de01d80370a8533fe1bb820306191ec63d88e3299db047c65c4ce98c72345265cd0c7061d22f645e86c699470a5473e4bed89ee14e429e808d17d9326e1628a0c983f28d450088bb147d30762cd8ff50b29306652c8aa9236a304655988bb14212fe60a580d497db3bd42cd4bdb8462072a5dfccab22252e5611a835696eb08d44594b478b82203a592c6351962278c2cc4b178ef21e6a586c9db06112b960ea83590f91271e23191ab0b31211e4e3884693c7047c78648478c6a1ba422e8847235649ca4e3c6e9178926e61478643040a24c4883871d001a049418791691f7d255e093877d139622f42cd494189be2fb2498c71f0406441a3fcc775001a44fc3fc492f93b6071411888f28663))) (q (ReplayFast.packedGroup 6 0x1084139822f0ec208b41118bd914da29fc0c5859d15520f248a9820a85df04941778273045a088c18644218a4e13042698bc1217e0d7c1ae8f231cce189c1e4827d0841149e1408c170ed21b341fb8a6d14fe3c245ca86bf06120c3413d82950a4e062e0c585690c31149e694858921be48fc1f78aa9229a0f24456852716963b9426f8c5b15191afe6ca8b29002a0034309c417247d0fde5f78d9c85df0bc40278faf0502305c09287c705de03a40bb817b15ee1e7430b861325461da4242920085df04942b4817f0c3a16cc78d879c8503174c2f385eb23b2002c7e88b591d9a00345e090bf06be0d7479190d305de072401588550c4e2c1c76b83f70b52223c4488b8912120a02256c2f1009e2fa43d088610f361de43bd84ad071601dc09285950b363a5430890cb12421d0c35f822d061d12b63bd8c17109e12b438586090df6134c6db882f031522165278a5714a229347fe8a54827704ec223484f84e6088c1168308905f3a541c490748df72d647668bc111763c8a304c0770f8e1d0a256d0cb1b1a1d94269841b024a047c007800d1b3a236223fc5811e76165220dc7791e3616521d8c6110f410bc6027869f05e2179c2f5841b08660ec423f8f49049609445e187650dea1fba23fc47f023e306c3808e8b00b6135c6078bc288ff0a3c5d183111f7e091c5e143b18bd61a7c3d0879b0c160ec47a4824b0ed5106e20d804e87631dec3bb8faf0762047c59a843919050ec63bd87790eee2bdc18885b703fe16648e18e1085e3013c34f82f1076201e4269838b0836062c2db8e950e0236dc111822d23421e6a0c5c61f2376062c2ca81471b210ec602782f108360ec4219847f04bb16cc12e8e9488ff2c4c23f9167037e07042564581962607fc0fa84ad976201c223fcfbf066e135c7bf44339d9a0b145ac43b188361a7c7d783b10f421e6c3bb87790ef63cc408f8701166a198421c891323860c242c9861121ad106e34f8be887633b34163844685e31a7c03b8075024a3cc43cc82f11a7e1d0c2db86110e021d8a178c81b055e1f1c8e18c29225d033e1d883e4809f1e4c0278115011e01440678283044a04e651f8a411496291411d8a48819f1e4c08a808f00a208542f585e70ba6138c68b92490c6a033c09c82f1049645ec1d181871e190bc631a839d0736061c12682471e1a1b1209cc38d0e82260c1cd40cf8c6a428c19f845d0dd24122028c1391435013e02785e70bd6014417886090b6616d474a83571826033c271825d1a310d5e1358fe485e3013c2f385eb00a2174c2b78e330836304c198919508fe0bc432584df08660adc63b888f115e0d5a219c6ab17d1106e028804f0bd6106c2549195086512a62f585e7203510ce02182171a31106e0288847210a106c1478bdd232a070485a82ab00b605141d1441b80a2013c20d8847210a18d42f585e70ef21dec59283f32386163c1bb830f001a07f46c2441b80a2211c8428635009e010c354841b0b1611943c18ce9052e3ccc442441b908e421431a85e71fce2c9493980d10b1a3c340c3815080a3013c2f585e70ba615bc028859d0b0616d420d8c13066211fc1788bbf08660c4c1478cb8883701442da8e95009e16dc2c08b3d0c6a07f478686c880a3106c56180511831106e028804f0bd6179c2e9856f168e304c198820308fe0bc4219828f09521ddc20d8fbf0fde3f041198ec888370a3c02c845d15ba1b2c3668f491b16106a254c04f0ba601445a3856f066211fc178864b09be444c484889118ee2cfc15b42f195762a5c1788a7515922ac46268fdd1a0110ce19891130c96242448384df11622e24652827d106612a452b8aa715da2ad2168c90911220b42028c04f0ba601445618ff722250b4653f82d115650146028877b0ef21ddc14f804f0bd6174c4238b252386163c6d9838b22f632e436683131f7e331420dd1131212241c4488b890f522a5454284331571014602785eb0ba62cfc0288a7f158647c44848891157a2a3c26f841b205501464238051051e20bc6608bdf233a0e2a14fc6fb0f6d01460288bdf19462c9414b8465188d014627e84ff0b1a162c6238b311e92145a027c56f101e013c02884ad066245fc6948ac308fe46d432584df109e16742d990850f4e3c4c47a827b16c642cc1ac83090d56276c5548be917ba0a7c630484f8ade203c256833108fe0144561804f143e1de42ca8b051836213c19692ba960b06242b4861c943f12b4355879a909f0adc1608a2a895b014402784ad143e16cc021884e943f1de43bb85950b26047c8e189e30f2e44424f1c6550cc2121402d498f831215a407e44ad80a2013c02184ad0b66213e1158d191a2e213a256c04f0086014458984ad06f20ddc115898f235e345c68c498f962633a42c98ba911b112b6589804f00a21ce4407898f19d24014256498f9626010c11580e91ac21e048d78dc91836118468c44ad962633a43c185950b2647240f0828f024a047c183898f00b63d842568ba8931f01642428b0480a3013c4078051131e15bc198847f0b3a16cc74a9085250a278c1bc83771826287c3be86431bbd287e1ac83312422302c366870b1b8236e24f1ce95250a35cc4b18dde931f15bc4078051066211fc0278b1300a644ec14a8643131e0de41bb8c1308c64a1c2cb8b310d9a0be438584b11b72187c0c48c1b056e) (q (ReplayFast.packedGroup 6 0x179c89d81c7080219040298daf1396167474a870b03fa08dc19bc7c30d9a2ff2178c80f168e12a2169cca300e10b460ca804e853f2fe465c42818c6e18e4039426d913a2e52108c5eb0f8d065e14b8bce831716d414f40f58cca384448989be819f244c40c8438809f1e4c02780cf022a085404780510bce17ac1698283208e13a452140cf809e03d4067828f17ba0cb4155818b032e306c0e1c9db061d065e02186a88317062c1bc832d17ba31f427181bf03821de460d8e9507a216648e1881a83170cb4578839d0312306a067c0f5009e033c1bc83770086084409d818b09a6346438e83f7032e03a626985e70ed609c41cb8e950c3d033e02780f501d201d41e780cf10d6070c385871f1a5229b41368c61229a22b45a587fa8387013c07a80e9019e01e403a83cf1f5e21ac90c841904de070c14082d107361b3418982f084db2a2c26f826c85e312b4797426d95162a9c1368a2685a309bc3b484d7210a3f940c3860f0c2a016c2c082d0838709bc6c6876b210a3f9430b860f0c2a1e642c091a0819f09bc34f80cf1786094c8428fe50612061c3bd87011b1e1e62074c04f01ea03a402182110316182409d84d3096e070c3a9875700d2178492b42d19baa424a136c27d16f9070e02780e901ea010c108818b0c1204ec25b820b1b6e070c1cd425b951629a4553928d1419070e1c481c2841709c474a81c3962e164a074c04f01ea010c0e182110316305c0748d610276065c3ae925700b216cc105419789a6065c0348e951762187c20b81871902016a108c7a50bd6085a0e1c0cf1f5e2fa40c58c17038603a46b0813b09a61dac3b182711d2a1c1c105cbb108aa184a0e1c18b0f8e04ec26983f70ec5062e2f385eb0275033e34f818b09ae42141058765019e09c448989bf0385082e26b90850dea1c043af8e95030e047c7c48150819f1a7c69a80cf0cc5062e3b186f30e0242140c3839c81eb013c105807504b60a3c07a871f04a609641848fbf09ae16cc168818a81eb013c178825b041608e47d7826d06b2092c128833701ea0f9c26b875b1f7e1fbc108921f03562b044308d29155229b453f8b45115a22d45888b6317d62dc443888fd0f8a2a3c52c8ba509be177c1928ebf17364b1c1e2880a87cf013c105825b05e209b4128824b066e03d486b83e705a3174c16843e7851e0e1c65c82a904663a5430c861f0ad246ea1c3cfbf05f20e24242859681eb24c44dc80f50c823efc4798070866f36343b283eb0fdd09b603c841904e63efc26b841f0ba609b414082d195862a3c1688f5084db09cc7df84d717d209b2139c28f066e0c22136c86100f21064139876b0ec6174c123847f14da29fc55483c907cd096e105804f05e2096c385871f198a29b453f85271212366212dc20b009e3ebc178825b0ba609b41ac824b04aa09448a88cc50b121f14484890711622e241f69155070e1084256c52714d90fb603c84190d9a1ea4189919711e60fb4536914d14fd0fb607a83ed095916263b5860b0f41137618984af9af61f12136c25b0ba6082c03c8419009e0bc4136860b095e1e82265c77b0eee080c5e6426d84b6174c10580790832013c7d782f104da12be1408cc514da29fc7a8852712110a0610180f508fe445c9218127050109b63b58763048e09b423f8f090e0e2e54242848f061223cc3bf8781052a12ba23fc6e31b3a0fb408f90fb0501096e105804f1f5e0bc423f825b04a2454426591910eb635f403c841900ea491c4a286c500e21ddc58986110f39132e86b86cd07ee132a12dc47f041601e420c804f1f5e0bc460b841f0ec2135c8c8828122a229b453f8aa90a4e453447d88ad151e096c2ce91b684b72d2c69480790b02096c0f0801508d2164c26e88151ada2aca293c8b1229a2aa220fc07503163a540fa826d0ed2096c1c4841e88ff082c03c8419009e3ebc178915104e6135c1f6847f049609543b286cd0a4e132e53684cb14fd149e6ce86e5095a16dc27f909e899747941e4915314b223ec26544ad80ea01e44a286e500e2072c321905e88ff09cc26b8faf0762160423f811f00b609b43b2825b172a107e6c081e085030b8c4a2807084e701d43b5824b04da3a540c5420b85e2013c7d78281095a082c14782730eaa107c1c5818b0b663efc5868fc0883f1d4c034875500ee182420c874302ce26e407a89450c3e3efc03792851d2909ce02782f104163ebc14084ad04e6135c269841f0716002c007800d1982236220fcfbf051e0494187833793b60aa2139c28f04e60cdc1c5884f03161da42d98e9507d708cc7e04337851e01dc19b81670c3e18842d985b71d2a15a461b8fc1037626da19bc125051e213c5d1895506221da419b8e95165246f2139c9b901ea0fdc7df8cc10ed2243c1c58273250a01ba105c04f1f5e0bc414084ad04160fac3aa8753071601dc0b387430c3e188415785b71d2a15a43cb80d5083e328c2bf806e87d7082c0278faf05e20a041c5816707d618842b4899287d70bc40278faf050212b4105838b09ae1d6c177859d1d2a18442938a6d14fe2aa41e4915311f60faa293c1fd08431b143bb879c85df049458991bd2402165421d877d0d89082e0278faf05e20a04256820b0e161d54304818b0b3a331437d871d14da29fc55483c9229a22d45b88c6b151d082e0278faf05e20a04256915105de) (ReplayFast.packedGroup 6 0x25aa108cedf00aa033c17c8075055e0844037857f02ce03542b486208507203c0678787081a023c76f844b0812305c14180390dd61194007872f12d5112e0678787081a0abc83f806e8837049c20d8b128873118c21c443b852a450c06744398e5a2cc2210c07900ee0e2a20fc2950b7e2c0c84181f983f20c3a20dd0e3186d105e27e84ff0d71103627e84ff007110261128bb3165a1a22200ccb90afd0fae12c873e87cf13fc83f43cf8792299201cc03900761a321adc5930b2a049411283b300750d5e204905a8607103457342f9851e2cba178c295228500de007800d006d0bbe7188a6c85b309f45134283982e1f1c7ba800f001a00ec14142d38d1a1a1c12b873e85a30b8c397800c850743749384281880a413a12ec68903b606848a2907084b71e1c724927103424512112c68d1c4a1a1a10ac6950c661e1c45081bf0d7104563198413022a2cca0e5c4b709661a1a0c5c68909761a320aecb270f050456967868c819f01ec3c2929900f617a410a878500520e0c1c080cf163e2fcc07ad13f234d033e03d85e9042a203c06787850fa61c2c01483831e3a14a459f80f5022a1cc425b84b11a5245fc7d488850b3a16cc3d78fc1035605744588c910c9e096a0aec8cf23f104561c1838106be44fc3a6800f1782002c7918fd1217e005c3678ffc81eb17a43e9870b01ea1cc48bf8dff1109033e03d85e9042a1e140148115019e2c7c34f80f50ad2348208ac07b0bd20854014838307021e1478e87d3168210cc25b84b104ba3ea2067c07b0bd20854407802907061e1478e87d3019e15a407a8731096e12c47d48e95022a1e0427e91ab0b0e30a40de81f91f6609b418741158b36049c18182810f0503d61c183810275033e2f4802907021e1478e87d30f323df40f180cf0962186474a80f50efa46ac0de8d7881eb12dc674859b024e0a047dc40cf87060e0473382bd0f95023e02c85b3213d01ee5d6804e80a32b246808ab0809f1e4c027807b022a023c02882251eee0654141813880f7013c2b28f3f019e013c03d828f17ba0cb48ca90b5032a0e8c15589db0312306c187407b819e36fc027856500f60de41bb81951826179c26786190c42167474a81890f3a1ddc07a86cd242245fa07ac15d1a6501ee067804f0aca1ec407a818b0dfe01ec2f385eb1826072c3bd82d105a601a46ab90850b66124c311926720510b4e2b28be90a090b4626a860f210a0d5c676805a80f7033c02785650f6203d40c586ff0e72305c909908503961ddc3bd841b0612049408f807b00b60b64892913b07ce304a0c5c0cf0f6203d469982110316179c6098203032e072c076877b0622360c4c7920b058209de15b89fa83974a64027418b809e033c2b292131e6a0fca0aec33122a2453c32582b70fe61e9a07ac0cf009e15943518be90f3201043bd815d01ea179c2f58fcb09aa183c842839f0612091c111907a81eb159435187990ef61ddc9099085083603d4184811f07aa244c02d832f1a1d057642383f2819f013c2b28f3f019e05740c581cb04ee2b045618aa9236a304416842778b6a0ce43db41cb809e033c0ae818b04ee1b345618359039509de35182ef0eee0d6a0e5d0b3121623448da91fc83172d1c0e5818b04ee0fac38442778b6611748de8fe71e920e2c598825122761904365418b83960a3c0c586430c8244ec09389570bce17ac6098f4904a222f465c41cb8c6a211c0c586eb1d2a1fbc10186bb237a0e2a0c5d17b2422072c56e838b1d2a13fc21d91bc82bb033c147818b04e60c4c19c8fbf066a24340ae8aa9233623d45b18ac316920b420aec5b3121a11747f382770d9a057455d8ac914c22ac450c8627116e1c2c17188db00a614c426591d882bb2dec0ae87a90ba623d45d88b63227619c43e1427788ba3f9c5e2895b2275062e067804f0aca1a8c0c5827706b61ddc17782f109aa0f7c225804105a62b0a178c28f1f7e41d438242ef8cc619840df81c107be222a169c35b0ef21ddc351883d00ae16cc1ef89e30cc2164c36685d3157a46d43e08f6f121509de4238cc0839745ec908838b1d2a17ac84f415d96f612ba067c0cf06b20b4c0ae82770b6a1edc3d982f10676420c17c8485039616643be916f2339057606782d3168e3fec8a78359079e0bbc0ae43cfa3ca0b4436791e085a7033c0c58ffb198a35f431a835905a60964128917b0d961b347868465023e0f3c1f642d3908e18d41ac838b00ee17ac092874105a61b343758e9522420f3e18983ce87ef17ac0b38d5887db32e4479829500e10f3e3d488f516c61f0c177ce47057a38b2169c5eb24223a541774277958645fc8da827702bb1f0c483890b171223443d4919705a20c840ae8a2c85a3496452b427795722abc5638a5f146215f450b40cf84ee0b441f68331121a453c5bd864b09be0b4c2e980cf079d0b4e4868b7b23c64794367823b095e295c1908a28819f080c60b80cf1ae60c2489d877f08ca014c66386cb0b3a1b343858dc0819f305c10180cf0b663a541c4897712c62bec16940cf982e014c5908071019e190c6ee82e287db0b445a38c1919890f9e26784011752487213bc2d1009e0bc419881e3121a453c5bd864b09be09dc1e7cd2922fe46d485989091216478c41988d104fa057213bc2770422304c2f38c17079e0a546b982050c86033c0d443cf899e)))) (q (q (ReplayFast.packedGroup 6 0x163c22c8dc281ab034c067878704164714204815d01aa1e0447f40d5819e0bc4067878701a6082c20491c502ba065c0b48225007200ec1d980d5073e18343cc40d5819e1e1c01c90850b6631642cc403981a6033c3c380d50d32082c01c82690bd6003201cc0cf01aa034c2f587870d32082c20481670072002c0ae819682cf1e1c34c820b001e1c940b481670ed5082e25c84bd0d0d035606980cf0f0e03541f3820b002a0a548a18d650b1a07fc03a81750a2e1cfc12e8f1f04b5082e067878704160f9c10884fd168e1ae2108c20b01a617ac5a380cf0f0e0f9c3c182110d7108ae2479132842316d4631908305fa083622c85988417035406980cf0f0e082c3c084fd09ee163410681ff00ea05d4188851703421cfc79041ff8f0e00340ff83110812096434e84131bb5083610584ff09fa03540678787233a103435c896f11be01bc00b86950d3a1c2c1c582108417033c17880cf04da1a5417c80d501a61e1c105820d042b3dd439782030d96163c2328b7507d908362f591d900163b347338eb11fa22d6400b870b16163d5a105c0d3019e09b434e869505f2174c5158ac12272466c8cb917f15d6293c53083031ea108268b08ac083f3093c1298e4883eb082418841d18e5e080c365819708ca00ea0cdc5eb23b2002c01c4169849a092434441678c161e620aec24f04a61a2206ac0d3019e1e1c03c8f41189e01e403b87812356163468540d3819e1e1c0b380cf01a618ec319863f0c7a1dfc3be815d02d2033c03b820d00e6049c589892f0b6e30945ee81f5008608ac06a8ce682bb033c069863b0efa05740b4c41b1de5057606780d30c7e18f403b807900e60e2c60b40d3819e1e1c069815d0d321c8c26981cb0ed61d8c1178e950c3e18642cb8569041646ea0aec0cf01a605a4407815d002a0abc10a826d0d2a074437f81f9060e1a145ee819b03761fba0fcc2950b663a542c3908503f109b668d80ce842b0abc0ae8015019e034c0b4807900ee203c10a869503a21bfc13682d3060e3efc1c58272860f11545f14303a2fe241c8c18b8907922bac52642d3819e034c0b48d7c84db3a541c58962842b0abc0ae8295002a004406780d302d201e403b880f0f0e062c0e5819903420e2c1888d810b0e0b4c10a826d0cc50b4e37f82d307d235f45f18fbe85a71e1c68e42af88760572141c3c914ca31444f4420d882214520fac4cf06ad057606780d3235605a4407878703ea1a5437f8069060605720fac0cf01a601e43c381dd031505a621c84630e5a3a8c8d58b9c81a7033c3c380d302cf1a643cd411583fa1b9436240d3819e034c08a801502d213dc0b381f50d2a1a74209820d001a3bdc8ca8bdb0505083614a8015002201d41bc873f04b507d63c381f482cf05a427b8115052a005406980cf041a1a74209816705063bdc03a81250e7e0c3c0d08e4885070a540cc819b050639220b3c16909ee045400a80cf041a1a7420980d3052a00440b38ef700ea1cfc12d8d7d1f7e34f42d983f682cf0c4c067820d0d3a203c069869522fe06ac56081670f510a0e1f58308841b05a4067878709ee045400a80d303eb0b4c68e841282d310ec08a416791f622c453f82ef1551045606980cf0f0e105c40780cf0f0e034c20d86b9022a1a5417c81c70dfe45fc34e820d05062b040b48125060e47140fa859d02ce1e9a0facbb10b2608dc1d98f5a82d31e1c20d86b90d2a0be40e3880f0dfe166c2ca83b31d2a05a40fa921f0619083640780cf05f2034c34a917f0d3a0c4c141820d16410a0e59780ce841b1674141411581a6203c0678787081a0b4c17c841b21c200ec1ad83ad076610142ce8e95041a0abc32a86ff022a071c8924115901e1bfc06787870d12093474a81f50b3a103417c8115038e08da08ac0cf0f0e1a2438582f906260452157c1f505f20924708917f0dfe071c11b831305072b043d5816791f622c45548d151d6504568bf8a7f158212a48328a8f1aaa46344ef8a6c81a7033c3c380d30022005408a869d05e213dc2098167001a1cbc9384167819e034c08a82f10d3a1a5440782af040a0a54008812506f20c3c18990810e161a040b381a9070e0cd48a54115819e203c06982af040a0a543c3828308120de4092830f062611fc3858115095a0e1c5e28fbe895b033c3c38409002234740b344a9895a28cc2548a26895b154c2f184a98f86241c8f18b891abd059e0b3817106b2010c25485691aa64b4c07d44a9a432482c3e1890723c62e243d486cf0722289a08ac0cf0f0e0abc204816709ee00540088115213215947e186630cc216140cc861b08561a3223fc205052a1e1c1578409024a0c3c0b384f7002a2cc4343868921021614209819918421594225c42b0c350abe3e382d0850710ec069c80f05ca033c3c382830d2a1a7406984fd09fe13dc4b7801711be072442a88db11d222ac47888a911ae1c2c36783c913be16ac2d4821106b21f0c4848907121622c45c488d11a9a1ea463782610655084627e84ff00de22a4455919d09ee1e04021821111c20fcc10b8059027607145ee42118d9e3d5c1328e6719660c4c13940d3819e0a0c34e8695101e1e1c0478edf05f2136c02a821108fe034c157844b0e5e433c4c7813a88ff2c4c942800b07123dd2225c2af0e161cbc7338fd11d9a003c5ac8b0b1eae005a157c96f08ca) (q (ReplayFast.packedGroup 6 0x4a21adc05700aa25ac384846524d10d5e05284f10b6217a42ac8593069a327c1aac4cf0c310d3664380a4860f015c22c806f02510bf60df8fb284e718cc636421587663732074c63d0c7e01c2052c0e904e61c6c10a80a50bd23e3427885b116ee3dc4579805306b61f4c2d78ebd0eee489c36f8f1885b70df439987d884e717a407484f1042a3dc42d88af309b609cc03a908e84e703a42f484f1042a3dc42d88af309b63e340528f1515962ddc0828053148e3af439982730c6a3c643668f0d1dda4af452e427389e203a42d885e900a6085491385ae842b02940748f8d0eea09cc091c8051d7902962f480e9014a3e3427885b116ee2bcc029859308ba048c38d82f506b61f4c3bb821506ae1b7c78c8306842b0454850412381d217a42d8805316ee02942788355042a0b6c01181230b620b6c27880e90bd2164c22e805315e62ddc686834d0e660bf21a6c4f101d216c457985e90b26117426d908e85fb18d478c8f0d0cbe04741a68de885b703a427885e90b2611748508cc10dd6325a10ac35501d217a42d8805316ee0294278821500460b6c091d10502461bac0de806e85b717a410a80e909e216c45798b770d4e204c2ae82fd0e660b6a17ec4f10bd216c42c9821516ee1a9c409855d06aa3c540748af308ba136c02982fd070e0b6e73382db088d0e1e3ca88e5171218d426d8f190d9a3c3495e904322f90bf631a89fb1fa23c6478692bd05f90d5627880e90b622bcc2f4859308ba136c1aa8075100a423a1aac4f10bd203a42d8859308ba2bcc1aa835719820dec16487ca86ab17a427885b1042a0d54074421581d217a42d8805309e22bcc3fc82c304290d6e02985930b2a117408c8d9d0d790d5e278835580a6489c68643078936198a169c1c11c4509ce3988463166209ca126c4f11d4106e631681b8845729547768a3e8387295c55c8eed148103a67c68abf060e13c42f485b10b262ddc0528f8d04560bd4394824d01d21c9c9298ec7211e343426b875902320dfc02d839f067e070a074c4f10b62164c2d787d901d2327a126c72906f6049c09287d917520b4a115c5e9060e13c42d8859316ee02947ce822b0d4e49b4686848124a6428c95d87d2845713c42d8859316ee0dec09389290fb249dc25b873d0a3614842c0824d0aba0c24196822a860f3e3489141c3988213c42ca87d90e4e3b1c6868119038506f631c81bd0cc50b4e39391da83870e741aa83a0833b353c77040f58b9a1eda052c1c3014a03d42fc819d0b6235dc31d878b09e22bcc2ca8c4302da0be420440f58e5618ec2fc80f515a22c546c341c389e202942d885e916ee2bcc0298d7702da104c5d98f84814b1e2c27885e9014a067466885b11e2a164c31981cb193e198444e89e2833b17a40e1878b09e216c42c98ea518861f5a066c63d0c7e01ba052c5b105a60be43c584f10c661e0c34985e903863e342c98595014a310c686891d0a361f6c08c870b033a01bc22c805b1e2a25cc2ae80cd0382199c3668307158a2b2c50a8a4718762972183c79511ca23ac5c488d11a760c0e5638a1718de297a17ec2c714bd067600a819d244a121433342f98cb201a2169c5e90f160b4c39087d285e30b3450641c38f16070c31d872b0eea0bc45688d7707063ac2178c78b0bfa17fc75841c38f16070c39085e90fa5070e3c584f10bd2070c3198ce90b621e2c2788783051e0a5c8e48595123a146c08f8f9a8387070c169cf8d0d61070e2f480f50f1613c42d88b770b262c4c0928ba90386072c31f8cce83871e2c0e188d885a30ecc4cd42af88261a1a14fc721165509ce27885fd0e62118c568859b0c8249ea10ac775114e23547338127042909b631a903a817b02f428f42698ac613c47e680c923ba158c56b80690f3d09767808f7284b713c42dd929f0f6e3c047cf852084a717f45db424986fa421a115cf89019908562fe8b8e83a31a640e842118bfe0dfc6f94209882608920ffc0cf045601a20fcd0b712b907d627e84651fe1035639786ca805300e406a8383005107463909070838718fc14a800d227e1cdc12e40f587023fca06ac039019e38fc2f48029176e0e0407a4039819e034c01c863d0c7e18ec0e1812502ea03520e1c0cf0386071e34c8d1a8387070c06780390c6618fc3bf877d01a617942f3826d0d3a010c10b80eb1de6049c497800b014e2f7414f41c381a6179c06780390efe3bcc093800b1972034c06780390c6618ec2e98313038645fc10441c38b6a420c0cdcb231fcd00e606985eb0071035603a806f052e07d201cc0cf0f0e034c06a86990072082c0e1800d0335070e392826f184636343078fe4832f32ac3e040d581a617ac01c80d301aa071c2c684f709fe13f43c080cf0f0e179c0cb81ff0d2a467401a821702762f7419681c2838f00e406a80d3019e0be461887870bca179c0cb86950d3a085402182170275065e2f38409044a0b442f381d10335035601c80d3019e1e1c06a87b11c660ddc2c191c522ba107c25c8f3c81ab034c067878701aa1e0427e84ff09ee163435c85e703fd035606782f101a9059e0ee8f4081ab033c06a869505f2071c37f869d0072034c3c385e50bce47141bb912502ce1ae420981f9032d059e74a8039019e1e1c06985e7238a035434a86ff00d2059c1d98599023e016c249860b0f39059e1bb81f9077a) (ReplayFast.packedGroup 6 0x14ea265c14f0ba108963c7853702e60892098c1310f8112fe1898f4c88f71e1c3198e09074b4134346434d9c6a390c07290cc853b1dec3bc80cb1f5504de3c48be903121e9410b80771b9502de1c4814f0c82199c24683af1eaa016a04ac4f307b614841c4866680032e245b484e11e9a1e9c2858221026e11ec3fe87e9009a205c43188c3097e000405b829d069a2252000c001012a0e9225fcb6909c2142c23d83c90db9128600080930af607c4250844e8977123c5b944ad85f2195a168c17302010abe2ad881281d3334c44740cd85a203340e582ae819b18fc06680e900e641c2255cb531d1d0fa62ea8e8e83f30fa40fc8a76885f3264217918a895339942878a7307922aba24dc5a11b8110e61b18a5287d307e46ae43bd94be1684527438592aa3f7c18543558bce0d521b5c7a70f5611cc099907286bb2bbc8c587c2817b158c27a80bc84333b4455241e58f6e1bbc6a0418d96861d2c0c6821903ca432219dc7b50f660cec6a0434d9e721b72183cc6f12062bba17ace3d1a450a7e3bf87810779094e3ca8b5f177508ae54c821184762a7a003c01b000d07e627084df151107d61a182a88393192c54b41c3802603b20d1c6330d2e19820aac6a30abe418a09dc0cb0ac641ac081412f89c22a92091c7b50f66038e2e48f02814b038c85c90e11d8500de29e80e5006d02663c386330d2a062c1fb408f83461dec3c0877f03161a2439786b51cf20032046c6351e1a199c0e081bf2092120c02d402b8c6636aa011c4391505006e011801b0f0a17a405280cf04a612b471f8029042230b4183800b001a0fa43c08b4103f204ea011c01b1bee006c05285e9019e38fc14f8abd004600ac052801b019e38fc01485e909560a7c3c287d30e161a548bf8a5900c730ec508402b8036029406780291c7e290a011c01b0bd2029406780291c7e12ac560401b8bd24a6c0158123004617a494d8529011a029404c808f003628bc3bc8f71246a0b6c0318ebc8247008c93e4099804617a494d852f24f9023e011929b0eea048a011d29b0bd2008c015c0790e62141410387d280474a6c01585e90a520234052802305b6023c38d82f525221f4c957837b0eee34b424d408f8bd20b6c0aa880512e60dfc3bc8f7100c649aa011d29b0056023c2f48529025e008c25480a515b21c6c3e988510fb21ddc3bd8d2d0132441474a92b517660e142ca825122f6041408e86cd03ea070c0d48795035623944578b4304550266372897f0ec9023e94d84a9243500ae94d80a5095217a4294808d011e12ec04c834d0ef23dc416d84cb09c61c2c3e6835d0056018c44f87950876423438588eb11a23b3c4718beb107e2c644728b8916d2054c5cd81d906d1018e0c092328057003c005800d1e4642fc42a81c90056137c142879511ca23ac4718b891096225458c883f17d63ab41b480250c5a18bc41687dd03b2018c1b584be86bb4a6c05284a9069a138c3e685e90a52023c046809905b61de47b8835d030248cc6b144e98382198a271c4bb099617a40528529011e12a4046809905b61f64957835913ae0d74005800d1e4642fc42a81c90056137c142879511ca238c5c48895107e0da4316862f0fba037c80c89508997023c884434d814a17a4294808f095202341a6809909761f4c3eb843509d225cc385835913ae138c26f904700160034791879510aa0724015828511ca23ac47188151712212c58c883f17d618b43178ead06d2009441681d90fba018c25fc10d03e62be225dc5e90a5202341a684a914be12fc3eb87d90ef21ccc7e881811f8e4412046c5e909ee1e346b584bb006e05c40b6808c869b12a4047838f0bd214a40528098811b2ebc42b859b0a9a0232047c5e9025e0d341bd928b011d12a62f484a909961f5c2938515125a3b32294c78b1a2514561c785e90b6a12a426587d70a2a0e14293c5b51f2a44f489745158b82415c3dd450588c61cc42f48b3123563b7c2cd8e5924f5055600791b28133486c1648a51146a26c452789711256295c26f82850f2a239447188ef1712225441f8beb1d5a0da4012862d0c5e1f7406f895101323de4282412f8eea2014947408182aa04bc04045058cde3b6c15d44eb8582286a183c5e9001e003418344e9a17e25cc52844e386ba25cc52740258daa0092265c5e91f2a12a412c87d6897735ac12c8ce0895b1e2c39b87d289531de42f491ee88d318cc87444138766104a183c00b183a3fc4005830708d111565428a8111ce29ea1c3c6330d261a1a01bc00b006d081e23187770ef23a8c36583870022081a1b4cead21363a020ecc2851aea0fec27584550fba07641b480df0575126e69c8c9c834306840ee44858c7e257223fc033005e3d744be445590121f7406f8f78887700cc017895112f910e653883c91559107e319903083eb01d40fa807088370a144a44417935a202a206c825036d0fde319908887d31a54319822486b7277c526419d850a2b4a094c7b7033a1eca052c0a5025217a449c4357823a39a21a6c37b12520fca094c5e9014a2ddc2ac8129013a204a094c3570bd22ddc0528eb51e2a13c42d88af300a604a47c6834d077e0d6c2f485b1014a15645bb81630c390d6e39d800d00763e14403412980ea1ccc09480710c860d6a1f3ca170d9e284a1d6caaf177a2ae21c3c07708c63fc2094c0750eea))) (q (ReplayFast.packedGroup 6 0x15a43d2870302e61c1a3a1cc350df11cfe50182bf14391cf654d84e114f91cee54c84e114f51ce650584e1140d1cde2738552877734a444a4227844e08b41dd46f9a5661bdc15e92b28def0afc501455394160ec616589ee868f2374508427984f224220eecbe907621b840ee86f70f6e2eac1a38f2a83bb0ec437c86e10aa630aa0d2c68b0d0e06940ee4731948228dc6228a38825f04bc5434727a38220ca392c78704fa28a21d8c7b30b921ecc3da814f00b608b41d8876c8e472a342ea8a9a8de334bc54c453b9b9e14ec93145538d3e154c3bb879a8aa71bc434f85528293418402b814920291c7e35088a28e1309bc1be83a0865f12441c4832e8e071c0c6a0470783123bec8564703868a4082377c1890ace188a298c53113d50e961d28686875f0a441d746bf86861eea24bc4971c9d02de1a18df1169a366c37786be807700ec05b435f86be3c32234c40f08d11bf600a86391a890f4633083d900b50d2e3198cd486930a44149806e811b1bf41a4834b171a35043d9400587a21b9c81e8b57000a053c04646fd8f6a1edc37e8d408e0302fc03746bd8be61af237fc56917fd1bee3c481b501150ebe147829320920ebc03746f58c6a1b7c70646ed828a1b761ce83a3049609d235fc14d132d02de31a86e716ae1ecc0a7805b046202dc687403b8dda1ecc591848d00751af62fa81d087db0fb465c81a7052f0a5c037426d8abe09b2328c71d0e3e07422fbc1091cf1167e226803a8b1f06d401545499dde1e9a29fc9f7152213ee06e858689730a3c187416d8e5a36f2073c16d01cd10ce60d82aa82db12e414782ab051e32e410183091dea0e0403a809d027e306c21985e5166d039e14782a90556276c184830f02da07443c4809d027e306c09585490bee039a25cc789051e2f7419689db05560c242fc830f06ee074404e813f18363bd409584ef0a9214fc2c784b8836b13ec27c806e8323123428f40ff8ac6032407f40e38322189c2cf85a3031a3c5c0718650831b06d4369818c81c7064413e90c8815f40f4071853c80e327a419c8a37015e175453a82c7149a048c5e5857f0686172403846b994de29cc534823b14d51aa65378c7115550e2e187830902da0e2a353c70d1f2d0cbe185832f0286016a325c55b0c96147472880c100dd1a360298b1300dd1a1663f8c548ce31384732850b078a02c40558f4e8cdf13f45bc4665840a44aa1b7c71506de1f0a276c62d09d90dfe1bf837d03a1193e31f81db1bba1a22112c63d081e48b42f6910d044a48b2325d04b2175184e331866103820f8c02d46118196171c28e416782ce0742304c233038917fe9038ac88bfb3e9449f45f986f20c222f4c72d0e5e074204fc37903a101ce27f84fd00dd01c66a7809f0e0501be037807300e207422f1c1190b31173637184d70ec5170606585208b7f42141bc839e8b772a0c2d08aa08b6b1c9439181d08b5f39b48b18ae08b1f2e4423185f709ee164c0a1872d0c7636c448c8e7315ea234a17dc9a906ea25a424a82fb145a341c404846312461cb46d886cd1e1a1e9c2ce85af14420da450d8b310b1d16be78884f1023e164c6d68a1a8b1f46ac231811f0bce166a111c22304e916363b78033005e14ca2c4c5591ca9161e7af8b531ecd161683691de8b0741b492545818f82090c3e2457f8f0a10d64b984350afb07442f98fd8867b0cec5c685cb067a1eda289c77925060324289904a8aa71ecc330848d170514f63db85cb1b350eee3638aff0ed20eec26984668a7720cc313920e887b10f43ea84bd0fad14de65a835c8a630f244f4452f8cbe148a282c51b0a3a123c347433986721edc2978505003600e62dd80388a5f0ce43da87b709220a3c00884471b36016c41b809d20cd141619c87b50f6e12441478f870452016c223c14d055510ce147812b19720e2c5d143d1851e0ce43da87b716ae2e3437e814323ee06fc1e843cd858e27a21afc65b238d07961a487b481b303643f041d196b2002c1668ebc80771b9c31a8e84806b0cec58081e48017002c21940179a4a19e2005c3cd19d60f343d083cd00161e72007cf670baa383a005cbad001a002c007803b006a1e1c10b801706be1a8c2828c12802f3c8c8698bad217e0034005800f0076005c0e881af1132096c256913a835f139c0d741d19e462eb485f800d0016003c01d801711d2033c26f81d0879b15a473041d1938606be2ea8cda8077003c006800b007622a203dc55b0f4100ee01d82c51d9900ee01d87850f36003c006800b006a2d6401d81d11e46075400d89c30d4a1a7c1af88ab0c4e01ec85f83f909ce3c1c06e8217088d01ee01d81d11e46003c006800b0d3e22ac31386a506be006c4e18785170a14bc7e888e909c216841e483cd16da09f414281ab1cce2f74452403b801e00340058b590a62399c0e3803b0d4a1a7c1af88ab00f642fc6508e6080f73c8c0ea90d3001e003400583f9177622fc42e8089113201ec0d791ca8077071c79190d316b21e6c3d087770f1242fc01d853706be0fe40ea89c30112224c58c8bbb0cf22f048f4870b0dbe206c3618911238514de2ad807a80770034007800b007600d42934531857e2d62297c5490a5d149e2b285268a5f13bc6e9452982aa24f2293c6a51dfd14562e2851c888713642214505925a47a225cc4b9080e2fb2271c54d0816) (q (ReplayFast.packedGroup 6 0x2b344a789d5148e2a0c55b8a930e1a285406880eb019a1f04483890b17122344756874909be0ff464285a91c9d03ae765825f1afd034654984df00362b34386899507f2336c0668ecb03a632ea060c0530016006c00686e701a63c3409680d1148229f455c8abb151a44544a189c9131223944718b8916c60a5406040d181d6034421d897881d7006c91d40d18e1a2e2c0688f8f14910346386812d0d9a1ea40688927135a28e43ca802511d6238c65388d116c61d243a58c790f85034636687a70e1a3ab4068847718061d22068c70d025a1b340758c0d01a2300c76740eb8e1a04b43668937137a03463ff879511d6238c4688b630e923b2c3e08de50f8503364ea894f00362b342ef85dd101230f41b440c19d9600947568e151c0a352205fc11d00dd023e7de80778e020aaa029c6eb1d2a3c3437486df09ee17948968595027a40ca006c6df0036002c069863500a601dc23186bb0d6a023c00684f70f1e23047d3400d801a076c00a801b07ee1dec0d481bf1f4d023e03b86b508c6023c02980150dd63a5478686e90dbe18d40bd85eb02121de427b83f7033202fc5998c210d0e10ac216861a817f1a5c8cc4077811e014c00886e70dbe006c00586eb1d2a034c786812d0d9a18d493c80bf01821b2c0f78f831c7a069c0668077092a179c2cb8207020a37a434883ef237244c48c08fd30f2a481421d88e511c625445c4884b16c62fac3f887a9004a3a3c0af8dcf24a2341c17d80b9064e105a066c015001a46a41fb40c180a61cb484c800c817f080406a408f80a61bac74a8f0d0c6a13c4896808f0bc6029e0a1800c811f1bac74a84f1225a3c3482c8eb500a6005431a81090d761ad400681db011e146c80e824d0a8a14d41fb868b0ef6196c0d4408f8c6a0be432f808f0351014e3758e9501a63c3431a805309e23ad482c912d013201bc08e80c10b322ddc48e8ec502120be41048dd10ef6029a04cc4f108ca0f6c2c1405380161bac74a80d31e1a18d404c806f09fa014c23291d90ba617942cc82f50e5e050409e80bf128a0be434540bf81a61bac31a846501aa40fc00d83ef017e2b345238a83152612ac6e340bf848e332204cc6eb1e1a002c37386df01a61ba43668635023a3a5427f85950bd6006c2f285d301321dec7d380bf014e03ac0c290ed02a210bc1898ad5159612bc5664099803613fc953878280171bac74a8f0d0c6a002c008801309fe04742ca912d0c9617942f580cf0f0e1a54701820880171bac74a8635001601bc27e805308ca476432580cf0f0e1a540ae80d480171ba40058099052206fc7dd400b8dd63a540698f0d0dd218d43478119055e033c3c38695011e1e0c2c8800b0e5a42740c540998dd63a54786863501a21de427884f7019e1a540a2859708c61ad40668cef1c1202642b28199001a30840bd844a828b17ac2f3858b0017002c0a1d09101a903463758e951e1a16642ca912d02121ad42f281d10132033c82c80d1055d026600a81db0131034678681450dd63a5489686e90dbe0344744855b21b1034e3758f0d023e0a5c069802909e241b482c82af0c9603047cf866481a70a5c00d917301a617ac2f38f0d023e1bac74a81d1059e119437483ed210a0a5c37385d302862332167c2cf233a1662167c51721a22cc20a1c6cd08ca1aec1498311061e0d6426e40d39e1a047c0a18665029e165c231801b0dbe1bac26680d30dd242140a3829717de187426d8567059d050e786811f0cde0a4c375868d028601bc1c4814d09fe100214bcf0d023e1bac3748fbf05a2199435d82970b3619bc27f806e852f3c3408f86e91f7e19941478cb91b3e07448d58297138e23145ef42d18c6a209c56e42978c6a006c7ac86e9084233020a1c68d2356118c2cd8143024e016c229806e852b137c2534293852a0a5a134c24b216903b62b4877501da033c54f8ceb15920a4c54084e104d229bc55a879d0f122a4404485d5157a223c4488b6910be24241688df10b3a31ac3548577077e00142cf42d1a2262b22149cb410eea03b40678a9f15022b1c1348a6f156a03bc1498ca115210a4e56485a113a226444a583f90baa0fa44a08001111d05962ea83d71ebd04ee30e86230be6136a09bc04301ff1e240c4821705a204da076c58504d202f60648563008604ec65680ff02ca02f465080ed06a60a4c1f18f0b18ce0ab205ec0ff0ac632b40b280bd0a9603b203ecea500fa3e643614269a4421e6454f8775019e09a42c2c75f145909a6278858504d2032419f92ba8f331d7c3cc40b7816e42523d2c32d17ba465485a83a28f3320e4910856b19d62b243d28789152217543ba8ab5145a2aac3138abd016e1e6456347a58ad61e723ccc7af05320a3c19690390ade1e644ed8da10f491ebe142836d031e37bc2708a91206e2a023d2c32d097217e4095479997ba0ab452280c9031e1384540479780ea0e2a3bac787167d1db61bd839c8ed71e1c44b475f857e284a3aec175081101a632b80690f411d3672d865284b71dfc0cdc2910e9900e601c80cf0f0e3fa201ccd27003600e4014825d0f6e158c841819b04b5095612a81e28cdb19b452f427784ee27f23adc6d706463cda3a9c9ef13d21fdc4f8474d852643841d2474387f23a4462647079416175450c4703857e20820eec743125a0d1c3a181dd0d4a010c6508189042e) (ReplayFast.packedGroup 6 0x19c21abc8b1110e193428780ab1e710d4e637832792063e5a000c5a100010c1e5d68a8e86072bf472142fb83021d6426b85be85f31e8c09b424b8496074217ac5ed0be20742168c00f153904de5088137059a2afa167c5671df501ae2ef806a826f3ffc1a3917f084e04da14cc0ff167d0a5e851839d0736061c138805a84db1af43ec42698ef2155a12fcbc90e263d2a128c55d0a4505063318613038206fc0a0420f9a0601ba078c55b01e1012e025878714022cfc10742258bba2e7a096c40b09ee1794916404b809606548d8812d026f15a409b879c841f0b2c4f240e38c6e01ba025c04b1f1a038a0edc55b084e04dc6fd40e39402038c5208a3f0096156c0ed8a3b1496189c51b83f918b622fc42e8089147a13c440986570b62214a071c0e30096156c79f41db970e012a071ca4b14820a645248a450e1a012c0718c1f1481038e66180718b8a156c3bc851b0f6e12ec3d9404b9482033c51e82251496083c51f8a3913ca13ac0ed89e5149628e42708a3f0c4e249c4d6896d148a0a643868a4900e228d41ae90af1212241c48588b1110e32444198f5311a22ee46ba80e30a1a142c058804b1e2d01c64968a3f147213843138bad0686425451d89d30f3a159403841db975a28ec7bb81db146d083e6508a3b148228fc51c80cf147a089452581db146e15ac128825f14920774107922084bf3cfc14c4225844a1e1494c4225819e28f451f8a41146e089412f8a4916822794134859d0f66290c7d684ea84d328e42708c450d9a048c82a425f9472138451f8fef0b421cc2112ca3f019e28f451c81dd1492168451b83c90f0a13845208c450a161b344418a4317d621645f9871b0ba61f542bb92c1089a267c1124251947a138451f8a4b04a228dc0ed8ca1147509465258a3f0c4e109c2b58a4505321c34524879d016e373c64a8a0083b717543138b070d66168438681db1491089e00d86e10e361adc2e58d410b92089c29e424d82962bd2122c479135d044e36981b11c61019627085790aee12840898065089d08963008603208d08262f880e509c5081e12088ec83df0d9c6a4400196d2000473241db83ba29120e9cf0d0c25063631387428097012c0c641a98f7a2efa05bc1dd016d042629281088333006c65841418186050206cc29101b1064e27c8224809f006c027412b8e56322a061c4f3025501be061806e8237046c0374121824201ba05dc0bb00dd049e093806e825713d4037409d813a01ba009c01302550046008812a830b282c2d08a06828f0ef4529411d959e3aec0a487c281a703b44fb4053832a051c0c280d30dce003402986eb1e1a1ba436f86cd229e45440c98187033202e408e8a41210a1b720ccca251c8e126c510411d823a1c343af411d83261f0c4838b89057e04720a3c19503320614069800d0dd63c3437486e70dbe0d640a381870db9051e2658147074209d403c807509b6188c30f854f0c09069e2d08c748333066435181550abe0f841368e3b09de01041da4199830a3c3437486df0327171c2ad81871db1061602986f882f73e5c1fc8cba82bb0afc50c4149922e2b3a0a2ca5309c2293a09dc4b510050426815852d189a03744f440d38212034c2bf8785001a3c3437486df0c6a10f40a181850ad238ec0218149027617bc35e85f50fa2053412886cb01f6070c23341438afe264a029c0530afe2d044c941418b8e192a096c9e505962802084c78501a60e0c1c0857c81b306fc0d440d38f0a37cc3ea87330d7903464c38c2700dd014e068863500a61ba441e8fbf001a3c3437386df0d9a034c37d80d9025a218421c8109027b17541b18a50821304b483281090e1a444c4848907121622445c488d1211631bc08e412d813234ac084870d0f86241c4858b8911a20474637830314a63154527411d942e281c62a8a0a82132ae452b8a7d22021c8c809409981322b2206cc0cb0b8e156c2978cbc81a70a3c31a8205037e35cc8b7838a81a3014c14786e91f7e3c3436f8bdd247a0302029c0d100a63c3406585c70ab6148c32c879e81a3014c373800d1e1a1b7c366811d085e04243518861257203440698cfb01b216846f341098f3e4ae42b48108823b1ba485180530dd63c3436f879b0cb61bb41584119942e0b2c4fd4109885e218462e80d10b42440406cca9f141628f4529870d060d034e8808a7c81a3370471692210e1a3fe2029cf0d0ef6014c1c4844680a71dec3bc800d1e1a1ba437386df0d9a3eec32f85c10ef648f402990a301830e8c134839c80a71e242178861257203042e9861f0982014c066c78901da0262060c7890ef604d42578909120e0c4c4488b890a82461c5a7908a80a7014c52087232002295a04cc53f153d014e3868536801b1b9c00d80d30dd63c3436f86cd1d2a002c0068053018213c475a9059013244b406680d1020a074411c8109145e2b2c4ca8acd129e27545238ab7152629c44fc8c730e1a0fe447d88f5112232445b1824507f619e45f08d5b0b5e064c06c410981a237aa082ce950bed034637580d30182026427880530016003400d863501a201bc3c888c081a3006c3c88986819b13c43668ac7158a29143ca88e517122d3c63987a914b628b41898187053a0d5c460806e8183002c36f80c1235a2b12060c0530016006c00680070dce034c786812d0d9a18d40608acb132a))))) (q (q (q (ReplayFast.packedGroup 6 0x11c03080450092114c70a8d090c4e07544da8bad137a378c1fc8bf510d1114e030805f00ba01240228047128e114c68d826687d31b7c1f4445388de114c15f89a905960b144d089b120722bd45a6446f93b2099c023804900ba017c030804508a634242378083010a1a6434e89d10d9e1d44467886d0f3a26d42ad8e1687a70f4c28f446f8f0e099a229c69504cf0b344ea423d847a099a225d2610bd61652223c63509d110ee31d8958885b060430a86510ed10c3e00688b303fa0c3a200c5590ef22e9a1f9c54d02590e4607c80fd0ace010a161c635103905160a282c31cfd0b6e2f782db07210e9e3c5872b05690e463c68fdb12e6074218dca7b0b422a6218cc62715150bb64ca894f15c50b5e3ec837f1732134c13883972096187a15ac7d50fa60df435e42a18e364a44136900f0e1109fe31a9214847f12d440186668417082c3ae4145828a06ce01d812e828b02e415e86f7028a076c20a4145828a033c5c481b324be346c34c875e83670514067876b053606cc34c8ee883671dac5f48390828b0af45c487a3028a051c65f41459712051411f831b0ed609fc92f81c717120c6c54082d7129626442d081b30f5909fe5c48f4d14f508fe5c482a117d21dac34c8a9924be2a7a0a2c3a7028a08fc54c8a9b04fe0a8616089ee84ff24ec53c8be919421a7c0fc8673153d08fe0a2829b05ca08fc53d827f0d3e2fa46b7427f8f7a460211fcb8906363d320a2cb890636051453e8f4d153506ce36c86db074e212c41d831b04fe37d415a86290c9237f411f83192049051615e831b04fe189c44a814505ae29e439c883b115e06cc28382a085af2e2465f84e103f2212c18d87a304fe0a6c17285730a9e0bb41ac8185029e0b5c4f543e98c760fa21d6c03b13b90e9e15f89a4871309bc0c4893507420e2486b439580b201542e8432586ee497422e83f285a31e545ae87508567198432a870485171a5c003426587fe127c2528576846318ac1458814845b1fa4400881f0fca0e9c75542198b620494360414b8462052c02d41ff85662d6a04cc099129a02dc4c941a98f8204f43e141078de227c463d8a8a813302dc03b841d025e033c3368331043202640d487c11212241c4858c911712217c46881ff12a626644ec8a17155e2a8c55c83ad04ca31bc116874f0da21b4c24c803f10f621f440487ff0b46041c0f841ff864a009420b89c515322a9c49f918d0e7616843ad874f092e15da0d4c33103fe1c3439e91011536250c4e48989154e1b3c168841681330cc4097866d019e03b454f8ac70b420e54025840107da026407383130351026606780ed013110060978ab5142622ec555421980ee04bc05b866d04320d9650982dd01a508b6915871506ca344210cc077066204bc05b866d019e107411684012202283c54d89431392262455385db0bb21b3c20b88fb11fa23d444388d110b231bc68f871110122b8443d803f079611bc2bd873d0431100603b812f016e19b411d8c9a845b01dc09780b7218908460e486f10e46175411d8aa2816f01dc0978565175a380c6c4879d019e02dc0fc822d0662072402584010de21c8c2ea821115451006142812f06da0724200842d155e2ae40ff8630885b0a146e3818f1212241c458889119222e2442f8bf70b1a105c4e28a99154e0da42d085790e1a35d427681110fb9105e11d86cf22021e9a200c0ed1b490ebe3d382d18a9223d442c85790d9e1e9c47a8b6311f6221c3e087c50b021c3c0ac8ae110ee086423883c3089d08667f185110126390203bc21900ee20e4097840107da27d454780dd05a1069e0698a81153e069c548407780ee086670180ce80ef10ec20b86350d463ef410c80530cc619840e083df07aa0ebc851807700b508663518fbd05022ffc23d8405085a08640d144179c061a8c0298416887b2fec62a44178c6a105a21dc839132510e62ea8a8e827b04f421c4099a0ca0262215cda914ed105e331866112260f7c1ea83fc88031a8c5c04355819e01cc597428185020d2214cc0c91e16147c1ee8fbe812b032404a42198dd23c348518076825f139409780430ad20a644304005985e00120aec1810b7d04be7018abb1432065455886270aca36243528ac91586057451980af159e1b3c430879d175a1dec54b822d00960a141aa80cf150e04bc55282190b42205447d87ad115a0c4c48a8ba086ab144c264422d8aca1e743bd8bdd232a0cb43d289db055612e42fc818918363e840e885b106a9053e5f4818907420e7487f822d00b6053c0a58623124a10fc02143fd8d8a1b2425b846687f737743a04327864e1d3a12ec25d019d04a603c80750c0903d62e2807104d203d409441238b8a09a47608123091e3c0a074c0e91d1d0fde3be81b50d0e1a242088e1c83df220c5f58f6681b707bc5a980da87db284446e83ed0eea46d21abc3c913be137c2d485ab07ee23ec458835702261ff21fbc4df06d23ab440483571c0a177c8ac43ed80762b0a0ffcebb1571066e3c4863b1aca0d240cd8465081e07fc14f43e98e321b1204ac09503822e5c28f82ab07b60d2204ac2ad012a0ac21ebc3f9149902563bf80950691038e31c80e2877b168456f43b58cf6103c1a48782871716847f141438d9e2d3a01dcceb0ad2050c1a34005800a00ea0a1c56902850e060c0839d07420cfc13a43678b42) (q (ReplayFast.packedGroup 6 0x4163c487870ef21ddc1fe86c50446194422581bd020905fe0bf865084a71ddc8788115209609a2125c3f91281091e25e860482ff010c0bf42238b62013a0bfc17f0ad22fa4080875502e6188210ac32d0bf108361428a46806306242aa80311df505d61a4817483df150402d40fd8176411407e41e58aaa0d3420588f9221a18fc822419f833e02ec31b81c483670d0c36e815303c9068e00d832d051e2dfc1bd812d1b4e05f4009801102eb02ec1554157848e088a096c32d0ed903c62b080f081ef005482440f39ae2091c1cc40f181ee3c2a003c2cd000d023e022802d0b42138436783ae80a710fc310400d86921e042b080f2800f001c1a4828f0f0206242b380f7140e003418990a306820d0c1518a1701fa3fb40298a19011e282c2d9820c811f0a3c5008f4d11ea2d8c0478dc680a71dec77c8973038500362b380f700a60624147800d025a03c43da8153874608bc36e412d8ace062477d902707120e7401886bd231e05d430240f786921e04079c0c907a503c60c486ef072a1b72047c5d30baa359c504400d86920a3c13d879322b6318c07b8a171426023c00680570b661164050408f811e2832006c3d50019023e503801b1432159c322823b141e04b4772879511ca054c4a4405383120a3c50083490982135426784d92146284c0298a0d2072016c0478a1901e2318c1f38d470e16396450840f189aa014c81c805b21461364267818907460e74060826b045e0ac40e887b5019205d41ca8156811f1dec4b983a304960e72029c4d9099e13541a4877f0f2630cc1ea800d00a611ac1598431053d014e0c48567011e1e4c26a84d918660d241ea800d142e284c85184c10ef610d40298a18811f0d241ea877f0cce1984152843f0205014e3c0877f0d9a0d7c140903b141e061438687ec801b1dfc1458661001a0aca018c4d9204e0e2417a40078062023c00380f300a6285c60a82a9207202a40dd805b0f2a23945b480f116061ee450840f181e2122c24886ee80a703cc0038031180e014c31f8a0d140e03bc5c481a302a6239c3d38a1305f225644dc8ee5083628020a9c02d008a03bc50681a3003628645c487a3140e247c20e859d0b5616a40c4856707e63bec5048ee514260f9c3ca87a911d6238c4688b6317d60a540358d070fd62b844408cfd0ffd014e50680ef141e1e5431388e511d6238c58c8b630346006c50c823b04be284c029802d008a283400d8a190476284c5c4891f0f561e9c11086cd05f23adc4dc815314020c7c10341a3808a00b4503891f14160614473800081e7023c07982aa81ef159c49a84d9204e09bc8ec40f3817602a4003808f00620aa44ed860901e62bec50840f3981203c639c8a0b140e39942868a170b3a1afa003c08f0062281c3c982a9055606fc0e080a9018a02ec876879511ca2da4078910901ee03cc003865b14161ce4732850d142e16745e840f387aa18dc079866081ef0f5431b8697080a30e422080f7088903c61728a110c6e1ba422d8c4a811f00c404790a30686285c1898793171603c2079cf0d142103c61ef87a90f561b342ce818503460a2c0c484d50ace178430d84410bca0852047c343142e0c4c506879511ca2e243d487ab07ce014e2ce803383120b3a018c56101922d9478582ad21460f7428f85230efa12442418c4b142100be1a4808e805b259401682cd132900b60178989005a380c4ba402d805a00bc0788988805b00bc4c4876b130a014c4be8979005a00cc1e4842510d22fac15f402f805e25f40188053994225841658964806326541668964805f094c4c084e701e619ac018802d005e00cc0f78995036614cc449886f16322eec33b8679130a1894385898d00a619841df803b133a1c344c8876309821364211897483df07bc129c267132a00bc019832712ea094c4a88978864f00c401780330f2a23ac4718b1917d619dc3b78cd684a7099c4ca803100663ad4129898484cf03cc335826684bb033c2ad825c84cf01ec06740f38cd600c40198267132a0c9c4c28627177622e445f88af10ba0afc4bc833301e62602199c267132a00cc0188327130a2eec45f885d005e139c29981b38baa06ca193c267132a1a7c4c88031005e00cc01d812f0e1a19e445f885d057e25e4256898109ce175429942bf8a4a11fa133c66b0f26001c0f7c98109ce223475f41ed8af20b9c3e2411b840a07f4090811708b6016a042cb0901be07ba041ca9f03ba2a8203fc36302920d6c52a4061835200a41ae4045808a269202fc5c30ae1017608d805a80931dec199833b065e1eda023c59d092233344d9404584ce0eb403f89d903ba274404189b108a6017402f804700c201140248e150e1a021476789c511962d8c671833d1359020e02e805f008e0184022804900fe020c4ec408580ba017c0238061008a01242298e1500fe27640ee89d10e1a3b3c30388ce810724b44a3407f80ba017c0238061008a01242298e150f4607b44e882bf135201fc01d89dd013208ec29489c480ff2eb44de81ed13a2114c4da805d00be011c0308045009238541fc808300fe021401d89dd0e1a3b3c19388cf138221b40678657077e108a0f6c05d00be011c03080450092114c70a8f77136a0754237805d00be011c03080450092114c70a808300fe31f43c48de310e6273441586f5035607b2237c05d00be) (ReplayFast.packedGroup 6 0x1452a40778f0a04bc05e807b00a61e1c7bb80770cd9033603d80530f0a026205ec78500f6014c0b280bd01333ddc04c40bd82ca1e1409e807b00161e243c38195019a2a5405e8f7712120472066c19502ca04f403d856500161e1409787870b4206743868f3f0199067609789b306423ddc699419580f6014c7bb878500ed059603d81dd06ca06540b08785025e04f43c4800b00a607e43c3870d0f8624240b280350a75059638687c3121207e4694872682c307743c2812f0f12002c02981f90f0e023419c80af00960fb469482850872401a09ec07b00a61e1409787870ece3ddc09e8161145202bc559413d8f0a04bc3c38789151a002c54d8a7d027a27cc0768f5f120e2e2455c841700ee2a9a09ec78900161e1c3c2812f153613ec546407b80f6264a07ac3c9168a193410f829e80f715a4077805300161e1409787890f0e005c3a281dd0f4201ec07a8943151a2a6c53e87671ebe000448340f58d3e07740058785025e1e2407a8363027a29445268a4f028e2c1c52a40f58f121e14097800b01ea29445298a4d02ca293a07ac7890f0a04bc00580f4829302e4027401781da11f4386801706c603d200bc1f914a2294c5018a4d0baa07541fc801681eb0d841628a0b140a0594503407b95722a540a48aa314e60594542405380a603d434f807a81eb1e1c07a819d141e144c4af419d80a603d4289855b0f421a940ce81a9059627a20d4c0f5033a144c3c48bc7031b07543c2800b025e1cdc16589ef13e217540c6419d80a603d42ad87a10d4a144c3bc86110f0a002c3c48a090e0e283450287370c4e0fe467c819d0e16012c1298a1081eb1e1c3c48785025e002c02980f502aa076c39f4155882a339207acfc901ea1754091c2bd144903d61b187c51212324415e8a251452425c6f78f771ad902f655c8aaf154628c431384e709a1014e3c2812f0f0e014c0aa80f50cda048c029878501ea1e1c09781550cda1de405e8301035102f6029878501ea1e1c09781550cda06a42e1855b0ef61de405e8299167106a6163827682470af469940f582aa156c3bc8515024617143d987b7049a03d20aac0530f1214240aa878700a61e14005812f0f1208ac9598161035e03b438681a91212324411681d51dcd08b615e83d70cf106be0aa87870f0a002c097878900e206bc16f422b80a6055405e8992835f075417640719412282c5078a13035e2812029c7870f121e14097800b00e20c3c10880531a520fb48f8890919222b0455e91eb0277283c11d8a0c80a708b42ad87a100e2002c3c2812f0f121e1c3bb830f0d56100409d805312d6091c1158aa2848f11343c2812f059e01c43c387890f0a072427381d5025e002c10886ab0ab61de43e08909120e324442f897b0aee2abc165859d056e146c21b86ee80a7075409782110d561c2c66587c1048e2424648897b155e0b2c15b818900a6085a09dc4010f0e1e243c2812f001601c410881c90ab61de43bb8ab515722a9c54d86cf09ce04ec4b5870b199632a4123859d223a146a09dc779089a15242ce851b02764472187c22d0ab61e1c0aa804301fe257c0aa800b0f0a04bc3c481d505be0c265e382ed8e6e17545338a9f13de315c3868cf685bf05543c2812f0f121e1c16182cf8e1a0b2c06942c383aa1f044848891192219d43b78109178d08b6038855b00161e1409787890f0e284c50b8a091416283c383823b0d4e283448481551122010c502887501fe2782108c1c90baa084454f4045808a0bb2016c02d008a08b215fc0450b590006016804500010ace01680451da90abe022802d06ad081e022802d040d0ab6016804506cd04c6016804502610a9601680451e2d0a8e022836a810300b40228080853f011486441d9805a01140ec428b808a0da213cc0450fc509a6022832a84cf0114016847484bb00b40228dfc84b300b479c4087808a00b40434235805a01144634229805a01147bd4223808a00b44824219808a3c120dec045093906ee0168e40800700b40014199805a1f9a0bfc02d0fc1052e01687e4828300b43ee4105805a011457040c7805a011440640b9808a00b4404409d805a01143f54067805a0114033404d808a0132034c0450ffd013e02287fc80171e243c3804f0f0a1dec3bc877704460abc32b855b001643dc28c80690d9a141411a823304520c2404e84ad0f41027632b83bf025e09546bc812723a647642e9837704f23d42034c7890f0e013c2ad80688017031c3c3878904461de4896804f0ab6195c15787850ef61ddc0058611013a256c0cc806f08ba016c0dd83fb1c550276247805b046a08cc958400b8016031c3c3878904461de4896804f0cae0abc12e8785025e1dec3bb8d330172012c10c81d10406442c04e848f00b608d418782df200609644b5409d8f0e1e241118779225a013c10c81d10406031c157825d0f0a1dec3bb895b033245ec7db83250d8a11741c2814b07f60272005c0c70f0e1e241118779225a013c2ad8657055e1e14097877b0eee055400584ad07c60b0c0a080431226052c36287411f6e012c05c8d4301fe4aca063c7890f0e013c2ad865704461ddc063800b095a3f541f186f50282244c08240c78f121e1c027855b0cae06f40638f7702fe43c20dec7890f0e013c32b82230ef244b477e855b0eee010429388291d4a18448d486511bad))) (q (ReplayFast.packedGroup 6 0x177c38880811162212411887f501720bac16283931f26208c10981b71c6101fe284813f0b42055401d8005030a1e8c09785d503fe04ec483807f1ebd04ee2818b891e9a0c4c09d40ed800a03b465b4017802e1bfc4c94017830a140c002803b025e033c4c98ca1002d0016002869f02e502ae3be83b6800b140c0aa81c7019e04fc2d084e100062cfc0c287a3007604bc0d4879b0f3a2eb40d086cd05f202ac44d88fb12123d3418981a7132e02a40a684a9038a220c1548bdd04f6012c40a81ed0baa00120d3c05904e20a5c0d3835919e61da20a6cc1b062600ec09786651c9a012c0c3814d03da0e8c2e987610c3d06a60018b3f1325069e30b84d7078102ae09f85a109c20614281803b025e22c4443889117ca143428581070a62191c36d80ab016220cc14382a483431684270850318aa1a1447d88b1110e224428581070a620f0c1e583c9015602c4502822314d506760a686228333074426985ed1d2505560018b3f02a9065664482ae81671684270803b025e226c47d890901661e9a0c8c5d5011d05660f081e304aa095c171401d8042007428840b3844215e409986cd0aee11cc22687c50f8216040ac870b094602cc4a3418d95e20cb414784328123137c3678909120e22c4443889117121934287809105150466484890b110e324446880d3839e098415640a79f8a015437640398232000c0c68191198600e2030c0730c76179c2f5858b014d00e60918e63007602bc01c81dd07da04bc1c7812300061e742a78061121227d40698a8e8323063414d838f02463baa0c6c119031a24b40918346831b06340578a58831b048c7a2418580064a62098c88f11222da44848c6b0a1a0f0c098412182420c2a048c09104b1046609485690231013601f804d110105ce001879a82d7093c0d04165852233720b1c6f3123505861e48b6f1c6105761a489d70cde2d9c1ce414fa05e1d1c3ef414782c605ac0804145831206ca075c71101d504fe0018b3f0aa504f63b484d309ae05740e8413b851e0aac15489db09721e5c60d813f0022004c05d41358e1e0412094c0030f39048e0018b3e80330a3c00c411da2ee285207fc6170181038e71e86c70d02077a069c0dd11220b1c7b38a52816b02d422740cd8c6a074a05ec78f076902de31d80b6812b032404a8461018502de39686ca816b21dc08240b38c6a1b0a051c6671d3619a204cc0cb01c648bc02d40978efa3bc4061408d8c6a312c333408582e6028a041c349167501de7df8cb880cb0be43d34053841a2052024c1bf17b900d63bd87791f9a2d9406481911671002e0a580c6800b0c64546400380161e1409787890f0e014c0fc8005000607744968c3307da34a401a881116322a3c02490070e462f4c3834049800600143c2812f06b20db4024804a806b000c0ee8053000a00d43c280b7125a0fb4619800b025e1e2413e872505b2373c5118a2513fe01242ea8ae4806b1e1c0028003186624b469487890016014c0fc8785025e1dec01a859d1a820d143da86cd046608bc0fa884d04fa216c5b8885d14fe24d40838753050602cc28840358f0e00140018c33125a34a40ee83ed0f12002c02981f90f0a04bc3d98e3317961b340258dcf06da401c2e9842b14562c141608752800701dc0018065008600d438140658106000c0ea80770f0a002c002878900a604bc3c387770aca01940778be90312109c41c80d304221c34042843f0dde18841ca81290dba09d446984cb074243fc241835905ee1f243648aa8810b001403284270312159403b80530f121dec10b8925180a360c0a783a102ae0c42032c00300ee1c0a001c053140e002c505807700a6002c3c2812f0f121e1c00189ff1412285c0c28c7513c2109c41c813b034d000e03b89ff0f1228245028785025e175413e808300161e2402981f907f23b5c85381b9111e18bc50b8b691736217c2ea85a1028a39941e28085016a000c0cc8879103e0192041c0770f0e025c514407780a61e143c38099008600d4422878500a60264021803500ee02343c4800b03f202f43c38109111e2da404180ff140a285c0c28a11160e142c0668a0c81ff1e140298099008600d403b808d0f12002c0fc80bd0f0e04244478b6901060b2c4f789e913f627d42d0818d0a1603361df881a811b1e140298099011902f63c280530132010c01a800b025e02342ea83b10e0d02363c48043006a28243c48bc681071e140298099008600d40058789025e1e1c03880830e46075418440838f0e1e243c2812f0016014c04c8043006a01c40418a8d15221c3416140838f0e1e243c2812f0016014c0028099008600d40fc8109112224243e2813506b22f741969195216a0e6a01ac035000901ee44d88fb121215e42bb8dc7054501de3c280530132014c002804318ba00d62b480fe800b014c3c2807b000a293c01a82bd0132288201ac785025e014c005800514f2293c1b181611c5d0016005800514a6048c3c2812f00161e4c01a8083027a1c343c4805303f21e1c0468339015e012c1ae82850776241a01ac7850016294c03d8053057a0264512400580f6014c0058785025e1e243c3800506c610bc5288035028e033450e8c7513ce3ddc41c866c806b0d8c01a8a58800b1e14097813d0f12002c02981f90f0e02f452885d500ee07740b08e2d143a09f4803862714b2) (q (ReplayFast.packedGroup 6 0x179c03141f98bca018a0fbc5b700c507d62d9806283db16c403141e388c6018a0f0c46500c5077e22e806280e701cc03141dd89ee018a098c4f100c5011e2448046810b139c098400d801a02120edc455027d026e04d818c83a71e3c234401f803e0a7a0e7c63d21b5072e147821483931de41fb416d8c7605b206ac63b01a9071e375844681b318e406c41c5981a06320e1d109009506e62c98062836f165c03141b38b36018a001c00322f1028e00180a280a7000c02941af80060832022c0030089008e00180228353000c71341a78006173a0d0c0031b75066e0019040832b000c50a418d8006253a0c2c00314b905ce0018ac482bb000c5654155800629c20a6c0031525050e001856c827f000c541413b800627e2097c0030f21047600186ae8213000c55b40fb80062ab2050c0030d61026e0108933134e24da00dc003003649f456a801b85421c6c15a87cf0036475402ecde1003b000c08e401b80060a84040837f09a61c6c15a87cf00361ab43b18d9d22da23148bc401b8e36006c31a86df025e1b0c00e805d252209b425a85f522e2200c050896680bb1c6c00e82b500ba18d436f86c3014e41bc3e782d72385007631a871b0dbe1b0c097801b21e6134c401801d05fe07441c1906e803b000c38d86df025e43cc26986350d86006c26b83b908ce34c4053801d0fb209b411385d30c1e182c2fa81f70212070c0218ad5152629c455b8acb150616ec125811d015203ea02ec12f0e361b7c07686350d86017400d837b16fe4a4404d823e803b1e2c1c38693003904be36f827e82430a4c09041298d8a0174361403980062afa002c00318ee2a4a001c0031986000c01c8b3f000a3172091c01b00c502161a48d67080602145a840178efe005a08dc16b1a6e0c3208cc4bd0962186a084c6c315b6116c4c5805a820f365c02d404b8096291a078c12f159903b632189ce81cf0dec6bb40d38cea19e431683fe819f439429c40b39f06387a058c3f901723d9413340ab813a1c5a053c4d90d421d8a02ec20303fa046c0e88457069e017204fc377013d028626984d703a2428c394837d04de493a048c0a9072102063c5824912e60ad439a81d080c704fc0318aa080ff1354377405f8312157402f8cad214603c402140759d9602e4145407180d210a2031c2cd14150186313825f040d00ee84386bc805b0d2406840299712217c4d1401d8396104a00bc63f0c7a02ec24240058246005c030801d0c762aa4094854f030a005c00e802d027e140c014804b0c76018401d812f000a0fb417c862500fe01c4458864d079229bc0318a4c80e323ec4848b4f149a24ac52d8a5113ce280c76584df032900b6030856f005a27c405080ec805b00ec0978017003a18ec00283ed0ade06145d68080803b01c401d800500c21e8c28180cf027e1684270812f030a1ae415b80170c4a23ec47a88871066216400e84a901220f14285828505120a1c0588aab01422a9c0168a5504c61d6a038c03b025e001403081850f46140c067813f09c205542d080170c4a0ca4483877f00063d3403283130c86190415580a9183643542548883102a0a140258ba306b23d7c0e4854f0155018603080170c6a0c1a030c503002e18cc067813f09c200ec09780050c6a0fb40c285d51f2e01d44844017800a061401d812f0a06000c59f8bad00c21dac0678071027e07e42d0801711f623f444388911922234400e80a70baa0422053ca91151a29944f6870d01a5005e2818155002e01843b580cf027e00ec0978003167e2eb4002818500e23d340538a91151a299449b89ed0e1a04643e1835906da063402540a78a062eb4030876b019e07e409f803b030a000c59f812f0baa02cc03ac891021101860aa8017000a140c03a80a100c22aa2050c155175a2a2c26f8003167e24fc1c7829b0a0600ec097813f0de20c6c050889b11f624240f885771e9a3d7c17382a2814322440834075800605540c28bad167e0014281803b025e01d409f81f90b42028447d8887003a43bc1e48a6f03222992050c5a11e9a315418986cf13ee29bc54883c913a6175428586270262220c2eb82348103168428181f9010231543678a6f15220f246478f96810323ec47a888716c643bc7cb83ce80eb005c00281550a0601841f6807e80c3033c01480030f3a2cfc03080810182061c306815d055639341aa4061867e428c1a08e9508ba02843c1806118d201d4897838080ff140c014804b02aa000c59f8005030a00ec09782f900fe22c417781ab01020c4c61e87a881030ac415480a7069101fe2818029009600ec0a1812e802f00140aa8503007604bc001801700fe153c6508081027e033c0148baf0bca13dc025922d0336103c1f6834901ce04ec0a1c90915dd04ee17c8155030a140c45882ef03562c72073c2f914aa018c555408180fe328400b808111f6221c0738b1a81db295416e8a0c81cf16842708005030a039c5268adf14b5039e0c283cd0b4231c2048c7a3161e1ae2040c5a102aa001403f8ca1002e3d340328b5b0626039a03fc01701da264c077807f0a0600ec014804b085e14240aa829b030a04bc90784df0d9e0204526892b14060f244ef8c8901d616ac2d4813b063a013c05c83750bbe024209dc4af0e9a177c0d8814881031b3c14284df062e050c800900d1dda23ec47a89010bba) (ReplayFast.packedGroup 6 0x4ac0c485510201019603288fb1086405a087c10f0cd61d143ca88e511c62da40a8800102dd043e0878ad48017002c47b41498ca20c12087c10f02570b34131410f80061d14087812b1bc248ec077800700be02263ca88e511c62da45f58151039229f453b808914c504ae001810f1bc248ec00381890086011e07c893507420c4c8518359008e135c6298f9081f3000c02f826f04e2046c0fb80f920a2068208dc1ff04bd043e0018de12476001c2a881890086040608080e5033209bc1d183a10626428c1ac80470ae10186464806081ff1a846b4400d801a000a06cc149052103560c481f90aa20a6430d90a9036d026600181870682054a015c0030f1e07740fc802b03a602641a4854303c206ca04cc0030f1e07740e9855104ed025e095800280df000c17e86610cce025c169904b0a42146c0378099054e116c06a40958006157404a40838006148428e865d07b6020a06ac0ff1d31027600186330c2604c406a810f0236016c0f0809d03f6083c34180d88237000c09882d30132046c29040f9800624d40c4826f04e208f41ce81d102e2081c07c81a1018a0b52151cb610bf9090e3c7863b19e905be5318a87048629da0b2c003069207840b2834102dd0a662a88189214a083210ad03900050356098863b00b2085406a41b1836209a2148c69b05210a36001855d0192062487e40f7a092198424080f684a7001c001424580be000a10fc0030dbe18d412486c306921e0c03981bf05fa198c35091c2841b06242a8810082cb000c0f0825282a3087c499409d80060f8c1ed865d013902fe00181ed0262061c1a080cb02a214840b280be835b000c0f681310c6a340c106802d08320a62090c6a103ca048207bd1c301ee0f9204ec34900de46fa005c2310c4e2c646e2828d00d609141b7800b0139052e0d68f6302963882150c00303f206242a882550c390a6e14d8002853f1b5426287ec84cf07d43748266815f33fc057429983c2381a14bc04d041a0742105c5df06e21f12069c86701a500ee390878b0076082c3e942938806368a148c4d90a9a102c2244287887a1f02109d1d50312384c17a41e5830213642f8854d0c4102ce34983e90dbe0c5405941cf83f2062474985510c3a135c26981f7210a027c1d4417f8d42136436f812103ca0604103827103ee187a090c6df02fd046e109805a820f045408340af8c761e3c08d869102da073c860809f024101560578054816b02bc05a4227815e089a09cc0af027100d60578034826f02bc09b407d815e01f2142c0af0d71076e05781da850702bc198419b815e066a0aec0af02b909fe0578ab884fb02bc567427b815e2aba131c0af142d08661b68f6c82ff19443b1876509a6098a04ec773051a01ac10c809d020a364c43c817f08a20eaa13ccd4b05e9098e13781d084872fac5b184e71ebe3e5c03583f5048602aa09ac4d90d361d8a093c1350e95026e2d0809b0391047e08f8d9d024d08262a684d91cea188c80782f483931e5400088e48293082434d81490b6a0722119c1f904c5049604f823303a102be09280ae828b03ec09f802324a902be057892d007202bc00181451bc1060e0c180c5020502fe1ed80be83673bd40d9400d8ef60032130c0df1ecd02be05786f8825718d43c5872b02561b140b58f85205a0ecc8e182611db902be0578ffe843f2e6c49b4125986a000a026c125040e087a004c0090099099e26a83df04cd09de0ee81f90a7109d62058f8084db069c7af426783be124a131c1dd15d1002e1e1800a819f1e3c3c080ce84c30d2417e858e829f189c66f83f9029d097e10381d084b7081409042218966088210bc64108b61b0a093c127024a19420c9c217032508be1178ad50309096602581af2011095e1f59202833b18d432189aa8287016c87682ab0286067212ac1f503ee428c13886e5085a0e8a129cc4b021e0ac20dcc1df0d9105be03181b902de3412127c12915e106ee19681bb1eea027c0e881251745049e08f82491bb2049a124c1e10c821b0a06ac1bb03be412403181b902de035201bc551006d04d63888134837718ec39682488223056c08282b3022215d40dd8832806f0bd401b421d96c60a541ba8104803f1934329862b043a007a126c01b007103560e8909101a9092e07080df0089086e261870f196a089205ac5d509ce05740b987a719523c4c2a488f50e161c443878629089a2d8c4b5837508da02d20bcc21b04f205e462f83c7106a18ac2068652841b078c0c9c1ff037105de2a88192828f03940be8c05028e08340bb424983c61b0a123c1ed026216220a5c14b10fd08fe2ea8ed680ab016402a822683ef07d40fb805a847b134c0ff861e83cb136466c41d783ae405a015c1dd0055004e00980110175052634d81e4821f06e491c80628217043c085814880771e2c01d87d684771a5c319840b195e163a014c5a109c200a211acc490f2908ce0c0839c845f0b24116c2c50329005e3198016810b17540424179847a05e2006c547001904a6076812884571dec12d41cf8f1e073a0b6c78f02d9089e2b785d0802315bc00840138ade004a111c56f0a0108862b7846680c71664031421f8b2a018a093c12700c502fe05f8062842f117c03142158b72018a109c5bd00c5047e08f8062824b049403142118b22018a106c5fb00c5081e2f5806283ff)))) (q (q (ReplayFast.packedGroup 6 0x1c09f8be702a905d662281548293052401c415b800e0024003815d027e042407d8627035e06540ea8175029a137c44a88b900720b2c33b815b02760fe4019815482eb001c01c800702e30a840afc2cb02750026004803882bb001c122801c823f0b2c0ca40ff800e00e2077c0070186035407d8eaf1192013a06ac0070319030e003815c815f18dc07f401f809a09cc061801f02e21ba40578f0c81171e340da808a81a318d402680271ae60344786832f01a902f631983e90d261b7c38c816b0a56057c361868b098e2b6c11040b780e6056401e40af80ee02f2005c63b00320134057815f052e0cbc0fb800b013d02be0138073040a19946b98211016e027a023c63b004e04a407680ae8013047c00481f7008e07f40774007800e378209bc027026e0de412d401986ee080c00c41718f16013431d872b01da0342001c1830005050e0a1800282df0674001416985fa000a0afc1bb0005056e12a800282af093c001402d805a000a068c0d10005054e678800280f70a6c03d4035806a000a024c04900050546169800280330064001412d825a000a0a7c1ef0005051e41e8002805f00bc001413982ea000a07ec0fd000504de0e580028257071c00141198502000a087cb7f0005040e1158002819b033400141018692000a07ad2b1000503ce37e800281df12e400140d5853a000a045c08b0005033e4628002807b00f400140cb9ace000a064c29b04d103165b28002817b32f400140bb88c2000a058d0a30005028e876800281373ef400140899a06000a043cba3000501e61a0800280ef032c00140718192000a036c0c5000501ae578800280c70aa4001405f8556000a026c28f0005011e19a8002804f0cb400140218382000a00fc1bf0005005e00181ed02624a0a003c00715a90026001828f023e00240398063052e077c03b40098006047c10286650c863efc37181b8800f000c00481a30256000c004828f065a001c15580a9107a0164154819f009202ec5b28017003e06243ca88e511c62da45b18e65150e29fc001805700120cb414782a91e1a3edc10b90b500d9007e0018009051e0cb400382ab009202ec41e8073031207d40268193013e03cc0e840178006001c004883d051e0cb4155804901760f645b280ef0e8a1bcc129834b002e0624709839d06f20664044923a802f000c0038009065a0a3c41e82ab009202ec1ec86f306960164154819f00e61e0c0e7812e800f001c095401380060cb40918b7f06f600644ed815705620e64062817d0025001e1788003002e00240038b6500e21e5447288af0042007c03c40218546252a00fc0210b56007a010c8e72359007e14d8b69115e3ec41e4838f00120b948d686cf004e38c40d8801e802f04ac00180090e8a2d9419680ef04a6010c0c489351c260e7403883790332026c07c400995aa37840958003002e002409180b1000e01c427085a1031200845ea89bb077e0c4c0a980c1014500860588071001203bc09185a109c21d145ea80210391005e0958009024602c403885a1002e46b447382f0802f02c400480710246006c09b823480132b546f08003001203d402381c3247604ac003805f235a01c43ca88e511c601ac5b48b8916c63ab475780251d96005c0a88069059a087450440178006062400b80430aa203540c1814703ea019203cc2cd140901c61668a0680d746b40958c01010d0196001878f2146016c0e082a90f0208ac06780bd0bda0bd4771826b073208dc786825680bf000c0238007008604ac91d80ef001203d402f811d00c20b340354061800606240e38fbd0c6a15440c180fd1e1a0f42004cde10006011c07a838f01de070c91d812b000e0024166807080a3082c03a40098006011c00380a1008604ac91d81c30012005c0c48551045605dc3c7820d020603f406b80e500a2000c0e8840902d2193c153839880a31e3c05080790822062c0d281cd0bd204642ce806480171cb40f189188013000c07a804702720a0c0048007247604ac14282cd00a100261418795038a137c47288eb11c622bc5b48b8910de2c645f5800b04fa2aec50c8ab115923abc0a78ba10c4e39ac36781eb16aa0024168400b8f2a238c5f58b6311d62c6447288af09be018413d800b04fd01865c48eaf00c103d66f080b184a60a32038c29b0f2a23945b4815111c62d8c475886f10962e2445780711d5a3b2c04380b1004a3abc034836d1b8e08741598a651516056c1e486cf003e3542058c29b0f2a021c4718b631d9623945c48ead115e076c5318a7b0d9e009c18f8179057e0b42038ca6f15562a041e48fb111923abc038406b808e1e544728b6902a2238c5f58b6311d62c645c480f500d62ad45468a7d05163b2c1ba8225017101ae023879511d62c644718b6317d603d4437836f1c3229bc2ff916515221c4c03580b081eb011c5208a45147628dc38682b90f85017e0238e3880a31e5447288af17ae2e2475780f500be014207ac29b0f2a23945c488af156a2a9c01283c90d9e007c013405f85361e5402f88e316c62bbc6e3836d11ca2e24757883f115e0dbc6da82b30c4e09040af81d701e9002e313800a80c322bc5eb8b6317120a541058075156a0184555405f8b4213840438f8b1555011e56a800302023784003805f0312010c91d812b01de043c02341018006378491d80070086) (q (ReplayFast.packedGroup 6 0x8c1c54009800e00e40008007001206540098635003a0474165812b0276026c21a809503121dec09680a30dd203da00ec007032a057c21a8189025a007403c80b107be01fc2418f0d0119007600080c101e9006e31a802706f635cc0454013800e06540af80050002001c06180090246042407d862705b6053400d813f0b4210d427386cf002606bc0298e3711ea06ac3d6831301e9006e003819500360a3400e401b800e10d42ac803502bd00260038039000a001c010810900120554078870d032a075400d817b0299008600380390002001c0848009033603c40ca811d0256075400d814d025e07dc0d6813f01e600840398019052d006e0038001032a002408e80430002001c0cd82cb00c204ea004c0070072000400380c3000a006c08480f10e1a066c1c78029027e16840ca802f029a17547cb828705c2065c48386d70daa18bc42f8008805f00140008007018604240cd819503aa006c014813f0b421074078870d0a4a00bc62a82871b8223ec2ec85db06e6324406980c6805f030c00380010a4a04240cd8195003600a409f85a109c21074078802f02be009c31a8049028e04e40da845b052500be00380050186035436a86d703aa1c3402581af1c3230fc64a8909120e0c7c3168c9110be01a433c886504c900a6000863507c2156403781511e1a412c03b85228037001c01c8001000e04240cd801b029a091c09f80f1032a04bc0ea8021016e054a010c007000a030c06a870d009606bc70c836d1212241c421889119222e2415d828b01c2076200dc00703f21534065803904ce02c40ca82cb00c604ec01080a28013001406a870d09c207c409980c905ce0974174862d200d0016000800702e5000600480010c661a4c01d8007018600140c2800100121a4c319802f027e03c400d814d09be00c42d085d51919006e00380c3000a03c400480010d2618cc017813f0f1e069c02a84e10b4232143e1870b083e05ac1f48038800b001c01c8001001202f40594001800e093400380c301aa00140c28031005e04fc3a280f1034e006c0a68f270b0e241c06e80008037030c0038005034e03c40c2802f027e00c42d080090036404c3d38dc10ba623ec3858303110e00ca00dc0c3000e00243c78005034e03c40c2802f027e00c42d0866b0e8a1b3401c863b0e3210ec00d80230bb2176c74e8883110e2d8c47d87c317261eac055804b062608e40768129036a021c21080371325006e00380c3027e2fc40148906800b001c01e80c3000e011c0a6801b005e04fc01885a109c203ec2ea805702aa008c74e80e91106221c1f88beb10b223ec0028e2904c215e43d6813b01ae0c4c0998189126a0e440ca8271015201b40b0805b08da08a202bc0070072001c0ca815f00121c6409a86e50d3604642e680a2808f002404080c3000e00bc09f80310b42002406c80231d3a006c44388fb0f5a0c4c0ca803902be002406c8043126a0624106817504de0e74072838c8037001c06a80c3005e002401c87190d9a0e3c09a8023003603c409f80310b421384023814d0baa3a74443807a808f001c0ca815f000e00e400487190d9a011c02581350086006c078863b006200bc09f820d011203940e6816d248a029201ec24d01e100ce0118e9c806308bc003801d000e01540178031008603e449a80790162135c0fa81a1040e0522018c4d923aa00cc1c4811a805f001c0ca815f048a08ba004c007049a08bc0038039005e009c04280310032002401e871d024900f600c86df0c6a009c02686c3022a055c09e80a7013e0e5c2698457028500260188009005e021436f8635004e056401e81b502a609e402b865106f2060417d806b073e187c08b875702c6089a02bc01902ae04f404f839709a6041c067861e805f001c02b80070072030c003800901e2036c0a685d50062021409f85a109c2042431a86df005e055411f83f9111e03a442f83bf0aee05440b4844d209100be01886df0c6a1a8438f80af025602c4017805a81b7001c01c8007006206540048085027e012c07881090242010c00381d502be02260618189041a035c0729017033221041378b89097e0e8a042c031000e00b60ca809502bd00260038009000e00b402bc22d030900b60038039000e00b43858031032a012c02a814d01e204240bf815507f23a9a016c02d00620154097821e805b00c436f863500aa04c40978089005a0f6c0f081512091015611780070072001c0b881948083030c06a85a70b4a01a4003813b029a139c06d8104806308bc00380f10212056c018815d008200e400380c3029a175409f85a101f62c1c0aa80550276021463d405580321364013804d0dde47540928055097a12d40b78dd700ae053a020c00702b6057401880410072001c06180d50046055409f84e10b42042407d81950c4e1d140ba813b021605dc1a88e9d0db20a240a5888882eb009c13c80191d26134c0924041800e009c1098041007215340f284d9004e006413c820903a2188402a8407030e016c24684428217001c0ba813e8063001c06180d502b6042407d862701e2012c0ae813f0b4213840ca8031029a17540d7805304b206a445687130e2a226c7359217021607c2018c007032a056c0ae813f09c2012c08480fb0c4e03c40d781d5112a210416590170276035c01880430419052e437814a82ef) (ReplayFast.packedGroup 5 0x4e003802d001900460048005000e0004078804b001a0654015814d00220554009813f09be322400e8887059604ec00b80991e19005e003813f09be003400b807302d23b4c05d4017800e002400b813f001a18ec010810102ca0784124859d1d5219fa010c009001a18ec3c1867d0d86077c8e181510145005e004800d01e604ac31d80f680270024006813103da02fc78680cd013a020a008c007001200340ca869704ce04ac08c80a302bd00360048007001a06541d382c50309003600380c3000a03ec0088155002600840048007000a030c000801300220554006804d01e203ec36781950c76090c0a685d50436005c0c281a706a6404c257870b0e221674191807d008201c41284021827e13841de4011845e001406a80c3000e0024010813f0026003407880fb004e023c2e985d5029a2ba427181b5002a199409b8ef5042a0042010c0d5000a030c003800900261074006804d01e203ec0ca85030486053400b8185037a09b200bc007001a0654062815e802708bc004800b001b001c06a80c3000a03c407d86cf032a012c006813f002e0554011802109c2168462a801311f623d43b886290c56023c07588b1110e21242ec85db022638c428880b900ce011404980ad009e20c414f8e5d0f7e0bca010c007001a005c0788021029a030c0028007009603ec367819501d6055410d813f035e00740a288b1108618a43158e310496079c80b402180020024050863b0f1e07740818782802f001c00280d50186003409f80f101f6005c010819102990086002800701aa030c00480f1001a04fc07d86cf002e315447a885916c623ec02581950a4a06bc1b68dc715de03ac5d285d302221c2c574857b04ea113484e4017800e030c06a8005083a003409f804b01e203ec3678195002e053426f80eb035e0db40108909120e242c42188331712212c46886290c5600940778eaf119220b40a0806903e6037c1799017021a07a4093402181860354003800501f61b3c0ca80eb09be0dd411280b900ea007443d88fd11ea22c4421883311a208c4314824b202e07a40f387510ca60f2c01f401784660022006c0050186001c00b800d02aa012c07880fb0d9e0654010814d0baa139c10d80eb1b8e063c48486290c5622441258dec8043000400680a10012040c121400d8012001400080070186035400b804b01e203ec36781950c7606bc1b680eb001a05342ea80b51ebe37bc25785a70b4a241c314862b063a013c425825d105a39c2006c0090c761e3c277800d0f05005e0038021002e04ea010c007023d007600280c301aa23ec4848050801300241174013800e030c00280fb027e))) (q (ReplayFast.packedGroup 3 0xdb40088013027e0014443889100ba0624000814d1ece399406b80908003001c02580f10022004c1b6801700ba010c006855100063c340004005800a030c06a88fb12122e9410c80748003001c00480010022012c078801306da005c00e8043001a18ec2a88189041a000c07285e900ca008400a81691852470c24386190d8e080417a40218012016407285e901fa029422d80e2803b030c00380090f1e06540aa8043027e1684006863b01e619841d283bf07de018409d8e7b16d63a7200bc0070186002409f85a109c2003431d8697002e05346428f5e802f0024061800d0d2e046431d878f176a08ec38583370cc5) (q (ReplayFast.packedGroup 2 0x88c08b81668007001c078822f01aa030c0038001009a0e3c0138003029a00142ea84e7001604fc2d0807b110e319402f400b800e00240028003029a0004006863b018a04ec06e8587001e0d6438580d102ad0016004800b0001000e0048001009a0034024858e800308bc00483a7045e001c06180f10096) (ReplayFast.packedGroup 1 0xff045e002400680030002007c04b8f0d009a09cc3c581230c76006400d810f01ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h64 h84 h91 h112 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1043,(R Z4034 u84 84),Z1043,Z1043⟩,Z1773,Z2425⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3696,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u57 Z1225 57),Z4119,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1938 70),Z2627⟩,⟨⟨(R Z578 u92 92),Z3879,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1465,Z2112,Z2801⟩,⟨⟨(R u112 Z775 112),Z3961,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1575,Z2304,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3472,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1077 6),Z4052,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1820 u44 44) u52 52),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u65 Z405 65),Z3752,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1294 u58 58),Z4137,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1973 7),Z2685⟩,⟨⟨Z618,(R Z3906 u84 84),Z618,Z618⟩,Z1494,(R Z2168 u122 122),Z2837⟩,⟨⟨(R u65 Z830 65),Z3979,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1638 u92 92) u128 128),Z2335,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3574,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1127 7),Z4084,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1846,(R u121 Z2531 121)⟩,⟨⟨Z454,Z3792,Z454,Z454⟩,⟨(R u28 (R u27 Z1378 27) 28),(R Z4160 u53 53),(R u28 (R u27 Z1378 27) 28),(R u28 (R u27 Z1378 27) 28)⟩,Z2011,Z2745⟩,⟨⟨(R u70 Z667 70),Z3926,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1519,Z2221,Z2857⟩,⟨⟨Z889,Z3997,Z889,Z889⟩,Z1695,Z2365,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3633,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1176,Z4101,Z1176,Z1176⟩,Z1890,(R Z2588 u122 122)⟩,⟨⟨(R u27 Z493 27),Z3854,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u28 Z1394 28),(R u57 Z2070 57),Z2781⟩,⟨⟨(R u7 Z706 7),Z3943,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1538,Z2264,Z2904⟩,⟨⟨(R (R Z948 u84 84) u91 91),(R Z4015 u84 84),(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,Z1733,(R Z2404 u48 48),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1053 u69 69),(R Z4038 u84 84),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1778,(R u112 Z2465 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3712,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4123,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1946 70),Z2642⟩,⟨⟨Z586,Z3883,Z586,Z586⟩,(R Z1476 u125 125),Z2135,Z2805⟩,⟨⟨(R u112 Z784 112),Z3967,(R u112 Z784 112),(R u112 Z784 112)⟩,(R Z1583 u91 91),Z2311,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3495,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1093 70),Z4057,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2496 57)⟩,⟨⟨Z421,Z3763,Z421,Z421⟩,⟨(R (R Z1317 u92 92) u122 122),(R Z4148 u53 53),(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,(R u7 Z1978 7),(R Z2695 u84 84)⟩,⟨⟨(R Z627 u69 69),Z3912,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1500,Z2183,Z2841⟩,⟨⟨Z840,Z3983,Z840,Z840⟩,(R u1 Z1656 1),Z2346,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3589,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1142 71),Z4088,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1850,Z2548⟩,⟨⟨Z463,Z3825,Z463,Z463⟩,⟨(R u28 (R u27 Z1382 27) 28),Z4164,(R u28 (R u27 Z1382 27) 28),(R u28 (R u27 Z1382 27) 28)⟩,(R Z2035 u48 48),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z674 70),(R Z3930 u53 53),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1525,Z2252,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z896,Z4003,Z896,Z896⟩,Z1707,(R u112 Z2369 112),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3652,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1189,Z4106,Z1189,Z1189⟩,(R Z1901 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R Z524 u91 91),Z3861,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1434,(R u57 Z2078 57),Z2785⟩,⟨⟨(R u71 Z721 71),Z3947,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1545 27),(R u112 Z2268 112),(R Z2909 u128 128)⟩,⟨⟨(R u28 Z956 28),Z4020,(R u28 Z956 28),(R u28 Z956 28)⟩,Z1743,(R u112 Z2411 112),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1057,(R (R Z4043 u53 53) u84 84),Z1057,Z1057⟩,Z1789,(R u112 Z2472 112)⟩,⟨⟨(R u1 Z370 1),Z3719,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u121 Z1251 121),Z4128,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1951 70),Z2646⟩,⟨⟨Z599,Z3896,Z599,Z599⟩,(R Z1480 u125 125),(R Z2142 u58 58),Z2815⟩,⟨⟨(R u1 Z806 1),Z3971,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1589,Z2320,(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3524,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1100 70),Z4061,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1831,(R Z2511 u53 53)⟩,⟨⟨Z434,Z3778,Z434,Z434⟩,⟨(R (R Z1321 u92 92) u122 122),Z4152,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u71 Z1994 71),(R Z2699 u84 84)⟩,⟨⟨(R u6 Z638 6),Z3916,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1510,(R (R Z2195 u44 44) u59 59),Z2846⟩,⟨⟨Z858,Z3989,Z858,Z858⟩,(R u65 Z1676 65),(R u112 Z2356 112),Z3204⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3602,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1150 71),Z4092,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1876 u5 5) u53 53),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z471,Z3829,Z471,Z471⟩,(R u28 Z1386 28),Z2043,Z2765⟩,⟨⟨Z682,Z3934,Z682,Z682⟩,Z1530,(R u112 Z2256 112),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u27 Z903 27),Z4007,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1720,Z2380,Z3257⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3658,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1204,Z4110,Z1204,Z1204⟩,(R u6 Z1912 6),Z2613⟩,⟨⟨(R u28 Z530 28),Z3866,(R u28 Z530 28),(R u28 Z530 28)⟩,(R Z1453 u61 61),(R u121 Z2096 121),Z2790⟩,⟨⟨(R u71 Z729 71),Z3953,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1550,Z2280,(R u57 Z2927 57)⟩,⟨⟨Z1015,Z4025,Z1015,Z1015⟩,Z1748,(R u112 Z2415 112),Z3335⟩⟩⟩,⟨⟨⟨⟨Z35,Z3441,Z35,Z35⟩,⟨(R u6 Z1069 6),(R Z4047 u84 84),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1797,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z391,Z3735,Z391,Z391⟩,⟨(R Z1263 u91 91),Z4133,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1965 7),Z2678⟩,⟨⟨Z610,Z3902,Z610,Z610⟩,Z1487,Z2161,Z2833⟩,⟨⟨(R u65 Z821 65),Z3975,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1634 u92 92),(R Z2327 u125 125),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,Z4079,Z1110,Z1110⟩,Z1839,(R u121 Z2523 121)⟩,⟨⟨Z443,Z3786,Z443,Z443⟩,⟨(R u27 Z1339 27),Z4156,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z2002 71),Z2733⟩,⟨⟨(R u6 Z651 6),Z3920,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1514,Z2217,Z2853⟩,⟨⟨Z868,Z3993,Z868,Z868⟩,(R u65 Z1684 65),Z2360,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3620,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1156 71),(R Z4097 u53 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,Z2579⟩,⟨⟨Z478,Z3837,Z478,Z478⟩,(R u28 Z1390 28),(R u112 Z2054 112),Z2770⟩,⟨⟨(R u7 Z700 7),Z3938,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1534,(R u112 Z2260 112),Z2895⟩,⟨⟨(R u27 Z916 27),Z4011,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1725,Z2396,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1215 u84 84),Z4114,(R Z1215 u84 84),(R Z1215 u84 84)⟩,(R u6 Z1923 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z574 u92 92),Z3875,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1457,(R u121 Z2104 121),Z2794⟩,⟨⟨(R Z761 u48 48),Z3957,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1563,(R Z2299 u61 61),(R u121 Z2937 121)⟩,⟨⟨Z1035,Z4029,Z1035,Z1035⟩,Z1754,Z2420,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3376,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1045,(R Z4035 u84 84),Z1045,Z1045⟩,Z1774,Z2427⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3707,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u57 Z1226 57),Z4120,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1940 70),Z2629⟩,⟨⟨(R Z579 u92 92),Z3880,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1466,Z2117,Z2802⟩,⟨⟨Z777,Z3962,Z777,Z777⟩,Z1576,Z2306,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3488,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1086 70),Z4053,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1822 u52 52),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u65 Z408 65),Z3753,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1301,Z4138,Z1301,Z1301⟩,(R u7 Z1974 7),Z2687⟩,⟨⟨Z619,Z3907,Z619,Z619⟩,Z1496,(R Z2169 u122 122),Z2838⟩,⟨⟨(R u65 Z832 65),Z3980,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1639 u92 92) u128 128),Z2336,Z3158⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3575,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1130 7),(R Z4085 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1847,(R u121 Z2532 121)⟩,⟨⟨Z457,Z3817,Z457,Z457⟩,⟨(R u28 (R u27 Z1379 27) 28),(R Z4161 u53 53),(R u28 (R u27 Z1379 27) 28),(R u28 (R u27 Z1379 27) 28)⟩,Z2017,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3927,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1520,Z2222,Z2858⟩,⟨⟨(R Z892 u84 84),Z3998,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1701,(R u112 Z2366 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3641,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1178,Z4102,Z1178,Z1178⟩,Z1892,(R Z2589 u122 122)⟩,⟨⟨Z504,Z3858,Z504,Z504⟩,(R u28 Z1395 28),(R u57 Z2072 57),Z2782⟩,⟨⟨(R u71 Z714 71),Z3944,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1541 27),Z2265,(R Z2906 u128 128)⟩,⟨⟨(R (R Z949 u84 84) u91 91),Z4016,(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,Z1736,(R Z2406 u48 48),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1054 u69 69),(R Z4039 u84 84),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1780,(R u112 Z2466 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3713,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1234 57),Z4125,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1947 70),Z2643⟩,⟨⟨Z590,Z3884,Z590,Z590⟩,(R Z1477 u125 125),(R (R Z2138 u44 44) u58 58),Z2806⟩,⟨⟨Z786,Z3968,Z786,Z786⟩,(R Z1585 u91 91),Z2313,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨(R u70 Z1095 70),(R Z4058 u53 53),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1826,(R u57 Z2497 57)⟩,⟨⟨Z425,Z3769,Z425,Z425⟩,⟨(R (R Z1318 u92 92) u122 122),Z4149,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,(R u71 Z1988 71),(R Z2696 u84 84)⟩,⟨⟨(R Z628 u69 69),Z3913,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1502,(R (R Z2191 u44 44) u59 59),Z2843⟩,⟨⟨Z845,Z3984,Z845,Z845⟩,Z1661,Z2348,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3591,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u71 Z1144 71),Z4089,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1851,Z2560⟩,⟨⟨Z466,Z3826,Z466,Z466⟩,⟨(R u28 (R u27 Z1383 27) 28),Z4165,(R u28 (R u27 Z1383 27) 28),(R u28 (R u27 Z1383 27) 28)⟩,(R u112 Z2039 112),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3931,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1526,Z2253,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z897 u84 84),Z4004,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1710,(R u112 Z2371 112),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3653,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1191,Z4107,Z1191,Z1191⟩,(R Z1902 u69 69),Z2594⟩,⟨⟨(R Z525 u91 91),Z3862,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1450 u61 61),(R u57 Z2080 57),Z2786⟩,⟨⟨(R u71 Z723 71),Z3948,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1546 27),Z2269,(R Z2910 u128 128)⟩,⟨⟨(R u28 Z962 28),Z4021,(R u28 Z962 28),(R u28 Z962 28)⟩,Z1744,(R u112 Z2412 112),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1060 6),(R Z4044 u84 84),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1794,(R u112 Z2474 112)⟩,⟨⟨(R u1 Z373 1),Z3721,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u121 Z1252 121),Z4129,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1952,Z2674⟩,⟨⟨(R Z601 u5 5),Z3897,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1481,(R (R Z2143 u44 44) u58 58),Z2823⟩,⟨⟨(R u1 Z808 1),Z3972,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1611 u64 64),(R Z2323 u125 125),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3543,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1102 70),Z4062,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1833,(R u121 Z2516 121)⟩,⟨⟨Z437,Z3780,Z437,Z437⟩,⟨(R u28 (R u27 Z1330 27) 28),(R Z4153 u53 53),(R u28 (R u27 Z1330 27) 28),(R u28 (R u27 Z1330 27) 28)⟩,(R u71 Z1997 71),Z2727⟩,⟨⟨(R u6 Z641 6),Z3917,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1511,(R Z2196 u59 59),Z2847⟩,⟨⟨Z860,Z3990,Z860,Z860⟩,(R u65 Z1679 65),(R u112 Z2357 112),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3603,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1152 71),Z4093,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1879,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,(R u28 Z1387 28),(R u112 Z2045 112),Z2766⟩,⟨⟨Z686,Z3935,Z686,Z686⟩,Z1531,Z2257,Z2886⟩,⟨⟨Z905,Z4008,Z905,Z905⟩,Z1721,Z2382,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3660,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1210 u84 84),Z4111,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u6 Z1915 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z554,Z3868,Z554,Z554⟩,(R Z1454 u61 61),(R u121 Z2098 121),Z2791⟩,⟨⟨(R u71 Z730 71),Z3954,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1552 27),Z2283,(R u57 Z2928 57)⟩,⟨⟨(R (R Z1027 u5 5) u53 53),Z4026,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1749,(R u112 Z2416 112),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3443,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1071 6),Z4049,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1798,(R u112 Z2483 112)⟩,⟨⟨(R u65 Z396 65),Z3737,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1269,Z4134,Z1269,Z1269⟩,(R u7 Z1967 7),Z2679⟩,⟨⟨Z612,Z3903,Z612,Z612⟩,Z1488,(R Z2164 u122 122),Z2834⟩,⟨⟨(R u65 Z824 65),Z3976,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1635 u92 92) u128 128),(R Z2328 u125 125),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1116 7),Z4080,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1841,(R u121 Z2525 121)⟩,⟨⟨Z450,Z3787,Z450,Z450⟩,⟨(R (R u27 Z1348 27) u59 59),Z4157,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u71 Z2003 71),Z2736⟩,⟨⟨(R u6 Z653 6),Z3921,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1516,Z2218,Z2854⟩,⟨⟨Z876,Z3994,Z876,Z876⟩,(R u65 Z1685 65),Z2361,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3623,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1158,Z4098,Z1158,Z1158⟩,Z1884,Z2580⟩,⟨⟨Z481,Z3839,Z481,Z481⟩,(R u28 Z1391 28),Z2060,Z2771⟩,⟨⟨(R u7 Z701 7),Z3940,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1535 27),(R u112 Z2261 112),Z2897⟩,⟨⟨Z937,Z4012,Z937,Z937⟩,Z1727,Z2398,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3689,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1216,Z4116,Z1216,Z1216⟩,(R u6 Z1924 6),Z2623⟩,⟨⟨Z575,Z3876,Z575,Z575⟩,Z1459,(R u121 Z2106 121),Z2796⟩,⟨⟨(R u112 Z769 112),Z3958,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1564,(R Z2301 u61 61),(R u121 Z2938 121)⟩,⟨⟨Z1037,Z4030,Z1037,Z1037⟩,Z1760,Z2421,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1048,(R Z4036 u84 84),Z1048,Z1048⟩,Z1775,Z2434⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3708,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4121,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1941 70),Z2630⟩,⟨⟨Z580,Z3881,Z580,Z580⟩,Z1468,Z2124,Z2803⟩,⟨⟨(R u112 Z778 112),Z3965,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1581 u91 91),Z2307,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3489,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1823 u44 44) u52 52),Z2488⟩,⟨⟨(R u65 Z411 65),Z3756,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1303,Z4139,Z1303,Z1303⟩,(R u7 Z1976 7),Z2690⟩,⟨⟨Z622,Z3908,Z622,Z622⟩,Z1497,Z2170,Z2839⟩,⟨⟨(R u65 Z834 65),(R Z3981 u84 84),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1644 1),Z2337,Z3178⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3577,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1132,Z4086,Z1132,Z1132⟩,Z1848,Z2541⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨(R u28 (R u27 Z1380 27) 28),Z4162,(R u28 (R u27 Z1380 27) 28),(R u28 (R u27 Z1380 27) 28)⟩,Z2023,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3928,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1522,(R u112 Z2250 112),Z2859⟩,⟨⟨(R Z894 u84 84),Z4001,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1704,(R u112 Z2367 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3644,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1181,Z4103,Z1181,Z1181⟩,Z1895,(R Z2591 u122 122)⟩,⟨⟨Z507,Z3859,Z507,Z507⟩,Z1428,(R u57 Z2074 57),Z2783⟩,⟨⟨(R u71 Z717 71),(R Z3945 u84 84),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1543,(R u112 Z2266 112),(R Z2907 u128 128)⟩,⟨⟨Z952,Z4018,Z952,Z952⟩,Z1741,(R u112 Z2409 112),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1055 u69 69),(R Z4041 u84 84),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1784,(R u112 Z2468 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3716,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1235 57),Z4126,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1949 70),Z2644⟩,⟨⟨Z592,Z3885,Z592,Z592⟩,(R Z1478 u125 125),(R (R Z2140 u44 44) u58 58),Z2811⟩,⟨⟨(R u1 Z795 1),(R Z3969 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1586 u91 91),Z2315,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3517,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1097 70),Z4059,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1827,(R u57 Z2502 57)⟩,⟨⟨Z428,Z3775,Z428,Z428⟩,⟨(R (R Z1319 u92 92) u122 122),Z4150,(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,(R u71 Z1991 71),(R Z2697 u84 84)⟩,⟨⟨Z633,Z3914,Z633,Z633⟩,Z1508,(R (R Z2193 u44 44) u59 59),Z2844⟩,⟨⟨Z849,Z3987,Z849,Z849⟩,(R u65 Z1670 65),(R Z2351 u48 48),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3593,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1146 71),Z4090,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z468,Z3827,Z468,Z468⟩,⟨(R u28 (R u27 Z1384 27) 28),Z4166,(R u28 (R u27 Z1384 27) 28),(R u28 (R u27 Z1384 27) 28)⟩,Z2040,Z2753⟩,⟨⟨(R u70 Z677 70),Z3932,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1528,(R u112 Z2254 112),(R Z2883 u64 64)⟩,⟨⟨Z898,(R Z4005 u53 53),Z898,Z898⟩,Z1715,Z2372,Z3255⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3654,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1193,(R Z4108 u53 53),Z1193,Z1193⟩,Z1905,Z2606⟩,⟨⟨(R Z526 u91 91),Z3863,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1451 u61 61),(R u57 Z2081 57),Z2787⟩,⟨⟨(R u71 Z726 71),Z3951,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1547 27),Z2273,(R Z2911 u128 128)⟩,⟨⟨(R Z974 u52 52),Z4022,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1745,(R u112 Z2413 112),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3410,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1063 6),(R Z4045 u84 84),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1795,(R u112 Z2476 112)⟩,⟨⟨(R u1 Z376 1),Z3722,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u121 Z1260 121),Z4130,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1958,Z2675⟩,⟨⟨(R Z602 u5 5),Z3900,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1482,Z2154,Z2824⟩,⟨⟨(R u1 Z809 1),Z3973,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1616,(R Z2325 u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1103 70),Z4077,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1836,(R u121 Z2519 121)⟩,⟨⟨Z440,Z3782,Z440,Z440⟩,⟨(R u27 Z1333 27),Z4154,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z1999 71),Z2729⟩,⟨⟨(R u6 Z642 6),Z3918,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1512,Z2201,Z2849⟩,⟨⟨Z863,Z3991,Z863,Z863⟩,(R u65 Z1681 65),(R u112 Z2358 112),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1153 71),Z4095,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,Z2570⟩,⟨⟨Z473,Z3833,Z473,Z473⟩,(R u28 Z1388 28),(R u112 Z2048 112),Z2767⟩,⟨⟨(R u7 Z688 7),Z3936,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1532,Z2258,Z2891⟩,⟨⟨(R u27 Z907 27),Z4009,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1722,Z2394,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3661,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1212 u84 84),Z4112,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u6 Z1918 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z566,Z3873,Z566,Z566⟩,Z1455,(R u121 Z2100 121),Z2792⟩,⟨⟨(R u71 Z732 71),Z3955,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1553 27),Z2289,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z1032,(R Z4027 u53 53),Z1032,Z1032⟩,Z1751,(R u112 Z2418 112),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3445,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1074 6),Z4050,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u65 Z399 65),Z3746,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1275,(R Z4135 u53 53),Z1275,Z1275⟩,(R u7 Z1968 7),Z2681⟩,⟨⟨Z613,Z3904,Z613,Z613⟩,Z1490,(R Z2166 u122 122),Z2835⟩,⟨⟨(R u65 Z826 65),Z3977,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1636 u92 92) u128 128),Z2329,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨(R u7 Z1118 7),Z4081,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1842,(R u121 Z2528 121)⟩,⟨⟨Z451,Z3789,Z451,Z451⟩,⟨(R u28 (R u27 Z1376 27) 28),(R Z4158 u53 53),(R u28 (R u27 Z1376 27) 28),(R u28 (R u27 Z1376 27) 28)⟩,(R u71 Z2004 71),Z2738⟩,⟨⟨(R u70 Z661 70),Z3922,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1517,Z2219,Z2855⟩,⟨⟨Z878,Z3995,Z878,Z878⟩,Z1687,Z2362,Z3211⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3627,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1163,Z4099,Z1163,Z1163⟩,Z1886,Z2583⟩,⟨⟨(R u27 Z484 27),Z3840,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u28 Z1392 28),Z2064,(R Z2776 u53 53)⟩,⟨⟨(R u7 Z703 7),Z3941,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1536,(R u112 Z2262 112),Z2898⟩,⟨⟨(R (R Z945 u84 84) u91 91),Z4013,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z1730,Z2399,Z3317⟩⟩,⟨⟨⟨Z315,Z3690,Z315,Z315⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4117,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1925 6),Z2625⟩,⟨⟨(R Z576 u92 92),Z3877,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1460,(R u121 Z2107 121),Z2797⟩,⟨⟨Z771,Z3959,Z771,Z771⟩,Z1569,(R Z2302 u61 61),(R u121 Z2942 121)⟩,⟨⟨Z1039,Z4031,Z1039,Z1039⟩,Z1763,Z2422,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1051 u69 69),(R Z4037 u84 84),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1777,(R u112 Z2462 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3710,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4122,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1944 70),Z2641⟩,⟨⟨Z584,Z3882,Z584,Z584⟩,Z1471,Z2126,Z2804⟩,⟨⟨(R u112 Z781 112),Z3966,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1582 u91 91),Z2309,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3491,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1091 70),Z4056,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2490 57)⟩,⟨⟨Z417,Z3757,Z417,Z417⟩,⟨Z1312,Z4147,Z1312,Z1312⟩,(R u7 Z1977 7),Z2694⟩,⟨⟨Z625,Z3911,Z625,Z625⟩,Z1499,Z2181,Z2840⟩,⟨⟨(R u65 Z835 65),(R Z3982 u84 84),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1647 1),Z2339,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3579,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1139 71),Z4087,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1849,Z2547⟩,⟨⟨Z460,Z3824,Z460,Z460⟩,⟨(R u28 (R u27 Z1381 27) 28),Z4163,(R u28 (R u27 Z1381 27) 28),(R u28 (R u27 Z1381 27) 28)⟩,(R Z2033 u48 48),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z673 70),(R Z3929 u53 53),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1523,Z2251,Z2862⟩,⟨⟨(R Z895 u84 84),Z4002,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1705,(R u112 Z2368 112),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3645,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1184,Z4104,Z1184,Z1184⟩,(R Z1900 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R Z521 u91 91),Z3860,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1431,(R u57 Z2076 57),Z2784⟩,⟨⟨(R u71 Z720 71),(R Z3946 u84 84),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1544,(R u112 Z2267 112),Z2908⟩,⟨⟨(R u28 Z953 28),Z4019,(R u28 Z953 28),(R u28 Z953 28)⟩,Z1742,(R u112 Z2410 112),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1056 u69 69),(R Z4042 u84 84),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1786,(R u112 Z2470 112)⟩,⟨⟨Z368,Z3718,Z368,Z368⟩,⟨(R u121 Z1249 121),(R Z4127 u53 53),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1950 70),Z2645⟩,⟨⟨Z596,Z3886,Z596,Z596⟩,(R Z1479 u125 125),(R (R Z2141 u44 44) u58 58),Z2814⟩,⟨⟨(R u1 Z798 1),(R Z3970 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1587,Z2317,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3521,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1099 70),Z4060,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,(R u57 Z2503 57)⟩,⟨⟨Z431,Z3776,Z431,Z431⟩,⟨(R Z1320 u122 122),Z4151,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1993 71),(R Z2698 u84 84)⟩,⟨⟨(R u6 Z635 6),Z3915,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1509,(R (R Z2194 u44 44) u59 59),Z2845⟩,⟨⟨Z854,Z3988,Z854,Z854⟩,(R u65 Z1673 65),(R Z2353 u48 48),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3596,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1148 71),Z4091,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z469,Z3828,Z469,Z469⟩,⟨(R u28 (R u27 Z1385 27) 28),Z4167,(R u28 (R u27 Z1385 27) 28),(R u28 (R u27 Z1385 27) 28)⟩,(R u112 Z2042 112),Z2764⟩,⟨⟨(R u70 Z679 70),Z3933,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1529,(R u112 Z2255 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z902,(R Z4006 u53 53),Z902,Z902⟩,Z1716,Z2374,Z3256⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3656,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1198,Z4109,Z1198,Z1198⟩,(R u6 Z1909 6),Z2610⟩,⟨⟨Z527,Z3864,Z527,Z527⟩,(R Z1452 u61 61),(R u121 Z2093 121),Z2788⟩,⟨⟨(R u71 Z727 71),Z3952,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,Z2276,(R u57 Z2926 57)⟩,⟨⟨Z1004,Z4023,Z1004,Z1004⟩,Z1746,(R u112 Z2414 112),Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3417,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1067 6),(R Z4046 u84 84),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1796,(R u112 Z2479 112)⟩,⟨⟨(R u1 Z379 1),Z3733,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u121 Z1261 121),Z4131,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1962 7),Z2676⟩,⟨⟨Z609,Z3901,Z609,Z609⟩,Z1485,Z2158,(R Z2829 u53 53)⟩,⟨⟨(R u1 Z811 1),Z3974,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1621,(R Z2326 u125 125),Z3086⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z4078,Z1105,Z1105⟩,Z1837,(R u121 Z2522 121)⟩,⟨⟨Z442,Z3784,Z442,Z442⟩,⟨(R u27 Z1334 27),Z4155,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u71 Z2000 71),Z2732⟩,⟨⟨(R u6 Z650 6),Z3919,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1513,Z2214,Z2850⟩,⟨⟨Z866,Z3992,Z866,Z866⟩,(R u65 Z1682 65),(R u112 Z2359 112),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3619,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1155 71),Z4096,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,Z2571⟩,⟨⟨Z474,Z3835,Z474,Z474⟩,(R u28 Z1389 28),(R u112 Z2051 112),Z2768⟩,⟨⟨(R u7 Z697 7),Z3937,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1533,Z2259,Z2892⟩,⟨⟨(R u27 Z913 27),Z4010,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1724,Z2395,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3663,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1214 u84 84),Z4113,(R Z1214 u84 84),(R Z1214 u84 84)⟩,(R u6 Z1920 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z568,Z3874,Z568,Z568⟩,Z1456,(R u121 Z2102 121),Z2793⟩,⟨⟨Z735,Z3956,Z735,Z735⟩,Z1562,(R Z2297 u61 61),(R u121 Z2936 121)⟩,⟨⟨Z1034,Z4028,Z1034,Z1034⟩,Z1752,Z2419,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3446,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1076 6),Z4051,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u65 Z402 65),Z3749,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u28 Z1280 28),Z4136,(R u28 Z1280 28),(R u28 Z1280 28)⟩,(R u7 Z1971 7),Z2684⟩,⟨⟨Z616,(R Z3905 u84 84),Z616,Z616⟩,Z1491,(R Z2167 u122 122),Z2836⟩,⟨⟨(R u65 Z828 65),Z3978,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1637 u128 128),Z2334,(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨⟨Z162,Z3572,Z162,Z162⟩,⟨(R u7 Z1124 7),Z4083,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1844,(R u121 Z2529 121)⟩,⟨⟨Z453,Z3791,Z453,Z453⟩,⟨(R u28 (R u27 Z1377 27) 28),(R Z4159 u53 53),(R u28 (R u27 Z1377 27) 28),(R u28 (R u27 Z1377 27) 28)⟩,Z2005,Z2742⟩,⟨⟨(R u70 Z664 70),Z3925,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1518,Z2220,Z2856⟩,⟨⟨Z880,Z3996,Z880,Z880⟩,Z1693,Z2363,Z3231⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3629,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1170,Z4100,Z1170,Z1170⟩,Z1889,Z2586⟩,⟨⟨(R u27 Z490 27),Z3841,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u28 Z1393 28),(R u57 Z2067 57),Z2780⟩,⟨⟨(R u7 Z704 7),Z3942,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1537,Z2263,Z2901⟩,⟨⟨(R Z947 u84 84),Z4014,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1731,Z2401,Z3318⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3691,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u57 Z1223 57),(R Z4118 u53 53),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1935 70),Z2626⟩,⟨⟨(R Z577 u92 92),Z3878,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1462,(R u121 Z2109 121),Z2800⟩,⟨⟨(R u112 Z772 112),Z3960,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1570,Z2303,(R u121 Z2943 121)⟩,⟨⟨Z1041,(R Z4032 u84 84),Z1041,Z1041⟩,Z1768,Z2424,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
