import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2457215 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16040960209) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 15435874321) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 136903762043081)) (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 139650460008506) (lf 128104447402121) (lf 128104447402121)) (lf 4765294659) (lf 69825498701911)) (node (node (lf 47832447049751) (lf 3244349) (lf 47832447049751) (lf 47832447049751)) (lf 4058562945784431853606) (lf 128107668906183) (lf 811043)) (node (node (lf 1286173) (lf 14630469637) (lf 1286173) (lf 1286173)) (lf 105015777091735) (lf 14027448519) (lf 61030211084331))) (node (node (node (lf 1597603) (lf 811059) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 119856968712216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091061) (lf 52232909905947)) (node (node (lf 1695903) (lf 3293453) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 123159932829786) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4899512387) (lf 123710025195679)) (node (node (lf 7896026205551489900678) (lf 3260747) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11879702697) (lf 12175256455500821782594) (lf 57181181870116)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 14027448525) (lf 1071986469458493610))) (node (node (node (lf 1122439) (lf 68726792364093) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 136350717116456) (lf 56628540203047) (lf 56628540203047)) (lf 12819325087) (lf 6510321755)) (node (node (lf 1812127763) (lf 3162395) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 138554169589866) (lf 1417261) (lf 1417261)) (lf 47834058006599) (lf 9371954918371161129118)) (node (node (lf 101715631349911) (lf 3309933) (lf 101715631349911) (lf 101715631349911)) (lf 92484965266054652776169490) (lf 5167996997) (lf 128108608413863)) (node (node (lf 10805829787) (lf 14630469639) (lf 10805829787) (lf 10805829787)) (lf 16711622837) (lf 6107586627) (lf 139104127639725))) (node (node (node (lf 237573) (lf 70377267904574) (lf 237573) (lf 237573)) (node (lf 8486322021408760414342) (lf 117659958689846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12819341489) (lf 123709890977997)) (node (node (lf 3557007381) (lf 3162411) (lf 3557007381) (lf 3557007381)) (lf 12685025453) (lf 127008023044291) (lf 123710025179345)) (node (node (lf 50031738707987) (lf 1089553) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 14832738501) (lf 8121032745)) (node (node (lf 10805829789) (lf 11274616849) (lf 10805829789) (lf 10805829789)) (lf 270248416591036442) (lf 51682885648406) (lf 16040943823)))) (node (node (node (node (lf 286739) (lf 16040730801) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 16643981329) (lf 11476967587) (lf 11476967587)) (lf 11658900734477227884572) (lf 123709622395033)) (node (node (lf 647175) (lf 3260675) (lf 647175) (lf 647175)) (node (lf 128105521225897) (lf 126457259802696) (lf 128105521225897) (lf 128105521225897)) (lf 5033746499) (lf 52232909938767)) (node (node (lf 87421443301523) (lf 3244351) (lf 87421443301523) (lf 87421443301523)) (lf 16040468655) (lf 128107668906181) (lf 7181459523)) (node (node (lf 6241361947) (lf 15435874309) (lf 6241361947) (lf 6241361947)) (lf 104465954168982) (lf 14966972619) (lf 61030076801099))) (node (node (node (lf 172037) (lf 2039989) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 136349643374616) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 414381199000682522)) (node (node (lf 139273) (lf 3244303) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 138553095848026) (lf 129204361732267) (lf 129204361732267)) (lf 5167980613) (lf 140202833862863)) (node (node (lf 18143619768329) (lf 3244369) (lf 18143619768329) (lf 18143619768329)) (lf 11879686313) (lf 120410416455883) (lf 57731273482279)) (node (node (lf 14832607389) (lf 11274616839) (lf 14832607389) (lf 14832607389)) (lf 11511308765289750265880) (lf 123709085556937) (lf 8389501035))) (node (node (node (lf 1122313) (lf 68726725247036) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 102266661453876) (lf 96218610196643) (lf 96218610196643)) (lf 17114325175) (lf 8389369947)) (node (node (lf 10134659219) (lf 3178785) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 139654889193596) (lf 7315234859) (lf 7315234859)) (lf 56630687948871) (lf 53332690051153)) (node (node (lf 88520954912905) (lf 3285391) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834773) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 10671579287) (lf 15435874311) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 5570600981) (lf 1957999))) (node (node (node (lf 630829) (lf 140203773386943) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 128655075131446) (lf 31338833174565) (lf 31338833174565)) (lf 12819243169) (lf 139103053766813)) (node (node (lf 99516339658901) (lf 3178801) (lf 99516339658901) (lf 99516339658901)) (lf 15906349229) (lf 8486466157489704943750) (lf 123709890961569)) (node (node (lf 102815008792731) (lf 11274616837) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 1695823) (lf 15638257865)) (node (node (lf 15100813471) (lf 12214255633) (lf 15100813471) (lf 15100813471)) (lf 103916399583387) (lf 122610110881943) (lf 16040911023)))) (node (node (node (node (lf 1204357) (lf 15638077617) (lf 1204357) (lf 1204357)) (node (lf 24741763391523) (lf 17046683665) (lf 24741763391523) (lf 24741763391523)) (lf 12685107357) (lf 1008925627905540248)) (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 139651399532616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 69825364451359)) (node (node (lf 118208171548823) (lf 3162439) (lf 118208171548823) (lf 118208171548823)) (lf 12819226791) (lf 8560226109437932765320) (lf 7315677221)) (node (node (lf 4093878293) (lf 16643981317) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 16040845519) (lf 495455339819909162))) (node (node (node (lf 1220741) (lf 70926621024313) (lf 1220741) (lf 1220741)) (node (lf 810742502202318980) (lf 100066832859176) (lf 810742502202318980) (lf 810742502202318980)) (lf 69823216705583) (lf 121510733373595)) (node (node (lf 1187977) (lf 3178773) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 136354475212896) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 122610245099679)) (node (node (lf 252215324504653832) (lf 3342685) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959857203) (lf 129207314784459) (lf 61029808136231)) (node (node (lf 4228128799) (lf 12214255623) (lf 4228128799) (lf 4228128799)) (lf 12416639145) (lf 8265082710607389065360) (lf 68726792478765))) (node (node (node (lf 79791760605864921497911300) (lf 16980353213) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 123157382692916) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 6510321741)) (node (node (lf 1220629) (lf 3293473) (lf 1220629) (lf 1220629)) (lf 4094009381) (lf 113812943986883) (lf 436900847076114464)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339638464533) (lf 7315628109) (lf 1908841)) (node (node (lf 14966579351) (lf 16643981319) (lf 14966579351) (lf 14966579351)) (lf 34638710399019) (lf 5503483924) (lf 69826438324303))) (node (node (node (lf 1679505) (lf 140203706269886) (lf 1679505) (lf 1679505)) (node (lf 3837174995301750325284) (lf 109963645616186) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 12416589985) (lf 1135028616763637916)) (node (node (lf 1237015) (lf 3162419) (lf 1237015) (lf 1237015)) (lf 4228259887) (lf 468418346611163204) (lf 8302034753247350751392)) (node (node (lf 120409073885339) (lf 12214255621) (lf 120409073885339) (lf 120409073885339)) (lf 30239992635415) (lf 7449747535) (lf 128108608430249)) (node (node (lf 8264866511433774596240) (lf 13422362641) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844155546) (lf 999917878962077846) (lf 131407411994831)))) (node (node (node (node (lf 1335431) (lf 130857723101360) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 100065759117336) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 1794139)) (node (node (lf 1302663) (lf 3178765) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 128657222615126) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 105785658228184424664121374)) (node (node (lf 118209782145171) (lf 3342663) (lf 118209782145171) (lf 118209782145171)) (lf 1450033) (lf 1663051) (lf 7046996005)) (node (node (lf 10537361557) (lf 17046683653) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 53331750395977) (lf 130307900137643))) (node (node (node (lf 73735) (lf 136904768684216) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 119858042454056) (lf 30239724216359) (lf 30239724216359)) (lf 11732412989545260630046) (lf 122060556427418)) (node (node (lf 1204243) (lf 3162391) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 136354877866086) (lf 837765199746654370) (lf 837765199746654370)) (lf 112163609419908) (lf 140202699579551)) (node (node (lf 84122774184073) (lf 3342687) (lf 84122774184073) (lf 84122774184073)) (lf 3691405347) (lf 129207314768067) (lf 495453140528185382)) (node (node (lf 6375596059) (lf 13422362631) (lf 6375596059) (lf 6375596059)) (lf 136901614297257) (lf 679955) (lf 16980484331))) (node (node (node (lf 7379454313395251101828) (lf 70927023726655) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875298467) (lf 138550545711156) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 68725987057693)) (node (node (lf 3556941843) (lf 3309861) (lf 3556941843) (lf 3556941843)) (lf 11611234469) (lf 127007486189767) (lf 576514084792041504)) (node (node (lf 1269787) (lf 1089543) (lf 1269787) (lf 1269787)) (lf 252230719546621972) (lf 15906480331) (lf 66527500755017)) (node (node (lf 53328528793625) (lf 17046683655) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115739) (lf 52232641470535) (lf 13503516619794991923246))) (node (node (node (lf 1417373) (lf 70927023841377) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750308872) (lf 126456320278586) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 104466222547104) (lf 53332690034767)) (node (node (lf 47830836387863) (lf 3211577) (lf 47830836387863) (lf 47830836387863)) (lf 7449468971) (lf 128106595147973) (lf 1013430876934635680)) (node (node (lf 120409073868947) (lf 13422362629) (lf 120409073868947) (lf 120409073868947)) (lf 252231819058266134) (lf 6375989319) (lf 136904835670185)) (node (node (lf 3422855203) (lf 14630469649) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 122060220711062) (lf 140203773452495))))) (node (node (node (node (node (lf 155655) (lf 16040960177) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 15436226662) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 119311441666201)) (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 128104984289445) (lf 117661166649416) (lf 128104984289445) (lf 128104984289445)) (lf 5033730115) (lf 53332690001951)) (node (node (lf 84022336846697872777953286) (lf 3277117) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702699) (lf 128106595147913) (lf 7181492323)) (node (node (lf 2214830107) (lf 14630821978) (lf 2214830107) (lf 2214830107)) (lf 101717107859607) (lf 14966989007) (lf 59930565173323))) (node (node (node (lf 873787397950718084) (lf 679987) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 123155503644696) (lf 95119098552483) (lf 95119098552483)) (lf 16980091053) (lf 423388948615282762)) (node (node (lf 1695919) (lf 3326221) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 126458467762266) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5167947843) (lf 123710025162959)) (node (node (lf 7896026205551422750854) (lf 3342667) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11879702697) (lf 12175328513094859710530) (lf 59380205125668)) (node (node (lf 14832378013) (lf 1187975) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 123709085573321) (lf 129758144315562))) (node (node (node (lf 1237127) (lf 70377133670492) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 138549740404776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 17114325179) (lf 68725987057755)) (node (node (lf 3422740499) (lf 3195163) (lf 3422740499) (lf 3422740499)) (node (lf 3288703019) (lf 139653681234026) (lf 3288703019) (lf 3288703019)) (lf 56630151028807) (lf 9371954918370892693662)) (node (node (lf 119307817394327) (lf 3342701) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 6241755211) (lf 131407143297191)) (node (node (lf 10805829783) (lf 14630838362) (lf 10805829783) (lf 10805829783)) (lf 12416524441) (lf 6107586579) (lf 16980484301))) (node (node (node (lf 368645) (lf 70377267773502) (lf 368645) (lf 368645)) (node (lf 8486322024707362447494) (lf 119858981978166) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12819341473) (lf 139103322218715)) (node (node (lf 83417800140907063963435012) (lf 3195179) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 15906250925) (lf 127008023109831) (lf 123710025179297)) (node (node (lf 10404224882845128286226) (lf 1187973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685058197) (lf 15906480325) (lf 7047028777)) (node (node (lf 123705863954589) (lf 11275477032) (lf 123705863954589) (lf 123705863954589)) (lf 279255615845777434) (lf 47834259308566) (lf 16040943791)))) (node (node (node (node (lf 548883) (lf 15906709713) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 16644186232) (lf 11476983971) (lf 11476983971)) (lf 11658900734476825231388) (lf 136904298930329)) (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 128656283091016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 69825364451415)) (node (node (lf 100615582834835) (lf 3277119) (lf 100615582834835) (lf 100615582834835)) (lf 11745452199) (lf 128107668971721) (lf 7181459491)) (node (node (lf 2214830101) (lf 15436128358) (lf 2214830101) (lf 2214830101)) (lf 101167352037526) (lf 16040714443) (lf 61030076801067))) (node (node (node (lf 303109) (lf 2072757) (lf 303109) (lf 303109)) (node (lf 774711505958748292) (lf 138548666662936) (lf 774711505958748292) (lf 774711505958748292)) (lf 34638576148527) (lf 423388398255423514)) (node (node (lf 270353) (lf 3260687) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 139652607492186) (lf 102815948431523) (lf 102815948431523)) (lf 5167980613) (lf 140202833862815)) (node (node (lf 31338296188951) (lf 3342673) (lf 31338296188951) (lf 31338296188951)) (lf 1450157) (lf 129206509478091) (lf 61029942616103)) (node (node (lf 1302559) (lf 11275395112) (lf 1302559) (lf 1302559)) (lf 12416639157) (lf 14027432137) (lf 7315742797))) (node (node (node (lf 40134926082057) (lf 576529479028670524) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 109963242962996) (lf 100616656707747) (lf 100616656707747)) (lf 17114325167) (lf 6241869853)) (node (node (lf 10403094675) (lf 3211553) (lf 10403094675) (lf 10403094675)) (lf 3288703013) (lf 98530627489893313900199942) (lf 53332690051105)) (node (node (lf 119309428007061) (lf 3309935) (lf 119309428007061) (lf 119309428007061)) (lf 29140480991253) (lf 7315529805) (lf 127558852591782)) (node (node (lf 12819095707) (lf 15436144742) (lf 12819095707) (lf 12819095707)) (lf 9150418326558640242840) (lf 6241689621) (lf 69826438324327))) (node (node (node (lf 9887797121271134814212) (lf 17114710238) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 136351656640566) (lf 22542605918217) (lf 22542605918217)) (lf 12685090993) (lf 139103322218701)) (node (node (lf 702645114753925252) (lf 3211569) (lf 702645114753925252) (lf 702645114753925252)) (lf 8707709976289488486564) (lf 1646665) (lf 123709890896033)) (node (node (lf 120407194837147) (lf 11275378728) (lf 120407194837147) (lf 120407194837147)) (lf 34638441930775) (lf 5436465227) (lf 15638257833)) (node (node (lf 10805813401) (lf 12215001142) (lf 10805813401) (lf 10805813401)) (lf 105015911211163) (lf 119311441649815) (lf 17114718415)))) (node (node (node (node (lf 1335429) (lf 130857723298000) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 17046839422) (lf 29139809902627) (lf 29139809902627)) (lf 16980091067) (lf 1117015867454570648)) (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 119861129461846) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 3615931174303144902723) (lf 69825364418639)) (node (node (lf 118209782161559) (lf 3211591) (lf 118209782161559) (lf 118209782161559)) (lf 16040452263) (lf 8560262138234951729288) (lf 6644342821)) (node (node (lf 6241361941) (lf 16644087928) (lf 6241361941) (lf 6241361941)) (lf 31339772813353) (lf 8781650092566125297862) (lf 486447590205374506))) (node (node (node (lf 1351813) (lf 16712016089) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 122610245001371)) (node (node (lf 1319057) (lf 3195157) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 138553498501216) (lf 129204361715875) (lf 129204361715875)) (lf 918844288368394372) (lf 140202699612367)) (node (node (lf 252219172996694024) (lf 3162463) (lf 252219172996694024) (lf 252219172996694024)) (lf 3557187619) (lf 120410416439491) (lf 495453140528414790)) (node (node (lf 6375612447) (lf 12214919222) (lf 6375612447) (lf 6375612447)) (lf 12416639129) (lf 712787) (lf 8389501005))) (node (node (node (lf 110512261243017) (lf 139104060407996) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 126455917625396) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866551) (lf 8389402717)) (node (node (lf 29138736029715) (lf 3178789) (lf 29138736029715) (lf 29138736029715)) (lf 7315234853) (lf 118210990497987) (lf 576514084926357536)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661720085) (lf 14027432139) (lf 8121032807)) (node (node (lf 14966841503) (lf 16644104312) (lf 14966841503) (lf 14966841503)) (lf 34638710399003) (lf 50583038361620) (lf 69826438324271))) (node (node (node (lf 1286277) (lf 140203706269886) (lf 1286277) (lf 1286277)) (node (lf 3837138962656239321096) (lf 117660227125306) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 855787295642878112) (lf 1135030266232406172)) (node (node (lf 30238247673875) (lf 3195187) (lf 30238247673875) (lf 30238247673875)) (lf 7449485359) (lf 468414498119122952) (lf 1013431976714764448)) (node (node (lf 102815008776339) (lf 12214902838) (lf 102815008776339) (lf 102815008776339)) (lf 34638307581975) (lf 5302214727) (lf 16712016073)) (node (node (lf 1335331) (lf 13422960712) (lf 1335331) (lf 1335331)) (lf 103366643761306) (lf 122060287959190) (lf 131407411994799)))) (node (node (node (node (lf 1597575) (lf 130857454665904) (lf 1597575) (lf 1597575)) (node (lf 3020234789) (lf 102264782405656) (lf 3020234789) (lf 3020234789)) (lf 139100906021021) (lf 52233044189259)) (node (node (lf 1433735) (lf 3195149) (lf 1433735) (lf 1433735)) (node (lf 58827026554915) (lf 136353804124246) (lf 58827026554915) (lf 58827026554915)) (lf 111063963566275) (lf 123710025195735)) (node (node (lf 118209782210711) (lf 3162443) (lf 118209782210711) (lf 118209782210711)) (lf 1369121227842879504) (lf 58829979623499) (lf 7315431461)) (node (node (lf 12684861595) (lf 17046741118) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 12396576851988690042896) (lf 131407411765419))) (node (node (node (lf 188423) (lf 2072701) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 123156577386536) (lf 56628003282983) (lf 56628003282983)) (lf 11732696719070832476190) (lf 120960977551514)) (node (node (lf 1543675923) (lf 3211543) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 138553901154406) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630279) (lf 9371954918371161194702)) (node (node (lf 101715094462613) (lf 3178861) (lf 101715094462613) (lf 101715094462613)) (lf 3691405331) (lf 981897982156300482) (lf 495452590436827174)) (node (node (lf 4228112407) (lf 13422878792) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 6107619411) (lf 15906726093))) (node (node (node (lf 237585) (lf 70927023595583) (lf 237585) (lf 237585)) (node (lf 127005875364007) (lf 139650057355316) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 8389369933)) (node (node (lf 29139004497941) (lf 3211559) (lf 29139004497941) (lf 29139004497941)) (lf 12684992683) (lf 127008023060679) (lf 123710025212121)) (node (node (lf 32437539397651) (lf 1106053) (lf 32437539397651) (lf 32437539397651)) (lf 270245118056103956) (lf 14027432133) (lf 66527500754985)) (node (node (lf 53328528777241) (lf 17046757502) (lf 53328528777241) (lf 53328528777241)) (lf 34638576050203) (lf 47834326425623) (lf 13503584176538449985582))) (node (node (node (lf 1679517) (lf 70927023808609) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 128655343566906) (lf 97318121824421) (lf 97318121824421)) (lf 104465954111648) (lf 69825498701915)) (node (node (lf 47832447000599) (lf 3277113) (lf 47832447000599) (lf 47832447000599)) (lf 4228243495) (lf 119311039013063) (lf 843875)) (node (node (lf 837756402579759250) (lf 13422862408) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913847318) (lf 7449731143) (lf 1117020816129196200)) (node (node (lf 6644080675) (lf 14630920282) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 123709622509769) (lf 140203773452463))))) (node (node (node (node (node (lf 286727) (lf 16040927441) (lf 286727) (lf 286727)) (node (lf 3615787041520735256611) (lf 15704342545) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570810909) (lf 136903762043033)) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 119860189937736) (lf 128105521160357) (lf 128105521160357)) (lf 5570601027) (lf 69825498701903)) (node (node (lf 84023517438318590189256710) (lf 3309885) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702695) (lf 119311039013061) (lf 6913024067)) (node (node (lf 1946378261) (lf 15033171973) (lf 1946378261) (lf 1946378261)) (lf 105015642742935) (lf 16040730831) (lf 59930565173291))) (node (node (node (lf 1089541) (lf 6577340466) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 126454038577176) (lf 99517145063587) (lf 99517145063587)) (lf 16980091037) (lf 423388948615282714)) (node (node (lf 927837191354318982) (lf 3162383) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 128657491050586) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5167947843) (lf 140202833862871)) (node (node (lf 1253401) (lf 3178833) (lf 1253401) (lf 1253401)) (lf 1450159) (lf 12175328519692063703115) (lf 59380607778852)) (node (node (lf 12684861589) (lf 10200743943) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 14027448521) (lf 130857655943338))) (node (node (node (lf 1368199) (lf 70377133670460) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 139649252048936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819292335) (lf 53332555816989)) (node (node (lf 5570224147) (lf 3244315) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 138555109113976) (lf 3020251173) (lf 3020251173)) (lf 56630687899719) (lf 9371950412022486253726)) (node (node (lf 119307280507017) (lf 3162479) (lf 119307280507017) (lf 119307280507017)) (lf 31339638579221) (lf 7315497035) (lf 130857454854342)) (node (node (lf 12819112095) (lf 15033171975) (lf 12819112095) (lf 12819112095)) (lf 16711622825) (lf 6241804357) (lf 16980484269))) (node (node (node (lf 368669) (lf 576530578674532414) (lf 368669) (lf 368669)) (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819308721) (lf 123709890977949)) (node (node (lf 99516071190675) (lf 3244331) (lf 99516071190675) (lf 99516071190675)) (lf 12684992677) (lf 7896134315035445444742) (lf 123710025113761)) (node (node (lf 10404368998033204142098) (lf 10200743941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148056213) (lf 15906611405) (lf 66527500509225)) (node (node (lf 10805829785) (lf 12080021521) (lf 10805829785) (lf 10805829785)) (lf 105016045559979) (lf 51682885550102) (lf 17114718439)))) (node (node (node (node (lf 548899) (lf 15906709681) (lf 548899) (lf 548899)) (node (lf 93469629776035) (lf 16912449553) (lf 93469629776035) (lf 93469629776035)) (lf 12685107381) (lf 136903761928345)) (node (node (lf 647199) (lf 3293443) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 136352864600136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 52232909938719)) (node (node (lf 118207768879251) (lf 3309887) (lf 118207768879251) (lf 118207768879251)) (lf 12819226795) (lf 8560262142083443769540) (lf 7315726435)) (node (node (lf 4093911069) (lf 15704342533) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 14966972615) (lf 495455339820105802))) (node (node (node (lf 565253) (lf 16913465524) (lf 565253) (lf 565253)) (node (lf 810740302977712260) (lf 139648178307096) (lf 810740302977712260) (lf 810740302977712260)) (lf 34638576148511) (lf 122610379350219)) (node (node (lf 401425) (lf 3293455) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 126458870415456) (lf 129204227498147) (lf 129204227498147)) (lf 598085) (lf 122610245099727)) (node (node (lf 18143619751945) (lf 3195229) (lf 18143619751945) (lf 18143619751945)) (lf 1450153) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 2214846491) (lf 12080021511) (lf 2214846491) (lf 2214846491)) (lf 101717107974313) (lf 15101206733) (lf 7315742765))) (node (node (node (lf 79790579942186610048679940) (lf 16980484317) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 117659824472116) (lf 127004935774371) (lf 127004935774371)) (lf 17114325151) (lf 68725718605901)) (node (node (lf 10403111059) (lf 3244321) (lf 10403111059) (lf 10403111059)) (lf 4094042157) (lf 98531217785703672605851654) (lf 70925010313297)) (node (node (lf 6789122479188201341064) (lf 3342703) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286629) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 14966579355) (lf 15704342535) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 6174687300) (lf 61030076833871))) (node (node (node (lf 1286289) (lf 17114710206) (lf 1286289) (lf 1286289)) (node (lf 31338833158153) (lf 138550679928886) (lf 31338833158153) (lf 31338833158153)) (lf 12685090977) (lf 139103322218653)) (node (node (lf 810733704834072708) (lf 3260721) (lf 810733704834072708) (lf 810733704834072708)) (lf 1433647) (lf 44535120453641) (lf 123709622460577)) (node (node (lf 102814874558611) (lf 12080021509) (lf 102814874558611) (lf 102814874558611)) (lf 34638307680295) (lf 5436465223) (lf 136904835915977)) (node (node (lf 15100813469) (lf 12482723857) (lf 15100813469) (lf 15100813469)) (lf 104466222637226) (lf 122609976533143) (lf 17114718383)))) (node (node (node (node (lf 1597573) (lf 130857723297968) (lf 1597573) (lf 1597573)) (node (lf 2751766563) (lf 92369177608216) (lf 2751766563) (lf 2751766563)) (lf 103916399665325) (lf 1117012018962432152)) (node (node (lf 1433745) (lf 3211529) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 123159664394326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 100615985488019) (lf 3227975) (lf 100615985488019) (lf 100615985488019)) (lf 16040583343) (lf 8560262142083443769480) (lf 7315726405)) (node (node (lf 6241624093) (lf 16912449541) (lf 6241624093) (lf 6241624093)) (lf 31339772813337) (lf 1712209) (lf 495454789460115498))) (node (node (node (lf 1613957) (lf 16712016057) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 109962437656616) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672815) (lf 122060556427466)) (node (node (lf 1450129) (lf 3227925) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 139653010145376) (lf 129205167055019) (lf 129205167055019)) (lf 109964384813188) (lf 140202699612319)) (node (node (lf 252219172996677640) (lf 3277151) (lf 252219172996677640) (lf 252219172996677640)) (lf 3557187603) (lf 129206509461699) (lf 495453140528414758)) (node (node (lf 2080595991) (lf 12482723847) (lf 2080595991) (lf 2080595991)) (lf 16711622839) (lf 745555) (lf 8389500973))) (node (node (node (lf 6198790635083801870468) (lf 2089087) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 128654940913716) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 6510321693)) (node (node (lf 1677893651) (lf 3195173) (lf 1677893651) (lf 1677893651)) (lf 7315365933) (lf 127007083520195) (lf 4722803383716721328160)) (node (node (lf 7969822190145161576584) (lf 57349) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524986916) (lf 13758980293) (lf 7047274569)) (node (node (lf 8191210140627843104918) (lf 16912449543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487963) (lf 6174572564) (lf 69826438291535))) (node (node (node (lf 1417349) (lf 140203706269886) (lf 1417349) (lf 1417349)) (node (lf 3837174991453258285064) (lf 119859250413626) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 104466222612656) (lf 1826911)) (node (node (lf 47830433718291) (lf 3309875) (lf 47830433718291) (lf 47830433718291)) (lf 3154468903) (lf 468418346611163144) (lf 1013431976714698912)) (node (node (lf 120407194820755) (lf 12482723845) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913945638) (lf 6375989323) (lf 16712016041)) (node (node (lf 2617548835) (lf 14362001425) (lf 2617548835) (lf 2617548835)) (lf 104466155389082) (lf 118761685827734) (lf 140203773485263)))) (node (node (node (node (lf 1335443) (lf 129757943038128) (lf 1335443) (lf 1335443)) (node (lf 3557105701) (lf 109961363914776) (lf 3557105701) (lf 3557105701)) (lf 12685058221) (lf 52233044189211)) (node (node (lf 1695879) (lf 3244301) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 138552827412566) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 123710025195727)) (node (node (lf 6715326495144419672198) (lf 3195211) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11879702701) (lf 58829979639883) (lf 59380608024644)) (node (node (lf 14832345243) (lf 139271) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 12396644407632502292496) (lf 130857723322570))) (node (node (node (lf 319495) (lf 70926889492573) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 126455112319016) (lf 56628540153895) (lf 56628540153895)) (lf 12819325111) (lf 122060489179290)) (node (node (lf 1812111379) (lf 3227927) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 139653412798566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47833655337027) (lf 8265145767599913156766)) (node (node (lf 119307280507029) (lf 3195245) (lf 119307280507029) (lf 119307280507029)) (lf 3959840803) (lf 1053955576194228418) (lf 131407277777095)) (node (node (lf 6375596055) (lf 14362001415) (lf 6375596055) (lf 6375596055)) (lf 12416622761) (lf 5839151171) (lf 15906726061))) (node (node (node (lf 368657) (lf 69826438225983) (lf 368657) (lf 368657)) (node (lf 6715398561535624495238) (lf 102266795671606) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371806279240076607646) (lf 8389369885)) (node (node (lf 1946361877) (lf 3227943) (lf 1946361877) (lf 1946361877)) (lf 15906218155) (lf 118211393151171) (lf 123710025212113)) (node (node (lf 50031738724379) (lf 139269) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524872212) (lf 14832771277) (lf 57731273269289)) (node (node (lf 10625473221738958618640) (lf 10200743953) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 279256166205636650) (lf 52232641372183) (lf 16040943847))) (node (node (node (lf 1679533) (lf 70926889590881) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 136351925076026) (lf 92919941079177) (lf 92919941079177)) (lf 103366442483872) (lf 53332690034719)) (node (node (lf 30238650327059) (lf 3309881) (lf 30238650327059) (lf 30238650327059)) (lf 7449468967) (lf 128107132035271) (lf 876643)) (node (node (lf 981871590655615122) (lf 14362001413) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253416822489110) (lf 7449862223) (lf 1925227)) (node (node (lf 2886000675) (lf 15033171985) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 136904298930391) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 548871) (lf 16040927409) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 15704662122) (lf 11208532131) (lf 11208532131)) (lf 11658617006051033448476) (lf 136904298930377)) (node (node (lf 253959) (lf 3227907) (lf 253959) (lf 253959)) (node (lf 101716705222793) (lf 123158724870216) (lf 101716705222793) (lf 101716705222793)) (lf 6644342851) (lf 69825498701855)) (node (node (lf 84023517546408279781031942) (lf 3162431) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819243183) (lf 128107132035269) (lf 6913024035)) (node (node (lf 4093878299) (lf 15033475168) (lf 4093878299) (lf 4093878299)) (lf 104465954168998) (lf 13893198023) (lf 59930564976683))) (node (node (node (lf 73733) (lf 2072825) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 128653061865496) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 423388948615217178)) (node (node (lf 1187857) (lf 3211535) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 136354072559706) (lf 102816082665643) (lf 102816082665643)) (lf 565315) (lf 123710025162911)) (node (node (lf 18143619768341) (lf 3211601) (lf 18143619768341) (lf 18143619768341)) (lf 11879686313) (lf 113813212455107) (lf 1892455)) (node (node (lf 14832345237) (lf 10201653272) (lf 14832345237) (lf 14832345237)) (lf 11511025036863824265240) (lf 15101206735) (lf 1941613))) (node (node (node (lf 1630343) (lf 70377133539388) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 100067638165556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819292319) (lf 6241869901)) (node (node (lf 5570256915) (lf 3277083) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 139654620758136) (lf 4094009387) (lf 4094009387)) (lf 56630687883331) (lf 1843297)) (node (node (lf 119309428007063) (lf 3211631) (lf 119309428007063) (lf 119309428007063)) (lf 33538661834789) (lf 5436448837) (lf 130857454854310)) (node (node (lf 14966595743) (lf 15033491552) (lf 14966595743) (lf 14966595743)) (lf 16711622809) (lf 6241804309) (lf 1135037413930401964))) (node (node (node (lf 630813) (lf 69826371108926) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 126456051843126) (lf 1384489) (lf 1384489)) (lf 12819308705) (lf 139103053766861)) (node (node (lf 99516339626131) (lf 3309867) (lf 99516339626131) (lf 99516339626131)) (lf 15906218149) (lf 8486430125394151096454) (lf 123709890961617)) (node (node (lf 87421711769747) (lf 10201636888) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 8707854109071898132676) (lf 16712016103)) (node (node (lf 123705863954585) (lf 12080783412) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559963) (lf 122610110881991) (lf 16040911055)))) (node (node (node (node (lf 9518817198302440767492) (lf 15906513073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 16912621692) (lf 1351717) (lf 1351717)) (lf 12685107373) (lf 1117015867454570696)) (node (node (lf 647215) (lf 3326211) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 138551887888456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570650179) (lf 69825364451407)) (node (node (lf 100615985504407) (lf 3350935) (lf 100615985504407) (lf 100615985504407)) (lf 16040452267) (lf 7969930299079227113608) (lf 7315677253)) (node (node (lf 6241394717) (lf 15704563818) (lf 6241394717) (lf 6241394717)) (lf 104465886920854) (lf 16040714439) (lf 495455339820105770))) (node (node (node (lf 1122437) (lf 2039929) (lf 1122437) (lf 1122437)) (node (lf 810742502000967812) (lf 98967321215016) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216705591) (lf 122610379350171)) (node (node (lf 663569) (lf 3326223) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 128657893703776) (lf 129205167038635) (lf 129205167038635)) (lf 630853) (lf 140202699612375)) (node (node (lf 252219172996694036) (lf 3277149) (lf 252219172996694036) (lf 252219172996694036)) (lf 3691421747) (lf 129206375243971) (lf 61029808365607)) (node (node (lf 2214846487) (lf 12080701492) (lf 2214846487) (lf 2214846487)) (lf 101717107974297) (lf 15101206729) (lf 68726792478797))) (node (node (node (lf 79791760533807327459983364) (lf 16980484285) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 119858847760436) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 68725718605853)) (node (node (lf 84672462880915) (lf 3277089) (lf 84672462880915) (lf 84672462880915)) (lf 7315267629) (lf 98531217821735768159698950) (lf 576514084926357584)) (node (node (lf 7969714099905612644488) (lf 3252619) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286613) (lf 7315497029) (lf 130857387475110)) (node (node (lf 12819095703) (lf 15704580202) (lf 12819095703) (lf 12819095703)) (lf 34638710399027) (lf 6174687252) (lf 61030076833839))) (node (node (node (lf 1417361) (lf 17114579134) (lf 1417361) (lf 1417361)) (node (lf 2066251531580122365960) (lf 139650191573046) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 12685025441) (lf 1008927827197264028)) (node (node (lf 810733705035423876) (lf 3309873) (lf 810733705035423876) (lf 810733705035423876)) (lf 3288719399) (lf 44535120437257) (lf 1013431976714764496)) (node (node (lf 120407060603027) (lf 12080685108) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680279) (lf 6376005711) (lf 136904835915945)) (node (node (lf 15100813465) (lf 12483436602) (lf 15100813465) (lf 15100813465)) (lf 104466222637210) (lf 122060287959238) (lf 140203773485287)))) (node (node (node (node (lf 1204359) (lf 1071986469257216176) (lf 1204359) (lf 1204359)) (node (lf 3557072931) (lf 98966247473176) (lf 3557072931) (lf 3557072931)) (lf 103916399665309) (lf 1117015867454455960)) (node (node (lf 1695889) (lf 3227913) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 126458199326806) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 105784551419033653416149022)) (node (node (lf 118208171532435) (lf 3260743) (lf 118208171532435) (lf 118208171532435)) (lf 8781505959783715651750) (lf 8560262142083443753096) (lf 7315726373)) (node (node (lf 10805813403) (lf 16912523388) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 53331750412361) (lf 131407546245323))) (node (node (node (lf 1105927) (lf 16711884985) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 117659019165736) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672799) (lf 999920078253801626)) (node (node (lf 1712273) (lf 3277077) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 128658296356966) (lf 129205167022243) (lf 129205167022243)) (lf 112163408068740) (lf 140202699579599)) (node (node (lf 88520954929301) (lf 3318163) (lf 88520954929301) (lf 88520954929301)) (lf 3959873587) (lf 129207314800843) (lf 468430992672604198)) (node (node (lf 4228112411) (lf 12483354682) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 680003) (lf 13429788191944845393964))) (node (node (node (lf 7379382255801213173892) (lf 70927023726687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 136351522422836) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 68725987057741)) (node (node (lf 1946329107) (lf 3227941) (lf 1946329107) (lf 1946329107)) (lf 11879686315) (lf 118211393167559) (lf 576514084926259232)) (node (node (lf 7969822190145161560200) (lf 1105925) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524986900) (lf 14832738507) (lf 7047274537)) (node (node (lf 1318945) (lf 16912539772) (lf 1318945) (lf 1318945)) (lf 34638576115755) (lf 1761367) (lf 69826438291503))) (node (node (node (lf 1679493) (lf 70927023841401) (lf 1679493) (lf 1679493)) (node (lf 3837174995301750325256) (lf 123157785346106) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 104466222612640) (lf 53332690034775)) (node (node (lf 30238650343447) (lf 3178809) (lf 30238650343447) (lf 30238650343447)) (lf 4228243499) (lf 468418346611146760) (lf 1013431976446263456)) (node (node (lf 120409073901723) (lf 12483338298) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945622) (lf 7449731147) (lf 15638012073)) (node (node (lf 2885984291) (lf 14362484822) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 999917878962077846) (lf 140203773485231)))) (node (node (node (node (lf 1597587) (lf 811091) (lf 1597587) (lf 1597587)) (node (lf 3557138469) (lf 117657945423896) (lf 3557138469) (lf 3557138469)) (lf 12685058205) (lf 51133398278171)) (node (node (lf 1433759) (lf 3260685) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 139652339056726) (lf 58827831861283) (lf 58827831861283)) (lf 4899512387) (lf 140202833862875)) (node (node (lf 7895918115861830975622) (lf 3244363) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11879702701) (lf 58829979607107) (lf 59380608024612)) (node (node (lf 10805813397) (lf 1187847) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 114912858317001) (lf 130857723322538))) (node (node (node (lf 581639) (lf 70926889492541) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 128654135607336) (lf 56628540137507) (lf 56628540137507)) (lf 12819325103) (lf 1810525)) (node (node (lf 3422724115) (lf 3277079) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 136355146301546) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56629748359235) (lf 9371954918371161194654)) (node (node (lf 88520954929289) (lf 3244397) (lf 88520954929289) (lf 88520954929289)) (lf 3959840787) (lf 1679437) (lf 131407277777063)) (node (node (lf 6375858207) (lf 14362402902) (lf 6375858207) (lf 6375858207)) (lf 12416622745) (lf 5839151123) (lf 139104127639757))) (node (node (node (lf 630801) (lf 70377267904606) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 109963377180726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819341497) (lf 105181121531399715726917660)) (node (node (lf 3556974613) (lf 3309863) (lf 3556974613) (lf 3556974613)) (lf 11879686309) (lf 127007486173379) (lf 123710025212065)) (node (node (lf 50031738740763) (lf 1187845) (lf 50031738740763) (lf 50031738740763)) (lf 12416622757) (lf 15906513101) (lf 8121032777)) (node (node (lf 10625756950164884652048) (lf 10201735192) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 279256166205636634) (lf 51682885648454) (lf 17114718443))) (node (node (node (lf 918828892453732484) (lf 3162371) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 138550948364346) (lf 128104984289447) (lf 128104984289447)) (lf 1597507) (lf 53332690001999)) (node (node (lf 47832446984211) (lf 3178813) (lf 47832446984211) (lf 47832446984211)) (lf 7449600047) (lf 114912455614601) (lf 811075)) (node (node (lf 981886983952629915) (lf 14362386518) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015777091751) (lf 14027448523) (lf 61030211084363)) (node (node (lf 3422871587) (lf 15033573472) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 123709622509721) (lf 16040960233))))))
set_option maxRecDepth 524288 in
private def p2457215 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x246a623c4970aaa12da622c6fb0dfa2ae43ee8abe98870ec4620c25305252db62128b6c987f1fa412b8746987b0ec41c34c3b83da19b43794beb89c62faa61cc56500fe19b43e34c3789c230d43a285f90fd21f9c08d80a4986b008427087450e961fa412e4c338ac212da618c7e9103530be05980b713ee27fc2fe86f6985b01bc03880b70f8e2072615c39f1853012c09a4c27984a2a243b18a3c984b1d543ab8a34984718f431a85f9019a19a40bd4c218be613ec2fc4c1f8386073c23c4afd8cd22bf260ec58b0afe206a60dc44b0fda21ca60cc7eb0b4a206a60bc44910dd30561e181ef02a9304e30486f6982313643a24c0f8b5e1be2606c6a30ddd302e26d85f498131da43a34c07865a11d2602c25105260c243a34c038b5e14525c6c3971719300640e830910252ffe1128bfd84920a425fdc4d70be92fe6125838a97ef1a8c26b85f697d71f9c3a24bd784661d3a5eac25907152f1e33b86d2978712ec3a74b7f8fca1d1a5bec23306e92de62178bd896cb1ea44c64b3d84660e2a59ccbad12f924ce3ef886a92172da44c448ed812210e44558949121522e6262873280032eb400040638cc6214a000cb39132200041d1802b00520d644118b7880032ce44c8806312e203c44b683ab071600041d2896904a62624030c75316d1000659c899100c625c4078896d170611244cc8bd700c625c4078896d170611244cc842900c225740148027000225544318135037a2fac08381df11722544464412b8ade2f1a031c0f1167226444b680f700c626645ea839d12fa01844ae8029004e04d40eb8b9d130a077c35288c9110222945b7898916fe04ac4b4842911170ef45ca412b96ca0e744ae895506ea2f0c3a982410bf62cf40484063967226444b680f7073a25f4092895f12ae018c030895d0052009c012813503ae24cc43b887b132a26140ef8421119e222c4768baf12d201545bf898917ee2df411c831b02552fde3a8876512f217ec2d784db0a292ebe1de8b769267009c0148b3913220e7407b813503ae01844ae8baf10c2218c2be8beb03be2324440893316821a5a5d7c02b004e10a41b9842f12ea103423c847706320ef45d74b9d805a00a45ce4b6590422d925bfc23d16fd2e5e1de8b9697d700b401486cb0ba922be49c8891812222444574bcd87fa0f7a59ccbad16712e7e2dd86770c492e2e0bc863c967325f40788b8b173e0e445e68b3912e12e2e4be8b8b173f17f45cf8984971725f4078802b005220a45f5896d171625c25fac3f707dd2fce3ea885e97e312ec2fc4bef82f20fd25f6c67510c52fae1da8bcc96730e5459c4be98f862072573c7c315cd2f9e2248b8297cb1bec4124be38df61cca5f0c4c517bf1bec39b4bdd887a0e225edc2530e8d2f66340886297af21dc5eac82b13292f4e3fc886a97a3136c3a24bcf8fae21825e6c95f12ae17cc2fa838b0712074c2c68bcb862202925e4c87b0d0a1b5c5e3c57110bd2f162fd85f297872d044c08bc18d3617ca39dc7cb0e7523064a888c0977f17f42f94bbd90c615f44304bbb8d4a21ba5dcc09102ca229c5dbc95311852ed643b88629767177c2bd885e97631a2c4314baf84de25a25d6c02d00522e925d5c7eb1753169c40c4ba78d522c625d2c5b30ba12e8e35685370c792e8620983ee973f00b40148827132a2e7632985d497370f145ca4b998fca21b25cbc32d08e52e56196847a97270cc41ac4b9184a60e2a5c7c44907112e36015802917170cbc1ac4b8988862b725c3c87b0cf6218a5c2c6750be52e0e1d58388970316bc37b4b7f8eb62df6015802704e92dee35885f896cb1d4c5b24b79805a00a42e84b77865a11f25bac3b907152dce29c863c96e30f145af4b6f8fca21aa5b6c42300fd2dae1d6838a96d31bec5b24b67865a0a325b2c02d00561c825b1c6af0bf12d86321884696bf0cb41494b5d89861cca5adc429071d23764a788dc96b311241c74b578ed22d563f2874c96a70cc45a8c02b00520d625a7c8230ba12d3626485df0afa1cca599c4bb0bbd04ae4c48233025603ec4be8b49169a2644599876312f12d363a8876512f22d2e26d874a969300ac0138278968f253c48a4b458e0620925a1c5bb0d1213242ef4b3787562cda5a0c02d00522cfe2da85d0967b2cd44bc4b3b8fca206a59cc82912d92cd6016802716692cde210847c966b13cc2b684f69667136c3b6874a96630cc41fe8354965f0cbc1c98358965b12b43904b2b8df61c7a594c5b510492c7e2c78b1e964f0adc3d24b258fba1e92591c87710c12c8637e87a90f192c7e18a80a4963b1bf43ca4b1b854e0fc258cc7eb10d52c5e08080ff16252c5651180df14a12c4e11f824115a32b440074b1182d20fba587c1790c712c3622083ee9617129c38e4b0981f60dda583c4ad0b992c1611e837496071ee43ce4b0190d20fba57fc883001d2ba6007821f15d12bf6333807e95f71e7c3d282e90ab201fa57cc31104192bde4538af580d6221444d4af391020364578c87f001d2bbe29c87a295db0384575c00f15d301ac43f895111312b9657288a495cf1f1403f4ae592a22492571c73715591f063e087bf00fd2b8629b8adf8d6618d256ec40d07dd2b6e217886095b3136c2f74ad7895a2a1a56ac4d115a714cc24d4ad18122220c4a988a6959f229c0484acd892e1e72565c1130be9) (ReplayFast.packedGroup 6 0x16ec6664d25876a11ea690cd2113c5348e07885e09a43310c5014d1f87fa212268eca070fbe206268dc20b057534663f287df14061c0c5034d178ed21bec5014d1590861f24689c7a71031326637d8c989a230fdc2394d0f8852218a686c7a71085342e21e89ee9a0b1c0c3994cdf865e0d52668c4bb197d22663e4886c9103087459546db80e201b466886db0d4a1abc33746db99be19d450986db13fe220444c8d049a1308743904d05816a02dc3dc8cd998ba2062440ca071102284c44cc87b19b12206509863f133e257c053885f10c61f2417f87d10f96280c6828a0b0da606c404888a51102226468387510ed227cc37e8c93095a2cb463585d505a6062c0354d07816e02d440d4d05816e02d4681c767103534063d3871c99ff037c1ac4cfd847a1cd267bc32f1049339e10e83548db7334434d89fb0b6a1b6c33a863f19ce279c67b89eb065e188c41285190df6280c67e86fd140d33f666f87b919f71f743ce4cf98f721ff267bc63f19ea31844ef4cf5816602c4679c11307660552673c82b19bd2cde05a80b3166d337e668807100da19cc34d867099a3025c0498cd10d861b6c66f4cd180e201b466886730d3e19c2668ccd119ce33c6665887e99df16cc6324cd193ee18fc05980b10db6334465e80d1029e33b64ef80df19d720ac4f34ce18ea2206c3f287531405337e4fb8cdf1416334433a863f19c2277c674c5b3016a02cc6668cbd13d6037c4f383ab17ce11f450983f70842283c43b884699cf27dc66885b30cea18fc04b80930d8633844ef8ccd197a27ac06f8ce597ce279a670c0b30162053c0688cbc99bf27dc0588cd1016633840aa89df0c7e337a671c40d08b933864fb863f19be0f1c4ef4cdf905231c44f34cdd843a0d7266dc4bb0a1d33664138a0a99af03c46674cd58b6619d42f04cd18cea3342669c8291415334607889f7199f16cc2f04ccd81f61782665c0b7016a1f7c3dc881899931f2440b4cc787ee0d52662c63f0de9330e34f86f4998316cc2e64cbf8f921cca65ec5b30b9d31ce05a80b107220e746394cbb84b21d3a65cc2590e9532de29e863c996b02d405887510ec20a544f14cb38f961cca658c68110bd32be2d986530b9d32b619b83769957131439b4ca9816a02c4129828a994f10a42178479082627ba652c7cb0e69328e1d5847c994312ac38e4c9f8b7a2bc264ec7a91091326e3d48844993308f439b4c978caa32562db85b915d5324e37e87ab095e1c7262fc0b7016a317a648c99f12be029c06a80dd15d5320e19b882495ff0e441bc832f1905220e4a98882910b22142538afe95ef2bdc0484c8f81f6178a646c7950f1e15142904c8b81b60d5a5d2c0df1749320e1de89e698fb267c4af80a701e603dc5894c758eee27ca59dc0b7016a2cea627c5b30d02177a43fcc4f1056279c4138a0b140e267c4af80b7016a029c04b809518ea0fdc428884f082627bc1988c8718fa21fc1d089e3103a20643b587fc90ff1bf4412835706aa16e42db85c901c2085c10f800f0e3a21fc3d58881190322640354c7d8dfa31f4640886c98fb0cc405a80b318fa10a46414c87816e02d43a8881c98fb0cc437e80b501660f7c0ac8c7d190711ec1c8835706aa037c10e89df18ff0f0c4f14c7d90d218e463dcb2913f531d65038c4f0dfa20ac4f38827016a02cc63a842918fe11f41c88c830886112464089ef13d61f24434833106ee31ec41280f118fa16cc25d85f913ed320e50386fd1056279c4138a0b016e02d40598097012a284c43d89ff1906321c50187fd0f962064433884d191319d437a4c878ea21da43b589f313c6321610e8b2c990702dc05a80b3103a206c42687c90dea19d44334c7f98ea20ac41389e7141631fc3e486fd016e02d46408a130f96280c40c881b0f4e1da463589f29903110c43589ef06622ca441289fb0b661abc4fb4c7f88521bf44f38a0b016a02cc4308a13088611244f789eb066220942d989f7165211f44fd86af10d60e5c1bb80f10bf212ec63d8c7d8dfa02dc05a87a7103a1f943a88733140531ee50589eb0dfa279c4f78331165227ec41285b313ee02d405880930f1a31ac28c89f30c06277c06f839506ea0d64119820f07960a3c2808c2298f30fdc4234c7787fa211a63ac0b5016611e2639c29304a627aa627c0b7016a01c403787c7189e282c419881c98e316cc6304c4f941e281c3d48c4f18df27fc636c65310fa210a635c75f189931a619a8af098a3220410b834710fe20942df800e989f02d46288c4f141531763e4885e98a331746284af191022bc262ac42907ee11e2628cc51016e02cc37a8675140e283c05a807100de315432489fb0d3e284c43b885f0f92318e3e3881898ab19d463189f70bf63152631cc6313be182462acc5513e5319e5018c65898a177a631c5b318c2279c37e87a90bc2173c38f884901f6034410783f713d60eac1b34c51940e283c4cf895f014e01c4036863f0ce631445058c5b13e617ec30489f713be16cc62e86fd0f5217342e784af094e037406a88250e3e21240fc82d115d5318606f85ce98bf1e9c40e4c5d8ea230b605a8c2c98b71d7c62a8a0698b30cc462bc0df06ad315637e8c538f523132628c0b5104e313e4198c2c989b12b438e4c4b81221f6445689371295312614c829f0c4a188c0ae81610a3e146c575491b92a2)) (q (ReplayFast.packedGroup 6 0x1fa705c2af07d9229645280909c130b7415d4e078d3e21ba702c4c51b4d34162628d049c071f2433a88709c03075c36c4dff85a60d526fec659080a211a6fdc84510861014201865700d537e617f82fd06e937de21b8df58d0e218a6f9c0db080a0d5a6f8c19306ad37be4118378914301ac49b88a09bdb1a2c6f5c5bb0bbd37a640f871c9bcf1bb440e455f902a157c40d4de5838e11ea6f1c1ed08f1378634d85ee9107220c0074ddf8c7e18d26eec6fb0e66209424584ca85df0bc417783749bb70ad41f64dd987ee03441ab4dd78ef2183441c4dd5819606640764dd3841208ba6e8c0530299373e10583ec9b9b12ec3a24dcb8c7e1b4a6e4c0530a2d371e11983789b8b08fc38387349b871f2c42f4dc18b362b9657280909b7f19ec6a64dbd856e0fb26ddc4d30be936e633a885e9b6f083c1aa4db58cea17ba6d9c1c1032e07c26d8c1e902ee07526d3cda70e6536be1fb88449b5b13742f74dab8f7220b26d4c6431085369e40f85e29b4b16bc40d4da38b4a14426d0c3f507da066c57d491192a224426cfc253070d367619b842f07bd366e12c838e9b3313142f24d9781f61792683c6591a0e211a6cac4370d2a218a6c9c30f05753646335866d00fd363e3a987369b1b111c08783889b17157c2d84d898df631326c3c4ad15092f2e0228bca9b0b1fb422a886c9b070c8c6c0c7ed103535fe5388d4314e935f622d886e9af70cc41978a5c9af3274c0524d77839e17e26bac6fb0dfa2ada452c951114935c624b853c99e3280c6788a03122a283c6b58a0b0e7a18fc43b85b30b9a12b44f9884313471da46a4494592a2251248ac9a30db635ac50588c30cc627fc5018d710e7a16cc2eb80b7016218fc2e68915093a12b430989f30ed2145a6b8c87b16de284a48aca030e7a230c2d9866313fe18fc2e684ad094e173c48a868119e333c45094915824a267c05385df0bc21b3c369856d035e062c2668915129e23340ee4cf18db62dba643c091020622ac4a488be9347230c6b5873d0bae198c31f86db141627fc4d186130e4e16cc05980b119e2284c34085e101e2173c068814d0766321c4f54d2d86620d524d1cd7114261bec3a987270b66175c4cf80b70162029c049806d1346257c04b85cd093a12b42538d2d13e6143c5a687370bc613a411980f1162e007c24c89eb0c7a05ec6b9c453071d35c62d986810b9a127469685de9adf1ea44214d6d84661cda696c0b7016212ec2628d2c9ad71cf436d806d00e218fc41386731052279c05b80b30dee182c63889de9ad31f743a24d678fde21aa617c5dd09e91cf639e8a0b104e30ba6afc21d165d30be39e8a0b0db6357c3638c2e98b71bec3ab8d088e7b27dc39e8c5b1426283c31f8d6590ee358e05b80b50166210c42387a707ee20643e48b23085211e26b0c0b7016a1e9c40c87dd0f52281a6a8c4291a55341e0c686d2994f1c0c3e58cfc990f284c6538d608e7b27dc643873c97af1f245eb473d98b6284c4f586db0e7a17bc2fc80f11aa2341a6b0ca031426230c33189ff10f6352c4304d079056279c67cc32f072e0dda39ecc5b142612ec39e8cf8990f27dc36d8c870bf217cc68380b7016a213443f87dd1031341e25d8c5b142633e65018d4b19f21d445f14c8793ee316c5098d0709761cf4501884d1a96321c5f1473d816e02d442688190e7a2072683c9f70226230c331882f0db617bc30b8d610ed22cde59b8d069ac327dc5018d6118b6352c5094d61918627dc62d8a130cc627fc43d8d19016a02cc42884789a3310a44304c5b8db6316c6658ce116de21ac50187c91a321ccc25d887f0bdd316e5078d5f0db602dc05986f710d617ec3ef8c5b13e5357e03680710ce5354621489eb016a02cc21789ef082611cc0a38d509abb037c2ea4d5b803e138408e85f89ab332fc3ce4d578f4e35563e4879e9aa70f0c2394d518126268c08e80cd07dd230e36d80b7016601b403888c30dee19ba6a7c21d06b1353643d885e9a9702dc05a87c90f9620643dc8a0699f302dc05a8095012e341c67c881c994f02d40598ca69a9302dc05a87a70f52205c3ee8a069a8f09343a34d458f92218269bc5bb18c9230e4fd863f1a6e230c4fb85fb13e6350e2da8b06966f1f7443f48c39186282c038806d104e19c2461c9fb1a6e1b6c31f88c30d161a243468b37142534fe37e871e99db0dcc39c4b3790d633b43048b3713e522a6454809099db1f2441785bb0bae267c05b80b1014e257c4ef861519c21f9468c8a03197a173459487330e6a035424e8481097607fc0078511110e1ddc4a789e3115208ec0484ce9898a178a59bc7c90fca346450187591171230e69b89fb0b76267c053863f19da284c59b86230c4a217c43185df0bc20bfc2bd81bb0912030404888a712a6230c48e8cbd0b9a06142a081630a460f643c48824966f175c04989a30c7e21dc5078d3f0c12277c6308ce913ce2cdc0904d418852219a69fc63f160e27ca69ec39d074627ac59b89e69a6703c40a64ced9a6e27ec2dd86db0c7e34f465e8ced0c1234cc4f94d3d80da01c43384d3b8e16209269cc7e510e711244394d3780da01c43374d339a6621aa69ac7b910fd34ce3f28c669a6316ec33b8ccc99c302dc05a8ce09a5f1f2440c4c73874a31cc4f14cb7803e05e465b4d2d8a1e27ca695c0f106ed34a607885e49a4f) (ReplayFast.packedGroup 6 0x19041d083310b9a209425784a70b9e0d543128701017a06141fc8aea9d2f3a5c5588a4113a228245538a7d14ae3a8e320821d10c610cc2188ea3073e060e2da86410d9e1b4c095889f119e07740c186249d471b4c0eb84771d430fdc6964e979d2e29dc4da89ed14ea29cc32085b51b7e173c31286230bc2218c36786d3031602f42b5c1b502c615ac17f8e9d976e2b3a74bce971d3a28ec5178a3714720cc42dd89a912d22784431843308623a7e32088250b9e189431186ff0e021b3c05e856b15a13a761d08a51149e19042da8dbf0c4a218c0af84311d313a5e431885f086610c474c833116a63a5c51d89e1135228dc51c85bb0bbe190431185e1104a15ec2e685cf090602ec74dc70115a13a6652889ad13ca293c52686410b6a177c2e786d30c4a17842bd818b017a049c56788b301c53a5e5a9833110c610c42198761043a0d541fb83fb07f211dc23a81d7063209c413c8233007a02a41c680f11d262a8454a8e958b6a1782749c6d31792194457b4e919d220e6c1d08a469d2328bc1cb8a309d1f39244318a6114ca28c45238a630b660e84198821d0c820d54746c3d30c493a267448e8b15421a2c54a4e8b8cf61a045494e89956a2a7c33b8aaa9d0f0cdc1ba4e8585521e82741cab10c862a9a740c6b70d72006a73fc5830b1a145273ec2b71b4114162828509102d39ee73d8a31074a286273dc39d0736285273cc4970c7539de3d48a689ceb0e9402582789ce71d845224e71838e07c2737c30f06260832736c2570e9d39ae5358a7d1c922b1a734c2b71c1a1e7a733ce0d0f39399605185890f4a26cc15c4e638ed21d12730c58d0b12126a72fc047008617d2090c1d1024139762c684e8994b1c0c6524e5b955e190c5524e559caa39663d48ac29caf07340bd4e559c9a2b0a729cd751ca31ea438e4e4f92a6393637e871c9c97027c3604e49885e218a64cca45157a326453746bf813e1b0a35dc6bf01421aea723c09d01321b0a722c1d1023d374e0e88122974302c402c49db944203ec53149d782320e224e9c2d70f3d273e49086431341272e03d817a938f011c022874e93871bec11e89bf904a1cdc2edc5db06f126ee10e8b30936f14e424d49b38f3a0b743d249af84362caa4d5c8791961008e4bf8022934f25cc4d74997932e26aa4d0c987134d260e4c989a092af266c4ab4953931e254a4a8c97b12a1253e4b7894e9293259c4a4493d931624f249bc96b126d24b64bb892c9243260c4904963887a2e82052c963014924764b0891c808300bc020403792b200da487c025121d256e0198dd280b300bc02c4055805e015202bc02f00ad013e054804e809b02a4026405181520142027c039009d013601c804c80a300e402840a592b6029200dc01b0149006600c80a4802f005c0524023937e008a4d7c9b3004526ae4eb8022934f271c01149a193a6008a4abc9db0045254e4e7802292a326ec011494f935e008a4a4c9a7004524f64e58022926f26ac011492d936e008a490c9c3004524764d080228137026c01140998132008a023c047004501160228022808301040114037806e008a487c9570045027604e80228087010c011406b921e01aa007c90f001d024649b8090911b24dc44648d1926e234244fc949113d223e4a4888e91132524444491792922482483c949122d221e4a7888691af253c46b48bd929e22f245ac94f1169225e4a788968683254c1a048f592a624f2479c953125923c64a9891c91c7254c47148d592a62352459c953116522ae4a888aa91c3254448348ad92a223821a0c8f3068122ae4788340914723d41a04091915a024244fc8ab012101ae451806a913b2274035488f913e01aa007c88f001d2236446800e911322240074887910e003a721c6fd165136263aa8d88986f006c61b4c35803630d258bc03b162d2c4e01e8b129ab7006c6ad4d8f8df6363a39dc7030e75375e1e48dd69c830ecc6c648818eae2202082c03b02090c6e056831a83bb02ac0ee41df8156077a110c02b0441041e01d8106820700ec0814245807a0912121c03d0485091e01e8246899700fc26544cf807e133a266c03f0999013e013804e809b009c026459d815e16722cdc0af0b350146013805081c700a40714dd385b2374a6c5c0b71b1530ce01a8c3289d3011c27444e5808e1392273c04709cd12d601a84b480b3010402c45b1816e16c2075c03101d503b601880ec80ab010402a40578082015a0f8c0b303e12c7e0238b1e823b010c08e411f8086047a090c0430241098e022826284bb011412e41238086048a077c03101dd08c6019823084c301141304265808a099212fc04504bd12de01a84b6896700d425944b9806a12e2117c033045d08ae019822a845b00cc1164db3816636ca6eac0311ba935c62aa8d70988f00d46234e3f8bfa17ba71ec05302a938ee29b86349c73138c3a74e378dea1bbc0f786149c6b13146f64e3383da11f2718c5370f3938be0f5847c9c5b16442c1881a9c5720542c2881c9c5314dc3f8879c9c4f014c28a4e258a6e164a711c049052538861ca8b089c3f136c2fd850c9c3b136c2fc4e1b886a218270cc05302ad385e2c8858f0bf138560bb83ee9bf70a5c3c748a7832e11da44dcdfd0fa202444538953113637ec3d887af00d5384e0e083ee9c2307341f74e0f8b5a1bd2706c7bb0f7a))) (q (q (ReplayFast.packedGroup 6 0x3d4e2dc8107025d3c3e198835901be3c3a2e4c21d10c22f642e44f51895a1d8c2e6881f1659172654d87c9066217241ac4f4f85e60bf413845c9941227444c8856b103e172439087510ec61d5c5468bd115713d2e31f8a0913a226447648d2d1e2a0fdc56788530fa61ee455f4f498b9a3cfe24388249e5b222444388c7115205947a54ea7866227844f1896912d626a45208f2d06b23a9c06f881f0b66172450a8a370e421d443a9875f147a28d430184db1cc61d2c2f78beb0fd21ac400c8f269e5b26a44b489e10662186410f82171e923cb433a86870d0a217479f863f1e2a18e456781591e970be41f14f3f842e3cac1988f431e960d4c79f4f4b8b9e175478384af19013d06429863907ee3d02796c9e112d226a410f82171e923cac1988863085210cc2188e931e7a075c0ee80df06ae0fdc23c8f4b10a63d343e88f2c9e9b22945678c811e2a12bc2ea4f4b92d6278c1958afc9e933cac42f88610d0e1a142188f47914a22a45678c811e2a128c7a188869e8b0cc410e87610f123a9a7a1c5b901b2173a251c5b7094617327a0c15907bd3afe1bb8df91d7e041279fc3df17720f7279ec8c91196229478a8f3b82561b3a79cc4ad0e493cde37e8a989e6b037c799c4ad0ba93cc60da83769e5f0ab43cf4f2d8f7228fa795c33107f603841ab4f29838e11e2793c01b002e0112792c04b04ed3c8e09682769e431e3c2a287949e3f166478ec04b09ed3bd610e86fb11021f5c77a4ed18dfa1f4c7684f1b909a2bf43ce879f0c6214dc29c82d705520ab44e38017183e033a78cc21d1a593c5e10e872497730be45dc4e9f8b1235c2003c00714b629444b689ad13ca293c32085b50cf61894431815f08620f6474f4ebb895a292a48bc9250b35001e00389171d762ac277ec7c91b713aee5508ebb14753b0e3e988609d770e842da89fd130a2714198821d104a3b841ac86ff0e02038406c8af1190239ae3238e98922f3aec003c007133227645088a4515922aac2da88271d862b1a2b5c21d1d4d001e2b58efd1cd6001c33d89169e2b19543288af49dc30e84764c3311dc1001e77e8007122f0e844178331043a1d84764878986b2060e40f85c90e41001e4318431086635fc42f83310b6a19047858183104a188c2e685cf0da6001c04487890a82038448b4e6b9cd62aa4562867b10c639242148f0b14da28ac1da8ee29cd739ac33d8f109e27084c10c8c949cd739ac788c827154d39ae4318429079a209c7358f0b1e1f28a4786c11307660e22785c6411e1316d46304f078b6e16e45784f058ca23b92781c76316593c062da8eff8c822c1a77ec331147219ec4318431086616d44d4896913c23a7a77dc11302a13be606f8a149def170c4434ef58e422b3c2a78af49de71edc03589429de328044e48af69ddf163472086c09ddb044c2f94eeb8e123ba62e088249dcf08ec11b8ad09dcb16643674ee382260e22770c3f904320d5276fc27904ee07d41234edd8b2a1b3a624cc4907b93b6e06f8ed98c82173a76bc42f06ed3b562c784e49da716042d8456b8d760f342b54ed18e3e2b3c3d58af49d9f10cc2188af69d9b049c3694ec78f4e220275ac0f107113ace0b08aea9d5f15446404ead8af6312a752c94b0fb135fe05780ab0dad2d4e3b387448ad715ac2148d7f16a629dc4ba89b5149229d453986410b6a19dc2e684ad094e173c07080d91d2f1894763862296a73a947568e9716a62a8454985b31d912d4e2da8b530cee2a6c51b897d13ea26f47614ead9d5e3aec33b8eac93f727ec00d801700322482752cea51d662a6c51b897d13ea26f45498a4d152a0e8410e85b51d4d3ace2d98b531d6a293c2ef8eb30bc13ad62d98eb51d9326044e089f914722a9c761c21d07423a9a5a9ca51066220945a9886a9d4b3abc7568ebb1d6a3b0a5a9c6fb0dfa2d4a6bfce891d9235fc4318ea49d672d0432085cf0c46173436786d3031602ec2448541095a02bc01f8eb31d8228bc765c33110493b267448863150135fe7448eaf1d5a35fc4318a5a9aff218c75a8ab48ad715ac4378d7e9d7b31243c74d7f9d123af453b8975136a292453a8a730c8216d46bf85cd197a189431184eb094e038406c8ec69d3b3a740b14ec78bbe178476081b5104a058c1998ec5910e231275ecebd1d87209c52c4eb38ae63b04412833d110e3acc48f889d0eae148c3d689ae9d831bec3808eb29d7f22f44544ebd9d5a3a247578eb51d77209c5594eb18e021bfc37d803f0b9a32f425680d91d613ae60ee8eb7911e233a75ac6410b6a0cc44128b410b9a32f431186fb0dfe1c0425680d91d66177a48bc1dd0a46245c4674eb3807e15cc758c4cd001e2462757c82715393ab64138aa89d4f0cc441283591a5a1bfc38080e101b20fe45788c811d47194474cc4af0b9915ae437856a9d2f2944747ca4f0cee29325a9caad0fde2aba2b5ce891d4a15ac5588a41154e295c53e8331043a28244e88e6b1d460e441d98cff145115ae7528e8916a629dc4da89ed149229d453986410b6a36fc65e86250c46178443186cf01c203642b54b539d4a3a247478e9707220ecc431885f086610c474c833116a63a9c51d89e1135228dc51c85bb1d3d3a9e7538eab81be353a754c64119793a9e4d289dd1446060c5104ea59d122b1c55a899913b228445228a81153e2aac52d821d0b76) (ReplayFast.packedGroup 6 0x3cec4e2898513fa2ac47a2c3a106620ff463b88451dc234b479583570aa2084c06c85c7190222744438825118222b4384816505460f8279dc65318ed09b63428f3a840322947a28ace800f001c1008a5b14b209b44138a56995b1bf452a426d84da29425c9c4bb09e1035e4528acf1e2a348c2e785cd095e129c64080d711050d4611e8a4684db28bc5c9876117b22934431867506a2085410d8cad074a3a441368a17022617e42f984bb0c06292c7a5c4ad09e532b63b08bd9149a218c34388610afa1f244f289ad12da32b450b8f550fae0bcc17e8a5304ee012c5258e9b8ed22f42656cbd9149a21844f3896f195a0bb43eb82fd14a63a1c52383b3022639047ad838a995b2f6452688630d0e19d4430857d13ca26b44b68acf1e2a32b452584ad0817348c2e64351945e2e4c3b08bd9149a218c33a89e712de18642058391074a3a4450b811306a239042fc85f3071611143018f591496294c37d8b2c88171d845ec8a4d10c61a1c33a88610afa1f244f289ad12da3d3c048840b12963d2c5258cad142e3a6c19b8375047a08cc7968a529d371d847a786870afa3a6c7a98f56995b180c2f980f1022632b4523440b83062294567809111fe221446f833f017602f406b837708160f7a5c9ca5913ca26b44b68429086610bc2188a4706a2285c7ae83a51726085410d8f549ebb279c4b786850256217c36787c90fa218fc52a87b90f3a14c45b688529eab22945678f151eaa348c2e74f5581ba03547a2cc810946220a6eec8f1159d2e4e3b0842f148e10c4219842913ca26b44b6861917260d4450b8f451bba217c3e48f550ba212b45258f5717e615ec52985df0ed22f445264f57959e0244442894b067e3d5a7aac81f0b661c847a985c51e753776218842f086627944d6896d0cea1a14340885d159e224452689191ea6173c2e888850d9612b419f812f149637740788e1d14a53d4e45488bd159e2edc40f88230b721c7c083812f03b63d340b282c907c13d163b089e5135a25b406a8183110a2b3c3428bc902562fcc42f8127025a294c3e4857b0bc209d427a8a4d0466292c796c4db0e9d221674988250e420cf44424e938e021bfc441435187660d441c44b938ec210bc5238431086610a452c89e5135a25b41fb83cf1726285c74d8e931e5a173c412863f0dfa214c3dc8a549e5b207c38f872105aa171436986cf031a04ac7a64e9381ba03540c188250e021bfc4418af111b623fc205ce9308153a6e3b086850d0222945678091115223fc46f88bd1d26102c78a818d03223d4c2e74e93859a0b54138871f16561c041234b93876611d418c827104660e341a8c0f102263cf45264201800e08041a88ab2891b1f2c557435194762ad4413821d13fa26144e283310c322ac41d08f1907ee0fec1ac80d901be288c1a8886310c219d42be8b93152a12345328ebf037a0dda5c9c57d0b661a5441287010dfe3cb2246ce41076627fc4c381130bf20e241c584bb088a08cc7ad8d8f15590d46558876113fa26144e28429086610bc2188a65076611d418c827104660e340788113152a16cc2f085e3104a1a4c2468e9a8403001c1a88a43159208045c98a2a9a4716dc2dc88829727087406f839f172515ae10582b88403290c10083a1158a0e4c5368391141e172454e8bd90b661a042148d2307110806521821d1a5a290c4ca8a0d13aa08042b54b8581e22e122e4c3c70c0a3a4c41c42018c32290c1008ac507f60f1c5078995141a275419885b30b6e16e454e8605107217247498a6d06ea218c4308df7046a1a147964e939c82044c2f985f507120e2c3568741088a006412f45c9885210bc7718a6c840308746968995141a3b244ea8125043a3d5421884331e563a4c3428acf1e2a229464088931e8e10bc53683b308520cc41fb85c9104a11d4100831904de1734254804e8b9316cc54e881f1d923cac0928995141a27541988f55085210cc217843107a23a4c53686850766044c7a3838d046608121a8c00706a21722753c5b3153d172652285c9104e2b1a2e4c3a1142227644cc8f4486a3209c2e48ea714823a447ae835110c53d7e0898c0a86a30e8c50a86750d0228dc08985f90be612ec3018a350ebe12b427886c90b9a175440f835116593d761d18a15072210a41c480f1022628dc79ec681199d3a9e2e48391104e0e4c1d0839f1e7a29ac5148ea710c53d6e7ac82590bf21ab47934c0b8c06302a753ca0b132619d43408ea71536111422381130bf22c7c430838b1eb22ae412f87cb0032082c55f85370f493d6612c84e31e4d3d2e3b18f4b16593cf65148a6b08523a9c1c480f10226333c54d4f1b895a1742753c6811dc62a6a2e4c8271d4e087478d85c89d273cf40ee8e929eab0cc41ac80df01b23b247958b5110c2218c34386851eaa3d1c4528acf112623244748c81176e3c540ee81650db20f8c2cc81fd009e0c6c1374f5585e60be417e826f07c609c40b28765118a225c0274f1b86622d443b08f0f1e8a00e401e82749e1f02a405682788b9317242148433085e10c45358a0b132608747aa885f0f923c3c5f987d115722afc3dc879d0a622db4429866915fa3c6c19580ef076611d2787c21d1eaa217c50489d1114a3c3a7abc8251e971bf437d87d89e1f29ac50489911e563b247a58f0f19022a6c2578cc09eab29ac3408f0f1535)) (q (ReplayFast.packedGroup 6 0x335e3ee8746981b16ec4124b5194d6402c51448858b4e3032123c42f0662001c123882714da22141fb8b510c163f545154b51876a20e43b3877315762a3c10e84ad1f252216413842f14da0ed4214903908ee075c06f8b510c0e22125a8c0df076a20e43b98884848f10bc19880072086091c1fb8b5113aa28344ca8a6d158a0e841aa83570426034462b80d9145618242ff81ef07662e845478a9d029a16cc0788ccf0bc61a4c25e8fc496a30fdc217842906622d444c98a0b14d62db433585ad1faa28a430485ff07662a6c71b83890cea335a822c3a11e31410605780a909ee27c2123c42f08520cc41239040a08710bc2148331000e091c4c98a0b158a41041fb8b6d0cd616b437c81ef1faa28a2820ca6b201628a481fc39f1d5501660f783b308f60b8421381a9034a1be40ab85af00b12d461d083f71e3123ae2d686f8848f0e8478c8431085e0fe4123488598562a3a123c3a1066208743b08b5106b2404c06c8183110a209446d88eb0e021bec123503d865611e281dc5b50c4940e6536900b145540de195881898771a6c61d4247848e40d618d8270a06722ec465810703be04ba818c5bd104940be0fb82c5054540b626685e2a057037c098502987ba1e044304efb83de3bea813c65d0cb63b3a77dc3b31df5409627c84950965407e80f8acea04716cc810c0df1e3522be4578696a03f3a4c412501d8932161c272501b81b23a4a80cc6a70d463c9a80bc0d10ba140563d38f16a02700e401e9011843a09d2807c0b3016e1cf437a500d843a3c3a805c1ef076611da36dd00b016602dc36d86f8a00b07bc2ff8cf2987730ec33190050c7207a40bd80cd1781402e05980b70ded402601f803b0bc5401e449804ea00b198c801c69b0de54006035892a9edb0cc41fd8f6c9fff0cc47648f2b06b22bcc6404935913e2b3c49a86970b6a2bd4323c4a90c8e1732467c8cf03bd3ff6095857909e930be61781329ff707f41514ff98bf62b627fbc733103e177a7fac6591fe710044234ff19a0e3b946404fef85e60bf413b4fed8f922c8a7f5c3ff10893fa63d888449f5b0cdc1bb8ebf0b7202ec0608fad0b9d3f9e3018eec9fcb1c1c11b87349fc7125c2aa84b29fc313142784fdf912e22727eec5b50b993f6e25e8fd29fb30bc413b4fd787fa3df61988fd48407080c7be4f919142239c1fe83311f213f561cf8c569f9f194c7d34f9196623e447e74fd38b7a177a7e8c02900560d6a7e7c3e104260a8a7e6c3fd18ee37f442286570f6a32027e5c5b30bbd3f2648984ca9f7f3efc31a4fc591063ada322c6451f893f1e37e8abe9f8b05743124fc38c4a150c3154fc1809613ca7dfc1cd0c753ef60ee889f119d3eee3b2804b1f453ee612d874e9f6f03c40984fb584aa0e1a7d9c23d1d0d3ebe1988fae9f631c0437f855115d52ee6198835707be0f7406c81b917713ebe1fd8df09f5b0f8c1ef82c705f23c545674fab84260d62645c33107f6322a7d4c2970f3d3e9e05780ab0db13e961d08f2a9ea70ffc42282c907b93ade2198431159d128e36986cf03ba152c75b40079ea6001c2518a5a9f4704ac2bd84f49f43071c3614f9f8f6a26ba76bc3371dad3a3643184310866211c42186cf04da0ffc2a58af68947128c52785b514a219ec32988631d1a211a7bcc8130f3a3d562a985b08947294451784a314ae3de47aa88629f3b279c00b801b0032253a7aaca51145e128c52b8653108e10041ff88431ef221845288681149a1a1434387a713ca26b44b68f55159e1ecc57a4f558f921f5c3e98a5314aa1d9c7aa4f79885e291c1da8431086610a432989e5135a25b4423884307ee0ffc200847703ae1ecc57a8acf0d0a1b4a251ca510ca6211c421826d07ee0ffc20084a317b221844318a4d0d0e3e727aac79d10262fac5e88f789e47194c56788a501223d5457a88e91296002400687af0a96153c18d87d90db217543ad8ee71e453e763e489e5135a25b43d98f9d15ea292c56787d71d36294a7cecf51095a1ecc10a8c950b99128e3d3865313ca26b44b683cd085210cc2188acf15ea128c3d7854b0a9e295436786d90b9a21740eb881f0b72348c23c81f306560c9415c879f0fba294c3ad8ee70e693d4e7a980071f3a3cec003461d87be18744314f9d9542192463b4f9b8a46248c035899d001d3e660da80c102c93e5e02581329f2b06ec0d881329f271bec3ab87209f2306dc7b94f8f803224da7c6c01913053e2e5c689709dcb195c7724f898bca177c06281029f0f02ec2df85e09eff2bd47bf8ace9f0b0cac40e4f838f962ae27c0c5970dad3dfe342826d0256195c75c86d69efb1e141514f7b8052009c00081309ef314c42d84f778226054a7bac21315d53dce1988ec906ae223c05e8f71918e05927a9c0071ea63cec55a4f6f83621b4a7a9c0071ea63cec19883fd108a0f7443087a70f020a5c3e4879f155d1e2e3c582a29edb03841ad4f6b8c0a3bb27a9c007085210cc21784311ea63cec4ff8a3b14ca3d9c1cf8a230b9229941fe8c770c7e196c32e8a23076a27fc4c389fd130a27144228c9b0f6a2abc64088a50ad20e241c38e4102161b0c31a85390086095400c4f698c1a1db441c4f67937628ea5d9c69317653d962bd85de9ec71a4c5f94f618ee620e27aec7b50f662baa7a9cf531e7628ea7abcee3146d3d4e21884330c32) (q (ReplayFast.packedGroup 6 0x9443d8bd91bea21845de8fac9d5f005400980111306265c4cd839d0026004400a882b129e10bc19b80df06ea0d64119896112b200bc00a8013004a004401981f5043e08744b5832d051e1d443bb876b12f624f425686fb0ba2175438e8f2b1e0e3aba838c011002600546248ffb904e265a6e9c3c7208531264bb84a312e63124838896f1ba620a44c94dd392e6128c838896f133610bc19b8031005e00540098011006621dc7fd8391073a0d9c4b383f703de410c304814d0bfe25ec0918dd312fe12b40e485b30b9a18fc30e90949ff721dc217833712c225640128f53164639245de837706ea37e40de8091114a239c7fd840119021ecc32d88429ff70f7464d8ffaa0e3266c00a801300224384838898310ee0ff4217833712c2256463b8b231c922ef430e8faf177141c6870899b085e0cdc00a8013002241c42fe860b12fe2c244a45071a1c20cdc8388015002600441e2893721c226ea838c3fd20e220e2821c031005e410a870c031005e0e441ca839712ce264c867c60b20853126251899b12ee00540098011130e31244a789871e4721e479d4c498946266c43c897712e610bc19b896112b200c400a8013004a004401988291306194c63c836707220ef41df89371292210c7fa8f531bee21845de8df91e45273e83d896a894725cc00a80130022128c87090cf132e43f421484430896113405286b70d661aa449089cf12fe16ec0088013002a265c4bb83370cea25844ac80251cca263c87789931052253c1fe8c48a1df261c0088013002a265c4bb833721dd43fe1fe8c9aa1fb128c43650fb8aee43e62418520a1ef31e41f750f5864a11e2867c9730946438400a8013002220ac436894f0886112c226832f219e029473290f3931e43c637e8824a1cf00c4017846308be0532870c4a310d53dbe3418f6ea1ab04042f044a392e641e422690e1094643544b78015002600448738983089a261c43781cd15ba25dc19b882b132e194c877c87d218143b64478903080d128e00a8013002241e422684a300461ae443750e982ee18f43cd83f4894725cc83c90e109454356355886e89470054009801121ce260c1cb832f089a06ac0398031005e01dc874896703ca21bc33a86ab0d6a07440a683c3126e128c4cb866f21aa1d8410e871f06aa1e9c875c3f710a5128e00880150026261c4b0802510fa273c683884710860b5425150e9889a21bc33a8ccca1cf113400a8013002221bc33a86b903a2071c4bf90e720d62522873c031005e0f1c0a64fc581be3f12870d07921c24396226886ea1c3005400980110d6a1ae487050cf802a004c00885b50b66433a871c41307d9438649085bb12fd437e20683eca13303c408990989beb10cc6fa50dd802a004c008863f0cc6248486dc5b50b9d053e018802f03de18240a750d9832a064465e50d78c0617ca86ac0150026004437e86fb12a61fbc4c550d3842e348a868c3c31ce1433e01186af124143363fd80a4a1970ff442250c9849e11141c650c795ea2b3c862c4351bf22182861c2b50f3d43068598842a17f207c4b08959004a196c32e85c50e3a1c843da8215192942f61c8896112b20054009802500220ef41e1894f1292412406f8c8106b2085c78388250e26174285dcf17043a42e62e58358a16f1d8485450b58fba3a6a859c8250e1e1732858c3590e361752857c98b1d36136c4008510a15b166c0ed86d8a15711245cc50a9843a34fa853c1ef08f5355e6ab8952a14b1f9c3a3507b805e00cc83d50a38ec2428610e871ea13f073c0a6509d90da21bc3f687eb21371aac0525099999e25fa84bc86d20f31fb483c50958c722482849cf0711a60882848c7450e961fa412e508f8dfe1c04578508d8b7216dc574508b8cea305c4cd5089802a004c00887670eea421e49e8c5b126d421611e8270a10721b435c86b7089602927bbc031005e3dda840c81f0ba141fe3da907d8dfe1c04575507b865a0a5283cc7eb014941de221886ea0eb0bfc57b50738e6e03e47735071802a004c008877519ce24da837c0e120db12bc2538aeaa0d716cc6665069806200bc0f2810f0299419e10f8d3ea0cb08f4382837901fe221a831c07b00f21f1a830c75d0e6d417e3b98516a0bb131c2648ad0a0b7037c2e85059892a13a282bc19d07e541561f782db07e90a8617a81fd0541414e1f783f3061a3822828c71f209f20841aa504d93fe006400b89a0a09718e431e81a90aae01fa574c21715d1412620187b51089411e3808333104940e601f8af516a13f4607b8b129f8b0ff41ab4f45839204725a8c579037e2b3a3c2c37705f60de2123c0d3066a0d5a02cc247000e2d4402c83cd107610bc214878514d63f5c51486090bfe07bc1d98ba108f60b8421381a9034a05340788f449ee7006400d80429e8b2a6c2d98a8d0bc2178c33a84bb098a38dc55c881110121d123c2c3fd086210cc1988c771fa23f147b986490c121e144f889b91e893f161fe83310742315a02cc007079a091c41d8b5107fa10bc21486db208a29ac81c80591f89410e0f781569f4b06a42134f918d1e2fca7b9cc770c920cc41fe8fd1134a27747a24b51848e0ff42178429000e3f5c8228b508f0b0e841fe843108660cc43b28ee11f4a31dc4228fd106ae192432d85c70b9620948208f731f221e141f050399fae091a7e2d0451451) (ReplayFast.packedGroup 6 0x24f43a986fb227225241d283a312d625bc196907b10560d9c1458777132e0fdc2068233049e25ec64d82b90e6a355c6355043872201dc8218445088e02943f3915d12d61dac83d515d80ee111422380a5072200c401983a1074a25bc4b3915d06ce0e14873504380ee20bc1c88031005e0054009801100660e241c38d9f04b624dc1d083a512de259c415836720d24014821899707ee029430490990b4e19d4423863f1c6d457603b838b0e9e03c425d84e312fe456e2d985e2a27301dc01790052086182489c51598c12410a8abc537108e211431f87a722ab18d48a9c5910f3945460d881b310c5453e229886ea13b112484e514d88922eea8a5c0df224545261d9914782262f728a2c1130bfe2f028a1c31104bd4506189825ea27f0cd4412513d84be0e3a89dc63f108544e64bd8031005e25fc30a860f0b6613140f78d330bc544de224886ca26b037c4a45133867616e441251318ada1672897c6d90ade166a840c4ad210231aa84dd09b10e144b63d38844a257194c4234c8983ae3222894c4a70b99426e354909aa24f1924423512597822482891c5b50c92173a890c7310bbd447e128874ca23b1f9443a511b856a0fd288cc5790e6543363fc90cca22f0c2c3cf51158bfe17ca889c2b50f49444641389929eeb08647ba510f8dfe221a7d8c96112b2009466087251f621c82886c4c518ca13c433a85950ddd442e4318bbd115d440e4418b509ebb037c09a4e4f81be04ba251c12f03ae1bca03bc0150026004403b899309463fea4b9c773215d128e0098011002a01dc4c98829129e25cc2518967078e357c4bd8e4f05de25aa6e9c60b1ba5393e256832f12c225640128393043a1d8c5968d4f1e2e1c0437f80e101b23d726afc3c70c1a3d82251c9730026004400a8077132620a44a7814f12d60f14177c77520f5053e06f8d5e80ef053c1e689730946266c01880150026004401982ef12de20ac206899706ce21dc1c883bd077e24dc4a4876100ee24f437d823d1c9e1cd43d987b50f4e1bec43b83cd12c2256400a8013004a00443e487d50f961f5c4a9879f0f3a0a5c15a9103108e192432e892115ea14dc56781ab0149440e3d987b512c225640128841220603740c685cf0baa04bc411871b01ee0814884cd23159d393e3b08845108626bc32d865d220501de0a782ef0022004c00a896f1056265c0198031081a0d9c1de8937077e25243b08e4f00ed440e4b0802521d9393e03a80150026004472789510ed2440c883c2bb220b1fa41858746a2070ad43ee90fd84ba1d1a727c0150026004449b84ad009613cc25d8c63056a1f7412e874e98c700540098011131e24163d48e4e80ef128c4cd801100260054177896f1056265c0198031029e10341b383bd10ee01d403b83ed085210fc220846510c2097405287c90e9e161c2c08b2518c50bbe0a789730946266c00a801300220bbc4828936a1e70fdc863c63f108d37ce3e888a4920b0f346f9890511fe08743b08397065e0d641aa819108120b3416a82791e2e12b444980df009d2bce2c3874e920b0e5c197821d0ec22bcc1ac890506a92bce10e8959004a3c5c38f8359090e1c045794905832225844ac802505aa102448288a10a9e1c8438086ff15e542f621b8377037a218a85dc7b31e2e41c62a688429be708743b08df310ee0e5c197884306b2060c8594df3872e0874197876106aa210485d42ef85de41c486389730946266c17790711be621dc1cb90f312f6099c197896112b200c401780250ebe412432d865d095a42f457a9103112a259c02681ef0bfe13dc0a6897f025603c46ca8785159d37ce879897b10ee0e5c19780150026004487e89491be64124881c96112b2009432d80df06b212b464082171e0e1742880c43701ee0dda87ec3c3208543ce1cb832f005e0054009801100660cb43bb907b051e0f0c119894906f203ec01190af218f194c4c350af806a00bc2d785fb0a2d41c617784a3133625cc01a802f002a004c0088033065a42bc4c3907112a21ddc2d7828f1b4a1444189874304c942be43b8397065e25844ac8025108e210c6fe8df704da100c3d990c6a0e321dc1cb832f108e210c858875f218231261a9818285df099c4b98397065e053c1e684a3133600540098011132e104c624894901be43cc838863f0cc6261c43d8c570b9e17541ac8df704da0b4417788ff124a1024033818d0db204d4277859aa0e3037c4b08959002a004c012801110a61e9c3dc898f0dfa20942d98023215e31ac833871f19260d5c10b8d231e0e22548388c80a15f00d40178015002600443a8875f0ea642bc4a850f3802a004c00889210b6a43bc42987b921e543be06f807300ee437433743018cf6218c312842902b20fba177c96112b2009478388a503ea07dc21a82ef1bf20c02838c051031a04d27d6c0df12c2009463085d1032a1534757c409111e240a695c713104931261e1814f082600bc0098033065a41ec603828b0ed610fc132414f92e6128c4cd8031005e0054009801112ee0cdc2178c49132e41c44c1882b129e3abc1cb89671f5a261c0f7814f12d60f0c695814c829f00440098015132e3abc4b3899b130620ac4a783971f5a261c217833712c225640128761043a0d641bb8375030603c411a8825029e1bfc4bd8fff095a3d44870c5510e493eb6217896112b2))))) (q (q (q (ReplayFast.packedGroup 6 0x18048bd89868947194c638427f80e601d46ab8031002a004c0088033137625bc1b383f71936211482189530f4e46044c340739aae00540098011132e20ac4a780731316252413f8977066241ec755893684ff273c4cd898b00ee10f45ee8963082607242518db308ed01ce4e7899b105601d46ab8077131625fc4c38b9300e610f44bb8777000d01ce03981f1139e00540088013129220ac4a78077070e318c13f897698c7104c23b427f8662001c62b827f1a212e4e4e7899b00ee111c1c480f1023645ea4e7c0770892305c4e781d1071125fe6ab898b0026004400a882b129e01dc251844703d20e1c23b847b07ee104c13f89771e3224da251c0150022004c4a4882b129e01d46ab8077094617ec4bf811f0b66037c5ee85d112ee0cc46958358894700540088013129220ac4a780751aae01dc5c98c63071203c406f90dd0945318e0098011002a20ac4a78077088a02942d186ef0cc643ba5c9c6751a1e01dc01a802f00220e241c3811f0bda1a8c28780a50dca0c1423d498b80ea01dc83489cf22b2262a4e7c0770892305c1c3886d062645a24c5c987105601dc4cd9141071203c4089917a80eb01dc018802f002a004c008897b139e1d448c68983172625fc03a89870c1e42344b3815301e2426479e908a80eb25ec2568015002600448c68d57139e2e4c4bf8cc10c7e01dc018802f18c641a489c81ef1316053407890990cea3ddc4a78075132e305c4cd917f12423ec41fb841312ee0cc478c90e712d53ec603b906900e600447d8909582f618e203ac013002200544bd84ad1aae1d44660807720d200c401781ef029a426433a8f77129e16cc03a8fb112ee0cc459890cb20671c444124fb180ee10f48054075907612b42d985d10026004400a894f01b233040c9807700ea01cc1fb8427108a10f46cf87b5126e08747d84f778c7e01cc018801500260044019882b06ce10344cb817b0c924252631c97b095a00540098011231a273c3a88b9312fe330431f85b30ba201dc03a80310066252430a916301be25bc4158367081a265c1fb8c63108a1e9c886898b04b61cfc15c879e972725ec25689cf0ea200540098011231a260c03b89610062009401991951eee25248cb899b211a261c819896f10560d9c4cb83f7108a45dc42387b50c921974035892112561a6c8bc8b930bdd40ce4c385d7095a0054009801101be40cc2e880f10b6a4492846c4ad12c2256400a8013004a00448cc89971056253c06f90810baa17442a88655103e4234596519780ee01cc2248389070e046c8cb81f110da11ec13f90cca33300c400a8013002200cc32990431e660d9c06f894ea32f453403b519592f6273c3a88015002600448c6898300ee465c1c4838701e2046c08989490c2e1b1c8ca8bbb133546562eb84ad00e600c400a8013002200cc819896f10560d9c206899707ee05ec6319195108a02943d391178626445a819c4ad1aae01dc1b48961004a037c84085d50ba204bc2a8881f0b7245440c78b2d2066087c57a519792f612b400a8013002201dc0398429087a1114223844902f602944cd88630cea46544cb882b129e465c49086390cc6450430b51978b6a19ec2e8898701be17fc4b35195802a004c0088c63174624848c9c5b5232319242e6517f8b7645fa8c6d089139d458e03b8011070e0e2c223811ea11325ec00a8011002620a44a784ad211142fe10e8d4f10422cb24e7c97b002a004c00889cf132620a44a78839095a42fc4c38dd30bfa25245d2897ea17f12b40088013002a209c4cb82ef126e355c32985cd0026004400a8829129e208c2d98eab0046458c4b349cf939e25ec3af882f12c225640188015002600940088033231a25bc4158367081a265c1fb904322ee211c32e8845193612b44c390bf0f4e1ed44a985d11902464449e86fb1f2644e44128215129202fc025917315e1464603b807500261f743a3879f04b60ae28c6c97b1aae1d7c256918ca31f1f2c430518d843a005400980111e2e1c847c987a70dfa262c4a987dd1ad21d1c25d823309e209c48c5c5950632205a8c4c4a10dfe1c828c3c959004a0cd48c2c33315e1460e2ca8510a30300d401780150b5e42bc28888130b1e1f74274517f8d1617828bec5a7102545ee79e897ea2f304ac2ce48ab8b8e209405f81f9115545de3d9865b109545d6449804ca2e712fc2795171a0b625228b7c0f1025d45b60788429071145ae2dd86770bc1458e03b86051eed450603b843d12ee261c8b18006a19b004c8669140a2d316440525167895a45963298cc09aaf004c00880151aae264c414894f22ca24dc1cf821d12ce3fec6e989871abe194c7a8897aa2cb355c4c98775072241ea8afc53722bb1f843ce4d579aae261c8ae896722be0e440098011002a00cc0188367129e0e844b58c0722c701dc8348073002a004c0088429089210f4222899b02f602944318bd910c219ec011892102262e8c1c5898f04a61f2c49e515fa2ba259c1c88015002600448af894f074225ac8218997082625dc19890e7a2c601dc017803308c2439c1c2828aa2c701dc00a80130022367c1c4893d02261bec4bf91618b6620928afc3f7002a004c008882b2256265a8aec39100620054009801100660e8c4b7882b06ce265c821c3f72255355e417839100ee01d4018802f002a004c00880332086) (ReplayFast.packedGroup 6 0x42263fd9083889621b283dc9eb0032005c00d89a6a0f30cb440e504b805a00ac3925019a2660ce44434fd38e22413a5ebc42f15b62f5c1ba4fad93be006400d801712913dce1978be49eb72a5c7d98a729eb312047e940118022412a793c011203139f60088f729cd300447ac4e6780223c9a72fc0111eb5393e0088e689c8f004473e409b8022026a706c0111c8d374e0088e668133004404c40438022010a04ec0110139011600880449b43004472f40478022011a4e3c011138d36460088d909a7300446d04d118022383261cc01118712b9e0088ae696db00445b64afd80222bf203fc01100fd2bee0088afa8f8300443e04cc3816e02cc6614cdf8d16217a644c19b02f52ba60cf8478939f068c0f8499b872e337a4c9c3e303fa09124c7c4af094e2ba20ffc821017e217c43087330e6a12040ff82fb2205261e3ee874892f72d344bbc4c712d71494249492f8df601dc03982ef125d25862d787690a2125662f185790bc101ce59589af00e524be7738acf04e20b3c57a42ef84763d3c39a427f81f217840d9812e814b1784644812e80ef086c039c21515d500d62d985d1043a00bc253835906ba208419a90d90e3e221c16a889c80670ec421e8d9e806300440228043065e0cc44d38d73125900be10b833306b10096224801587620e32009c0fb025d004603b803100220ec413f40118026004400a82ef0066266c0398d11130600c443d89870b5e00bc49e87530df625ac2eb8937004a426425d8e5d0e661bbc42b86630bbe16d449040258026004400a82ef0066266c0398d11130620ac4a7802f127a0e84440821d1f26153c43d8987006225ac4b080250c12252406f84a706b20d748c390d905aa3202017c2ef222201dc4b58033133600c41778073006a00bc00a8013002221ec4c385af0ed220ac288894f09b216cc49787e90fba1d0c052898f088e1bf41c7882503920cc44b1892c925f004c008801505de00cc4cd80731056253c43d8987006216bc6d28813065a1e9c3dc8937216e263a019c077215625dc03b896b0bae00540098011130e34444c1899307660ec460b84491c8a21b41c787ed04bd00c64bd8015002600444b584ad0b660bbc03b80310ba220ac1d99135129d00c600a8013002234444c1899312d612b42d982ef1056273c4a7899b22e2004c008801505de20ac4a78987006200bc0f7814d01e200cc4978936806701dc0178033065a0a2c1c2847a925f005400980111a22260c3af896b095a16cc177883b12b2009410e83a11e2e462459690bf10421c0406c80e1111242cc497855122fe197a4c9c07310f6264a688c82705dd264e4e7899a92df037c85f42ef8022004c00a899700e601dc4b7899b10ee21e44c98987076a0bbc6e98829126e25244a7839f01be42fc4a8898b8c0e3d824b7c96f130e25de84e807692df01dc2248011002600544cb807310fa264c1da82ef070e262c1c4496b80e601dc00a80130022008c4b5898712de265c43e88791326266c1da84491a22425a4b7c011002a004c011896b130e01cc03b8827130621ec4cd8c170d7241e4841496b80e601dc0178015002600440199005129225bc4b583b1065a0bbc83d827f0516260c3b5897b049e24f437d8d11014a1a8c69c8429087a11244bb899b10ee265c415894f0662037c41285b518d6437449087a71e8134e60098015002201dc4b7896b076234440178033065a0a2c12782ef130601cc69c899710ee266c83c909a9a73004c00a801100ee25bc4b583b1065a11ec0eb838901e200bc1778983200a2524415894f0746393a688c077088e25ce08d838892df0054008801304ce25bc4c189731a72266a4b9c0770d4a11244b98d1120f221c269cc0150022004c0178077200a25241d2876100e621dc4cb882b129e087406f835906ba208441183310e3e0b547d6497380ee1a9469c496f80ee17f44b983b5211220e24b3c775107101ce03b807312de0ecc4b350c38fe6430a8b1c7ef10d94566493915780963c7489884f29aaf194c36c496f80e601dc6ab83ab12dd45060e4811ea273200437a51258ed62f6a6abc0731aae01dc00a80130022037c1da83b1130624dc3b0821d06b20d74410882306621c7c2e782d510823eb285fc763217d445e262910d8b7619dc2ef50ef89ce17e2873c0f1071d433607c868d199d42be34f886aa13300d40179068a11b1d5c262908b895a3f02834c5af0a1d3ec602591729eef193c4234d2b87ee449a688c0770026027c08d913c98c71a444314b9382360e3a03ac0df06b901ce03b8073133611241c4838700ea262e436886f03a2433203ac27f00e901ce03a807304ff1ddc83d4073802a004c008893700e601d46ab807704fe1dcc3b48983127a1bec5c9894f1376428c49687a7087a0e1c119825f13160c4c18289870b5e20625c9c07300ee00c400a8013002200cc1b383f7108e211464d86490f4e254c490915712fe0e1c2228447014925fe88b825e84ff01cc03a8d5700ee0054009801112fe357c4c1827f125a10f45c98387129e08cc4c59159130d25fe03980751aae01dc00a8013002209fc496843d17ba0e1c078823312fe260c3b08b93129e08744c58271130e0c64857811f03d211ea5c9c031006610341b3498b8ec22584012821d217641246fe8271114223bc18d82f305e22c8a4bfcf610c0e)) (q (ReplayFast.packedGroup 6 0x10a407884731bb20532654c73d13ee35948e48a0b03fe27fc43d8855016602c4037806d076633d4089814d0c062f7406880ed13e627bc00e84ad000e08bc1c485d5195210a43298a0310c2352c5074af99a160cbc78689ea8e7b025c04a80931aca3e748e48a0b03fe27fc43d86810b66333c5ec885f17662be41b781bb05fe0cc439e4af98b6607fc4ff86812392282c43d899f014e2f6442f88250df61bf457c4d51865e02d405980b113360d641fb80d108e635440a651c39aca4724505806f0ea21d844f183c3238632d2690d1c9141602d405887510ec21d4c6904d6583fe20ac50789ff0ca647246b28a0aa3b324543d388529c430cbc71051c983fe27fc8ec8a03104e283c43c91c923a5476646191d9012a024c04b91db07220f041da83c5078e3e744f589e313be0cbc75551db83fe27fc43c80b50166346423d51d98df602dc05a87c91032206c3d391d78ea21dcc62689f2a3ab1e9c8e9c6531085416682f90590a2947462a8854b0db13e063428f80a39f1f2474d51c3a38608ba8e6c6fb0e69472e118820ca3931d9c6a451c7840e08aa8e2c6fb0eae33f28e1c0b501620a5410382929ac70a541498d61840e08ba661c49909cd230e4138a0e8e7b267c05388ec8db700740bd41ff9186283c0ff8cc314261cf46b088770db6182c505473d83fe02dc05980950126025c2d985b513ee1cf44fd85ff0d361bc26b0cd630c7e35828e0c863037617826b0c8c3141e07fc36d860b0c1227cc6618a130bfe27dc05b80b5016638dc33a886318ca10a450184791ac236ba6b1ccc3142607fc36d860b1416230c6b18a0ea3471f2483ac4291645403e32e88469ad7196c25485cc9a2f02cc058806d02ae055406480ec9a07188c4218cf18a321e9c3ce4cc39986403c0ff86db0c1227cc672c4ad1981330e4618a0f016e02cc31f91a30de9324640c8b378f4e36220ffc8c3141e02d483a85d703fe1b6c59b8a0b0c2a21dc5098c9114061da43f28da49923277c0ff88c3141e2cdc5058877142641d436d85d70c2a0254049809719ca1d4468b877713c63474595871d135e085425384af1922448c65e89fb0c7e330a672c1ff1186283c59b8a0b10ee284c36d90750bae185405a8da5185b1f7c6164c6788f20fdc4244b378db641d42d980b7016635ac30386f513e619d46788b3718cd228e05b80b50fca340a0ffc8c3141e07fc50988a30cea02dc05986f50c7e305c4f590750b66277c2e68c7113ce33942f184810b9e211c421854f05aa324419c90c099cb03c407d8be713d5228e0ff8a1320ea16cc4ef80b7016633342f089eb01e2339437a863f114533960ff8a1313be41d44618a0f2346228e6388ce483ff1b6c83a85b313be175c4618a0f133e02dc05a80b3014e257c0ff86f50cea218c42f87c905fe206440d87a70ea233c430a87691a2e1ddc50189e3104a2ecc38f8f9f1102210c8de8ccd0bc20854813809101ea228a678d07513be181c3ba876713e6278c8468a0283ff1b6c83a85d71ad618542d988c3141e18fc4cf80b7016a029c4af85cf0b9a210c67887a71406207440c87511a2e1f240ff8824a37f10d45914699912224e434c51bd81f21a542f0519f8762367a7b2c57d1ec941d64fb9075233e282a8ddc81f0dfe1c0464885d0a0eb277c39e89f71186283c4cf80b70166029c04a809312be025c36d86f5201e17ec33a869b142627cc4fd88770c9216d42e780dd0b9a449c421903b0c46217c43184a905aa06dc2bb90749a6b14e431a4c7b85721e92461c8c31a6a1b6a461c097012a024c461885308423e7420989ef066202d405b8819016e02cc46186f50db621fc3ee8a030df631ec34d916113ed46e628c86349187198c46151b78ebe2cb28dac3a3169f315c06f8b4ea367076436951b1832a0d5a8d7c17907e546b63d4871ea35722d4071414b829603ba8d4c95f014e22744cf91a9046e221a8d4c99f014e257c44e8c81110e22b419982a50409469e311877f10bd46960c59001a002166a8d1c0950126025c329864913fe1a7c4fd51958cea19dc8ca51a182f218ea68ec0b7016a1e9c3d48d1ca33f17f436d500f93ee1a948074d0b865e0cc468589eaa33b373c12e519b81a2173a678c72719e13eae1998faa9b9b217c3e485b31b9a177a8ccc15702aa03240914d4f8742353a8cbc7a7102d465631a89faa31b1c844108358a30f145482c8516a30310f48c0819915b9460603c843d07560d9c1c383ed07de082c0cb822b04f611ca8bdc32d1029176e41185daa2ef29745408ca714f545ce1c59143071145c600f80eaa26b0adc3d14ead882a105c03f4af985fe1a0479e85b303763ab42ef47978f2e0b9c57c8d38a0e73fdc2ef85e50faa207c2de85bf20e5444630880550a213bde2b281a900fd387e2e08ef68e9b16bc3b489eb09b617ec70f9135222212dc62385630e9a45a483d86a70de2070c2fb51698fce1a8c2c9474d8fd21d341828816a26b27ac3b484db0bf616bc70f8c33222300843a285ef0e961fa479351038c4640ec4318577036e02f40c282ff113e22a456788c7110e3a4c0b190dd867a20926e0c67b1b7e173425784ad2076218c13686cf036e0bfc6e04e9d8c56188c0db81891d3942fe3b5909d84a21d1a650c7b31941426e1fe84030872238464050999dca1b3c3698597031a2bda84bc6b921c9) (q (ReplayFast.packedGroup 6 0x2d404a8093012e332c503807114062cec3f2876b1032278c3d3882b21523e72038c07513e61c9c0368a131996281c37e8915016e02d405880950126025c038882b10fe3e744ef84bb0166134c39984b70f92145c40c87770f4e10ea4efc0b7016214542878777093a34244f1407580da284c6658a070dfa01d44ef80950126025c415887f1f3a345c596821d18fd27ae0368d1d1425268e31983ee92bf1f7c053c44310d901d64af891500da284c4af80a714061bec4138a0b1a7a1d4c66580b70162268c4f980750e3a21fc24e85170eee278c4408cea80eb025404980970f4e317c429877710560fdc4f18f9d043a01d24d1c95f014e280c37d8827141634f404a8093012e31ac25687a710a620ac1fb8b4f1f39257e0538a030df601b45098a0f12be34748eb899f80da284c05b80b5185a206a4afc06d1426282c68e81ff18dd10ee44089e2816727dc2d984bb03fe27fc04a8093012e27dc27485df09324652053c0a713e61da405941d99bd21732059c0b3014e27cc0368a13024a1f940ec42c3804212da0ecc1ff016e02c4038874517a2135430984b70a2d04a61978378816701b44518a12814f01b450988a314161f9405981ff13fe029c05b80b5103620643b587a713c60e940258275043631ac2568f1f237502ce0368a130ebe228c50540a780da284c11980a70ea22dfa053c9a313d602cc0ff89ff025227cc11989ef0e9e1d1c25d876b0ece278c50582350472012c27a84f30b2e166425080a703b204ca053c99f014e257c07b80f315a107660ff89ff009601b44cf80a712be07640ed8acf01222bd4441890d043603cc19d8e7502620ddc16682c3017a0f8421d4af98e0207d438f49ef80da1f9450949e7804213924d1c06d2156284a4c9c3311d551cf62248c3c89df1dac149412980da284c119806e81670e541ce8cd313cd01be3f28c0880db025404980972392282c6b28f9d00da1d443a98d212386280c4f589df18e60cbc67f806d2386277c69089eb2392282c3af89f30ea6280c3b089e30ea202dc05a80b1041e32d4147823315fe03ec4fb8bd109b61f7443f851480db025c04a80931aca3e748e48a0b0e7a277c1d1806d13c60874037882319fd01be0378a03012e02540498d651f3a01b44f1821d2392282c0ff89ff10f6267c053895f0166283c6fe90492176411c44e812910420cd485188872312268c4f9412992be029c8e48a0b012e02540498d651f3a07fc4ff873d13be0e8c43d80b3141e41246fe806d13c642ec44e9047043a267c1ac882501a6443a059d1c91416025c04a80931aca3e7403689e3043a1cf44ef83a319fe47245058097012a024c6b28f9d03fe27fc43d885500da001c4f78413016a02cc685847880df47245058097012a024c6b28f9d03fe27fc43d885500da001c4f789e311021e9c0378a0f122a023e209885280df01bc04b8095012635947ce806d13c6220410e91c914163e4c2a786fb0e7a277c0ff89ff10f6267c053895f1bfa41248238825190201ac19a8af1125612048c487330faa3bd42cd81d90d0e1b5a037c097012a024c6b28f9d00da278c440821d2392282c7c9854f0e7a277c1d186fb05de07fc4ff887b10aa001c411848506aa0d641fb82d501b6034c8d491d90f52283a036c097012a024c6b28f9d2392282c0ff89ff10f6267c053895f011e0f346fa84ef0252264c4f5806d141e3f346a588a480db0ec439380b5016601b4431842908f501b648a81ff13fe02d40588095012601bc03680970cea1a0433d89f713f618e431a817b003a046411785f30bf20a542808cc293274724505808f012e02540498d651f3a0cc409486fb104a07fc4ff887b09de1cf44ef83a3191637d44cf80a7085e392456d83771d0e19ec6fc87cb18fa2b3c2428bb711c61c847cc902f07c504a60ff89ff2392282c43d808f09de1cf44ef8097012a024c6b28f9d0746322c6fa833104ce267c0538a03025227ac2178e4915b60ddc743867b1bf22b3c4548bb711ba3e644c94129816a02c409444ef83fe27fc05a80b10d0a2fcc7248a0313d604a63b58c42811f025c04a80931aca3e748e48a0b0e7a277c0ff89ff10f602d405980a712be27bc63a8a0f1bfa4124277808d011e1a145de8bc904da2fcc42f84290cae280c3e4857b114224343b584391a92365c42289f707ee2f44239874713e608cc7d1812915fd13be8e48a0b012e02540498d651f3a07fc4ff873d13be0e8c43d8c75141e41246fe8267133e029c4af8cf50f6601ac4508af51256237c65489eb076210f457c8d9f07ee280c7e98d4b159e076434386d710c6166c7ca84ef09da1c8439b82170485352e3eb8b2305f64732654c3a3133e029c6544cf583fe27fc43d8dfd0746267c053895f108a210c1fb865715f22bd44f58ca9865e44045678df9237d31d639e89df016a02cc2098af913d611e404b8095012635947ce832f2392282c1d18915016a02c4214837510a608cc3d38cff01be083c8408c75051d2be605a80b3076210f4239473d812e02540498d651f3a1cf44fb8af9024a472450581ff13fe21ec4cf80a712be32a44f583971bee33d41e189e3043a0d6407080d90306209474988bb119604140ee878517922b3a67ad1c91416025c04a80931aca3e741cb873d13ee2be405a80b301623544107821d13c60a2c119837506f2) (ReplayFast.packedGroup 6 0x3e7403f894f05661e5c3cf83151cde0b941f652039052209c52c8b9b1ade1df4901863f16a620a44138a590c92293c31a85191641480e4148b5310d6296c52a85d7104e29643e58a530ece1d14901863f0c92293c31a8587093214f427285ab0c0e1bba901c8291736209c6b78a58a4030cdc52451ff898a31ca8fec82916a621ac52d8b9b10c610a48fd479780da14e4298817102f201fc3cb809aa3f701b44148d391492392452383b5070e0c2c182847508f6068457d51f98f3e29528f3c44b1f392d4e33a882916a6294c8f3877319de292a8f8c69d1f39479e5cd867523ce20a45a98a53104e29648f891ef064a204c3d391f923f63e728fcc69d23f147ee414882714b21e9c5cd86a123f3293c8fbc649108547d61ec83ef149147ce3e591c4a3df16cc40d877323dd47c62d985af23df31945254b53a3ce19d42d98b52a3db218c42f862305fe15dc62551e78cea20a48f391bb14b534f669e8a48a3cf1f245cd885ea377164435587ed1f392e6e2eb882923c2479c5258b9b23d216447ce87e9237547ae2d983b5078e291c6668a16a37701b430387730b5e3d841e383c500aa41625cdc06d0c0e071c5cd8c0f0ee616bc7b083c7237547a6414806d0c0e1dcc7b08da5078e0f1419280551cfe3e728f3d1e10cea20a42d9882714b2479c6778a5316a72ccc5a951e7895a19d42d991e718ca294a8f3c5910fd23e7435091e5949e478e3248cc09ca31bf47284b9b83a6071c5cd51e180da20a44138a59237e292c8c491d914a61d9c3a391e10ec628bc8bd83c5065a093441c881b0c161bb402b847d052a0ba411751e19052209c52c91bf1496476452991890ece1d1425685b30bae47242e686fd0c7e192452a8a4f0c6a477e29b91dd8a7213928ecc4ad0b661bec8ebc75523931c7441e85cca31320a48df8a4b0f9246248ec91c90b2a20248eb8829237e292c25687e91f3a07a423d83c7078a285c51787631e3947260368829237e292c25691c91066182c41b805723ba07a48e186f4a3bb292c8ec87c91f3a35943f483090526294c61391db898a2f8a8ecc7c90fce475e8d48a52a39312b437791c38c7e33028dfc06d0ee616bc3038f610dde0f1c1e291bb80aa417c28a849518654626414831523123e742238441148e292419b88290b6643c452a87dd17ca294a8c4c7c90fce16145299189149646a626291958eaa2f8a8c4c6071ec2450623386f6a21f0c5441489330fca1fac6ba8f9d08ae116c864ca49217f320c52350bb94920cdc52350a98aae14f284dc6770d9d419e10e8a32a0bb18f431a819d02f5406603c86729f9b03340bd4fc580da21bc732886a9cfb01b400b8e7c9eff194c3248aa09deb16dc10b8aec9d63311c31e8635033a15843394e45849e0e1a69cc06d056a34e2507c8271d622acc55d86fb141a27544148a59141e21b443785910fda19d477a8e97153a07440e386b5039a16cc554864119de2a3c7bf8e4518c232f46608f4314560344070898f0c1a0d541c881509c8b209c74b81cd03a220a452c832f066229b453f8e4507123ef61dc83f50416097a7bfc5b307ee0fbc7658a7e941f209c4148a59105e1124507844d08963a5c3f58f7f10d53e8e2268e969f3f1bec8b04f7f8d6e2a747a2c5b31ee53c7e22c8ef09e271adc3fac7f510d53bd6413886f1ca61ae474b4ef18fee21b2773c6b71d83135c2f74eb1904e2aec7588ec110d60c5422687eb1d2d3b064138e67153a16cc37d882914b21aa40e98e9708b211546bd88249d63209c436886f0d521aac3f68e9780da006400d8017132d39160368675104e2a742d98abb070e0e3c1dc8837106a0eec02a8e4518ca007c5478e8189d239d628985150ab612da733cbbb00da17f435285f310d617bc732c1cf163d394e35b886e9bd3014c14a4dd980a60a4a6b2c3131405354608d85f2940701b45014d4980da1ae47408019002e41ec0228043071d34f60ac83f49a4321e47bf49c38eae270a5ebc33717ad34762d98eb080b30d0c02c4c578746315a661c3431985345e3be8e529a171eb48334cf58b763a5a675c82120313386202909a80b3099c02c4077805601da4c7c02b131d334e01f905c999700ac7894cc390aa001a65ac03d1dcd32ce1988fc4995302ac7de4c7f93123bc24d7c757135d12462488ec098fb16447324c758eca39d2639c703196531be3ab8f9e98bf1fa485f4b51807e2d42616c7ef0e9d0b261d890c884070b24101456b861615aa608c587198530260668f44979712742864bc980da006400b801b12792dfe43587670b1a1d125a7cc1114252cee26c8e6295ff03348a04a1380da005c00d8019138d283e536882714d5282e52082531571281e0368bca9407006473349ff95923cf454e49f78ca631824f9c33706f127be1d58449070d27ae19b8b4493c710bc74349df81a217524cfc8470da60b548a89098918719ec451c6430d9d10ee08983af0715025e43c8842812b037c1ca835681271a145f9407189e21b24632406d918601c40368a13012a024c04b89df13c63e74451899f0eea10ec50149e3905201c24efc82700e1230e03889eb11852456104822a90ff12b40ffc20f016f175405ac0d106cd02ce15b879e80e3282c0368a1319c2282c0388a0f03fe27fc43e89eb03fe474c4ff40b184960e1a03ac01d01d901c60368a13016e)))) (q (q (ReplayFast.packedGroup 6 0x209c52c83510c0217cc2f784d724461e6c9178f9c8f3701b430088290ee62d4c2f784d709a6488c3cd8b7f14aa1f8c3cf87a50f7a1eec29d8b8114921e5c00883f2970320a45bf8a550c021dcc5a985ef09ae134c911879b0fc61e943cf87bb0a76209c52c8b81227618e25c0c06d10522d4c5bf8a55126618043f1879f1a221e942f784d709a61eec29d8b810f7a17cc0668c091b420954106823107723d825c0c829246218e46ea8197245a2e0400352318cca068c0d38007245b0f2470c479b90522dfc52a879b24623e74181922d0f322052918cb530be620a44138a59245f0724421863f0c9218e4527522d90522d4c413922714b11e6e5a9882916fe29544138a590f36489e9028842a4472d4c30085ef09a6135c2f9882916fe29544998a5b0f4e488c3ce87a30f921f8c7ce811b022e291c6d082b7244d488e9118b530c0217bc26b85f310522dfc52a893314b61f243f1879b1f3a046c0e481cf148e0fd4913cadb1491488e036882916fe29543d3879f104e29643da87b316a618042f784d309ae17cc3b986fb13ca25b44d68813102a16ac18182d70a7601fc7ce818102d6046c08b81cf190200445238da107de07cc5248f0719050d46036882914a62d4c525875524461e9c9139225106620dc302805706a230442fc922d10263d562bf8f54a45b20a43aa8b7f14aa1bec4f2896d0f921f8c3f08f9d0e6647340d5811b098612fc523913316250d464148b7f14aa2d4c37d879d0f461f243f187e112b63e7439991cd097608cc2fc829102360d4451752259052292c529875516fe29545a986fb244948ae2e692298b6a293a913c82914a6292c3aa8b7f14aa2d4c37d85fd244b17bc25d8c111ab1488e414922194a63624525521d8df61c72908c42f148d482e217833706f947a61da8e6696a720a45a9882714b22dfc52a87e323d229443e486750fbe296c8fdc87910bd443e0038a489ccf07440e9838896a720a45bf8a5516a61e9c3ce921d0b1247ec7ce81d11cce291c87bc3b50711399e88788291cce296c33a90f72403392452450f790522dfc52a8b530f4e1e742c491fb1f3a0734887921d104e296490590f6a3f7443c4148b530f4e48747338a5b0cea2dfc8fd8a54a21f20a44138a5916a61e9c90e8b7f14aa1e7c7338a5b10f229448f4830323de205441a847a96a720a44138a591cce296c9058b7f14aa2d4c526910f10f229448f4869b064a293c8f78c671a7a11145298a470df62ca421f920098cf20a44138c6714b147be03686e503da344440c5111849e30f25a9c829104e29647338a5b24162d4c9084e6790522dfc52a886d23de292c90e87bb244201b43b981d31cce20a45bf8a550886112c7ce858d0b0638b463e8465065a008441c84b70c1a4442910c82903a61adc8f3521f8b6616d452686af149d48760e9882916fe29543ce879f0b12483e1868f9ca3df20a44368d3d14a6074c33a8b7f14aa33bc52686b71f3a0c348f5cb370f3d443e9058829104e210c52c4d3d8ece48225bfc8291a7a443c9058675104e29643d4920f149a2dfc2c887ed10d23e740e3884907ee47ac23b4b7f9052483c5268d3d221e21b40e991e700da20a469e910f0cea1df4413858d0b062dfc5298cef23de292c3b9881305c6418c03f85630a1a1444306832d00a9483e4148d3d221e1adc35c8f9d23c31fb4841510f905234f4435886f0fca1fac3f68f9d221e073c0e585b30b6a293452785f30bf218f48c4c601182134f6414882714b2296c69e921b14a134f6414920f149a462469e882714b216bc30391e1243e1bba907d189241e34f441486010be617bc26b8f9d038648745c08a50a31320a44138a590f521bf452584ad2312294c901c7550e3946264148a4b095a483c69e8767243a29448c48b9b149a2fac2fe8f9d0bde20e40f484bb078a1bdc51785950ec613c28c4c8291a7a48845269189240548864148767241e34f44138a5917d617f47ce85f303861bcc90fc63f1add48764148a5b104e296490dc7a9242948661268290a42f045c0ba80cea41f20a452d882714b21ea49078a51242b194c04b520f9a7a20a490787c90fd2294c90a8a4b232a12ec2628e3f1499485669e91bea41f20a469e8a5b0efa480c52685fd0bde12ec9078a530f96465452585af0dde1dcc036881b10260c7c61c520f9052209c52c87a90dfa317c74d8a2f1496483625687630e3934f6036882914b61df4413920f1a7a1f2c52987670e8e1d14904920d013e317c61f830b060a485440a881b0abe418c372807f05d211e290ac58d1052296c4138a5914a21b0c360887909c2001c4a78bef14914836414920b104e483452c5211812e294269ed20b1052209c52c8d3d241b48448f4c82916a6483452686a31f3934f6907920b1052209c52c87a9013e35bc43c8a5116a647a45268a4b0d36293c69e8d8914a534f63b3874724120c2c69e521384b61d1a907d20b1052209c52c920f2423294443c8d6ea41f16443e4882916a648345268f9d0d360c3c18a8a4f1a7b20a42da920b0cea209c52c87a90dfa27944b689ad1d7a34f481d520b9052209c52c8653241548364148b530d4e2932733c8291cce2d4c526520b94a219245a98a4f0d362932904c1d30e8e1d14903c58d140d4816414882714b218fc3248635149d1e5e036817902e205dc29b85310a72) (ReplayFast.packedGroup 6 0x295c8f2886f10da164490f87c90fda1f7c3f28f9d14a635d40e881cd0ea60fbc52490bf23cf3de41c751e585ea296c224844d0886112c5238a491f3a0cdc3f58b19243e16243ce91d5a1e2295239fc44d23cd15ce36f847885eb0a1c52b887710f62964528806314a61bec39f8d5905ea214c31f8663149e16d48ea84670ae6216c412903b02b247d28eac06d0e7e018c52982f510a636441958479085215ce036873f00c6294c17a88530cc6293c2da8d91065618fc1438a570ea61bec4f2896d104a2d4c2e784ad094e02fc52585af173620743e48777239a219c51786910d1e32d217ac06d050e295c3a986fb13ca25b44d687a70f722b9c4268a55030207b43e5878d0f1e324c6358b2b239a1ccc52581f5058a0bd42b98c0f0c1217ec57a8c81142e29345678f0723793566036873f00c6294c6ac867523aa214c3dc8ae714aa07b43e58d4108ed47560368d910dbe440e195847c9ab31cfc6ac806d15ce21340f686f5101e11f26acc06d0e7e214c3318d91149e0cac23e910308ea1ba4375842917361f2458f85ef149a2dfe34588668e7f01b41438a5700c6294c3a9841310a2213c5b68a490b5a1cfc0f4846308de11b440c87c916fe356452383871ef308cc8e64d598df60cdc21788251e8248a25bfc7c90cea16446b28387148e10bc433473f80da104c5248b6d0b5a213c428828714ae018c52987530dea1be433a873f10321f242c88f7908be47344338d5904662dfa7bcc47b22060c547ce473f80da2db42d688510df21bd42098a49109e0a1c52986fb064a0cb42358f79149a16cc85f8e671f3a16442c483510ace14243bd406380da018c3f487dd0fce29547ce86fd03d21cfc19588031012364442986f5082611ac7bc8e671492293452391958b66320a39fc0630fd21f9c7ce81e922061cfc52587690b5e2074427884d08f2074c37a510380da07a423e847b10a22db40e98e0e8e7f01b41438a570ebe12b403187e90fce3e740f487dd14aa1bf43e4871d0f4e2d4c429841316da117c52485ad0dea207433a81d10e7e219c5bfc38f2421018e1438a5700c61da45258b7f0f4e1ee452a90598dfa31aa5bfc28700c61da452584ad16fe2e6c3b58ba11032214c192846f08d61bd437c8d591ef2293430a85b3202e05327bcc6a30d4e3e726acc67501e217a46678a4c973701b442690371b212dfe036880b0b5a2db44298b538c7e198c915406380da0a1c52b83510f4e2b9c42681ed00c61ee45268a550b661bf45a985af18d6292a5a9c74509761bd433a85de80c70d443d38745050e295c5f58e9b09c2292c256875f00c61e6e7268a5486a301b440a8813065616b46c88b6d10a5018e03687b90f3a204c2a9853b16da018a143c829104e29645bf8a5516a624cc52d82870ece35a425d835110f21e6c5288a4d0bfa46fc41c8a4b078e0f142568a17145e1e5e3b18fc0822f045c04c435190520a1c3b38b7f14aa1f743a3882714b21e5c409881b0f4e0c141a88f9d1736210a1a8c06d10522dfc52a82870fba1d9c3cb88131a221ef41a887471ad22d4c4998a5b1ab2293c0b5863d0c72004424c87990cca069c1f98a5114921a045269217013209340034d598d1619ec5268a510bfa078c37b479790522d4c4138a590f2e1e9c913806d10522dfc52a87bb1a220a1c3b38d690b022d4c24c853b1ab218e40b5816f1f3a30fc4a74d5990521e9c413913b14b11e5e0368829050e1d9c5bf8a551ad216043ee874716a61e743cf88150932154c185820b05ae15ac29d8f9d013201fc3cb86390022069c1f78b33839e033a1a8c829050e1d9c5bf8a550fba0d445268beb1d362ccc2fe8f791052209c52c8351149a2ccc2fe91d514a1319e3d3859510252cce0368b3310520d445268b7f14aa0a1c3ee87671ad213845a9893314b617cc08d8117039e291c6d08e4724012cce14388290ece0d445268beb16fe29543ee874716a624cc52d8a071f3a34e412d8a491c92291a1a8c82916fe29542d982870ece2ccc6b4428790520d445268b7f14aa2d4c4998a5b050e209c52c896d13ca294c3cd89ab0f922f6421486810ca616cc37d89ad104a330465e8843108e129c88187a707ee0f3c527879d14921e5c1f74b819dba206a143c06d06a220a45a98b7f14aa29445c08a4b0ee6181c2d788390dde1bdc0d18d11102620743f187e11f3a079c82c806d050e01525c0c82914a2294c5c08c671f3a06ac6c48829104e29641a88a4d095a1e9c6ac919523c935664148351149a294c262875516fe295437d8d58a32b20a44138a590f6a1ecc5298b7f14aa2d4c4998a5b06a229343cd8f6313ca25b44d68cc10c7e197431c8c810f2e22945248e3188622f3a633c82906a229345298b7f14aa2d4c4998a5b0fc233bc6c4868b0f4e38c45274b9b96a620a45bf8a55104e296432492050a6e293a5c0c82914a62dfc52a8b531266296c1a88a4d0f363d8c4f289ad05da1f8c8fe868b0d2a22948f5806d1052293c5bf8a550fc6294c4138a5913ca25b41548d890f4e1ecc3da879d190214c40c0807e8f3720a45bf8a5516a624cc52d882714b22e6c43c8a5086a301b44148b7f14aa2d4c4998a5b14a6209c52c835110f229442fe91bf0be617bc9128a4b097630443d38d11240a46540f687c90dee1bcc3d285a7101e06a46338c1f241d0d464148b5314a6)) (q (ReplayFast.packedGroup 6 0x492e172822ea4930edc7714f8d80da006c7c64d7980da1acc35a8d78a48f21b46b2838ea48b41844108378a487299411e8aac9d5b01b4756524185d20b9c1b3523f8b66173c3698f870316049c0ee80e31166232a91ec87b0d0216cc32989ab1bfa1b4c630826d10c6454417f8ca8a477194c6b7523980da1f043cf52378bde17e4301811c9f1f01b400d8f8e9ccb01b41c5874b1cca1d1a91ac19d0e7d48b6064811c9c23074c70852178f461e7418782b8a41f01b400c8017003624b28f8c30d0571418611e906092cf0f144b351eb8b0e126429d515d8cca18e27e6c0210a6a0aea6efc06d0a6201fc6e0c66516a705ac31c4b4b8ee22d2a49ac119071d225e32085b51b811cfe0e48fcc80c742fc1438a5713ca25b44d684290e7e296c44b85691bbe16242c5858700c629342fc85ef16a6295429b8a4f0b6a2184431867b0d2229442fd85ff1496285c25685cd0c9645743a78a530df61f5c63591b705a624d28aec0f1085208cc1c28a47073a0dea5a9c8971bbe16242c38063149a17e4078858b050e295c39f8a5b085242fc8c78a530e9e1d1411983850ed6291c748837a80c7225c6ef8b530e7e296c21490bf1762293c29b8a55231e2f64529806314a1377e5a988970e7e296c21490bf23d647c45278ddf0b1e16343ce863514aa198c8c78a5114a62f642718a4c9bbf47ac44b873f14b610a485f8ddf14a6463c8ae8a549bbf483c52685b323e2293c44b873f14b610a485f87e71cc6292c25688630b9a19d46ef520f80da47c452791eb16a6225c050828714ae1cfc52d8429217e1ab431a8c230c7a214457e83eb0f4629548c788610dfa294c3e48e630e8a164c5258811236e083c17551f1a3d6225c39f8a5b085242fc5d8886110c629343e4867b0f3a294452a918f14a645a627185a722d147ae44b873f14b610a485f91eb23e21f249078a4f10c619d433d85930b4e2942907cb53109a1cfc52d8429217e2fb431a51f18e7e296c21490bf10c147ae5a9884d0f4e225c39f8a5b085242fc1438a570b1a18d45278bb1149a138c26b8a5314963cb637d8c6a97871e9c8fb4897850e20b40368bc30f4e225c9168a4d1e5a292c39f8a5b085242fc25691eb0b9a175443088630b6a03443e48675149e47c47ce81cf0396483c90b85f90c7a155c57e84990a7a3cbc4a751f1912e1cfc52d828714ae10a485f8f2d149647ac431868710c21f243af84ad0b9a17540c185b70b7209b45e187a713ca25b44d682ed061a2b3c3cf888314aa08548c78a2f18be294a8f5cbc30f4e225c39f8a5b085242fc4f2896d135a18fc3208a4f241e3e741768315061a47c43cf8f1514aa21843e888630d0e2b3a5e1c897050e295c7968a4b0e7e296c21490bf0ebe12b463581d90df618fc320886110c6294c52787c90d92483c9188a071785225e143882d00da48d444b8a4f14a23cb4525828714ae198c907875f1e7231ac7ce8a07041e1bf437d8315061a083452a8a5323d61e7c3d2874f0f8212640b7894ea46b225c5278a511e5a292c39f8a5b085242fc1438a570f4e2d4c331920f1f3a281c18a830d060e1e7c52a918f14a61d3c25d88190b2a48c25a9c2871059225e52882871e5a292c39f8a5b085242fc5d88863149a19d444b8f9d039e07142fc84bb105a0a1c52b84ad24622d4c2ca86f4a4631d7c25684f0912f1cfc52d828714ae10a485f88630d2221843e48bbd0b6a2ec47968a4b13ca25b44d682ed061a2b3c4548897168e1d7c25685cd0ba2192c49a91f11e7231ac10d86ff0df63a4c26780d523f3013427951f18f4e1eb48fc51eb8c721cfc52d8429217e2fb2796cf2d149a47c49168a510e7e296c21490bf1762293c1438a570f920c545918f9d23d629640e586630c7147c6143882d1e5a29349168a510e7e296c21490bf1762293c3319231246a29543cf830d1f3a47ac8f85235a31e294c919c7690b5e204a918c06d0e7e296c21490bf1e5a29345d88a4f245a294433188630cea18e42d78ae7032e1bd2917c17107e548b639f8a5b085242fc5ec522b80da213457e9227855e1e7a796cf2d244e1cfc52d8429217e3e740e981cf0bf2308426d850114a6351485f873f14b610a48c78a55050e20b43dc8812a44f3cb47ce81d3244d3cb639f8a5b085242fc18a8311061a3cb4529918f14aa1e7c85f873f14b610a48c78a55050e36aa914c75314a5489e0e785f2a44b1ddc28a52238eee39fa5fdc11317f5487e3e58a549bb31ddc6ec5211873a291a907c1d323e3072c31c51eb83a647c239fc4490e7e291a864c0e30b9d1cfe8f58a5521921cfc35b8a4d0d66293c2dd84431492481619b90f0a3d7432439f858910d21e743598a4f0d5229443d390bf1b521ee452c51e7847a08fc11051e583de1bda8ddc8ad1901432643583150fd611347ce50bf850e295c17a8a5b217e296443e8a51237611342258ba71f3942fe17a8a5b23d642fc864886b062a1f7c3f28b191aea3e740e5845708b618e45248a47149e475619b8b28a1930bd452d90bf0892291c90f844314920cdc8f287b923a942fe8f582f514b60a1c52b886f10da164490f87c90fda1f7c3f28f9d1aea294c0e881c70ea6479c8648803217e214c2098a48a19311e420990c8a4031ddc40e51fd852e0baa8fac31f103146ee17a8a5b10de46ec43651eb90a2213417a8a5b050e) (q (ReplayFast.packedGroup 6 0x12d400d86350d5a1a7433a8829269a4dac9d18862a75b4dbc623937f085212743a893950cea4e8496180171d2e3e3443b938aa75321dc4c15395988e18d29b7cc4726fe12743a88adf0036005c74b8905920a254a4e5cc4726fe4e4c9ce939526de272c31a8591103211844295395988e4dfc214849d0ea24ea49b79395139618d49d5c77327414ea66238adf274f18ec4e5c01b002e272c25b53a5866245829d1c879150e2ab46778a94a74319d434e936ca73f083c145537d81964df29cec307062a4e4c40c539b95222af49ccccef153d4e5e5488ac9157a39646c45395896a12e400f89caa727141c2ad84b8a723156c40c538f9cb222029c6c22705d54e2e9c5886315914e2e4318e54a7130ac4106538588aa115c00c5359a6b2008425b8c470ab618d40e98019060e4e129c3c3e70c754e169608818a7070c54186879ea70335d4390537f83a6072c31b537d833205ea9b8d353158e4dc45644cab953e2af46558a90a6f7294443c8a5aa6f32b245609377994a2aea5e6c33117994dd63818734a487490c51d53738b6629ca9b8c87d15694d669ac80a1003a008425b807b02f64dbe623863aa6db4d7c9a98862a6d72b0c68b8ac8a6d335d49b3c7211a2e29549b2c21d147d4d8e33a8d0ea6a74d8c9a98ac4a6c721dc43d8ab2a6c32afc8c78ab8a6bf39545644f839f062afa9aec77309694d6e564934515694d66010849d0ea2311c25a87690eee4d629aad35514b54d3e9a78ac8a6b344d46ba80a30c760fac9ac820d041e1c829acc43d04c54d5e6848a3ca6ab3424522535390f22ac29a8cd17157d4d3e5638a451cb2428c52d534d9576290c62d8a58a6972b2454e868115654d265568681152d4d1e54f916515694d1632985cca6872a6c3408ab0a6831bf4390533f865e2c1299ec41b00fd4cee5898374a6734b0c83d8bc9002e3a5c8268f8d121e247401b88770ea6210c4238bbd1bee352c99bc7b3266b0b5457b53338ac2126a998c07f265f14c46e9532d8f3e1eec688922f9d5a48ba995c1cf03920fd2994c1c9019a048a993cabb0c922a8a992c07b00fa109a991c75323994c86215842d159d4c7e1de8366a63b08ec3e78734a58b07bc2ff83bf258a11f45d7832506564c6c37986f7182616b45d0807f034e055a98dc6a70d464b0a962c3bf0bfe07bc93c841d0b5a23ac37b806d0d4e1a8c961832508f64b1440c52c380324b0a98cc55b0ac21be298bc321262b111423d44ef865a13ba989c85300fa209c5638a910ebe20ac52d82c10c7e27644cc8a110b6216142bf879d15861bf4988c4ad19263bd65968f430baa3bd42e6530f95fa108c334866312c610f40bb847508f20ecc0f8530d8fc21f8c73e530b998217342da8a92a61312c428893078aa6126a90cc2252431304e2d78c12a60b0cfc41253038fde21d2980c22906cd4bfe2f785f309c6044473e4eb382ba3aca97ec6b90d6e280a3fcc25b071e1fe42f68e6ca5f72dbc35b86b90fca21b422c8a12a5f30e143a752f782ee2f2297ac8c102c54bce08992f187660e32977c7ed10d94bb602b828aa5d70c8414552e984a62d2a973c10f07194b9629c879ca5c7138402347f9a5c60e3c49a87f925b2010a971c45b17254b1696092c4a5c335943a552df8e9e1f9c3f48018a5bb046c223838ea573138c223844525714b6e0eb86d6a5b313843a752d787622e4296ac43d07dd4b4e12983b125a31dac96552cf96da214a966c7690e954b2e732919ea5931dac3a552c7860e2062962c1d30b220c54961c0170036255a960c59103a60c5400c52bf823217e295ec447140e0eac22292bb9cfa0e2a95cc01925594ade3f987f11cf94ad63f387e91cf94ace46b889ca56314e490b52af875a367a956c4e109c6005c02352ab8036005c00c8022a5530eb45c852a784b639a42fc52a58fd63592951c5270b26156c24d52a1883e07c294fc89300a14a762b2807ea26313cc89884f6a5370e9494cc04b02614a5e1d2804b04e94a563a3825b169d4a4e3b58748a5231604272528f84b611641c347f98ff21fec73e528d97420552945d241102d377e3508ddea5130f0c0f781509be71f4c6f9528787662f72942c76b20f14a0e226886ca50321ec661527f9b0a21b43f58e7ca4fb182421d81131dc639045fb8a06a4f719243145279883e107403f4ed98b6a3b6293bc6390c6a05c493ac53100fd49ce4d9856aa4e31064705509b8c82426a15ec2db05793b563a38ed50e9518761fe83310c3a31da937c64f15ed49b602a850e85670acc00c526b88c621a437a52698ff621b2933c411081e01fa932c41b083201fa931c43d070d49864308bbd1895497e3f087e3002d49763ce87a3061e1f847c7525b8ea61d8451e4ef78ec2290a036c06d1ded004603680109e4f01b479345c980da1722734c06d1cd1397e0368e5e9c9f01b47274e4780da391a6e9c06d1ba500660368018802f01b400b401b80da006a6c8c06d1b2134460368d10986f01b461b4c3980da30e2573c06d15cd2db60368b6c95fb01b457e405580da015202bc06d00ad2c7e0368b1e80ff01b403f4afb80da2bea3e0c06d0f81496616a90eca4af16dc2dc8b12a4ab01b41f683ef055e05c403f52538ea6087c59582d506a949463b487e709b21d22927c06d1406005c00d8019008e1d22926c6fb0ea61c728d6c6fd2359) (ReplayFast.packedGroup 6 0xbdc151543f94e650d463b543d8d6a0f9c43748a78336229aa1dca5f18ca299a9a2d04d268a3a5aa1cc87d1d2d2ba60d28ae8a86f35fc4fe54358ca62a52a19c47508f20f0c6d952b3a5660882a18c5d103261732a17c33714d539b65098e6d138d50b607f8cd2a8572a7c537906b14594f069e08a5c81930324021542981be00d2a13c653155950963ce830f0f45508e1cb83a31431508653c8e4914cd507654e8a59174a28aaa0cc2230419503e3fb940985521e7aa03c17501314ebe43a86350b1635c29d3c77709694e560f48c0e9a1334249b88006a38b0ff41f0513d885e2c12159c2b30f3d0bd661982f499f70ab43d142f585ea33ec9fd877700f601f42aa94070c76395c85dc01d242d33ee17a83e719f61da485d8c471f7d141e0b581750a0e01fa85dd0bb0f921f8c92f87e11aca4c347c78bc9071e471483d4fe3847a4c8a67dcfe319f61dea85dcc470f39342651993bb1f2629e2283cf2f013113e654e8abb18ca2a3a259cd7b217509561c483870086095473e42f5a74e0f9c24e8751096630cc9ca84b50a12141c3b487771aea12dc623807b0c76395c39f815901720bd434d86f910a607bc41583f708da0e24a048d5909f229f4535842f18f913e674893af1a5a367410e8a3085eb12cc6199395096a142425b8c470c7601ec72b876901724e9c6ba877709f20f9c24e8751227a5024a07882b05ea295c54d8d7b22c10bd69d7800710f60bd46848a3aa81f1cfc2fa5409942226644ec8a81158e2af45228a6f066e08f41cd88250e4216dc64c91cd06ea0854441857b264144f66198c470c7612dc03d8e57003a073439f85f50d86028c89e5073839a4df266cc82b000d12ce9d387512812506425985090a0e1da43bb869b186619d424e935f19b21be40eb81ef20e64d4456250739aea21dc53f899513aa283455d8ac114862a7451587cb074a41cc39091cd10ce131c264826b086632d47c3813499b3127461986a10d3a4d7c6b884b70c7601ec33a93ff064a33629b7cd1726de217a259d3a72812506434d8c330cea0f9c24e8751096601ec2ad941d28421dac6ba935f281e0cb440c87c926a22a3c55d88b91539508634e86a10cea1d443bd935f2716507c00c93a8a83f1fa4a00540d9c9229aa9c5d38b281a5052a0ec69d1ae21a84a0e877b0c761cfc16493fea83b18ec39f93ff2837096c1c75419a8124e9c1f38751096a142427c87690eee506424e8675282d506661984b7188e18ec03d8e570e7e073400e85f50d86028c12f838d27bb0eac9ee5417a6e24d7ca07d40f281a218aa0aca7f085e29b2a06d40b085e5032a09ca7f158a29b454e8a2b066e10bc73d8b089ca321dc7288abea823142428386eea81f29fc55d8ac114da1f2c56d540d9ca229eaa05ca691cee3932a04cc3327294ebe9d78a7aa80f3f8c25985610c69501610e8a58a74f0f9c619886f25de311c35a86b3274d500e3f69401864a2062482c6b30d6a24129ffc01702f54ff661986eea7f344ac55749cb8ed212d21f3c3e713964e862b093598ee612e2434c69d0b250f9e9fc849710d2272c1f38afd26b24e0615787a2a6b30f9c43489cb15fa10642b084b90eee4e4c9fc8495092e00849ac843f206e006c4158591045a18f41f593fc87cf272c2b084b90ed221a49fc8497092a4e4c24e875127423ac431e866502ee0fac1f3807f15de4ff41079380a7fb0bac9ed88070b26006a9d0c86927f2125c24a939327fa12740e993a127062b343f0801aa743074c214875127424f6c00d53fd88aa115c00d86b30fd6164a9fdc77709654d660e99358a76700649d953f99866272a9fbc1cf1cf94fd61cd8b04a58f007c29c92c6a7e7291452d8fd514594fc60038a80a7df318451653ed8cca01fa9f5c5b315394fa6523921f15b54f9e6608a9aa7cb330454f53e381be0e8c9eb53e199822a729d5c0a127554f6653980fb143531f654d8a6b14ae3884514486990d2272c9ec862d27aa074c619802118fa006a9efca7f14da2aec7d98a42a7bb4dc40038a7b14fe4eec8d653ab81461172482ce970036006400b8904a6b302840e58d710c7921a64e58c47272630cc00f935910d218f40e98afd27b6006c2c8903690d3272c2b084b918664e4c6238429093a1d4443493d903a64f6c9d5801aa7b70c1c18a8818a7b3272c6198c47003e4b1e9ac863c90d3007c9ac863d03a621a435992c700354d660ce81cb02f5272e9ac89cb188e1e8c1f5863aa6ff38ec00b535993964d649bf53d786620d5a9bfcc4726fe4f549eb8c7d0c694f5e62393a6a7ab0c543ce53bd961e4ef431a53d380462544677893ca7a32b045368abb194e290a9e7c5f90bde181460453cd90ee2a7455d93cb99de2a3a8bbca7922ee28ca9d4d3710d3a4b0c00d801727523a5a9e4c73f0c6d4f1e81b807e9eb729847ad8a36a78b29f452b833107bd4f0e7bd8964a7834dcc5398ccd14354efe3e58866a77b35c424b809ca777419c524521fa43e294a9dccabf151a2a6c8ff8ab8a76f29bc1cb8a5aa76b2a7c54891db15794ece356801b2763005c6d053af9492419c9a053ad819a047a9a8c87726a14e8e560936f8f962aea9b5c5070ab616c24e5c9cb188e4dbc9b5539d99de2a6a9c3cac30dfa4d52706cda11c194dbe9c38852a6d74d649ce93ad26de311c9bf8429093a1d443b987750ece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a424a8561097214245b6847908ea39c40a085f49637106458d4e519ca20bd4684866315fa15841f38b6d065611e44d18fa09ca30bd4684866315fa518c35986b526d6006c3f691f49a130bd42b08e510ce606a40d1915328c618bc1f3849d26b61abc358937107de34229adc2f50ac239448a994630cea4d6c35986b5270d4d6e24e937126b612e43b494669ca31a6c34f82f50ac2199403f86df0dba518c9fd86a122a618fc1f3849d0ea20c7c40c87c909721ddca349487275e11ec93c83f7072239449f254878d3e19d442f935ea8d30bd42b0866500fe18bc1f39054a2a7518c01082f50c5a0f9c24e8acd15de454ca1287c927f6505c00d81c728d2485c16d82d708f151a635a8675055e2bf49b8885f26b5518e61982f4a8a74f7452c54178d5a1ac400d53fb8d3a1a8400d53dd948640fc51553cd8eda2e829dcc65314c94ed63298aaea75307bc516479b8f36393478b8a3ea6cf0fb41818474a6af2a2c51f8a5512de289a482d26726ae01fa24bc00714fd0bd64828827120a1d9c17a849711561dd424e875126cd4e466778a9ca6cf20a49b3490585ea125c48286349ca3395c7288ac49caf21dc53f8a59268a34b2482c2f5092e007c4828e570c763efc6448852a7174f349d44e57a716241417a8497003e0f9c31d8fbf1cae32249c88197275e4dc29d3c5b315354d8653e936128c629029c5d38b0d3e1acc9b582f5092e3efca01801aa71712741f382f5120a125c7df88ab0c76007c6448e57032e342633a8751275e11dc9c587690eee34241d59416a71711dc3a893a70ed64d7c9ee938aa75f1a7423c832500354e9e3a8877b065a11cc1d8938b26bd24164828413274d4ea6a348ab8a74f214c48253918d661a7c9c3c01b26d6500a9aed48314d94d5e1539452a3970c2c3a751a18fb225147f8515595162adc6778a98a10f21042ea4e9f843a2902482c2f5092e22ac31d81711f7e0f9c416840d07da3a7c18189049d3f008415d801b13460b5c1f649a38b06164440c4905854e0c3c9c8807e91573efc8aa942500350bd69ae83e705ea241445589a3188e272a4d1cdbd10a6268c5878983132e21dc6b88956934736f44d191a11f7e260c4cb809b10fa4ea434f89a091573a7c1f382f5120a22ac4e58555139618cc1fa82af082201fa74fc90505ea0f9c6de88ab120a0bd41f38e9f0fbe268c3ce4e9f8cea3a7c2aa92549d3f46843ce8c5d12ad272e31d83e90f4522ae31a855527f622ac48282f524ee0abc31c81770c6a14dc4e583e7093a0fb458782e51d3e391c73780189d3f421c4a74d718fbe21d2482c2f5011e0bd4a438e9f0c7605c47df9357139635c448288ab07ce1d449b8869d0d360064158832507da103c03f855b10321f246b291cb0eee4ed49dc887715762a745478d0515814d5e9d393af0cea272c6b888ab093a1d449ab9386a91f2afc6e18ab8a77b4ef451e53579aea217c90f872126ae08749dec7cb147d4ebe17a890507ce5234155840f07d94d9e6ba9367268a1c826b8c2f51ae205dc48283e7275e1acc9778018a75f0f9c9d7490593960bd49de86751d3e46847df809b127a254c48289570f96217c04793a8920b0bd49de8e9f2342026c24e8751011e2412a46c6350c7215540b8807ea917010c0228391072e0e344d3548982ee0fd2a43c6350aaa12daa42cabf14aa28fc534821d133550f62c685910e9d5016155820ca7f341ac4d3536f90ee36e29a2d405148547fe15b83f4915730cc455850909692b7e5648abb153a2b048ff8a8e915712d43b984b50ed212dc29f82f5105612d41f38c47234212743a888ab0eee4d1489a8adf26e250f431a8fbf0cea1ab400c82b107da0fdc9af936f27f150f6415849d234212dc29f9345226a4dc49af86350cea519a56fc3e705ea311c3a8849d1056468425b853f115612d43bb934515be50f400c82b121bd520e8358a2aa68b260c49b893d013600dc48e8997013a02644d086fb10fa194c9a287210b6e16e403b94818baa064442348ab896e01f417a84b507ce1ddc455822b0412437a455c751093a0bd41a183e7188e20ac8d084b70a7e51cca4184b50eee4e4ca4088ab00f6303c20681ef28220fb4075869d06ce11c440c830f0ff949766a58af691570f3430c877d226a497449e8037121e24744cb80230df633042d987210cba174410d889d00d632044128923115625ec675548382ee1a8431b5389a7120062a40c69f0ddd51fe3ef93308d7f028c35f547d84b60e1aa3dca53145e33f452353c9a79217ca17ad35d05e951e6a1a8a9ca84f509c55d5477951a3f8454d5475821e39f2038ca9f1d4e33042628070a8e71a6c31a547181f63b5aa37cabf14822ae4a36cca714d532ae5618abd148a29bc11e8caaa8d7204423d413b870e04ec1c75469a73a2a32a33c85f28ca1f2c55d8a9722ca2ab2a32cac11532459455753f9a7f22b02a31c05914ad4f4e00c801727a551861988b44a8bf280c73e838ca8bb07b439f8638819b03340214cab8e0632aaa2dca7f0ca629da9adcea726b551669a18ac6a8af1b9423c51558a6e4552a2ac2a928a70c74175513d866e0e6c89e54518086011400a51538a6e454aa27ca770d0229caa26c2e1084d512e29b869d0c6935c631c863b0d6635c2a24c1b702c9511e556944591722a1aa21ca97199a2892a20c3e107be) (ReplayFast.packedGroup 6 0x543e637898d139a281442e95212a1e54ae32e9529a1b2211aa93c00d046e132c39b5523895e1ecc38e550d8e6e0dec2ee81bd2a1954864c689cd140a2174399950f207212bc32d8cc08bb32b543bd87510bb228f4a909523131227245008343235a345c6b78c9b043615340ca9525911e240c42f88630fa23b3c20355218ea21864a90952390562aeaa90c6751312272450091ad1a2e35bc64d82d10c7e15340ca806b1902248ca908b211be61a543438a972a2e2ab2a90c57521f1176656a877b0ea21f2c2ec885f105627844b48a432a3b46b468b8d6f193631cc6a5918f05a215340ca90388bb320ac3e58dc30cea1764a828a0c8bb335d42758b69194a31cc8c787cb037e15e411e823b007a0244454890d168e10e4245951d1049122e2bc85d90916132aa8fc3ab070d547619f83d7196a122458e434191e2238c1a0551b8ac60c7aa8cc1ef18252b566ba8751105a20ec56a8a05139a263452a8a3f214608743d387210a9e129c63482c11dc22bf40478a7a98d30e843db893b128222840708fab18d20d62a83c3a1114a24ec3db806524a60cd44974ed1843a0e8439084a705de3f94399873510be21842bc81bf16a232d4691913e95ab20b46ba877b0ea2541c51e8a5321461e9c3d682f52a323b44431842900b229e4209885315aa0fba768c7c91312272450086751da22ab433185af1032214c23786f49da31f443e983a1043a1a1c76880d701c23eaaa8cc85f10c219d4214805914f2104ca59885315ab0fb40bb817915fa0a9c1558ad51791545e2d785fb0ddd541e6ba87510c32541c51789ad12da27943e58c73263a329c7f2885f0af2463c0df8b510122348c48688250872001c19f86c719a622baa83c6192a0e27844d489690f96329411995172a2a217aa8bc3911d2234641c3551598e615e46528d0b1926463c0df82fb207202445678f2b01c2243401784391a4633daa83c7cb0742217c9918c732a0e463a1a0c341001614843c687950f5a0a82a83cd0b05f615e4806805921460874a8355138c32175ca8887c92a1d52563298dfd1e86228444e88e7110e0a94a4a55118b5e17ec34d903727da1bbaa87c85f0e663f945918579037e543606b88aeaa1710f41f65509843a46b2a83cb510e421eac47188f109020a842908b1caa0b35bc8dc8b20aa07172c1ae550181e22e0aa7fc0f1026553f608c94fb89a6011aa7cc3ab0b5a20442d3927929ef4af423a54f5a57a0e22a79c5ad00fd53c653c87cb14f553a61c894e91cf553be66a86388be31a6c2fd85f0a9db042c02154eb93ea26f445754e981d20d9aa73c7050e6538162fc85010be535561fe90cb0f4e3552676c4c519da3812a72ca4b072e297aa71c09901360eaca2f54e1a6e221dc9f6869b132e537e0b78638a9ab224449594d49aab0f7443082971aa906ce0de81b2a9bb29b4a0a8b04a9b70ff419883dca9b322a4832c70720c94f8e1fe93e2a9af0e841d28a169fb308ec7ec41b3836604caa6ac4f309ea151c2ce54d38d2a219aa68ca3307362972a67d2670c761e641f942dd881e0b741f654cd951e532e3298a86a9931fb4a63c325062d53163598b18a9870fbc317886ea9831fac40c54bf8b422062a5ed38303a63e32a5dc6390c6a05c4296807ea37318fc8dc54b987220e1aa5bc179161e41541f7863d27da06a42ab8672a9674154a5954b5a7da52c2a02c40f1b9e5012a59c01107dd52c637a850b0de52b5656a809ca95f06a41f94f8d802e3e32a56cd35132d52ae9f69276a9530e3c4d354a7a706376a9f6c66127d952962ff91e4a947457ca5090ef02ee18f460885ef0bf2044430b54a1a70652728aed15f22ba10a49c1886121de1f240e7879d293f30442fc515da93a43bc0bb90e922ba4154998549d8fc634e2877c01b1cfa43ba978c43d25e1526e21f90f49fd3100c7f45487a90e217a4cfc86310be0bfca1b89cd131a2b045458aaf0ca6267c8e954998fae2292474c8a511d20c6aa4bc213292b0ccc11b8204a92714cc00d501980fa4062a48ca3b155e329c53254878f964552a34c3ef07e60c3415d546790ee4f42a31c393065e33fa9d7c5ff03de1bca9c9c17915b94d664a789a7127a260c49b839b267d4096078915a9fc718f40bc82ab054e011c26e8508959b2ae46398abe8a13006c0bb863c85eb0bd42b0831f0ed212e21f3c5ef0bfe356a18fc31f07ce21bc62382f50ac212dc18f8fe30c7a007c334850902f6070404f80a115fa0f9c8128acd15de201c16d8478a04b4e4c3fe90368a13311c17a8561063e3f8c57e9381083212e42849393204a18fc1f3849d0ea21ddc2f783ed05ae20643e4930f19824e1a7f1c2f50ac24d6417a8561096e0c7c7588665188e18f400f84b90a124e4c7f1817b03821bda7f1d3af05ea1584623831f1d62199403f938109724e4c31f83e7093a1d443bb92670656206423a87c928c60eac9f0940b19822a6c51b8fe3152d518e9b493e0a75f0bd42b0831f0972142481285eea7431994374903da07a01fa9c3ca37152e2a64530823d26e94dae6608a98a6b71bac23c51f58b4e21a28e5c7030e6d454e02380430bed43461958aef05b650ca7d0d267055e36f4116c22d1ce30cac93382ea87e3499c1f8431f863e4e8417a4e51861e472a684cb6d08f2434423a431f87ce0bd46848afd28c63944a0b831f0cc6)) (q (ReplayFast.packedGroup 6 0x4cf629885ab0acd4cbe92a9271267924be3dc86630b5e214c56a8b6c8363142c2ec877b09d61d440d8896913522784521892f1476341c83892151a962fcc3da9532925f1bec2d78ad513c226a44b4885f0f921f543eb954b10c61a6ca978a368363142c4979437036144fe5f98ecf10c53e4e7fa8ece9b973e4c2538c68836324bc37d850b0bb21dec3a8885f0f921f543eb8b692a86218ca9781b11b96218c21484eb0ea244fc54e86ad0d623a5c997849724ce376a997c6b10d5a3a5c192842924f25544a0a83ab08e906c6285885f0f9217640d88dcb80f64cba0d8c7510ef613ac285892f0df62da4aa1885f0fae1f54431952f085217643be913f15662a749e38a59092e4d144408f930f4e153c2538fa12a0e49dc0d88dcaa78f10a493c9551282a0eac23b8ee31706070c6d989cf0c7144fe43184290df6550c5b4907118de44fca968a512aa2448653b90359d9e336632e8ff2925f142c2ec877b0b5e2b5466c8391074a24bc350869d0b5e217c43187c908524bdc33281ed181e11ec30483251f5933662ec877b0b5e2b5428584eb0ea2336434d86a10d3a40d489052f79a224f1a913c7e3064a10fc8f78478a243554c37d954316d2217c5f988630f9210a4a9792ab064a47bc23c8a9d227e49e45265035815202b44fa82770b66448442f4cd98bb21dec285892f8b5e2b54aa6885e8a1717643bd86750a1654dc4978ed119b229e2768c7b92a720abc20c915f294e4bdc1f9492f8cea54dc4978ed119b228ca768c7b92a720abc20c91af22be529c1f981771f1d24be33a9537125e19d41d0882b00c6001c52492712a7124be3a8892f10564032497c7512aa61becaa18b690cea54dc2758ed100ca01a416089af04360b3c7c98279094e40d43428687125e22942dc8893009e03542e786cb104a030c09750359056001ca9c8a769da31d4437d954316d219d4a9b87b909d640d4415800714a229dc76895390f92489a285c6750bb21dec27587510a1628044e48989147a2aeca9e8aad284e4d2490a86850d0e211c3d987b52a6a555caac839b074a299c7f38a24aab33d3c59182f105f609c2aabc2150e3617542e68191192954d64e48a01114a54d463f553d8cea45be2d78ad52a961f2440387e10fc62c8c5e4842903d211e4856d0f30de92b563dd82f52a89142e2ec877b09d61d442858969135227845218ad514761a14343865320e248546a587b5159e2294a9e8af5124a42b256ac5af0d8e278437d86750ea2186468095452a9652d43e482c12a7e2c8a285cad50df619d42ec877b0ea23404285839b074a45bc9a58a6d1fce28aa8b7d55318de355c83886fb2a862da433a84eb0c3254f4a9f916f177a544c54a553d8d0a1a1c32988a51a42211ca9ac925031a549e2cd86d8a2df29947f38a228a171d44aa986fb2a862da43be84eb0a1628349a58ab30bae1a143439035159e2294454806500d226bc10d82cf11262d1c390827904e2549c253804f046608f46919507125e29b452c80d50756173c1c586cb22dd142e6ab850aaa1b211c95fc18d0db1142e63790710ea2554c37d954316d219d42758619206a54fc5918bbd2a1a1f24a89953d14ca2a5489f81ab14a254842f7850b257d54861d584d709a64af44eb8254a57f0eac71292bf257a26dc12a5035aaa61becaa18b690d021a143439521206a22a26abc0af0156355c4fe54f7908618fc93b4ad58ef616bc37d86750bb2340456a954529ee54d4aaac75124f2552c3e488070fc21f8c67e8e9714da07a4651555384761f5c8e655519d5a4952aa7c5510e3954d62d795452a9d53de2d794f7074a54d44ee54f7815a02a43a88277047a27a41d592792a96201c3f094f6aa9f1d4463786c70cea1864a9f88612a9b1f24aa5c5af296a1ef481b54b580fe07b4a5a5549a4f210f48c083ed2a8f0abc03f55458f7614c4aa0c6610acd41c63d9907124992b563a886fb2a862da433a877d201a550452c934507423b4485182ef0e421f243ea854f094e2b54a838695153955063a886fb2a82550e01f803d0e6d550630c86c718de54fc43087c9177a1beca918d4b16d219d42759513227e2b54526513f8df6548c6378b69043a403c3908af51902227425389132a4e3c1c89f8886aa7f1beca918d4b16d221740df91cd0e6600f42bc953ca01b27941d0900caa7b544c457553ba2be52841f981cb003154e657e9276aa6f1ee433188530c6a14c45b655358c12479289dc65b1982153c421500f880a403a81acb472a4d2b562d785fb2a221bbc3de93ec8bb31dec3a88ad50bb240d489d553380d62bd44958acf0b36454436b4d018ea21274680831ea27728fc55b8d75105644eaa98c2d9122944ee560898d139a28141a195232a5a2abc50289cd131a2fcc431885f0fae44ec54c952f999e45842d981bb0186177c1b7809119a6243419e8438aa5b48543298d071d1a543e92c8846a2771a6c89d50358bb22adc56a8d750ef620ac5608a3f0ea2352c6378675131a27345029523206a0e441cd83a514d2289ca878bbd2a263f9c54c550f931a2734502842910ba3b8c3998a990af2544a81ad5231a9631bc33a898d139a281430c950f177a544c54c913b155e1a1ca908091042a08dc4779034aa271a54567952b15e944ee2d78c6f2a2617ec3d3913b0ddd548634380d6aa1b2c1411e83392a19) (ReplayFast.packedGroup 6 0x254448e890f004612b437d90711a961a4c390924d05a6544aabad3ed0c72066c0cb8baeaae71f8c159556b865201e403e82292aca49e41de8baf2ade0d9cab880eaa83314e424d8cd11ba52bbe42388430f665064342868715de31dc2008a5313ca25b44d6925c95df25d4577541994ee31dc5284aef949226d44f68aef14f10a1603c82830cea06c43bb8285203250649a5954d8c7218d439f949ea83306c480c8d3500f25064ab5863902ea497ca04937ea8330ca41568f2f04461f241fb884728b62b6c9dc824b28310a16142828300f219d4ab98639289605d4aa693feaae719d469a80792ad63cbc8af88050fc61bd40f48018aad7026484a422384460ab4175556584520ca403c807d077a49e4aa4956f28aa0d9c9bf80eaaa9b497ca04428585820a0c3be81b10eee099c3a8863f2aca0a1449fc99513aa2aec5478a590df612b48db85cd042e16e42db88871e0e076449f88930baa1edc06f954ca9d7013427b42858c7e0ca433a8619108e0fdc1428539258e457ca12847903d2006a142c63f06520a140f486eb2ae22064ab587e10fc60062142c3290c7e211c1fb956f0d8e19d43bb875108f211f4214828507622c8c5de9455096611749d587c90356307c27388190dce17dca758a9714a631c451254eb8df6352c41285b329d555c60f486eb24be2062ab7c3c32adb07bc23e556b925a31dc4a755698a7226caab2c1b1050608a4194807d24f2559417582a922be552400d5567932a27545068abb151e29fc37d84ad236e33042e68823212607d40fb91cd10ba15f43eb83e3037222baab2c229065201e403e867524f20bac15682a929ee551431e8537002e55260f48baeaa8b05d48af93fea9ef010402283bd05150a0e33a81b10eee0a0c3d387bd245e1e9ca7b522f95763cb45474c498a6244d2577cdfd24b90a0e33a81b10eee2bbc14194a326910a0e3a881b10eee19d45778c49050648bc93b54af8ca62682917c6fb2a862da433a8289245e0adc15a94af0ce614c431e8179129e26844a8891d132e1a1434391b71a96412410b80d6a95f069c0b8863d0a6e3044599894f1342265c04c8043247a17e49554b33a96e2ccc00b522fa45e5514339522f82e252ba141c75103621ddc33a8aef18920a241419276851314e48af94a10a110a0e3a881b10eee2bbc33a8c49245e201c14182892a92558e03d9330aa9301fc7569339834e0d9a917c6fb0ea206c43bb867515de31241de840d245e0adc15a93390a622e2c4a88041008a4e7e9cf91b6a67318fc03f95512a920604214844122be4ce2917d22f235e0fb42988429226a1e847f68996aabb05c431e55458a621e8a917d22f00fd312680c8329265e34d4aa28a891576509c52984ad0b9a211c62485d4aa8b0abc03e86fb2ab92bbe17a867503621ddcab194ab15122aec2569361055e0ca45779545161e24f41118e70aa8b0abc577863f0b9a207caa2556385ea19d40d8877729561bec9b082af06522bbcaaed2672a695536026854b09ed551663c953585d646bc1078223236e2542a99d32f29554d862d69544a65f105419482af0bb308a417541b183622ae499785d90f722afc3e5885f0bb24cbc3e28afd15ce1ee40d8867526c250360b886388bb306c4aa681b10bb22b1499787ff101a1e9c55c877b1a221eeca99953514822ae40f6955b14fa107c651940caa67290453e8ac50df628244e889910ea2557455886850d0e548c6379532aabb19d4aa545d9836255340d8932f0f7a34443dd8ac50f4e54d49f685d8aa6b474c558532f83624cbca9a955d26c320ac9b055618826214caafcafd06564c3aaaec1b12a6a2afc9978a4115721d44209885315fa0cac987946caa6b1dec99782f52a6a06c45b6882b10a6457c52b8afd0cc6330ca9e8a7ca65f06c4997954daa9a523aaadc88114ad553655c8abf0f962b1433a9504a5cb391c9728982aa2305e4a5b8ba307ea1ac415a8016a65f4cbc4164e258b5e1a6c2fd95111c4a1bdc3f181e91f192bb619a8aecaa7b540c7d054cf8faa1324399532f83622b1455c86fb14821dec3a894cf265e29f4a9e8bf318de1bec5589523141227444c88f9310c554f60d88ab914822b143bd86fb299e2ac4637932f14fa1d44a918a0913a2264434286872a654f569ea81cb1f1954ceaa98acf1fea2bd2997c40d2a66554456e83ed0a624cbc0bb82b522be006aa99d15f2a0710fc2208f8c9c4b1f842d284d71c49533e2d794cf0d421a747c687e32801533e2d78ad524f21d44a5a954b06561f243f087e31f1a07a46518cfd14d54e36228844f1f194cbe89a8179130545be156938c8bb305c4a67450ba4ce49521b6c36d104906c62ec877b0a1606c451e916f0f720bd4a9a950310c610a44158007265e29e2a81c7b90cc620aca9b885314a61a8434e83f7208a2f24a508a78a2df2aec4c489c9140213ac8b78aad284e341c90a885f10c609b43d987b505fe54ca8b7d16f2a061e9c40687ff10c621148f78c54aa0716bc8b786a10d3a217c5e487c9280124be7e9821d2a061c820d8c50b0bb21dec49781b0aa0f005c7c7492f925e1ee417a87512a6a13aca1b86fb10be1f5caa19506aa6b1ee429885ab0cce159aa83c86308522fcc37d87b92a0e54bc31f92ceaa5f1b4c3679151114a24942cd84af0a961c72a83cb6d105649549e3c00714ed))) (q (q (ReplayFast.packedGroup 6 0x2cde32b87b310850a160118ac5157206c43bb8a8d0ea22cdc1428a57209229f41fe84ad0df6211c32d8721141226443be89d10c323702142c023166e29f456281b10eee2a3455c8a0913a2264433a875120722ac4a6f80230ea206c44c889d114122ae43bb8a8d158a2cdc53e9039156219d493a92b1050940e637d95231b121ed481c428585ea4fb4142527580462cdc33a81b10eee01e493a94592032553293ac1b10cea55aa59bc023158a06c43bb8a8d157228244e889910cea1d4459b8a5729462ac493a94df90161ef45a98d10a4eb49d4a5554a38df6548c32986fb20923bd2a4cd1cd265f0bec4304ef5895a3bd293ac28903620ca42078982a4bb17542e680e119292cde01181b10eee2a3455c8b3703621ddc01186752a66528ca2c50bb8f7a4cba81cc6850d0e3fd47c98c81293221824c1c2af235e088c4c14285a6c201fc14294df1305370625686fb201e085c6408f071236209419a8af1097e124c2ba852485d73294639918f05f615e45a884bf037e22a447188f111ba32340fe8243085e0a843d682c50e3d07fe52a83fd14f502de3da8fea8047008c6ba81b10eee1d4405b87a72b0648ba05bc0231aea06c43bb87510c3202dc0ff8dc1132a27545068abb15822a3c53f922f194a31cc8c791b7095a324c3d682ea9b8335d413390391aea548c1a192752176370434286871fea48ec90a8b9d140a273455b87b524b949d61a18d7504ce1b1c93a91ad193635bc1689580a4eb1b1c6ba8a05156e2a2c8db8c6b041e0b4cac2953f0b5a3514843c32d103107fe0118d7503621ddc133875103fe26544ea8a0d15762b04547922f194a31cc8c791b7095a324c3d6957e83ff07fc81ccf712072194c5458a5518d64124ab341ffaa460f341a181ff1b8248ec3299215173a28145458847095a55d48434dc1955a2abc4c289fd2a3907fe1a183cd03fe19746e090398f52412c63589f12a3a2a226e0d5230cea4fb45878a05131a2a2c8db8c6b05a6227446b822103e652ec4a940b79aea0b041948dc1016e26544ea8a0d15762b045478a7f236e12b46498ca518e6463c175c2fb03ea15e481c957d1d6d02de1608d750c32544c05b82eb155a2abc4fe9274816f01f416082292b0a194c05b5513858235d413386190d8e561ca898f712ace1c7c82590cb108a0d3453d89b513da545453c55878d8e01f41608619045256161a18d7504ce02dcac0d5812b07412c63589f11512547454555818cba548c3d48841140a263455b8a8b14f6320444e953f1a962cb445688d7205e088419e83dc816f35bc93c8a8b077a12b405b4dc1858235d433a8dc10d8e406414182eb132a27545068abb15822a3c6528c73231e324c59684ad2aff0bec0fa903916a255f6691943085d7194c7b84283961e01f420a822905d60aac15382829b8318646e089d5141a2aec5608adf0bae3294639918f05f615e40df88ae9b830b046ba82670c3237047b895132ace211438f871d2aef0d1c2e28824aacf1ea43d98841140a263454584ad0cba46d457a8895124e0134898551394a629544f29275aa7e463a7b8cd6f108e2a2c52a8b2d095a0d4c2ea4dc1879a01f433a841504520bac15582a703fe18fc58782838c7218d40bb9493013a14f20ffc3431ade210c4238a05131a2a2c3d995768047008c3dd8d110f7a202c3d3828303621ddc13387510cea12e45a981ff245e355642190cb28b507fe0ff8843299a194c7968aac96a74fb4577c6f5032e18e2142cdc12af5008e14282f505061df40d8877704ce1d44011899513aa2aec5478a7f0df646dc91782d303fe0d0c46cc331042e24fc4128f070aa224ec3db41ff951e2aec37d91b7245e0b4c2568a7f141a27544ca877d0c3207fc55986850d0e236475194311de5236641185b9212607d40fb91cd10ba1f5c1f183dd113e061c7b841ff951e2aec37d91b705a628344ca877d0c321b1c9b0956700fe15440c08ef280470a0c14292b10cea06c43bb82670ea207fc0118aef0c7e516c93a86530c322ab44fe88d906624124a9f8d5495df211c42182d515dd008e95882f50cea4d849f6807f29be060436386750ea2544c5a986750ea2253c4a88023095a0ff49d791b51291544e30c8a4912ea26d44f68a79125a41248388d4b2af63204a9f81ab177a22920ffc285050619d40d8951303fe55f493ac6390c6a05bc93a557d8ea21ddc1a190bb256219d413388d90d0a1a1c329875104ce1ddc958834311b23fd4423884307ee0b543d9957d2afe2d4e5a9957ba2be55ceab9801891b32ab4543898513fa27144d086fb20e212b40f98c6b165a1ed4110909311b255e6a1888a0a17729c4a2d8a791b1255e442341ff83621ddc14182852a260d0c95886750ea218fcabd884710860fdc16a87b32af210040ff86810d0a1a1c85d8531182218c403f81a7019e56049a489f512fa26f492e5581821a185c2f741ff955a2a1c37d84ad077a07fc59640b5841e02d2958c021256155ee141863f108e1d440d8877706860a14a8988432af210043d982d507ee19d4abd86850d0e55f4112957f034e4c7aabfc07f0a624cc43e48807164618f42149432aafb24f401b891d121e4972abdca87130a27f44e289a1095a32040f98f070b9955e63d98a7112ea27b4abbc4ad0baa55d60c89258aa2719d417a93612aea01fa011c93d006e) (ReplayFast.packedGroup 6 0x31422cccb692a862c5caa18b69095a41042e68823105616643e582ea8b3312b42ea8aaf14aa3bd406f88f50b32339644a94ea962f27c45458a87231e31cc65286810d0a1a1c64982fb1122229464089190996122c253943088331064a9c4023804600540d88b171da21ee46724ed195fa18b442f87c913652c5e01180150f7206c43bb885f0f920cb4096885310322c5c31a4ce590be1f24196885310321e7458bc55316d9250e25688f48047008c55c80150cea06c44a1863515f714c456fc7b9259d250e33a866715fa106453e894310c225e6214842f15be29aa4a1c67515fa198c55886870d0a1bec50489d10fae2b3c20c8a7d0eee2a3425689d113221d444158a57066223d2096c66315fa199c3dc812c91eb2094869872088330ca43dc82890832260a011c015004606c2142c3b1037302c44eb9450825b40dc8af85b080471d443bb87b9004604b49a4866315aa4b3a096c6750df60a143a88777037204b2459ca7306622932283ca7706622942096cb690df61df441d894312f2218439991cd128a476c41582fb149a2a548db8b51043e22cc47a812c837319d437d82850eee1d4431f81b919ca25e2142c7b90eee198c56a885322be0a1431c819b00fe0b6c57d88050fc61bd40e093fe88170aa491c40238cea175c58b89c913122a242568023155a1a14205881f0dfe17442e686c92462133c41589132036294a205c6870d0a12b433a8ed114f226244e48a010f7246dc63582d30a0e21844158eb714a63c5410b840a8a0f272450086750efa1f2442e926105da0be47c98d350c7218d429885370a0e2f227c9c63f0b9a175441183dd06a631464158a52962f19d437d954316d2175c30c802312f206e44a188610e6647340df82fb0af22c5c25691b718d641040fa82d3159e348c78a85cc928719d431a85310a6e16c43dc86391a6a25e437d954316d21df441d87c90afa1f5c2838c510d0e12b48db8c6b20820b4c44f8891159e3c544a1412d9e2a04b2628d04d064620620dcc9790cea1bec142954316d218fc0dc88610e6647340df82fb0af212b48db90410b9a07d48844b1793fa22ba0dccafd065218fc37d95430f721df430c885d0afa1f5c0dc86871f4e2bf4160863f0df6550c41d889f11222b3c4a1c8b7128604b637d954316d212b48db8c6b0b9a17543db85b91a46019c2cc91d1042e13dc09680e2837329dc4fe88af095a46dc0dc85cd041e208c1ef83e307ee47f24bcc6750df60a14aa187b90efa27c45438a710d0a1a1c4bc882b14960cc44128b1710ba10c439988911232122a58bc3311e8125e6538866715fa25e44308adb0852297c56fcb6d0762301a4bcc2c10d0e1a144f886fb2a862da441d87d711222b3c48c89431056292c19888250916348c5ef81f515f21c842a787b6850b1ee4144953908320ca4157953480471ee4331944b10a634d431c84e7033617e48ae873e802b008c142948f0ea206c43bb8023050a25e456f8d75002a28044e4898915122adc54b87a90e3e32844cf8d6f19363f6c0ca952518a2320200acf7117e63e4c2628d9901e22da44a28c7317be218c7ed8b17046610a400a8a689f27370c54c4f719b862a2a4bcc285004606c43bb875112f1267e3da871f05a221124bccf711aea25e44cf8a8918a62ada4cfcd750c32217c4318bf30f921f2c2148a05139a26345458525133e31ac52a94730f4e0cb4a518553103125e631f8f7112f235bc55b4f71a746217a4bcc63f1aea217c43187cb08523dc44cf90bb27d9251605780a913ea131427a48d9898a365a142c77d004606c43bb87510c320a144c889d114122ae45468ac517e623642928a56927f093c5014525895a1bec59695232092403c10b8c81113a246c7838525104a0cd444384bf0925236656288d90df629f43a88bf32a4602dc50489d11322218c2148f9324ea2ac246cc7510eee2a3437d84ad0e3a1e9c42f88630f9210a49c992e4850b1df401181b10eee099c3a89039127e0a143be893f0df625144ca89d5151e48bc53f8a59236e0b4c46c4945928a1bec5f984ad236e00ac8388c6b2082550c43187b5224240d4524494592f226e44f88a71149641c405b900f227d24fe500898915122aec5299049201e217c43182ff127632044a287d90ae315ec2b892309277328440f8d6a850b1df43bb82670ea21bec142899513aa2834547922f14b212b48db821f042e24fc2a887b7127625047839578850b1bec3bb875121322da46a5954317e650dc14290710df612b48db8c6b05a64484a968a50a1332b5484c8862a243403c10b8c811e0e20941a585d0a13310a428550398efa008c0d88777207242644ea8a0d15762a3c9178a7f0df62fcc8db82d310c610a475b927511ea2acc78287b6a13340e401181b10eee448450089c913122a2453c80b710be218c21482ff086649d4a138aad2132211a93acad52945448681c834300461d4437d927517e6537c5b49543286e4482a89c0b71f25448643190710df631ac3da952d2241537e01194df036142ee19490baa4eb1bec1a1802303621ddc3a8927529bf2b54431842929470cb41de927908e92b562d68ad4a4eb27c44dc8979150e548ca9650bb877a107423a5039804606c485d885f10c61f2421495632aa10a16a66952f150d008e0d887770ea2008c5468285157e2b146e0c4ad1a2d)) (q (ReplayFast.packedGroup 6 0xd0619693712ade18543ce94e11bbe55ea0bac01510ee08b453f8abb141a27544ca937100461d44160807d02ea2b040d88777151e12b41a0927914b20bac51593af153a268671b85951fc10d06560832b058229fc55d8a0d13aa2654ab7805714562da4175c6fb0662037c1d1882519263cac0178c948363005443b822d14fe2aec37d8a0d132a4dc401187510ef6290ca5881b103de17ec5158a9d0b66209419e833f2aa631cc8de8cd282eb01f453f8abb0ea21ef4141877b2aca2964198817505b60bac0f48b170de90bae69a87bd2af6265c92f879e82eb1ef419586fb2ade0bac51583a30c7205d43c4937f041e5152141d4b12a9607a43f087e31d2d08b600a887726e2008c587822d0eee0cb414183410b5a38dc37a947303d252ec2ac8529132e206474b82b1062a35941f693af07ee103423680571456296414580df0746083c1ae4341a81a01fa141c01510ee4dc41168777151e0cb40118b0f15761d44207956f05d64e8c14187a7245d0a0e587832d081e0bac560807d095a1bec1418b2d283a083ca398e710a320a5c3ca42eb80f2344411194ac845b0f3400a887715761bec50689d526e2008c3a886190ef6290c2d794b10dde07bc0f681e90bf628ac54e83a50b66554ca6791bd159e0bac56a822d29690bae55d86fb299e16cc50689d5132a2b049d18825194a329c6498fe528520d02116c07d14861bec68882af2af655541164023802a21ec3a880230c5e0bac3338afd0cd2198c3e2882b155a29441958b6d134626842838c510eee34242d881d327b6250a628c6fb128228ea4d0c3ef1c2210fc4a1c01b20990bae011862d0cea005443b875126e22aec34d86650d3a1a8433093ed0dbe0cac54e8e9719de2a3c3bb812d05d6519c222847908f60fdc93c83911cad0bae68887e31d0904b6933843f08f1008e31f801510f61d4401182eb0ef6250c3338afd0cc60b04194882b155a2a1c4c289fd138a29445b686fb095a357451183c308ea11f40e2812d26222aba096c66716da2bf419487c50cc604b411192c724be26824a1c2eb0ef6008c31f801510ee1d449b8899513aa283455d8a8f0cc24fb419686fb095a0b044a18ac118a249e49888a5898a355bc02b8a2b1aba2da652c8599046632924a1c32d27da199431f8d11128629646ae8a2b2ade0b6c9f08b1b8bfe479458bc8050f3d250e3328d11065a4fb433094a324f22ebc96382232ae2265a175c023002a21ec3a8877705d6198c4158a3b155a294428386fb128308741d087898f122092175c777004618fc00a88770ea24dc455d866127da0cac37d82eb1582519c0d885fb0c121ba454e8a2b0b66318452c927919450bae33085af0eee18fc43b954b0fc21f8c74b81e918261bdc51585fb28262a7422385b32742318493c90be804718fc00a887b10ee1d440118d7505d6250457e8663058220ac5578a87130a27f44e2931114a125063bd863f26e22a3c332866127da0cb493384ad2ade015c5158d5d14b2528c1de82290b3210f421f836704ca23d600e80ea8b330ef4114828a85d7005443b887b00461d443bb82eb15fa198c556832b261e5242175c777002a21dc43d80231aea1d449b88ac10cc2499c0d893a1087a519a0d8c5af15761ddc3a891e500aa340466d8c728047008c3bd81b10cce2bf433187b924ca0ca41578289044646bc4d041b1a6e22b5433293ed065a499c68882af04460a248d7899680471ddc011866715fa198c3dc926510560abc1448fa1235e54ec4d04023a6e216bc56a866527da4bdc15787e10fc63a5c0bb844103d24cac0ea401580460bac55f8ab9002a19d46e1401583621ddc00a802305d6166455f8ab91f2629f43e5918f15b610a44bc8a6b00f60ec431c873f0711166655f8a8d1572199c57e8663231e10a43db897914fa166431786ad0d622c6c7c647b7a6864e722ccc66724ca2bf41948663085250cca5942eb804600540d882eb0eee1d442cc86751aea2c5c431885f105653c417f921f08660cc43db8a011392262455b87d1095a23d456747b78662218c6e18b692a862fcc50289431d6d16663bb87511aea099c2cc8675162e1edc50089c913122adc6498c6b10be1e9c3d6882b0f921f4c3e88a531dea31444a08aac98a31a7435088531792499419185ad10311ede33a8b171076370c5b49543140a45548db8c6b0d360b4c557882b1e0a1edc52a4b179ee22a22175c75103621ddc00a8023162e3e4c1758a79156e2a244c489c9140235d425691b7192631ac3d69035155a314464bc331042e3bd464b8824a06b1e9c53c882b10a6294c1fb8331236a40a451284291e830f0c0f78b9485d7008c3a881b10eee35d413390351e8218643e5954305d6370a7a0d03500463e4c3a881b10eee005458b8a7b1aea12b463587a71e823924a43886314d210a419683b108f6275c31c8853038232227a0c7a714f626344e68a05105629541988f4111ea21742188b510e6540d60118f930ea206c43bb8a8b0f9629c4652918f15b608cc2148c3d14bd250632a8c7f22a21b5c2ca90868f6f1edc77a89410caa22827c9c0150ea206c43bb8023162e3e4a175c2eb203712b48204f93a81a2b9c0474b1784ce166630c863f15fa198c1608d75162e2da4aa18599286e370c5458aaf1e0a3bd4768c82b14a92c5e50089c913122a2455b8c931dea) (q (ReplayFast.packedGroup 6 0x28244e889910ea218fc57e82c106564c3c5358ca714821ddc576d3111519106641587b90c66457ca9c84190cce54f20d8c66310a6202c0d88ae695bf3b2c53e431f861a0fba0d8c66315dd066e0118ab9002a4dc456281b1033619d434d8a9b063e33bc546431f8d3619d41fb8ab90eee290418f8abf0f522b7c53e87cb0f522a6c37d8a0913a226442d985df09921e3c42488670532409a566c2f50acd0c7e3bb8a410b5e1a8434e8f8d064a2b543f1927910323b1c52b419b8362008c562801526e21d445668a8d063e008c55c801526e206c45668a8d158a476454d8ad524ce2beca3986391822066c5764afb80462ae400a937103622b345468ac523b22a6c56a927914ae18fc33293ed1a220b6c58d8f3514512b361fb8ac515721bec5668abf0f521f2c59091b910912b7e206955a959b2b5493392792a9629f452b87ff066238944e5d16115350a0e19287e323dd06c60118ac5002a4dc455c875103622afc3d482830cea1a6c34e86a127163e343bb8325148251bc22284750756556a141c02303622b1400a875105062a3418fc4ad26a10a0e0118ac503622afc3d48ab90eee2904aad8023002a4dc42d78ac503621d443bb946f063e52c40f681e90dde14044e583ab050611d24e5c807064a0cac7c6807f0a52164a141c01526e216bc0118ac503620a0c3a8877728de0c7c3778501296207a40f68469088a3e344c1807f16d214a45664983875618d42c5881924824df431c431f8eee290455f87a915724fb419589830dd207bc0f480552ab60cac2d78751075611d42228f8d1396143c18f8c47159b1ffc2c949cb89762b324c1cca32ab50a0e3bb8a4115722afc562875105061f2c3d486fb1bf60fb2141c43d28d906c6011801526e22ae456a81b10cea1a6c34e86a115363e3467783250fc62a348f7877708fa11e40968a41072210a42228a7d1f6629aa0d8c01526e2008c5628ab90df606c43bd8a8d065a55bc25691d900ae28a454d828314fa260ca39944b0c7230444e58a5701be2b7c0f68aed8e7e17e256fc33107fa11f41c8835693970cb456a9275175e552450381ed0b3201fa4c1c32d050655bc514863f0446357452b4223a7da0cb43328d11044649d45d78599258e55c40224283850634d493b87bd13050a0e33293ed1a220a244c141b195aa552c3ff88070fc21f8c7128f8d153607a42d984792a06111c0baca7d190629aa0a5d3a31a09008e00a887b0ea2008c0ba86750362052c556898513fa271441586fb217e18cc55787cb0506104c427850714ee250451d832d13460bac51183c310ce10a4217847b14ca071c77186c2850718cc55788530f4e0a0c51d877718d62a1a319c7b922be2bec429863b1f7e272ca12842527fd052e0d881750cea008c00a882b0d361a743508341217e2b7c57683f708262db4212884f0b5a0bd42b3852d02961dec9e9832d27b620646b28c3d096618cc0f7846d00ae508c6db828a8c670cb4475847b078618520a5c69b0b5a0bd42b3852d1cba18cc350869d0cea1ddc1188c5111d618243bb85ad05ea159c29683f702960c94230846b002e00647d692ab28be4fe20a5c5ad05ea159c296881916d21ff4737814b0135314637181ef24d9052e475847b0722052c06780f1199e28dc78c8a7295db008c0d88adf02ea1a6c4158853101a202c57381ed0df211f423c8aed18a21decab7861498a31ddc30483ca95db10a4350869d0cea11149fd8bc9002e006443387cb12a52b7e56a8ade836305d433a801510ee1d449b88abb0d361a7435086fb153a3a5c2d9832503622b049c585df0eee16bc25d84c71486314458b83f715da519c64a8a590742395a64ac3ab24f211ec37181ef00aa546c2874aed8b6628344ea899524ce103429f8a59074220948238d0b15da00d2628c44528cd2c5e23c86e303de0154680850e836300540ba93710d3a21dc3508e97064a1a6c54e85b315761bec0118ad50fc647bc0968a7f03621dec4128331217e49e45d741b1864a04b443b8777181e290c3048a2b28260e94222847907ee49e472b41758046005443d875102ea06c4556882b0df642fc31c863515f62abc3e58b17150e304463587a710a6104c212873f0bf2511c54a4b178c6a2bec557882b0ea21ddc51d821d07420a0c42984130a0e1e22141c7a7216d06c60ba80230c7218d41a081b11aea2c5c1418c1110a6104c5b684250e7e16b42fc8e36962f0d040d8863910561d443bb85af296252d437781ef03d21f0c2fd8853275a104c237846d08c620641c487c9096620942d9938686831f1421188528507202c5a98ae6845b0cbc3c441b195aa1ee403f8b1710a505d6011801510ee4dc455d86fb045a29fc0ba8283158206c43bb8a8f0682325499285ad1c6e1bd49d781e900ae31441de85ad0eee2a3c196875105ea159c40c85291aca0a2c1078b2c992b12b450689d5132a1d4403f927903da296437a82eb0b2a3f8451593af15390d063bb832d158229fc55d8a0d13aa26543a8956f14560d040f6807f0b5a38dc64a8a5905d7342c1754c95865a0ef423a8b6918a31564a394b698b5a0bd42b3881927b614a43fe4341865a55bc5158a7f141a27544ca847d175e0e441d88a5909660bac06f83f906ad0a0e0ba801510ee4dc40118ad51a6a0a0c03f877b03da2d4c379880b100a0d0458bc19b0c71) (ReplayFast.packedGroup 6 0x28b41e1893f084a1cfc2fc8070927f214c23e81eb15cd21464158a5b065a18fc57e8851109a35749898a2d206e0f0c603847d27b607949618b1f0b16308c9f2419b9056296c3a8841303362b0c57786fb13b22664508863f15fa0b0498846cd802a2b1c011882b14b620ec55e86fb13b226645088751148a08b610e83a111021c843d384af094e08b4ab08a811d923ffc634829f292d08b6522821d157a1bec1168a6e84470054011882b14b62af456389d9133228443a88663036254dc2098b6d15862a042d686f503de0bac5164023802a008c5408ac9157a1bec563822326e22ad43298c77108e1b3452d4223844600540118a8115922af456387510c3224fc3bb8a91095a250456a93af13422a7a56aca8114b60cc41fe8c571459250600a86191592008c5408223127e2b1c55e86fb0eee2a44256875118d64d7c3d38ad52aca49e403f81ed175d24fe55e86fb13b2266450887510ef62914a5885af03de1bbc51685fb153e3a9c412952318de0cf43db93e5197a129c06e887f84d632023dbc6fb104a0cf419f95230cba320448d893f15e2345c4bd4223802a008c5408ac9157a1bec56387510c7e088c52d8331128229143bb8a91095a357451693e50f6e4dc463b47b7865a1d449f6956f05b60ba458d935e844718fc00a802315022b2455e86fb158e088c9b888470d9b0fdc2058777077a1eda205cab50ea23fd455e86fb2a46266450883ff1902244442189d90ef6291427595570e42129c1358237067a3f945ef90c10af616cc265426b9e0e4c145784223802a008c3a8866127da49e4195826b0eee55bc5488057095a088c9af426ba7da0cac33092790c7e00540118a81157a1bec3a8877b0b5e09ac0f781e90dd20154680850f0976326439983ab2a421f2454f8819197a0344920426b8dee328c2fd8a6f1d4e320a011c01515921b342058e59157a1bec563802314b62e2c3bb8c6b1521008e00a8ac90d9a102c72c8b0f00464dc41e68751081a2da400a8abd0df62b1c3a8877b148a52c42d781d703de07b43778a2d01d617ec1d28a9f1d4e472438f8c6f041e09ac1b385cb0756004c53746cd80464dc400a8ac90c7e19849f69267065621fc72c86cd14b62e2c3bb956f15223cd45164b8b957a220452246cd802a2b2401193710cc24fb443f8e5906560b04933863f079a1d443668b698eee2a44256935e8d9b0054563877b148a09ac1c883a5275211f2135c5af148a0d0c55e86fb133228443a88d012a461c7c42490ed031a064486c8a9f258a17ec5168055026a143c135838189762f7a011c015157a1bec1c080230d9a102e587840b1a6a499c4ab8afb8f763122366cac90ea23964366934e90ff103c3de82af051221fa011c63f002a2b2463c863f002a0e0452d83cd15922af437d8ac70ea2008c55a8d011ade2b0c49a93b7087a4b546de819d02f25064a4549358ea235bc37d952314b627644cc8a1120923bd45488777148a4d5410e84a705de525243fc93507e50e062068343079a00545648abd0df6266450887510702102c72c8ac32a461c7c6b78c9b05a219748764381802a10345648023156a40641c047b7952221fc8db4381802a18fc3a88d6f15862af437d952306861edc3bb8a911b121ed41c0912a8f6f00543a88abd148a31bc31f8d6f15861beca918343108e0e061e68999142243b40c08d11051206043db807e804718fc5648023070124fe25385c5104a0cfc19e8af083371ee4205828915fa066c49ac63102f233ec4ab47b78aae44d45c589568d9b1ddc20ccc4d1521102e5878d3512ae0adc6de83f3039605c4688957a87033964421419b855e0fca011c66527da344401182af0fc21f8c961817707e5008e15782891e5e46bc4ab401583360e042058b6d10a2213c17a80150b12160c2b3401580462ae40cd840b070221442098a7d0c662afc3e58675002a1dec4338429085e29ac1d88c3d1cce24fa00ac01500462ae437d819b08160e045b68851082629f421090bf066218cc20c884f05ea108c3a887770b5608c4a3785670a5a1b3435f86c30ffa399c23588188d9b1ac47c6832527b620646b28e6f126a026a20cc69b1395102e1c0819b00462ae400a87510842104c5b68423084a42fc428884f14fa004431a86330e7e14a42a9840b156210645468c11095a17e49f386cd28ed10661988afa88171d4437a81ef03d211b4231846f19123e341c48819003a51bc189924b0eee4bb21c0c19b00462ae400a882b217e0e0433a841910a618cc3d387c315ce2afc3e5840b14fa1edc520897910cd1ede4408ab8881705c431d8589081510663a8866715fa19a4331862d109a0cac4d1841915da3e343db946f0eee34242d893da95db074c79447b79f1a111423c84750766273a20cd425297a3ca47c6440baa060fba1c0c19b00462ae437d838110a618cc31a87a7157e14643e5878c87031064011801503362ae437d81b1105642fc50489d113221d4431f8afd05820cac2058abf15da2ae453e83310df61d443bb946f1396381460f8113139e11f41c084788817066c57e801500462ae44268669105642fc20c8a7d066206c48af840b15f61dec54687b70bf23044273863d27aa434257dc6fb1c0a272a205c32b183e4c342058e7c8833066c20c8aef90a65034573441980462ae400a819b0df6106455f882b217e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e741fe920e81af035c00a822d002a035c0d8c44d089606c2364cd1122bd13f633a86ce845b21bc9778d78836353147c640d7802a035c34f81b120ee08b20d8c69f0362198c5b6886b10de16b4935422d802a035c34f8c17122a13f46ba822d0d921ddc34f8c17122a1d443db8abb14fe2a7453689bf14851ede34f8cda8d931a7c69a863f1c6e20142d685a7136e21c431a844b19f508b654c8a7b232a29a206bc015045a110c06b8413298621b43ff885281af005411684430ea2245427e8d750c321b2470287b710de19d435986b5286e1e4c4ca89d515762acc5218e970b66333c6fd931d0fda2d3489b8a6d073604044e1833901ad1ede70284430ea21ddc69a9427299a33bc7018d048d931d446ba8ab7140a263454c8ac1155e36dca3286c92a4616cc2e784ad0eee2d3451f8c6f0f6e19d436991a50d9d1ede60b88711ce229a2116c751002a245427e8d750f6e20ec41594c510fe08b43bb8d011b961ad48f0920f274a3e726e5cc17183621bc748844d241e2f2483d80171cae3e3a680ca73146e293410e83a106621e22116d4c5122a1d44712822d1b961ad46809137096645826e5c75110de21ac2268d00845b2a544be89bd14e62a0c5268c93045921fe6ba8ab7140a27344c68a99155e1b2453d8a550b661ddc7518a3f214608747708dca8f6f1d4400a891509fa35d430c887f1c0a1edc53f85b3104a0cdc1988a6d14b2305c5f39137298a1ad43f68e7c8f6f1d4470287a9235a35bc64d904b05a21eda43fca05139a263454c8ac1155e36dca328a7b2a4616cc42184a71fea43043da833d10fd26fe1cd823d066e26fa738c7c919f9336e66d95049caf0cdc4e14e25940225144f84e05952a48ec54e4ae188a649fc92346c9956e2abc5458a9922aa131425692310d924daa48ac6af15c224526fdc7ad135d1e4e6b78d1719361ea48d6802d0a9a0fdc0ca82d107da320414b891b0f1e43ec3c943718e6e0dc44124db7a76a2b0269acd6f151e12b49f04ae195c23814a62886f0fda4fda684ca83274a292a680c7c90fda2f2400c801700364aac8ed895099f7524c29e49158d5e2b84a62886f0fda24548774cdb8f9221aa64bc7ed1847116443649158d5e073c0e5863d1c0a527a27ec0150fbe13f448a87b912be308a628c1ed0de9308e00a89b70f4e21ac359908318463a5a623c3c308f5308e90790cb1f392da61fe9044922b00543ef89150eee0cb440c8c2316d224cc35985b0984701ec03e947e915714e4455491589fa00543bd8c230fbe26dcabd8c47256244dca62886d0852112c48a4c478fbe26dcabd90370b4a44dc43684290896006c48a4c2392be005248ac01726b113f600a87df09fa203468887bd0f762b844db841f122a1ddc1de8baf08ea067c2258367044a21aca628675002e006c6114915988e1f7c4db8c51238e08ac48a87a50a6e0064644c44b2991314620f89b7226e21b4a6294e90852112c00b8f8f241e2f247d9907a988f110caa84c23a5562f24677895095c31abc43544fd984600543ef8c47136e55ec27e8777065a2064628807b15c216c2628c95f18a126de22686b510e113f600a84fd12be01e43ef8c890f3d13f617a8c470ef64cf493c801512be308c41587df25ee01fc2ca88110b4a13f47978c97136e4a0c89b886d10d639ec214844b0cea4f7c00b904d295e1b3a64bc3bf08fa11d40eb81e508963a5c00d8017295e1b648264c89a3e2322264ac82313853226436801498a351fc3ef8f2f04520ca48af879d281e14e4a7b9545002e1ad431c47b78b664024a13865328b627f43db4c479846005441587df2032311c3cf879d0c5a21c48f8844d2af5311e22188710c5e2b7261ec10d0085308e00a8b698fbe42ba58dcaf1253d2c5e1fb841306ae0cc45404aef81b2263a56ac6fb1656263c38e49a18d3601c24a0c6510ba924d652483a3143524c6185820b04c921460bc809c8d9b208c2e7440b8a5214b427442eb8b961c720cdc24925d501ce03589310cbd01c62fd85ee804719842d486ee802b1d4400a8abd158e1bec011867500e201cc3bb832d1056296c9cd869b0d5a1ac4961822315022ad454889d91332284463587a7045a14fc64985b103362b0a116cb2d043e325a111c413087e50cc1f7407380e220ec00a8abd0df62b1c4ec899914221d44522882b045a296a038c015157a1bec5638ac900e21ddc548807326e22ad432984ad236e211c2ea820f07ee03441a9931f14b501ce00a80710eee2a440118675157a1a6c9cc4071802a2b240118ac70ef629140388a8100e64dc455a8a810ca6102c42340738ea21a6c34e86a10b5e4b0c1118a9f157a27644cc8a110c323a9c37d882518de548c926833f0f6e129c424840100e501c600a8a45159201c49b88ab5079a008c33a8015157a1bec56387510ca634046b786d315860bac52d83a112690bae2068e1105d605c40bc8d11283255ec4ab42eb881a38441a1867525aa0fbc5378429087e0e6c11e92c306f61ab40d7923f153d01c600a877b1592008c34e86a10b5e4b0c1928223148a2af4038888114b5088e19287a71cb2066e3f1881880e31a7435092c3087e2af437d8751081a4d9c58b83ab09763262011c015157a2b1c4ec899914221d44011882b14b6088c55a86cd0eee0cb454884ad03362a0442886350c7218cc6088ac305d6) (ReplayFast.packedGroup 6 0x29449628a9498cf1bec256875523b63f8438e87c918cd03ae81f89b7105203ac53c8abb157a509c5298a97066216cc43c90c0936f052c41c86010c7218d484c8c110bf2046c39f807b00f2229c2228e7d0a6e162c2bf87c7102503ae0a5903f10520a1c31c80eb28b60cc44db52c58df64e92833c42917b126de7cf947881d720e407589b71b660a1c7b5887920ce29cc34088631b86217c2148a7b0f9211ec453832b2661419e63b828681d70a1c306906721a644fc1fe8879108d032e065819901d54a7e3ab91aca0cf2a749a593caa07f0a1c414814b207e0e441e283b5078e3424962929f000e419c5198a1b28c62972962ca3b1446053c532529f8966457443c94dd148545765228a2d029e29ba81fc829107248fc1968d09105218fc94f86010c0a45745408a7f207e29da8aec28710520cc4a2983fd258a457451d52c58662514c003921b10f229141cf8a2ca53f0a1c31f929f14e62a0489f860d24e94a7e14388290662001c94f8ab3152a28ec1fe91d9150e18348ae529f9052001c1438331253e2b241fe90d30c1a4fca94fc82910f22a749a58cef151e18344db527598e2286a935ca6d153a4d2ca41504d94de297c8268a60a4bf2ad451d8aaf23e6299291fd235247e19ca91ac565246948fe0d481a308f948d62ae881ca45f0ff4673521ba8a647c4540903f90f240fa8f8c00710f2443c9bd8ce7148947be8dc91ef26e629246308a1aa3df47bc00351b9a3722a728f7d37b10f23daa684ca791a122aea8dcc4b31f3d443e1fe937a9bab37540a65039a69613e20a5d039104e052a81fc007221e28cc5388a1b095a40fc41185cca1a72a447538b06a13318e431a8c11279d3ece1888264936f26dc5154f6b953e31c45164915862a1172292c4ad1521052e2928abb2072052c4998a790eea1dcc48a8f6b21a234227b5ca7914a640e43b98a89095a1dd454b8d09174a42345124d09957a2ab443c80068a4b40e40a589330a4a1bec54087731a12434475388291d96296a684d039029624cc2928773152212b45648a810eea291455a8653122a296c19883fd207e339c6608a2d07262a7c7b58a6e8a4b149437d90390ee629fc3ba891514b2342419885b327ba2a7430290989a133b2c52c4525a1a6149481c877321a2342453991d914e1342637d87750ee63ecc41491ef1a1247648f84fb38eea1dcc8fe91b923b23eca846d1ef23f914960a590d320721dcc868877d0ea21864846897513da29cc4da8a711ec620a42928a48a11b1bec81c877321a220a46848775211a12cc8fe8f9f1f6547f63b9877517420f1c0f7860b02aa1bdc8cc81cf28d542363ba91ef211a47c651b8a1f1fae2932846c6fb0eea12b42d991f1211a2e9451751f19d96285a8f7c3b50ee61dd45d081ef0c1605540ab86f30216199407651b9943a28d45418a5f01f608f49054fb3946e29847d98a1ea34b081c02250d3a072052c49987750ee6434c43c8a3b150e29dc8ec8a95105242649bd85070c0a0ff48aecce7073e288a89fca7314e2413453b51218b6628da884cb79146d095695e8254a13342642f950d3a072052c49987750ee61d44414800712ea27b451989b528b629245388ef598de1beca918ef4922b20a481c414b8296245486990fb955a2af455b921b1575434e0a5891520721dd43b9875121a629fc5608a8f21f64d2c9c850fb94862b2487d8ca714d943ee2e4882914b20cc49ee50d3a0721dd448a814b0ee6434c5488a8721f629c2869c75120721dd448a814b095a434c6e08a7b155e43ee43c8829000d3ece21783991f65434e48a87511ca93e3e25693471f1e2a64557904d8d0233ba7c7c7a90f96476ca3c8097152932ae256936898a71ea44404983803e04720a5c91520721dd43b9875121a2052c6298d751f1e32ac6ba904d14e216cc4c18824a09b0ed426285b31d6b3ad42f1414ba0721dcc86887510296314e5418a9d1b822a620a5d0390ea21dcc6ba8f8f0ea240e43b98775122a43440a58d75209a2a0c54e8c53153143462fe8bc1213317bc6088f04a09b35d484c8cab2099426622284471d2e006400b801b12a2314c4a94cab8bae35d46559099117242be51a8a8b194e297a84cd0830f96131451f906114d1410654f87cb1531260e19882868297260c5648ac102962a3a4c1d041207235d43b987511306175c45c8a71105234224c1d0392756169c05087750ee61d442d99083095a2c1c31f86f503da11a403f898326d1421e90f8a5aa1072a2c3e58a90a08319842948634922b40e443587ed0f92531448a886f0ee64102826cd751f1f2adc7c78abaa08311345e492ab0032005c00d91a912a140e681c8933002940e66ba8015122a305c60d8b1910de113483d920f232a4aaa81aca9d10fa2a52813ca6d10fa29927ffcaaf14ee2ab454a8a651f471c0c8ca4fa194fe21f453b4f93955a21f455d4f8f98a62a227b8c5ad0cc238da797c5ad24f13ca61c98a569e0b18d491a863c95df03845774ec9889611347c64ec78b1614f20bdc0a1003e14cc0bd863c9d0b291c6308a189ce31534aa74e578df6294a702c9ed21d926ce29b89b29c070cdc7cf4dfb838a073c0aa4dcb877a08941b34d3588963e8a680c32708e533ee53f8a9d232a29b266dc5650c6926de54e8c7114b121fe23d944d08ed1ffe0e0819727fd1ede2ab863c845b)) (q (ReplayFast.packedGroup 6 0x35d481c89ff14b633dc53749ff8d0233bc8268d5f13561f2c99644a3905e4ea486989ff104e128c5598f8f150d27fe21e83b507120e1c6af8aff29660fd482a86bf1a35128e41793a9087a0ed41c480f121a60a1c4ff8f3d1cb236245488d5f094628b24ffc82f275210f41da838901e2209c4ff50d3904e31249ae82870b66434ca07cf7314c9434e2d9882f2752209c624935d050e40e432990d30ca61a0443c8cef209a1dcc4d587c917020cac998807b0822419c92a540d904e0cb43ba83c5272648fc9ea92770c7201f403c87bd081e05dca50881d08fa280c2d88dd903e14d765568a53157a2aeca138a670b6621e419790c0a1d325343ec50d3a1a631846af8a2ca09b41347a28a4aa07316cc9a5935d1abe40e2624c82f275210f41da83870712142c03d807d0f763124998897f261a1dd49c990e8a65b289c8358a6895f70adca06932d0fc200640bb83f315f63ab2a06c7e3056a4cb29ffcead00fe05c4a3453f98b5614429f9cd85298a4f849554d73940639f46b9907aa7cf415415d4279898e539a027c8931902013c10c8278a7cb3614a628fad27c31ad422b886ea7bf14e428453dd92b213327dec3891f7a0e3a577caef06a94f5629b955d0d91474e55a8ac91cb2474a9e9d34b10bd3e3e3aa8f8ea7970cbc8b053af820250b29d6cd11103146663059198a7534ea49d68ac714fa272c52b93af28b22ae49e5882b15894f2e54d85b31ec62ac44e88a091322218c751935ea75f20ac9b853ada75206c60d894c51af23b2497741b1836221ba9d4c9cb050d4e8664b920ea73b22c407153698f4e205289fc7e31029272e75a8ab90df6272c75ad369227e3ad434e86a10df62f2454b867506862ba41928a2520d6299c1da84451aea0a0c23d5195878a1de441c4eb59d6a465282ec77518cd3ad69b4913f0d3a1a8482e920f26e629cc1a1939d14e213148b084b3076a111475a539d86864e6282ec82720b94e6e3038c0ea0bb4da489f869d0d4219d41a1905d153a33bc547939995d21dcc9cc505d8d421a741a18ae920b94e6630385af12ce47be02a918695d33f840f783c70c16357c3ba8ba12332055c0aa810b1cfa03b4192844515d141761fe833123de1dd49d2905d143d47be1fe833106864e949558a1f23de015c6f3905ca3df181c60089670f4e220451b4de7878a379c4b34c018ee616bc600513fa6d244fc41386fb155a29e455d9399157a21e48f753998d661ad48f08bc8a7270f141968e2d0d86074c6f24d8b9036362c40a513fa27e465654b93a514f144fe89f93689de3112c778513f904e46549b9945b27262a046308a1b1abe44fa9c9c6b30d6a47849075195904e46549d28a9f152a2a7443c943ea723288c8358a64a32b1acc35a91e12556465483d83b50892517a9c5c5c706ad4e1e00b801b003225429bfc82714fd4dae7a18ad49c4f18242d78e26a6d303ac55c86fb01d6272e4e58a7c97d316ac5f4536781c219542e7507181c2173a746c8791d19226e3e9889a99db1d64676489790f6225a3fcc87720e1116622c87f8a5031d9494b527b8d8e4a028c0c5b524f5105e20b9180a6770ddc08080ff26753a366bf8e8c806b2eb401a4bb98afa2ee29afc8792a25226e43c889a970321e45c049bf8eb626fa599c1791665088e1908222a6b321f48954d599056356202cc85500b109561d582549c0b25d470251fda3fa3f82474c0ad11d1424e015909287cf13841f35355887e4d9a3fcc7fb0ff1352635b8d48a48b08f49224d4b8ea6352a7d8c75d1f614d463ab9552a69f53a47485343813a538a98ec703263949f61d7927c918721e44614e5f84b6397a99ec6ab21c916661938598a6571c1ca4b531b8f8a40da8e2c33123894c5e1d893169df717fc77d4bfb8c062fea7d5c3a11f5539a612d8e689f8b1a6c7e250f98d4a4c6a7e6c0a31f9915062a090f880db0ba40364de9878637a298fc0e10caa32f2989c7030ea63a8c9298b4d19022294988c7cf04824dd2987c6811b85272e19889caa60b494c7798ad4a5ef318452452ed9aea20928c4c5f3231217e28c1c4bb23054bae07d8f3ca5cb510c53352c78c0217cca7e85eea4bf497c55652c5903a38ac2d840eb904e03aa90dcd650525327e2df8c9ea3df509c63b50d18c16319a7cfc29505220c8c1324c67879220e20a5c20f06cd03ae0a580eb1f3e319c2fe8fe1165f20a441c8a2b050e0ed41e280df14da290c9a28b2e98cf3e7c55d80eb02962a748df8c67151d42564148a589f8b17f42f98fc51c7d3f8630583c710713e7e0758fe107220ed48df83c1078a0f1c86884b3212a3e7c52491db9466286c4b78a709f3f3e7c526922f146d425684a8a52a3731fb4907503f896620927f0c0eb02963f8441c860714e212b42fe8a730c1640fc50d5095944a2a2451e896f873e25ba7f0c0eb029620e42fe860b0c0e015c41482871bce3f845128a9720462a227f0c28707fa0cc437d8fe1274a41767ea8a369bcf0cb41498295040e492c117847d05ce379a81fcba5050d3f8650e8c67143d03ae075886b0fda24cc7b3d4c510de113400b801b20ba3b1c03d8557212926de3aa8d1681d740fc41480eb07220f141da83c71a1226dc5598a771ece29424dbc4b3136e3f842f98c090c713f8630094530ca6486a4dbd1b90ca647ba075d03f105226dc0758a77155a) (q (ReplayFast.packedGroup 6 0x142ca50844112a124de61389371279142e673850a9b7720a43ae80109af7004421e83b517ba0e1c6dd8d7b0d3a1a84a2f4dbb86160c141fa847b03de2bfa6bdc3b5087a00444148d7b211a3f826d0d083151135eea598aff071134263ba90d099cf01f4330927699574c3468887a0984b181c8ca8fe123dd255e2d3869d10360cac23493ed0de925467d692ab270e3e7483d950701f6037c1ca9298926f32ac49b493d957a2a7c54884c5193124de8578a88906b47f435083168ebb1dd46f390d100ad17a67d69507270e25bc7ce44a385ce08ba24bd3ed29750fae58782b1054e52ec04d4317878e07bc8cc42618b66298204ac32f012903be0778177296e47fc04c40ef813e02849ef401189460044357907701d50046251801101d619d435686b1104e0a1c41483170c021dcc13089671a1203bc1f58a4515924b0c44083250f4e44fc72c43eb9a120fac43c925f1476250c3f18881064a4da2077cd0901de125c9f88007064a4f1ca2d8a3314ba1d5c6538a7b0fc62e0218bc829050e209c251801101d61ac43568261051234242f48d09184a0c5a2f4cd7b0bd22a0455a8a45159229bc1c991f08bd335ec1f5887914ee299451d910f0726339a1f5cd7b14da290c1c994dc862f342424b800712ea26d44f6945b14e23bd45194289878a259c19687750c0a362c02b921a84c30ed481c811d14064aea124c21d0f1108c606f835a823b0c942228f8e81df001c9074011894617a412480110c02047435686b11052357c3b9805501de36ec00c82b1087e0c941f69267081e39bc2af40ef8d621ab400f8179002e39d418f85ed01dd047625180110c020a242f48d5f27c900461448827049217a42518ba1002219d435686b1050e20a4a16925f126e098408e801f282e10fc1928231062e362c419883526aa11ec933841107d207c429680ed02a618ec2f6933284631f243ae8230823b139c1f5811c926f497ca168019087e0ac41f683f728321d7643c8abd271e29121f5c179002e0c7c21f832508220fd41878d8b106620d42fa847b021a07c2118c85f272d04764ab8951126e254c49e875d134d004641382490bd2128c84c9019105208c4008801d1b42110421f8263041a0fac31e91891822047430285ee9b4300440108289049217a44138829285a128c84c863f296605c49e786730976139c2c785810aca204c3a8925f193221e46d093b2974726344e68a0515ed004641384a30bd2426480c82891746110421f90ef05760044599949309ba504a008c179002246ba5d1c289049217a44148827285a128c84c9019296e44d4a598b3302e24f3c33984bb09ba15942ae801b064a48d440c87510f922e8c6ba87329b434e5c639898d139a281452a8a3f1dea2a2a5d1cab71b822a22599c047008617e2144c8270bd2128c14486011abe2ccc35686b122262e8c7068da0966717cc760935d18122ccca59801d08820472737c2311cdd2cce8a980c92a2210fc5994289904e09242f484a305121ab43589113174620a44a48e0d8032314e21f949c92933834302894897471ac43569511087e005a4a4c937134e25240a7894e8513128c84c901917460a2401082b715f64f5411884e7041a4f3c1318011063d0a262518c530a621eeca098289008d314e2518c532131092641484a3078a4b1c35686b1288e0f144b3832d0eea181402b8293052a281c501830b0492492c1f652c78946209c1e285e9258e128ca25c3c5288f18047b040ef819e10440775443872a33fa963d099065a1dd491f51358142027c0bb80990a120aec2ab83f0974754440bc8441087e2e8c8774c538ce605c431e91890a72010a2f4c829087a128c1da8bdd02360e1c77185e90d5a510ca2f45e9887a17a44138287076a0e1c2518bdd02363b8ca598db3226a4b1ca1f944708f611dc19283f724ce280c29486350c7e314c55688791579314e4248e5910f2314aa23c5e9087a209c1da84a31dc62f7408d92c7287e0e1c89a94b31b6611dc1fb9418a58f18049638ec11f6a006289ac50b00fa14c493b8565226a25faa21c30506160fd46d9847a8bd3128c1da8bdd023610f44eb83870bd239140588a0328a214cc31e863502e2209c339855d0aca0cb43ba881ca073044c1dd903886470c8c1278292a07340e4771540d95761beca06431f863e0fca889c539282e1f8c8894c539476314c557475d8eba329aa1fca2b14b2290c4b78a8ea85b2a3c256934ca8531ea452a541d823639f26ddcda1023a36eaa0cc847108a1ea46db5413a79e18f29d9d23b156d17a61dc8e450bd24ecaa06c755165917a61dc8e450bd14f962f785f326ba135c9f2532d8bde17cc608932ca7e70c2c18883eca7cb3024854c63d215218e25bad4ff0bf117a635686b10bd2280c5ba53b38d5a1ac49d94e45889e39129aec5ef0be61264996cc090c7943ee1728230a1a717bc608863497f3044c5fc504d8ac612e281cca070715312602180450715128e41793a909464fcc6244f8f88f611d40d081f098930a1c2518a95153e209c54e8879189248ec54c4c4989462a5c37d882f27523124530832f281a28dc10e875707261e22251c829094527fe43c8bd8894720bc9d484a308864784a62886f27c22f2433a8d7319de41ac9c38d5f27c9128e41390d321f6434c41384a30b6627fc5288aaf14ca0cbc5a249ff8b66) (ReplayFast.packedGroup 6 0x1a0c57b40d781ae1abc435886f062a2d8ca628ae881af035c0088de70d66179c35a8b6e8d6749a43fd8d3d10d5035e4a780d70d6635f464b94c521dd1ace06b894f1c0e478435993a91f263ffc43e8cfb15813d9e0f28c468d6741dc0d8c0d70d6606c277ad0351535381e06b90891bce2dbc0d8c1b10d6a3d126bec6b51af9253e4a78e0718363d9a703c94f0d661ad441591e12435253e5b9930d20ee104c35986b51b0a3bd47038f8d1ae6005c4a192ab1792247448780371056254c4a785b3072e00c498f868326254c362218b98a5c3126427250d7893a175284ec11121ad2d8e0e781cb213a2d8a574c01715d12bbe57785cca59733f451952c7841609728eec23d04ed035e06b893323b94aee6ec8de9040e099267dc70319f54a66530839714994a4637e93ca92b32274640888712b203fc3c2526b95e2221c64088c505320fe40b283e08207040c2f151dda3ba035c83b8f679ece21aa16cc2d90575497e6ba91608cff132433f4ec59d8a05927f1c10f1fc525664528af101fe256233fc67f1f95493e01f803b22b626f290dd2ab002e006c00c920f1f3a16cc88f8952a3df12b454651dd81ae306a86ac337218135e64a587da96b31bec64146838d06435206bc6b30d6a478406b85e70021035e35a86b323c20064703801712861abc955867523ba2d6474b94af1792006400b80470082035c2d98cef0b9a4e1c24e8edd0a212d668f086b30d6a47745e48d79128639f45018b5923dd48467ce8b6b2a0d47be41d86b30d6a1abc95580191c0e005c48e890f006e16cc33a907b10563e741cb832f26ce333c07f81010ea63a8c9899304a3bb478435a86b3190f1f945094c2d8076321a3fbc0110fee1ad435986af06220c346738c2d0f4a1db48ee50098ca616cc6838cbd1f96333c80486cf0da615b48f751fd8b6620943838fcb275e333a8f8c47508f6499c93c82e90342109a8f7c1af024e32a23c9c7530f2546be5568759150d46663a9875f151146262838824a27f12b472651358dfa458288fc6fd1d95444e3b8911ea20b0cac40a50fd82662772877cf450361273e4e78478a13b427431e50d38ed2035a868c3b700a60c8a857cbe3157542a6a119211142d42762c38499215138f61e18e3c8a8f15342a386cea1331bf45604be1951e2f8454e508da3522a52818c7052061420ea2483e09fc70ebc1c44b75897613b45ba4fc5865208a414a4cc98b2a33227c7c94d0fb53d16a1c89429deb0064158938507d93ad63fd909c9cdf1acc35a8a1295a72b4c00d4d5383ca354a71fcabf0f522b12710c75f0ec228d2706cf050a7a42a403d873e9c0f1acc35a801a9bcf1acc5e945e78ece179a6eacdb101d618f26bdc7f3213930fe12983b9259505ee31e8635033a05ea5b9c0ef27c22dca5f7c45712912dce07780110ece3614a6285e78fca493a144c4df0e89095e12d874881df03bc14486a100221d9c358939303a605dc04f91e904ae1f748ff90fc84af0044144809f01de1a84358817703a61d9c9c991e90bce36c441386751292095c1fa87c904161d2c2728d5f285649ac42f887927222a524a4c09f16e5179e3b3802104ba1d1c3ee8b728513004407787671b620a2424bcc3f00310a26008876701de36c428584970d86179c41c83b509b60a242708ce7105235ec5f78948892f36c46ea8019092d37563f483251862157c372812c9b83158425c4dbb85ae0aea5f7d10517dd36c62c685910e8935ee36192ad0a152dce9f383f4892f1a849fd801716e50c2618483050e8d03be0778011092e1d9c3f385a701d6206c40982e327da18d24e3c4e31c7d1ede7f086070a2a465402a449781de00443b38d7b092e008461f801902ee42a224bc01101de35ec3b387b716e6271c24b866124ce0cac6dd801b0882307c6d84dbb8ece027c1538ce707d935ee3ee94ab127b0abc3de879e90a346b449e47b782f21edc58740ef80221d9c0778851003a008461f8d7b01421f9c5f590a5169e1d14126825904164a445d081231052206c234846508c220e41f98dd50c21214600887671af61f9c07587450c7a137c4284d7b81de00443b3844119cd32de2c5858719751ede3db8cb699cf142c5038b1f0e8d03be41394b700221d9c07787e7214a03ac3a284df0b0202746e7926719b6204a077c0110ece339c41394b700221d9c0778b73138e406489a850b0036135419287e91b15339e61f8019184f05dca594b73808a011c3a549c78c6a18e40bb850b0932011a077d4b701de1f7468889c702e22dca569c4df15a52ba600d895180322cca49ecf39151524de05180a1292618d22f4ca910bd2296a077d4b701de430c00d8019008e4b8473642578e8e095c1059489249d142e3a58d650e8903ae2c585870e890046008850b1f8a1a7c70380eb08aa115c1438829141e531449993850036005c5e4893712a634243d488812a0d24de22b845508523e746b992ab1c423eb2285c011105e0a1c2858eb50d3603aa285c0110a161a6c2fe8e3f237e1a6c2f9883521a6304433093ed24ce3f8c1f6843d087e4cb487781ef0b021bda41ac177039e52ca2f4ca4512de28b2285c829002235ec285869d0d424e6414385e9087e4aac5e48f4520f517a641488270eba2ba4a1685e9293a24da285c011237e35ec4148827002236ec5d0942d106a24dc9ea94ab0f7a)))) (q (q (ReplayFast.packedGroup 6 0x1744618c4ad151d30561848c30977f1a9c5df4bff9086211c2a2818724b12f1e3b38fe096bf12fc2618ad08d87120426546bf9efe2aa43208ab28ab73bb41c583890d4e1a8c50344e9865e2ca2268ce1f1151102e3b78c3e852303ac29e419b83a21af20bfc29305220c9c117410980a60f0c602832d09de37a450181e502120b9423e410980a6011419683c309de37a4126810903ca01fc7b3847d039e06940a6410980fa08ba022c3c300a604246d180450ee2301490c8bff00fe0cb42778de902fe280c0f2814d01ca1b0c26a91a482ff16ac9c887e727090116415855b0c1a180c6d1860902120f0c029819b01a24c046e881d703ca01143bb8c15041e0cb46ec8233195e38649b880cf081605fc5ee93f317f9102e2d5801f02f24ea426886751d621444274840b0b1e336c40b44d189a21d4c35f44d189a21afea1386d3155913468e68b2b0f92465a022c777008909ee54e8aa90c822f1a022c3c3033603440298c15044a2d7c08483c3033603446e881e51b464c040298045096209ec50384d121dd09ee022855b0c1a182408483c3033603446e881e5182a09ec70c93711b464c04029860317062ff418986bf0d8616ac40b84990f4e159431a8fa31efe210a70cc55b0c0618240848be717fa028c18983110d7a21d2657c19b01a2305413d8109078637446d1930108c62e0c9088bfc982b04241e18dd106ce11bc6f4459f865a37620cdc55b0c06182430683c3033612ec1968dd90466167c54d8d8f152d167e2cf8ac5195e2ac22cfc5b30b3e173c3a994268b3f173c5ef94268337066c0728da30786014c3bb832d052637a410386c28337368c60a819b0786014c9808777065a167c90d85109b4704241e180e903d6374260ac10900a60f0c0f2814d013e1ddc1968de917fa0d842238d5297fb0f0c95d419b8786014c0cd80e5002e4c041908777052635942d5938e83371ddc02983c303361b0e1e180531f8a01fc1e18053065a16ac6ec8511096201122adc1090786014c0a98bfd1c7a03940f286c3182a066c6d18e190ab6386460a81091c7a079402983c30ee2301400d8e748ab71ddc8c385130ab63f1403f4e198eee042471e80530786054c0728bfd0d8630540f2819b1b46011c26a801b0592461c7cf82290b5601fa6d1c5f709a6454a60ac10900a60f0c0a980e50eee0f0c029832d0b4a0a4c6f48515040e134402246c380a6488c0848e3d03ca014c1e1815301ca305435e819b29f6014c0848e3d03ca3054361419b844a066c00c46c38bea1af635e80d70d852ffe11483270eee37a25fec3c301d207ac70c4bdb8b3201fa084c7770211161606b80148a0b16d42d98a928213042428280530b0a02840888bdb00423a025edc505078616140f28e190212043c02981cf1f3e0d845cb4585821214141e180530b0a4cb45ed8e7d09ae1344989801d021609945af4bdb8a0a4cb408483c300a60c846f48293044a093c8c1810d09a617b45994585821214141e1805301ca03a409b8bdb0192161428984d109a639f4191812297b700841128bfd00324c4c26b8e748b0b0324258927900fe0c9c9ae41098a0a0f0c0298771180a042473e84d9265a1454072858517b62f4409141098ee20f0c02992190a0a04240e781e50132386426a80e90a2a144c2ad92791a0201fa282c3c300a62ffc3b892191b46028499992790a0a4e626d1c05307862ffc3b88c05027a180c73e84d9275e49e46d1939706cd368e3b88c051cfa13646218123003e12dc6d153af97fe1dc4029850527214e66084809909aa4fe2999c13d17fe1dc41e180532432050c1b393331cfa04240e7809908e613549cbc27b0e954e4626c90ef8b3e1442282c13d17fe1dc41e18053243212c42b1804321de0cb495a8504a71f14449c2c563102d3e8e54e8ab31552190433b8fa297ff050c1e18053065a1ddc6ec8de9040e4d7493c8225270a010c25880530eee16ac5ff8510a70b0f0c029810b0eee16ac5ff82250a22158c196881705260c4c132535da6660a4c239838504c94cce051809f06420a4c5038472a65b0f0c0298e190a2a144c0f5855b260349e4980807e97ff0f0c029932d021a135c269811100862ffc73e532d8786014c19682931bd2081c8c18e410216093c73e84d12625460e13280a3013e460a989c043024649a6112824b0521486e2b1881ca4230c4c2af518389d2007c0915163839e1172877c10903ca37427ffc5c31049034e1d1833501a60d627d1ccc1221a1b3c24e91829cdf16142c886f69c0f02fc0c88aea9bcf0d0c1434dc98b6a2aaa6bec5f302222ba269ec8271591311e4c785d096c7035c53a49d394ea432c5274953885207bc623494f84661d22357cea70d062a7a34fc7bd13a6205206bc0d70d3e24cc35745a38b4637223fdce7d14064842359c16528811abea6286af01ae1a7c3598bbb16c62ba2359c6af0d661ad499e80d68d671abc06b86b30ff51fde3ad8cfc8d671fdc06b86b30d5e253c4a94cfb943602545244953a67a483c5e48fa320f5253e06b869f182d1fee99e92aa8fef035c34f90768d6b006c00b801912a51ace06b869f16dd1abe06b869f183519fe225847483631fec43540d781ae06c400891630fde21ac3fb8e6e8363478406b867f036224ca33fc0d712661ee431987df0c5a1e722f3c5b3072e494c98f8ea30cfe) (ReplayFast.packedGroup 6 0x20841998335110e32d445487d70e692d5e21e838e96ab208c40f875b19fa21749fa403181ae27ec2da803094270054a838c491f1a39f400d80191406005c50940318036006400b8c491f1a1bec06b89fb00623a5c41280152a0e31bc3ad891d121e00dc32491232a4617342538b55042a1c6c703884896ab035c4fd801b0032005c6248f8d002a541c3ad86fb2a46448c637891d121e00dc94f871f0d6a1e9c3ef879d0f3e146429d918100fa061415c889d19d635ca018c01b0032005c37d8c491f1a0054a83875b10563e741d0803104912cce1cd823d1d0e10ac2168337168653644df4ae9847a0e6c3ad873510420de41ba81bb0e0a1ce47f28ced01f603fc6698af1200e3f62509c39107363fec4d347fb842e387c41246e38b6a2d12012cc4916463e3200ac6e31286009496187fb002a1b8c4a18025258620ac74b8b33266641ea397ca13179100566248f8d0036006400b8f9d002a0e5c59989a6802b3e74599907b0e5e00541fb80948c67199c31940159f3a1cbc00a86e3128600949618c491f1a21ec42f87fb8cea1a04151cae92555005601292c30032006c00b804714061f2400a86b50f964a4c5e440158dc6250c6248f8d004a4b0c43d8b3320f60cbc6fc87c90036005c00c87fb054624b44909101008e2474020890f006e280c5aa8429065a261c5ab8bc9002a3a5c3ea828f1bfa229410783550806320429f925496af48ac3194b5596124aac431867515d10a8e6248f8d10f60cbc880801b0032005c48e803715b63b5c2178c8b1d0e1f246fc8bbd159e284c5db88e317923e648c7823f07c6367416382a28e5f3e74599907b065e005c00c801b008239f45018fad0e5e0f0c1fb835506ae083c068828b08de0532599c6e3128631247c68025258621ec00d8019002e2ccca28472f9f5a0f0c7ce8c070dc6250c6248f8d004a4b0c43d8df70852009496186e312860cbc6248f8d10f60dd41bb801b0032005c48e803710c22f645de87c91d7e284c0628bc90e5e2092599c42926b91fee371894318923e3401292c310f6006c00c8017006e186433d8b870d82217c21482ff28a241ec19790bd1c9224b43fd8fad07862ccc4cb8413180d2cce33d86431bfa25461368ca90da51fee00c801b002e34c499b402594061b8c00c801b002e011c0128bc9065a2d5c3b587e51b15009601287fb270e035c4fd86e3128631247c689511f5a3c2c7ce882b1d2e3d1489383f7175d254673e80d713f61b8c4a1801b0032005c0208e3d0786053430180d11d524aaa012c7fb270e39f450180250dc6075c5998fad0ff64e1c3bb8950966741ec06b89fb128631247c680190036005c0238d31255648dc33a86411e161b4c7ce882b1e8925463938e7d140600941968bfc8ff7035c4fd86e31e02250a371c01b0032005c5aa92ab0dc643e459946e380361b8c5aa92ab002e2542371cb5525561a6c4fd8855191e4e1c13392250bfe1b8c7d684ad0b6a416c7ce87fb175e338c445522596aa4aac00d80192761323e00c801b002e011c02085fb0b5e48925aacda72586035c4fd85bb1cfa280c012907b0036006400b8041065a2d543bb876b270e2f2426292c91f3a0ef414593af191e3eb29d7c3bd03de55bc1b0814ca5932d543b58bc90036006400b86fb1b4e4b0c06b89fb0b7600c44124b55865a369c96180d713f616ec73e8a03004a41ec00c801b002e011c0208293051e0ef41e18fad01f64b249c38ce916aa2f22964c5af094620726d3cc491f1a006c00c80170082280c9d7938725922f243ac84c5065a4f1c14983bd07620f0c7ce907b1f5a03ec67c8da710ba17929e3d3af270e31249648bc90b0a38d44fd52c98032006c00b804714064b229d7c0190036005c0238041065a16bc3bb8511275e20729d9c32d0eee36929d7c563096d261e3b58986a5d719d47244ffb88920e32624d3af189241ec95580190036005c02380411ff64e1c6018943276618349758faca767006400d8017008e01047fd93870ee639d29d7cffb270e1dcc00c801b002e011c02093aea5d74bac96180d71a6227ea7fdc0190036005c9d98767002227ec9d48ffaa76712b49d989fb0b6a209c8c88e96a767006400d8017008e280c3a58010a75f180473a53a98b6a4e663248b0696e31dd45b853978ece35a2624c01b0032005c1da8c489807181c3b98c0284ab09544d3538f80f20abc91c53858b7a1c24412535d8036006400b886317b219d499bcb3325553fc67728d071fe234847dd88a4a66721e436380170032006c48e890f006e52bc4318df7086a21e46839215108e09b499b532d8bf6136c2fb53138ca62b22086c111021a125c02152bb8bda074428552b58c02136c3b692238bde36c428581d10be9486e06e85ce9817302c74d81112569486641183a306ad212e43e884a9fa30cbc4128cf906ea170c2e08fd0a423181c8ca520d8ec246b249bc583126d469606b8a63154a1f7c89b519793f2035c50851878b6a449c42185cd05aa06442a78c81111e22dc8c380e30692423c4125187817e43028c1d04715e1454e340867714de035c53150ef959219ec5544fa3a77229b27cfc92b22613ac656b85cc9d4f16cc54a4e819d4e035c2824e5994e228cc53f8a7b0f52483270cce7714d9374674393d906f5368e72c8ac899b72aa43d48aa4995f276c5494c3fa246)) (q (ReplayFast.packedGroup 6 0x4aba973c3b725cd4f9e7408eca9dab008476a53e58fc21f8c00c4ddf9bbe3efa9f0c6fb0e020912252c883094a2bd29efc64910914f56550887915554f1e3cf858b0f4538e63f88e38a7631e7c3d285590a754ebe435886d1b0a4e1e0e98018a6bb0ec45ee511b889e446a9a1c18d19514cde3818aaea6672c4c8e652f1999a288a964c6b900314b0e1979442961f2c3c04c526f8ff221144238d4b0f6a49ba95dc2b707e54aae5328e4914ed3ba63828ee8804b11342258024a53f1384949c5ef0d4649ce2fa92bb0bdd4956173822aa46f36c42854c7b81461fc463d522ba5c6138c00c840d088205cc1f7522590862b2287cc44107d9401e22080189fb301fc33783272add3eb6516839d14dd3aa62fc85f309b6185a6bbc1d31aed338e126822516cf1dac5b3409ba57a4aba04cc0990135027646481de8137027404d801883c73aa40f18ab519c61e9c3dc8ac92626210a7cec525268d338e3b5832d1e8a078c6768a6f0fba2b1c40b8ce304661d1425d85810b62042474d8a2d153e0e7407d8def0bc53d163ee87bb102e154c3ce4eef81a2448a0f1c32d03c539b63dd85ad1025078e3b587dd102a157c40d85a718be00640f187bd0fba1e947368d6883c71dac3ee881b0b4e20546888c5f00321ef42af874703c609347774ea98fba1dac75487469ddf027c75782b89d5338f49b887dd0ed645ec68887bd065a157c40d85a704a2006475487449d5f499c22084789d5339b4592856b24ce39f62208b109cdb377c8f54e3d8fba1dac3dc917a9ae707bc3048e3c99db094c671c76b19ad321e1e3860510712f2630281130bea3bbc2f94bb98c922a9a501c7e914052e5637a86f30b5e18525c2cf270bf12d5e1d98d1907112d563458aa894071f9c00c49a79d6e534c5674997847a363a4a1cb6d08ed24e63f38d6712be1624a1e9273164924b650f8a3712de2a0a490d11300312476010807d0ac6485a487ca73066e29823fac3af1dc51e0e3f28e9a8e731a94438472f970a3b5a35ac8831a4612042e846978f06188a30ec6b90d6e00922f8c03b007a04a44d8454790be0bfc43143c187862e52108cef1008f006435487f480830f0441c403793ba27845048dd713e1006e2568a1c8033005c9618025190e2f2200bc02517920054a838c491f1a006400d8017008e010401b887710f6265c4a1882b1f3a08b435a8761043a1bf4390849d12c22cb49c3403798923e341088e97002a541c01b822d0d6a0bc63b0950884ab196c3d78842806f09541088e97006e10a4178802517921f7400b8f9d0032006c9a183cd004a2f2400a9507008e247448786b521221d443b49387193635bc8d686fd1942065410d90ec85e3312400a95070036006400b892d04aa10a402c842f1f3a4d0c4d342558036005c00c80251792011c12a88608423084411686b485470d641aa819105aa3aba108c2a310c210a400a950718923e3400b801b003220ac7ce83a11cfa280c3b086fd043a08443c442a38f9200da12ac7c91cd908b60128bc90fba00de012872e8063151c2e640258032006c00b8025132e00dc4968c491f1a0054a83882b1f3a0e8473e8a0300624cfc30e403198923e3400a95070eb6005c00d8019004a265c4158f9d074239f450184290062084619794a8806f31247c680152a0e1d6c00b801b003200944cb882b1f3a0e8419880318df60922012c03125860054a838c491f1a006c00c8017004a24b4116913d04a9009615180190036005c6248f8d002a541c3ad8031258621dc48e890f006e08440128863177a1f5c39c839b047a4fd41bd8b5510420cec19c8ceb06e206f42408cd31122173449c86490d2d084600c801b002e39f4501861d00624b0c6248f8d10ee0bc442f87d70032006c00b891d121e0844667836f23f908466248f8d00624b0c43b80152a0e1d6c1788bf310be1f5c00d8019002e247401b8437159e08f41cd8dc30d6a1f241e682a3168e22f448792ab16ae1cdc89985f11046348c2db837909960414025928104ee084447445f198923e3400a95070eb600c496188770032006c00b9133047a1cdc42f87d717e6011c48e890f006e39f44128ceb097e120424493870b9a3a74a5785f112412d5e4878037103e20843838705127a0de444380bb2246173c490863f295e1a6c93b42f18546006400d801718923e3400a95070eb600c49618877123a243c01b885d037e3f941788739073608f45aa8cfd15d215e4410870511220de444389390176448c2e786978ca61a5a39cc01b0032005c73e8a030c390bc600a950700624d4496142a38032006c00b8c491f1a0054a83875b00624b0c43b891d121e00dc73e8a0305463e741d0900f045a0f3439c8b5710be06fc5dc823b086a0bc439a89a704e2207c97882191f5a227432d8c60977324244548439047a15e25abc0312586006400d8017054608b439c891d006e39f450187d50fae22a421b861d96ae269a116cc491f1a21dc7ce900f002a541c1d0801b0032005c48e8037125a08b402c861d004a2ee443142a398923e3401892c310ee006400d8017123a00dc151803125860054a838c491f1a1d6c00d8019002e247401b8429268641ec11e8435086e15e4454473980624b0c6248f8d10ee006c00c8017123a00dc151c02510c62ef43eb867511521a54151457997e61f542bc8738991f) (q (ReplayFast.packedGroup 6 0x74441a409982da02620b3c167013105ce0b980988233046404c40e581ca0262076c179013102e605c8098803f007c076417d803e05f200ec01d02f9047e00e811e82470074091543b9442449c515539389ae180c2fb46478b6a191a972c3bd27254aee34681018202333a0d0caa9156619dc54e41978342065c95d4ef19de224cc78986b918913196972943b0bc2319407d8a1c808f3c7c22d8046a98b4c4c55a4c7b8a6e31ea6efd3ed1bbd05be0b78098a98717cc2fc85fb09cd52f62d98bb28de307bc30486f097ef17ec5fb5245903e210c2e2871c85c7159423b847503460b8c03f50659f96330436986cf1eb207742b688c912221332804c547201141861cd8ae9248a4184080881f104241947b28df9115152ee0c681950da5156e089855aa96f195c42154b5878e11241c3886f10da39042c88d64a967057c57b54b18c4a188c0c2848315d54b8e078917ea4e7110c23b503989c249ca4ebc3bb0c0a3bb4565903913ae4b8a81cc6051596138c77681d3207152be95c84470e9648dc1c292a6a727107c23952e3a5c617b46cd4ed583a6339a246caad091a2ad20bfced502fd48fe251822f00fa4b128a9ca6522a629821e4c5a50a2903be9e780ef0c0a259a077d3cf104e00443b78fe10792035c077832d247e4e4c31a863918be30743ff801903960f029e7c0110ede209c06b8829078a0cb462f93cf295e48449c9923f0c7218d46d98c1d08f6072c00c54af92ce1d7430853cf8022317c205832d078a259c3b785fd0c022fac91f80570032362c5b886b10e864f3c31c54ad81ae03bc41b8e0d0be552ae2708744836321bc5e981b108af115c00c42638622098a16dc32b05b62bb2a54c6b71631518e5108a4f14c6518c51c54a18cf6370aa4fca7514363c2c5245021a0422852a4ec6e92205525e3358b6c9b1b363400c527f83a249faa4ac5b5154552462da8a38a91f01f403c866f0681522e54f85bb155552262568a88a90f291c5188a1912de297aa41d47714c551fe19592c4a8ef28e4527814f144151be4968a4ca8db028404f87fca8d728cc1988a2e819f033c04c5465a5de517e9fc886e99f733ec52e545580321af460d5453889a11e2a28c19d07dd0456540833114b5010e08a8042a89310bc9df52fd86260c1440a511f93da26d40484ffb8876044c7208e5e823b027c08e48318aca0b9c68887c68f270e443c98a151cf60e744188a3b28a221ec5228c1723c211246a44831821620c43c98e7b19c3325ca29479382161e4c418ca4510ee15123c9c10b0f2628ec418839103de3d5c9fc8ffb089a00642d387eb0dea338440c806d08f933862308ce09ff707bc7ab93f9182628d423d8d7110e2447451f87c9101228f438191e5117217fc51b4f57864a112c23d4ce183de11dc5d3c44b126f11345d380188f2721f42a2c82b1485042e1c88a2f1d220e8c50a85451476042ca28887b022629147fd8c1723c24bf2085c545145e0e8c50a8e910722042c519800708923d5c22485d705bb512460b410b8a8a28ec748843d072228bc1d18a151dc628dc0858a39250e0aae078916a8217151451783a3142a3a441c880d7000e28cc21e82ab02160e22155c5451476035c5228e91145e001c519843d07220e8c50a8ee3146e1a0430c911f28aa4b541f6817102ee0b746708a3f0f2651f4a2f832b05560064501948b15a60bd449b88168f27035c5228dc314790b7621e89e115ce0b746888a43147e1bf4a2f87931479517ea3e838704b20aeaa2ac5451476035c0038a3307ee104c8958a42a47b1ea451f511f8a8a28bc06b800714663a4421e955f14860e441d18a151dc628dc5228a3b135248f2670cdbd1156522a2a2ca2f07460e5c748839128aa28540f7854522064c5488f80190b4e33840898a3728be01f403c832b0ce211f423d80d700da10a45228d45206d517e8818a4327da28e4a2f8d2b08ed517e214844917622912881d1031b21338650a81ef0a8a18fc5178a4319c211dc21e8c771465338650a81ef262a447c00c85a70a8a01b4670842908921184522928d9a8a2062670c1a9142a07bc670847aa23f28542a281ef088e043ca2f847708f606a4670c2e1251915160f79315145e447c2a28019088e043c23b847b05c233843048ba1029a0694946d287084d33860f78c0f2519151652181ef12d227842d386f90dea17fc33a869d0d5228dc8908a39148a19243128623108e210c5d885470a8a06dc670511f83de4c54a2f80190b4e1be437a85ff0d5216242c89121148a4d8c23b894308261f0c88f8a32a8ab28bc1d18a1503de3a441c89455148a21dc521931528be00642d39465087a28cc19891031b2251ac37a51038846440aa35c5a70d3a164451c931b1b22519c3dc8e43147d519e4298461134551961c88e91145e0e8c50a9455148a07bc98a88771486517c00c85a708ee250c209866b0f8623ac51986f50bfe16242c89121223f1e7488f8a3ea8bf07bc22389430cd616b473386f4a62b0c9498a545583de112423d832528a74fe460b5451947621ec5228c17289b1124a24d1370fd6066c1c4544383de182437c54398842214aa16c15d07bd435e86b85109d1f2934747868101ae296aa0bc1d30d79039e0738098a7f31aa49fc54138b221af29fcc6ab00314fce2c681d100314b4612992d0a7e3094c3b583ad1cca) (ReplayFast.packedGroup 6 0x29fc3248a751b8e2f02729c1190236125a6e3c69b0bfa517437942ab9ca64dfc30582ab1492286c02b85d723222974259839501f620dc8ed8dc702fd4dfe7298a491fc220e41e291da9ca718fc8c88fe12422394a155c3690555378626d8de0a323004453a9191143620a42da937f25ed46460089190a83729742ad817aa7b33184143519194ea16d46af8a71095a209c8c88a7ea6ff19249bf41ad835a29fa9d0c2171e3e411a9cdc32f21e14a8653d86fd10564a841b4845aa543292406b8a7509d22972923c97513da297425991fca28307bc1d9847a97a74fe45e9933d241d3c9e8a28a1a9d3339c474c4b6384a60e3a33cc6850cf22d8c54048c1887652c41278f26835b25d42da86410b9e211c0c885cd1086153c4f682d51902230431280bd02c606b43694e59865a11245f38e591116070c9504e5988920ec423a4cfb94ee33ec00ac32d0b5e1ddc9d9881d0f721f145738c3918a207b42c88aed08f20c5400a4cfb865a29dcab78a71143620ec52e897513da12b43af882b149233ec06f92c30ba2175410f881f0b6a39c40ca80729ba31d7c7264d9b94ea19242d984990b9e330406f912710860b542a78e0495e729fc53e8a1b073a175c9ec89ed136a21dc66786950d26233456784351ba20bf443048cd8bae4f6453e8a1b12ea27b44da85b310ee126489d8af5199e1a4c34a86810f6a210c42282d1119a03542e58e930e4523361ce85b30ba2004c25381df119223344528ceb0f09126632e921a86ff29741bf919f146616cc3e4817b17060e24a0d8d9b14920ecc50d8499248e1d1224cce59241e07a40ea940709322bca72cc58715e718d431f8c6086ff1f2415585d702f629742228447241e2bcc72c83b306fe1d3c26c85810c2a4502579c38515e63c1272cca5d088a111c90782ab0f92175c0bd838b25ae39648fa874112ad396690787c90a6e15fc2c38a7b1cc638dc37e86631cb149d606880cea48f1d442d98a5d13da26d45c1838914920e441d98a1b23d3318406f85d10a9a00d28c3d4bd23d227b44da918711d947a60dd8695199d461e21482ff055629f42a3868b14ea19d41768a7f14ba20b46a5950517060eac53c8a7b1e0a0e1c29b853904b2010c90750e1a1c2173246fc97513da447c66988df0486363a57bc7f91a962bda22dc17b14ba325c9fc886f10d6116c3f5920e85570aac52e882714fe192453a8011081618fc0bd87671ca60eec30588389ca71d9c143805523b6300c30385af273613643778c15038e483a155c28724ea175c9b98d5f045b2c1c538417b855629f452e817b045a305c224886d23d2504a116c4491ca608b41c488370be61ae4923422d82364e820bdc22d10760aac53e945b105229dc52e8a8110f2461c53993f1076a52bc1c48387293e046c008825b04b2483c08c86ad292605eaa57c42910c619d433d8a75002252bc95c88330bdd4fc61dd89d70c0a044c77180110bea3bb42c681d30d81461e540887917b210a48c38a1b07760e248d9c0f11e79461e63882869aab45440ee4ae58d0e454436944878d0e46ca155c22d10763e8453b8a5d13da26d432984870556355453c918706861d4c37d95231ade210c3da88471c0a341c06e818d1e66448c36c91a50ade2a042cd8d4b0d0e2b928c3c82f230720ec4164d55905e20ec9f8882c85570aac4178b5790760d0c41642ab943629243298045055629c454088470ebe12b449d921505aa38140c885d4890f08b441d8fa114ee29745198487074a0e845ab4487946629dc116883b1f4229742438d5516af2d5c50d4e5fa30e448a5abc65312ea27b41558a81108e48543d387b324b2341c86c867b14e62d5c53a4d55845a20ec7d08a770ca61d8452e897513da35542e78ea301ba543c4214d5590763e8453b8653149235bc53d897513da207c2da9245108e548c53a87a70f6a457c95e8b8321da03c406e94d8890f29dc41d8fa11466194c4f689b5090e208c2da93731aaa37f453a87a716ae286c06f8cff0baa153c6654b5781ae2a041d98e4102262d5c1c587c91cbe45cca78820b0f3d121e3298f4313ee173c2e68a1b05562a0490a854f090d0aae1d980d7089229d47718389055629ca243c6530b9a4d9c4ba89ed136a211c2018349190220942439182845b29dc52e8a7f104e20ac53e8a49045a28cc9dd876107423c7c751936707421d84a69897513da26d4a6e84ad1f56037c8c2871f0e0253348275185894e12b4a698f1f12ea27b44da9185208e41b28c2c2d5059e0d548c2804e9f570e847d5835906ba41b441082d5214553761d087611e2e1c849a08ef305aa3f4a116c22d15024a9664b91370762112460b87eb0712074400a473da26e3904952873c845b29fc4138a7d14ee21ec4f689b507620cb49698a79112e29d42c2822d14e65374924838908ea11ec08d842503e153762148445088e463c00c8a7b0f7238aa116c82714fa27b44da92d314f2225c53a83b110f63cf498780f114f60b241c487b9088e457c11654d9831a04baa69c33501b20d6278fc81f10461e22023c0471e3e517aa66d08f20da0b3402744a59d261c7c38e8217094953260f486f4a52717ec949416782ce033aa58c5ff1dd93f4601494b09c0f0e5c7e84d1d975a3472632c5d718c925e60148e069097194c4254949904e25e241ac173129105e63ee8dd282db))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd422d87771465116e01a8751008e0aac53e83a111021bec1a1826727761c842a787270b0a29d42d1836908b62a047c882ef12ea27b44da861d0546208c1998335094e221c647891f0d22370c43185231d3918761558b568b4700d41558a7d07421d4452e834309662c1411e81290376099c4da93bb0df6494c9918d8f05de09c42bd88e8808f0aac53e861d0cf229e42d18a7710f6011c54046798ed200d22d1c61d105600d43a882ab0e4e161453a877714664eec2d18a730bf620ac52482ab14fa0e842da86fb107625d44da88252742220439094d30966129c2ad88871436240406f8c6106ba192c16a84088b4718744158a49055600d43bb8a330b5e1c9c2c28a750b6a25d44f689b50b45011e15580350e4e161453a85b5008d187601a82ab14fa29fc7d088770ed20dfe540872d14f100d61558a7d06fe29e401a8679150218747d0872da67a1cb4436886b0d520092396c7eb2371187630e8a730cf22a0406b8a750b760dfc53c80479056011c7b98a488cf300d430e8a73055629f44ba89ed136a21dc43d8a7f14ee20ac2d78a4926e60d1451985a3a6fe510c31f8d91208e0b046d543458b5e41e400ac84f002900d601a8a49055629f430e8a7306fe29e44158a7f13422a043fc86790b5e2d3c5e887a7230e3fb440940358c3a29cc1bf8a79055629f44f689b526e61bec3a983450b4647a4440821d0e4212bc01a80e12309168e1558a7d06fe29e44d08a810e5a29fc30e8a73068a250c9b986fb104a0cd41998cf714ba3d8c33c84eb1466233446f85a3237a182450d49438fae4cbc99148cd92ea26d40eb81ef1436037c82d8135094e2c6a2d1c3b1262e168c9078e67088e1bdc2d489428b4739bc9d94345855629f430e8a7306fe29e433c86fb26e633dc52e882506862684540893507420d143048e4103de28cc2e89317093a168c6d3472da01e0dfc53c861d134229cc9b98a8110762334431885f0bbe461c39693ca919b0dfc53c861d14e619e44d08a81107633ec9b982ab14fa3d8c2d7897513da26d433a868b0d2a29d488f88a5159e2434a8c8a1b119a318489d84390c7e32048c78b2318a20b0453d87c9266133ee3eb8861086a461a4d0c61d14e6035c53a85bb06fe29e437d89a1149233dc22d49a181ae29d4539897513da26d44158a7f0c92366c72f46798c3a29cc1bf8a7909d629dc4d08a8101ae29d433b86790359268653b817b06d21a042a38cfb1056491a30ec37f14f213ac1558a7d12ea27b44da85d70c3a2a044d08a7702f621ec1b4906f0ea633ec4158a4909661bec6fb8093104a4e842db92571a463f2439b4cfb855629f453b887b02f625d44f689b514fe1fe46a58df701262b3c448892b0b3633ec57a86592a1933ee53f82ab14fa1ed46364c3b8c7e303a4d0c9a106d217ec1bf8a790c3a1bec5e884b319f629fc61d8b2914e933ee1bf8a790c3a26845e882ab23052f461bf8a79055629f43a986fb15020d0c4158a7f0b5e1fe45a787a7102620743e4832d25952d3e1558a7d10ee1d4c5958843108a0b4432e8e04934317ec1bf8a790c3a2a041558a7d14ba2d3c1c8941b143624d41d2882b146629fc4d0887714ea16bc1968bc310392d3e52e85fb06fe29e41558a7d13da26d42ad8a1b0df61d4c5a78a7f105630ec5248a7501be16d463088250c7e192c19a8ad5188e1e9c875835c969f0dfc53c82ab14fa297430e8a810ff20aac53e8877107617ec2ad8a1b12ea27b44168343134229d42da91f7224e126492c49a18bf626845e0811b2a41156e1d9855a8cf305ec1b48a77055629f44ba89ed136a20ec4158a4909660e5c3a985b50c8217342e78f43168a12bc07093048c3b52a48f080250c3a21ba1bfc37f15e62d3c0bd8a7709b61d2c1198bd10f920aac53e897513da26d485a8c0b0f062fac5018a1b150206ac1ce886110be10d433a86790cf622a47548a7501e238341bc847f19d52d3e53b82ab14fa21ec3c18a8095e7136c949437f855629f4539837f06d22d3c54094930d8e2bcc43b8a7f105616bc259937319f628cc9bf90f1288629ec3ee8b9a99f70aac53e8cfb109e4a12837c369055629f41cb839d29a229240228a1a8e271c4c85c4dab997a17347a1906e95e7524c5a78a8106fe0da45398c151b5629fc2d782ab12ea27b44da8af3024a5464a2186a10c7e397c53a4dab855620ac25991610dfa29ec6d587dd06a1524e5a78a8114e60aac53e8a7710f61a047e584bb18ba398a5e9d08917a52d3e84487e525062d3a1bfc17b14ba0dfc7208c14a5431114a3e404782f6297402392a0a8bb06ec4314c158b5e30545018b4e86ff29cc9b98a5d25ee28cc9bf8a7f055629f450d897513da20b41a1837f197a03748558a8110ee210c423913b24b10dfe52e8a730c7e192453a837f170603c457f94ee86ff035c5408a5d075605ec1558a7d08524af4732838516461a741bf537f94360aac53e89ed136a20ac524893523d31d848f452f784a6467c1d88e64a3230ed441c51678b12505a155c2ab23221d9c4148967149220e49dd83c7076a286c9618a5c85570aac8b3860d0c02286c9b9882925ed459e538937f0c1618145398a77104e459c53f5209973248245b7537f943629c44148a4901be0aac79951db839e047a155c2ab0d8e209ca2d42ab905246443b38a770c7e0aac53985fd104e) (ReplayFast.packedGroup 6 0x284e196881693ff21dc2e48fed286e341c7728a1304da27fa509c83b10ee2104a0c49ff90ee217c2a3886310d206ec6cc87a90f6a26348d048698f521ed45d145278b4e21a434e90370a52149a2e4c6811fd91686aa090370a4f2d4c03f426984d248f45e88e3f073638646cd85c913fe1fd46d38a131c820e44a3e801914062e0c1c3825929da137c3a280f11c0a0fdc93c85a10a4e2b348558da2959b1e9c43b884722fe18fc5668cda93ff284c6cd8269247a2f4471f839b1c3217247208a030f4e10a422492bd1b462d5c5d089ff1ff6401466d8f7f0b6a17345c38ad693ff1e9c2e48a131b3609a491e8bd11c7e0e6c70c8e4114064af45f08b570892368c43b84290722369c5d8886317b2336c33a89ff03de3fb25f0d27908c252fa4ffcca313fe0cac2d393ed1c6d27fe6d385b31742183c0ab80d113fe2b5c2e84a138b9209a491e8bd11c7e0e6c70c8d9b07221e9c509843b0fea450c1038b3d02262f84195846106ce03a45fd807f0ef6168470b881297c338ac4d193930ef5284e6cd8269247a2f4471f839b1c320e447208e9d08923f2498a8be11425405e43e8fed8f522aba7e4c44903de3c9e4369413182d381623b8475026e0cac7024e9d84d2369c5e88e3f1b4621dc5d6924f0b6652f46f38e9d21b237fa74ec877249e369c5d688470cba37fa74bc609181d37fe3d487b5140a2bdc55b4de78d2a47026d3c7a915312f466f385c984d248f46cd87a728520e4c1d08e191c7e17243b38e411406204c90987450b0200622e4c2691b3648f4a1483a11c7e0e4c70c8d5f17922e842e4801119b614149cc4bc98f522a2a2e4d0050b9252d45e442699b364264521826914b24d141d08e3f1abe3c0c5474269948609a470c839b105238fa134c3911b36379c5e88da304d22cf46a094f5021e3a5ca3e9315274607bc6ff4d41888a111c00c4b3da57a1fd2134cbd104d2366c6f38e3f1dee1e9c6a08b3d08764e4c119859116ae4de259ecda31bce2b046d38b3c9a8309a45e88d9b1bce38fc77b81131a81369e54e80a11406164455d951915664dc49874b3d9b460e4456087a716ae2aec59e8ca49a832a742d28da30722379c3d38e9d16ae204c6d393a30b0a08cc66d83870d16350274ec7c90b2254646ffd37127a5369e56087a716ae4dda5e8c3911b361e9c2248be71c820e1c3fa8bd117c31fac4364bd19aca3a5c4388f5728061b940cd426984d22f845e88ac897c3366c1c88de7174209a45f08a9d1c82280c71f90990f4e369ca3e8b83070e0064078825929da137c6ff8f3d156537fe1c88cfb0a4e47d48bf8cda9b4f2a3c54e8e4114063bdc6f38429257a369c2d3881908c24fac6188dff165938168e383669bff0e441078df1a02e0d9a6d3c85515664dc45ec4be195821fd48028ffb08922acc9b88cdb0d7e43bc6d185b5234d09a65d08d9b1bce2b0455d82690fea4014214844926e2463c6d142699bce38fc77b8a4315762a3c5f082692819366e6d38d351b3648f26d3ca431456366e1cf83a5050e38fa69ac7a9144d33ee93c847708ea07b4672c32b00fd2fce9fc887097a31f94436930d14fe2b043f280d719b6112469a8e19066e2f425e9c7e51026160c5b74bd1a1e216ec54e86b710d52d5e3b485a510252d3e20b83ab087a2f7456e80cd819a072400e40cd819a07240be4b1b83d2514a4d0d1e50a93500c9fc44a58652480205ccbf30faa4462034cf9124dd011e7328386806b0aac53e897513da26d401a8a7102f602e44158a490ebe12b41bf85cd20b6174406c8069094a26d44f68975006a29c41558a7d02f602e44158a490ebe12b41bf85cd20b6174406c80691076087c68591b70e4a29ec37d82d514f253744cd8046894b3204847872106962092034c0690aa215242528f1719c90dfe256875f103e1c84635821d043e085c7838893190215442a585d509ee037c02640b9855629f453f837f0171235e82388868ab717fc2ad40b9855602e4416445b880637fc42240b994fe05ec1558a7d006a29c44ba89ed136a0d0c3af84ad1276116c31f945b0ca6192453a80d7150202e42e89081103e16dc9b985b90f6a1ea439094730d3601dc0358a7b256614e431c892b03e603348bc85f9096b12ec91840b994fe116c3248a7501ae2a04329945b0c7e0aac53e803514e21d7c49d84ad068605ec4ba89ed136a171c4d0884519361e9c3da8a7b11562274640806b096a22d446b892b26c245e4898804924f202e406a8f1d211e1c8441281f9044102e606883431436038c1df81ef017211dc0a681cf2af5268601a8a71055629f43af834302f6210479c82d11c09116e1558a7d006a29c43af8a7f127612b41a1817b03b2211c3da8e0482f700d4538817b149220ac53f84ad0cba52040bd8a49105629fc1558a7d06ff3e8443b837f0556116c53e417b855629f401a8a71095a2c6c4d0817a963703841cb832f236217524d0c2ab006a29c425680e114fa29742e885d50b6a4dcc0ca8a7524323c9a4a1c397065e42f2480c7d516b9237e1978397080a37c442348cd8fbe21b4435879d0b120092396c3b32ad919e63ee8cd70d3e15aa30ec76b22f5116e43b8bd31501011e5198ced14b900d601a80470ed229e2023c047055600d4393858514ea1d4422d8a49105629fc37d8649224e548c42182d51c0a168e0c8912288b7)) (q (ReplayFast.packedGroup 6 0x21dc0c088df00fe50a420e8cfb08f20efc0eb8d3501f63e5a0bfc7a71076095c0bf83831b4e11646d187491c7e21dc4ff84b503561a544318de7037616ec2f28cdb0976149c7dc80188e930ed49508748896b12d441d825702fe0e0c892923d1b4e11646d183690f6621dc4d5942918062424615d00f10d1242641784c10d262ef47c48059087222f44844c038eca21dc3d9804b01b621a4260812b09e9036e20280db108e063c61549ab870620ec22c8da31b4e21dc25a87b3297a21a460189ab1a69300e1d587a704ae0e0c41d84591b46369c4ff88771c8207bc7b7931529f2006460186750d3a218c66d84292a0245fa601c1ef0dea18fca9444b590761e9c12b817f07064494134923d1b4e11646d182ed0e9238fc43b84b513fe151c33a868b19b626ac69a8e4100323dbc29385a70b0e0bd42d049ab8b6612623a4c38302fe095c27587a710521d9c1da881310721d142c080190e92390430844b58eca12d4a14821d2ab112d641d8da710ee151c3458cdb0cea27fc1d5882f09d612d43e98b2308523dc467d44b58eca20ec43b85470d16336c4ff86c705da020c3d9898d0f6a2bd4465892703be45e425a8d35009630ba25ac7a71c82006425a852690eb16342c386348e832dcc66d445982fe44da1c1c17f1076300c1c18da310ea0da422c8d4887070e0c60189ab02360e3c129923d0e820e2425d817f04ae0ed408d838f04660e241c887a7107638fc6cf8e411a69367e3b2804b04ee462c27a49ab9356300c1c184e30976095c41d8e6900320e3c1c382ed01e2381408983910ea21d9c3b58d351c7e48f40258877253613d40998f950a9604ac6cf49ab98060e0c27184bb04ae20ec4d58e6900320e3c1c382ed01e2381408983910ea21d9c3b58d351c7e48f40258877253613d45de88630266152c0d98d9f831621a24d5cc03023626aa601d2b907052efe41482ab230650a2370c6a30d4e00621c1c17f1976095c41d86e101e2044c08c8d35295644943a78751247a09a41198383070a012c13b81330632075c23d4b7b8a8e21a2370c17f0f4e20ec2fc85f50dc23fb45bd84291a8211242c186ad1b46336c5c38e3f0ece204a4d5cb832852095c41d92d71c824b741c4923d1a6a08cc1da89ab1c7d2dee41d8b832852095c96b8389071e48f41da83b3046638fc69a89ab843a4a02370c6a70d461b84a0f801882ff280c0bf8da702362dec7f686a70bf220ec3f28da3135638fc501817f1b4e046c3e4874320492dee41d87e51b4626ac71f8877140605fc6d3811b0f9236fc66d8b7b0e862d6c43049ab940605fc6d3811b105250a45df8fed23060aac22890f682ff095c275817f10521d2441d87e51b461f247d247498ece20ec3ae8fe10f5209a49ab417f90761f946d185d7140606ac3e4825709d61c9c71f88770f521ed43af89cd140a26ac4308cdf10be3fb42148cdb0cea1a4c8dc8a7b086222a446e87490ed6094c97392af0762015c0bf4749886210a441d8e3f10ee06ac1b4923d04d20164a1488e91fc634d40258ede84af2f2412b82e18fce2cea12bcbc90e92369c6cf87691076095c26a87450f921f946d182e11f4a300c7b4805485c320ec26a87690e8a1f946d187c90a161d246d38e3f05c234d46588e531fd932c643b8cb09ca713543b487491b4e16bc304850d093a330431f939485c320ec26a87690e8a1f946d18e3f0e92369c3e482e11b3e049402a89ab16463fb42148961093a2e945c1942884af2f243b48e5320ea280c12b8018a0eb41d4a1490d71076367c134923d0f5226ec53d50d78ed232e42288834a0eb0eac17094f49ca72f2472983b305c235041c44f6987763da2729c4bb17921d246d3883b1ca63fb48868cdb01ae368c2e48fca9ca7367c02a87a7107616bc72990751c7e3004303801920be071c98c84b6a0eb16bc3b487a720e9394e2d78d9f00aa20ec3b487a71ca638fc83ac81305c220ec3e487e50e86368c812d075071d394e2d786071ca50b863a48da705c212ec8124e53a7fa417a170c7491b4e20ec6cf87690f4e32e4729810f0386073c0e8804300aa1d143a587c90fca0e0c6d182e11f4b3fb42e491fa85c31da460185af12c212c423b8b95103a33ec17092671f49394e5018e628e931da426d8cb90e92046c729474990761e9c3a48d9f0ed2136c7af80551a6a17e42fa86750bf618047f68e3f10fa194c5c186cf2852165406f90d68e931da426d8d7714061d245ab8a069b3f1e9c1d88b9184a649443b48d9f1722073c00c8a03060e0c8c88984ff102d46e60bb905527da18e28d8c7a90f662734502898d26be29ea8d3c83b2752336a8d0c6b10d5a006279dc83b0d8e460c71f90171e75461640a8e2b0ff9460e8c28343107609a48c1923ca30f1ea455b5185907646147918da2a30b1dd441d87a701ae336c321832d1c56478400c844d0b6a31847b38d34a30726eca14517d99c2386288fc75120f2496a88cc82918c250a285cc7e52411427e3b38838a0df2dcc077800705553f261df927901d2427c23b4f6f940645f470b4ee595fe2e0a74ec44d2239394e50194ab0231385e5018019064a2052702c4e109c6394a69dc3391a752d4e1db8b529b3717d42f78111246d2f862ae85b097a3317c00c410d89c2138c0864b5382262e42566c8770b923fb4431854704da3b947b78d0710d1) (ReplayFast.packedGroup 6 0x31220bfc83b01fa004466d85b5107a446207ec83b02fe38640448e3f0ece03f43f28da3036220fc43c8fed10523f84a1480951a6906c60d8883b02fe386407e87e51b461f240448e3f15b62dcc15541b1907605fc70c80fd0fca368c50181ab0f92022471f87b319b620a4a14885f10c21a3c21a8c2a81fb20ec07e80891c7e1d9c3d388130b2a06c415583eb1076368c7f6883b011238fc461874087d720ec0448e3f03620aac4148b732852336c1f5914b1a690fae41d8089178e38fa0d8c83b011238fc3b381b11fda0fac7f08d3487d720ec0448e3f105250a40bf8e1904af0e5465941b19076022412b8e3e81fb20ec0448e3f0ece1e9c40980fd1fda06c45df4257a3060a1a0d8c1b10b064eba07ec83b011238fc3b387a7102a0c249fc886a811b1d7c27b408981123fb441d80fd0fca368c3e4808d02fe386443b81ab0f6620ec12b8cdb15b6217c59184590d0a10a421a85a110d237f4a144089907603f43f28da3011a02240bf8e1903d221dc3e481ab0f661e9c41d8adb10be2c8c22c8675086a05ec37a881d0c7e0cac42393ed19b6448c347819110d105ee0f488090b5a3aba07ec08d0356022441d817f1c321c9c3d3817b1fda45ec4098815247a09a42d785ad06562f243d4875f00fe273450282f31b4621dc07e9261085210bc22c926716210bce3558e9c82f7023404487a7107621f40bd8da301ae3a7466d88130cea190c76e417b8ca620ec1798cdb10fa1b1c04683eb108e05ec1fb8497888238521f5c08d0142022441d817f1c321e9c134839d065a34d440b81091eaa16c42ae8fbe85e720ec0bf8e1904af19ec321887d1a0e09b425a408d81121e9c41d8a031ede3fb40468cdb0c860bcc6d183eb0032125c6d38acd04ad125e1f5801901122faa1f5ca030f4e02247b78fed10760bcc6d1808d19b60c9440b83e78b2a230a179cbd31c2d02363d380891ede05fc06b808d08b20bcc6d3883b01ae368c1f38a030e8a138c5e8417b907605fc70c8459066e10bc80b8fed0e4e05ea1f3c83b02fe386422c8337085e405c7f6872704d205ee862817a8707205c17ac5a500310bce41d8da3202e3fb45bc8e18811b035c3d380891ede280c41d817f1c32023421f80190ad22fac6d382f304af2d5c5e4408d81ae1e9c0448f6f140605fc12b942905ea369c04683ef24ce204c2d58f550aba18ea17ac83b1c320e5c6d190171fda1ecc2e48cb1171a37dc68385470be235fc434857b1b2e1ed4690425781ae1e9c0448f6f140620ec0bf8e19081a2b741f68171011a369c12b80a30ad20bcc5e492510b4a284c8ce42f39076368c2e490171fda2b3432c84b484af006435e8325054e0fac40b855d00fd023650194ab01da2fac24b4089907605fc70c87270f661e9c3a8876b0ed248f41348089011a0f9c06b82f51b4621dc07e85270cea1ea450285e514060064569856904ae0bcc43483831fda172446f91b11b4e50a427185868bcb1ea450285270cea20ec0bf8e190ea21da43b5923d04d20f9c06b8da301fa21dc046872703560e0c2178c2708b116860bb8adc8b0f10341f7919d25be03b2293c7a9107605fc70c83e701ae368c43b87510ed648f413487690112218c21b885f01fa1c9c4e68a050a4e00642b48c4a8a4f0f9c41d80d71b4605fc70c88770ed6392422c808d105e05dc56e8bf52909123e02d864f108e061c3138625091e15dc3bf8523139a377207ec877218a10d419b8b2301fa116225ac7b31bee2dea1f3c76906bf469c5e4408d8f520232179c5a70a4e161c2d0408d8ea21dac91e883b04d21da4044808d261a368c2208a03003221dc214886304ae2c8c0bf8e190e4e281407e838284af20ec0bf8e190f4e36543488df71b4e336c7f684e30a4d03f643b8bc9218a08e4aac82f310460cbc13b820f0e3650a4025840d1a6a0efc6f8408d88521dac91e883b04d202240bf8e190e4e116419b87a9139a28140468e87047203f46d1887724c103f63da84290f6620ec06b844d19b600642b48ba3080250b2046c7b5131a1164214883b1c321ecc0d5845d01ae336c0af808d066e0f7c1f18e8706ee210420081fd01fa06f43138625091e3e6a044c83b0ed609a40bf8e190e4e1ecc1768089085210fc2258da310ee2ef422c8337217a21a402d840120520e0a0bdc877177a218c3d9868710d2016c3d4838281130bb43b48bc910761dac91e8751105e05fc70c87b30f4e12d46d1887704ae369c2f2867502f6336c1af8fed0d0e022443488df1fea50a401a840d15ba0fb472882b109c203b21afc09f0146507c2d6835f07ce383429e85f30dce18d20bdc5e5107612d46d1887705da1dac417817f0f661e9c347867b0d2221a47f6864f06be211c200817a8bcb20ec3b58751096a368c43b82ed0ed22f2491e882f02fe38643d987a710c6392421b803506be3fb4683808910d10d7e192941f0b5a04b493381ef03da4d541e5835f120912d619287e910761dac134817f0f4e035c88e930d2806336c33a8595096a1ce437285ad1b4e11e42dd83f724f250a42598fd3104912d67f69017114511663d48a7a87072734930408990ee02140448685166a217c3da8ff084af20ec3b5826910ee0c941768769179248f40bf8e190f661e9c4ff8d95283e16b412b88690d2621dc1928e4910be3eec3e88d3514f607bc096425793fe))) (q (q (ReplayFast.packedGroup 6 0x4b43a9817f1076008c7f68bc92a861ecc39a8733098606bc6d18d4b0d0e21843d487b510d228146fe8ff516a223b446a91e7236d036e09680db035f035c1af40db8b9204b43a9883b179203f46ba8da3120205fc2e487531076008c7f68d071b4603f46ba954316ca37fc06d8d3502fe1724096883b00463fb45e488631bee10a40dd8e191b320ecc7718da681b703f46ba85c9025a1d4c0bf883b00463fb45e49543105e2d943d387a9091e036c6d181af10be341c3e48dff22a2121c36b8e5b0b2a12d20d7c17f0b9204b43a9883b00463fb45e480db1b46352c3d4848f140a03f46ba9543105e2d943d3867b0d0e336c6ff85850cb2076c7fa88470db206442ca81af0f92205c196923d04d230a20d7d5430e66218427688ed073a04d206dc17f004604b45e485c90ea63fb441d87a9091e1ed43d980d719b6036c33a867d20ee11647fa81af17461fac4388429089238641ce82411d0d036e07e817f00463fb406b812d1cb6211c1fb882f0f4e1b4c36781d70b2a036c83b81ff035e2ebc3f5877b1025123e7f685c901fa35d441d89010986165c6d1873301ae15f472d86ce825b17243a9812c880b180c02990d119e607947768e7f003104b62e480fd1aea550c0118fed107604b46d1817f0b92024c2758b650f661ea43da8a050526454457b8659031a211a149cd4b01260a4c3438af7114a196449295268527341c80086d6825b008c7f6817f01fa35d45b287b31076035c66d812d1b4e01a633b864300d104b609694a9035f1724012886e825b008c7f6883b01ae336c321817f01b6165427e40db8cea008c7f6883b01ae336c321817f01fa35d45b287b30f4e500c0618da700d3211c16a806881871adc96440698b761784a5d86d31f4e209431281af018632041ea92f480471e9c01180690b5e15243d380fd00d216bc0bf883b004619d4417848f1b4501a60118bc900d2036c19680230cea05fc5e4883b00d2368c431842910be1f2406d87a7103216b437294a308f2161c23d40698cea172441d80d70d4a336c69b8da6804705fc3d3883b00d2035c60d8cdb00462eac00c8d2b1635008e2e480230ea620ec0968d35179201a418c832d247a09a4025852704ed008e41d806901ae336c0968d3502fe172407e8d7516ca1ecc3d385af223e08ec91e826905260c6419591270c9216d40118c61104a338470c823d066e09dc05492588527306c5d5801903d242b458d423b865a1012034c82f02fe172407e8d750f4e20ec6d18069247a496caa180b901b62f242d78599065640dc40e87c90b0a217c430873519fa336c2d0823b0526016c3278ff311d9166603480db179216bc07e925b02fe20ec6ba8da30b9202e40968d35105e1e9c01182930b42123e42f848f0b31168641787a7037e1a44430859999b61f2425ac58510250a4e07e8d750b92550c5b28dfe804720ec0c0807f01ba12642d991231b4e336c2fd802281b703f492d817f107609a46ba8da30b9202e4aa1923d025a34d4363882f16ca1ecc3d384eb00961dec06d831918ea09dc0fa823d04760a4c40987c910be218445c8733037e21a402d8b5f115e23b419f8ffe8527165438d8f1c81b704b469a817f01fa35d441d8da30b9202e43d987a7103a20548c285ad0f920bb418a885f10c233f40df8e1910d2036ca1483ab19f501a62e487a7065a12d40f481ed052610145e4875300d110162d7920080d310a4196883b1b4604b4417817f0b9203f46ba8b650f4e13ac02b954310c2218c8c787c9140a45ec40c85850b5a169c66d807f0032281c348843f0b3207fc0344293896a07a4196883b1b4604b40bf85c901fa35d45b285a10b5a16bc2d394a31792015c00c94290ebe550c05c87a9140a0a4c1fb840508ea37fc1d889431c310a4e0bf80fd1aea20ec6d185c90172550c4178b650526161466d926f0bca318a149c32d0f4e4bf41478293041e0ec44cd8e188bcb20ec6d1817f0b922d9493784370866386422c83b11c89172607e91868b430cb441780fd0f4e20742c2877706bd12d6196883b096a11e423d888b0b0f0ec4a148e19025a34d41fb832f18ad12d6214832d1076368c0968d35105e05fc07e8d7516ca1e9c4318861177a1f248bd88190f5216142d389cd140a2adc66d8d410d2238640348e0707ee2ebca14412d825a19d43d3883b096a336c1af85af0c1226846d1848f8b6a19240bf87b310be218c2a3903b0c4606dc2bb848f10d112d633a882f02fe03f43d3883b01ae1614350869d1b4600641928c5d102904b60f7882f02fe03f43d3883b2a320d7c06b8da30b0a12d403e832b230a205409687c9062a11648a08adb1c3112d61af80d71076368c07e8b6527da1bd437985ad0bfe01fc6d3924f030216cca5e8de71bfd05fe07e8d75107605fc71f8877202e368c06b8cdb096a50a4594832f22f9149e11e917c896b20ec0bf8e3f10ee368c80b87a7096a48f41968527089611345d580188a4f0cb444594a303d216b4a0194c1003112d641d817f1c7e21dc6d1901722fa20ec0bf8e3f01fa21dc6d180d719b635d459480fd0f522adc50289cd107605fc71f88771b46405c5b2833708b2110c5dd8da711322ba20bfc0fd1aea20ec0088cdb0b6a05fc6af8bc90f5212b48eb8ab687d712b46af83c70b6a34245d090cf01a2174a0bfc17f1a6906c68f094a9212e) (ReplayFast.packedGroup 6 0x1f7c44e8985138a44dc532839713363f4c3fd4933989621aa00dc01b126630ac617c9670bd130ae61583fd1076161c35f88490f4e008c3ef886d08523ea4a6d4933803630ac61783fd1076161c35f884900463bc41fe801b185630bc41d85870d7e21243d3802312661f7c625c86d0852074ca6d86bd052e16243d04c2f955637243248c610b9a28b430685249857006c06b80ef0bd11d066d88ed489db022c0b2401b89da00443b3801b0e8221e461580ef147530ae1fe8331043a3f545118d5f150e2b5c7a88763107a1c923a0c3fd10760f3486594190f4e1d0200dc4ed0022235c198834318561d9c7f088390c0e17f46178965134a006c50e8a1f0eba16cc6608a151ad61744412865d0ec63c5c06c907e985f30ac19883fd0ece20e42fe86070686037c7ea875d22423c6c51a4c2b87220f141e38c4a89db21541fe883b09da1afc617884918ee21e44e289850b6a3122276cc2b178e13b41c883c518970ff4198835713763be2276cc2b18962f1c1988343079a16d44c587670eba209437e84ed0fba35a433c87a51cda47aa625cbc707fa0cc451082571faa298c2058a38985f20ec35f8c2e98570ff441d8c2b131227245519327292a2124624c7a90f661ed446b83fd06623b2c82386ff0e223acca208f6d237530ae42a83fd06621bec41285050b6a30aca4889670e9217f4617d3d518ed30ae10e875703060d6a614c6810dad084699e8210984f21f45b04c0387420e5c1d189e113d2277419684492281235e1fe833111ae212463b8c03141221dc8cb85b52165300e46b8c2713f216d460189fd13ee27746af8d4313e1300e61389f90b6a0214041808100be016c02e833118062f9463f4c0387fa0cc43b38fe113ba3f546014c2791ae31dc30c8011232e21e461389fc91af194c32489fd13f2235c5048011184f309c06880df13ba182c68489e113760e441c989e9219e4f348c84c2780220ff4198835706b6309c4ee821d13c21dbc7f04c2780220e7c601c25713c2102c4f448d78c9227e432989fd07fa0cc462b89dd11ae16cc2e389f506ae45141cb89e891af0cc41fe8649232e21dc865882511ae0364388835a91af0cc4412919710ee432c041808100b6235c46288e502ca080c8e248d7866220944ce895d0dfe235a5fac76509e512162428f3e97a70c940f7956d08f601b49ed4bc995921924508899913b24dc472f4bbf80fa01e433844918c4612447e54bab957a37245d5840d16b22a025d5cdc916ca18fc8cd4b8d8876450c7714b7b89d633a45d08d3296cb08ac1b34b359e8617349b3906c962317a452283a1158d2b4e537839b14892b361a486cc92130e847a18761043a41244218f1f121242ca509c76b0b0908d611a83788a2f180c287851709b61612502c2d12566320403b891101ea4f742f1416d82da07940bb844103ab38440ea49ff8e0243724d5c25305192426411833320da1732461c113071e096c461801891bf51f4a3a8388918717fc0d742e585ca069403f48698fc61e7c154933082cf045c0b345e9918617a44148a5b10d234f455a80111b92357c4fb8a2c918721a495a88691abe20a452d85e9156a28b44138ac91d0227da434c8690bd223064138f9d159121a62f48827298a23042928c870ece00446e485cc8bd3230c3b3886910523f842f448c39052296c55e8869148a149462d48c1905217a2451c1e91d5d21a63b9860700823f848c8915d14b520fe3b686070b5e357c3db8055182a135428b8c33272920263cf87a30b1614ea227c3ed08a2113c00c44958c0e145c28a8495096d03e607c80f515a11ff66a0947d00311d262fe8f7f105218143a48b730556194c5118a3b0a0e29441cf922e8e934f3c7bf47418cf21f743cf46b781ce033a355c6a3003119f633b8ecd22d51156435886d08aa030a313c37b046638e22f2cbf911811726327889c8b431fb49fc459987ee0ff41f682aa8b2f0c549fb4587974e51922a4c1e90031149e2568a3489fb10a458444ed944e29547eb8a3e896b0cdc721448f81be2882243c8791bee226a22bc45710dd11663248e5e87d70fbc0ac903a87cf014c93485af0c12389c28b849501ca53b40a941af8d4e35420bfc8410b9904b639b82fd0e65008e41d80231c7e20a441d80231c7e03f40088cdb0c9205fca14812d1b4606bc7f681ff18ee0aaa0ffcd8527f241da0d7c83b004638fc0968da3285203f40088cdb0b6a35d43638f3b0556029c6c2844320ee1fac0d89455033607347de8cf71c3104b641d80231c7e03f40088cdb0b6a192442a81af1fda07fc3b9812c83ff20ec0118e3f01fa004466d80db02fe1e9c42f87c907ce204a0d7d4291076008c71f81ff035e0d7e908875c83ff20ec0118e3f01fa004466d86491abe0fac5e441afa47a20ec0118e3f01fa1e9c69a805512de2f243b985af1802181c8df88131cfe1ff206dc83b004638fc07e867501b6368c0088cdb0cf619247f691bf10522f24a14875d07d648f44b78d3481b720ec0118e3f0cea035c66d86490b6a036c7f691bf025b2c1c5e440db9076008c71f867520ee2efa011c17f0b9203f46ba8b650f6620ec0118fed01b619d40d787c9025a035c66d887100d20094a548da6825b036c0d7857d02fe1724096883b00463fb45e487b31b46352c34388690cb2211c0c88f32835f036c07e8d750b92)) (q (ReplayFast.packedGroup 6 0xcc41e680d1030a02f4191831106b60e148b1435b93a235cc94485ff23de2a6c66085b30cb641f44124323803629041e18017041e0cb44e888d707fa0cc46ec828d16ce2a343a8883d15722a9c37d815f06b632845dc884882cb169c8f240598006080c00b83fd108e059402c94db03ee432c1fe88470aa2005c169802b11ae227400d89d106621c4449980051049016600b802b21960ff4423855105a6235c101800302ca223c47d801b024a0cc421780590e220ea42e4416580360ff441d833106860f340c0865903123ebc55883df072207bc214887e8007080c00b83fd06620d0c43b90cb108e000c32c81891f5e2da41ef91c50722042c21481f7065a34f48a089c51dc60c8c54a400390ee432c1fe88470aa2005c169802b11ae0cc444788a1118e239c4468711104a000c2688005001207dc1ee83e108660592002c01721960b4c1fe88470aa2235c01588a111ce223c4638331193651040638165011606dc69940038006021c00289c5184e326c359488d802e00ac43b90cb07fa211c2a882d311ae223c4638c8104060cc41a181ef16d21c44472882502160f0421494db179a07dc063861f02ca021c783432385a600ac64d87112882209447385bf0b7a2232101c32307fa006c41d820326a6211c86580170e36194c8da8a228647006c1018f231561095e1d889aa8407006c4c38a291fae006c4c38a2904ae080c41d8343079a29041918a6b072a2fda191c3b106452fde4c3801b196628a25dcc02b111e227438888c7110e20942e08164930f095c101883b079a21dc5b488e506860e44a11832302152396198801707fa211c86587110b934e2c412425784ae2da443b801b27c6269450a84d114262882268c01721960b4c1fe88470aa200ac46b89330b91095e3a880170056006c46b83fd0662274441e8aa7045e29043bb876b151a2ae410f82171dd21bec4128ca11c3e3acc472889d2882193c64e422f843a005a101c01700360ff42b48203045e095c42484d1154e20f65098e9e89a3006c4e880170056235c1fe83310c9e19341ad83df238a0b14767435b8036005c198861f043a29043b58be51571095e2d38203045e261c00d89d10ad2028441e8257154e13440ae87b306b5134600b802b11ae0ff419883df238a216c219843103ee1344312435b802e0b4c3d3801b13a200ac46b835a930f006c4e885690142005c01588d707fa432c42387a70aa20b4c12b8aa70c9e0d6e7678c2b157e4f9410e8819065a2902117c01b10ee432c11782578f4e161471480228407169c101887721961e9c40987e1004508be43b83fd10760cc462b943a8407169c00b820f00360ff441d833106860f3451480df1faa095c1ab8a4114d60e441968295051a207402b82530f4e33a4424838517722fdc4e5401795a2006c19883fd1a5a0d6c06882031b3e2b1c4e8883b26e200a41c88343079a31245358d9d07260e540c280bd148228a419681ef08f64eac00b81ab03a6073ca8c92890bfe47bc54d85b31982209482386490dfe3b1200bca2903de0cb423d956d01a2005c50383151bb2352437e86fb045e2afc55c9289130e1dac70b8b670bfe139401084a29a9328a46ec8a8d23de2cb4391875126d108be37e86fb157e2ae44c3876b1c2e2d9c08682e9024608ba624c33100362b441fe8d2d06b603441018d9f158e274441d937100520e446a48a41073e28a40f78efb262a377408780170b4e37246d887510c7e46b44248abf0f4e4f9481b93ed189137760a681510c122e826e4c01b15a20cc41fe835b01a220ec10193711a5a367c6a48a41073e28a477d89d100520e442d38da7065636c431f93ed109231265538505189136c60f794430dea1a748f78505177217326d3c1ef1aa255b26a4cad100360cc41fe8d2d06b603441018d9f1b4e3522191c32d1a8211ec67481e90476005c02b83229b4f006c5688203065a099c1b4833107fa34b41ad80d11b3e274441d937100520e440928d3703de55b41d484291a8223dc5e68d51017a1d443bb908f165a2a326cfc83b26e20e441a183a1074621dc08593b7145a0cb477d8d3703de55b46a08d5114261daca458be5157935462d38e2b103638b403691389a93037c5144d3d86860e84085839714ca3d04a114d37865a450269ac0430031080e19883fd06b6211c2e3820289db4f943cf42038662432c011877d07fa0d6c1fe88470326432c2a8802911ae0cc48249047111e228446388e72882192480783fd108e432c19885c701b220940b281b729b62f34276820292670ff442390cb066224cc8194d33a05e536a695c7ef18b533ce7ab93f899d311d499291f098ef306c3f5854922712b4663b87eb0fda00642268c770ff61fb4a2f49e793a226445684309902620543a387450b4e16bc18489e704b931de3fd8c5b90da21ac22593f8989710a44364c2b803626444e888d729b62f3414e815d29652cc6553887d154124ce30f8e1f03ee47123fdc0d700360ff43fd8aa726b22a823fdc3fd0ff62cc443e864310921e9c01187df10da1f7c00d8ec9295224ca598c3fd27be20ec00d87fb15622da451d832d130a271446b83fd06621e9c01187b50f661f7c89b917b1032409c3bb876b1eaa0e5c55687a116623ba414b82171d660f823fdc0d70036235c1fe83312196211c8248b6100461544741864f130a) (q (ReplayFast.packedGroup 6 0x28243ad826f0de2283443b885f0cea22342eb8cb113fa17744ee88c1aa3238922eec08101060174042805b00be001463f855114121d6c13786f1141a223443b885f015202ac09985dd17c52236137808101060174042805b00be001463f855114121d6c3788a0d164610a405680a904ee08f44f4823313ea4bcc4ee808101060174042805b00be001463f80ad01521544504875b04ee08f44f482330156439c09946f18c1a15444468a0884df09bc50685511412187c50891970de227f4320855114120204041805d010a016c02f800518fe1d6c05680a9015602bc13b86d1047a19d460b89e88de309bc5068a110102020c02e808500b6017c0028c7f0aa228243ad8267015220ac67089e513d23a4411e901084df28442a88a0904de2794378839b074a27a44ee8be70226305c0788cd513e91bc613789e514220204041805d010a016c02f800518fe1544504875b015a02a413b8233047a27bc4f446b381e243f2137ca110102020c02e808500b6017c0028c7f0aa228243ad80ad01520e84001826f04ee27b44f4823308a60e3c93f90768aa3212c0028287002227e42da8649160e27c46af8c6113b909be040808300ba021402d805f000a31fc05680a907264772002c6b314121d84806855100ba017c0408083010a016c3598a090ec20014107826f235a2e8a359c005041e099c4138287141a1acc3788f0f0ec627c441f8d568cb318fc4294005800a279432c8a090742223610e87611e1d196632c884b904e283232cc00513ca19644fe86b31f9d196632c86f18d660e7c4ee8fcf178e27f2359c7670d660e441c9839f107227a44ee860b215627f443c8a108d671d9c32c89fd10f242e450846598ece02a40558fe10bd33d744ee42eb904e2822002c659105628342f48004811302a405583a50269001602e805f0102020c042805b0ec209bc4158a0d00460224068882f174602b40548d6f0c7e448c91d908113f227f44f890d3000a16bc4fa82eb0e8e398c11984bb04ee3f2c1d286750de22772175c7c914061a84a8240898aa21acc04489dd074a0174042805f0106016c040826f174602a4055813500460c8c3b086fd05d51ace2a885e990ee21f450889fd05e70bcc5018c5a811302244fa85e91056283443b887d142227f417986a5140621aa2f4c05d010a017c041805b010209bc5d183bf10560d9c50683f7193515464158a0c81130174042805f0106016c040826f17460efc4158367141a0fdc206808913da16cc425920513fa27a464d887719c22842191c023108509be13785e9141a154419186b304ce20a45048d57015a02a405787dd19ae35a4736823309761a7c93c807f04ee13d48e381ed07224d3c4f88b3b1a8211da43fc9fd142250dc7d386810e9227d2359c7610d66282241ec0fb02651ace414826e86470c8c506465990522822191c829141221f443b832284e7229c066426f93ca1964119821d015a02a4137827307420e7c3b18a0913ba357c4f846598aa2335a30fc3a10c1b20ac4f245e98aa217263ee87b90f3e1e7440a88130d3e0c0c2bf855300322db403f8853033a2c3433c45518ed21d441add01b13e10c8e5088d2b13f90b163a792b707150a0656493a3215d08de4228b2b248a10041ff89ff256508be7f2823717be15ec2654203a25e1b4a0fbc1e90dd606269f2881882c30efcab640c78f4e08ea02cc0c700b2181c61740c780b2031c54f85fd185d031e29280590bd234244148a2d174a296a02ccc2f00b2209c564860d145a18047408ab5105227dc52d405980b21814460405980ae17a400bc3c5065a1dd45b88829052a081c91f40058bf63782001cad10006001400d8ac716d22912002c161018e2b4400d8003158e005c01588d707fa20ec1988ab526e2309c865884705a615444478711118e209402c8005001207dc841416195a2000c19680c700362b1c00b88d706620d0c101839107464edc5168d371a8210a46d394db179a284c0fb82c5155605840c4420395a2000c1fe8017041e006c1988357040602f419680c711ae087c10b8189196628b41e18f411b4e0a342148d4104660dd4537420387fa0cc41ab8ad100060f7c2148f4101be28b20c4c9d900561d4450987770ed62aac5488abd0df63ba46508aea818f2b44001801b07fa20ec19880c726e20cb40c4835719160614516895307bd062656880030036031c196883b26e22b1c1a1839107464edc5168d37085235045e68da702ba284c55540c795a2000c00d8ac707fa0cc41a188471fea06247d78ab507be0e8c9db84291a6e28b202cc3fd108e005ca6d8bcd03ee187c002400395a2006c41d8203000601649b8822f003607bc52083c108522f341e1832d2ada005c10783fd10760cc41a183cd018e0a040c0818902ba109c4248aa705d238fc388883d104a369c146881509a235042cb87dd251201d47d940c78852536c14b8bcd0036005c107832d0662031c0b08825154e1bf4622883d157e255c3cf828d140e0ba46ef428186b6005c00d81ef14820f0421494db058a07dc5e68ad113a2235c1fe8331079a0c8c14081ab03a61724424863f0de6134462345c98f662ee2268c5ff274d0a060f78a4107820c441e1832d140e11746d38a0b107a0a0437d900507531414412435b802e006c0f78a41078210a4a6d82c503ee2f34568802b11ae) (ReplayFast.packedGroup 6 0x66437e810713d220bc2848a0d082620ac23a89e5078602349e5812913e227d40788beb07da0d14754801905b60aea284c06f000a2784119805d00be0204041808500b602645d18899194a280412682510332008c6b788d50f921f9c501885f164220d433a85190c3614244fc48d59ade18fc64d83f7000a27843b5806f049a094419691f713f20d6c4fe86f113ea52ac8d08b0e86b711e440d81e906b5226604c81991422017402f80810106021402d806f04664c342218c7f11324c8a0ccc05d00be0204041808500b62e8c37e806f0466041c4f4826f13da0cdc4f188250b6a465a04cc26f00ba017c0408083010a016c0378233020e27a404c8c7f26461f240cc89ed13c63a1c6258a108333017402f80810106021402d826f00de08cc04c8c7f26461f24083893113d200144f088d508523ecc1ba8e4f065e10444f283f30332372a46ac05d00be0204041808500b601bc119809918fe4c8c3e481071c8e34e4132409980de08cc08389e904de02644f689e31d0e28440eac4291731026600289e10ed60cb47a28d690fba01bc1268251127a499c03f88d513fa1bc44fa94ab255a026422081e1022e075246ac1ed10363abc1ad48c1908a315459145e98b4e38b4377435b8b4e0062037c0ad000a27841ad8a010bd201bc4fe86f1169627d2378c6d11afd01be00289e106b628040378a110bd209bc05480ab11821f242cf89dd10be1bc4099867513ea03c499648c1800a4ecc4f0435b86b617a62f489fd111a284400289e10dab1ddc2d78d8327f24ecc11d832d0fd600640f48b1b00da1bd22f4c88d232e00144f0887d141a20ac2cf85e913c9183632186d486b709bc00289e1015202ac2cf89dd06b6283409a80df0c190d6e46089e5000a27842cf835b13b9230600289e1065a1ddc1de828d0ea6083c59587a70476355a446c00513c221ec43b89fd141a005600a823a90bb1f0c5b6459f8786167a41ec09900fd1bc608389e904de02a4055883c8bd33c2c4ee448184a613ba1c6c253233e49446a04107871a27f4240810713ca10f44f68003141a00144f083b1065a17a43e18ae716da38ca2f4c00513c208ec0564481820e2794137800513c202a40558d370bd10e3613780a9015602bc24080f10266277408989f522d60e348cb4481800a27841d88481171e2842240c87b015602bc24089dd0de21b5a240c10713ca0d6e13780a901563d72083c00513c2041c02280ac820f02b4275835b13fa2774137800513c202a404280830102017c055805b00ba04d409980d501e24aa463f8753020e27d424086d18cee1a048cb4481815602bc36b86d110f619048cb41078102020c02e808500b6017c00289e101e24aa463f834306d226744ae85d7020e2dac45d88bf04662354749890717be132c006848104421c82398c6a31d81023605480af095a02321adc00513c20eb41ad4621815602bc33b86d684df09bc4fe800513c20cb431089e507460e5c4ee89e90e6221ec5088c17089247844368f670186504a398c26f13fa18844f283a313ba0e5c4f48d7f0de302bc33a8c1714221a044fa81131dda17e430184bb246227c2310c26f13fa188442a91971056283443e86431f4d1886508826f105628344fe887b0ca609bc7d389fc84df0e4400289e104de27a41cb839d13ca27740f7832d1e8205842149279084216b450683e7142221dc2ee861f97da1bd22eec56525190f9e2d68f57089a4fe400c86f50aca5302137c39104de27741d189e506b70d6c00289e119c220ac5088a0d10ee15441f3409b8fce026a2a8c32d10c2217c214888b08ea07a41fb93e501b621121f3c00513c23384508882b141a21dc196835b10c210a467d84750b5a0fdc896881886b700144f087c9065a4ecc4f8805706b61d443ac8c4314010d6e00289e10f924ecc1ad426f87ce0e4413789e5105e00144f080850106020402f805b00ba0cb47a0956d180610a421e8d4107ee28444f68da706621dac5098c7f13f21bec76583df0c42218a1f3c39104de27940f7800513c20cb47a0956d1806350450885a710ee28345b687c32206519c37a426f815a00144f08777000a0f9c4f040ad93e21d7c80d4005815a27d42a88a0904de02ac057800513fa0e3643d8c288113440c60740058aa2282404483a513ba0204041805d010a016c02f800518fe1d6c05685dd074227944158a0d1c4a18240f78c0f0c7e0e441c6842918f211da2eec5511412022413788770c3e28321c6c0ad0aa2282404483a513ba09bc040808300ba021402d805f000a31fc3ad8e2510c6059633a9518815b15445048089074a27741cd89e90742279413787f5167a10a44158a0d10ee218c33a8d570bfe0592044c38d13ba0204041805d010a016c02f800518fe02b4054855114121d6c13b823d13d208cc055813301e202241d5838a81131544504838d13ba022406f89e4871b0204041805d010a016c02f800518fe02b4054855114121d6c3788a0d04ee08f44f4823307660e344fa843b228e279400189ec871b09bc2a88a090de2283443b808101060174042805b00be001463f875b071a218c33a85d70d0223044fe438d8102020c02e808500b6017c0028c7f015a02a42a88a090eb609bc13b85dd0e6208f44f482330852217497989f5076634a41c645dd8102020c02e808500b6017c0028c7f0aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x233a083c04113b201744e888770b6a192489383f723360d9a057c03d04ce01044ec803b06d2482c094837b135a10a405789b9033227244da84db081a0fb4728919d259902be02e89d1007200fc2568bf48083035c4e085b5008226b408383eb015e26f40cc87831391010602089a9015e26f402e89d1033227241d092fb0be1010602089c501ae2704320805d13a213944d680af137a16d40cc89c918c226945a989b1072e17c2020c19913921dac05789bd09ca26b40cc89c900ba274402081b1134901062ff8eb5008114263b884fb89b6180c6cd44e5815e26f40cc89c90f06041c06b89c10b6a0fae58389b8820f035c4e08649020d09363af8f4a80bb493c0cc89c9256a093402b83eb105201721f5c9a90332272495a89b90ec609344d28829135a0e7c809424d8332272401e803b13ae181441489b1135a0cbc12689a907260de2126c76f18cd06660cc80af137a09343aa87571372512c4d443d390da21ac9c180c2876f0ecc2248ee2833306644e843458fbe3c4c012886c85d720ac4d642db8d4652c2137c3b717f1093601e803f17bd06c61d18039007640aa0ccc03d007e363a083c82b13a902be01d803f22b502b61e988628157001466780ff297a218c2a3836f203d02a653f912714e902667478a50810b0adc157817302d214bc03f40838f72209c4158a5701062ae404c86fb010a214c466863f158e02a431985570cd63c443ce8ab10b6a1f8433d8adf2a060faa054c7b9104e20ac52b80830132021442980a90f3a1e8c9f280ad15fa02ac24b82db13963c1461040ad8f72209c4158a570106026404280a90f3a4f9455c88530df63c442da863f015a33dc53540ad9c82318451440a98106209c55c87b91056295c04c8085119a2b1c429863f0a3202a478891eb0b6a02b46c88ab10cf6188a056c7b9104e20ac52b808301320214429832b291e07dc2d7881908f24f9421481d31aee111c6098c7c81531ee4413882b14ae020c04c808510a62bf433486c910d202ac316832b0032307c24b8c211395020e3dc80830fba1e7405488530aae02b47148afd0cc616c481b40ad8f721f743ce80a910a6155c41380830c3a29043cf8a8d1056295c8f5874f12de082c1858a2904ba39047c685350afe53b481b92870ad502a604187dd0f721e7430e8ba1104e29043cf8a8d1056295c2098b6d084610942b5852f0a56154c40c874f064a11ac237896f09ca0ae400c8a2900ea04440a64099904e1ee404c8853015216143338afd0cc651fa054c8270f7202644298f110b6a02a2055c8270b0a3e1457e40a98c7e2c1c5464099904e104c53e8b6d0c663c442da882b14ae2ae437d8eca810b02144138b6d0c663c442da841315bd02363bb917a810b209c37d86fd15722afc041c7690b91020604083c50ede1f747b08d69065a13ec40d408190521dbc3ee8d69065a1d74037cd8b0b02206a02fcb55153901763ae801680b72a740d08fca8083030c97f403781f60de41bd8823037e3332013c005004e3f7c028400580de28240468005002227e2002c099141a02a44fa8037015602bc00289fd0da21832002c08101060174042805b00be023463f80a913ea01bc504858714221a2c002860719de27c2002c099141a1924020806f141200143ba89e0808302b405489f500de2824638804113c902b60378a09000a27844ee80ad1a1227f2056c0a913ea01bc504808d002227e401b8620815301bc504800513c202a42fe8966815300144f0806f14121dd44b38c870c02015c00b403780de2824425808101060174042805b00be023463f806f141200144f080a913fa21e450881b113ea4a9436889e919de41ac01b40a980de282400289e112ce0204041805d010a016c02f808d18fe48442fe89f123b227d2046c06f141200144f0882906be02a4046806f141227f443c884a815301bc50480a910522792054c099141a01bc50480a913f22dcc00d89ec815302a44fa8099141a00144f0806f14121dbc057864918e227747f0909b13f902a60378a09015227f42fe8099141a02b431f864913f22f045b98dc6815b01bc504800513c21dbc05489fd020e2bcc4ee80ad13e1041e0378a09000a34244f040a9811a0264506885500de2824363887f015102b60378a091e6a0a1a054c06f141200144b389e0813301bc175408d942201bc504800513c21dbc85c406f800a2784037808d0ea21d7c3a989f1140202644468a110fca2dbc5cc832d250638b45034099813227f4046875314021d7c4f8826f015202ac37889f509b635fc33a85ef0bf2180c3594099811a1d4c500875f13e200144f08099141a0cb436a93b3047628443e48a030f4e21dc0f488c0813302343af89f1000a00544f0408d813201bc00289e1065a02b4508919701ae041c4fe887d141a523c415808d0b6a19044f289f118c21ddc4ee8d611bd1041e0568a1100de041c1888936820f00144f080ad14221b544f8805d00be0204041808500b62e645dd894518fd02b604c888d01590266037800513c208cc137805d00be0204041808500b602645d18899194a28041268251065a066408389e9068a10a41ba837b10c60cbc078867513ca103428489f50de203ec4fe816113b9142691585f8868b00144f0806f046609bc02e805f0102020c042805b01322e8c44c8ca514021dac1268251065a) (ReplayFast.packedGroup 6 0xd0c068819306ce54c415e90c522c2229444888a91162246446e80e3001603fc2f1837927c2270c26642bd807200140c9834306760cdc071945b1162125c1f688a5085210fc15e8546859720bc9b8823510460cdc2e7803501a2125c1b3953107da10a421f8863057b218400c86750f9226cc93b4293905e4dc431f9019046a208c19b85cf006a034457d8b64846b00e400290bd218a08d454a8ab3130a52f489d8847108654ac99a4235800a00e486290bd04da22a456788bd052625f451b8a9d218216e4691810504690a4e01c90bd0b662eb434080aa84f70494275882b000a2a7c55a8999105e4dc4a628ac91982211c912952b0d5e0b542a78af51d72249c101425780ba02b4092882f04ae2aac4158bc884af04944158039105e141474493710d7e218c2a3843704ae2aa454e8ab320762ecc76c827b030a32a212bc00500720934550898508b1093601c85471a0e25420d6ca75035a29da0b6c6450d062ccc83240af800a2eb4165405d877e093402e82930b52095c057816d2886155c2b2860903de4c6437b807d05d6204c2868e6f27e61b140a882bd0fba39740109216857b0d8415e946d09aa1d0c10680e485d7095c1df824d00ba0a4c2d4944303de182437b86750aae159431f807d015a0104022876906060bac068815101e207440918bab1dae00d2181c79d27ca201c0e9847a84af0efc0b6805d052616a40f786090dee19d4a2185570aca18fc022840d08ee110400c859116ae095c068879d05d732f454f8a9d152e2a6443b8dc28527182493c824d03de01141df85af181e02bc33880e904ad09de76b917f14e90936126951884af0d9c0a8953126520fca0c3c3dd07c6061c7cc424d877e1a74350816d0031066621f83ed060611ca0b6c60903de16bc5e98c0e815b001401c8041008a0efc518882b14da05b412b824d04ee02b406b8a6f052619d434d885f10c6151c530826103323d946f388ec8597436492c4199800a00e4423840110860b541fb897114c2098465e94bd2276379c0688ecf15ea0d9c4308acf041e3d3a056ca6305260014126882b14da0efc0b68277108e16d44b883430cea0664311862514de02b45ff4293aa32093213bc24d0c1207bc61d4257808a1d84518424d877e20ac0b68a6d008a28c47d18005007229944b8812508b2298c06b8a6f18da211c13687b3052629848a9900882db29b40b6902680bb182402e404180820e6c1268a6504ae180c53091530596298c06b8a6f04ee09d643d900884af01041cd824d008a0efc12b82750596298c415839b14ca035c5378a6d1f460bac90a4293800a00e416a887b12e213ac73b90b514ce4d44149915126850bae3d380d714de39dc17583652a6205443cf80f127ca3cf40888a6085d7457c1b3934f01a221a42e7907b04c21ac484e42cb80820e6c12682cb1056409a165c005007201041cd8971024a116413b427580820e6c13a8277905629b213ac1e503ae01041cd824d14ca049443e93b90da6454c01c800510fa1b4c36c856f0b2a25c4275882f08b2298c06b90d314de1a1c90a884723a20b542cd8925124e229457a82ed032241ec2ea84d71795095e020839b084229b4126902707ee3e8c423424d80820e6c304805d14da06c453783bf02da07bca8c8675181e43cc687847683630efc0834199877e05b40f793f9089611dc1fb92790b52431ca21410783de041a0b6c1ef10ee29bc083ccf32a3102be30481ef181e47945e9847701124fe49d581d30d8902262d791e517a61b8202ec1ef077e0222020c0450a8a01740228793020e01145188125015e01044218023216a2bec89090d51465041e0228125147a496c37d80af01ae291405c80410072001406b8a4512d2211c42182d50f4e008cabd8afb035628cc2008af6815f001401c8969020d017600280450f2601745188969077e02bc415836716ca290c107953124aa0b7c0b680d7148a066451e925b0df61c7c89987210046129c0b080b90f3e28ec3e48df7266506660228793146201741df80af1056290c1b38b6505be05b406b8a4524aa54c41078199235a28fc3cf8e290f921fcc56d801921f253420ccc0450ea2424425d84db02c228dc6278a3a82db001401c804512d20494083c459147102be022879300ba034407480e51056290c0579123147102be022882b015e18240b085af23ca0c949fd40af9486035c5228a3b0ca6025c01187a70d9221a44558019203205b4958405d808a108452183f7108e010631f8653147600fe0f78e968077306c00c40398332272401d89a90082271401f80af134a01744e88039249e26e426d90b5139a48ec4ea810713620e742f882ea820f0cb43b5825707622e4465c882b0945010601d89a90332272401c924f13723fe49d986a7140500fe02e89d1007626a402089d910ee21ec4ea89c5002a00fa057c199139200ec4d4924f0a1200fe4dc803980ba274401c803f049900ee02e89d10ec200ea043ce41007b280c94a403ba49e01044ec805d13a206644e4803b07360e941d089b1134a26b40898ffb167a10ec3fa89c10146138c12c8429170a2e1c4e2403b8076404c4d6403b800a02bc4d88039007a09d41078277059601044ec805d13a206644e48087007625541d5882b13aa21dc08389c11ff62694098813301ba03441b383f724f2211c29f8653111e)) (q (ReplayFast.packedGroup 6 0x2b40208045077e049441780a7020e0d9c0be84bb09b6135c0cc8149027217cc0d68e110d7204da0d6c0191eae1b020ccc07b033217cc0aa81e50d820064192867e833312ec2eb8125105e04442f680cd0032306c18f813682fb0efc0838367014e002c4158603008a20bc0be85ef0bea19d409c8199036239d43a885ab0a1e12742b185550ed211dc2148263258208343ce830d01864db20ccc4b1260e143a083c0a700fa01141158209040e06641b280a700f602a4415800b0c06175c0568041008a0efc09281a1020e322406141a183ca04440a841998412029c03d80a91056002c30185d7015a01040228125105e17bc84e8ad9097600741f9803b026f4dc40d0403ba95200ea083c1f3003a0fcc36085890b2250f43d28256814f04dc00586030bea029c09b800b0152041c0d68603008a0efc08886c11cfe160c2c881390a1a0d9c13d83bf06ce0b7c94540a7826e029c0054137801602a40d6882b0c0602b40208045077e12ec26d84d309ae0a9c0cc81eb00fe17cc09b8c3d044e0d9a0ccc82f26e2175c1df8125034217cc088819900310a9e1df86c10bda07940e9815108e603a467241ad877e06b4061844b054e07ac03f831d08e90a9e061844b05270efc23b427b858608aa0d6c6030bde427414941078016180c08381eb03ca01fc0d6827b0bde0a4e26b803a84f707ac03f83bf01860c7433f41ad905620bc9b881e50152002c2eb80ad008201141df81250ed20cac23a81ad0d820064053843f046906b630184d7014e05f417389a282fb05f41b341078016180c1df810709ae140c0aa8157022203a400c807f063a11f2083c82b0016180c1df882f020e4dc42f78f570185041e054882b0016180c2f783bf024a19d408380c3089611da083c82f08ee10a44318bc9155502a6415882f01ae4dc486983bf020e06b493c800b0c0620ac41780d726e202a4149827b03620a9c00c80450bde19d4192847308520c5415e82c780fe03a45b242bd81ae20bc9b8956910c6474a153c6030d5a17ba13dc00b0c0620ac41780d726e2041c0d6927901520a4c1df8021096e14342d2827a8527044435885f684f70064192847c84af20bc9b8925b22ee03048e940a981ae002c2eb80ad0082011409284bb09b6068424b80a8835b041c415882f01ae4dc40d641b181ca30f40a841ad80fa002c30183bf105e434c2d581ad081a125c0cc80a9234214342b0948c835b002c60585ab105e434c06b800b0c06175c0568041008a0efc09281ad02a206c42868235897606820d8c07b0e7e15542b0863a835b16ac41790d301ae180c2eb8125034212ec28a81390be90686002803924b632640d0833715b6392421780c1217a15f40048ebe834329e44cb8a328183001401c833715b639242178ed7218a42f42be8ebf0122031406088e7104a36741f182c70f15041e415882f01ae4dc40058603015a01148698107034212ec26d81ad026e496c64c85f325d600d20d6c1e50016135c00c832509a6136c25d882f21a6041c0f580d70c0602b402283bf035a49e403f83672482089c01a8c3d24b6054c27f88170f922b6c64c41ad8016136c25d882f21a6041c0f58603015a01142d581ad0cea17cc09f85170aaa15849e441ad81ae00d492d8e491931068606b937121a6041c30181a10b56145409f85f4834307ac30183bf24f219cc03f81a106ce089c2fa813f0e7e30f473c85128343180c0bec1370be9041e0f280a9020e46840534107881a01141df843f063e0fb415382b505624ffc5b280ed02924c22054c40d09a6135c00c843f063e0fb415880ec814f180c2f7400b90560104056800b01ae01141df8125068613ac05381b10d7e05b405481070852112c226801902fa29d453b8a730cee06b20bec039000a15a428284eb066e3a1c1bb823324a2490c7ad868301fe05f445289250342019c0c682028343001401c88a5116243220bec239048228f2083c0050072049406b80a907ee1afc23b847503ae079419280190fd621c433a81ad020e1b4c55089851cbd05b606b83bf081a2e242218235114e11d40f2832b02fa00740728b6481531afc05488470342041e00280390d7e14145548a43153a26540b68ab2814f002c05683bf020e029a11ac40d24e5029e0229035175a029c7c980db8fca1da490440a7800a00e402e86fb15d21f244df80a71f410176521887d1475002e12b805d015a010402283bf024a13ac417827b10564dc400580db28f236dc11a9385000a00e48628d9522c252f42d98bad0e161c0c44888a912320af444342359b6e51e4417937110462ecc149823515650a4e411868117b20dbc2f04235800a00e419d8339104636540928343175a197411a843506de229456785e31162038c35a4235800a00e419d8823024a0d0c43087d31be622c407183030ba1036e4179371046a208c19b85cf01a20a4c1b380352a620fb421488632696036c421429387ee10344238a7e801720bc9b8800b07ee49e420685310526211c11a833714fd0a4e31f945b066e10bc72483df0cea056431b400b89d620bc9b88293059651e4a5e8d95175a16cc00585d105d60cdca2d849706060bb42a380190cea38ea181c005007222a42538cea85d7001401c94bd1b2a2eb42d990c522c212144488acf12323a4c37d82bd81fe40b2005c005007251e4a5e8d950b66) (q (ReplayFast.packedGroup 6 0x2aa4a84835f027e28e43a8875721722a8a09fc7491542270c1438749154204fc4e58aa2827f04fc155882f1e222aa41fe835f147208743a48aa10df6272453183b513160c265968a84827f0c2420892670e922a841fb8829149e26f41af8a390eea2734235813f1cda393c3b389c9064a097c9318a6293930874197839306a904fe1af898b17422a1451c93e5027e27224e6c7bb0b5a0d7c51c8a4f043a20649f281e91a4a11ec1e394628eeb499c3dd8441087e11849f288a2861320a4527874915420d7c51c827314c60c243d3888115461d9c7f09476861326f43ba8309087e376a3bac749154226f49f287dd088207a4551847906322732184c35f105209cc3a48aa111460c644e68aa30ece1dd418449cd9052293c1af8a3904e6298c1c987491542270c10e9084914720642d385ad11460062139c3b517ba10f413992d4937b0a1c4de8aa515521d24550835f1472270ca8449cb86be28e441f8767150a3f844e4c96f1441270e1af8a390ec61d5c542883f1545259e43c8b368e9320bc788896715261b1c7448aa90e92298c8358a211abe361c8b249678e92298c1af8a3910520a1c197821d07261dd455186fb0eae1e223bac35f0ece321ca4147498d8e0d7c51c874927e22884143896f150a0ed4a23474980b22a4c363835f1052209c5548879000e0aac1da91b317b90d7e4178f1106be2aa43ba8a930e92259a3bac35f0d7e1dd49088a848eeb0d7c35f8d09144220a48118a4e8de31bc40f3435f86be28846eb8a85095a4174302930a86bf0a1c1a18125104e2aa44e183f707fa0aac1af83c50eea110c23b8db307dd1dd61e28aa927aa210c19187a70eea0cb48bd8475138b11049f249c3904e2aa41a189c5072a270a4e2c8271552037c1ab8343065e270e42388490f5246941af93d49383114c4368591192e2b840e881cd1f7926fe43691670f3926f64178f1093730af47c749b58146027c35e49b381aa01da4d8c2cb11ba090a4d6c399160926ae98a80189353288433b8a22934f070c1c449a58cea18dc744499d968e0b2a132c0a1013e139c0108264932f074c903498f823245ca4c3d5310f4925664ac852292f3246c0f349178586245a4aec7f10f49256647882de92af16042fc495597d6280c909801884330864201899a92a726644c487cb13192546756831e928b2afc52a839714d124de5639323157924ce7bc838a92632ac454d94590cee035c55349099d2229047948a6a8bc70cbc19b8a59171229fa1b8c3710bc50ab6156807e849b21e4126490786060b2a47dc361118d23b637d8a9691ab08f407d8399046e0de421b843506720cec46a48698c4a188c724886891d30bac0f348e5895a2cb438e82d3100d235e16181e691ab15142f148cf948621e451d423781f60e641bd4039807233aa055c039015500160028236919b00144f348c18072001459a48b18072001448448af80720014502437f807200141bf44598072001422c40f98072001407c48ab8072001488548a9800a00e46d544878072001424348a7800a5372452c00500723eaa450c039000a23b244fc00500722bda44ec039000a3f4244dc039000a418235ac0390d69226601c800526d5225e0028039134d224600280391ee9223e01c800516bd223601c800515d1222601c800512f1221e0028039191d220e01c800520d921fe0028039188d21a60028bfe85470014151484b800a00e49354835800a47f2403c00525651e8e01c800512b11a6601c80050d311e2e002803915dd179e01c80050bcd1e0e002933a8e87001461646f18072327a369c0051de5013e002804e84d700e413546d1800a00e49af4073800a01ca364c00500722b5235cc00521d91ace01c88e88d0700e40028c688cff00e48494633800a00e4457462d800a00e4a6a4621800a00e492e461b800a00e4930460d800a00e499046038072001475946018072423a2f8c039000a37ca2f6c00524b116ae00292568b5300e400291ec8b37001401c88968b0700e40028ebc80ef00e400280768adf00e4002898e8aa700145a84545800a334a297c0391a45145e01c8f068a2b001478a451380723a4a281c039000a3d1a272c00500723d32266c039000a3ada25bc039000a332a24bc00500723b3a239c039000a34821f5c0391951080601c800504010dbe01c8e8c86c700e40028ebe801f00e400743618072222218ec03911050c0e01c888685d700e457842df8072001456742cb8072001445442c3800a00e445242bd8072001444842a78072001444f4091807200140484257800a223a11ac005114101ae002806a8457001444e4227800a2bd20f3c005190106c601c8cf4835b001465a4199800a00e444d417d800a2c4a09fc1e70c16055441c880503a21bda09cd1ad020d04de08380fd81fa210a083d09918621c82056c38b23b60e1a054d42f14f9029ea108abc80831ddc286400b877e002c020808983de180c0448c0e8083029c206927907ee002c41580a90d7e180c0568041008a0efc4178363006a068419b8c0b020e055c0a9813708c603c400c813925de4dc209cc84706f2290c11e8aba820f0fdc30181250b56302c09b8019020e0c9409f85f50be6140c6c086c0826f00d44178ee71d824dc433a88471c922b22083c5d7105e00640d68f570bde4dc411a40a7815220ac00586030bae) (ReplayFast.packedGroup 6 0x55486780a10b4e0c5c8f286f90b1216346e081a7093601d4a7641a58032169c35194a4803f07bc08983252ada11ec87d81a504c60c34106801f18791dce35189c68cf304fc3ae801a8c0f08747a845d3895a1d8c726457799ee521a24ac7dd0cf104fe00d84950ee616bc09f91bf0f6e163461244958036181c6af85af0ee61cc48ca91bf00aa1a9c82f84950032158c6004273876a10f41398389070e104406691ff2236097a1fac3b5087a09cc1c48387081e104406683f50616346a27ec15d06c3038c1b088b688af00b401485d2803720a400d40819b0a52a4061845680371de42bb84fd0102035c1af801b050e1fec3298d428ff71fec6af8a888ff7357c06b835f0b6a3dcc52f4779850e1de404080d706be3c2c00d477989fa15dc04080d706be16d43b6ca19144a3dcc50b45e1a5f217e22bbc57709fb13f40404577810215dc14380810ff60aaa2bbc9c1229d020604083690036016443c86530bc20aac5b9835f0b6a19ec431885f0a8e188c31281b70aee2282302cc050031136652580df1439102e05e818502c5020620584d906be020402c801b10f219ec42f87c90b6a194c302862319e2025a302cd431b41020600d80590816194c3b38879012e0c8c3d380810fba335c40992fd1eaa097410587a089b320a400d805910f241ba205c01b0816357c008835f0b6a194c26c93d9144913666af88290036102c008835f0b6a194c1438f731d09102e3b6840b0036016443c86531052001c1558b730c0a136426a92150f4e008c8618cd70fba097410593b08c0b35a4191440b803601643028b7306be19ec3bc88790ca60cb462e8b808037006c1af840b1abe20a458a912280372dcc41482ab00362942205c40b107f2dcc302c2ab0bc3006c143440b950e0d7c7bf8d4287770d7c5b9801b05550ee60358f9e820f100424b405fa04228d200bc5e1020e20a452c80171abe28ac95a80df153a04fc9a583b914864d141cf906b14da0d64410833114fe2dcc02f43b9802e041c95a85e1027e4d2c54e8d5f1456102c8358a6c827f484441f4107802e1dcc0838d5f0c0e2cba083c2870022178435f813f0b6a005c6308d5f1455017e2f0813f0b6a3b2c1ae8a7f07ee09ca02dc17307dd005e00b81070776233c5d0805b0c0a044c7718acb1dda0e2c6fd920680b70ee402d8a8f0bc22b2454e805f19de3f2c55d84bb272d233e00b840b1576041c02d8017151e17846848ab321de33bc9f88a9c877320a454783b914861d8c560934502710ee600b840b002e0ee42f0805b027e2a3c5648abb27461d5471a8a9d020e044c49941078bc220a452c805b027e16d4618905b145503be35f8d4280b72a3c41480ef14864d143b181070022005c077882916e650fc3b387dd19ae1a7c9098e4104b231ec00c40179052016c5b98011122e233c3028a8f002e290c3b19345020e1f743b386798cf235a48ef87a480b7245c467860b0bc218149a58a9d151e005c521876300b633bc25d8abb10521d9c9a28d69020d005e4c58057002e262c48b85fd135203bc55449a9945629b454e80fb0bc245fc564498b922e182c3028c3127d603bc35f85cc922f245c46783c7213d245e467891714861784008813f0b6a2a3c5838d090d7d245e618826710524d32467d09514da28ac0a78a4301de28ac06f85e118622cfc09f48758be2079a095c12b122d1dd6035892a8e930c2c96345e38bc62092308c20704bd178650784fd8ece42e21c9c4bb17c5038606c80e111d1017602e84fd1d1203bc41d805d09fa3a2402c887910524dec46783931abe2dcc51182ab0a0e443c7ea43939076017427e8e890bc200441c99153076a20e43088e411406484c3a280190b0221d46ea88132032067494e439380ba13f402c883b119e3a24414937b07262dcc4dd82aa8bc3017427e8e890ece004227ec67510de19d4225844d1632006202ec83b0cea24c477a937110fa035c55084fd13522dbc02e406f865a1dac037874480bb19d460b902701ae2a8460d8f9300ba0e6c3c9832d10e61bec00c87eb10e2110c7d083371819017633a8c1b00ba3e4c60b902701ae2a84344868d0b7626143ba8d710bc21d24557888d86e20cec19c93110a891dd621484430eea0cdc7d04873889a3d9a02ecf930eb621cc02e802500320cb47b348739f261d448d7875b18320cb402e47759dd21e0a3a4c6750bc2209227ec5bb10fa20ec27e9027089221cc83b911d0bc21f247d08f930e922b445284749824a39644f7805d04661d6c39a44fd824a261427e8337065e3e845288b8908864c342068db310e23e4c5d787c9111a017227ec39d104a13f42f0d11d1ae24cdc7c943cf950e423455643c9917a0b2a13bc4d9079102260f783bf155228e41af8aa70ec22aac43b808914c6002c5428ba1095a24ec08785ff02ae03442ea85d10cba207c2db85b900ee46da087c35f154e2a142568a39073607bc1df8981152614149858d950ba218fc05580d10cea377471b80f10b4e16b413b927919f6526c803408986be07bc1b4931501122a145d084ad200a4c2c54985050c7e17440688ddd01e2043c2f080190cea169c71b408986be2a9c43b81ef0112304c3048c0f1526141433a863f297a379c86088630a8e211c1e788a086bf20a45278827155204fc1af8aa512be2b44155435f9052293c1af8a39104e)))) (q (q (ReplayFast.packedGroup 6 0x2e40498bbd103e2a8421484a91e82288204ec23f046626041af8aa71556086451c887712860cbc80787590e561ca45428b23104a167c1b985ab0a2e123c510812f01260272152c98106be2a9c5558877065e43144a1900f02520a943ea9322854b21dc16182df054e079c28088bf2276210c7a1854f1aba041210cc877065e43144a1900f00061d6c10c823d194e15e416f88e30a020a947a1932b04011dce3a98aa282ff1c6c0bf476fa97a0b0a3b3cabd01ae2a8a3aec5d12862038a3a5c877176644ec46b44a9865e037c25485ce8e170e1473246ab8fba205a34bcae504da228233cc2b50031195e572824c838b0cb423a8baf22f60714501460b8cea21aa2fec6fd181916663218da90d2e01a22c3c6fb1819161637d8bdf025a26c21b7cd070d9e210c423836f0a9617b22bbc81f1a05140632489810cb6089a254c7130ba1091e196843d076234dc23a8a21091e0fdc123887f06b9125606f83a30b9e17441a387131049034e1d180df19fe034c1ae833305d6100c0f343f593020d7c55380df095a0fd42e843fd8b4e16b4a519279175e07140f68a0717b50fd6799865d06fd0f1e24785af150a16b41e292cf0c7e3ccc54243c58f4e1ee482c8aa4877734449f28813206e140403f852b0b250c5e2fd8316876b0e94792439f83de0ebc206843d08ed0c5e26d876919724a7c08c85f4861b288453a839d28e210bc19b9101115507ee10e8655114e172c45241a38896113400c846100da530209fc3c31c5d025e1d585ad0b4e350467d40758f92215441381a30c7e04fc03a83b5012e07bc0fd82871b22440c18b93bd05820cac1c883bf0766368423c839f243e299c214832f0619025e0d183b5027e18fc4138f830f922154246887b012e0cb41e1881908fa16547004097904e3e0c0d187c9027e01d431f882b24b6209c7c18855091a4ef44a9921f0742087404b8d0b27423c7c46043b5827e209c7c187c910aa10845b68413243e157433594f110321234196927a8347209c7c187c910aa068c3e583c510a62db41dd832d22f620642c285950b5a2a9424683b50cf621ec96d43c583461f2c4138f8315ce07ac21283b5050e20ac9de921f07420e7a0d1c1a307762db442987a7277a2adc4138f83105642dc90f43bb904e3e0c42a87c310a61084209921f29e249ec24681ef03f623aa0d1c8271f061f2442a832d078624fc5b687c3103216b4246887b03450ed64138f8310aa12343e483b5277a0cb41e183c1127e10a45b6855f0b0a2e1c55243b5904e3e0c42a848d10f6099c1da87c310a61084209921f198653c21dacb6d10a61e9c6ba90a31da10e7e4138f830f9221540f781fb062e36841cf88eb259e1e9c6ba8c6a873f07bc3e5866b1b22440c5b6832b077e0ecc23c921f14d210a499f43178b5e2e6c607430d90aa254c18b8aa3061a2ca218bc7cb160a29a2186c81f0b9a173c24284a901c21c2c3838ab683f71f240fd8d910dce4c6a0fdc5ff0c1207bc4138f8310aa254c3e4830d0a7e1f0c2d6885306a250e440c86f507ee104c2c2921f065a19d4a788505277a0cc41d08ecb1a5a0d5c77081fb22aa1c24070430d90aa18246d088271f062db496787a71aea1d7c415921f050e42849de4287865a55ba0d1c82f0d8e1f2442a88530842104c90f94f1000e0cc48bd85851aea5254412413f904e3e0c42a8ae70cd219b424680970f96068c09f8a2483472154573866d091a19a44138f83012e1f2ca4a863f1056318490f413f90aa2b9c336848d0cd2209c7c180970f962a8c33d887b034601b409f94f11a1e514209fc8551c92299c41583b316ee001a04bc59b154901d62c2910515f9007e51e8dc3147d006e32b87af012d004600d813f002220a43ae40118036007c305813f1052161c02c801107760ed4419828700ea008ca37884907ee0ff41558b7306be0c34345903b062e05641cf43bb850e19241dd43b5850e01d401183c506be2dcc1da43c5850e01d4011861907ea0ed668f82aa803f01d4011801b027e20ec414883f06be0ed46ba801f24410ed641f835f0c92004400d858700b204fc03a80230ece0a1c7f09191125a1a2c81d884902b20fdc1fe831705560e7e1f783f308822c7c3a48746862f006c2c380590e8a42443a587c90416219c2148598802301d400d85fd062e004434d87730bde1d9c27094ad10710c5e143835f0b6a006c09f88290bfa01d441d8317073e1d9c7f091910aee04fc03a86fd144e28fc4b78a8a873f0f143b78838862f20a43ae8d7506be20a400fc01f16520cbca43833107ea0aaa186c50504e71a2c632426394aa037c51341a78606247a03ac82904c6006c09f883b061a09cc00fc60b00222e841e390cf03de05540d381d100ea007c3554273850e04fc131830d00220d7c3248317143a28d41cf821d19fe00441988272862f12b40088fdd06bd09ce155832f04e6521a186c30d04c604fc00d858700b21f743b38cd70e8a20e425d869f0c1617f40758b250ad62dcc1af8ded28dd03ae07592e0861b0ed4131813f00361f743b38cd71cda1d143a4830d23d62c92186c7dd0ece0ed466b87490f3e34440f687bd16e64fb424a88372005098e4148678834f055c37986f7177e069ca7940758c163f840f783c702aa01d41318dfb03a211ec40891e484c70f1c0f789ab062d01d630581ef078e) (ReplayFast.packedGroup 6 0xed4168865b0d710ed60ca835f154e26045958725154615343b4876b0d722a1451c8373859a31d211cc3f724f221142d68d12821f13b4002870b0a021b1c18c832d14721c3c542871b06e62a4c0c5810f1441062e1af8aa700960ed407d823902664a6c0c581df0ede232238dc32d0e1e2e84192832b09da001436385a70b5a006493c807f03d23f2473e830c86e70c9437085d70e1e2a141968a3906320d7c55384ed000a1c2c28086c7130252945108c7500960ed411c88ab06e604cc94d81d703161bd40ef821b0c7e232c42187118f66089a387c32d14720c94195870b0b5e1c3c37085fb1d361bdc55181ed03d2329c03f8019154a14ac26b85928e1f0d7c55384ed000a1c2c363836900160c341e68a210b5e0cb451c898115261c3c40987691546325446a470f86be2a9c1b4800b14422a4c1968a39065613b41a189810f4e210c422863f032a1c3c03f8d110a7e2a9435c821b23591c3e2d78c510cea1414666470b86be2a9c2f2832d0c4f1d8451c45e58ea20d7c553881b0abe369493c8a8502c21d9402b83fd147114061af8aa709da10dc43181bd16461f246ca8a930356001485e8ed706f6208453a82330bca140400c843f056a531a2f2c35f154e2c8c3e48aa5231e2a8c74d8a850b8f008c635450186be2a9c276843710c619d46ca8a930b4e529451080a3037a001476b8a75081a0dec59187c90a022a8c11e8a39065a2ebc451855183da3442280cd9501ee189c54944ed90562aa2182c3050bf61cc46a04305812e0c5c55183ab06be2a9c1c38b83169e33ec119811b00fa15ac1828aa50f964c8a182c07b27ca1eec65588190a560c1400c430d94ea0d7c553830d066e43120c1c83b13022a8435f836e82970d7c553818302961124555414b8852012c002814b0366218a0c1c76507560e1c5c1823301e24a5c94d820f01a2171c63c83668297012c1af8aa70eca16e42db8823000a2604214843d177a2c8c53a8fef1ea60b2c359830318ea07d41da408986be2a9c51c8089150a1d940a5881f0a0a10ec08987f5046639045f384291556218c33a85f9254e12ec39b8aa2829702245428b07029602245d0835f075620ec31f86bf03de33848028aab012e38dc9b1847682970d7c553800501122a146b58a390eca2e841a1898107ee410c4228847154218fc32e8ce1200a2aac54994bd1bce086404b8e372ab219d43a582bd10be33bc3d890e88113060c0448c790295060e2828bfb1679052e1af8aa7075628e404485cf01a20d9c720820f2a6248344218aa50f4e13b2044c83b0c7e00fc35f4005800a052c1a7839106be2a9c43b8aab19c2298c1ce839b144228e40f78f41065a2ebc1f39278800b052c1a7839106be2a9c0448a63073a0e6c5108a39001607bc5428f41065a2ebc93c85ad07ce1d7c0028aaa8113052c1a7835f154e02241d28a39065a025c6708aab000a1d443a9881b01362a8a002ca39065a052c0c18a75069e0d0c1c8898109524ecc40d8819150a1dac3d3893b000a2a8a254c7c90aa1022641d814b069e28842548ce1011112a65108369030629d40a5834f06860e4413385e5008a0e9c5498505150a23e42568cc1286202dc2804183869e052c0c1839106be2a9c2548a21073a298c2068579887a301a254c34f0296060c0f7840d175d060e1af8aa714720e941cd8a21073e298a0a5c34f07220d7c5538aa1030628e41d2839b1442298c0a5816d228e2aac74482751525052e1a7818306be2a9c51c83a50736298c1c8883b0d7e2a843b08b312086052c2568a8510861c3c25387b300461ed4510898114ea3fd40f3826b03e627fc28290b51719060e1a7839106be2a9c0c187510ebe1d4c5428aa30952298c957870b255112a61af8aa7073a0114510418386be2cc441d86bf10861ecc3da8aa106be2cc4553923b154a20ec35f834f0722260442383f702961c3c2568a85008a28841ce8a6319da39645518aab1a9602e4572812b257e227a0a5c5cd0baa03440a58182892b1bec05c889e869f293c1af8aa7074628841cb8a6307220d3c8a383f488b71b84a58434f869e0d7c55383a314420e5c53183a1147234dc21e83f5800629d21aec32d2ad90d3e41d86bf06be2cc45498847069e32f21a4c08115550d1e57c833906e90a9693e800a848f11bc238836684332114169898104ae22dc113892703ce246c3d386c7107616cc10c87a90e2e1c442e88cdb104a07e405f880705d61d744bd8aa30fba455c9198a8484331c6c4224201800629d41af8aa7155621dc80783f7068e0d4c21e82011efe196c28088950432402c510421986be2a9c5558877201e0d4c24a800314ea12dc1fa8a3900a23edc9ae420186be2a9c55588772162210a081ca630402000c53a94d30206210410c9149091e1b341ac421986be2a9c5558877201e26045498505261644ec65e822b0692209424287070605040e1af8aa729a6298c1008aab10ee403c4c0884706ba0d547bf865b0a0203442e380df091e0ccc45d8efb01c22a4c2638de7020508060018a7506be2a9c5558877201e100c422884705a618fc7bf835d01a2171c2478efb048e00fc0f783b315262dec542409d95460d7c5538aab10ee0cbc22d835f154e2aac43b832f218a250c8078981054a08fc04e82df0a023d0c100409d854a02744c0835f154e2aac10c8a3910ee)) (q (ReplayFast.packedGroup 6 0x28e45108d3703de08e46a09467059d0c66087809b149e0d7c5538a0306320e5c1d083a314c628e451084471a6d0c6608787dd154a052c554809b149e0c3442992cf07ee104c2d68a75250a3c6451c430d86be2a9c3af89810c7e364416084ad2742324c31042cf9c1e4b3a0a5c35f154e1d7c08787c90d8e0b3c555887710be0c3455187dd02950c3659181bf10ee1d7c37d91a91a9602e431942cf821e1f943ef8aa3059e2a92183ced7220203cc0be42f7865e4312167c703021e1f241af8aa70136293c363800314ea34149ba87331526130c1a4887710be21840df82fb0c6505fe17b817e821f0b3c5548319150a043c0a5c14b1549043e04d8a4f059e2aa4087800314ea0c1c186834f87da36f43ce808507dd0c3604d8a4f021e0c3418c8a85060e1e9c68881ed08f20cb451c821d1e710c661868307059e2aa4002810f06be2a9c04d8a4f0b5e4ecc51c821d0006542453a8aa5069e2aac43b83b5078a11e418c827107ea1e9c38f8f171086208438943f59b7a204c1f68769154608f453192d5078f02143ce43c58b5e07b40f48d11003240dc03f852b1ba50ed6192949b0aa220621a7c871244e2fca186c35f154e1d7c3b08a85276628e2183c2cf1552026c52783070b5a499c1fa430787ee0c1c3d3835f154e0c3451c832d2766206c542876b1e5a2a8a186c2cf155200141af8aa70136293c3b0821d20a10c1e1fb82cf15520014087835f154e026c527881310321d44196832514722fcc5558877108e24bc42242cf821e0c14183830d059e1b944078478861b0c1c087835f154e026c5278b9b10a61e9c3dc8ae7154a07b437e8479065a428c51c430786be2a9c04d8a4f07ee104c5b68a750b5a1f0c40c832d208a28e2182c30516da19ac2d687c30dea11bc40c430585260b3c573880f1bc50b3e2d68351259e20449ad42939736214c6288ae6810b0ad41578085003214ac7e6883c82ff1e3c3c887090a8615d44bc8520821f0d7c553809b149e043c1a7839707420e8c5548a63147228840bf8d40847319b46c8866b08463f620bfc32d0b4e206442e8286821f026c527817f1552043c2d3821907e9043e1af8aa718b62aac0bf8aa910ee043c214809b149e1b1c40c87a7108618fc4e98b2310c610f433a8a630dea0cbc85e8cf91bf207bc4ed88aa82ff316c555810f085208e440c881b17361ee43e18ae7154a2db4628867502fe28e43b593bf154508e621485a71a82298c11c85ad16d908e604d8a4f065e0d7c55385af150a0f141a888530c7e08e45518b0514720a1c1e342398ed6181c51c4219887e401a087c10f060e026c52785a71022203c00c835108820fd4554410f88c20c1c214832d1472043c33a93f9155605fe1af8aa70136293c10e8761176a2aa45cd88530f4e1ee469f8aa4821f0cb451c846908ca0d7c553809b149e260437b86f5293a18fc554810f155621dc80788b0821f110c1fa409b86be2a9c276809b10ee2aac0bf835f154e13b404d887715563384531810f0f921fb43ef87eb154a009400c870303d2222c3fb8a38821f0d7c55384ed013621dc5558ce114c6001408782cf06be2a9c276809b10ee2aac087844d04323384531823d14720cb42f288190f4e0d7c55384ed013621dc5558ce114c608f451c86fb0daa3134542410f86be2a9c276809b10ee2aac6708a63000a21c45f987390cea2a4c11c8a21021e236411e8a850daa28e211cc3bf03de3d5a087ca93061a298a04dc4ed000a0d7c553809b15563384531810f14720a4c551875b047a0b3c18286750d4a4fe454987ed064a08e40b0830d944232bc6f78ccc860b21c46b887c926ea2a92167c42908863a1c53a429381360bcc555414b8dfa052a10cc5a70b5a006493c8c1b08960c94a2b410f81362aac087817f85e62a8a087c09b15561b5454284ed0df6043c0a5c35f0b8e2a9a087c09b04222aaa04dc4ed021e298c04b809b065a0c3440c881b04721dac1b98baf154610a40f6918f1a222a9204dc17f154613b40878a630112288451c809b0d8e31bc9a88219060a052c542421986be2a9c4c08a930a0a46f40c5d52b0e9505fe276810f14c602245108a3906be2a9c002809b06861b1c4c0872702962a141828a930a0a46f4a5e952b227605fcaac91ad0e96186c05b88a082ff260410c821502fe22bc37f8b0a829702245108a3906be2a9c4c084ad029624ec2e8943122ae035449289270c02089c63582d30e41026e1af8aa70c4e0d7c553832d0bca026c3b9410f821e1f244308adb085229d42068373052613b408787c910c210a456d8a75081a0dcc51c885f0cea062c167884303d205ec6624373865a0ef423a429386be189c553418b821e1f2456d8a75081a13b44308429061a28e4167818b03d20a4c510430d877a12a20c5c4ed000a043c3e48861086a217c33a8adb0a020d0c363818b150a16bc16781e90dea1bdc31f85fb108e2a4c89d80ae859f4f94501870e8317012c7fe863303160b3c359410f86d213b4002835f154e0d0c36389810e16043c11c816114420c341e683b50b2a16bc542805707fa28e40258f1d09ea12ec1b987a71146526c0eb86ed0dca04cc07885f7195d0dce42188450a9a065435c82d106e50ed627680050e161b1c11c8161061a0f34510881b10321e9c42183b510891c3e5518ca715490ed60ca83431302) (q (ReplayFast.packedGroup 6 0x274554818300762aac0c8841306be2a9c6e18aa50f7236f442983ef07da06743a98085019a1e743e493e517c638445f841c183820d7c553809b013a2aa40c1818d1d122a4c0448a4f130210a421e821914c615a419783971f96131c3c141c1813602745548183031a2a4c20981c107de0fb41008dbd27ca0214581420186be2a9c04d8aa11556117c55241c1813a2aa40c1841307de06ac1af8aa7013602745548183031a2aac7448a9308261c9c0448a4f1302070423c8477065a0e4451c925b1f96087426384c90df6221c3c4418d8826110c83b886d282607345804183830612b404d8aa106be2a9c37d875314ea02245278981165a087c10b804d1126225428b85150b9901363a986fb165a0874256818d009a0e8c82d8c8b06fd06363a986fb165a085c10f8c6b095a13dc279854b097e1884070865506fe17420c1c089149e29d419886fb07520d7c553809b1542060c5528a850df61d4c53a809d1552022452785d703220d1455580071d9638c46fa80930b6e0af448c87b9099632fc04641838efa02245278a7506621c9c976835f154e026c55087530112293c53a83310a0a06440c1818c8323026c550835f154e21ec0c6c03b1555060e3e58703104a1ccc6e18e311bea024c4ce848a82070bec45040d38a8e1a5a04ec18d06be026c5508089149e2cc4002865301a61c9c4c08843108e100c0c1850500760274081820114c506361af809b1542194c5988089149e210c423854f0baa4c2c1a9803b020700143938089149e02740814183904a173c383870501c1034e566884680cf0b5447f8925080e019c0c8818d040502260c183f5154611840448a6308ca2a9404d8aa104b62aac6fb8093058a0d2453a840d01a61f243f093e50432384456e81c907270e4c2fc40d384b62aac41584610112298c04d8aa11bee060c5518093069229d41f38465154a29d4554835f154e0d0c04d8aa113021afc3fc8c6d108e1e9c2f6879d030214ac29a80d287cf10342328aa5043236f486f8add056a02144fd81691ba50d260c18aa310562aa4230835f154e026c550898107cd080e2ea84ad04050b16555882b155211841a1809b0985096e0c18aa310562aa4002808914c61194552898112be1f7c01d8a7510da2a4c19b8429004a40c42b487828307119455287dd0306422449c928313f5060e4158aa908c20d0c04d8aab09861194552808914c620ac5548aab0e4e0d2453a84610136060c3d386bf1085060e3ee90c30f3e0adc30e825d24561d3a044c4ed21562aac1b4882b155211842328aa50686026c1af8ced0112060c33a8e89216a0b1430b825b0bdd13b61b4846509da469455544ed90562aa42308aa301362a84049835f154e26045a78a751fea37d41e240bb81760c72261ce89030511861af809b08c112a63d88fea807700ec8f080c28077439401d44658efa20ac554835f01362cc435f832284b70eac27184e104b2096c956804329e9118659884ec87eb0d7c3b98aa6858b298c1d589ef15560d7c553809b154221eca8f8d4108520e2c43087c9058a2a948c78aa309c64be2162c35f154e298c4f78aab01362a8443d951f08520eac9318a751a824b741628aa310560fd455442c589c60b1222fc87b261d10fe552809b15420d7c55385f11a9905fe17f817e87eb0d7c553809b1542260443186870d0a0f9e7fa83c5816e227a1dac87b1c910d2619b842f000a0d7c553809b154221ec72486870633431430d430d9c92298a0a5d30d14e9043e26282c322ea18b207ac3b311bd034eaa388088137043c1af8aa70136293c06987a7100208e4554814b0c7e0c3463b86f518a22aac0f480f51a2221dc5018d75108a1c7c551957724990c360878675061a1684555430d821e034c11c8aa90f920d7c1868aa68473200440187c315ce2db433681ed08f21bd418a81d30b2200620a5c10f01a6200c1af8aa7029621dc55587ed0fd64fe400c8c7700da2c6a0a5cd0d01a503d6087835f154e07a4501877281a7034c31f814b150a08ec04d8a4f01ea08e4554835f154e052c54285af021e1f24a8c8609134219d4555830d90ee217a07ac35f154e28e41d08a2118c2208c75540d3861a2a8c18c814b150a16bca218239155208ec51c809b149e000c53a80f51442026c527848f01a503d611c8aa906be2a9c0a58a850b5e043c3e485fb06924dbc37740d386be2a9c04d8a4f0742043c3e489811526141413c8cbd014a196c32e80f51122034a186c23915520d7c553814b150a16bc08787c906190c660a58a850b5e08e4554823b1472043c3e4835f154e1d6c551830d8fca280c55581e910ee36e437a42398136293c0a58a85047628e42d7823910a6510c1fb841314423df453a423982962a1411d8a390b5e18fc6c88423065620743a8876915461bec04d8a4f043a0d7c55383a1021e1f2478f8c6119fa28843968a628297026c527835f154e1d7c18c8aa30df6052c6428a388297052c55483b50136293c11c885307ee104c53a830d06623d042478356861b052c554823910a6104c967832d021e0c541e2830d059e117c1f381d308b908e604d8a4f0c7e08e479a8a20861b043c0a58aa9076a026c52781e908c64f94429830d15490f160a58aa9076a043c04d8a4f1a821f842c88aa5061a214c23182ce876b026c527835f154e0e5c1d083a314c6) (ReplayFast.packedGroup 6 0x2dbc49c92830d790bc637f87010f450b76262837085b30cdc2c34175802205d2162c5a70dde31441dd42ab89662f9212dc0111b122a32121cc3d0bf108d606b8b4f04130044416420181ae001433a80c31d2a2a7208fc3b3023d07f61e3879e83f717342e780dd110505160a28b6e83ab112400bc2dd10de005c1c383130185005e4358c23018500464138011002d070606b800483330cdc07b83788323082416c41739a4e2a520a5c5650aae1e82094c2ab14f9016602c8ac6819b147c28d88e8813b46ac115409b848607f40068c8c81134744a5b4009977a0cdc060800906c5006e1158883116a1d72002c09d154604a40028b6f155500160668aa902962a940448a4f06be026c5988aa7000a0274551800314ea006c17b81908037026c550835f019a2aa45988aa7013a2a8c0448a4f029637f44c08aa500363fa4113800314ea05cc6fb819194c600cc1788a3882e704bc34282de8297026c06686bf02e6027455181290112293c0668aa906be026c5988005000629d40a587dd154237f4555898115ca210c423826d0f4e0b541fb879d0f3e089c15b82df010a4b5417b8a6282e7027455181290112293c0668aa90136000c53a814b1556259c550414b88864c0a097c19910bd04a609481d30356028433a835f013603345548b31000a02745518089149e2a8455389810296000c53a81912a120874552812f15561aec4b388632ab241246fe885f046a1f24477890d063610e4138899b04660fdc96c81728323022452780cd1552000c53a809d154628e40c8930d155506460448a4f019a2aa41af809b1662000c53a812903a606ac0508675013a2a8c550898110aa259c35d90491bfa217c0f387c9087e0cb43b58f452956499c0b9414b825207440e9867506be026c0668aa9166202745518089149e2a8455389810ec21d7c51c8a8516c6298c0018a75261a2aac35d885f216a121c55241298cea0d7c04d80cd155202745518aa1154e04a40978aab0d8215a4271814b0ea235a40118c6c82970274551835f013603345548b310112293c550898110c6217c17f80032092259c6fe8a75046a089c4a582df1bee298c0198a392a121f62097c0cd155202245278003013a052c551412981360334554809d1546022452786bb0006052a066c09d1546026c550835f154e033443d8191155614148558b6f031a2e645318a75089a1af449c92051549033604e8aa3013603340978a93028a04a40518e4a8253027455180cd025e2a4c0a2835f154e0224527809b03822a9437e81290d82280c0e38a390ec2087485187a716ae0c220e3c32d0ed638b2094c09d154603340978a93028a2aac09481d3038e07541968aed08f6104c1d8830d14e9075604e8aa3019a04bc54981450112026c0038a75082638420e0c09d154603340978a93028a022404d87dd0f7242d4581806f0b12001c4fd8a750882104c1a74145a112030a097c0cd013a2a8c04d85d70d7607541af8aa70112293c04d809d154603342eb86bb2156298c1cb832f06ea08cc097844d287a1af2097c09b013a2a8c06685d717321aea066c12f06d20334549809d15462dbc55581290112293c04d8aa1028a208c1988bd90a8e379c5d988a0828b033454981291f9612ec0a2913515490516097809d15462dbc044809b19da1f743dc8b03000e32ec3cf8a75010a258a097ca63013a2a8c5b78aab019a2a4c04d8aa11bee04a44c085050155033604e8aa316de2aac094835f154e02245278201028a298c7248a75019a2a9442f89430fa204ba0a2c35f154e0224527809d15462dbc55581291076026c5508981028a28e40038a752292123c6a78823066a1b3475181fa828b027455192e904a6218c0e08b5b00ae05147764129813a2a8c04d8aa106be2a9c33a8b6f15563a24100887b0251080604e8aa30112293c1af8aa7072e0e841d18a6314722884129811325e64ae42fc41c1813a2a8c0c1c3b1090104a604e8aa30cea026c5b78e8915422aac342868702522a94097c35f154e0224527809d1546026c55089810dfa04bc0c18a3914c60cbc862882505be14bc10b802f236e123c2848a8483070d7c5538089149e0274551809b1542260437e812f147200cc9748a75150a3cac1bf8eca825f1bf410e87611e3e1c84a6993a11a164d9c44141298cea0274551809b0252359c74441298cea02745518089149e026c6b38aab030604a45318a75025e330a0c1c089149e0cbc04e877d0cea026c5508aab019a1a1c53a842f063104be1298e391a82467a094c09d1546026c5508e8b0cea0224527835f154e03345318033229228e451083a11d52123c078812f1a9e33743658acc819b104c04e8aa306be2a9c0448a4f065e0e5c066812909c613840b94129872e17e4078812904661f743a741739b7a0fbc1f68173056a27ea066c42904322df471c409d86be2a9c0448a4f01362a844c0809d1552060c0e08191019a10a4221843d04322aac5318569065e0e5c9fa8a39231e33e41ba8aa501e208fc12082010d0e16ac9b392530a05080610c842910ca1f2419687b91032268c4ab40cd813a2aa40e081910306104c1af8aa70076080433a83ef07da0a5c3a986fb04b61ee46de8853010a06743ce80cd0f920e4a12dcaab01362a843428aa50f962184790879518e64dd417d84890a4223c42a942018382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb43d58489090e08c43bd87d10fa61e2c20185b326ce333c113849705be06d41f1478b8f921bf43d3861d0916087474d84070a0a1d8c390477b8ef601643c5886709120f443c1c5b50c821e0c3c3cf0b078d0f46214838909163c341e3896f080e1da44aa86b10236150a118c77b00b21e1c1e882310f1744d4201423188520e24245821d1e1a08c41e347878f02219c02c47839ebe1dc23bdc0590f5a1eac3d38461085e20ac3bd878110cd1dee1e98461085e121c43387c90fa21f4c30e848b0aa608747b6822705be3cc41f1477988ca07cc02c83a90ef21dea33fc7171b8a19fa3bdd44908c11de628184650dfa07cc02c8011075220ac1e98ecb090e1eb43d585b308061dec28b81e70f061de42454783843a3db23bdc77909161d5c7f2477990ce0e261d8832d0852252423d807b24920e2408d81f08ee70cc43b7c82b07a5182e32a921a87c30f841ee815d092d11561f087870c55114e2d19073000907ce0e085b508ca140c37e845303e6100c061808102e9114e3058489038219042da87ad0f561bf42438453080611543b7812888a712240e086410b6a1eb43d586fd090e1e9c2eb886d10560f4c3b983a91ee611843b78453025107ce24481c10c8211943d687ab0dfa175c2a687ed0fd600640e085bb08ca121c412876f197a173481d8129017e22740ac81f317dd1dce24481c10c822dbc5cc89b503a6006435d8771960e101a3b7c6030a3e188a3aec4c71f95180e412903b067a180a3a6c0d50d991cc619f801a8cfb1d2412e879f0f4a00843df85890a7519165a285b50381030e0618c168b331c0c3e68b5c86c300ec33e8a47149a1cc452881c122d603fc69885bb013225b406b8a550b3234ec52c818d149212cc3208cbd0c8a3bac1b0467d8e6229441e9896d10aa112406b8a550cfa21f452c818d182e00ec5cc870f1d02292433a944d149a294c0d583b1145e1d6c5a285df067a0cfc98e85448b3329441e9896d149a02642cc467d8e6229440e08c1700762934a268641197a0ecc33e8a168e6333843984739a1523d042a947318e6207fc25947318382035c6568b288643154c22583210722429c854459990fa16ec2cc87af1b51011e12c80468e5b18f400c431188760c443fa472b8d2a51746cc42f1903e0bc2034c87d00d1179e19785e6801b1d5c00641398efa04e20e2c76b038909d634082748d8b131444d46718b6a30fa0fec0b303f9063601d818c8c331864362466f8c3219c231dc6190cdd007630c801c8a77186429d40058c76001231cc63900091ca6a03800481db03b4002416f82de0012299c533000919a633480048c6318c4002416b82d60012317c62f000905c60b8800482ef05dc002452d8a5a0012333c66700091ac635880048d431a84002469d8d3a001234dc69b0009199633280048cc7198c00246618cc2001229bc53700091ab635680048a5314a400245398a720012298c53100090bc641082f08bbb15742ee422f8662212a027cb49009d0036006822e8e371e2c1ab41c5877a0712389c83b28311b464b386d081df1864077410787fe041a387c4491e4d021e3b480868e170ecc6c6470990ee44ea0d4c1a928a11c1e2f28c988ddb1d4c59540e1805203821d7c7651e3903e61d78b8c8003000407c44058eee1012372cce11cb104263b881088d9b00b444146cb8056201a360c445222106360ff818c81eb350407a42778ed209da35fc3ab29e91aee3f38b5685c701b417145558aaa2472352c3bd260119b618b874c8c7b17ec3984085856e021231bcf8b090d18d6573883083c7035c0f1462da532100a314c9350251189e81384608c373e8409446179f260ea230ad0350805184ea7284068c1f53440944607a76e01622f6cef7087d1796739805880c3018424345e38f26122a085c10b0915030e64b80c28b8f217c3e4879c8b4718d400245a18c6e00122c3c63d00090f263ac84c51fee3e243ea87d7079115ee2fc85811842139a2bbc38707560ec4003401180223e0a2bac0111289154e00889088aa3004449b454d802224c2054c0110151150e0088ea88a57004446644d18022134228dc0111f8d14560088b9483c700440f14505802247ba281c0111c7d1406008938c89eb004471b44f380224dc2276c0112789130e0088a0a891f0044307448b80222902244c0111561121e008899089030044309446580222afa1e5c011079511860088a6a887f0044562440780222a32201c01115350fd6008861487cf004430b43d38022295a1e3c01114510ea60088ab8872700443bd437f893a4932147c28f0786015a1bcc2c9088a2e0c003437182362f521b1c02d198225f21afc5230c510d4e3d98da8869f08fc6e28d8f0af61f6a1a4c6fb09d10d1637d8b2881d703ac3a243098022039c41640d780220d143ef80d7000a0c2489b803b05ee2a6c55c85bb0df6257c0ba43458f7208443ef886b07a626fa18dc5a30d710c264af82110fbe035c002913700760bdc1848aad14ca2a5416c8a7686130bdc108803b0fbe44dc06b8005061225d453f8a731f42297453c85bb0cee1bec4128da91a0e0cbc5b087b30bd90c3655d8b5914d90c2642a803b1d02084406b86bf05ee1f7c89b886b0cea0c247c98b59204d0c2606b80050c4a05641848abb14da1bec2f143098c4a15dc5b083d510490bde01d82110fbe) (ReplayFast.packedGroup 6 0x205c0dd876b14ce370c6cc85750c5a0fb415782b500fe08c427bc5310b45108e4b884610d0e227c30e8a6687d3118485483910092154c196956d14ca21ec31f81a303ae1b642ca8c0708c242a40f5863f0aa60cb421483e915ce4a321f4ca6d1a2a21820d1c39100922ddc2a9404988c2291c854855307ee01243b58a670df60fa45328d3d03de068c303832114da21dc86381ef084619d437986f50bfe169c1308219207d108e23088771a1d0c865b6842508262b9ca4b85ad27564f6c9c382ce834742a40f7832127f200942d381a30de90fa653382070c26118436383e908262974211887b14de00ec316915319dd108e1038613084629bc78081c088471184103861314ce25c452380931bea38c4161889300990126103861308c21d7c854855307220cb42cf8781084616546b1804909ed167e2a9832d08c2291c8548a6d07d2299469e81ef1aa208643c943e994da0fdc2308a4710fa326c2ba8003108e211452e863f0c861e9c9338531000a05dc1f493e50f41027e04f80a319cd13de25684f689471b8437942078aa6118485483910eee167c029832d052a081c92584a30f2104262cf8777065a0c4c5fe87e702111e4e0018a5c8f23167c029832d0eee0a541038c0708fa02347d9878b83ca280a3c0c32d20f21dce3e18ae716da04fa39dc17100090e861a183a102151bae10c83ee8b170c0c49445738cc6168a2b3c63f21b6198a0aed47d02b9140e0768638839307241c744678032280c7dc43e1a1ba09aa1eec07d00f219ba0adc6630b6a18fc18b877081eb03d43d3815b10a6140a0adc0f502b60f7431f85030cc636442da832b07c207bc1e3846708ea0eac63083d288cf33840f783c700b2119c7848d5887c3056c2818d910656198c2da83dd01ea119423c8ca3087a35041e9812907c251841d444558cc2199403f40f582b6115407a442180060f4a0aec973003103d61ee80f502ba056c3d3850308422db416783d30b5a07a40f7846308da11bc37783c7060a20742fd80df1406101c1c9805701623c6c92585b505161bac6b240f582ba056c3d380f50b4e15cc27a86f50a06118c2378b6d17d20c14a08858b0acd15ce0ad8455a92e140a1f0c15b0b4e1f9c5cd850281eb146c20185b301e90f6e0f48a0281eb0f740ad8ce101ea0f4c210850281eb0164201815d07ba056c765812924ce03d41e387730c7e31c207ac5ad01ea07bc60983a90dea101c71a866082bb056c1ee8465090e1e9c2818ce10f561eb402c882b07a615cc20185b30dba0fdc209812906621cec0ae80191c82399c1e3839118b1057633a85690d3a0f840ae83db08a91b764298d910dbe1b745cd832b0b22350423c45738dc21114192873b0ae6214a39dc82b07a611141929141078e037c1fb841316da04a42d6873b29724f5a3bdc00302511de62d38c508ee71e9c04785028edf14a42d1473b864a0c4c40c430f864a0c3c40c46eb8b16168a347c1770d4218e2296c5a70d3a1bd21eec3dd0a5a056c3d385030cc6023a317c51710490d4667b83d282f7104c4298d9106560d4440e8e2b02f61baca4d80188aff49e42d694a48a5b14b42814395872a0f1a296c15b01521e9c28d8b290cc6214c9678425104a16cc201869b059e168c31c84630a5a14a439f87ff060a1fa4a6143dd87ba0f4c2da83df88c2146c67b43dd9056140a0aec3df07ba057c0ae8781053a079c433868f058514f60ac86388a5707b43794521981a100a276d0910a16046c35f42918b0e18e42ab8290853f30d414f8c36851f0cb41478b6688ff08c431c43898cd20e221fdc67b06dd058e3b9812882b71e9c281815b0252058c411882b0826023c1e9863f065e11841f183b318c20f1a1f1c43d07da498c9aa84751b9e36ea1c4c66700fd07ce5de82de8323027c0c890f8836f1f44342885e82c7140c0ad812908ca1bf43d38b29030a16cc2018163085205064158413011e438c1f786690cce256c0bb862f00fe2414a02832b003203b423a847909ba07c40a085f882c706142d984030f4e119437e850302b604a4594816308c2104c047914912c610f433486671b6640f20b1c18503e601640b180110752119424481b70d0a219a14dc32d044646120dbc489036e1a1c43341b78dfa2ca424385ab0b6616dc3d5873b194a1d542658913123223c429782bd0a420a6c58e4185a1e211920b1c15b08ca07cc1c484890c8216d402c867b0f5a1eac24385cf2076061412b88c70b6a188c81d877f017a058c0db88668713119437e838907a3458420143898a0620ac281815b0252119437e87a707a6104c1c483d1080e06d4781848a87a33a6c35d8a03043205dc1f74389811e19a4333807f0656104c107821d120a122c11881b50c3a387460f8a02853f08c43f49212836b104c30e928510a61f9c5f0415b88ca07cc02c85030f5a1eac37e84890ee606d433a854d0cf61a1c342882b07a60e241e883d308ca121c0ad83dd07c60fec43a415b87a60f342328487053a0a7c16f822703020fec276815902b618e42c3852b0cce11fc03f853d1d8e15fc98d43d1885e0f4423043898a9a122402c84650dfa121c008876f085e216c2308389000d1dbe34286870cf619d41f1829d053e146616f852f10490f8e1f1879502b214642c341b588ca140c0f987730ef206d43b742318d621ab400c41b580b2)) (q (ReplayFast.packedGroup 6 0x294a2baca3728d6303228ec1f90d950f5e19f83d7163a147c28e8906898313043448dea8abb1d7c5484553996e257229accdf10be19ec54a42a9a7ca374c91c8535055200622a0c6770cf62a7a125c48d079d02b612580ac894b045460643e584b202b2194cce115850b5e13185d0830b208c1ec862482b71df407a83e50752056c3b58769056e122a0adc77d0a36061416b812907ca0ea433185b51b221f1431f80f5090e1504252848b02b60ca420188150d161f242c145419b221f147c244a58b5e0b920c2c2d70cc616d4054877d03090b5e1f286630b6a1df4415851b07a60b5c227ccf708c10b5e6c887c50cd649941d486630b6a18fc16b877085b70b6c28088c285af1da42d786bb103a0b5c22743e59b221f142a085af094a122c3be80f507c910861d484210a83101c3aa877d01ea1c0c290c5050e3910861d4877d01ea005424583e5905622041e943c196fe100a1c3d3a508050bfe43187d105fe379c450435180ea217a1a6c5370b450ba607d917e823f10f412c8387023e0e3a172c0f508ca0ade2e98406832f169c7278b27056e065c208858920ae1bd2145c0211c9e2c9c03d853a84cb07b423493ac849b198422a927906561ef40fb847c83430a2c146877700ad027e229836680a7203423a40038aa6014c1748109069a0684132854d049a07043038553065a0ba400187c9013e0b949f2409f80061f241a681a104ca153412681c10c0e154c19682e9013e0ea41728a0286430794196881d258a0f042ae81d303961682172c86708523d9a04fc7270c59000e029855300061874316400384ca09340e0834d010613cc21f81a10a9a1224303840307a6121c17481250006259c6839049013e2f62132c34d0722154c174835d03de09340e08f41064210fc1e982650cc24c942968218849b0d340d0824d05ca100c2dd835100050b9621f80830a3509360d08003069a0f4c19782e9024a0b94303842102521484126834d00a60ba42a9839106ba3d041f28219278e146a126c4030d1620ec24484f30c8637dc1264521869a000c27483d288430d3421042e581ae146c29041a1807615042a9832d069a0f4c02982e9072215d4041843f0d561c141ae81a1103216b4132d2670ef504160be82cb241622f408241a18bfe3d041ae832d27ca1f842cb86a7088206842fb94a5264a0b94132880505191c161a683910aa60ba402985410aea1aac1d48083087e181c1e9848700061224279809312ce37f421a8df705be412411346d98a721e7221ac435179d1aae196876b0db218ee6b48f451da61aaa2bac55305d2014c31d861d0f16000c1a683910aa60ba4029863b0db21dac2ba8541065a0f4c197861d103a4b141e08a031eaa15740e981cb1c86168236cc76b065a3d048bd8da71406165c35391148c771504316463186423d02316c34d0aea0ea438180f50c27101c28292028b3f118c9d5845d10a62f849ed45418aa6014c08482e887e34f1c1579381043218c41f844098caa19442048257120514f66e284d10e0a0c0a268cdc50e6a1ccc120888e887317fc21c405ba18602cc3ce85370a7214c410c801924ce016a225ca030e890fa63f8817e872f112c3ce434d8aa6000c1cb834d07ee0e441f4444b8a6201fa21cc6e11af9109e0bb93e503f90426084808c8847198c42943eda97a365416f434d8aa6000c1cb8391069a0fa60318c06869b000c1cb836114b60d34528887b07d229645b68413149210bc43186750cf6199c29e8d9c87d3000c1cb834d14a20d8452d887b22550e5642f8cc90d9d0d36001839700c61ce2029c2e90006154c1c887a7065a0c9c029839706c2296c52c8877069a29446d7956c869b014c2a98003072e0d8452d82e9064e2964173c7a72429068e38e87250e020b4436540538aa60ba419387a700060f4c197843f00a612240d181c105ce36a20d1c0530912154c1748327087e1e9c90a8606813f10d421b847280a70d342a982e9064e10fc1c8832d03de3d04ab681a300da014c268809f084e08642e686490a59027e17483910aa60f4c19683272ada10fc208877a80a70cb4ab6806d03463d040f78053080e0c9c3d388eb0de61be43e3926703a6202c108845d013e0ea437d9202869b0e442a982e9065a014c2824327865a1dca173c32d05ce1dcc27942e78382035c28d803b0a41014e02987771ac60b9c14a42e9800642a41ca83d2834f069c2a041a3864e0ba4ab7417f8a6e1e72024c5370d3a168a001c04908c242a4523855307220cb4ab6800314de035c4398575027e11d4221844b14ba00643f5817f14da189c87f417f838255b449f8ae71032157431d40038346118452383a321520e440248553065a55b4532887b07d224fc536820703ca07ac0bf93e500060c8a103c67b0c86195a0bfc461040e184c85483910092154c196956d14ca21ec52383e9127e29b40bf83a31bfa259c4b89049044e232c6aa8f8107da108c687417f840e184c230875f148e1e9c68888450aea0d348d6400388c242a41c880490aa60cb4ab68a6507d224fc536864310f6259c4b88a47209237f40f388e100061f249f28b2310be15d470c81bf02fe10e21f6c461040e184c85483910092154c196956d14ca21ec52383e9127e29b40018a5d074637f44b389712092089c4658d551f02079c47084230dae218c2a385950872) (ReplayFast.packedGroup 6 0x62190c1e9088e11ea17ac7b9036a0bd49f288190f3a16b42d3853b18224b3c4c186e70be90bd60508679100906d6001881f1042395c3b680df06ae159c875414586b61dac19681450a12136c5f48b6d036a280c40d911305e906d660f8aed0a8504c61e987870911009e06f8c610ca219542e892c3043e15bc01380f3026105161ad8723065a1dac4278e3d028a1ea41938781036a18747aa84b30f92280c190887514b62b0c3d08a6e90eb16d4878886f9b7e2aba3d4c32d0ed6213c71e83e710de38f43d4486f8b6a21bc43a8a511dfe292a43ac4e914ca3c2c50c4723865a1dac427800306b638f40a283d300b2141407a851b08c221d419381b5025210bc39148759c7a0cb43b5884f09120f9c1e38f0b0f531dac62f9223046213842a18c0905210d6e1ad832d0ed600544278e3d04ce317c5f586e1003210e43d4816a90e7104c438c21908f105ae0f486630c720b3c0b58ae68f5316d443788710f52292c67b8a5e8f5316d43af84ad0f5234ec6498b410b9a13a432588e490e329a42748a5490df1bf416bca8b095a0b5a1adc32d0ed600541ad884f87622d4c02b8c4086b7000c1ad84608e471dac74382330e46083c147435b828a016471e846502b61dac1968c5f17d61b8400c81e90dea0b3c2d68239109e3abc3a3835b025208cc2148e86907b17ec41e46e387a607040a28211229a1b8c23240b18762104c21e89631c8a02c48718db31a020aea3f7caad1db6289233ecb6f211207043f792830cfa50f400c4157877e07ac074815690d735040ae45538aa621966a088de8aa754c49e3855324a9217621e90e289cb0e8c51343f986623cac06f8c5707f2139242dc0d10d49041619b86fb1c62209489985b7020901e620980788ccf16d43208300815716cc6fb80aa82e729940b98a2287e314e42c3407987e2199ca53884b04623844a098079271e0e5a425c34d0c7205dc00c4829a89e4f02400ce4927811f062f785f3182230242c347558bae392456d842f0cea1d5236bca471432297c06f908080f3104c03c81710e76200429b86d68ccf0fc43e0822310521cec29b801887e319a433387c100fe0abc1f848419c72086241fc5130e3920f60d7872c90731b043704837a9ae042a33cc21924e2438c6c8867890671a2c8bf916d10cd19663d386588cf320a433c4831832a01ca32fc8f310420cfc74c831d094e197c660482f8b662932416ccc710a520465268101102120a6209844110a60fbc0b487c0904f1a8431b8639259e05ac3e04811949a1a2c055480f90420cbc75d871c901739245eb8675203a168a404c6b51e8623ea371c3a908c20cbc3714807869629a2402c4b316511b5e70886bc88172abc5328aad13d629da1afc7030dad00e62da85cd094e173c5a086ab104a0cdc01c88c5123e102c1af460b81ba1d322d4c60b0e99120e32080318cf616d457285a90062173431185471f22120c4ac48038da6079c300871e8c0f15f44dc44518f72109c22886670c0d114688d926507de0fcc22882af003201fc29b86690e75200631b86390cd201fa28cc6fb0ea6024c9d085188fff003410a91b68073208c89480388ff70fcc33486672a8d00c632880308d6b16d435a434b8fbe342c37e93a106950e061c0831104610d2e28b8825066a1b342e8834b26811f3e2dc85b703ce01dc4888517165a00323a1c4c70a8a0c0c14e87cf123e323236bc88d104916ae37e87ad0b551ad62e7840b207504ae5578dc31559049e2a385b31bce3cf47e588251d460b7c450833f067a02ec3a186b50256049c36b45ab84361c7a1b6c5ab06d90e0621d811304660e042fc47df99261f7a3aaced7001203c409285428c6f199c27b441ba71e0e5c334841b02e218e418f8230805700b4014802b231a25b2280c63712d9130e10f80e085b71d5462642538e4e0c5c20382db078e25bc626848b09861d4412990a50a011a361f081e68b33166438185b5098a124c67791cb0d1a06b23fbcc931a163cac28b81e68fe31e9c573871d03021b32199c21d0b6a1bf48788333066a342c39087d90d991fb6660863f1d42214a3f2c7cb0d160f5e41289ff10ce10c421983d685431f2c3a985b5104a4e8468587d90fca0cd465280cd115a0a8458e47e98ea62a5a3f2c7d90d561f7e68581e68fb316d432590708f8718fc6c885670b9a0b0425380e08f2b1e9c573871f0e3a06042b7477f949a294c84388b914951dd606e877487b310cc21887610dfa16d4878833d067e0f64315903b1f860f5c3bf851f0c9601dc38f42538ed6094c5c989548f171e543318ae7109e05c418f878b0c711efe05491608f6f16d44f547b18cc61a6c25e86392a2e30443c885f90bfe30223d7c76915e51ea63368a5f14d2291c25686fd0ebe16d42e8872106962ca23d1ca5f1c6a29823d0c5b527351e56331868e8f2729bc561939b14b506fe3458e48820706fc08147918d3617ba3c5c69d00311dee25389068ee71bfc070473981c20d62392c5b520b502ee2d98fdb199e3c6c4ff80ba8e0b16cc05546cb8d420062355c5b51cd5040634a81008cbf50c432f43978f820e5a344c821065e0ce473888e48ae709ac0f344bd8d3615ca24fc1bf0c65124e24f851f097a124a335c8f50196414a29ec2cb012235e429e462d81223a92312c75f150d181e29884270009165e5258a4d1c6a))) (q (q (ReplayFast.packedGroup 6 0x38f43be8aad269221ec7248a79012a01e2058c04d105638f43dc802f004e02c400a91991216087c3d182ab05eb19e404785a70fc22e6a155c5b5000612cc01a882513c623b4120868b1069087e3dc866308460d04413842527ca0e5a058ce3d10561df4026802f016200bc013804d1056000c03c84b3006a087c7538261105e085c43d897d1c921a1c21a8518843f01e4026882b0555085e7538261028b1a041da404d804e058c10f92d3009a005408e8217028a29e210bc21f25a6009c026811d0b6a35d40b183b1042e29cc7658d58842f087c9698027009a005408e81631c6a29c40a2c82b0b2e0cc436b411d865a0ec41908015004e198c36080190b4e1a7427a404da5a6087c1d8802f065a01342da811d155a19045838a890eee2fa45b68c0708522e1a08ec02f043e01349698855023a166c246404d804e4b4c42a882b028a0bd4026807520821f2c2d982d6828b009c0b1882b006a4b4c6ba8a53274a2a5a08ec02f043e013410f8163005e009c4158727023901363938d75004e058c42a882b006a0bd40a28a83152a29344be88b3236e209410b804d0a5e22520a2c727233235d40a2944485eb1b041d8832d0eee2fa48c28b6d064e301c23e8d411b6638b416dcc1d0b0d087e1d8832d011a4f9422389a708f502361ad87b9065a20640468f551605058e1d884130af105163408d4c823b215408e8a95208236fa08ecd7510aa16ec08e94f11d96421a08ec86f0b7636fc4c287e514ed00be041851b023a00ba09fc1ef0c620a1a098d06b078d00be013882b005d0476041851b0762047496883a8823b0ec401384030b66020c232832d0f9646a4203877717d22db4603843d02c62092017c46107a64f2c201402790560bd40a2803b065a009c19381311aea04fc0178ab500b22a442929199023a044c1648f0105b504765618a5b133229bc1978d0b165a324c10b86210caa18bc3ef402f85ea009c193813f043e05140988075065a00bc08991490592047416dc2310bf239049248b1f0032160440c411d9b7e0472017d19900ea20ec01782db10f601d401791990006242c1a888610d0e10a40a0803509662b6c9f484310a32299a16dc90b000629445568aaf150e2b5c5328be31a16324c9d0832f097e0384310883106ad00be6df802e843f05140988027064e0b6c09fc405021104c601382f5028a00ec10f813f02622ad4154cf01152104c60a282f5004e04fc041877d026104fe10f83c3064e00ec19680790ace08c431b8b6d127e04fc23e8c07071207942cf82a927ca044c2bd8818826302c48a48095023b2ab42838344816300bc04ac87b090500be5288aad06922992013c2f5028a00ec41d811d043e35d41ba87a715ce06040138ac3156a01644cc8a5b145a2af41d180df0ea62264231924d1a160d5c2e28ecb0811009e01d814505ea047410f837515ce06043e2832d0eee2fa45b684eb01620e2404a8131006a009c259800315ce06043d38d7506ee21ec28088250b724fa43ca875314ce00bc512437794a22ab48c487530b721b22013cd75004e0f1a098c3b10d8211f41188db30c71009e1e98489090e099c0018461004e00bc098409582e2088c23f402f865e037c04a8359005e0b4438c85171282079a1bac32d0eee2fa45b6808d230a214ca368315139d04c6133848908ca009c2dc83a9090e04c40948795053504c62db85b9065e10bc1ba837701ee05f434294488163047410f832d0eee2fa45b684eb026205146ba82f5007616d426c83b10162301c2148b87231113662da8267000612f49148753155a299c0138a24897b16d46ba882509660a6c25e8463866a1e52098c2f50261087e196877717d22db43dc808d20f24f9460f8aed184104760a2803b023a016452d8525145a2af48cc905b1aba0e8c06f86fb0b7218fc26c411d85ea0f9c0a284e508c60b6c10f83b10162047411885f30bde30442d185870cd21cfa10fc145233235d417a890b043e29445258a4714a6487c43d91331bee134210fc1452332242c6ba82f500061f041188223096600d441293a10f123cac2dc8517043e15bc3ef81e70e3a2abc13186512161118e27282f5028a118c16dcd75080e03d416d83a889cb0bd41f3814509ca159c11885f30bde1f0408d8c1127ca2c0a2b3c7b90fc650947aa940089cb020c17a8462897b166c52844638b6a166c5438b151e350bd617a81ef064e0f0c2ff910311d64b3a17ac015028a00ec17a84631aea12f452d8525145a4664284905b0746037c33185b909b31e5458b8852897b1b8c02c446385ea00540a2832d09b20ec441c832108c6198c25e8639182217e436087230e7e1de400c446389b220e40a282f5065a0ec419086d70d82139400c83050b4e2e6c14984630de913961d88723002a10848cc82390ace13943148331067e0cf44b68a4b14a636243d587ad0b6a31cc25f82eb03ce192c583472388260f8a2b3c3b1002a10848cc8d75121610842da8015065a0b5c2b386ab0b6a4e8476587c30542023c53c46d78b6a4bb22b3ca4b14a62cb4652853b841e08cc0d044e589ca295226cc145002a0bd421091991aea1ec42da84d9104a1e9c40786d689b316d441284b3011e18fc2b385cd095a1362210c42108c90bd600a8145065a0d6c17a87b08a13296c292872514590d6e3dc832d07621b0419093e51752) (ReplayFast.packedGroup 6 0x413c06b87b925760fdc55a804d10a61a2c1e6863f1011007e00f80270076005404285e500de19042da90b5016314942e64085804e00ec03cc01d002a21ec00380950a0201d643d867b10be1f442a38b870c8216d476c86972076188c5728d3b017a147c483401f803a000c01d8027003e1df400a925b1076242c03a8a6f14b6291455e832f0fb21aac44092530da501d601d8027003e1df404a401f802a496c00f806f9586296c1998a44803f005492d887b0cf636fc76c801f210e01d41998262804f00ec00e8015147629440138aad005e2abc3dc80c50fba430c20980b303fa097442083ee805f1d8419940278b6a2944a07801d90560054017806f0186021403c8413087a258c42e9149004e36cc4ad949b08f20cac15d8dcf25ba4e2400e81a9011e1e9c4068beb0162296c06c8a50816302c45c580d990f6199a058ca3b11022ab203cc08500de030c0178015006a001c85f807907420cc45618a450bca1bf4124408580de00543dc80b1082610f44b1885d011e36f404282b5033a2c0c0bc93e504be4b72062c0c5156a29142f28a81022a19042da9047216607643ec8f431dc21b32062c77d012a29dc03c800681631df403780c3005e005441d8035000e42fc1d0807913322ad4046ca450bca087478f8ea326ce3b84a69880280f30cc41d0887b14761d8410e8f1f208e20941ac8ee11e56534c37f86cd21c20382037c06f00f2104c21e896310ba1c8c1d98aff1b660e3ca4d8479041636ea03cc07900de00bc1b48015011a1124977913706c21c3c5cc85b50f921fac0d58d7524b61c2c3f78061104a22cca35833504f247345a681ac811b02c40468a9f158604542fe40b1955e2a5428385fc811b005443d8541000e29ec53985bb05fe14d203cc06f005e00540e08027006a001c85f833100f221ec5618e8121e101e65578ea721e101be017801501ae1ee4037804d082610f44b1885d011e36f4042819d160605e49f2897f039101362da8015009a2a7c4cc8ab514b62c4452285e51502045433b821d0c821fb465e84ad01b212443c4404d802a01e453b8a51009a001a03cc01510f6001c0da8a7280df1ee406b877d005e005441d8451006a001c85f83a1009a2a7c4cc8ab51d0229142f2821d0fda12bc9b38ee129a61b4c36687010e3d01361988015074221ec51d8a951d4e08743f68485095e411c7708738805f020c1e9851b09120134037808301ea00542458783005d01be0268489080601bc094896302b219045cf406f809a100c2dd8eca809b020c07a80150916009c0948387005e0134203896f078e044c72083b31e1a0e2c6a086ad254d0136170876909b6142c14f8cb90d621ca4148402f91020ea2013c413087a258c391817102ee0ecc57381f1011e11e41958388802b009c017804d00de20ac00a8a9f14c2293410882f3065e3a04976401580de013401780790b760054058818d05e612cc9764015802a084409f850880f3013401780270382087c10b8a5b1d020232037c04d005e33841ad811d1056009c54f85bb25a62af45618163022a2d12026c02f004e0134415806f153e298452681c101ae3cdc274406f805e013403780790b76009c062818d09664bb45b78b99038e505a062c04d005e01bc03c80b18b761e4a03cc0271056035c0f187b914b62ad455e86410a823dac6778109152101be026802f065a009c0e0882b00b2266455a8a6f0006296c7408079158602341118261016201bc55e40b18bce1d4c988408d95861bf47658a8080f307044158a5b156a266402c81e300f21d9c54085e7048210ac743404d805e0cb401383b101622a7c0178027065a0ec405892d3009a16ec0468d751056058c25240b1982e11246f2870e811b0cb441580d7011a296c55a93e50c82111c7b393ee809b4b4c0b1802f004e070441587671502296c37d93e6805f009c42a802f009a02c40a28015027e20ac00180c5079a0fd410b817b0b6a35d42cb827312fa2a641508a9682f70cb43b58c5f02f6098442685e8842f104c3c58422818b01340a2801510aa04fc4158003004e02c401784b3042e25f45308a9914e63cdc5268a83143e1d7c4128c8b1dae44042da80c519264e842db822e842f085c34585bb0162051442a804d027e12cc41286fd14d233345134217816221540268145027e005419680271056198c25983f524be1dac62f85e9003205ae350816a836b1a2c43d864117622b942a386b50d2e2edc1f64145809a20ac0da80b1005e0cb401381450446085c54b826100df1f9c170806e84c3104c43982191c26006210bc02f009a02c441581b5042e1dac2d98261155e1bf40268a65105633dc52842618d0221ec6e642179aea299c9e58a52828b12cc01a8217028a3cdc41241458966209437e8a69028a2aba10bc0031d4e0984417821710f610bc4be8e490d0e1a1456d90c507f200220dac1b501621c9c0178027009a21543a9859b097a1ddc12541b581621c9c6ba802f004e013442a882b000606d459c82ab05361d443bb824b0efe0c9c9b3834b15310a6e209832d05362b9c426873b02e2307437543278e4e2154125868108be4552155c0031672208c7538261105e21ec86289430a3106d642a84b3006a20947538261042e21ec8208ada81630134017885510561ee471e80b114ce294c155821f09d204fc0da42ab804e)) (q (ReplayFast.packedGroup 6 0x1e45768a9f2a3214943f6402f800e01340178034809f364419594970f7207dc23c804f0dba111c37393e50525018e0268035066208743dc882c809b1ee417a402f800e020c017821f06620132027c6dd0dee169c6a0402f8f72356485f8063005e525c6c8832b03ee11e2017c02f10a5000e00183d30a36013c003816b0842280c10b8129002a122c23280f51d9616cc2018e9b056d013e1e985b5010a013c02c4085800e3384227404f88ca16d4003842102b63b2c094808f089e104c57381ed293608e407a843d12c621741298305039a047c7044003800e00540018217006a05ac059804f147e042c4b480ab145d013e003800303820054027801f13322b0c1d090b7010a1e9c21140b38ea2496c60a8e2081571bf49d087f71d95013e003800300be013a042c007042e00d4363883b07ee2db429f83311dc23cac1aa8357042601cc07084b71e91017e00a839107423562027c761000e085c01a804f14aa4e84795821d1dc234b4a6983f70d9a4054211404f8dfa1d840038217006a013c1988248809f1bf43b08007042e00d44b68d59217e16ac649804f0f4e2b9c726871f0302129c10a8572809f198c211802fa59e11ac23685ad10323bf41674003800e0054001802f148a063417985b528d64bb2017c003003e001c027832f005e2b0c2da82f325d9013e003804f065229a2027c7610666007e1b08a5a8007005400f8003147e1e84517402b84320064013c1e908ed000e00f83690006001c41d8761005604940f78027079a104ca4d805f043a0cbc2da939b131a1e2435587d929a60d5430082a303ce0b3479c804e80f307bc2ff84390dc2169c737829280bf07bc4b690bf00c616d423c832b102236442ff84a2804f007c1b480030966009c52a8a7b009b08742da876127423b2c3558ee10ee60d62015c369000e00541e5802b005e3562015ca55029e289a013c02f096a292200fc007002a007c0f78027147e28c451786fd0766440c01f8ba11c4240145948575066a1e540474027800e007c3b08027082600ac026833314d101361d983e28057291c1d98d58804f1d84003801f03de00540138a5514d229ec1d0821d07660cc4881803f17422a2c80284ad16523cdc3f687a70f35009e00f80070ec20ccc37e876103de00545238a49076616d4649910321e200fc19f8ba1149640142568f03149a1734249864b00ed007e0038015003e28fc5188a2f0dfa16d4412946b087a258c00a8a1500aa009c02f401f802a20dc003801f0056295453d8993144d00ae0268007003e005441b80070d8e01e400385af0dfa1d842d5802b005e29242da90f113fe0cfc3f881fb0c7e021442940998dfa1a2c86685f107ad023634583d9176102163b0802b000e42fc6ac846d0dea19d41ec886280f31d8400a88370b5600ac0178a4b0b6a324c256804b22621dd42e8401f802a015400f8a5514d2289c2da843d12c6009c16b404d805e285a00fc01f005e291a013c5af01be104c630863f011e08e457385d1060a07b40b4849d293611e400c880d0b1a144200fc01f0b5e1bf442e8297087a215401790bf004e1e3c66f87a7149a0c3c41e402788261f2484383050cda0b847088618803f104c0178a4b0b6a174c25686590b99007619b823d239a2c1498e81990f9a1834359831d042a09c2003c82b000e0f4c00a801d08c2007c0e085b5004e19f47b983a8804f001c1e9801d07bd007e0038083000e01641e9801d08c20cbc00a848b01ea119428d91f307520f44850821d0ec6101c60592c3078d001e00e8003002a007c0e0804d004e1df43dc8079010a00d400390bf10f62a7c4cc8a6f148a17943578ee1043a20ec3f684a7095e4c7c34182f10e3d02163dc8413084e1fec0474079804e1ee4026801f003a000c00a898514762a545328a511d4e08743b0832f27420d541fb88530c7e0e2416088a8804f013400f81c1003a000c00a883b004e01e44cc8a6f14b629142f28e8115860cbc10e92051d461bf40424079803a013400a8027002a01e43b08a3f146228bc9488a3680f3000c43d8501002a023403c8a47149a0264055407980f24d9c1a5408d90f62a645348681015501e6890821d1e3d013600f81c1003a000c00a883b009a1df40598079006a001c85f887b1332023203cc41b138a01e2059c04d0f720074001801514762994528821d0ec20cbc78f878906aa1bec1fb8aad10a642d431f8eb0809b007c0e0801d0006005441d804d133229bc52d8a450bca2b0c197821d0dfa3c7c7658c93010b0a8c38f404d802a007400f81c1004e175c43d8007006a104c026807904321ab42718beb05c217bc2fc83e70286051c23e832b101a0e240474079882605041f7817115cd01be43d81b6809b000c280801524b635d4037804d104a4d9c197880680df421ca3d404d90461e249b285b70b7221ec9d08f1f0696324c685831d043a19543108913147a09b425684cb18e5009e0018a3b14ca2944557821d0ec20cbc37e8788803f007400f85b5004e01340c680d706c212cc9768b6f1732113435e85690c82209479b8d1d22190136013801f0b6a007400180150a8201e454f899914de296c2f2806f065e19043dc8cc10e3632f40268f59095a43647c383cd036101e603c8027803e00740018015130a28ec54a8a6514a21d8410e8333065e1e2455793a10dfe) (q (ReplayFast.packedGroup 6 0x84437d836909760a1439b858503ee07d414f40e3868605fc92d82611216175c1538abd156a2a0452282f518de1beca918ff504ae1f3c45b89ff104a173c2e6833f0b52038a153c17f24b609844858067016e0a9c5568c6d0ca63fd41368b37247602543d38023092e351410242a784c202dc3fc86fb072e0d5c0bc87c9091a08143d38d11249a49140c084a70d19081602f83ab04c21b644c7879d0f3e14dc1058d410aed05fe02f817f233201140c3826127861d4c53c8aad016e31b43298ff51bea09b44b3822703ce1c5438b870d05be1b442e688611046145c17c82fd040905fe3608261121605fc55e8ab515020bd41968ff524761bec4218323133e1e9c0d88947054e0e0c2da8ed908b227fc2d485cc8707017c1c082310bde17e41f3811b0eee4f941c142a78df612ec1428733025a2a442b887da82ff017c033826112160eb405b82a7155a31b43298b371fea48ec3d38023012a09b424b88610f921b640dc817f1a810a9e02f8261016e0cb4360839702f20d5c3e4848d070208c415385ef0bf20f9c08d80190b4a0c1e29b8592854f017c37d83ad09760a1439b8057150e08cc9cf40678686098453c8a770492352c90a8093108e019c57282c2801b2d1c00641878ea62af2048c0b706ae28ec89e8a64801309841118211036a07f4104821d048a1d4c37d8337086a2e1c4308bbd231e37d44f18ed701220a9c004830711ce231c2428187205e1c821d1c26102f22ab433d80a68743431463f439784c24c8c4308233085215da1cac64307f5034e13080d315010e3e05b835686870d0c02f4389881e382a1c3d52b00f10dfe13a8a6086ef17ec1428790855f0abc22a43758d1e012400c43638d2a10cc43140d381a629da1b0ce4127c90d66130827103e208441ac81f686b729cca278a7106b31cac1e4428589a6135c6a0828486af3fd46fa849485bb1d6416e435594be1664518402583de16bc304803f2a32268403686a927f2009487a429b974e3d02141cab7131a2a645348a8b0d8a28fa02ec283053601746938a2286a32ec40f8434b83fa091443b81f104262c2410e4349a7ca1e721a3d51903de526c370434583d216bc35385fb0ded0d0653c8a731c6a29c200ac44100290cd634d80490b46304429c85f9023655cc08c43338eb61d6451a43318a5a350423d41a998be08c40d4412f8c8619ec103885f0a8e2b941368f7b0c5a04bc1b741a997d6086400c81770b0e18e40d4855703910cbe33a83298156161c29b86ea864f06d413a8a7280d301a46d440d38cf6190c0694103a31e370c0818ca4863f028c3f088a2809b1f74196876b0c3a206c0268d10861f17c470d82c2861b344430e4309865a1dac0a3400380060f72182c0030cdd0bfe001830885f7000c18642018006080211ac003046903be00180ee8503000c1404139800604e209bc003026d09a6001826885eb000ca6242d7800619c2167c00318610b3600193ea856b000c98942ab80063e8a151c0031b450a860019098853f000ca06429b8006189a14bc0030c350a4e00186168523000c6db428380061852139c003203109c6001934a84c7000c9d14261800613ca129c00309f1093e00193d08493000ca2d424580065052120c003284d08e600185ec845f000c83142238006265210fc003158108760018a6c842f000c21f4213800628aa108c003157508260018ab283fb000c56441f780062a3a0f8c003153907260018672838f000c3e341b78006290a0dac00314fd06c63da8710835b035c19141999bf209042a8418d8cea161a0bdc0ab07de0c7c10c82310a6e161a04dc003157602e416588dd057a248c56093a32942026c652417990ee05c60b4816b88023dda0b4c877016e1d4c37d80b90ff2227c24b8c62808316bc9d98cd10081058e2d7823b00821e9c1bf4115a7ca204c40a85a70229056e411833f1bce151415e82df1bda248c4b5831c82b310bc3978862829f14e43d241458cf605120a3c7a70c76008a0a2cda90c861e9c1ca41438b761a2c66f8bb31bce151c31641418ed61e9c01187dd22f504fe91386e081a7034c5c3404d8b4e07b4026411f844e1ae446d8337085e278c86283470489047621790bd0631045619280188217000c5598ac909e637dc4ca934b0e0a2a7202dc7dd00b504260018a7f006629b2070c1ef262a116a06fc32d27660ec419081a1049e35943708ec081b31f5ca4c40c598e632948c782fb0a89030e03581e712560bac2ce84a1097e13c205ec5450b0902ce324836308b102ae0b88d11084d023e2fd85af2a2e1be414186e0810b2c1c41284990d11020e390924d05a6147203ccde70e95018e34d85f280bf000c104404f8d363fe2026c41110e100be3ee87690b5e3694736869f064a01fc22a81ed18a214b4365401f8cba1b3200ac1770d1e415422a40039056000a003c7f32811000e0038015000608443dc821f01060134017805f003e28bca3585b500c618fca4b8d91009e31841958a1503ee11e49c1845d00f22bb451b95190a4e3302031c007043e16d402680350f72214c96783f70a7e4e847658d2d06ae1bfc261401f800e000c1088083005e007a02fc083002a1d442e4925a805f00541d0805f14b5007e0018007009a00d410f87b9042200bc00f821d00c616d431f94971b22013c630832b145a07dc23c938308ba) (ReplayFast.packedGroup 6 0x6dc3a186750476087c6288d1080cb131c13c88571f9501463a986fb299e0cfc6f38e991c6203143bd815a8037017c004801b10ee2af44cc8a9f15021bec3a9805114de0194516800b1d020b745484065866e03ec41285bf0b7a2c244f98785085a08fc0be85450e66365c3e6860680a3017c00d8877157a1d4c37d8a8100122a7c43e82610756025c74091c9104a27fca9184a70a4a014431f8cbd00ca019c3da808b87fe2122033c825067e26640fd860302ca28b2032c05f0c7e115412682c10046222442440518ea61bec4ff8999094e09ac4648893104a0cfc18e8b4d095a548c01f8a2d00ce022c052806518de1ed41ff81df00a221242e58134814b079c32e81fa80cf12b4253800105be333c05281b301ba014463786cc80c319d427a401b803600240308abd153e2a047018a6e80c3006c0048061014e018400d80090df61d4c485899f1a9605e40334061803600240308a7914ce2a5c060c101066e10bc8b086fd0631018600d80090df61d4c485899f1a9602e403086c700ce02141b18cd9113d019e5398a5d26e604040c540618ea6352c37d899f12160024033835700c1029e53c8a67037e2a5a042c07114c101e69a480a68037017c1d58009006a006c4c48abd152e1c2413a85b3155a2ecc05b8cd9092e01e45d8886310c20bb43e98675156e025c12686ef0dea13d462881e90776006200dc343006a002437d87531216267c0428a9f1d0227fc412952319b20cfc0f386cd169a006c48d83e11a2e0eb44bb40858ea6242c01a800900be1d4c37d899f1a960d5c03087f902f20a9c01183ab07060c941268cd90df61d4c05c87f9133e125c24a8863035619d41a6801880c32a547538386808310a46a088630cea0d32004c041001209840308211036a087437d833716520d0c10e833704221bec0fe8223104a278c76b823f01e2145c469806b03ee0a7c63582d323cd01ae34d8bc480c300240208877157a2a0453786fb066e2ca41a1800910ee2a040208a6f066e2af43a986fb13320984412806b1d0e2c1411f8a450a2e234c0308a9118d62cb43da91e680c31bec5408a6f066e20941a28061122a4eca035cabd0df644cc19b88250ea62664214842d08560184548852509a2345c2b8853c80c3017c37d95230d3626642eb806b2a2e18fc22a8849058242ec20087cf1489002603080410bae08440da81fd0012087437d86c7066e20942da8071885e0cdc0388e4880c301843638041010a2af44cc8a8114de1bec3a98335066e008c3d99133104a16d434d806b01862a442928a2d00ae46dc07180df1489021603086c70082175c042898914f2030405b8115875a1162060ca7914ce10bc19b80a700e343145de8070810b018402087f9010a1b1c3a9890b0ff205e415380230f4e1a6c6a585d700d6030c02b80c101c60e4c08a81ab033210bc45541998ea61bec52f84ad236e28c410a8fb105f2455a071c05f00460ef419683fd049a53240c440c19432030411f89e2810b0d0c37d8753133e242c030804114ba44cc07080851086211432e86b881c30d0c18d9126810b017c1a180230f4e1d4c37d86c700d629c425691b70186286c02b80df1466021419683fd1a5e19fa06fc2151f62162c8ab40c380be1a6c0f783bf0bfe0934379406b80be1a6c01185fb0b5e0d1404786f7031211c412640618082018455e8ab513322a0453786fb0ea648ec7fa8b37066e267c03581e7033220944a6834f0a2d0186020806114f22ab453380b70ca63fd46fb8b3704da0cdc1d040618082175c37d875300c2352c4cf80b900ce0e8c1ab8a6525560cdc038d0bd0c65010602f80e3008208440da87530756038404b8071249a2cac24e82cf041e17ec1a280df2a4249b2038c05f0756038410982110df607f411186c703ea16d435589ff104a0cfc03881f705ae0a7c48080dd05a6030a038c05f0d5616d43d383ab01c2084c04b86fb044617ec1a2823b2a420154287849d0e42174416980dd00e21b4c33a87cb07ad07d602f83430f4e0eac070821304221bec0fe82230d8e06bc0fb82cf053e0b4c12b82630502087c8e684bf0f5607d413588d3124a455c110425780be06bc1d582568083038c1d8804114f22af443b83768083017c07183b107560bf443b80e113322a045168041148a31bc1d681af051a149492640418df60cb41c1924d093a14942fd80408763496c8cc86c1068a1cb21bbc0b706ee28f402f898907561b1c0708a25075a06bc1468a891086012c256893b0cba0ee21d6c5b50c92448c4ff839781aa07ea1bbc377065a0e0a1bbc34304ce210c8fb88450cb619741bb948903450bf602f83ab01c61bec3a9890b133e0bf45408335051a03842da8649145a27fc412833f03f50e0e02f809707560c840c443358df61d4ca9182a683131e9c0c4802285fb1d4c48580e30ff200d40bc828d054d0be61358924835f017c2fd81af2a421e42146c05f00460eac146824d011d0a9e3a986fb133e21149268401094e079c92283e0851b017c1d587a70046095e126833481c7038c0da821103fa09841048e31012637d41658b4705be166c37d82230bae0e5c3e4826302fe06dc10287ff0f4e344429789af03023a8c113417f80be0eac108875307021bec2eb86c1065a08c40bf83830bde1e9c1f3871f249a31ac3bb820f0d8635b4146417f84ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4e6454140d38a4a478c54f40b180120bdc029801f01621e9c0698e2123ee21dc292864903b1034e02f8d110fba1dac62f8beb1a8e52ac00c80e702cd02c600482f700a6007c05888770a4a464a058c05300120bdc00f80d30efa16d4324822d016219242da8727023a2c1c52f40d380be002417b87dd00a60da41d580d3012e40dca0f879d0f3e0ae41b88cb70565034e13091f701a6192442382d50b6a115c08a405380be07043be801f0012014c0ef8ba104921e9c3dd8d110f7a49e40cf812307ea0604130887703da199437c8a91148a14941108a2c8303060400f8e2116722114421863f03ea2a045488a45145a2a7c53783ff127631ac025906b03660bc20fac01f07ea07d433a852b00121c9c0df811d1051048e02f83bf03d603a40a6847716ca073c091419f80be1eec93c87bd1a221e9c5d081c107560184130848f1f3a210c0ab863f07ca2d94020819f08ed0926029801f0012077c3ee879d0f3e074480e87490e9d07d600f93c100121c9c400886310be151c52f8a31143210cc7dd862c83bf017c029801f00121f741de8ced0ed60cb40f18f4510ee49e40ea87a70f7a210c0ef805709de15ac0758b2483bf017c31f801f10ee0cb40e0800902c206fc405824883ab1f7430e40538382007c00487270bae0664710805304c221f443b80c30d362a445228525145a012c1d7859512763f04898856d16ea24940eb89110dea133c31f85b70b99014e00f8009033238840e0877d0e4e014c0ef87a71a22210c0c081f5006a07545488a45145a31ac32d90811e721bfc4d941d58c7e075408e869b14be28c450c8c51095a08862ca83ae83eb00240e0877d0e4e030c01a82f5023a0aaa0efc009033238843ee81c10efa1c9c3ce879f0db214c4a9887490e9e12ec01a81f303be04745488a450a4a3f04516411d866e04720f9c05f24f20efc1b380e501d20ab20efca5f1462422c50c41d585560f9c0ac405380be07041d581d10f4e1eec688884324f2018431f82f50082014c5f5815c83a3017c1d5808b07d221920ccc7dd0ed6317c6a38d6929564ab408b8729019e0bfc18640db93fe0cfc366408b80be0eac1f48d410d7e547ca3e815d15fe096400c804303a20fc2013c6ad1fcd007e06d800905e6017c06d8009003e002c3d7802710ee2a0454f8e81145a29bc19b808b21e22b0a045c7dd005e48cc3248cbd0f4e330406e80d513fe022c366402780be002406d801f0016009c3d780230646211431f83f702ca01540be864902f105f63b48a031ede36941178325065601fc00c8563272105e60f486a10a29059602f93b307b62eba013c7dd005e2f0c919401f81b600241c681ab062e021c013887713322a045618a451d0228b42f2920d0dfa43c410d8215067e472400f81fa804f017c1d581ab0ed2008c42283f7007a111c01340db82ca036c004416580be098400487690336002c9e1819902ca05f40bc41bf837e29ba0bec26102fa075455a8a6f056a3a0486a41d5a8e206fe1bf8a648333017c13080090336002c85a826100120c8c01182f504924ee476b819901ee1d520cdc05f0356021c0c584810ed20c8c011863f23ee4bdc02a82770d7e2bfc0cd86388357017c3b483ab008e35a4170803d09aa010c35f418b80be1da41d5804709b64ba40c54199a42a288a0c5c05f17d613b20bec261153e2a54530890f016e37d44b38ff5085e431411381f282f309845168a2314322de450f416584c22a0450d944f14ba29cc42f8ccd1b2e1f2425d894f0bb5057e31f832282b7017c670800a825b475410e401d81de07da004c12d042200240da801d19c2087419b80d70c8a087a00ec12d042200240da801d03ee08240e09117007607c200ec21102b6084c06b821f044607043a9815f036e16ac0b2821d240a170c2e0801c82cb017c1d581d482bf017c06b821f03821b943db821c82b7017c0058be7076e305c07889b5040104d65a08458825b002406b80230382056c92d91990daa04b40ad925b0012466436a813482b7002406b8d75004607040ad8a79025a16d46708c8314cd056e00480d70046056c0af8ce11aea0704485816502f216d4412890f02fa0cdc50c8a3118de0eb20beca5d14f64aec1af4179807600220b2c00919c2035c0e08025007616d41418825121e059419b833f06a9059652e82dd14e1057e004805f05360cb41de80d71aea2cac10781a104661cd43e48c5a82b7002406b8d75004607040ad890b23ee21f414b924d165628ec25384af043619242da83e10202079a0adc009026b017c06b8023038247dc43e924d15ae16d402286e5081504b655682931b510406200884881bf0d0c062c99f0d71029e02f81ef077e17fc0aa406781421a7436d85a080cb21dc5918adb092e12a4534406180be0eac03d81ed0cca33ec2968d4080a30ccc54487651479006e1a18394801f0d8c66c84948013017c004801b042206d40fe81f10df6003c10e94710426002c16682dd03ed003e02f801b04221d4c37d800903e207f40da822307560b3441289ff067e533c0288261012e01940078303063a248c26680610d161aac43387d70f960b2c291815f0c55018602f821103e21beca678223063a1334007892306060b34053824d00ce018412940a784c6087c44b829d1919019e37d94cf044600fc10991bd05961f5c9a8812d10ce) (ReplayFast.packedGroup 6 0x99c00f80350bae0984092800b2332242c08e8aad15ae2ad45438a6525561bec05c87f919b2041404188e5085e06f411f837c823b01c402f8261006a007c092800b23323fd408e809d8686242c1308abd05ea29bc29286fb133e44cc2ea95230139047602f801f00164664130890b024a00d407f86750d0a047408f87c90da2218208fc05f0042026401884e70a6217bc2fc9279027a372a08ec11b0b0e168c139819d1a22485a08dc5391822090a018c5870062168a07fc6571c920aaa04cc6ad0a6e161c1a68031833a374a013c6850da1007e01a80090062009c130925b1216007c0928458803f496c130890b014e007c00d83a51489009e018803500120e440138099014d03e63568dac8133017c04c86ad00e21f8429b8205069a161c0ce8d10814f28ec1d28a2281333504064951f06163ed4189898f029e01c2013c05f00620c4421d8113167a03e401382310466082c02885f9097630442c787a5014d00c601a8261001200c48cc890b013205ac079801b055103ce55681691569026602f8009006a00c48cc86c101920cb41c8823101320f9c2f785f309ba06e408c8385044a068204cc05f0d8208c4064843b022609bc11985f9097613742c780e5019e05bc352807d0ad60264053cd7500e22b8a04cc14b09ed00c636080c90ad20cb4133836904c21ddc20280990c9200c40538985018302dc1d640a78646029c06040c980be507435f40c18b4a1f8440b40a78f4e36a204cc405050a1ddc36082310bf2046c00c85690b4a00f404c87c90bae09840388aad156a04ac6a5849f1645026602f803d065a205c2c9822f0ab214cc35288f5019101c61308653064500f63f0830680630d0c1308a25145a288c1d388f70ca62b946a582c2803f25941308a25145a288c7fa8168801300c40e0801f007a07c42dd8009036a035c10f920500e2087201ec03b0063002401e8031003e06d40fe8261014e0d0c0f882230132087419b94711dae03fc16682cf104a33042e8860103264e7204cc05f03e207dc3af83ab25a606dc5d08099106616ec34584c122fe27fc7ed80f1016a084c0258fef000102d60f7814d01a20b5a04cc1f104420b3c8e1403d80be007c053803104c200240fe81b5007a08740058337069500f616681f104460e3404381ab036e08e4109821f21e20cfc19e85ab192607ec01e80990c96079a01ec63f010e1da40bc803c814f00c400f81fd10f609840da8009016a08743d781f7066e07f4111875f13c63b5c11980f1018204740db8ba1014e084c07982cf0b6a1aac41291570a26249a08ec05f03ee1d7c3b583bd16ce335c1078139043d030602f87af03ee1a6c03185f90bfe12ec1098057059e1e5c0db83bd09dd02d63d781f70ab6015c0c181b70eca1ebc2ad8057030606dc10981f7059e1e5c25d80c105ae1aac06e80b48183017c0ec87910cc2115437492790656328a018c01f001200c485581c101ae0a8409681b4811b0a84635407180be0eac2248be7223a4a3c07882008063007c0fe81b500121c9c01881f700e203bc2da808d043a0cdc878811c811b07dc3af82cf0b6a50c416b8f010c8e088c39380b50ab64b4c0f881b7011a050a05ac2cf03ee088c109805701aa060c0db9157124a249c300883f044e0b4c781407183ee1d7c16781fd0e4e047c36380b5043a030403840b580be0eac029824d0c7e198409b85d524f202d208fc1f70ebe0b3c0fe82091bea02ec08f8755043902ee10481fd044607c41388bd9017652f4266411f83ee0454089811b0426015c1f38183036e3f0425d84670d5a17ba018c01f03fa06d4004811f0062048c12287af06a1048e11181ab062e0e3410f81f1011a06da018c5b5041219ec3208031170e1bf40c28824823f07f4111811f0d8e00bc027821f054207c41669161066e0cf4a5e821d06c60e3411c865f099a3b0c16f411f83fa08246fa811f043a1d54085411f841207f4111836903560a840c581f104e22f64a5e8126822b0de4118808480cb10a4431942a80a70764110401f80ca0704029801f00120bcc080c02323ee21f45579059150d03f63278100810b017c1d5838b170617e42238e6880cb014c00f806510ee2a44292875f1ca90196029800901fa192400f81df00a6047c71081f5022a008c42283ff0802412c00480fd0c7e1c9c0b386c70442048c042836304aa52f4032422d80be0efc0b081ef064a0cac29684770032073c350814d09ea03a4a79422180be0eac04b84f50d421a743fe41df80a6002407e86490012007c029811f1c4204542eb81f501fa18fc0b386c703b2077a0fac5251ca9077e029801f00e2297c256940a83b3017c34d83ab012e1bd40f48a030302057467d852922d1060695c85e082cf008ca6590590521047e029802323ee017c004876b077a014c011801f030221141fb92f70646047c31f81b306ba05e41b9805702cd060602f832d00121dac1de80530046007c427811f108a0fdc191818103671d7ca65411f80be00243b583bd04ce014c011801f0e4e045442283f708020ffc08f818186ba2ebc1b9805703d2059e9d58604823f0d0c01188452096210c14882ab05ea532c72684ab023d01960f385f100c9048e08e8a68822b008c8258323108a065453d86fd1ce2037a058d3a914e1014e058800905ee014c3be801f0e4e16d406988770286)) (q (ReplayFast.packedGroup 6 0x8ec3d3802082371d4c43b8341121605c206dc09f0112007c09280a5157a2a0453782d9153d029643b80b2813f0224196800f00120e4404f8fad014a036c2d7877700d5043e512839d14cd038e02f927929462ebc9d583150a91036e02f800f013e029400480891f5a21dc19683912332015c1fe884507ee2ebc1b981e9275611745038315034209941078d750e3d029602f832d0f4e08ec02b83fd01c61a840c4409f80be022400f800f00120e440058f4106ba10a420f92790cc216b427a86750d4211749ed8d11176a2af45408a6f1d0227ac561408980be0cb400f800f00120e441c183210112027c06d8abd13322a0454f8a2d0df616ec3a991f71b122a449d9823b0f924f94561822f1dde1a9429f80a481b70cb41c18020813f017c044800f065a0e0c0228021157a36245484089801e0cb41c1801f01b62af437d87530832017c0048391001e022419680610eee08ec04f866100da0b8c3528baf1a82032c36f82da813f003c00f80db065a00241c8832127664f9456187c904760e0c55e8e81011228b43a986fb15022664024853f0ab2027c052d1c9104a1e3c253833f067a0a6417580a4813f017c55e800907221bb464d820f07ee027a079c6fb165614ec39b40db80be00241c8832d0706025c43b80f31086211431f83f709ea036c1b940f3a76608ec3e480f31a320b8a079c05f011236bc1b98d410d3a0142035c877108a0fdc035404980be0184a51804901b71a746a0408980be0cb40f7835d0662198493c401f80be003c0048391003e022473d8ad3001617fc0f78877174202f60aa8111034a0c9423e847b24f210a42ee88ea8113017c00f800f00120e4404b855b01220224056839300421e9c134838310260c943f080c8815b017c2ad80550bf60d14a909069015a000c2b09279060a09ec99c40ad80be17ec1a295210ab601548349517110a1b846a08fb519f612c44c74091948a0e94516408980be0a340d783930d36018404b8009072221dc42188450c7e0fdc37a806b064a0cac23480c900fe547c294806704bd01ae40d91a308e9007e00780090722007c035807d1f5a21dc2da8649011202c42e6802d08b20e740b5816914cd02269d9823b0f92217c430867508520b8ca8b407d80be17fc0f78f4106ba01f40e9845d24f216b45e988ea80d7007c007800907221a6c03e806b00ae038c7d6805f001e015c1fe832d00120e4443b8843108a18fc1fb86f506e607a421493ab08ba2c8c5038315034209941078d75236e3682035c05f0d3601f403583452a2e08ec916924108a901f602f857f06b9007e196800f00120e441c1832107621b04396801f157a149490e407980be1b0406486e10ab60184028863f0cc2216c799405180c21dbc024c05f0d4a032c31c404180be0934024401f801e0cb41c1801f004321dc8fb401f80be21dc36080c9065a0e0c0d78843108a18fc1fb804906e635d42148b2318d63682007c01f001e008402f826100122b4c73d800b00a201e4307890b0121008602f800f003e09841338041001646640108a9112162af45408ab514de2a7c2628ff5066e1bec39b8825133e328411f86f08043017c130800b233204940108aad14ca4aac54a8a87079e03646ca857d021d0106004811f14360e7452e402180be0d0c130807901260024092800b2332242c0108ff51c6237d416183eb11ee02241d38473066e10bc7a940218012513c539835b14e2218c1b58d98801f007c0078021008101a6103801b074a25a2020c26124b6242c02085410c8636a400d86cf157a2a7c2a586fb00d101061308a7702d603ca010c00f003e09840108abd13322ad454f86fb06a601a2010c01f06d2003c196826704c200845568a77130a2a5437d87530b761a2c41288631ec627fc19f8433086202f2010c14500361d44485400f803e003c0108261156a2a0455e8a451fea1bec6378e81268e036c4124021801e007c130800924b6242c01080a7064e048c1d2838f14790086007925b04c2007c48580211d4e2ab453b8a951bce336405b84948043003c130801f24b6242c004839100e2008429887bb1c820d22010c0210a7214dc02f8d410e161afc7da94ec8043017c93c811d08a601042d183672a3e26d4308400f803e09840108aad156a29dc4c28a950ea602dc007402186d2007c130800900422af45408a9f0df61d4c7fa899f00fa28b474082f5268e27fc3a68cbc80fb017c1a1899904ce049402283a7152223e465082268043007c130800907220084038807d025a046a03ec53100fa1eec0569216825b14e429b805f0d8202b469a86be82372ce408d811d868618fc0e4819d031a0dba08dc05f00823b94002402180be0d0c13383690012049402283a7233223e447e88d112160c9c6fa8ff503ba022405b8226803f0984004801f023a39ec0928ad3013a081c010409d94760e6c532402180be098408e801f001239ec0058051006a242c0108aad01222ad2010c05f023a007c0048e7b00160144130890b024a00d47fa809d01fe19d403880270f920082013c02710c1008604c811b0042139c2fc811105ce0aca08dc11b0061047602f801f006a0984004811f024a002c08e91991216116208fc2611f5a047c095ca65073a288a08fcff51bea048c1ce8a6712e2047a091cdf51fea28944b2811f81260f1208ec05f0686) (q (ReplayFast.packedGroup 6 0x7a034c05f001e009c01a80090722002c24080710fba01a2038c009006a04ac03880ba80d31dac03480b509aa35a205ac05f065a1dac7a29279011a398c66b84ff04fa205c1b380e71a2101a602f832d0ed63d1493c8c051f8a09dc00c807f03c22eba029c6b700bd009e02f803500120e440298e7b15a6002c5d080b1004e21dc0f785ff0179009e02f8009006a014c04e8261016239ec0058ba1001e0e440928ad30c1e1c9c07f80690cea1a1c3428b9d00e2009c3be87dd013200c431685390a620bb400c81e50222053407483651a2207cc3cf40b1836e0e6c10e405380be003c00483910ed60cb402980b10f5e015c1fe8c05052a206c40e86e10fba280c1178635299102c60048053001e0e44046876b0162015c60283e717d6006405a9039022d02d61f385430bea08c427092ad05ae073493a40b184c2002401a8053001e3eb402f8009216a136c05d80b505c202c40e781c3172e03061fb8712816b02d42a140bb843a0e7410940b58cea473c42f40b194062482029c05f001e00d40048391008a01f4130805303c60a8c050cac3152214946e840538ed6014c088810d0895014e02f8045024a00241c8808d04ce014c0da8209043a09140fb82cf0ebe2e1c43181990cea1a1c10f85f915b617c425d889323f10236671805e80a7017c19680450ed6051c0298bd1011a1384a558efd0bf1023602f80e5019e47dc39440538ed62faa01ac00f00120e4401a808525a6014c0fe8091010e034c06d4053801e00241c88035010a4b4c04683e500aa008443b80431672014c05280c10161014e969805301f2057a021c05f035605f405084470d7e33ec02184b109aa2582046c00f00120e4401a8085024a036c052805f010e0b3c0fb8009072202140f880db10ca1f9c05192d31742025c05a8cc10c7e13d49f9943d19760e14a768cfb1cc21554134808c81134b8c05a408580be21ac3f384e30d4632ec042818102324a8c67d4035801e002404492d3006a07f404880871f3900d6007808925a609840048035036a008404380bb03ed00d6007808925a609840048035014e066c034807101f3067c0e84035801e02241308009072204940438b3908b200d4431805f0cea4b4c0438ba1091e055c43287e71c82098407c8cb70db62694018815e81f3017c33a81571c82219407c815329da1cfc299858681f3017c33a80e526fa137c29992a30392269201ac05f00120e4443284292a3e2e0c12c94ed09be15a4299849b209a12e40e8853f006a041c389408984c2003c004808901f207f44cc8a81148a02441d2811308b2045207cc00f00120e440448261020a00840078089001209841c88105014e049c1f3806901f210a495c8db510c503e602f815d2a3e2e0c07c82590231049e0c5800e820b017c7718e410876044c21488630cea4a9a044c76b25d20cb44274021836e0e94109401f84e2218a007c0090722003c108802104260e941ce81b7043a1d4c0448105003d048e9f293ac820b017c10881fd03ee0cb41908097020a087c65282330342083c14f4105a7ca3242044c00f042200240108213074a06dc37d8753073a087419681fd036a088c1c8801f064208ec9d987a70f924f9410f808903e20b343f280d98df6026e06c86931616026a06cc6fb0bbe1324263809b904a1c743c6833f067a069a044c6c10e59007e00782110012008410983a5036e1bec3a9839d043a07f40da822304c2082406c80931bea0af404d89190b3605fc00f4021801e07f40da821100120e44010821d048a0e6c0db808900fa0b3417d4089824a07f411182610412024c43186810d0e0412010c00f042200241c881b5004207dc0fe80890ab6036c71a81f08113017c1b4800f042200241c881b5004207dc3ac812503fa0984104835908761fd459e8233085232945c38861043e1f2404c406b80be07dc104836904221d6409281fd06b21fd42148b870701008602f81250422088c00586fb00420a94a8c803f01b607c416686750c7e1d741a18825197a40ec19f833d09f9008602f82110df6011492d800b06d207f411182610412166c1c08093003f07c4138812717b1003e004801f011201ac0078e7b15a60494052400f80120224007809110ee01ac92d890b08b20e9451e81711465003e035801f024a003c05280d2801f01ac00f800f0b6a07bc04480090722304c01f86750c7e008455e899915022a7c37d875d024604b429f884907fe180a096c05f03de0c140748ddd01e23a52091c03f0c7e07bc60986750f6a1ecc3014021807e07bc6098675001221dc01083910f4e09a408f85570b8d047e02f927919f60c146a080e9278e54c41b3406b80be022400f800f00120e440358e7b15a6002c0f788771742047608d956d08f649e421485dd0b5a187a08dc05f064a0cac04f8455045a3cbc27a406b8112007c00780090722036c048811b00ce017c04b8393070601aa08dc00901120e4400780db0122007c08d806780be036c03083250656027c22a807f0a2a05e423780190a52168403380cb16c9046e1a1925b10ee242c004839107060c8442188450c7e06541fb8475248a196c21484451a82218404f82c51aea00d49de899f104a27fc1d2873081b7017c04b81ef262a027c37a866108aa49e41958160813f1a743654089803e003c0048089013e036c7d6810f0236) (ReplayFast.packedGroup 6 0x2040ff887d00160172010c00d0382035c050400d8042003401b800b00ee19242da8877148a26645168ac325da48340fc821b03f602fc8914077801a35d40118009079a211448583230c9a193c06f4021806e00340118d7500160154010887d10ee09845228abd145a0244561920d0436085438e81f5263a127425380771d022a7c5a68001199e1a64305827e80ef17ec0d7906909761c1a006c00d01c201dc43b802c80ef002c01b8a4513322af45168091153e19246608cbd0df612bc25380dd01aa01dc38f82ef219a2d0c0d882de81c30024055800b001a00dc05a8c5306524b540628675013e10a41308863037e291455e8a2d153e08f411b400d8bae00dc0058009003a038443b8a4513322af451685b50df647244128c6f2a46448c25680dd017e1b34006822a8163002c0b98a950d162ad201bc0370012002c05a80a7020a110c065811501de030405880d71b2621b201bc00b001202d405380f3028a35d4010887701ce04dc7408999157a28b454f8ac3065a075c21e8a6f1f5a03ec16e835f152200dc3bb81330466388a0a2c0a7001202d4629814501e60194016c649005a210a032c009001602d4055832925aa031433a806481e7029c00581470046052443b8261157a0cb407984bb03ea17ec0b141498042051e0538009016a314c070814584c2050e073832d005607b4688831e81c303848fb814281c3050c016c5b50c9200241e688470b9a0b54016854f01c1050e00e800882831a4421b886280bf055c02f40838686020a09ec24d00bd04ee123805e826f0dcc02f413587fa017a096c1c500bd049ea8f805e824b0d0c1b74097812e017a08ec39f00bd04661a18868822b437c02f40af868602ba089c2c700bd04460b0805e821f45bc02f410d82da017a083ccfb00bd04165c4805e81cb039402f41018dca017a07fd22b00bd0116022805e81fb1a9402f40f99f8a017a077cdcb00bd03ae1a186b881d349e402f40e7975e017a069cb8300bd03461d5805e819f107c02f40cd81d2017a062cadd00bd03061b3805e817b105402f40b5881a017a059c41d00bd02c6114805e814f0ef402f40a5877e017a051c36500bd028601191f680e31154038409d81560274038c05f015601c204ec2af07e502261a186fd1086065400483cd209639c40624071800a0dd4298895080d71a6c2d140358646007e3a98240802f017c2da8009081a0c040f1400b80be00241df840d002e05b400f81fd036e08e40058ba1059e00d40f78161293611dc22081a503e2022408d403580be07dc004840d041203bc014821f0272324c107836701a23c6c2ea85b70b72195403b402980be0024206801d0156042c96a821c8017017c004816d03fa0f3400583692292021c1cf81f104e208441308f63199e217c43181bb0fae228200fc05f0012005c0b683bf081a04940148ba11c42007c0f78161293611dc22081a51672046c069887708b1007e00483cd006a007c5a0826108b100d61a1826100460c8c389904b299606549da86fd133e328435c402980be002400b816d077e1034005843d082e021c1cf925b04c200841c48dbd1a222d944bf813a80430d0c4858009079a008c1918d75108a39c40ca80c4802f017c00483bf081a0494022835d002e009c1308021044607f410e81f704120b3c3af810b01de37dc00e821f00de393464981390f5a0c3c10781e706ce19544ef402780be0cb42068b89088650ca010c26704c200840d980a1233100861308021026a007a010c34304c21c4c011832318da197432d8ad70345007e02f800904c21034055801d15ba3e74214832f10c5007602f840d02f5005e02f8009008a10341df835d024a4524019823500d6098405992d50156008c636824a801f19242da80fd109220941ff833f067a0f5406691808013003c00e8009002e39ec6708009003a005c0078021014e07043218034802f017c00e800f0382002400b80b117ce33840788113041245ac0f8401780120074007801719c2056c00f81c11c42035c13491f70bc60e6c89f8a68802f049400e800f0382002400b809d10fa3b640148458802f003c22480090722005a00ec00f0146002400e80270176035c17986d50046043c6c480711439028e004801d004e003c0e080bb0c9204ac01ac87d0359007602f8045001e070406b829b003a003c08081c0804f017c00786e50e7a003a00fca350736297a007c05f004e00d4004800f1cf6002c00f81ef17422b4c0588877024a0e44052811c803f003c01a80090c1e009c04e8ad3016221dc0df839b2211003e02f8027006a003c00483910ed60cb400f80691f5a02ec43b80a300ae0ff440d881d1406038c2b281e907ea23aa051c1411b5e0592034c05f065a1dac0228f4106ba49e42d6855f246a280c0e984f4803f003c0048027006a098400f80690256194c050c32310861e9c0ea4071873a297a034c035004e003c034801f04c20cb40048391091e01c401180a101461f245018861085203046a940a38146003c196876b0abd028e02f800f006a009c03480090722123c038808d0ed649e4051822f038e1a940e482291f8a0344147814904a211dc22e80eb03a6072c16b85a08147017c93c832d102e16c405193ab057e2e5c0f585d900fd01c602f832d0ed6075468880e903d64b940a88d7b22c5007e13081fd048a)))) (q (q (ReplayFast.packedGroup 6 0x39c143813726aa07b410c809f0046100c8d484070eee08ec60e866b0b46198407e40238012002c1d4863d080e14144db401f804202d406883e2800b002400983a90df60164094800508c202a400f848b07a200241d487570046329c2324023801210bc06189ad078d007e004800507521bec0118009003e03d4002801307521bec309869b2766545c33080e2803f0024002801307521bec00f80238f7e100a00fc0a7027a01f434d806b008218e429c8c092985001600680090252004c1d486fb00b2007c23280f50022001424587570046100c2d9809a804700240d782b6800b003400480d101b604a401184030b6646a406c84070ea208ec01480490ab200b41648aff000900b6068832d0642036c04f8051003100a611d93b301a20cb419080db012e018433082e300da03f458f80e722e230cc374850c804700240d78079080d007e06880db012e018409e8d1104ae05e4091832d00cd004e004800b00b2122413080130ca6002400f80ab003a03148338402803f0c8c0054013801209841d480590252004c2308009091210bc6fa809310c21f5c161800b12ce002c0068cd9016e079a009c00b001a0024130848900b2194c00b80090016004c244865304c20c8c068801f019235043f181271f6a0c2c0a7898e802700241d48013080e362407a80230806153467740238d82032400fc7e10131004e004800d00161224329826100b2004c00bc54d0249004e0058261050a1b0411880c90b4a00f4191400d8012121a005c2170013005c005800900264c340fe80b5044600341e682390ebe07dc0b2820900ea025200bc00900264c3405a800b001a0f3411c810900660594041810a8017004c004930d002e00340058013003e008c2f288771c4201540048c6d06461924044800d0ec228ea00fc017001a002c0098e21216a179443b804b1cf6007c01a8028802f004c004930d001a00b40198649002e0c8c43b855c802f1924009800d0012078c0268877002e1892019c32d001a1d44053800b00ae0a5407c8013180a023400480b5006651a415d819101da0454501828919cd00ce00580a70012004c02b84ef011a00cc05a801d0156075419480c507e6344482687990242265c24d8052805b00240098033016a0594130802d0c920c8c1308013001600240f190b5006a199c095403584c2004c393812f016100b6004801305c2317c10c801902ee0312014c01300120074016401f801a002401086490051004e006919924b6002400986d5004d004e006925b065a002405a801323321d4400f80351b4a04dc3e484291646061c0064035801a004c1308034803f0034009925b00120f340328261003e00e43f48cc1108e210c2a780ae8097002405a800b087a4b5457f80d28073004c004800d24b6019400f8261003a00a67ee871523ed004e0068753042100360068013005207c2009c00b001a084c0048013046a08740e08d3103fe0822014c03b0025008603880bd0139004e0068021043e00e40fe806f002616d404081b721e2324c2d5804b00520872025c00d0b6a1b1c005821304460ce419d82e903f607c432587af0d9a089c8ac81f680271b1c00682a1043e002c10982230012005402d8081043a02ec0db9133192616ac009804f00ee07dc16781390c7e012c89882150b9a145c49240138016084c11181f1059a34ec0fd8073031e0374009406f801a008410f81fd044600241e6820900ea0034010821f04c2324c104803903fa002c10982230012016c10e810b1bee01bc1878925010606dc2d581e70caa076c06e820281071dac0d4405b801202d4019805a804300e40048c53016a00340fe800b04261f74010809d00ca00a402e821d04ba0ba40f880ff0e9d00e6014800d042200e410f81fd04c6020c00591cd049e08cc053832d0342083c09c80c71655020e00686fb03fa088c00483cd04c2082405c91cd1b86463c081868706d900e6004800d0df602d40fe800b0426088c010809d0b6a00a410e80bb104a44cc19c82e903e204fc01c8065036e4d4411e8cfd17be216425d837b01e203dc2fb888f0bf607da032cc53016a029c0a14039801a0024014821d016a02742da86fb104a0ce400582130d5644cc3be82231f2210d40a082df00720c7431f864b094e023c0418fb103ed00a600480b500b610f409b40218efa00340fe8209012a00a2006c021001a4c340044021801a002c010887704c2266451680651586024432485b501022914906821b042a0e5c891409180ca008443b8261001a002c004808100aa07d4044c01502f9020600480b500161dac09680a7065a08bc3359355005603f43f3855e80cb002401080b504c221dc00687dd03c6314c49e807100ba016c324825d1fba14943b48cd680bb065c145405b8016002496a950b01a2032ca9880c0805b00240058c5300b61e9c421863f0ca6212c1ba8ea70cea50d497882aa804300b4005802100ba01540068023108a0c8c0ca863f209600241e680650d1e196c07582d102fa214203bc009001600dc34d86391ab6302428185f909c6086400c82b1022901960108023108a0c8c044829080bb00340118845064606548258009016a0f343b580a7011a00b432d80eb058251a40bb80ed14061d14883874709be281c08a403781a20212010c009005a0074032400d8012003401082350382) (ReplayFast.packedGroup 5 0x440e08261091200040098ba1247611943ee80170e9e4b6400d801f00be07ac2f5814c803f00043ee8d111ba61e7c298953103e5006e00087dd019a028c0728dd3041a14c40f9401780021f74052800f0e921e943cf85311a221ef407480cd238e0302009c00b0012122400881c100b20004184921480230024007846100220f1c00984030a9a41aa009c00b0012000424486530382098485a832280230024006800b00021da424486530382098402c84fb002d003e004800101a2003c00f8061010a025c06d92d307ca019c24580550642048c02182e4801f002400581c100b200042448261001e48ec23282e70115003e00580090382098424480d100024b4c91d846503a234442a980cd019e0302000c0090752000406b80f50022100c0078ce108c2096c01286d5078e122c07d823d073207fc004846113e604a2007c0090022100c1d4800101ae1194381854d0026003c11a810d02621182007c0090016003407a84650382003c0944013801200040e0801101ae03d41d4825b080616ec2328703004e01140808174802300ec00040058b6a1dc2000c00900b20ea40028013000200442458757003600b42328023005100b600484030d1633bc203802308c204c462985af016a0294a2195190056000c2c8858900ba374c03d8112804702d4068843d023a542c96a847508ee54c4065813a8037002400280130002004402c801b0012002c2da86490ee1006e00483a909161d5c05a834700aa006c23280230053329c230402381a202b200dc5fb068a16bc05a8c53027e023c00c86f70006135c0f6807f0ac241a2008c009016a01641d48065026e03d400884290432006c31e83c08037002412d40018012004c00283a90df6016409485b50036122c01184030d1633bc203802d000200a40ba400180120164201868b07521d5c2da83c70eba00cc2ef84c926a245fc7f28000806700241d4840300b21a2c3ae85b50df61f543eb8825067a00048bf40298b5e510c0149518805b0024006800b075216d432486fb00b2119407a80110b0500a61b080d100523444171806d019a35040608589130d00a6068811f0aae1e72011c009003600142da801307521bec0ba800b0b6a192406880ad0051006e004800d001600142da86490252004c1d486fb00b2029c196801b08061a2c6778023080e0e0c19093b30f924f942c184648037006c011402980121dc2011c0090b6a1bec0ba401b8016002419680a707060c84360872d04b5004e0048261000a0164004800d0016006c244400580120ea402c8013000a0084232801f08c2008c8f9848a80470024010801108ca02d41d480a7065a)) (q (ReplayFast.packedGroup 4 0x240038649000a003c06880010ed2021c855804704c2010c1c68054801f002c00791f7000d003e0058009000203d40d58505000e192400b8009000203d40d58407000e00dc7808488800f00240e08059001e0044003840300260f1c00a80570032122c00d802105c9006e0048461073251c4094401980021dac053832d026a03e440d845502f2280a00ac0090026001c20185b30022003c000802f0a36006402a817d002a05d200cc011000200bc009800702ca4ecc11d80b3140630e40bc401380160024003801100020294034848b0026101c5d087630236044406780e90b5a198427a86a10312048c28d8520802702942d79519007e2f4c04f40078012004400087af080e006c245800f0a0a001c23280f50ba5001e004801b0916000400987af080e1a6c3ee80310a6e14e429880e9003a18e422a832b0f7a001c087881900321b9c08b8062803b00241e38c090bf212ec3cb401b80021ebc00980570d361dac053832d026a03e440e881b08aa280c0f4913880271a6c05281ef0bfe529437985ad08aa03a4195956c8023002400584890ca600442828013002f330420140138012002c008801707ce0f1c24481c104c2003c23080590026122c1cc923b08ca00740ac8128802f002400584890022141400b91650805005e0058009014a) (q (ReplayFast.packedGroup 3 0x2c00480070c92001400480070022100c345800f08c204c400480130a3600342d78001000e0044201800f014a00fc0018bd322c230e405486bb016a00aa009c009000e0044201868b001a003c230813100021f743b48e6d014a54643a08106801b002400780070b6a000400680d7261a146c0ba400d8012002c244800d000e09846d44011801600240038649000200443d7800480230024003848900223c042034011801600242448001216a00ec232826124750036004800b000203d43ee87a7001a48cc2828010801b0024005800d001e03d406b805908c2001c32485b50912098433d81188023464c003400f8016) (ReplayFast.packedGroup 0 0x48001001a000c17980588007))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457215 : (runProg 6 (evenMask 217) (s2457215,get4 s2457215 0) p2457215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h44 h50 h58 h59 h61 h96 h120 h122 h128 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457215 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2888 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z808 1),Z4003,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,Z2257⟩,⟨⟨(R u7 Z285 7),Z3318,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,Z4089,Z987,Z987⟩,(R u1 Z1644 1),Z2388⟩,⟨⟨Z493,Z3601,Z493,Z493⟩,(R Z1132 u151 151),Z1833,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z633,Z3921,Z633,Z633⟩,Z1354,(R u71 Z1991 71),Z2704⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2927 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z4023,Z866,Z866⟩,(R u96 Z1520 96),Z2289⟩,⟨⟨(R u71 Z312 71),Z3378,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4132,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u50 Z1696 50),Z2412⟩,⟨⟨Z525,Z3666,Z525,Z525⟩,(R u96 Z1194 96),(R Z1874 u5 5),(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u120 Z2040 120),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3178,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z916,Z4045,Z916,Z916⟩,(R u96 Z1563 96),(R u42 Z2330 42)⟩,⟨⟨(R u1 Z379 1),Z3441,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4160,Z1057,Z1057⟩,Z1751,Z2432⟩,⟨⟨Z559,Z3816,Z559,Z559⟩,Z1237,(R u6 Z1912 6),Z2630⟩,⟨⟨(R u71 Z714 71),Z3961,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1414 96),(R u57 Z2081 57),Z2788⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3233 u59 59) u61 61) u191 191),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z948,Z4067,Z948,Z948⟩,(R u96 Z1615 96),Z2357⟩,⟨⟨(R u42 Z440 42),Z3517,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u70 Z1097 70),Z1786,Z2466⟩,⟨⟨Z599,Z3901,Z599,Z599⟩,Z1312,(R u70 Z1949 70),(R u50 Z2662 50)⟩,⟨⟨(R u96 Z768 96),Z3981,(R u96 Z768 96),(R u96 Z768 96)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2895 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z4009,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1505 u32 32),Z2267⟩,⟨⟨(R u7 Z294 7),Z3323,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z995,Z4107,Z995,Z995⟩,(R u1 Z1653 1),Z2393⟩,⟨⟨Z501,Z3609,Z501,Z501⟩,(R u71 Z1146 71),Z1839,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z642 6),Z3927,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1999 71),Z2712⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 (R u121 Z2976 121) 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z4029,Z882,Z882⟩,Z1534,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3385,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z4138,Z1034,Z1034⟩,(R u42 Z1704 42),Z2416⟩,⟨⟨Z532,Z3691,Z532,Z532⟩,(R u120 Z1202 120),Z1880,Z2598⟩,⟨⟨(R u70 Z679 70),Z3945,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1400 u32 32),Z2048,(R u50 Z2758 50)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3183 u58 58) u61 61) u190 190),Z141,Z141⟩,⟨Z925,Z4049,Z925,Z925⟩,(R u96 Z1567 96),(R u42 Z2335 42)⟩,⟨⟨(R u65 Z396 65),Z3469,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z4167,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1763,Z2437⟩,⟨⟨Z564,Z3823,Z564,Z564⟩,Z1275,(R u6 Z1920 6),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z723 71),Z3967,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,(R u42 Z2126 42),Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3257,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z4072,Z953,Z953⟩,(R u96 Z1621 96),Z2365⟩,⟨⟨Z459,Z3545,Z459,Z459⟩,(R u70 Z1103 70),Z1798,Z2474⟩,⟨⟨Z609,Z3905,Z609,Z609⟩,Z1322,Z1958,(R u120 Z2679 120)⟩,⟨⟨(R u96 Z775 96),Z3985,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1462,Z2203,(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2904 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z846,Z4013,Z846,Z846⟩,(R u96 Z1510 96),(R Z2271 u106 106)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3328,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4112,Z1001,Z1001⟩,(R u1 Z1659 1),Z2398⟩,⟨⟨Z507,Z3642,Z507,Z507⟩,(R u71 Z1153 71),Z1848,(R u50 Z2548 50)⟩,⟨⟨(R u6 Z650 6),Z3933,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u71 Z2004 71),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3070,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z897 u114 114),Z4033,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1549,Z2311⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3412,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4144,Z1041,Z1041⟩,Z1720,Z2421⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3749,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1223 57),Z1886,Z2613⟩,⟨⟨(R u7 Z694 7),Z3949,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1406 96),Z2059,Z2762⟩⟩,⟨⟨⟨Z164,(R u122 Z3203 122),Z164,Z164⟩,⟨Z931,Z4055,Z931,Z931⟩,Z1572,(R u42 Z2340 42)⟩,⟨⟨Z421,Z3473,Z421,Z421⟩,(R u6 Z1074 6),Z1773,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z576,Z3866,Z576,Z576⟩,Z1283,(R u6 Z1925 6),Z2647⟩,⟨⟨(R u71 Z730 71),Z3973,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1430,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2820⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3261 u125 125) u128 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z973 u148 148),Z4078,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u96 Z1630 96),(R Z2380 u106 106)⟩,⟨⟨Z474,Z3553,Z474,Z474⟩,(R u7 Z1118 7),(R (R Z1820 u44 44) u164 164),Z2483⟩,⟨⟨Z616,Z3909,Z616,Z616⟩,Z1336,(R u7 Z1968 7),Z2683⟩,⟨⟨Z787,Z3991,Z787,Z787⟩,(R Z1478 u125 125),(R Z2218 u105 105),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u120 Z2909 120) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z4017,Z856,Z856⟩,Z1516,Z2276⟩,⟨⟨(R u71 Z308 71),Z3372,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z4127,Z1013,Z1013⟩,(R u65 Z1679 65),Z2406⟩,⟨⟨Z516,Z3651,Z516,Z516⟩,Z1163,Z1852,(R u50 Z2557 50)⟩,⟨⟨(R u70 Z664 70),Z3937,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,Z2022,Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3103 u123 123) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z4039,Z903,Z903⟩,(R Z1555 u32 32),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z368,Z3422,Z368,Z368⟩,⟨(R Z1051 u69 69),Z4155,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1745 u106 106) u114 114),Z2427⟩,⟨⟨Z555,Z3757,Z555,Z555⟩,(R u57 Z1231 57),Z1895,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z3955,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1410,(R u57 (R u42 Z2074 42) 57),(R u120 Z2781 120)⟩⟩,⟨⟨⟨Z190,Z3220,Z190,Z190⟩,⟨Z939,Z4061,Z939,Z939⟩,Z1578,Z2345⟩,⟨⟨(R u42 Z431 42),Z3495,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u70 Z1089 70),Z1778,(R (R Z2461 u44 44) u176 176)⟩,⟨⟨Z580,Z3897,Z580,Z580⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1941 70),Z2655⟩,⟨⟨Z746,Z3977,Z746,Z746⟩,Z1440,Z2181,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3267,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z977 u148 148),Z4084,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R u96 Z1637 96) u128 128),Z2384⟩,⟨⟨Z481,Z3582,Z481,Z481⟩,(R u7 Z1126 7),Z1828,(R Z2487 u128 128)⟩,⟨⟨Z625,Z3915,Z625,Z625⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1976 7),Z2693⟩,⟨⟨(R u1 Z800 1),Z3997,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,(R (R Z2222 u105 105) u123 123),Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2889 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z4004,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2258⟩,⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z990,Z4103,Z990,Z990⟩,(R u1 Z1647 1),Z2389⟩,⟨⟨Z495,Z3602,Z495,Z495⟩,(R u71 Z1139 71),Z1835,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z635 6),Z3922,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1356,(R u71 Z1993 71),Z2706⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2928 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z4024,Z872,Z872⟩,(R u96 Z1522 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z313 71),Z3380,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4134,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u42 Z1698 42),Z2413⟩,⟨⟨Z526,Z3670,Z526,Z526⟩,(R u120 Z1196 120),(R Z1875 u5 5),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R u70 Z674 70),Z3942,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,Z2042,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3179 u58 58) u61 61) u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,Z4046,Z919,Z919⟩,(R u96 Z1564 96),Z2332⟩,⟨⟨(R u1 Z382 1),Z3443,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1060 6),Z4161,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1752,Z2433⟩,⟨⟨Z560,Z3817,Z560,Z560⟩,Z1269,(R u6 Z1914 6),Z2639⟩,⟨⟨(R u71 Z717 71),Z3962,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1418 96),(R u57 Z2083 57),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3234 u59 59) u61 61) u191 191),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z949,Z4068,Z949,Z949⟩,(R u96 Z1616 96),Z2358⟩,⟨⟨Z442,Z3519,Z442,Z442⟩,(R u70 Z1099 70),Z1789,Z2468⟩,⟨⟨(R Z601 u5 5),Z3902,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u122 Z1314 122),(R u70 Z1950 70),(R u50 Z2663 50)⟩,⟨⟨Z769,Z3982,Z769,Z769⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2897 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z4010,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1507 u32 32),Z2268⟩,⟨⟨(R u7 Z295 7),Z3324,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4108,Z998,Z998⟩,(R u1 Z1655 1),Z2394⟩,⟨⟨Z503,Z3610,Z503,Z503⟩,(R u71 Z1148 71),Z1842,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z644 6),Z3928,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2000 71),Z2713⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 (R u121 Z2979 121) 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z894 u114 114),Z4030,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1545,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3386,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4139,Z1035,Z1035⟩,(R u50 Z1705 50),Z2418⟩,⟨⟨Z533,Z3696,Z533,Z533⟩,(R u120 (R u96 Z1204 96) 120),Z1881,Z2601⟩,⟨⟨Z686,Z3946,Z686,Z686⟩,(R u96 Z1402 96),(R u120 Z2049 120),(R u50 Z2759 50)⟩⟩,⟨⟨⟨Z161,(R (R Z3184 u58 58) u190 190),Z161,Z161⟩,⟨Z926,Z4051,Z926,Z926⟩,(R u96 Z1569 96),(R u42 Z2336 42)⟩,⟨⟨(R u65 Z399 65),Z3470,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1069 6),Z1768,Z2439⟩,⟨⟨Z569,Z3824,Z569,Z569⟩,Z1277,(R u6 Z1921 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3968,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1425,(R u42 Z2135 42),Z2817⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z4074,Z954,Z954⟩,(R u96 Z1624 96),Z2369⟩,⟨⟨(R Z469 u106 106),Z3546,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1105,Z1799,Z2476⟩,⟨⟨Z610,Z3906,Z610,Z610⟩,Z1328,(R u7 Z1962 7),(R u120 Z2680 120)⟩,⟨⟨(R u96 Z777 96),Z3986,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1468,Z2205,(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u120 Z2906 120) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z4014,Z847,Z847⟩,(R u96 Z1511 96),(R Z2272 u106 106)⟩,⟨⟨(R u71 Z301 71),Z3351,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4123,Z1002,Z1002⟩,(R Z1661 u161 161),Z2399⟩,⟨⟨Z510,Z3644,Z510,Z510⟩,(R u71 Z1155 71),Z1849,(R u50 Z2551 50)⟩,⟨⟨(R u6 Z651 6),Z3934,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1377,Z2005,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3092 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z4034,Z898,Z898⟩,Z1550,Z2317⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3413,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4145,Z1043,Z1043⟩,(R Z1742 u114 114),Z2422⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3750,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1225 57),Z1889,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3950,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1407 96),(R u57 (R u42 Z2067 42) 57),(R u50 Z2770 50)⟩⟩,⟨⟨⟨Z187,(R (R Z3208 u125 125) u128 128),Z187,Z187⟩,⟨Z933,Z4057,Z933,Z933⟩,Z1573,(R u42 Z2341 42)⟩,⟨⟨Z424,Z3488,Z424,Z424⟩,(R u6 Z1076 6),Z1774,(R (R Z2458 u44 44) u176 176)⟩,⟨⟨Z577,Z3868,Z577,Z577⟩,Z1286,(R u70 Z1935 70),(R u50 Z2649 50)⟩,⟨⟨(R u71 Z732 71),Z3974,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1431,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2821⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3262 u123 123) u128 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z974 u148 148),Z4080,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u96 Z1634 96),(R Z2381 u106 106)⟩,⟨⟨Z477,Z3555,Z477,Z477⟩,(R u7 Z1120 7),(R (R Z1823 u44 44) u164 164),(R Z2484 u128 128)⟩,⟨⟨Z618,Z3910,Z618,Z618⟩,Z1339,(R u7 Z1971 7),(R u120 Z2690 120)⟩,⟨⟨Z792,Z3992,Z792,Z792⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2219 u105 105) u123 123),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u120 Z2910 120) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z858 50),Z4018,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1517,Z2278⟩,⟨⟨(R u71 Z309 71),Z3373,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1017,Z4129,Z1017,Z1017⟩,(R (R Z1687 u105 105) u113 113),Z2409⟩,⟨⟨Z519,Z3661,Z519,Z519⟩,(R (R Z1187 u32 32) u56 56),Z1860,(R u50 Z2560 50)⟩,⟨⟨(R u70 Z667 70),Z3938,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R Z2034 u56 56),Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3158,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z4040,Z905,Z905⟩,(R Z1558 u32 32),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3424,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4156,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1746,Z2429⟩,⟨⟨Z556,Z3810,Z556,Z556⟩,(R u57 Z1232 57),(R Z1900 u69 69),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z3956,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,(R u57 Z2076 57),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3221,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z942,Z4062,Z942,Z942⟩,Z1579,(R u42 Z2346 42)⟩,⟨⟨Z433,Z3500,Z433,Z433⟩,(R u70 Z1091 70),Z1780,Z2462⟩,⟨⟨Z586,Z3898,Z586,Z586⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1944 70),Z2656⟩,⟨⟨Z752,Z3978,Z752,Z752⟩,Z1442,Z2185,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3270,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z4085,Z978,Z978⟩,(R (R u96 Z1638 96) u128 128),Z2385⟩,⟨⟨Z484,Z3585,Z484,Z484⟩,(R u7 Z1127 7),Z1830,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R Z627 u69 69),Z3916,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1977 7),(R Z2697 u114 114)⟩,⟨⟨(R u1 Z802 1),Z3998,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2254,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2891 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z814 u145 145),Z4005,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1500,Z2259⟩,⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z4104,Z992,Z992⟩,(R u1 Z1649 1),Z2390⟩,⟨⟨Z496,Z3603,Z496,Z496⟩,(R u71 Z1142 71),Z1836,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z638 6),Z3923,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1365,(R u71 Z1994 71),Z2707⟩⟩,⟨⟨⟨Z35,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z35,Z35⟩,⟨Z873,Z4026,Z873,Z873⟩,(R u96 Z1523 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3382,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z4135,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u50 Z1699 50),Z2414⟩,⟨⟨Z527,Z3689,Z527,Z527⟩,(R u120 (R u96 Z1198 96) 120),(R Z1876 u5 5),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R u70 Z676 70),Z3943,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R u120 Z2043 120),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3180 u58 58) u61 61) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z4047,Z921,Z921⟩,(R u96 Z1565 96),Z2333⟩,⟨⟨(R u1 Z383 1),Z3445,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),Z4165,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1754,Z2434⟩,⟨⟨Z562,Z3818,Z562,Z562⟩,Z1272,(R u6 Z1915 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3963,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1419 96),(R u42 Z2122 42),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3236 u59 59) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z950,Z4069,Z950,Z950⟩,(R u96 Z1618 96),Z2359⟩,⟨⟨Z450,Z3521,Z450,Z450⟩,(R u70 Z1100 70),Z1794,Z2470⟩,⟨⟨(R Z602 u5 5),Z3903,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u122 Z1315 122),(R u70 Z1951 70),Z2667⟩,⟨⟨(R u96 Z771 96),Z3983,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1456,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2898 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4011,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1508 96),Z2269⟩,⟨⟨(R u7 Z296 7),Z3325,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4110,Z999,Z999⟩,(R u1 Z1656 1),Z2395⟩,⟨⟨Z504,Z3611,Z504,Z504⟩,(R u71 Z1150 71),Z1846,(R u50 Z2542 50)⟩,⟨⟨(R u6 Z647 6),Z3929,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),(R u71 Z2002 71),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 (R (R Z2998 u106 106) u114 114) 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z895 u114 114),Z4031,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1546,Z2304⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3388,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4141,Z1037,Z1037⟩,(R u50 (R u42 Z1707 42) 50),Z2419⟩,⟨⟨Z538,Z3743,Z538,Z538⟩,(R u120 (R u96 Z1207 96) 120),Z1883,Z2606⟩,⟨⟨(R u7 Z688 7),Z3947,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1403,(R u120 Z2051 120),(R u50 Z2760 50)⟩⟩,⟨⟨⟨Z162,(R u122 Z3201 122),Z162,Z162⟩,⟨Z928,Z4053,Z928,Z928⟩,(R u96 Z1570 96),Z2337⟩,⟨⟨(R u65 Z405 65),Z3471,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1071 6),Z1769,Z2449⟩,⟨⟨Z574,Z3825,Z574,Z574⟩,Z1280,(R u6 Z1923 6),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3969,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2818⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z965,Z4075,Z965,Z965⟩,(R u96 Z1625 96),Z2371⟩,⟨⟨(R Z472 u106 106),Z3548,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1110,Z1806,Z2479⟩,⟨⟨Z612,Z3907,Z612,Z612⟩,Z1333,(R u7 Z1965 7),Z2681⟩,⟨⟨(R u96 Z781 96),Z3987,(R u96 Z781 96),(R u96 Z781 96)⟩,(R (R Z1476 u89 89) u125 125),Z2214,(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u120 Z2907 120) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u50 Z849 50),Z4015,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1512,(R Z2273 u106 106)⟩,⟨⟨(R u71 Z302 71),Z3352,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4124,Z1003,Z1003⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨Z512,Z3645,Z512,Z512⟩,(R u71 Z1156 71),Z1850,(R u50 Z2553 50)⟩,⟨⟨(R u6 Z653 6),Z3935,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1378,Z2011,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3093 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z4036,Z900,Z900⟩,Z1552,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3415,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4146,Z1045,Z1045⟩,(R (R Z1743 u106 106) u114 114),Z2424⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3754,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1226 57),Z1890,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3951,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1408 96),(R u57 (R u42 Z2070 42) 57),(R u50 Z2771 50)⟩⟩,⟨⟨⟨Z188,Z3211,Z188,Z188⟩,⟨Z935,Z4058,Z935,Z935⟩,Z1575,(R u42 Z2342 42)⟩,⟨⟨(R u42 Z425 42),Z3489,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u6 Z1077 6),Z1775,(R Z2459 u176 176)⟩,⟨⟨Z578,Z3895,Z578,Z578⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1938 70),(R u50 Z2650 50)⟩,⟨⟨Z735,Z3975,Z735,Z735⟩,Z1434,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2823⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3263 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z975 u148 148),Z4081,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R u96 Z1635 96) u128 128),Z2382⟩,⟨⟨Z478,Z3560,Z478,Z478⟩,(R u7 Z1122 7),(R (R Z1824 u44 44) u164 164),(R Z2485 u128 128)⟩,⟨⟨Z619,Z3911,Z619,Z619⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1973 7),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z795 1),Z3995,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u120 Z2911 120) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z860 50),Z4020,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1518 96),Z2280⟩,⟨⟨(R u71 Z310 71),Z3375,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4130,Z1019,Z1019⟩,Z1693,Z2410⟩,⟨⟨Z521,Z3663,Z521,Z521⟩,(R u96 Z1191 96),Z1866,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z3939,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R Z2035 u56 56),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3172,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z4042,Z907,Z907⟩,(R u96 Z1561 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3425,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z4157,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1748,Z2430⟩,⟨⟨Z557,Z3811,Z557,Z557⟩,(R u57 Z1234 57),(R Z1901 u69 69),Z2626⟩,⟨⟨(R u7 Z704 7),Z3959,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1412 96),(R u57 Z2078 57),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3231,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z945,Z4063,Z945,Z945⟩,Z1586,(R u42 Z2348 42)⟩,⟨⟨(R u42 Z434 42),Z3501,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u70 Z1093 70),Z1783,Z2463⟩,⟨⟨Z590,Z3899,Z590,Z590⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1946 70),Z2657⟩,⟨⟨(R Z760 u32 32),Z3979,(R Z760 u32 32),(R Z760 u32 32)⟩,(R (R Z1450 u61 61) u157 157),Z2188,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3276,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z4087,Z980,Z980⟩,(R (R u96 Z1639 96) u128 128),Z2386⟩,⟨⟨Z486,Z3586,Z486,Z486⟩,(R u7 Z1129 7),Z1831,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R Z628 u69 69),Z3919,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1978 7),Z2700⟩,⟨⟨(R u1 Z804 1),Z3999,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2255,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2892 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z821 65),Z4006,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1502 u32 32),Z2266⟩,⟨⟨(R u7 Z292 7),Z3321,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z994,Z4105,Z994,Z994⟩,(R u1 Z1650 1),Z2392⟩,⟨⟨Z500,Z3606,Z500,Z500⟩,(R u71 Z1144 71),Z1837,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z641 6),Z3924,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1997 71),Z2710⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 (R u121 Z2973 121) 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z4027,Z876,Z876⟩,Z1532,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z315,Z3384,Z315,Z315⟩,⟨Z1032,Z4137,Z1032,Z1032⟩,(R u50 (R u42 Z1701 42) 50),Z2415⟩,⟨⟨Z528,Z3690,Z528,Z528⟩,(R u96 Z1200 96),Z1879,Z2594⟩,⟨⟨(R u70 Z677 70),Z3944,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1396 u32 32),(R u120 Z2045 120),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3181 u58 58) u61 61) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z4048,Z924,Z924⟩,(R u96 Z1566 96),(R u42 Z2334 42)⟩,⟨⟨(R u1 Z386 1),Z3446,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z4166,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1760,Z2435⟩,⟨⟨Z563,Z3820,Z563,Z563⟩,Z1274,(R u6 Z1918 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3964,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1420 96),(R u42 Z2124 42),(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z4071,Z951,Z951⟩,(R u96 Z1619 96),Z2363⟩,⟨⟨Z453,Z3524,Z453,Z453⟩,(R u70 Z1102 70),Z1795,Z2472⟩,⟨⟨Z607,Z3904,Z607,Z607⟩,(R Z1316 u89 89),Z1952,(R u120 Z2678 120)⟩,⟨⟨Z772,Z3984,Z772,Z772⟩,Z1457,Z2201,(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2901 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z4012,Z845,Z845⟩,(R u96 Z1509 96),(R Z2270 u106 106)⟩,⟨⟨(R u7 Z297 7),Z3327,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4111,Z1000,Z1000⟩,(R u1 Z1658 1),Z2396⟩,⟨⟨Z506,Z3613,Z506,Z506⟩,(R u71 Z1152 71),Z1847,(R u50 Z2547 50)⟩,⟨⟨(R u6 Z648 6),Z3930,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2003 71),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3052,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z896 u114 114),Z4032,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1547,Z2306⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3390,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z4142,Z1039,Z1039⟩,(R u50 (R u42 Z1710 42) 50),Z2420⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3746,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1220 57),Z1884,Z2607⟩,⟨⟨(R u7 Z691 7),Z3948,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1404,(R u120 Z2054 120),Z2761⟩⟩,⟨⟨⟨Z163,(R u122 Z3202 122),Z163,Z163⟩,⟨Z929,Z4054,Z929,Z929⟩,Z1571,Z2339⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3472,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u6 Z1073 6),Z1772,(R (R Z2456 u44 44) u176 176)⟩,⟨⟨Z575,Z3854,Z575,Z575⟩,Z1281,(R u6 Z1924 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3970,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1429,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2819⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z972 u148 148),Z4076,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1627 96),(R Z2377 u106 106)⟩,⟨⟨(R Z473 u106 106),Z3550,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u7 Z1116 7),Z1812,(R Z2482 u128 128)⟩,⟨⟨Z613,Z3908,Z613,Z613⟩,Z1334,(R u7 Z1967 7),Z2682⟩,⟨⟨(R u96 Z784 96),Z3988,(R u96 Z784 96),(R u96 Z784 96)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2908 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z854 50),Z4016,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1513,(R Z2275 u106 106)⟩,⟨⟨(R u71 Z303 71),Z3353,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4126,Z1004,Z1004⟩,(R u65 Z1673 65),Z2404⟩,⟨⟨Z513,Z3647,Z513,Z513⟩,Z1158,Z1851,(R u50 Z2554 50)⟩,⟨⟨(R u70 Z661 70),Z3936,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,Z2016,Z2729⟩⟩,⟨⟨⟨Z88,(R u122 Z3094 122),Z88,Z88⟩,⟨Z902,Z4038,Z902,Z902⟩,Z1553,(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3417,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4153,Z1048,Z1048⟩,(R (R Z1744 u106 106) u114 114),Z2425⟩,⟨⟨Z554,Z3756,Z554,Z554⟩,(R u57 Z1229 57),Z1892,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3952,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,(R u57 (R u42 Z2072 42) 57),(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z189,Z3219,Z189,Z189⟩,⟨Z937,Z4060,Z937,Z937⟩,Z1576,Z2343⟩,⟨⟨(R u42 Z428 42),Z3491,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u70 Z1086 70),Z1777,(R (R Z2460 u44 44) u176 176)⟩,⟨⟨Z579,Z3896,Z579,Z579⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1940 70),(R u50 Z2651 50)⟩,⟨⟨Z739,Z3976,Z739,Z739⟩,Z1439,Z2170,Z2824⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3265,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z976 u148 148),Z4082,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R u96 Z1636 96) u128 128),Z2383⟩,⟨⟨Z480,Z3581,Z480,Z480⟩,(R u7 Z1124 7),(R (R Z1825 u44 44) u164 164),(R Z2486 u128 128)⟩,⟨⟨Z622,Z3912,Z622,Z622⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1974 7),(R u120 Z2692 120)⟩,⟨⟨(R u1 Z798 1),Z3996,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R Z2221 u123 123),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2926 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z863 50),Z4022,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1519 96),Z2283⟩,⟨⟨(R u71 Z311 71),Z3376,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4131,Z1022,Z1022⟩,(R u42 Z1695 42),Z2411⟩,⟨⟨Z522,Z3665,Z522,Z522⟩,(R u120 Z1193 120),Z1869,(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3940,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,Z2038,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3173,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z4043,Z913,Z913⟩,(R u96 Z1562 96),Z2329⟩,⟨⟨(R u1 Z376 1),Z3427,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z4159,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1749,Z2431⟩,⟨⟨Z558,Z3813,Z558,Z558⟩,(R u57 Z1235 57),Z1905,Z2627⟩,⟨⟨(R u7 Z706 7),Z3960,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1413 96),(R u57 Z2080 57),Z2787⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3232 u59 59) u61 61) u191 191),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z4065,Z947,Z947⟩,(R u96 Z1614 96),Z2353⟩,⟨⟨(R u42 Z437 42),Z3505,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u70 Z1095 70),Z1784,Z2465⟩,⟨⟨Z596,Z3900,Z596,Z596⟩,(R u122 Z1310 122),(R u70 Z1947 70),(R u50 Z2661 50)⟩,⟨⟨(R Z763 u32 32),Z3980,(R Z763 u32 32),(R Z763 u32 32)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3317,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,Z4088,Z984,Z984⟩,Z1640,Z2387⟩,⟨⟨Z490,Z3598,Z490,Z490⟩,(R u7 Z1130 7),Z1832,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R Z630 u69 69),Z3920,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1353,(R u71 Z1988 71),Z2703⟩,⟨⟨(R u1 Z806 1),Z4000,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2256,(R u120 Z2886 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457215 ok2457215)
