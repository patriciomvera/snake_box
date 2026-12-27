import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2089087) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (lf 125907840311491) (lf 69825364418639)) (node (node (lf 100066162565266) (lf 3162395) (lf 100066162565266) (lf 100066162565266)) (node (lf 3691405347) (lf 126458065109076) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 130307766132901)) (node (node (lf 10671579287) (lf 3162439) (lf 10671579287) (lf 10671579287)) (lf 11584834534455803985946) (lf 62128917192781) (lf 59930565173323)) (node (node (lf 56628003266595) (lf 3342701) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705567) (lf 14564368585) (lf 69826438324327))) (node (node (node (lf 1417373) (lf 2072817) (lf 1417373) (lf 1417373)) (node (lf 12685025453) (lf 109963377180726) (lf 12685025453) (lf 12685025453)) (lf 47834057990211) (lf 140202699579551)) (node (node (lf 120407060603027) (lf 3227943) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 128657491050586) (lf 103916265447573) (lf 103916265447573)) (lf 5436448843) (lf 61029808136231)) (node (node (lf 123158188531870) (lf 3211601) (lf 123158188531870) (lf 123158188531870)) (lf 68723839311931) (lf 1745091) (lf 130857655943338)) (node (node (lf 819750800968704162) (lf 3449251) (lf 819750800968704162) (lf 819750800968704162)) (lf 140200551833775) (lf 999920078253801626) (lf 140203773485263))) (node (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 91277957943850287122169894) (lf 123157785346106) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1035945575865442498) (lf 12986944728738600517712)) (node (node (lf 4093911069) (lf 3277107) (lf 4093911069) (lf 4093911069)) (node (lf 11437233557518980268054) (lf 131956831289446) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906513101) (lf 62129454243941)) (node (node (lf 93469629776035) (lf 3490139) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187765) (lf 14564368581) (lf 68726792429613)) (node (node (lf 101716168335525) (lf 3539327) (lf 101716168335525) (lf 101716168335525)) (lf 12953575613) (lf 68725718556749) (lf 62129722695729))) (node (node (node (lf 1243039678521843730) (lf 3211535) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 35737416605737) (lf 138551351017536) (lf 35737416605737) (lf 35737416605737)) (lf 119311039013061) (lf 7181492323)) (node (node (lf 8117414157133615939732) (lf 3522875) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974313) (lf 14027448523) (lf 132506789404841)) (node (node (lf 125905692565667) (lf 3375461) (lf 125905692565667) (lf 125905692565667)) (lf 9298010295745849426076) (lf 14564384919) (lf 139104127590573)) (node (node (lf 32438747488291) (lf 2080894) (lf 32438747488291) (lf 32438747488291)) (lf 1614019) (lf 9298167940976811344028) (lf 1908921)))) (node (node (node (node (lf 1597587) (lf 210015244501054) (lf 1597587) (lf 1597587)) (node (lf 3288703013) (lf 116560312827956) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 123710025195727)) (node (node (lf 50029859676187) (lf 3490077) (lf 50029859676187) (lf 50029859676187)) (node (lf 92484965266054652776169490) (lf 139652204838996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 120410416455883) (lf 129757943210148)) (node (node (lf 14966579351) (lf 3375433) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 114912858317001) (lf 13355938164705535475786)) (node (node (lf 10847144907794660253730) (lf 3408241) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 96114251527134608856825886) (lf 52233044189259) (lf 69826438324271))) (node (node (node (lf 385055) (lf 1974497) (lf 385055) (lf 385055)) (node (lf 15906349229) (lf 123157516910646) (lf 15906349229) (lf 15906349229)) (lf 12027736546106405347394) (lf 9371954918371161129118)) (node (node (lf 120409073901723) (lf 3424553) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442524820) (lf 125359358771296) (lf 103366442524820) (lf 103366442524820)) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 2885984291) (lf 3424597) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 1761427) (lf 62129722712109)) (node (node (lf 1035927981531652258) (lf 3391869) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 9371810785588751548574) (lf 68725987057755) (lf 9372026984762366017742))) (node (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 131953878499386) (lf 16040468655) (lf 16040468655)) (lf 48933703852103) (lf 12986944727638820388896)) (node (node (lf 6241624093) (lf 3473717) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091735) (lf 138554169589866) (lf 105015777091735) (lf 105015777091735)) (lf 8707854109071898132676) (lf 62129454243881)) (node (node (lf 55528357404707) (lf 3318163) (lf 55528357404707) (lf 55528357404707)) (lf 103916399665309) (lf 14295802005) (lf 139104396091627)) (node (node (lf 6789194545579406164104) (lf 1523770) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953526433) (lf 123709890977997) (lf 13577312605488242360368))) (node (node (node (lf 117110136348821) (lf 3326223) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215908654132681343016) (lf 119860189937736) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 128106595131529) (lf 7181459491)) (node (node (lf 4228128799) (lf 3277119) (lf 4228128799) (lf 4228128799)) (lf 12416639145) (lf 13893198023) (lf 16175145189)) (node (node (lf 125906229469349) (lf 3506533) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244527) (lf 14430036119) (lf 9298240007368015970476)) (node (node (lf 10994520702001000833058) (lf 105564391079976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 53332690034775) (lf 2072701)))) (node (node (node (node (lf 17717067785) (lf 17114718431) (lf 17717067785) (lf 17717067785)) (node (lf 7315234853) (lf 125356405981236) (lf 7315234853) (lf 7315234853)) (lf 1026937276964839618) (lf 140202833862871)) (node (node (lf 50031738740763) (lf 3522851) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834773) (lf 126458199326806) (lf 33538661834773) (lf 33538661834773)) (lf 129207314784459) (lf 1892455)) (node (node (lf 53330676293663) (lf 3490121) (lf 53330676293663) (lf 53330676293663)) (lf 104466222637210) (lf 132505178579145) (lf 13355938164155175485482)) (node (node (lf 127004935774371) (lf 3539313) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117051) (lf 1558296054712582170) (lf 132507192090855))) (node (node (node (lf 1433759) (lf 3162371) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 131953610063926) (lf 4228259887) (lf 4228259887)) (lf 127007486189767) (lf 53332690051153)) (node (node (lf 981886983818403986) (lf 3195179) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772796967) (lf 138553498501216) (lf 31339772796967) (lf 31339772796967)) (lf 7315497029) (lf 128108608413863)) (node (node (lf 3422871587) (lf 3408215) (lf 3422871587) (lf 3422871587)) (lf 68723839311925) (lf 1744981) (lf 68726792478797)) (node (node (lf 31339370061863) (lf 3506557) (lf 31339370061863) (lf 31339370061863)) (lf 1581121) (lf 51133398294557) (lf 9372026984762097385646))) (node (node (node (lf 1237139) (lf 3227913) (lf 1237139) (lf 1237139)) (node (lf 12819226791) (lf 116561118134336) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485877768) (lf 123709890961569)) (node (node (lf 12684861595) (lf 3408183) (lf 12684861595) (lf 12684861595)) (node (lf 101167352037526) (lf 139654889193596) (lf 101167352037526) (lf 101167352037526)) (lf 6376005711) (lf 57731139051561)) (node (node (lf 55528894308389) (lf 3440993) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138605) (lf 48934106488855) (lf 130307900350669)) (node (node (lf 8560118009301034123400) (lf 1753174) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 139103053766861) (lf 132507192107185))) (node (node (node (lf 1237015) (lf 3195157) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328744) (lf 128656283091016) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8560226109437932765320) (lf 59930162520101)) (node (node (lf 6375596059) (lf 3440961) (lf 6375596059) (lf 6375596059)) (lf 12953526441) (lf 16040714439) (lf 128108474212521)) (node (node (lf 1026919682631049378) (lf 3424615) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356211743) (lf 53332287348821) (lf 69826572574827)) (node (node (lf 129205167038635) (lf 119858042454056) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 53332690001999) (lf 208915598639164)))) (node (node (node (node (lf 368669) (lf 2089213) (lf 368669) (lf 368669)) (node (lf 11611234469) (lf 138550545711156) (lf 11611234469) (lf 11611234469)) (lf 56629748359235) (lf 122610245099679)) (node (node (lf 87421711769747) (lf 3309861) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363446580124630417428) (lf 139652339056726) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053955576194228418) (lf 57731273252903)) (node (node (lf 123705863954589) (lf 3244363) (lf 123705863954589) (lf 123705863954589)) (lf 1548349) (lf 1080987069898670280) (lf 130857723322570)) (node (node (lf 100617059360931) (lf 3473779) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 121510733373595) (lf 132507192058031))) (node (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 109963645616186) (lf 7449468971) (lf 7449468971)) (lf 127008023109831) (lf 53332689952801)) (node (node (lf 1946378261) (lf 3457325) (lf 1946378261) (lf 1946378261)) (node (lf 34638307680279) (lf 131956697071716) (lf 34638307680279) (lf 34638307680279)) (lf 14832738507) (lf 127558852591782)) (node (node (lf 87650737709102135901454371) (lf 3539287) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810909) (lf 1531274456747122708) (lf 62129722662957)) (node (node (lf 89464347826477860678582308) (lf 3408255) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779568160) (lf 68725987057749) (lf 62129856946225))) (node (node (node (lf 46731190509587) (lf 3260685) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 6913040483)) (node (node (lf 14832378013) (lf 3522871) (lf 14832378013) (lf 14832378013)) (lf 31339772813353) (lf 7449731147) (lf 128108608659657)) (node (node (lf 95119098552483) (lf 3539297) (lf 95119098552483) (lf 95119098552483)) (lf 7084401006900703232156) (lf 1540279456911376406) (lf 139104396091621)) (node (node (lf 58827026571307) (lf 1884262) (lf 58827026571307) (lf 58827026571307)) (lf 6644392003) (lf 139103053717709) (lf 8892402629997261095088))) (node (node (node (lf 1252047977422446610) (lf 3211543) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 3959857203) (lf 117661971955796) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 13134550210374361710628)) (node (node (lf 10805829787) (lf 3178821) (lf 10805829787) (lf 10805829787)) (lf 33539064487979) (lf 53331750412361) (lf 8855486620552901755048)) (node (node (lf 56627600613411) (lf 3391851) (lf 56627600613411) (lf 56627600613411)) (lf 34638576148527) (lf 14564384981) (lf 62129856897103)) (node (node (lf 129205167022243) (lf 128654135607336) (lf 129205167022243) (lf 129205167022243)) (lf 55531042086981) (lf 69825498701855) (lf 16980484317))))) (node (node (node (node (node (lf 548883) (lf 69826438225983) (lf 548883) (lf 548883)) (node (lf 3288703019) (lf 102266661453876) (lf 3288703019) (lf 3288703019)) (lf 125908377182403) (lf 69825364418591)) (node (node (lf 117658348609682) (lf 3195163) (lf 117658348609682) (lf 117658348609682)) (node (lf 3691405331) (lf 128657088397396) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 128108474179749)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (lf 11584825526706189451290) (lf 62128917192777) (lf 59930565173291)) (node (node (lf 56628540137507) (lf 3285391) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672815) (lf 15101272265) (lf 61030076833871))) (node (node (node (lf 1679517) (lf 2072801) (lf 1679517) (lf 1679517)) (node (lf 15906250925) (lf 116560447045686) (lf 15906250925) (lf 15906250925)) (lf 56630687883331) (lf 9371954918371161194702)) (node (node (lf 120409073885339) (lf 3309863) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 131956025983066) (lf 101716973625493) (lf 101716973625493)) (lf 5167996997) (lf 13208364209916567371846)) (node (node (lf 123158188531868) (lf 3342673) (lf 123158188531868) (lf 123158188531868)) (lf 33539064504365) (lf 1745043) (lf 1941613)) (node (node (lf 1035923583082487970) (lf 3187075) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 140200551833759) (lf 1810525) (lf 140203773485231))) (node (node (node (lf 3422740499) (lf 3449251) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 12986944728738600517664)) (node (node (lf 6241394717) (lf 3375413) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835849238) (lf 138553901154406) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832738501) (lf 57731273498697)) (node (node (lf 1351717) (lf 3277149) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 14564368533) (lf 110016382146554406048989228)) (node (node (lf 128104447402149) (lf 1376296) (lf 128104447402149) (lf 128104447402149)) (lf 12953575609) (lf 68725718556701) (lf 13577312605488510992464))) (node (node (node (lf 1243039680132513813) (lf 3244303) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 62125695672361) (lf 139650862661696) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035269) (lf 6913024067)) (node (node (lf 1302559) (lf 3178813) (lf 1302559) (lf 1302559)) (lf 12416639157) (lf 14027448519) (lf 15638257865)) (node (node (lf 125906229436579) (lf 3391845) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808193998979228) (lf 122610110881991) (lf 9298240007368016167116)) (node (node (lf 58827026554915) (lf 98967321215016) (lf 58827026554915) (lf 58827026554915)) (lf 13624729795) (lf 9298154428528259072156) (lf 1777849)))) (node (node (node (node (lf 1597603) (lf 1720444884026638398) (lf 1597603) (lf 1597603)) (node (lf 4094042157) (lf 117659824472116) (lf 4094042157) (lf 4094042157)) (lf 954875284611965122) (lf 140202833862875)) (node (node (lf 32437539397651) (lf 3178785) (lf 32437539397651) (lf 32437539397651)) (node (lf 1482805) (lf 119861129461846) (lf 1482805) (lf 1482805)) (lf 129206509478091) (lf 127558718357668)) (node (node (lf 14966841503) (lf 3408201) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 123709085573325) (lf 13355938164705535475754)) (node (node (lf 10847144912193109418018) (lf 3441009) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 106115691405495) (lf 52233044189211) (lf 69826438291535))) (node (node (node (lf 647199) (lf 1974465) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 125356540198966) (lf 1433647) (lf 1433647)) (lf 118210990497987) (lf 9371954918370892693662)) (node (node (lf 120409073868947) (lf 3457321) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167217803412) (lf 126458870415456) (lf 101167217803412) (lf 101167217803412)) (lf 6241787981) (lf 13208364209366475784230)) (node (node (lf 3422855203) (lf 3473749) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 1794243) (lf 68726792478821)) (node (node (lf 1384489) (lf 3416479) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 53332555816989) (lf 9372026984762366017710))) (node (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 138550948364346) (lf 11745452199) (lf 11745452199)) (lf 57729796874309) (lf 15101321437)) (node (node (lf 85837127663781805736280084) (lf 3506485) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642742935) (lf 139653681234026) (lf 105015642742935) (lf 105015642742935)) (lf 1695823) (lf 57731273269289)) (node (node (lf 55528894275619) (lf 3342687) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 119311307415701) (lf 132507057873101)) (node (node (lf 8560118009301034123428) (lf 1572928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7121298999747529801888) (lf 139103322218715) (lf 13577312604388730732592))) (node (node (node (lf 98966516703378) (lf 3424531) (lf 98966516703378) (lf 98966516703378)) (node (lf 106114751766697) (lf 123158724870216) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013001) (lf 106993846205060452603936802)) (node (node (lf 6375612447) (lf 3350935) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 14966972619) (lf 132506789388489)) (node (node (lf 125906229502117) (lf 3539301) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244511) (lf 122609976533143) (lf 9298240007367613317292)) (node (node (lf 10994736874783114616866) (lf 109962437656616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734143692867) (lf 53332690034767) (lf 68726792364093)))) (node (node (node (node (lf 17717329929) (lf 17114718399) (lf 17717329929) (lf 17717329929)) (node (lf 7315365933) (lf 126455917625396) (lf 7315365933) (lf 7315365933)) (lf 1026937276964864197) (lf 123710025162911)) (node (node (lf 50031738707987) (lf 3178789) (lf 50031738707987) (lf 50031738707987)) (node (lf 29140480991253) (lf 128657222615126) (lf 29140480991253) (lf 29140480991253)) (lf 129207314800843) (lf 61029942616163)) (node (node (lf 53330676293661) (lf 3539273) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844155546) (lf 132506252353741) (lf 131407546245323)) (node (node (lf 100617059377319) (lf 3359091) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 1558297154224209946) (lf 132507192090831))) (node (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 138550679928886) (lf 7449485359) (lf 7449485359)) (lf 127008023060679) (lf 53332690051105)) (node (node (lf 981886983952621714) (lf 3244331) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638441930775) (lf 139653010145376) (lf 34638441930775) (lf 34638441930775)) (lf 7315628109) (lf 131407143297191)) (node (node (lf 6644097059) (lf 3424599) (lf 6644097059) (lf 6644097059)) (lf 68723839311917) (lf 51133264076821) (lf 68726792478765)) (node (node (lf 31339370061861) (lf 3539325) (lf 31339370061861) (lf 31339370061861)) (lf 35738356260913) (lf 68725718605901) (lf 1974385))) (node (node (node (lf 1269907) (lf 3178765) (lf 1269907) (lf 1269907)) (node (lf 16040452263) (lf 117660629778496) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 15101305041)) (node (node (lf 14832345243) (lf 3424567) (lf 14832345243) (lf 14832345243)) (lf 104465886920854) (lf 7449747535) (lf 62129453998121)) (node (node (lf 55528894341157) (lf 3473761) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 1540282755513507910) (lf 130307900350637)) (node (node (lf 8560118009301034107016) (lf 1785946) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 139103053766813) (lf 16175194345))) (node (node (node (lf 47832446984211) (lf 3227925) (lf 47832446984211) (lf 47832446984211)) (node (lf 1080969475564880044) (lf 131954818023496) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8560262138234951729288) (lf 55531981545509)) (node (node (lf 4228112407) (lf 3522881) (lf 4228112407) (lf 4228112407)) (lf 864792845495992488) (lf 16040845519) (lf 16175145161)) (node (node (lf 1026919682631073957) (lf 3457383) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956087) (lf 48934106603593) (lf 62129856929871)) (node (node (lf 102816082649251) (lf 123156577386536) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 69825498701911) (lf 1711436585126035516)))) (node (node (node (node (lf 630813) (lf 2089201) (lf 630813) (lf 630813)) (node (lf 12684992683) (lf 139650057355316) (lf 12684992683) (lf 12684992683)) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 102815008792731) (lf 3326245) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 123159932829786) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053962173263995074) (lf 61029808365639)) (node (node (lf 123708011454621) (lf 3260747) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 1080987069898653896) (lf 130857723322538)) (node (node (lf 127005338427555) (lf 3506547) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866551) (lf 14967070923) (lf 140203773485287))) (node (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 116560715481146) (lf 4228243495) (lf 4228243495)) (lf 963883583378350274) (lf 53332555800609)) (node (node (lf 4093878299) (lf 3457327) (lf 4093878299) (lf 4093878299)) (node (lf 30239992635415) (lf 138553766936676) (lf 30239992635415) (lf 30239992635415)) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 11208532131) (lf 3359067) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 1531272257522401300) (lf 68727060930637)) (node (node (lf 89464347790445215167578120) (lf 3441023) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 11806208975238779502624) (lf 53332555767837) (lf 62129856913489))) (node (node (node (lf 46732801122323) (lf 3293453) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622121) (lf 126456722931776) (lf 35737416622121) (lf 35737416622121)) (lf 119311039013063) (lf 7181475939)) (node (node (lf 12684861589) (lf 3359035) (lf 12684861589) (lf 12684861589)) (lf 35737953558569) (lf 6375989319) (lf 128108608659625)) (node (node (lf 99517145063587) (lf 3162467) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697964) (lf 12617996333166656798742) (lf 132507057823949)) (node (node (lf 32438613270563) (lf 1917034) (lf 32438613270563) (lf 32438613270563)) (lf 11880144576919061954627) (lf 139103053717661) (lf 811059))) (node (node (node (lf 100615985488019) (lf 3227927) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187619) (lf 119860995244116) (lf 3557187619) (lf 3557187619)) (lf 50032947060803) (lf 13134568224772871192612)) (node (node (lf 10805829783) (lf 3195205) (lf 10805829783) (lf 10805829783)) (lf 34638576115739) (lf 62128917192783) (lf 1925227)) (node (node (lf 30239724216359) (lf 3441003) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148511) (lf 15101272279) (lf 62129856897071)) (node (node (lf 837765199746654370) (lf 131952670539816) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953868503918762827842) (lf 69825364451415) (lf 16980484285))))) (node (node (node (node (node (lf 141841429446674) (lf 210015244632158) (lf 141841429446674) (lf 141841429446674)) (node (lf 3020251173) (lf 105565196386356) (lf 3020251173) (lf 3020251173)) (lf 125907840344261) (lf 105784551419033653416149022)) (node (node (lf 117659959222418) (lf 3244315) (lf 117659959222418) (lf 117659959222418)) (node (lf 3959840803) (lf 131955623329876) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 130307497435301)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 12396644407632502292552) (lf 61030076801099)) (node (node (lf 56628540203047) (lf 3309935) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672799) (lf 1008925627905638600) (lf 61030076833839))) (node (node (node (lf 1679533) (lf 2072769) (lf 1679533) (lf 1679533)) (node (lf 12684992677) (lf 117659958689846) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 8265145767599913156766)) (node (node (lf 102815008776339) (lf 3375401) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 138553095848026) (lf 103915996881045) (lf 103915996881045)) (lf 6241755211) (lf 13208364209916567371814)) (node (node (lf 1335331) (lf 3375445) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 1794263) (lf 62129722712165)) (node (node (lf 1035927981128999074) (lf 3219847) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 7084410014100092207262) (lf 53332555817045) (lf 140203773452495))) (node (node (node (lf 3422773267) (lf 3482023) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 12986944728738600452128)) (node (node (lf 4093878293) (lf 3391797) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579116744491030) (lf 139653412798566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906480325) (lf 57731273498665)) (node (node (lf 29139809902627) (lf 3342685) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 14832804037) (lf 110016824868412175078228012)) (node (node (lf 101716168319113) (lf 1474612) (lf 101716168319113) (lf 101716168319113)) (lf 12953559225) (lf 105180088500219139439820828) (lf 13577312605488510992432))) (node (node (node (lf 99516339626131) (lf 3260687) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 116561655005256) (lf 62126769446957) (lf 62126769446957)) (lf 128107668906181) (lf 6913024035)) (node (node (lf 2214846491) (lf 3277117) (lf 2214846491) (lf 2214846491)) (lf 106115288719529) (lf 14966989007) (lf 15638257833)) (node (node (lf 99517413531813) (lf 3424613) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 14967038151) (lf 9298240007368016167084)) (node (node (lf 58827831894059) (lf 100066832859176) (lf 58827831894059) (lf 58827831894059)) (lf 1630403) (lf 9298167940976408625308) (lf 15638143161)))) (node (node (node (node (lf 13020446866) (lf 1720444884026638398) (lf 13020446866) (lf 13020446866)) (node (lf 7315267629) (lf 119858847760436) (lf 7315267629) (lf 7315267629)) (lf 1026932878649893058) (lf 123710025195679)) (node (node (lf 50029725442067) (lf 3211553) (lf 50029725442067) (lf 50029725442067)) (node (lf 31339638579237) (lf 123159664394326) (lf 31339638579237) (lf 31339638579237)) (lf 120410282221763) (lf 129757741613220)) (node (node (lf 8191210140627843104918) (lf 3424585) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 123709085573321) (lf 109411845445267746617638954)) (node (node (lf 96218610196643) (lf 3457393) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 1558297154291458122) (lf 69826438291503))) (node (node (node (lf 647215) (lf 1843393) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 126456051843126) (lf 3288719403) (lf 3288719403)) (lf 127007083520195) (lf 9371950412022486253726)) (node (node (lf 837756402579759250) (lf 3522857) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366241058964) (lf 128657893703776) (lf 103366241058964) (lf 103366241058964)) (lf 7315529805) (lf 131407277777095)) (node (node (lf 6644080675) (lf 3490133) (lf 6644080675) (lf 6644080675)) (lf 35738221977645) (lf 1794195) (lf 59930565189709)) (node (node (lf 26940786663461) (lf 3441021) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588483047582) (lf 51133398294605) (lf 8855513644349823500462))) (node (node (node (lf 1220755) (lf 3178761) (lf 1220755) (lf 1220755)) (node (lf 12819226795) (lf 139650460008506) (lf 12819226795) (lf 12819226795)) (lf 44535120437257) (lf 15101321425)) (node (node (lf 10805813403) (lf 3522869) (lf 10805813403) (lf 10805813403)) (node (lf 104465954168998) (lf 138554572243056) (lf 104465954168998) (lf 104465954168998)) (lf 5436465227) (lf 62129454227529)) (node (node (lf 29140078370853) (lf 3375457) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 990910679573102740) (lf 132507057873069)) (node (node (lf 8560081976655523119240) (lf 1638472) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 123709890977949) (lf 16175194349))) (node (node (node (lf 116558702747794) (lf 3522835) (lf 116558702747794) (lf 116558702747794)) (node (lf 132504104607913) (lf 125357748158536) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 2080595991) (lf 3375425) (lf 2080595991) (lf 2080595991)) (lf 12953526453) (lf 16040714443) (lf 15638241481)) (node (node (lf 810742502202319010) (lf 3359079) (lf 810742502202319010) (lf 810742502202319010)) (lf 69823350956091) (lf 999917878962077846) (lf 1957999)) (node (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 55530236715075) (lf 69825498701915) (lf 208915598770268)))) (node (node (node (node (lf 1376393) (lf 17114587327) (lf 1376393) (lf 1376393)) (node (lf 90673421238059478307651620) (lf 128654940913716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1630279) (lf 122610245099727)) (node (node (lf 10404224882845128286226) (lf 3195173) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782372) (lf 131955757547606) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314768067) (lf 57731273482311)) (node (node (lf 1297071879269629980) (lf 3162443) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 103366643761306) (lf 1080978823360118984) (lf 131407546245291)) (node (node (lf 127005338443943) (lf 3391859) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372703) (lf 14832853195) (lf 132507192090799))) (node (node (node (lf 1695919) (lf 3195139) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 139650191573046) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 53332690018385)) (node (node (lf 1286173) (lf 3260715) (lf 1286173) (lf 1286173)) (node (lf 31339772698647) (lf 126459138850916) (lf 31339772698647) (lf 31339772698647)) (lf 14027432139) (lf 130857454854342)) (node (node (lf 3422904355) (lf 3473751) (lf 3422904355) (lf 3422904355)) (lf 68723839311901) (lf 51132995510293) (lf 68727060930661)) (node (node (lf 57728185999397) (lf 3359103) (lf 57728185999397) (lf 57728185999397)) (lf 35738356260897) (lf 68725718605853) (lf 62129856946281))) (node (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 119859653066816) (lf 16040583343) (lf 16040583343)) (lf 119310502125765) (lf 15101206689)) (node (node (lf 10805813397) (lf 3473719) (lf 10805813397) (lf 10805813397)) (lf 1515577) (lf 5302214727) (lf 132506789404901)) (node (node (lf 10773132750418941878306) (lf 3490145) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100905971885) (lf 12617996333166656798742) (lf 139104127639757)) (node (node (lf 1400875) (lf 1835104) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 123709890928845) (lf 16175194321))) (node (node (node (lf 47832447049751) (lf 3277077) (lf 47832447049751) (lf 47832447049751)) (node (lf 1080969475564863656) (lf 138551887888456) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 8560262142083443769480) (lf 13134568226422340206660)) (node (node (lf 6375596055) (lf 3547567) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 8781650092566125297862) (lf 16175145129)) (node (node (lf 1368103) (lf 3506535) (lf 1368103) (lf 1368103)) (lf 69823350956079) (lf 53332287348809) (lf 62129856929839)) (node (node (lf 129204361715875) (lf 125355600674856) (lf 129204361715875) (lf 129204361715875)) (lf 55530505183301) (lf 53332690001951) (lf 1711436585126035516)))) (node (node (node (node (lf 630829) (lf 2089185) (lf 630829) (lf 630829)) (node (lf 15906218155) (lf 102266795671606) (lf 15906218155) (lf 15906218155)) (lf 56630151028807) (lf 140202699612319)) (node (node (lf 120407194837147) (lf 3162407) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 125358956118106) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173398212802) (lf 61029808365607)) (node (node (lf 105563922088092) (lf 3342667) (lf 105563922088092) (lf 105563922088092)) (lf 35738222026797) (lf 1761493) (lf 1071986469458493610)) (node (node (lf 127005875298467) (lf 3539315) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866543) (lf 14967070875) (lf 131407411994831))) (node (node (node (lf 1812111379) (lf 3326211) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 117660227125306) (lf 7449468967) (lf 7449468967)) (lf 1035941177416278210) (lf 53332555735073)) (node (node (lf 6241361947) (lf 3211569) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835947558) (lf 139653278580836) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027432133) (lf 130857387475110)) (node (node (lf 11476967587) (lf 3391835) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 1531274456545656852) (lf 68727060930605)) (node (node (lf 89464347826477860678582280) (lf 3473791) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238511067168) (lf 68725987057741) (lf 62129856716849))) (node (node (node (lf 46732801187861) (lf 3326221) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688745) (lf 128655746220096) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614601) (lf 6778806339)) (node (node (lf 14832345237) (lf 3391803) (lf 14832345237) (lf 14832345237)) (lf 35737953542185) (lf 7449731143) (lf 16175145191)) (node (node (lf 125905424130211) (lf 3195235) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697948) (lf 1540282755446259734) (lf 132507057823917)) (node (node (lf 58826892337187) (lf 1966192) (lf 58826892337187) (lf 58826892337187)) (lf 13356277955) (lf 9298167940976811344076) (lf 24831082546))) (node (node (node (lf 118209782145171) (lf 3277079) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187603) (lf 123159530176596) (lf 3557187603) (lf 3557187603)) (lf 58829040083011) (lf 13134568226422339960868)) (node (node (lf 12819112095) (lf 3227973) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 53331750395977) (lf 61030211084363)) (node (node (lf 56628003282983) (lf 3457387) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705591) (lf 14564384969) (lf 69826572574799)) (node (node (lf 1053937981860438178) (lf 138549740404776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11953940561512800755778) (lf 69825364451407) (lf 16980353213))))) (node (node (node (node (node (lf 1335443) (lf 210015244632126) (lf 1335443) (lf 1335443)) (node (lf 7315234859) (lf 109963242962996) (lf 7315234859) (lf 7315234859)) (lf 125908377215173) (lf 105785658228184424664121374)) (node (node (lf 1269787) (lf 3277083) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 138552693194836) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 129757943210180)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 12396716465226540220488) (lf 61030076801067)) (node (node (lf 10846928735012546469922) (lf 3375473) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 96111964126363120197550110) (lf 1794139) (lf 69826438324303))) (node (node (node (lf 13691617436) (lf 16980517057) (lf 13691617436) (lf 13691617436)) (node (lf 15906218149) (lf 119858981978166) (lf 15906218149) (lf 15906218149)) (lf 12027664488512367419458) (lf 9371954918371161194654)) (node (node (lf 120407194820755) (lf 3408169) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524836) (lf 139652607492186) (lf 103366442524836) (lf 103366442524836)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 2617548835) (lf 3391829) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 1761475) (lf 68727060930667)) (node (node (lf 1035927981531660455) (lf 3375485) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9371810785588751548590) (lf 53332555817037) (lf 140203773452463))) (node (node (node (lf 10109040946669330530323) (lf 3514795) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (lf 48933166964805) (lf 12986944728738332016672)) (node (node (lf 6241361941) (lf 3424565) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091751) (lf 131957099724906) (lf 105015777091751) (lf 105015777091751)) (lf 15906611405) (lf 62129454243913)) (node (node (lf 55528088969251) (lf 3211615) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 14832803989) (lf 132507057873125)) (node (node (lf 128105521160357) (lf 1490998) (lf 128105521160357) (lf 128105521160357)) (lf 12953559217) (lf 105181121531399715726917660) (lf 13577312605488510795824))) (node (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446953) (lf 117661166649416) (lf 62126769446953) (lf 62126769446953)) (lf 119310502109321) (lf 7181459523)) (node (node (lf 2214846487) (lf 3162431) (lf 2214846487) (lf 2214846487)) (lf 12953526455) (lf 16040730831) (lf 128108608430249)) (node (node (lf 125905692598437) (lf 3457381) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244535) (lf 14967038103) (lf 8855504637150434525356)) (node (node (lf 58827831861283) (lf 102265856147496) (lf 58827831861283) (lf 58827831861283)) (lf 1663171) (lf 1826911) (lf 15571026104)))) (node (node (node (node (lf 1122313) (lf 1720444884026638398) (lf 1122313) (lf 1122313)) (node (lf 4094009381) (lf 123157382692916) (lf 4094009381) (lf 4094009381)) (lf 1026937276696404162) (lf 123710025162959)) (node (node (lf 50031738724379) (lf 3277089) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834789) (lf 125358687682646) (lf 33538661834789) (lf 33538661834789)) (lf 129206375243971) (lf 1062977070777794724)) (node (node (lf 1318945) (lf 3457353) (lf 1318945) (lf 1318945)) (lf 104466222637226) (lf 123709085556937) (lf 13355929156955920744490)) (node (node (lf 100616656707747) (lf 3482023) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405471) (lf 1558297154291458074) (lf 110620845065368920025317422))) (node (node (node (lf 148439304618014) (lf 1144052859925168320) (lf 148439304618014) (lf 148439304618014)) (node (lf 3288719399) (lf 128655075131446) (lf 3288719399) (lf 3288719399)) (lf 118211393167559) (lf 1843297)) (node (node (lf 981871590655615122) (lf 3162411) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 131956428636256) (lf 1499191) (lf 1499191)) (lf 6241755205) (lf 131407277777063)) (node (node (lf 2886000675) (lf 3359063) (lf 2886000675) (lf 2886000675)) (lf 35738221977629) (lf 981902380739608722) (lf 59930565189677)) (node (node (lf 31338833174565) (lf 3473789) (lf 31338833174565) (lf 31338833174565)) (lf 9371806279240076607646) (lf 68725718605909) (lf 9372026984762365821102))) (node (node (node (lf 10403111059) (lf 3211529) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 109964048269376) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877828) (lf 15101321377)) (node (node (lf 10537361557) (lf 3359031) (lf 10537361557) (lf 10537361557)) (node (lf 104465954168982) (lf 139654083887216) (lf 104465954168982) (lf 104465954168982)) (lf 5436465223) (lf 62129454227497)) (node (node (lf 55528357437477) (lf 3408225) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 1761367) (lf 139104127639781)) (node (node (lf 8560118005452542083208) (lf 1736788) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 139103053766869) (lf 132507192107217))) (node (node (node (lf 116560313360530) (lf 3178773) (lf 116560313360530) (lf 116560313360530)) (node (lf 864788446912544936) (lf 126457259802696) (lf 864788446912544936) (lf 864788446912544936)) (lf 7969930299079227113608) (lf 59930162520133)) (node (node (lf 4228112411) (lf 3408193) (lf 4228112411) (lf 4228112411)) (lf 12416622761) (lf 14966972615) (lf 15638241449)) (node (node (lf 1026915284316102818) (lf 3408231) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356211759) (lf 1777753) (lf 62129856929895)) (node (node (lf 129204227498147) (lf 117659019165736) (lf 129204227498147) (lf 129204227498147)) (lf 46734412128323) (lf 53332690034719) (lf 208915598770236)))) (node (node (node (node (lf 1638537) (lf 140203706269886) (lf 1638537) (lf 1638537)) (node (lf 11879686315) (lf 131953475846196) (lf 11879686315) (lf 11879686315)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 10404368998033204142098) (lf 3227941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782356) (lf 138552827412566) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 981897982156300482) (lf 61029942616135)) (node (node (lf 1297089471455674396) (lf 3195211) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 104466155389082) (lf 1080987069898670284) (lf 130307900137643)) (node (node (lf 127005875314855) (lf 3424627) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 14832853147) (lf 132507192058063))) (node (node (node (lf 13825851550) (lf 3219847) (lf 13825851550) (lf 13825851550)) (node (lf 4228243499) (lf 105565599039546) (lf 4228243499) (lf 4228243499)) (lf 127008023044291) (lf 53332690018337)) (node (node (lf 2214830107) (lf 3309867) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680295) (lf 128658162139236) (lf 34638307680295) (lf 34638307680295)) (lf 13758980293) (lf 130857454854310)) (node (node (lf 6644129827) (lf 3490135) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 1531274456747122756) (lf 62129722662989)) (node (node (lf 89462576903014139050622984) (lf 3383707) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806208975238779568176) (lf 53332555767885) (lf 62129856946257))) (node (node (node (lf 29139004465171) (lf 3244301) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 123158187999296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 3506487) (lf 12684894365) (lf 12684894365)) (lf 35737953558581) (lf 6375989323) (lf 15638257893)) (node (node (lf 10773348923201055662114) (lf 3514795) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100905971869) (lf 1540282755513507862) (lf 139104127639725)) (node (node (lf 32438747504683) (lf 1867876) (lf 32438747504683) (lf 32438747504683)) (lf 6644359235) (lf 123709890928797) (lf 16175177961))) (node (node (node (lf 1252030385236402194) (lf 3326229) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 3691421747) (lf 139651399532616) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443753096) (lf 13134568226422340206628)) (node (node (lf 6375858207) (lf 3391811) (lf 6375858207) (lf 6375858207)) (lf 34638710399019) (lf 1712209) (lf 15638012073)) (node (node (lf 30239321546787) (lf 3359083) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956063) (lf 53332287332425) (lf 69826572574823)) (node (node (lf 129205167055019) (lf 126455112319016) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 69825498701903) (lf 1711436585126035516)))) (node (node (node (node (lf 147339658756124) (lf 2089153) (lf 147339658756124) (lf 147339658756124)) (node (lf 11879686309) (lf 105565330604086) (lf 11879686309) (lf 11879686309)) (lf 56630687899719) (lf 140202699579599)) (node (node (lf 102814874558611) (lf 3211559) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447589) (lf 126458467762266) (lf 103916265447589) (lf 103916265447589)) (lf 1679437) (lf 56631493189671)) (node (node (lf 123156108132508) (lf 3178833) (lf 123156108132508) (lf 123156108132508)) (lf 35738222026781) (lf 1794261) (lf 129758144315562)) (node (node (lf 127005875364007) (lf 3252619) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 14698504347) (lf 131407411994799))) (node (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (node (lf 7449600047) (lf 119859250413626) (lf 7449600047) (lf 7449600047)) (lf 1035945575462789314) (lf 53332287299617)) (node (node (lf 2214830101) (lf 3227955) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947542) (lf 128658296356966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832771277) (lf 1908841)) (node (node (lf 11476983971) (lf 3440987) (lf 11476983971) (lf 11476983971)) (lf 95509714816837451367415836) (lf 12544200349672429617172) (lf 68726792429645)) (node (node (lf 89464347826477860678565896) (lf 3506559) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208974138999439392) (lf 68725987057693) (lf 62129722695761))) (node (node (node (lf 1243022086335799314) (lf 3162383) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 62126769446959) (lf 131954281152576) (lf 62126769446959) (lf 62126769446959)) (lf 119310502125705) (lf 6778806307)) (node (node (lf 14832607389) (lf 3440955) (lf 14832607389) (lf 14832607389)) (lf 106115288719541) (lf 7449862223) (lf 132506789404873)) (node (node (lf 99517413499043) (lf 3228003) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401632412) (lf 14564384967) (lf 139104127590605)) (node (node (lf 58827831877675) (lf 2064508) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 8265136760400524181660) (lf 1908953))) (node (node (node (lf 118209782210711) (lf 3326231) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 125358553464916) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 130307766132933)) (node (node (lf 14966595743) (lf 3342661) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 62127843418185) (lf 61030211084331)) (node (node (lf 56628540153895) (lf 3309933) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705583) (lf 15101272277) (lf 69826572574767)) (node (node (lf 1053944579064430763) (lf 139649252048936) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907571876035) (lf 69825364451359) (lf 139104060407996))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154c3518cb392e624d262ec57518b932c662a8804995f064435b4cad8eda1c62655c76d100d32a636b86b6935326a43f64ca786621fc2652c9bd0f92328e4c7898c9943107c64fc503089d24b60b486db0d15232e49688cb052d32761b68806992b1c9464a4c9b8eee107c64ccbd51009325e003800b0a5d325632d867699271f6c15e4c91857e2cac15e486390c600ba5cecb9d0c8525564ab8954991f1c9c3f64b3396661c2a646c7350ce9322e18c87f099130c9c3f84c87925e2532642cc550d51320e5a689a699031fc40a88c7f9366233414a4c7d8f8626d64da8c7b936e261a63ccbe10fe131de5f0880498eb190c3f88c7396fe253a638c7e705ce20ba637c76f18db19843514c6b84ee0a52634c1511691319e0d687c498cb10cc371857d08e9318e2be87e698c305fc3524c5f8aee31762818640908305fc3ee86a51082265262dc37317b2316615e8c579376234e4d088d298ab26ec629c9a112e131460a8829516ca2d2a627c9bf108e14da626c93712ae235a625c93113562652624c41f07ee2c762a98b1d0a6d2f465e88538988f099c3e24c4587ee14da621c7711009310629680ac987f10542384c3d85d20b4261dc19d0d792dde0ce86b891e70db45bb4849909223ca61cc7810d4530de2f988048feb16e429c8bb10fe930d63fa884390862592619c2e3054d30c628187c2985f140c3e54c2d883e1a9a615c7810d4930a61b382be984f1cac3f74c2582fe1a9a58cc65b0e5a0fe433a4835934a20d241bc83707e22c62580cb01005d308e1078209077d2bbe20f85030f86261c4db8aee984309dc15f4c1f8e221c2c2538484983b04441b883bc98370c6c1dc485390a6007a60cc3f70ce9305e13e883295f72dc433a483390662bea60ac41f0aa5304e4d888470a7126161fb867512ce14da3c7c02f0f1e219c4a4898483cf077c0f3858f0b1a023c0498c11890611fc57a4c0f86da202a48ac9a312290d761ef84b708210d6e1ae802106b5212e3f889a7109626d45744c0d898212f43434c0b8f3230260cd86b685cb0b941664c078986102a602c6b90f320682601c57d0b062a32600c4c308212fe65fc8c0113d61b3c5364c018da61b344fa4bff951e1b045484bfd94ee1b4455e4bf997f22ae25fdca990af22a225fcca730da227ea587c5d3161d264e42589930fb92fde21886b497eb1e9401b4bf3844e009a487c98f121d2fc6391868697df105435e4bed82ea0af25f5c37d17452fa6112802697cf0dcc4034be582ea0b425f1c7ed17c32d8c4d34bdf8eee2e5a5eec7230f8d2f6e2f98bd986e620225ebc5f317462f565ad855297a726844994bd1963a154a497c9b7125d2f3e5a68960979b00bc1c388e990ca260c4744bcb8a1613225e4c41f0d45238e26888e2978f0d041534869929620fe017883f10d12f1619382fe978725b44db8908924f249c4d5894e97831e2c4024bbf85c61f9a5dec75b004d22b642488ac915326844544bbb96c625825dccbb30fe12ede5b88b4a976b101c3434bb39086231a5d8c84312512ebe3bb8bad8cb21a8a5d5c6590d4d2ea61c582ce974f065c35b4ba587360c425d1c5f310112e8621986b4973f20145cecb6312992e6e1288036962f2c5c4da4b99918a23ba471c4d310090cf6471833c918b26ac4624b9796c6201a4b1c9ab12c52e563c086aa919f233c4db88ec9103268c4404b938dee2da25c8c10b07592e3e40484df100d2e36017809710c2220e4d288829717154c26e880497130d2c1884b878812009a5c2c2e3059d22ae19087f0908b21144554b838fba230c4db899297031d840134b7f935626a25becb6311852dee2bc87e696f32bc44614841908225ba5bbc5ed10112dd616f82ce919b21244664b7385c20b42423c84712592dc629d896792ce263c4954b6f925a232e4ab88ca96db242c5b5c9ab124d2da617787e696cf19e45b2cb2111912d8e4db89b496c316a43f848a1933e22825afc2fd11b7212c46d4911908e24425aec4250aa6137c3514b5b926626844dd4905933e24125acc4250aa52d5e17182d096ab10cc37186b896a7221c45ac98311692d4613c832705292d3e4618b4d936e25b25a5c3f70cf12d2632c867686a30d440134b47845a07a25a2c3d1094612141fe8915134623e25a1c68b0d1213143ae802696831a2c34484c508152cfe2788b30967b1e9c2788036967707e43904b398cb61c943854b3783221b9435c4b358cb61cac3844b33934e25de4db89769663095401b4b2f8ede2aaa596c39f073a00da595c07500e62c9a594c8d512e7263c4b94b2783060614570cae100092c9602a85389647048c0864b21908a259a58fc17f05792c7658b892e9637187430d8036963320d40024b179096249258ac68d0d0e1bbc0b64af3800a054c5794b138a5a2c46295800c961f17440134b0d869e2bb2585c34f069a009a584c71b0e4208a4583c4bb004d2c160518aec96071e8c3d080369603218457fc01f106e215257ec76f0d492bee418800495f3125438f4af780b6017457ac00515e7007c41889a310a52bc64db88ce95df25b43514aed8eae1d540134aeb86820c42574c37d100d2b9e39a8ae586621fba571c3f714d52b860178835134a218256fc861005d210e42189ac95bb0f7c38c4adb8a4e2b66294800c95af064435c4ad582b60aaa569c0cf004d) (q (ReplayFast.packedGroup 6 0x13ac390895b03f536ce4ee89d91a0a27326d8c9c91b5f364c4e34dad89ca14626d5c9dd199a270a6d4c4ef088130ae3308c2a9b4f2ab42d48aa09b2f34746cb4da586da0df450f4d1d9012364c68e4d9d9b3a368e565872b157936866c98a31188628ba6cfc76f0e1136765658d951579366e6708d998e5619d26cbca3717b228726cac65b0ce9337e66f8ac70e562ae26c9c37d1011309655e89ff158a28d432c8c249b2313cc3d88627806218aa311c6270066188a6c4c10901052cbe5978aac9b0f270c16d89c699bf1c9c39a8ab698932aa42d48a9c928325043f687ef064e283c2d48a0c975f09c411182170e35266e003899a936f32243f689ab8e6a28424d2c3270e6a267c4d1cbb30fdd268638c895b0ed5255e09e8956933f05445a8499d8d8227da4cdc06713330aac154822502dd25064a087ec932f160437187e6931f09e416e81510529260e1b382db076d257e2c0895d8dda1f9a4adc719043a1c824abc21902d9252613f836705b605fc15e88cf919e0eda4a0ca410b5228fa49ec14f169124ee13b8d88926f1b1466f47f58ae21fd248dc5731891245e3608bae91d7090c6c3401f91d6007a002c8eb0009226e475889a90ff23ac43f487791d621da017c949005d21664c18858907b260c41e483b930620ea47bc9831235219e4cf886690cb267c4324839933e20e244bc99f112d21ee4cf887a90e7267c4394851933e2142335c9a50cd523d64d28916916326944584895934a2252438c9a510e121ae4d1886a91cf268c47348af934622ba44ec9a3113922264d08888808f268402343db93560f6a470c9ab127923764d588dc918326dc49d413991ea04e242ec8f510b922fe47a88e08197255c06548bb92ae250245cc957126d09064c78240842b263c10a47dd933a1f72448c99b0fb922264cb87dc90db26643ee466b92ba19aa435c95b0cd5219e4af866a87b723dc1ed428991820a22432c8bf0511090645d8240842b22e410a4139912204e2065c8890195011e435804690bb21b4023402f90ce00ba42cc865005d007e42e801e90af215c00f483d90b2007a002c83d000920ee41d8004907320e40024cbd8d8232f26c7c65b19d10e263bb838898a31b446284cdb8cb2336a4c2c6c3130932e63638cb8972b19845ca4d298d8234a21d4c6d9075131a63628c689b1b1bb46314d4f8432353a69dc2ed178d2d1e1758d3a8407080c5a34cdd896e33726c5c6ef0fcd20c632c86630cca00140ab88311346224a6c4c7db0502055433b4d87842e09ca6c2c0df0bca360e01283629b0310e435e4d7f936a201a6bec4930e3135ee22287c29acf124c3ce87189a67124c27a497d931e25f24bccd330019231e4d088c690c317ec53d4855935625e2399cd690f0e00bc43089a510aa359c3998731003d1a3e202868e9af31d4438c84b70d0d35de06983109aeb10dc2c24d73820a0c423a6c74b0e9a009a6b8c1f1061d217e42f802e9adf122c38c4d6d843a07f2636c41f18d935ae25b868c9ad316fc19c87f09acf1fbc3f68339066e16f400f4d65847e08f415e4d63870a35862fc88089abf031c14b4d5d827a0c3a42dc01f1292216a6adc5fb0aa50296052800c9ab31c9c3f74d578b5229ea63ec50318fa30da4c6c98d131e254a6aacb7f126134be69787c29aa72f846474835906a001247ec99f11f923ee4d288fa9267268449985569aa31c945414d4f827a05c26a6c13f061d352e3b684150d6935264da87c49a8f16a43f64d4584320c3a56bcad715b523a60c186650d490e263bc877b005e23a41c44d438f0220126a0c1f9061d34fe1ff86869a7b1c9c5414d3b82d22f1a69cc13b02e1072612c8175039134de07c80cd023d31ee3e1896d98f625b269ac109006d34ce04f83109a631f14697c7ef1a5b2dfc4c44d2b880a1a1a5dec317061e034458447658e9e1c6a3aec75d17791d8e3b180250ec924064d189009a5319643bb86a49a4f0aac0248d009a4b065c1664d238d9e311a690c27f06fa0bfa68fcae9100e34761b68a1e9a3706741694d19804600843b343a988621ae21d3c3a900620e9a68bc9ad12a216fc3f880c10c8534561c286031011344e63e8ae899771f6c65d88069a231aa44b8c971134226ec4034d0f8876138c27887d89a1b093c0fe4d0b8bb6176401341c7838e071423b4d09804600941ac4d0782160eaa682c5030ede1b1c39387c29a0715c429b4d0185560a9c06d806c99ff291c1908a5c930b19644c24cfd85b633ee13f8cf986ce0af267bc8d1132b26ac4ca87dc888f111c222864099eb05743444cd582fe33543514cf387ee2732678c6210c3e00da622c577188933be068802699db0e8401b4ceb84f209dc50e4ce987ee339e3ee867516422662672c57913a1337e0a88cdf18d1338e2d083e70931338632c865b157d217e4d1885e99bf2d9414a4cdd87be126266dc6a3179e19d2625c7dd1896154a66cc02f00ee21944c1887c99af09e414a49678a6e259c33c4cd596520af2669c6c107ee113c668cb6d0a6d333e39587ec999b099c3e54ccb8d8219d2664c2a30d15331e39a83f7198b1fb4661cbb10a6d24a64d089289983210c33b49659342259265dccbb137932fe17987e6997b1cd45d78c830fd924364d0890c91b323d446c4cbb92e61a8a65cc6590e6a30624d4c9ab135132de0a88298996b) (ReplayFast.packedGroup 6 0x3c3e2598afe9e1b2b7c785c8b103d53c263a7868c9e0f075438d4f0586521fbc10382fc9e070e041bf8ade9c5b1d0449e4ddb84fe38b217dc9ad134e23042c7858d01260bec26c8ddb111111ee23d858c9aaf16e46ab4b5f91ba2d7a780cc891dff16a44e94de19d62190c42f80bf1bc13bf62d485ed19123bee5f088089df303b402080969def03dc2f88ade9deb03bc7714b5f807a0c0c4ca82371dd5250e13c832719121fbc2598b5f0b8a02f406382ff052e231c46f45c58b8a20f44a147899d0609e41938c890fde16f45af8789101226ec4dc88c711ba0a5c17f803d1c291e263c48e8384f20c9c7414ef39dca025c07685569d0735a44d689a7118e236c74147898bee17e413c832719121fbc2de8b5f15fe216c56f897f0f12201c4dd89b9118e237477182fe8f1309e4193878904721dfc17e874311be231c4cf4b5f84f22d7a70ace1500c13bc64d889550c8513f62de84fc9ddf00ec2ab4eed95fe37cc56f470790b21c1c43a800100c1219e0a6829a8e6713e43234731864e231c66b8145133e09e414b8e9506fe0e046448d690fde16f4771883d10ae214c43a88af10be018400188891dd60c0c45f89c1100a2f04399886688fb0dfc1c08279064e17dc401886315be20e457f8e8108fa1cc433387089be717dc75888e30b7a37cc3234eeb8e0607aa383c85915be21d47408061007a222438383029dd3335c74a8ee7828a2bd2772c0410aad3b8e13c8e95052e20f401e8887012d3b8607486429dbf09e44d689a7118e222446d82ff05fa04dc38381eb0032053404b8edd80b60a6a76dc279064e3b645c789bb1372231c5bf88dd1d0e3a5464482ff0b823b5444088529db309e4193885910be221c76c8c890fde17042e1885316bf3a541038b5f11853b6613c89ad134e231c46d8ed505fd3b5e02e85389dab09e4743829700b6025a769c05b0a713b464b9886c971718045c54ecf8c022f545e04eb18bee3ac21f7c85f07de2b7a766ca170eee284a765ca150ee2285a1f7c85307de20d2764c8f515bd3b1e32f865d10693b162f985569d871e045564ec1816e217c44581169d7f2abc3b88aac9d7b389421b8b409d7704fc0fd4dfd870237f275cca6306ce28d2465c8cb0a713ade4c989610ced3ad624987209d6708cc11e81b887df0fbc29b4dfb9bf6010417f4dfb857e35946fd80789d63238c3204eaf93b63ab63b889dc9d57196c4c94ea9876e099c4ee467d87ee19f2753c77714b52d4e04b8b5303d53a9674b88089d47296473286e90eee297a750cab90ee22ada74fca5d0ee2297a74ec65b15253a6e17389c69d3305d46154e9786da272a74ac323029a335a749cdf30c853a463e287c304ba372245ac885110e22d40f588391d1f199c4444e8d994624aa745c31b1d1304441dc4e8784f20c94742c05d052d3a0e14b80b905fd1c4638584a70e213a0644188b103d60c0c01e80969cff1b543444e7d8e6e14043e14e7b822a191273cc1510cf938c64e08849137223744dd88c704f20db418d8e309cef147c4e74e7584722e32717c03d1c5d39ce331866515c139c63c886b49cdf1dc45744e6d92520fa429d4e6b8b7616dc57f4e6987a60ff2733cc5f13b9399652c86d714b5398e2bb89cc9cc317b44e94e5f8a061dc43e14e5d8de62b3a72dc667132939660be817915c1169e2d384fd89fa190272bc68b0d0e089c0b64e5584ce0eda480c90111f1394e0bf8c2a9ca32b1c2818a709c9f121c726c91510a5392e36b86e91c6a140c5604e0d8ae226ec4df892917a638344444e49924e14da723c9550c8139163bb8b9f18bd390e1f48e4182861a2a43ec83b10f938fe6438c5c9c7b38f453e857314d538f62b8857514c938ee5ad88049c7321244e04e3784ce0b741db4e358dae1bb45374e3385b22c7a718c29705fe0ee405b803d01ca38be04b806110e62212716c37d057d38ae3308781132a38a64dc88049c4f13c421d4e258dae1ad2711c6e90d1138861c0837f1601387e13f8df49c3b0b9c4e54215829e0c7413081df0429386e40489e09c33024c57a4e17906a21e403b4e1590e6215a709c061106621ba708c3a3006d383e32c865b148a1e6c5234e0d92aa154c6ff86409bf337e44e7494984ce2522705c3fd000a23fa6ffc3d7099e14e429b805b088a12a46ff4e09906621bc02f4e0784f22652702c8c112ee079c3854e038aa6155c70080ed132a025413d88391109085639782149c03196432f8dee9bff0ff447c8901106619942144dfd86fe33626fdc87b10c537e64e8857113a937de6c98df5932a26e26f6c65f0cba196429b853907ee016c6f64df3822a37c641e888e9bdf13546f6c4291bd700144834de98b6e379e1fc85369bcb19644ca4de394fa29ec2f48a789bb719746ed4de1911604526efc5a50c82190c4718859111e045405b80bf0b1e14e4494893e9bbb0db44c78b7d1011376e32f8ae09bb32b7c438805e9baf23d4243498f8636263a6eacdd51bae2a6c2fd8a8c9baf17b42f98a8a9bab2acc54c85e9154d374e13f82bc9ba3139427784749b9f0d9c19083b69b9b27a43678a5e9b9707e45de4dc98a0213ec580446188c211943ec4dc780d20d4c1544dc59b6227826e1ca2f0e5628aa6e0cab30b522a9a6dfc4090d1936f61278253028136ee0cd86bc9b7307e43a6871a9b6f1d3438c4db5806a))) (q (q (ReplayFast.packedGroup 6 0x3dc44168823159a29841b6831b05ba1eea652c36d1ea1325656f8f03194921a63678c948c0b21a43024f738cb63d9c64a4f719ede27744e58f5385ba3d4a7b7c82d003132560a88c9496df2dbc29d4f6d900a310c3bb8abe9ed72eec62147bb8f763d427b4c2f7100d3d9e590886c9ecb328c3e14f6386fe1dfc4034b818ebe2e027b0c3f3089d3d7e3b88806909b217c42680129ebb19844ca4f5b8a0a3d6600f89229eaf0fe439b8e789eab1c9433a4f5386da3d4471c88088f7723c447788ed118e23745b18e9519ae0bfc3dd82fc9ea30c6c72a4f4f8a3a294a7a0c57518293cd636e87e6994b1dfc12e8ca49e673c0478988530b7a1cec3f64f138b7e0cac3f84f0b84c61f2a780c3291dfb1cf43f74c679a521cd46338b48803300644e24ca5994a201a77ac17f1ba53bb639c87c49dd719940bc86a49dbf1b645da4edd9de2322200cc01913c13a6e20f844e9d2f214442b4e8387b2384a73dcf35089d39a632080eb0c91105e20b85529c63044c06386429c5f19645624137826e3baa6f9c8c7052d37860a88edd1d8d377e42d88b7064e09e471748b5864e230c4668b631366201464487ef0efa17042e18f40803300644ea47bb971e201c0a280f104721e2656f87711e151cc65bf88d08033270c45a832704f21e2400c8efd139e16e464489a711b62d8c17f8809171e201c0788279134e236c17e8239005e216445b88871dbd11f6344868d0dda102a0edcbb3191100661b689cb06fa20ac00c8e9b111a273c2f689dd04f20c9c64489ad118e269c46d89af12fa328c49488030bee0dfc1c08f0310c6220c39887bb00b6017404b830308fa1cf413181db0f8e20e431a888907a614da23ec2791912269c46d8327070201742fb8f03110617b402d8097060626b44d7897d08fa375e09b88888f770a6c0da81b302a214e42b786350aee1f24718473184f20c9c2f68b51052e3a54743814500b611f20d8cbb3052d00661be83271d3606c400c85a9134e2d8c4028279135a26c44aa88c111b60db41bf83810e62377c2b785770b560bec444858d1cf63a0c1ec8705003a375c7814731900a231c1b6837f070209e45428c430efa3cca00cc1b1136225544d38b63100a236c4d688c711520db41bf837d07020c9c13c8731003200740a68867111a37844e7805b0aee37cc781883f10c63c84441892310a2228432280970026141c181877704c61eec0ed818b037537ce3be89dc911b16e44e74731836226c44aa89a716c6201413c8327135a231c4948731139e223400d805d053605446f98e691e063ac42b78e829cd324a447d88891cd214f26f9c5770a7122364028279064e231c1b6837f07023a5c6f9856f1cf6054414d805b11123b1c4468f03022a134c3224df39be63b5679086429cf73a0c73d8e309d2f15dc27e8eec8e6316fc3984e838efa38c655c895d14e51cc62de85b91c421df454241b186da0dfc1c08327191235a43f785bd0b7216a4542873d0e6a3724710883d14fe1df44478805137626f44df8c530e62328c4aa8f130ade3d0c3f3895d0f921b5c53281b1150210743544e2f96a23bd476a4789916a0c9c13c85311e0238c42f685f91d2e3d3c7418789135a269c46388db052e38bc17f4f4f85ba272a7a6c51d0a3e3752718c5311d2e3bf471888089e033c047a5c5ed1e93147c4e94f47800200f443381ea9e8b098c39e87c49e871afc3f34f3f99461f1a780c8b50a3e3cfc4dc8b7f1e013cfe79f88050efa20241bf8381188622d428f83b1064e09e47a189ad134e26c446388db1182255477f89d31e673c0c45888f51e8a3ccc7904f458c8a1404444858d07b2121a7a1c2f5191235a44a085bd1e831cf47104f3f9056277279ecc891e7731cc3204f398b52322279ac92f12113cce00c8279017e02dc14d8ed5860605140f54e5b8dae1f9a45ac9c31cb622d44ef4ea58a061ddc3e14ddd8dc62e8245ac279104a208445a8ddd13960db418d82dd04ce0edc47888ef11da231c46e8b63052e335c74a82ff1012201c5c780b9028a03c42f6877f0ee23a0456f4ddd84f22a145518a5f1e6617b42d2836d063626e46ee88dd11c22ae417e81e70b1a075456384790e9e1c7a45ac5871d4a26ec4dc89c111ba212445a8f37139539ee56f88591cd6223c73d48b5918e09e45428a5f06da0c6c16e8e8b076e0a5c66b82ff05fa3a5412d803d028a22d476a4ea58b0e09e44ee8ea50bf2272c1b6831b05ba099c40383b70efe1dc447888ef118e237474a829719ae0bfc17e803d017205145a94e5b8a3e277c298882510423cd44dd89b91382231c4248e5b1e5a3cde1b68e37863638da72dc8dd04f2297c1b6831b05ba0ee41db829719ae0bfc17e8e950226096c01e814500c221bc45788331cb607aa79acf2d06da39844044f33954623cc52f4f3186da2022797c4e30a2d38c671889ca90cf09e419188669e5b20944e54f2b8e8e1a1a794c68d1e4f255c38f45ab8b563c9a6f8c6430c82039c08a85011be132de02a8cb69c630b747184f27811e163a792c4870b253c8e470859297df05d45f74e7b9b9239ea790c11510b2223a78fc4790e313c760cc82cc9e371ad45484f19819e012c0354f1791ba23ba192c27906493c5636c8ba09ceb09e414b82ff05fa016c0788e749abf1d3c3ff4325864a357a789c1151b92191a788ce6b15bd) (ReplayFast.packedGroup 6 0x31ba7c2c1510d9e099c57e88f1076d321e60a8c8718bd3e0e371843a9f031bdc3f34f7f87f20fc457a4f7d9326269a7bdc66119693dd62f98d969ea71d0419987f69e8f1d4c3a880269e4b1564786ccb30d4d3bce1f284e308813b8e211842515c13b6e1aa8357004d3a061128e809db30f742204e8181a20d8a6fec96f0d493786188821b062d377e13b86c10cb231a449b817f12c20cc45a68af10d4a0b041c4c2bd01e60e226ebc321129135ee11a812f03d132f61888315049a35b2652c1690d11326619882dd02a22bf2015c6cf0e6a099c4dc89bd16fe328c01587ca992b1b3c32d87710cea319e6918b9792c62622015c7350fde0ccc19a83210fda2d7c255802b099a133c26984d10b8a214c6918881131626245e988e10b260254020855c96bf1fbc3f68335066612ac7ad4afd92ca231c33b8af38fb60a524a1cc0f136a348a499c2e316ae0b340248399010523ee1cd830e917b128c1fd48b582d221ae3a98751054e0aac06d80268f77197c3c4c27b111119ae0a58af284d3197c13d899484631cd432c86c10eee09a4403880501ee08c433586a319b632f44b78c53095e258c5bf898b16921fbc3e180c9041e214c471885e8cd71ddc13488070462201436086590e6a1e244c5898912ca2dfc5a486750fda1fbc25780c9041e19aa3dac2e305991e263bb8269100a136c3c48807046203dc36086590e6a1f0c42f883f123e241c3da8675164226bc3f684ab0c6214123dac4db079e12a421385f30a0909a63bb86c10cb21cd44dd89b9137a25946298b7f19462d2433a8d2918ce1fb43f787c5041e049c257822f01922bfc42d88bd113209a457281548f131ddc36086590e6a1e2440289bb137a25946518d7b0ce91e263c487770d82196439a898b1312261c4b28b7f16c62d2433a87ed0fde201c10783f5019208c4335caff0cd51e263bb86c10cb21cd43e187c509fe111433a896116422d8c4d788070fda1fbc118866b0192082c57f42318eee1b0439a823b046234a44b687c48e0f187c3d288168dff0404040466b89b6162e07b8ade88f70afc11d82c0889b198457e44498bfa2f021bfc7910d6d0bee2fd8a8e80af015c4e141b38bf627ba0d7c77d0836326202bc7bb0032015c4ee81b3035d06d65cb89a6835f06d416e81ae837702f42e241b5836a0c9c13c81bb05f606d41bf88ed194a06ba1bfcc890b5e24ca0ddc02b005a17f476d41b5864e09e431781b503760bee4d689a7118e236c5b18b511d2a0bf417f8f63100e051407887888377162c4a141b58bfa2e3c5f0894283670db40d7c82d1395062e46f89bb0dfd015e193827900ae15bc2bf857b0b0627740c58809137626e45e98b7f11ba32243f78f0105fe1cec05e883d110e273c4e885af1de5062e4e789d10cd6273202bc32704f218bc4ee8057101226ec4dc8929118e314c5bf88dd19121fbc78082fd05fe1cec39a8727017a20f442d8aff10a6062c44388b7124206bc2d781b31bae07ac014877f046a222404b800300b621ac36486a9192a141422284490a7506ce015802d1e8e025a0d7cf53017a214c62982790c5e1ed42e286c90eee3bac0d9418b918e09e4193829716a2051405e883d10b621d445b81eb00523b8c2d78f7480af27740d78057134e2d8c402877d04f20c9c4d688c712ca0dfc1c08adf0316054436787351bc219da0c5c1af134e2d8c402877708f63d4c3da4057934e2d8c402877d0eee310c23d837f06fa0e047a983270f6a1cd44d689650d9e054433b865d1cf2231c13c829b134e230446d89af19462b7c02b887111ea0bec7ba84af1e49015e4b286cf02a219dc32e865f1cf2231c13c829b11522b7c43188fb1d8e228402b818b0e0e007413183fb0f9611340dd41af88f60b541bf8f53064e09e464487ef1e021cec39a8727035e16d47bd885b10a61df445b88051e861ed44dd89b918a6237477581eb060606ce04988330cc622220d7c3270fde1cd4393873b1e02322423d837f070206d42e18f7d116a20f442d8887116e1df440289bd194626e446e89bb18a60b547a982791e861ed477581eb0606025c02d829b035e06cc35484cf0f9106d67a982d504f218bc2e280c7017a3d0c3da8777100a26ec4dc88c718a6237414d8eeb060606d478647b585aa1ed20dac1b3035e06d416a8f530efa20144dd89bd18a6328c3e484cf0d521ed63f3882d1cc911ee1bf8381064e09e43da89ad134e231c46d88c116c62d4414b8e95100a310c0a2877d15be22c40f58303017200f457f8e81106a16cc23d47b5864e1fbc393873b19123c041bf82790f6a388441e885b0efa21d445b8805137626e446388dd16a20a5c6ef814516be16bc03047b586fe0e0413c8325017a2324461884511b62d8c18188050efa1ee43da8f0d028a04bc0dc458b8bfe17f4193827919123c042c585b30b6a0bfc57f88bf15be27047b14933864e09e446d8b6305fe3d8c5c780f11db1219e39a87c28dff0bf437f88068cd719ac4dd89b917a62dfc2a9841b10cd19ae45a837d100a310c3bb877d0cd6219c02d89ad1bfa24ca433cc891e023df2335cf03064e09e4433829b028a05447be8c89135a24a4444853d07a619aa7bec5c30b8238827bdc5b30b6a38827bcc9a7118216327bbc8bf13653dd6049808f00c11eee3dd89c29ee3211c4484f518cb622223ddc2790032)) (q (ReplayFast.packedGroup 6 0x44761cd82cc80d7001c0354f118ef63c4288dcd011a4e001c7f84e5f8da6397a7dec3271f7944661908f88a22f0c9c3f7511586e6413a850c6592141444e7f38f88a22304f40b748e586961ffa19fc8e5067d443e0fc871aa21b063c166510b87ca1102884c00702763402883c277058144161fb91038b724272093c65f024e19da206c54d0a421032880cc55101943fe63c8806a1fb16e43f650fb8fc60b3a87cc5f30b7226a42a950f7841a084c1df50f5909e004a879c6590d4943c60b981409d8b15c476250ef8e56196c61386770632050c15350ed827605ba875c73910a543a61b986590d8a05fc4b886a49aff1dc46bf8d22a1cf16a45f190e49a73074c69c81d0a1cb17b45ec50e387c610f2870cbd313762f6a11ec23d15bd437e2fd8c14a1bb107c2ac50db901203cc2ab49a9935224c286cc33521af170c3f850d58b820fcc29b503d84be40f2869c73d04ca1f12868c0711709433e1d6813f062d2e2e4978b63171543360b182aca1970fa434350c9937626e44948b7f0a6e2fc63f683e917e1431e19087eea18b14a4861c06d0559430619983b6a17f134426f87c2a17b07ec39050bb84ce0efa85cc7b9077542de10683b6a16b1c8c3dc87ff06320eda859c0ab062942c63958676a15f0cc414b4f599eb2141a84ec735213933163938cc4a15b25cc4de8c36a1573f9c1dc50a98b72323a60cc6cd1831429e68285b9214b26245bf8c8ea147140c1fb87c3172e19d2850c5b9213f0fdc84ec67521372c844d787eca133255462f509785b224da84ac9631261424e13f8ed0a12337d4800508f9a9a0682144c83b0511423623a8ed908ed422e1c5908b019e2baa845c2df055142261908a1ca10f0d2c18750858e4a1c22841ca1d149a394c5235081938241fe42483b69fe30b447f882cea0fb0024036498386ce09fc4c18f179e2e0bf283dc1f90e3d41ce15582a701b641ca83cc2a720ef0d1c1a48026a0eb0aac15386890d16036c26290738452009a838c6e516d141be3f687f10e760cac429506d925e154a835c2ef002941a62c29067802a11c2832c8bb137d30663928c1891cf131c06f802690b3033405744fd91c216342c7880909b203bc01e80b9047e21644318adf110e20e47638095050a265227cc965118e2bcc33c4195832a1ada1c3c327066e0e1c4738852818313f4320864309f203045804233900e2e3c7fb823315bd33e65308a4b19f228ca830c6b720c21ad2831c6df0f2239c435b9061885a0674006505f9fca0a0441c505d803e26043a146718ce22bca82dc06700d202ba82cc57100ba412c82bc9270a7123de24388f7110d415629190538a420032828c0511b113eb613b8faca09f09dc16b82bca09b14042db9022a097044c2dd8642a0930b34168810701053bce23b8ef308e5411e026806ea08b1dbc50a5043857a05fc4ec504193c6284c5008a17140a25245014ef595223bd451e503f85560134680503d84ca2c0281dc3cf0aa540e606f80d30625377e16c8ddea06f131420650358bf62012819c4b7092d40c61108272a05f1cd45a4502d843207ea08fc0d9023d40ae06980aea0530374036458b89a2162a813c2a9055a0bbc0b750258c060ddc40650238be61902810c3310fed407e1fc83f10cd5407632c901b127a3acc80e50198ab2136c2ab493d969224f480c501d9cb22b7c0dc820d15fd3ace0be8eb30d49406e0a79019828e2bd25a8c14b04f60a620edc1db16a1405e3cf8f98a02b04040415013820202ba5b8c5fb18852dbe36883f716e22dba808c5e90aa5403e18d8279126d403603f82d2978318045e04fd18346094c7e84b6f82a22dbc3ed8b4a97cb01c45f2500b8bf6155a804c76d0e35401e0388365059d40161ba900386ee2c02800c5fb10113ffe2f485569ffb16e429b4ffb89e61c627fcc7a10c36205a7fbc0e901d620227fac24704e53fce01880829fe309440d14fef92da1f227f6c267066234c27f5c3b70fde3f9e5bf88ee847708ec7f34fe98262049c14a4fe7845e0eda7f2c28313293f8e01d8af49fc30d2c1564fdf8b5e1fc27eec5af0a713f6e133832d8a061f220a6c32d029a0a527ecc32d052a3f5e10483b69fab16e46444e9783ee0c5a008ce9700213f4e4778b7f194d3f46125871a9f9f09541d64fcd83ee0e7418b4fcb86620dcc13b82d71376270446388d310920a5415e8fc9835a3f1a77dc5af0bf63bec6534fc786620eda7e2c27705ae0dc403a82be9dcf05347734e85865e3a1220dc6010836154a60dc2d706ce306a7e1c6e50fcd3f061f888388e6717c43994fbf8e6a1fda6fec17f1bf92dbe0a88b6e9f7b06c43f74fbb8ee22ce27dcc1a10d793ede1c282bf01ea20227dac3371df93ece2f688090b1e3ec61b28faf810e0c42472c83d11c93eb632c8c4a9f5717043f64fa989b23e9e1e884849dc317d47704fa580ea155a19dc83d11ca0cea7b9c6cf1ee53e8e1a0830e9f431dbc33088409d170dac7454d61870235827cfc3bd01820eda255c4a9095614da7cecf9d0772030c05f85389f3b032406285389acb097c6b287c4835f18040d74f9b8bd231727ccc1f70e353e5e1b982bc8cdf2dfc3f68b6b132a19bc29b4f95820a0c4a7c9c65d0cbe20ca7c8c1cf03a609141394b6f87ee2dbc14c4f8f82fe06e27c6c7771a613e2e3ef86569f13099c4c14f87883e) (ReplayFast.packedGroup 6 0x488e06b80df0a2a195a910cd0100da487e010816ea43b138c21d521b82c60aaa90cc19f07420b328b7c7a522dd485e1cd88169fc709141384f6189563d82787c19705a116462d7859086a30d4c1a84893866208ec1db82951fb206b40c4889302ad1a761b9869d0cc63f8a061c33111e226b44dd8fc707722b94653820d0466030c787521591a622243318c90a4271c844ad8ebaa42314b40064b99876e2e6414a520f85d200526b8c34d1ae1483637b858105d21f9a905d049031e0032904c5a507ee39248b34fe386620b5c13b8807137626e44e088c711a62dfc42482bd057e329c5728fd9052e3fa406384b31fc5267e4348b65133d481e10d81fea40b30746e4520382ba1a2a658c781196230aa900c7510dae389435b91a3027e1c828ffc15b054d2e0e4c786591705389e35b8e270d7147f628e89d0a3f7058c34642f9937626e442a888905f21c2a0fac1f5006d47e60af8355055947de35e86b70db210ea6dfd1f706aa0d5c6df51f7855a47cc2a38b810ffd47d618a8103015d47ce03482aca3e30d141a18026a3df1b645fb51ed8d1a10242a28b0b0ffd11fe23f8b009b7f009c5c08dbea3d72cec38d8b0d045212ec3b551e98cb6309c3958b32a3cf1e9440b84ef0d7947961c582cca3c7107c2fd8a68a16f084c85b4fd7841e3f5a0bbc2db050205dc7cb51e1815e009c081834d03da0c3a64fc3f7193d477e109833aa0570c54187810320554776187831103e2028c01346df8dbe1e5c8edc4310d7547662f48c14a163196c8584171844a05c28ebc02300d9475606880aea3a7089c15651d1906a2bfc13d814ca39f1cac84f51cd82d2329434584c520e5472e567837314bd4726514817f1555471e2948080a38b08948e1c0df06bd47067f390c6a37f16e46674ef1822217d477850678dc6419a8decaed0e3546ee1a7834d060e009c58784910b4144fe16886b9227e1ada6b9c16905550ece69687c2867b042c6b942c186e60df45308d3b1495082e16c817f0d8a19640a8867912c225ac5a68af1115a233487986a7057a0b0475981b9052a0a6426e80f304160ecc062885f067946e612981a09cf739ec2ac45d58baa175c01351b7800e2d5c1718049133146d64068c5521e544063bb91011a5146ce1b9880ca36307e481351af8e3e1c6412781fa9ddb0994776487190e221e28d6c24d03f546ae17182a8a35325cc4de8777186d469e2f98c9aa34b05fc36586a6996732cc2ad51a389d20f8c24b485d8dca1ada045caff106a0164045885c80fb01f416951a18012020a8cfc7a7102d455e0809156a33b1c9c50a519b8daa1ada8ccc5af0fd9465e36c86b6a32b028c18a489d8f022852449c89d1125408e0bf818302a935961998265076d24ee429885710be225c49d8d649eb316e42f9891b0ae226ec4dc89bf12522f4c5bf89550a6e14e42a987ed0fe2408c1fc80c5084a1d047ac5193816a009a162c37d04fe0b128c8c573198d463e63b87eca31b1fb45f08bd8a31708c450b51898c3a00da8c3c1111b9146160ea870aa30732745f090c6a30306440e7517f833e1ada8bec9951372203a102cc77199d032e2dc8ccf135e25f459c8b35134e230465189ad12ca26c4395865b213a2c6433b87c30f8a0fc4094820509f608b46e48adf116223d441a8203090a024c02c85ab065618e4065517b807220ca8bcc82d141d45de3c08cdaa2eb431c8b9cbe11e6145c63c090e88f1f2d8c4608809100a163411f84d90f1d45be3d380369b33196c6cc516d87ee107c3618cdaa2d715cc4c25169940609fc50051678ae217a43204c2985ae30a28b2ca5b14ae297c52c8a5122c719642dc873522c33df43f64ddf9492290c4f38a451bbe28728afca4302a2279a8aec2d705ba2792820ca0514060c84820515b804217924d5c9ab142d456652487351485455e02780aca2ab1b341fb8577193d454e36186c114e5454650b8a09142632e45034ccb8cb2332a822ca17208a284a6abcd5714fa16bc54d445d88b21174264514f828605d412c81ca9cb317d472c514d89c212d428b4c6f9da231ba8a5c193059945261748317027e068a8a3c5710d82107c1fb85031cf630528a2cb83131d450e2398475097a10428a0c7230e32337a89fc107167d33b61d18ceca27b2a3c5298a9513de0cc439a82dd126d43161298036a143355c3f6438786620e1a6efc7351bbd427e361909e9f431b247d0502f8d86428264ac72519293dd61d88f7480af200402b4ebd8a3a43126cdc6d71d791eae37d8d9a8f531b0481745e18f5200d43d545dd8bba008c2f04e039dca380a82fc7db20bd0e1e19c8386a13f196484f50a38d9a428a7c2c2dd1f0944ee39a8d30a20b1b3488240578516015a75ecf151d79421632d9084a01f0b7480747338aea1cca0a6c2dd02993d5e3678f569bdf0f546f74e0187b238026dac4f31b6930e63308c389c5b1b147164f878d8e3e1a60cc65b183144e63c08806917b1e6c35e420787a222f209bc207026d3aee1258ebaa1c713a4871502d827a40b237fc04f0dfd44de6638a2097ef2fdc01b5015809e405289aca8715a23b1454b513386fa374a898c31900aa0aa2897c5b91a0544b600381631a0144ae1988c6b85ae31aa894c1a10d71449e1f0851d081544962f9841f089e41b448451238bda16a4320512187ce125a88fc5f31885)))) (q (q (ReplayFast.packedGroup 6 0x431a96ccabd151229dc5688ac51b4640bc5594d9d9b3a2b42231ca4b143229844c789fc8827118c25e8412a5af008c012835e88af115c1ee840ea56b29641988a108727147c1c952718ac610ea375c26714b10ebe66f92b515750e4e1d7800b072649c43418b2d25aa00dc054810b0b42337424881f908161c6c36c86eb0f614b5612892cf83e60502938c393075e002c1b283e90d7e10441ae840f004a41ec22b9271021600dc5cd81f3073a0e5c37186f70de64b3c47290f0a59f179c94492cb25a620244dd89650cea337c95acac90e4a2b32938d07b06ca1afc93885a101520c2c01b8b9b04aa0e341ce8397028236ec0a186f70de64b2c94492d30cf24b3c4b08ac9256a2b0a969c9f5156a2adc515913925a3315472952cf8cf225845b192cf259a27da967c23122722b1a966cac1157e325452d52cb93fe2b445628acb159e28d46ce817f12c22d3422652c39506288c5288a7f150a2a044f6877121d10e4e1d792c30dda0e4a962c809100e499c3bb926ca57f0954126871a87270ebc961845700160fa4208835d2582008c95f8143000e1afc01b80ad04aa168438c85e7258a14946dd862b0dee1bcc41683a710464a241b28393259220244dd89b912ca2dfc33c8a43156e2aec52c8ab906423562964c9ff15a22af45628a4d1596298c56782670ede0c8489d52c78cf225845908b63135e3db45688a89159646fc55952c5800e02b440a85a0a587002c207840b0d0612dc95fd2bf2583042c08185a0a57f00dc5cd824d02814af695e801914954af600c8a4d2577290c522823114914ae635f86e90dde006451c8a4d147a29145238a411492107c8d48c38a56f284c5058a0f1436285c8d49276a56b2d8c89c4c2d95322b146168a76875f147c1d74bc584f22f12956cf8712da341293bca13141628547c38a06875f002c93b8683075e122423e52ab8cc21a928e4ca830cc22a02234d1c913e50ebe93b868308d200d4019800b000e4aac1d783ab08fa0b9c01180ad0b42182441286ef255a0a9c959c01913914ac65418cb115014a5694a8a98a55f0d4416f82a6a55b44b41b052aba4ee1a0c23480330016001c95480ad004611f293bc469006a00cc005800706ca0fa435f841106ba103c01180ad25520eac37986e30b42179c30a860909e61c6494488251776337c93b9281101226ec4dc896516fe19d43f69279a4f229fa954c61b0b4111a628f8468a54f2adc5478ab514da4a9620f8c38a5472adc3c08ab488d311a400586f30dd2103a234c51f08d147fe17791fea53329d494c8acca5430bbc153517799be2b3c5608ac715722a5472e9176841709dc105529f82fe46d2948cad1152e17cc558527ba4f62a3a936caab0be62a42933cacf152a17cc5574469a4ce002c1b283e90d7e11a437686830dae102c93684b70bce1854304907b25221ffc18281411bf205d494b89d913c21ddc40689bb18a630ac94ec6a914e24a6e20f8a92a523179c37686d725214a665688a9715922ac456191a91f0d4a5e54a8f7b959e2b045638e5d0f023dea94acab314ee2a2456285b9190d4a4e5678ac119622b1a948c9df1bf20d9493a89e1101226ec946cbd325174a2c2a94db39b66276a945c9d9250b107c4e64e5d9582107c5394469a4ce002c1b283e90d7e10441ae840f004a12f483d846508d2115c37186f70bc249fc2f386150c124a249428bbb104a23943ff817306320c140a081751cba4a2c946928f956e32c455a528da202296c4fb8c95157d4a2e5608ac715721e048da4e5d881e2b3c4ff8abd1cba286c7c28a6297772b345688a9715922aec55887250cea2eec88f5285a512179c3f49284a513338455b866115694a1e5598a890ae22a62942ccdf06ca49dc9419281101226ec4b28c530cea2adc55a89f51ca628aa941c38b105d4a0654c8ab3225e2a2293fd07b0bc213d2936c5250d06499c005840b24da12dc83d85a10bc20c2c3578140a4fb2eec33a527b8be62aa293cc5b9155149de492892b16c62c844048d9ca4cf00d4005839b0c36499c37686830dae1bbc0d3851f0282102c18584b70b41499e28f800b0c360d744099266a4eb2a3453c8a95152649ce2dc8cc4a4e3168418387fea4df28845188a2f145a3414514526d8d06002c20584b7097a168427a830b087e1ac40a0526b95ca1fb452892698b72295a933c51f0822103c25e845709e949961a78026a4c712f42055261898e1c6292fc71b0e961d348cad077232949760838101062d496e12883ac86f72b0c2d78a9e86c3008c012836086f30de41bd8adea4b305f43c286a498df19846374e5d8e462af41ae84110e3212f456584750e4a39728c0c15b2301495e1438992a4ab1e6c40b52538db649460ae8b408023044c0085187a30e0ef2927c5a32169386636d86b6811f023c70c524d84a20682925c35d08e149263938feca48f21a43928c66a47b041418b833d043607f22b5c19f05a648f42b58dba9eef3ddc17f51db8f4a476a922c07f22dd48f6806807d22de48f4006500d87464032921c3310771490621c923f872e0e6401b523d886e1af291dc38b062148e6279810b166148de1ca8393006d48d63cc8036a467225c42b52319a362b6a917c495235d46168c2830ea0ff099c83f89b2a45b0b84692522b84ce34c2914c2e11e1d489e0e881cf043e09ca912c7a1102d) (q (ReplayFast.packedGroup 6 0x4ebc5405351903a1bb4341847d0a4a502c71e86e90dde14b4a00940726a1502e9198a96a6a34d4499e933b28162a0454289ed14a250364a48a22a8174ebca0485b928154cf699e8a60a8172ac44f98a5714524cec4a454078d0611f41c986e90dda4c5c29694010a4a009440e83e90d7e501c9c5ca65150229f45428a791412107c281827918de39ec541807127161c7aa04cacd0b722aba9d7d3af1585501e40e940593aa500e2dc89dea803008c86192d705da34028b9d17311554ffe2a88536a7fb22ac5f08c9ca7f71ddc64e4cfd82fe33f29fcc7f12676280c6538a3699432b0c54b8acd1562328453a53c7a6764f1c50153f78fe21fb467f8727149222ac52f53f59c7232729f9cf311d4e20129c0cc9d14094c7e98f8c5527014f865268acb158a27fc51a827f02fe19849f0886ca6f72aac520937b14ad4fc651c836d149d4fbe5648aad1ffa2a0a9f6c80926f21e049ee53eb8e4e1f129c6cda1271a291a9f4c52d27994f9e63e8a40a7cb292402b8a16a7c7291c02b8a14809f013c006519da33a285a75cceb914994f864b98c2ca7bf292c52085b914754f76522836d14b54f5608493d4a7b70dcc51b53d9949a2b445319309218d4f5e61b8a40a7ab04042d053d3a75220129c6cc4314914d4e9c68c9d26a629027fdc4931ff54f462f98a3c9d4f3a9c52f45c585c20a9a192c3250b894c8e98b840b26461c6438f93ad0046001c05680330f614a6e5288a611ffa295a227cabf14e2394494d844ea79f2aac5e48a6aa79b00dc9e1800ca72b205c9ca85a0841b1f2410687c2846f296c85d89f683d70c0c17f823703d52db6281841f1ffa2db422753cb947a48cc64453c994123ff450753c7866228da74dca21145228942818e9a9deb28f45128a5306ce3bd29e2ca21182a28b274dca211d3628b29e1c19905a54f065408a7914fa3d0453253bf955a113455553bd9b7a2c4a919ca8d0b7229e20aad23302a94eee52f836714614ece9d98a22a7731f14375c6eb13e94ede01b8dbb00194ed60c280731dc54ece1b38a50a76318349cf53af8b722aaa056c0ad03ea13cc2d0539794fe4e5c54353ad8e32093c38f53ab94862ba451553a99c5e1ddc5188d93149138be5228d931459323655e8e2f19194e9e0ac8140a74b00c43d853a39492322450b40a7814e00329d0c735222d4e7e2d0865701f202b29cec165054d4e6e515823114614e661188a5ea72f2a141188a80a72b13b466e5393946e0dcc50e539183ea1c6a0f7c1ef0e3d4e3e62a8c9ca71b298c5298c3714ad4e2e75d82d2a2d333ac8b4538995262ab49bc8ba2a70f0b340068199006d4e161be8a22a707292c1be8a329b3b2af45658ad11b3a210c667538194962b0c5648a330f022ba26e1ca2b145e370c6ca537f94860db452c537d94960db4530537b8f0232729bcca4706da29729bbc15114314dd62e78c00a6e70d9c52c5371a66e1fc46678cfea6df4db44038c5526dd4db69b687770ee22afa9b7c807137a328c3e48ac114e62a546368ac6a6db2b043c08ac699ab335450d536b85da0aa29b4c60909e933565628a77159e28d454c8acb13fe198420f876f04ee33529b3c51f08214d963938a5ea6c707c438f4c8d957a2b3c6468ad09d3b3a745474d338c361e846995361a57e07c49afc71b0e3e124c3d8535d820e00da9adca2f0e4e28c29acc72726af1dbc7f65355a61e2a629a9cc3714794d468208a18a69f173401343938a560e4a9a6ca3b1512015c504534b85c6446a9a4cc89268f285c6478a14a68b037406f82ac8727147c1c9534385c20aaa93bd277142d4cbe5648a75152e2b0c7c38acc87274cbc3418393098611f29a0c14100194cfe2f9918ea67b0c6c999533b864e0c8450253398cb2427299bca4311562962997c51f265d4cd60af800ca667292c5198a6115862b344a489fca6630ebc3f6932b135a23bc4b28675148628ac52c8ab9223227d2995c3af26554cbe1c9852b18014cb613f8ce6a59b27dc9668ab4a657258c5bf87ed1ea90c166af834d069e0c1401384b70e3d4ca683b82aca64f28c44fd8a5f1f96285a992c6f30dc61ec2991d317081600948d7532198aa44e27f4cfe911254c7e5648a331586394c4fe531d8fe216e45418d5915094c6e5658ad1151229dc5678ac5214e2aca66ac2d919a94b869708ceb00ae291c50e8a4513ce3e8452452e1942e280c5008a1513c64b845095083948a420c4f35319a61a2a22765cecb14354c5e25b83df08154c56522877714913bd65128ef513dd4c4e5578aab155a28a497389f2a623292c568805714314c3e51e805714154c3653b857315314c2e5658a77159e2a64562841f0cc21dbc65a530995961c9c567530794be429c52b530594a6293c52d8f8714bd4c0e13c831b05fd4c0650b8a13140e283c50a90a714114bfe00c8a4ca5fb00d41d252fb87be00328afd15f14054be65368ab713ea2aa472f8ab8913b227450952f7883e336a97ac2df13314bce024800ca5e3019c00652ef87ba10ea976cac90f022b0a975c3311f093ee63728fb8a5d315dc54652e782fe1132972cacb159e367454c8ac514ee25845a68f8697772aec564865b17754b8e55e8a89159629dc5688acf1566196c882439387262c4a970c27f1f414b7e9448bbb24ce08c49364f5595762b247aa8acca5bb337c3f752db9086) (ReplayFast.packedGroup 6 0x2a0a995d289075e2ad455d8ab913ea296455b92790ede099c995938aa59b14b4472881d089e003483d92890bc24da401b81f3061e0c641a0936704ea4db4966825702ea066435292df12de2dfc96e5395806e066495853418b3a0c5a954ca9113de294c54991711449462654089ed14a22a0c8b88a22889f02a430685a0858302b41c984650a5a239435f866d0d061ba436b86ef0dda11f469d8023097a430c160882f11ca0fa42929341162646240a0844f281d462618481f3272a4aa48c4540f834e04fc6de83170b3a205a227cb8505c61ed403882ab02ea0154227538795822a0455f9375a75e3312227ce3d089e2b0c5668a9714ea4dd4558444f9c7a49d42278a8114fa2a1453293758a06107c73d444f8a7624944958b4d125e243c2ac8e5d277e16e4662844ea68314b484142c18a5a23948418525087e20742f09369063234ec29693410c1a503c160817525622c4a9a0cd3b06322074292843f0bc24da429685a101520c243f09387058205d49a042c18d7e4d9c9b69375273e504c40391cb05820dcc6ac8e65135a314c2265413937626e46298b7f265e30ac6ac8ac0a73f28b45188a33089a320c6ac537594ba29c455f8a93145e107ca09536795a22b1456789ff14c62b2c98492fb8ede48aa967c77114614ac69678036a10741ec0064b678e324eb43d84465896e0d7483b8683061e0c4499480ab15a607b497d40ada56211949ba87ff104a02b46849366815b147c23292b126ea1ffc1ab8edb096e0d5418c8825104620843f08b6707260fa420786f70dc64e7c37186f726161afc29280ad25125084966941f271a26ec6298889210609fc4f28a1f145e32545185421a6fe4b4aa0fd26725c229044f98a57129228a2a0ec01927c64f9452189e7140628dc3b89246a8230c643f75323a7aa020a98fd26725c22aa44f98a57192a2ab2970d2670be62a3c4f78a53192a2a4a313c0350c4d4b7e5618abb159a27f45308a3325931ddc87452c78462290a95dd2e115a1119628f8464a2af015c5085103833e0b32807c9ff1436403c5314465a5622d9c20786f30dee1b8c8818465257902b69d68719235e1c7c2969325006602b2232c82d22064ac420786e30dee1bcc2328411004a008c1ae841318022d9c1c992bb0d7e455c9649411263d4aee38c91af0e3e14b49d880aca2af1f8416793d522ae1684304852d270d440e958840f0dc61bdc379841116ce0e4c35f932307d200941ae882f283a0bb4881941f054e050c0b7813d0a4a1c7c5dd92bb25120ebca1092df19ce4b1c13f8a30a84328ac1be92d2a83f0c64a0f83af263e4db43f789ad134e25946298b631b862ba4841541f85da4eb438f852d205a3402881cabd15a22b145678a8915661964881541d85da4e7e3da90ed22354c8e958840f0dc61bdc379846508262d9c1c9882d18020d74208802500464b5c13a940102de04f409d80070e3e4ec49cf85e10c12095c01b52b18a3e4ac295cca3113ca38dc50f52b1a5721bb437786d70dd21a0c5b3839307d21afc23e8c07262e008c012882526461ffc3f0882306320d6429282ab1c7a0154958930b283a29045228a49210646a451e541da6da347c4dd89c11092506c56089f714b63e24516541b921a314c989844f187230aca0d8e5d1529506e629890d1d364a6c0bf841f13dd4c2e5268ac5159e27fc531894914694ac65c287b522ae05d42d085e726164db49588805137624a429d54199906323a9c1d16914962b0c56689fd143228cc9c1817f0eee2ba416c8c58a82f2724a0ac0571389504e1b98d10a573147c95c5411a5c2504402b933b142e284c4f18a0512922802a08c9e7148a29345248a03146e291c3bb9248a5c329345628acf13fe298c6eb8a34a5731bb436b86e90d062d9c1c9847d180e4c8c25e80230dda4c5c603868325c24ae434182ed055614b403652e180464b5ca0092b98dd21b5c2f086ed0dde1afc292852d257210fc9b492e10fbe4e7c9d8940ea5c34b849f0540fa0a24f32a00c52d21852d9e40c8b670dae1b8c28f840e9bbf377c5015351956a27dc52d898f14254ce667e873111554cc64fa8a591bae28aa5b3c51f16cd4a6e53892e713d52d9e1c983e90d7e4a6c208840f06ba1bcc37b8525103e20745b393312672290c8af8a41148a28ec51e86591ea94ce69a88a7f150e2a0499c8a84a6a34d44a008abb158627f454b8a190cb205447aa5401a7f226b44948d03151e2a4499c8a94a6a34d44557533196ce2074012852d2802050c0b7813d02761c7c944932b12de1ed4989933115762a5c5438f558ae2259a5b3c81d27be3d545b38a7f150e2a04542940d93da2944504900f8e6a403a5b3d3af28124d442dc8abb13fa298450c865902a22d9c4c7535195622aa44f98a0f14ae0b744d24f55903a4f7c012852d2802050c0b7813d0e3e4a247aa8a7f150e29f452886790642210c98e4f55a5120ebc9d7940926a216e44fe8a6115923d54133876f12c64e2e4c487c4a6a32ac455489f314ae2cbc19092e984ce44ea94dc81f0d7e0fa41c9881d0dd21bb498b868308fa1494377852d28022db4012935125352db671e8a39149629045228a3b14922db451e529ba53638f671e8a6725d229e294dd40f253614dc5438a81150a27b49c5933b2819503e4958929121e26b49fc8ca0a6a320749a893dea80f))) (q (q (ReplayFast.packedGroup 6 0x3e4066811ca9330544858549793ea3184515546980e20b4217cc9b905f251a2a4acac118562b1aa49d493292939661f58e58a92b05ac5878d5ea92708943a781631db612448d75491961e1ffa728cac7155a39443e15381a702280aa47ca4915d228c2a46c0330c1a338aa45c97d137948ae2e185c110a51c465bf88550e223562435c32124551a06340886aa9131ddc51654878cc61a8a85fd0bf09b6262c6298c38a6bf3f44a42819926bd402639188df91be26ec17e880703aa4022a42c13f1fa1520e193827905f952060ef88528e230ca419582f70e223882a3fc67f015951f6193884aa8f7099c7c6523ba3e248ea7b2c5031ec951e62d08717062951de404880523961ddca145475a8e629d26aacd55194d51ce53285b914d551161129361288a357aa38c17f1ca609dc5948f96a8df23940b58b0ea8db41ec0fc814109261c6c12987b0a8d72f8c403546996fe356281cd0390bc93e663ca8f98a69f17249a7546789261e4c38c5465866e1fc28adc02522b5518e4f98aad1ca628a2a30c311062a09340fe545f844a0d8aa29c2ed13314be64d689af12ca328c6ca92f8815b02b4261851f28a614ac208545d8be629e2a2dcda51d7151664f78a91152628940bf92aaa8af165c6f0545594fa140c53254538d06147c05684c30a5611f2a28cc8f13b5513e83b90c2a6cb1fc43f6934728960cc49b2544d93da05fc511544b942a329c52e5449918e44aaa23c659179151169b185991bc1510e2f98a92a8832b144ff8acb14c628d452692e7165233f2949c9fb158228c40bf9292a87f27b45418a7f14a2491c5044cb398da107c659543d9472290451d8c8714895076a0e92fea8771f841e55439947227ac5378a2119fa293aa1bc11115bd50d60f68316815b14ac056541fa63a2ab49fb8d59284d4a661d7929915994f2694493c8a83713cc3d75305a60a29729f6ca290b72288a94ccac914ea2a1c55d929915614f264b28c530cea4a9a9cfc3af137626e44b28b7f1b2a2aec9e48ab89b2b4e7c6ca8a14a7932adc508942114b14e7e6ca8e7913f14e564e893758ae627329b9c8050f023522995c5b911554c7e9b98a42a5c34fb440252cb8e4a4a6632d8771214549d64048d491886472a892ca5917b228aa6a4ca5d17b228ba5e1c3090e3d2eee9b68804922328bc1b98a5c88af02a418b441398861dc46a4439389de13cc35e42c1a562066c01b420b83da0502056c0ad0a3e14b4488835d2106244428f8411004a0b0420786f702e61bcc1ae942f0a5a149405682f507260fa435f912508261fa441287e11046484422b93d50415115e041820b859e276422b92d3177628544fc820b145d2eee969936d13b22eec0ba846902824b840ea8805137221545e14dc384ee28c443489e497774c7c6584457957a27fc50d820b1469104e35f83e90a4a147c488840f0de6449493a8bbb0a5a50bc00683af0582104401286f702e6115c1ae8413015a0e4c3f08dc301524f5418885a1059e0c642f392cb0fde49fe9b68c769b871494944852d0a3e4e7c18c87ef135a020c6fc8965125222241678dc304ee4f2293ad1250a5a244428f942f081e1bcc0068411004a0b0437b81730046115c1ae8413015a0e4c227939f105a0d8a892c51f1222103c37b86f308220094011942f015a0b041c983e910322074944851f0a4a1afc1d7881f06c64cac18783110cea07542ce896112d237e440b8977108e1db49f78bc396722772488c51f0a5a02b437693172106147c341847d097a1494a1786ed087e4c5c37786e90a5a02b4160839307d21afc5e1882510321f844118e3d242224445388abf15262b2c5568e512249244695b8e3d122202a49ea85a1059e179c4f0929713b2310ca0d89ba922338f404182cf13c24db44ec8661283626ec89c88052396179c93f92b102ea11344ba897312223a6c13b886c9787147c341847d097a00940118525285e1bb421f93170dde1ba405682c107260fa435f9211178649d27d0c2771f4149d62f085250a3e4e5471e931b253249d49b6938728664dd4a0f80a90622168418b83190bce07545999296a86729c456391a71559507e9cf83190a3e149471e9299270e4c6c9b69375283e179c2ce9297062e0754599541fa4fe507c958941b02ea26b46588d5924cd4e7e1888d4d0b3a49fc9585395889e4da4958939502ea353418c89c513b64e7c13b9307111226b44ee8d5913bd4c1e33089d89787147c37686e90a4a0fa435f881d1c7a207c1b1830f062207542ce88170eda2f0c4ed93010dd24dd498389dd16671c9c5998d58978732845e1932ea60f1bb4374866d06623994527930714a14dd68e4866115824dd456154319b7a1eb2a17c6d70dc6103a9bbd37713f950b613b8f72a8573ed458051cba39628c2a14ca5b06e628b293ad275152d509ea048a84a84b2154385542394b62b04a10c3311ab1507e2d0927f01524e5285dcac714ba42ec4fc541383f20c5a6a2d0771a8a4ca2160c51f05814b4e5158a5906e64b4a160c2c118021bb460352cd8fca3402232c037031a4ac2160c0ad0726119429688e507d21afc1608411081e104c22b8023004a1bcc37b86e3259a003483d941306320d04a07d289075e4cac33a8b2112c626bc4c4940f13fa2b0c5668ac914c21dbc6915413861e04f4861540f984e1fdc9c5c9d50b72) (ReplayFast.packedGroup 6 0x53541188aaf24ce554c51847ab85da3b42387c13b209113e627c89d88a27339c444900889f3206c4f089df0a3e1ba44eb86f30f561f5c29286e90dea1afc32c85130e1e3f9451e89e7147628e451b8a0322be107c2b983f7295e0b7419889671d9e13e42e094b29fcb196437a86f3255e27ac52794cb140e230c4c7470f93921bd43d587d70de61494aad85130cb21afc7f2943914421c3c4684fe58cb255844f78a7914a628941fb827f2a1633f4673841911a21cfc4b18b7f1fca2d2c86c901aaac3270c20f86591396542c4e3555b85c63b46296852b2ab6446a289c9c90cb21bcc29285130dea1afc76892af13d62994a658a0712c2269c4618279064e0544644829b0a6a19e2957c6590dea1afc4e789c5138609e40a8899312c22d2a768c2ed06a24abc4e68ed113a2557e2b989ce9da3274420f8659176e27b47688a22976f0fdc15482a700aa050c5db52af85da4abc296852b2ab74124a42c13b00191f5e37487ab0fc220ac3eb87d30a4a52145219557a4f2540e52c927b22e552163798e3d0dea1964aad95572a0614b438d94852091540ea8193f0aaaf293ca3994c522e5540eaab832106da5574a818a78aabb107c5eb555794a2294c2dc9556aab728f451d8a3914824f7caab55539eb2364a9f8c9f3151a28a420f8ed08f572764415881b0dd24a2437986bf0f56292c5688a7525da298464e89bb18a62f242928a968f5720a4415851f0f554d4e9c4878126a54f5e51e8bc912e626f49eb52d9a93625bc4dc8c2b227205d41b287b48f571ba440d86f325b2554c35f94f5134e2d8caad87ab14e24fc489c47ab8f5633fca818aacaab72adc9bf9138aab326ec49485388f570fdc39587ab164226bc87e89d4aaaf17cc48d40c796d6031aaaac9ad0fdd554e5438a5114762a0c53f8a892a961cac8c14f259e4a05d41665385a70a28ea063c537018e14ea849c9eb14e228e451090931ca5554654c87811525553e44e8a1aaa9b29c43c08a76a5474a8c55e554b95061e0454445c791a6314c5e49438818f031c2e3554987ee4cb2768c27f1da24692aa3cc530d51551601d83210fe2269c13c805d1326199441c8835110a215c43c80970e7a3ddc03b41ef961e16543ab81eeaa8714e480fc05d203d25de4bb8986a4c3165493089a0aa8316e48b04f7784fe0c8486383671eed44ee12f877b227554fe3b081610d1954f652489e7188e28daa9dc4ed093154e6560953794be28c467e89faaa6b2afc52e8a2f19fa27e21accb810ffe1a341128358aa672a443b78a94a5fb14e451d4f8f80664bf2677c22519dd2d4e5228a4913ce28dc1338f8e845b0edc1dc822d01ca2d4aa98ca110cb2284aa97ca5f0636285aa96c03300621eb2a94cf470e261734a94552b8e762bd26bec7a11af954a604e85a09f1f279c7c78a1caa4f1c8c7a387130fda02742d185a0aa4b198c33288351dc63bdc2a95521a84e51d4a0594071f0e53fa699c03509265484390871903f61d44005851b1a66149421f552382c600326cfc6611b3d5486249895aaa3f3d1ca83551d990643caa8dc49313415466212951788462caaa8acb0904360d7aa89d3372a231fb43f891590e6a0c8452f550f8e1e28c2930c49124c1543601184c71881542e67e8b292349542654093af2981541e95f95058e3640b4346420f92c62dfc42a820ea12f09fc1939096aa0716e43f88fa9935a24a46224f0786422dfc46e90c705fa1c8c783470f84fe2652107cccf0f56309c39590b1095e0c64064820f061e214c0ea89150e163ea438754fda9fa29b2a80c5f5209553fe9c58ac8a9fb2ad460a8a8ea997532c50354fb948a28f460a8a38a9f32a0453c944714c953de52c90c7148553d69b893df24f24e2c39590c714a246fc52b54f3873a53c66e5800ca9df4cec3f754ed83e21c6aa75ca7528ea52faa74ca972816294c4558a3c845f25cc651877b21e608bc3e254e79be2155a734c77b0f6e39a456f4af983e2537c57c800ca03f016c80f4deb9bd6109aa72c6591692407c33a54e38be62752a70d14d0a2e139c38c54df83e242ca714ce071c51237e1b6831b04f2237a9e8c52524154dee9e8937aa9bb0e3c1c68036a9b70a3c4ca494584622aba2e3c01f128a171a905c52b0a5a482aa6cc1f902814fee5668a6127f6292aa6bc9c9139622ac4ef54d5950a08c454354d3952a08c454b5257a4ae20caa68c74b2979533e0b7813d29750f6e21183daa99b093418854cb84f2264a620cc410b4153264578d7aa98f290413c8a0ea98b299c2f98a6aa1af47c48ee45138a26435aa61d467298600da917c00b245d530e3ca9390a98329144558a5aa97f28e44558a4ea97b124483d54bba32a124438f5195a32a009aa5cc59526c552de825864115fe133c283c9210a0d52d683d8d41092247c2a59c9ad0186400e1ba9002a9631e2c21286a28a0f2b7c28381110c8952be7168843294152b600981bea95741dc8ee54a9899e1a8aa53c6430c823fdc42f891f0a0e0fe42568674a4cb47746b89264a94b3b6c3ff54a3923e141a710c32b1c41435e3a580ad21ad52863a083330fdd05f60be878d21e5435e3a584910b921322860c26121813a2619c90d6867f2bfc19f8e8915bd444610c9110a0074364801549f87f21cfc33a549d822619227d3c4d71f4d39367268fa6a937258c5bf90ee823b)) (q (ReplayFast.packedGroup 6 0xbe41c0c805100e3d8c85f83810c0924e6171841f1272291c51d86610ae631bc5db8365197524e620f893900e23da454185731c413da63308f8712de25cc5bf8855137a35647b4870a9c432a0c0d78559126224d45e98b6b16fe243c4dd8f611e021fbc710880692730b8c9f3408ba6da1c8c39e87270e761a3452389f915062a4c0b1841f0ae606bc7f880710ab224d449c8bd312e626ec7758bc9100e1f6c331808b1e0525d69b682e3152a2b1c5428a731cba15cc63688b992ea22e42ac807127cf44b47f84cb3a63638f49b68d131ef61c9c86e807128e619849b68cb327ad43765ab8b8502ea0d94990844c99671c9c9b68e3d1966323c1d989ad0a062f4c86e8a8c996719849b68e3d28165484659896f12e6180438889bd22713deea198a929a2738f454a92671ef5046e29289df09f2144c9f389e1295e51fc97b8f4713ba1d4c9a7872313921ddc35f91832aa6344c27b8f8b0236272aaa9ca1f16260bb489653e78a2613e44f086ed295e54cc3bb8e3d28fe1afc97b872328e6554c9f38a3caaa71c8c3bb91832aa551cea629473231d554ea57868105da294c6d2955d14ad55260b18b12aa6738f45248a9514e628c4557950b86fa5572a57d47f05c61a0497bc52d0a56548c34645138a4a144a8bbd2f313313c4654487ab87ee29da289c7ab0a262a1c54b881d157613e4566862f0d7e161c5688777018e29d437b89fd1e220ebc564882d14c24df46bf40c787ee15cca2392f712de1ce439b80c69e2313e45668ad10eee2aec4fe882d14c24fec96f89bd1946348c3918b4a8a271eac27c8513075e20747f28f11157a4a8c8c1882d14b13c4628984f90d7e3c4437b92e50462535453983f722ed4b965448a7707ee4b92289c51313ad3efe5e98c53242a156415a86a88a271eac40e85129e4b1cd41188a8914ee3efc5314bb7970a01c4792451389f23f94a5782ef0dee1afca8586590a261cd41188a8914ee552451a45138cb22a545678a8514e628c41fb8573176e0df413f83190a25542e177920aa95f1eac40e8f10a32725b463043b387661fb28acc9ed10d62942788c7ab09f220b47888fe59fca2932788c6592ab6328695d8231255d2d2e9af8b570f6a041c95f83aa84232ac454b85710cb22b3453a83f7083e140c8a38ca119a617c42fa890b1212258c5a68b4b0cea511c1088f108f571eac4ef4e2d8276446a3d5c4f90d7e38b41d787ab1492291c51e8a3b148629049ef876f019615c43f685f5135a26c45e989550aae039c32147ab9c5a13e48c986f70f5629b455c8a7f156e429c55447aba3261bdc71e82ef09f21eac75a86bf22b1464e27c87ab1d6a38b41d786bf23262ae455b89f50ede21ac40f8a58a32713e43d58eb51c5a0ebc94486bf103e53d44d689af136226cc4b288d318a6255442486770286464c8b29257255e54d41178321293e1dbc1dd9458a3270b8c15582a700aa0c6497e94af2966464c4f78a9314a654cc43554b393e6295c597886aa95f2a0c4f68a510ede21aa97eca95150a1fd45574dfd93f628c4a878dfc9c5b1eac27c86bf1c5a1bdc97e8a3b1472290c1fb8b6ca5fb3ad44eb8e3d05de456640f915925b72a545468a6714f24b1e39a902ea2b3003c0e48735232629ac52b8fbfa5b632e20e4ca73284e2abc1fb95111762340a007ca7d150a299452885030e6a107c86389ad135e25944868c5319461ea42288bab185e050c00781c89d6b4b1c55e4e2d8f5613e435f8e2d149228f44f38a3b149a290c8ac8a4127be15c475a8a1d103e28dc13382db1f7e25943d4814725f93efe16d826711e2262c4d68c1d1a4633347df8f530ef60cd46e452fd8ae219643f6909d2a8226b44d789b307e20a0c5e98c53045e212441a8b5d183a2b7a75aca4313ce0b8c40f852d0a5628dc0068eb512ca24a43d4900925f93ad64c589ad1a463efc3b68319102e0a9c676813d1d6938b627c87ab1c5a2af455c8a7f13ea2aa493c8a8f0ae252bc515881f1bae2962a57c2e3103e14b42959337001a26b4494853900aa0aac154813b02be4b5c3da876b1afa33b2716c4f90f561afc32c92c71c5a207c92b92af0e6a459419090c7227626b44d889b312ca234c4aa8849293e0eec77a89ef05b628921ddc65912ca19d41f8888904fe0a1c14289e5145224f441a82670ae2412c0898ef7077545968b2827f143d4abe4fd8a312a1e297c4688cfca4af2a144f68a231bae2942716c4f90f564b1c35f82e3103e38b454a89ef29d2294c39a89ad10d625943b687a9102e050c67682a725ae546a716d4b30a5614b47168735232627cca578a56a32716e42b89511135a259449492ae9c5b19644fd9427155e0034a888571024a26b44d38965125238b4a4f8ffd0a720fc402a925705560aa4429815f25ae464aa59ca8513da294439a94af90d61db440b9261074633b4249951b00463102963c659159e2a2455992870e6a16e4aa087ed04fe26b451a896512520b8c957c7a90a7240260a1805505551eae27c8ed10dee1eac7f2d2c714913b4671e8ed114da2ae453f8aa924f249ec6438a8e9da32004a6994d50462502453992671235354e55c8ab7155249e454789679aa6447a3d5c7ab2ab61f5caab47ab87621eac3eb8ab914fe2aa493c927b151e28ac3bb85711b26463c42589bb137e1cf41958bd312aa539a3ebc80129a6) (ReplayFast.packedGroup 6 0x26fc0bc842317a622244aa8ec50086412c57a4b4f94c629645298a1f13d23a9c6d285f3253d1c3e41288210a5a14ac5a5800d0eaa1c3c839493d94922b3c54289fb1572499c5578a5f152a19649f98571255e26ec4df896512522f4c44489551bd23b142a9804320962d2c2118723127913e61338b98801f003c4ec438182b634020e4c36521a1003e28f8cf9103a003a075c2d9138d022e69e9158801f022c27c800f19f21bbc1c080eb1432207c0e440eb89f2003c3768cf90a4a0e0404591691c7a1bbc35f8bb71a66207c0758cb3147a279c50e8a3914822db49ef8a37287a0b640bf83f307d6099c19888cb00b60174467836506de3bdc40b883523a21db45a788e8919f233c82740eb8a4a38f42c3881f1d3232cc2dc8c89135a26c446989552872317c281864901d639644e58cfd138d396664489ad11a624a44f289e9111214e486a8fbf185134ce40f90408703277c4e484f90116003c37686ef19f2149440f89c51cb238f435f858704f20e0469989ed13d627bc4f989e9083e16e47ea8c87135a17d44948bd3111214e486a902e9a6713e4045800f0dda1bbc67c8525103e27141938e5928fe1afc3f08d330eda1e8c40987a1059e00dc071807b0a564124006813b0d1a1c8c7a395271fda34c405a89af14ae098c6518e909a671bb440b8d3319d9396671e8a49150a27ec539942714be54bc9d1827905ba26b444488cb1252231c331805b00ba43547744ddf8032280a5bccb791406505450d4cf989f2022c00789c50dde2de64e4805713c125d67be87ee801f147c00748c9937619ae5e98f4087db08c44f0400f8a4a003a108c9751571072699e8a4a801f022c00791691cb213e40e486f70422292c55d89fd1466286416c817f103e298467c8b79131d084637b82111572207c4ba42118dee377c108873507da207440f913c87db28ec50489ed212e288a108c81f1191072672c84f90d7e072455d8a87103a08420e4c9d7001e396404584f90d7e3a2c0e483ed147628e41fb881d16d90fb632c8ed126761cd48b48a0914a2288c5328ae705ae3ddc4d68ce715fa3ef401e80b907da0fd433541c9952a2a1440e81c89d17207c72c400f9cb2022c27c8587103e149440e800e9193196452489fb142e297c13c9144908b0e8478e400f8d7e003c22186f71d16292c5668abb150e27f45588a9714324ddc53086590ae209e44c782dd04ce0c6c46488c3173221144b9892f06d60da40df8b5d10993a2e37b8f61157229fc52189f514222aa4547927914b24cdc99d82790ae20b744d689b31112232c5e9884900b638dc74583692a493d8637b86bf1ec24af439a913d27be279c51b8a0319324eae4d69020a27b1cd432c86f70d7e53bc4d689af136225944aa87a90cea527c1f8913d045e4b6a89eca0b04f244f296dcc530cb22f4c44494c7050e09e4142857113c6281441a8b5d2036540456f52bd949227eca138a1714be424e0a882dd03b53d86542940d1475003e35f86f905d2424c71e800f157229fc5218a6d14222aa4547927914b24cdc20f8279190e26b42fa8929121a2f4c44485391ec240be2ac8fbf8cc65512007ce3d25b6003c0e487351da229048178a389da31cd432c94ef135a269c4b28cb92995003e0078a3a9cb33efc72c86f71da13fbe1fb8a729f7f4ab472c4ed1811613e435f85870a4a3b4431792bd22d21afc4ee8fe51fde29fc5368a2b157a2a3c98d837d0ae6107c51593ab137606bc7df4fef8cb208c439a8a8919d229da768cfef212651d4a138ed124f22a249638ab2a2af0b644d24e5989f2022c807882d1cb1403e9eb93111fca455c8078abca7af4f9456752e5a5ca2af2063cacd157629d454b9339018d4e96174920aa2af08c48ab5339959a1ddc56853319fca3c944ee531b95721ddc55e52d180664e9295ecacd15762a1c53a8ad1152e1ddc06352ad85d24f428a8d1511421495e263876a9fdf3fbc849cabb04222a1a7f7ced1159e2a2455e8f6994ee464454c4e59811613e495e408b8a3e022a2e3cc530b8e51626fed52d102d25d69988a428a274db43b78aca8117277c045851312ea149440e86ef0dda13e435f881f07011816541860514c925d6045881d0a4a022c27c851312ea37f43b6947f0dde2edc37686bf103e32cc72c8a3d1482279c50e8a39146e107c0bf850304ce3fbc3544e599d3239644f58a211bae293a6fec7e11bf93a664f98a291bae295a72cc5030b720ecc710c72325ed37f6a3f88170d02541a659d25714752ede52489fb284e28c440f933914bd25d6289893985c622e68968b1287030e044ed876f0e4e22e451c89eb10d6293a45cc7270c0a429ca598a408c0b29f49568a78870338f45248a95158e2a144fd8a73284e3974557866127ee26b44948bd318a622247fe8c1516ba1a9c1438e5881171494045411b958e27ec51892d1291d022e4ef811b0a261bbc376947f09f21afc2c3808b05f24f841c08a710cc2424a1c0c9c926da1814317871111722a4ca2c8c55070122e67b489da8e231c9c4ed460594922b1c3308dfc85f34c6c71e8d1326da3dec330872728e64f5c9f88f69214e29e2045c2e301162b3c54c931914ee2b2c20f88b91f0d022e9b68975011628e45338a710cc21c9c17c880717820d9438887b512de3a62045ccb312ea4db4171808b0c5e24e451e8a930cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x30a46fc8df14962aec568929114c2196479889bb13722224703827f14320b8c51948df9be639ec2dc88df0032334c6ef48df85d2237a6f9c2e3111a237a677cdf30185075e4ea85251056075c49bd407126d075e0eb882b19de292c55d8ad12522298450c865910a23cc2677c1d710561ecc6774e7b9cf628ec53f8a7914a2282413c836d0cb237d45d14e7b949a2a245318abd143609e42dc8ca71c9719647be4cef939e16e44eb86591c96334c50141d793b214940eb483b949e473c52e430180960aa415592d719dd075e41585871cf6292c5438abb15a22a5c9488a6126fa19642b88f31137626e44df892917a6222446e89551bd244d42a9827f050a0a1c8258071084610945198b8516ae20ec41c8251110e215c1d58ef9063a038c18081d710c539ee446882b0f66237c734c52d0a564124a428d008097012c067806c9cb32c941544cd399a628f45268a4b148628dc2b885f31eb24fe44028ba3135a1e341bb892917a61eec76989139dc6154a46fccd311be244a725c9e11a6609e468989de9a67282c50c8c9f1409334e6698a3a9a273df49fc48df91be344c66948df95a2298c55e88df1469344e4ef95031a2634cc8b98d3d8be62742699ca531eb22faa689ca25143e3d647ba4cf98cb20fdc6124cd3950e2a2453c8a51193f17cc8b94913922628f249dcaa9156627cc52b8aad22e228a249bca4515862b14936917314b5244e5268a4b1486287451b8f5917b5237e455865904fe3df208dca8714762a244258a22801f147c007881902351f963f2846e8e932a3c5058a5313de491c549470f94221c9450a45c79422278c6918a04856b1e84676411b801e208c007811b0a4a05e641286e90dde1bb435f817927ae06be43d92ff1c7a1ddc00c8a3d13ce28e45208a37083e17cc281826720da261c3e441798dda38f441286e90dde51fc35f893902f2344ca2081af285227dc5558a5b1c96099c9b741afa6da3dec33085c7137649d468f937a82f31d3c97b411b801e208c2928749023645a400786bf02f206ac37b86f51c7a1c3c15a8a4515022b1455a8a2d14262aac5488a6f06fa2fac41281af137626f44e08a5b12ca24a446388d31112328c424831b05ae37a47ce8fd91f8a19c449d42b5a2d21c3c71e82b5148629b455e8aa9151e542c51542b5904a0ad2387cac1150a2ae432c88de82f31d2408d800f0e1e1bcc489887b104a05e2489c91315811d26956874890a3381c4dc47498e921ecc157811b001e1afc37c84430a4a208c42885b710f7006452248518f66290c5088057157916de3d98659193e20946ef801925fe28f44f3915f148228dc3bb85f30ae2099c65a8423084a21442db83190ffe1c8ca9e8b9718d116de13382dd0be61ddc49b85bb0b6e21ea49bc26705ba17cc3bb86591eaa41641fc887b90f624dc5cc8739200921ee13e827b100a20e44dd88570e722bf2428c2dd0ae217cc2d18b0f1eaa416410083f910ae214443d8013037e229c4528b6b16c624bc769902500ee3b1264fc7b326991d263a486f513b9237e5398aaf0aee2a549338e5d18951d2608d800f122629145608a81158a2ad44fb8a1304f21bcc4138a6f14b64d4418d82dd118e3144670874911bd30967b885369227046c007870f0de6292455c8a1713f6196413c89931186263c4128a5e8e1f003c41086f88237003c35f891302361bdc292870f13b1046e6128913001e208c41086bf0df2046c2218a4515022b1455a8a2d13ee09fc1be8525158a2aac548926d258a15c44dd89bf125222a45e9888912aa37a4762865d0cbe01cc412883514b6213c13382db2096004c80d81be984b244c007882114922b0455c811b0cb21bdc2928cf914e5244e61289d88e1f34cc41288231c7a0ad45368abd24f6326c54742b59c7a19643878a9914ee2a245318ab3146a3ae41fb841f0a06327c6698e7b1216242448985a312c62d344248675185a1a8c15a90b48e1f1ddc69e8a3d14721c3c5204d3d8eee196471e8d1f13762f4c62994f90d461a9469e94c514ce2884a8c85569a7b24341fb8e9b04fe2222699c82114922ae4539865919f32084542950f152a24c42b98c151046499a612c11b05de4f4249ec5f3228d1c3e8d494468237003c41086bf0e1e24f408d8825104614940bc4af5844e0a9a08dcacf26da046a49ec70f001e208c292893d1042144c41282e30d7e309488d814315e9309651e8a4d1486279c5208a47146e17cc133872508252bd64e58af513fe27d44fc8c9d0e4a2ede4dd896516912bd64eb8af5169f2b2c3928d23172e2d2257acc9d137a328c62389438e4a276a49ec00f104a1c3c41086bf14922b3c52f936d193a26ec629949502ea2d5c8db87b5020e1494041470f801e208435f8525104a1f84411893d0e1e05e60bc8a4d1486279c50e92c9146d05e60bc831f95522acc4f98a292592295a0bcc6bf169e2edc57a8179063e1ddc4a190e914490c7e1338a35261633f416d831d063e23544698ca3045e23c49028ccc92871ddc2f98942976f27fc4fa89e50eee327432c8e1e82f32bd40bc8a992592289257acabd24f628ac46bc27f02fe137616d8c5a82f31c8c35f86590e721cdc0bc817f19fa252446a88d706320c7c4b989550ffe34a46128c610b462bfc94384dd1cd105e632c8a3514461ddc6d28c9d0be615c48da8cb51376) (q (ReplayFast.packedGroup 6 0x314c4448ca30cc6199466189e90d9205fc16286a900ea01cc2a8841f084a3b8c41a90c904ba24842e085050f9132ae00781d700220c9440e88291d32330c95d8da520da28b456089f704fe446447788ed1e0e2d8c655506d9b0e369419090970a5a14ac83691830e46548c34450979b4a1f6c13f92af13ca1ddc1339081193941b63b687771e0e2344a9b502f8b062e4a7fec77723053a667bd8e9926da32748c189bb0e464d6c13f8ca5201d3a6651a8acb27b209fc8174cc382d20bbc83a432593923a641928cc3138a27849d28056864b330c74c801103ae45a41928a45146e29345018a1d06e63ff2192c58726760c9452d8a5f14a2287c5028a631d4e369468f884b137626e42e185c116fe2374820cfb5222e214c650c881115e3282192c9d9267645a4317800f0b0e0c948208a17143628043bb8949193a460c9fe89e313761c8c39d873d0b862224344852b10a6198c332815d22f60032820d16913c20db44e38ffd85ae030c46988890d3a413a192d33b1512282451193b3150a1ddc42582d70186460c25988c70e7a0c927bdcac5157e2b049b6872723053a6640e8010998720a40084b6d8e8e1a1c34488b9a62e3c9a17fc9c7042308444e2401193be276445c8e3d00222db417f8a3b14824f7c51e8a4d147229242f98c8696db2db400888b91c7a075c0078cc305fe290451e8a4d0be64d4c5ad94fa85ff003c45c8b6d002224346fe82fe99871d1c3438689262e05ac0b191ae96db22e40088e9b1c7a29049ef8a3d149a4fe42f989ad17a653ea4c8c7470d0e1a2498b816702ba46ba17fce3d14fa29e45448a6527665572008c8b9001e0bfc008890d85c611462c287e68023003c0eb88b91036273c71e899114824f7c51e8a37140628e4524841f0a061b1c5b683e907e61a1c3919021135a26bc4d8890d194625542288c2f002219224c8c00f03ae22e417f881b055e273c71e933b13222a34a638a0f14d62abc20f86c718de2ab42958b4102863ff420f88c717a6222414d8c150ab2198c332805b01ea385a5a9cc150ab203d4aa24991939e16e44c84011999a00424c8c00f03ae22e44e78e3d0b0a1f9c16a8f7b13890bfe45c81d7001e0bfc6618a41146e28e450e881b1492140c3638b6d07d21a2c343814302d21c8c4f382db199a2d4c4568990802309940084cc3939622e44e782ff1036003c2c28b691d32075c71e8cc307d2268eaa4868a85ff22e40eb800f05fe28dc5018a39143a0cc440d8a490d8e2db41f4868b0d0e050c39189a318d540be3308f7ca01f234c44486612a690bfe4e781d710360bfa802c16316813ff64d6926b0e461a1c7fcd3171f7f4eb4816871e9eeb15c42dc8a53143e298c8648bea9987330c45548b99172272474dc9cf1bfb27544e589d113c2327e2dc8c9e9173272440d81d7001e22e47aa933b139e14b42958dfd1d365214824920f0fc63bcc202868529c235f422084749d3737e434583e91d363dd26fec00f283e26b44948f7107d21a2c34382270ed212ec263950d258237f27b8cdf91ffa27527aac2e31cd122e640d81d7001e273c45c895d1ee23d5483582fe9ef7076c7218f749d33509c2dc8e989eeb330c9fc42ff9bf20bfa7b8cc0d0a2e139c45f4f5588ea11dc76c84f1117f3e3c40b48b983ae206c4e7856f0fc622e417fced126763d54823852b0a5a22fc8b4835b05fa0bfc0ea80871ee2205c7fc87a3006e45a445f933b05fe021c4ee8085001e0434006812301b2168438986890d0e05741f48e990b723ff45d893f89ee3204c390871b0b2a3d1c0708f6181fa04827aad169283e26b4444866113b53b464e58367138d22fe45f89b327f23a6e2dc89d4934b29845688acd26724e3c48b41d793be075c41689a513ad3286469827f1a42222417e8ef9026e061416249a59392276465089a503ae20749984ca193b2075c2c189a5001e328440e87e705d20b8c8074ca18cb2075c2c189a5001e207474d8b6919413a6e8b48889135a53bc725c73513b932ce20a84f708d9269641481d684230b5c4e541bb9e0a06ec17f41d783ae207c10843bb94fe282454289a513d908464ef8e9b1da2392c17182ef13b208447688e4b05de0b8c74d83bb14823a6455743bb9d363b4472582e305de0b542928cb30b72272432c8cb322ca54449578321135a26bc4d889b30e6a1b044b288d312aa2124117949f07763bd2659ccb31501392e4eb89d513b2272432c89cf1d36003c7258c6313ba44144e64e4b9d36273c2dc9511135a24a44b28ed1001e1f9c2b78e4b04fe14e402a82ab02861ea47348a309c973a6c4e785b91c965442768ce9b1da2276429289d513ae273c4e586590b723d5450b8a03141626dc39a86c1267626b44d89541227642744b2895522d20fe41f887a905d24b6a7aac5b9139209e46894ed193b23b440078e9b18c6273c4ea89d70b723d544d693a3258e52fa7aac96513ba32e44e64ed193aa27647688ee98cb2275a768ce9b139e16e49fc89ad125225947688ee9149228f45218a030ae21ea414985389dd309e44e24ed18b72344a74dc81b03ad3a2e53f8b351505075e0eb83ed93b2277c4ee83ed13ad25165588aa9155625145594e7b958a2a4493685712a82154c7588dec9be72b449488e289bbf275c11889dc91bf535453f41d78a4a075c41587b3126e237c4ea4cd39112) (ReplayFast.packedGroup 6 0x230c2ac8e1290a321449f94e1393c227743bb91d08ab315645efc81913bd2d4e16b89c692970b5c63582970296384a4a3c76f1505230e2ac882113bd221e4c789c28d2b130428b4693806e33b49e145598ab22722303c7e928162a648b98a528ab3273c7be89d489bf108c62544d18f961a4c3e3436b8cca198c330865906d61cf41328f01135a26bc4d38bd31946236c34a85590aa613447fe860689a3137c26887c68c0f03d430389471296220c41f8ef906d24c0a34ac6950d36434a00ecf01135a2f4c494801d0a723b4c29b883311f20ff420f8b5286d70c6c13c88870b82225c1b588c306da2f7a443c31b04f2329c4d689a712522f4c46d8ed31072221445981eb1df2025c078855686d70c6c13c8897107a214c46188c7110e22bc41988db125e26b40f58ef91dca40641b5489790a6215c419889700b60a5c14d82dd02ad0dae18d87ef115612cc13c93a901e20dac98153a98c0e251c4a58aff107e0da478245bb80ba16ec29c4e298eee38a276bcde902a62bfc7358ed682a71ce40a98b48a52b4c6494a506f9e0241ba962c801258948262b892089aff1c946bf43058e9e0c12058c007016139a62928e688ad70e842b5523d821648f29d2c6c3288d4b9e36492e68a271ecc289508b8692422a80ec6c5203939d626f8e74a5f32fe497c5275900249d22e2c44f27610b7e16f85c4919f0b5c46751e18aea5572058d1e10161321e2bb8c869d9f109476752af8ae24aba89dc6c1227508be360822ea71f0b74a38456b8f4e15aa8f5c1f923d548f6018923ca0b316ec82c504d8ae241329c0c60d2a510e561ca82e482fb1b140be4d45804a35129bec52b27d1494e0059252a4b3198492c51678b4a459a7dec2791f7930a613b8c28a6f715cc60a530b8f4653ca289c6910a2547662ba91d8a4e30ec41084fa789463e9a828c4ef24e1216607c88588acf159c828503387be40ca473c22911cd060657f885315be06044194f7d84f216e47be8c88822b190432485f502294b2627d8640a57b1d3c34452af80ba16ec465517ba21a063c1d092269227044431c8912a2cb17d47aac1110c8506063bd81810d4924f63bd823b0d4916de1ba878d101906be2f98d4280231d1ca33400f8022208c292800f035e2912007d17b00224abc41292bd0b6e4b240078ff9127a06be8bd8011255e20948b292bd0b6e4b240078ff9035e3d549b7493d9476290451e8a39127a290a964ce3d25922b027fcc74f0d0e3fe434441af93ba16144eb930b0fce0ba45fc81ae8b6f003c00892af0b6e4b6c95e882522f627747aa89c926df27649a9cdf9139e27443bb8d1f137627545e98c530eee17cc7628553084a482a2dbd2bd00224abc8bd800f0b6e4cc63a78687080a53844ee89c926624cf63bb89d8a6631d3c343868902860ffc41293310a5a5214824920f05d21f8c4ab84750eca13c476c53319a3e26ec46389c51396271c18d8c6a8b6f4af48b28011104a45ec4eb930b13b20abc4ee89d708861b042db82e913921ddc32c89cf23a2283c5028a0b270217cc1b689bb22022f4c0ba94691d89474613c91d114ae294c2f98e28a61745a44e4945b258a26ec444865913b14b6e3a794930d114b265578a49152a297c539836d2ab94b1e2958b40a5872b14a2086c913fd4abe29292af1eaa27244e8917b0022208c95e936d13b227544e289db0be6198471452bda2ca2782957c9c913a24594008882313c2271c13f92ae8d1f1fec3478edaa55f26444ec529f89761d9a917c16b0d11482e4ec89c713ae1b04a8b90f2a40b295c52e91af149d47466fa8c9ca39f059c34451b7a5862a228d7c725214546a684289daa2f7208400851719b4a27828b2c81900231494008515f96521aa22e2c1690b8a45661e381d2a12f425c36586c713f5425e53986c913d515465198cfd13f90cae5148cfd13e5046e4d78ca31b650046008882d0235075e25d86868237277c00781d70022046c176881f0aa2441484b8a9128162a5454c832b1cd22892195c777147a212c5748329065626ec4dc8c5316fe323c3f68a930e461cec652868910ae27bc0b586c918c23bac9178663001a00e441c50978022046c84b914585da39a289ec6c913e5425e84b800f03ae154485a89cea20b058c83a50d19e0216e42b885f31e26539a85acca113a9425e0088f03903e27825e0c279191243244d692c5178224a44448f031da6198c332883482372724008811b103e20b4173920b003126464ea899113b5046e008882d0235410682189c296db1e047ae89b9100d046e4ef81d7001e15445b6811b1476290451e8ca11499046e2a88b6d02362a44a058a95144a282c54c877728f9046e0eb855116da003c08d8a8115563284562411b83ae15445b6800f0b0e278408d8ca114522abc507877706fa201c4dc88dd16fe26ec193884b0b8617048204ca18ae216e42f990c9275230da08dc58714fa28245118a85270a0c9c5f58777023626ec4dc85bf16fe237488b8ca11e6541b65748a2896db207c00849918be638aa2a8c82b002300444ef432593222db2008c3251eaa075c0088325103a20a40078551148a28dc5268a49143a1ddc1b988071376234c6298cc313ce32ae3648c9382fe0b6c6498c608aa3003c0eb8011064a2074414862f1956296c52f8a5114a6287c5318ea704fe2ba44dd89bd11a6))) (q (q (ReplayFast.packedGroup 6 0x30da17cc00f0bce0be4509881f158a45145228a2d1c3e38ba17cc00f0bce1374412881f10560be451e8a3b1482292452593df149a15c4a1e8fe5228a181e37690b485f3451441289df103e003c2f382f9153228942acc27f1bed0be640f800f1056364441286270bce181c4e787d70d7e1bb4377947f1c7a24dc2ac82f92a0a1ddc64d872328e524de94a8ace8faf42d44f04607928a3ad43eb8a2b04fe37d45f54559aa1e28c44fd8a731cba25bc8d244dd8762003c2f38a031416283c4158a17103e286c3bb8805137626e44df8b7f12aa20945e98a0921a228620bcc00f0bce00742c384dd02f22aac5408a91148a296c50985710ab22b043038627158a24dc6838f31137626e44df89c111a62f4c46e895510923b142a9904d209601c41eb8b85145a01cc46b8ab51d3627dc0bb8f8910720c7442b48d78cbe3e4c41c8853110a0c7477c8d208c0f179c30d861d006e08ac40c8aab0ae2296c9d78ac3298226b44d8892917a6255429c855720964594320803b09f637622acc821103624da0bcc9c909ba198432c87db001e179c00e860711ae189c6838559105e37f40bc92db23922a4c5568acb25c226ec5e98ec500e22e1474d900e9bfb189c68385e714fe2a3c55c8abd14b22aa479889bb17a63b140388b851c51156650d8a090ab254c450a817926623fe246bc819001e179c4e889cf139627544ef88978ae219943318659064216e43f889ad136224a45e98955225e14e49bd85570c8200ec2558e0a8c0f196400785e71036189c68388971042273c72c86e90c0e235c17187b5220a47340d146078c0e2a5a46bc6591cb21ba446b8a571eea298246bc6591cb21ba433087db1dba32946fe8ab31452235c4f94dfda2e215c46fe8ad1146627f47988ecf05b648544dd4edd8e461d1c56491751595396655d8abd14b22aa42dc9172912f2824410855889bb27644e4801d139e225c26e4d13a20a2c4a44bc00f112e189c6838d13138a1ed45c28d898346001c6c44d13912e003c3138d0705d24434589464f97a63b1226ec01d139e193c44b800f0bce344c26e8a0b1532294c54a8a2528ee26ec4698cfd13de3a6c9b744dd803a273c44b800f0bce3b7472c8ab314ae28a44f9846904fe137272ccedd003a003c4e7864f112e271468991710bce161c2b88e5902f24b6c7fe92c30a2651dc76789bb137226fc4698bd318a621544aa95350aa64134211919323a249a64f492e7143d47466c38c91138d464e143828504fe20e44198a1f1232412ca408c1e9ffb2b3ca9b8c5728ed3b7600e89cf0c9e225c4e28d131cb23a6e177800f0c4e05e40b491050352072c81882a69cb3007400789cf0c9e225c2f38e091c534d4c4f04e09959e51dca8789b89a2738a444bc819001e187430d88971a26382450c4d13912e2744007861d0c36179c6898e0985c600dc1d08df39e3a2c4a645cb6b16fe322c72c4d338ae216e445589ad136224a45e9888912aa44bc29c903b050e0a148258e089a27283c5028037267616e42b8822b0fe2344c4d689b1050e0a145e989551783154c58cd1651dc5225e44b89de918731cc62f4897938e09fc4c989d51396269c995464f9036208471445599436283c50c85b91a6514ce86392690fd90dae36091931a450c961718e688143421458c8484803b003c00e8559139220b441180a083772af43a78aca81431f6c30586090c1a18bc2f385870376028401b8ac514b62b0c11593dd22e645d440485c10b8626e45bf88dd1e0a520c0b3c85b116e04da050c5870bce18bc30581bb0fb6182414586590cc202840b3832527e6015c44b89bb0dde2f4c1b58a9726f629d21b5d3f313722dfc4dd88c705160c9c64494ef0e461a1c344931702862d9c14d8ac7152629c42998c9a864b06ec54c8acf14c62b4453b931926f60dac4988b7f21b1059e0b388970dd20c949bc8a930c9e29c244bd37f151e29b4327c8090c972d6c9bd4167957a2b2c37483248143161c2f3862f0c1606ec145835b0fb620a44f093f300ae26ec4dc86f7118e2dfc46e864f0c96225c4ef828b064e53bc39186870d1210141ff814302ce057414d8027001a015405080e0912f199433186590fb60a2c55d937f14b22ae44db83271d123c142e088968d3b1a747cb45598ab22722428c7770d8e2f222acc00f003a182c2f3882d105221444f041bb84f229445448a87063645cc1b691751e6212cc4dc8b7f11ba06ea00ec00f0ab227643ed85e70cb200744618825178228f451d8a41149a4f7c70688050eee20ac5244bc1803a230c41585e717822a6454a8a970eee31dc9e54bc1803a230c32c882b139e0a2c00c82f113ae1bbc5e08ab315624f4485a4bc1851600644eb86ef13be37e44f085b9178126463bb89dc9187272400e86270cc219642f3828b1be6364400c88c30c0e2a3c5498a970dde1d3c95e902d0e35230e00e8df30cb21f6c2f388c3051600646fc89e113ae27743778c9b139a4cc44c84e299bfa277a6f9c01d1042230e74d89de803b207c40c881b139e187430d85e71392161c6fc803713be08ac4e889d50cca198c32c89dd0b723b7479e89cb0222044c00e8dc88ab315644ec482793723cc22acc00f0ab227244e7881f104e179c41288c31efa2abc7148ab291874ce46f948279392209c46189ce9c272f846c948c393aa3df44ef45599392) (ReplayFast.packedGroup 6 0x7a46bd80010d4a2f3ca72444d89f61dbc36086590ae22b7c6e488b111ea017482c85bb15f63e9c492870d169a35ec2264dd9806e0e7c710402d8a0e05e42c389cf1bb22a3c52c8aa924f22ae42b88331168a337c55b9021198a26b401687f4968b38245a2402d95722adca1089af1362328c4be895522ca00b25a2cb2d1c4200dc24ac49501563f32016cbd3156a4a245a28889005a17c413d8df69bb3141c4e789d913ba1cd46ec89ad24d537664ea89d10b7224a44b285710b763b4c6ec4e218152387e2969413162112563d181f7261612543904e0989261e846834dfda82600326fbc5531dde3b8a6f9c6590ae21b0465a842512a2262c4dd904d0b6e409442f8eed10a524de4ec8231126e534a646c945158a2a249438a63157a2b3c2dc83310e6a1b043fb89ad12ca24a464695430f512d1655c8ab719be34145a28d9e9bb31cd436094e49b23407c6354d21a2b6495a283c8210a0d24de2b885b9126e3d645d18ee101e6193e32789509a0f2cec5894add859e452416949378b7215c456e8ecf1eb22e8c61b823f16962f32283c81b0f6605e42838a13141628245078a111432286c7ac8ba3186e0d943b68bc11139141e28389de906f0b5c4698bd31f8a413c15f93b50aa5141e4e88937103627844eb87b302f220dc5558a5b280e15c465389ad134e24a43dd8b63171644bc7698ba307ee0dd428348378f6620dc4ea4cd3901220141b28ca18eda372a5f8c27706e60b5c66948378cb217cc41b8f59174630dc1b2876d178314b45d7cdcb16212d2e5d185f3123615c4767865904ee3eb444489930d2e0e0c4a88961294d2b762f985710b72329c4d689a7136224a45e987bb16c6255476985b7178124de40d89e102f229e45408a7d14fe196456e89370a562d2c4dc8b7f24d61c8c296800d298607e41cc845696972e8c61b83650eda14b4a78493794f229f45288a2304ee37d45ed485195124a1c55985b9119624a44639281203e0a5241bc8370662214455689371a8521462dc8ca71236269c4288b630b6d2b7653e8a512a962a0c1988c37126f2f846134837906e295a46fca8915662b4451a8da30b7209dc8b048518b7215c42f98ecf11be09ec13e8507106f214452e45078be615c42dc8ca7135a26c449489551bd244bc41b850691bf264c71589a7289521467ac81ae8d3f12540fc800c8c1729e453e8a51150e288c5448bdb0c0f2f8465343dba9a62a3a142d39b1465059e46f8a88801f2724007860b0c12179c4e286071046059c52d8ac515860db48ba88090e462704424882915823dec2958b67092211f40b489f7169644645164167864a0a14414800f0bce24dc30593f3137223745bf87db0c1218348b889cf07b6294c54b80371156431c19090d91e0a08ac2e0816705f90f6e2f3860b27e626ec5e986610c124dec1ed89df22e2179c9f989b911ba2dfc4dd8bd311a61f6c78288510cca198c50f8a5f0d3e01cc419883920de17042e188568d3f157434f82c490a323745bf87db1e0a22ac863832121b23c1c2e082fd0f6208ac0b343db94e2297456486ed1d310a1649b800f0c1618242f3882927e626ec4dc8bd318a62dfc14282e30fae0f6c56e937b14a62a5c54a8321218e3564391885115252b765398a75149e0c848638d590e4629c4428d2f7262e2d9a1edca79150a214453242859052003c2f389370c164fcc4dd88d30c12273c1428a53152e28948ba8cfd0e4627bc3778ca4850b2b749f989bb17a64dec4dc8b7f0ab2543c4ca8a1f1466288414382851156431c86c8f010dda170439188570d0e2d9c41c83e908f20f6a56ed3f313722dfc2ac8a1f14664d6c8634937801e182c4f047d78b062572303c60714b61f5c4118ac28faf2ad4007860b158a179c8ba873510522b02303c9c51046003c305860715322a3c41494d28c0f003c30585e70c0e1f6c32c928914b22aec55e832122ea0db479887231372237417e81d50b361c7a303c9cf001e182c304860d0bce18bc41486070fae4fcc4dd89bd17a62224651937b050e0a1449b8a61157629d45669339134a1b042c1842508462e4c41a89fd1242099c69187c90e6e141249bd3f313722dfc4dd8bd3126e25d69cc8a58926f0b8c01b832122ea4b743918df30a56094412a8b57272201c48bb85570ade2e4c9ba47d7801e182c5688abd159e3c942c18b932ab5181e70486070ab228cc1188a2a8c0f298c5688abd146a0c8439a827f12e913762dc8b6b16fe2fc489742f982d244140d4c1d3039e09140d440a18e4a1dbc590897d045e3b240504179803a003c2f3817905f21f6c41284dd0c0e2aac5408a91275e2b0c2b8881f158a1f5c5b58b7f0cde44bc87e8ab507d238823ebc93113723b1471781c91011181e0bc882513be00740bc82f909ba1f5c8a2881f0cc219643038a3d1476290449b8a428c0f207c0078d91104a189c33085e71dd2181c54c8a9528162a4c3bb918f0e463fec5b3950515ba1c6c248902d08f9181e4e7800f0bce24dc5598a291b2626ec5e9937b0c0e29aa49bc00f1b22189c2f38571175e24dca998777193650cc650947328fe1c8ca824baf9b22189c17686ed220a328456591cd175e36d46bc862b06a2042c07f83ca8faf20ac0bc44dd85f2209400785e71426282c5048a0f2a6220ac50c8571142e16e46438a070dda432440f8a1b1d9a)) (q (ReplayFast.packedGroup 6 0x465418881f3075a00cc24c92c0919700840b58b42913b012ca3047b9991626e23c5c6e905c6344a34dc179002207a4417463d84ce104a2ccca6315a22b3c5658a3513fe4c2428986c925ce25b462343ef80220fbc37487472a921a221f7c01102f208f4589432d8dde330a11ec16303f251b43a98751232907a61a58819037624e40f487f90ba651bca0041e9869623945c0875f0ec2028c8ca8b89197a07cc1d6810b0066338a0ddc74f28de02b634680ad0d1106e62cc8312802300444e8414d8d8e0cb2008c01113b103ce13d8e0a805b168c1db83bd063218f45ee87fe802327540bc802d029a06e44e780f314c22814008881b168a297c3b78a5c802315c43b6866d14c617cc3c687811d4e3a8c52e87470022244c7cc87190e36137401b83e91262038c34f912f0aa600e4492869b1dc609ec4c940f382f200b40a681b9139e06ec4ef874502f21db4336876f01e607a450a84951636125440b839f17e200da0f4c7790ef616e42b8876d066209dc16b92af03d224a44698bd30ae23f148978277066216e416b88cb00b64abc43188fd047a179c40b8365209e060c1f7873d1aca3f9c810423d8b7215c4643903b07fa12c411e41e986621dec4788951135a40843dc87b70e7a1cec1db864115fe3bda079c76f02f21db40798a1503d22802079c5b90ae21e2c4948ed30f162f4c3bc877b0eda03cc2ab85e7242e271a079c33119b204448b280f3129e25645bf8849217240823c5c7790ef625444d6916520421edc39e873b0c92044c58041e987362f020ddc9cf02f200b40a681bb13c21db43c5878d03d2227476687470e321c6c296869e83d317cc2dc8571194e26b44d389b112522f4c5b189551da63b145ec916519b106ee0bc802d029a277c0dcc76d104220640dd8acf26da1d3c0dc41bb903220843b6866d0ede1ddc28981bb037307a438c871b262e07c40fc8b14829b273c0bc814d135a26ec0dc8a5715f629842dc8c3714c62d1452e881b191e297a5f8c4931a0d2bee52b8819186e298a0f4c74f10321bb495e8687080a51145859490837306e44ea41bf9bc207f20dcc17915f620640df814d135a262c4e781b913c6211c50c87b30d92311c2dc93470e4607a20dccafb029a26b40dc89ce95f705344f089bb186d2be636489c292d717cc4f041bf837e2712456c503115906fe4e7814d137626b40df49698be646ca456d03d0f9106fe0dc89e10be620341b9896a837320644ef83310b721fc20a6c9cb138a27544e788ad029a00b433681bf037111362119486837311344f089c30be606e20dfc9cf029a15c45e988d313c217cc2a9842508462bec4b5414d938a20644ef88ad005a273c4ea8929225e0fa40a686bf0d92270c4b5833112d105362b889290b723b4c89785bb066219b457c81bf18a62fc446389c31dd620cc705885317921f6c0a64bf188460f4c3514af987d21bbc4b4896ba55a271a4b4c8c71c8231aa456c9cf005a1d144568a0f142e286c2b886e9104228642dc90c9186d244e3748f2a9217277c484c82113b922c605183168d3b09dc16b869d17e122b64e7874513ba20844ea89df089b16e422689e0908f206c50b474590362772350c277111118c653e8e3d14ca5154617903d022217d4323450793da0b74511944d04ee3e5a1fdc5bf0b7a40f211ec5010b7a1904639902083d312546be8dd8837f1cec28085bd0f8634b4810402d938a00b44eb41b984ce1b2416e90590ae2231c5e98c530aa63bac2118805137a26fc4e08ca312aa21243e487c5209a06e485b90f7029a0dd413e89128373216c429897f10661d1413e8e2a805b272c4e889d913aa0fec4e788b1005a05e428381b90be61ddc82c9147037e37ca0dcc23d088606e20dfc9c305ba099c0df41b98ae20bd42c389ff05ba099c0df88f112a2262c0f481b90be217d4350877b15be18c439b87390f6e39aca4e8afe8c63099c16e85710d8219646348ccd12c225a431886391326211c1df82910a711a8613382dd0d822f3c3e487230c720efc1de831906ca1ffc6a08af9161d06e616e8267037e25440a886c10ae24164484877b0ef206e46348f5702a61edc57f94370c8d06e64b0896b125e22b42a986a10371242682c82dd04ce06fc4c581510cb21b042b88bcf1cfa32d439c842315fe214c4278909114e52b2484c99504d2305a0dfc1510d8215c44b2892911523b5c87a81be847b1964360857114ee451c63385f10bea242c484896316d62d3476b8c2d047a4e92633c41f22a9141e4e783fb1162141c4f085f30eee319a0f4c51303d217cc633d0591be507a6360898b0a2639f44bd86590ae22b2c39281e88a0f2f4c4f08ec50eee01c45e985710cb21b046298b5d0d4643cc0ba8c3d18a6482a1fdc50713b90f3e3bb8bcf0e721cdc13382dd0d8219644b288a918a619e4759891729623bac1e783fb11f223fc42f8833003e0ddc13e832f17312f3e6338c6895f709dc1b982d7192124de3b785031f0e1b1c63d48b1903200b2386c25f0f8900b62838179005a284c5058a09141e28145088a19142e08c450d8b451426285c36085b90ae228549a390451de2032a016c50702f20bd401689df128a32349cb89370b722ad45478a59263611366538be1186d00b601689de83d31f143e1826504be13ec22685f520b232d442d801f084622dc48e84850e1a) (ReplayFast.packedGroup 6 0x17439e8df0879b028c7a3431f93c207244ea86ef0ae216e48648991186d083e3a894bc839300440d7c82513bd046e1c582e70a5614b4166800d1a9a52d41a28f46802300444e840a182d24a82021c929111214dc14182811f810046008811b07de028441083cd00862a0453e8a7f15062a1c4f6881b0d8a2a248c481af05c6526c4dc40438142206c1e6811b014220843d983ef008607241078a5b156a2b1455f84851459083e0e4893b13ae16e410787ed134e2d8c4f085f3035e3522107c72b1b4617cc7ac8d4883932b449768c2c80870044050882107de0f3408d87b302f20bd4171804315562b1456194070ae20722021c2e3041e0abc2c3804315662ab455889f30d8a4b62021c20f25120a2c2b8831f008616e4aa087ed135a24a4897853907e2015401f8999024a0a22107caa90ae2083a1e6c11b0022028441083ef2512206c1e68a8114fa294453f8a892a962a0c54385f3186e1cac10289bb137216f42df896518a62dfc42a93a50fde5284745831910ae4a8447e8143040e19ea1e6d2ad0236028441083ef079a296c55a8ac5157e28b45618485a80e49b4395918c879b0044050882107de4ab4177811b0f6605e417a8587090a295c5548ab3155a28a455883730f021cac4038b6d13720a0c1408b7f0fda1fbc86c94a10b820c6442b852d23fe20e41e6800c890b4a242b8820f0b6e1cb42dc954119161fb4498894f137226b44d78965125225f46f4912f0a720fc402a803f0556050c33b853514c62b2c51a9165050220e448c8485166a1e0c3c28862890b12147d38b588e5b15c45308ad125222b245198bdb25da3b3c71589bb137224a45e988551bd2154c3848423090a417c48c45b78ae2083c18f85b71b461cac2dc85f30f7235222dbc57114c22b449488ac917b638ac397872d137626e44df8bd312aa154c825842320be215a0e4cc8b126226e476281c9174514d687c8697186d010e568929115924bb471581af137626e45e988551d8a154c3858043084604d4144431f841e0c7c556872b15610c7e107928905160c7c6d1872b0e7e1d042dc85f314ba322c48d8f591262253c2db94b70aa50c7e5308ad125222b249768ecf100a38ac397872d137626e44df8bd310aa255476285532096010c211885710a6219448a8135183d083e5548abd15764a8c2dc87b9186d028608d83ef251205e42c3831f10320ebc3ca80a11502294453f8a8515062a1c4f686c10ede0dac6918a2313120e6c10740a18f2a0fbc08d831f1032305c05083af25122ae45608a5f155e2b34a138ac7146227ec2b88ccf0d8a05fc4d689b12a82314c4aa82830502496458c86a68143305c3ca83ef02360c7c40c83af2512161c6fc853501422aac52d8ab5145a2b0c9c38333066a0fe41f888532a820a0c140883281434a243c58b2f19221b045ae89db0ede323c66283b3135a26bc4d883f109f6314c050895522ca49a2648ca61159228cc4fe876f06d52d762dc8c9114651e2e5548a2b13ea2aec55b92e70b72506229ac9d9075e2fc43c592890d82503c29a83f1165e1b044ef87f7135a26bc4d88bd318a625545ae89db24d245940504bf1956a29644fa8abb156e1b2497d478ba5121fd43c58bf1165f295c5978a2906d627ca5f8c57117e2324429c892512522d344d687f715924b9c4fe4c91a9fe16e43b78a6106d627f260bc79502f2004418f82e3223a38b40088179063e0e6c5c282e3223a1e5408d8999034601247f9478b8f162aaa41dd2fd15991fd655487f515751e5600889cf0f2a20ec8ff479580220bbc1f781790f2a20ee4ea801107de046c18f8819075e0c644eb94050e8a2764177883b0dee305c634c76f13b5305e36089df0fee26b44d7896518a6328c3d490f3229e1f1241dc6c122d615c460b883b14e2526c3b7894f22ca032a57dc28310710c7e18f882e913b34b4691431f913a046c1f7928902f200441a591ff15f631ec63488e5063e1c8c5628a63159e28d44ff851306d531a600385d3161e057c861431f823622740088179069647fc57d831f0be60fbc8db857118f6002c003928911ca1c8c68c90c30286057c09e9195253e421c26284c106ca4b041d68c91006a26ec220896517a631a433b86bf20d211b244ec89d105d16662cc8ac4992317cc4064c8d94a229fc5428a89150635fc4f64c698aa619dc72e86c10d9a29ba44ec52d02f200441a583ef0236227463480a3218605bc113859711c90c7e555831f155d31ee55a8ab9157a27d436492d2901b4db44064c69a8c20c5401280212222513a44ec17906960bbc3cad2a10552059444e43ef82f200441f78b130f2707e43ca925f0f2600dc054831529a241da633c39900f62e12616cac314c22aec56889fd21d228ca3cac79503ee497a1f7c3ef168a05e20b3c16715010fbe0bc801102362c4c1f7882e8c0b4b7c56843ef83f2001c1a5908723fe0c540518aed21864d84a67411b87de206c08d41e98eb634aa08dc17900220fbc5a281e90a5a2c4c0b18bdd0dda51fc34687230c0a2f0486189d50236305c5614bc180462f0208dc5b90632046c3fb4c17959a29d449b8ac897e31fd45194bdd8d121a2c262944f178300843b44afb864a0042302ca81150a1814543478b8fea2b0a34dc16329b10fbe0bc801107de1a6c374878b11962c4c00581631686008c9a283490146)))) (q (q (ReplayFast.packedGroup 6 0x378418b8717162937f691f8dfc99bf1a2c11386868ca300444118ee1015218bc2c3865102ce0a140638ef719be4a2477c936d1e564b743f683190b4614b4227948d091a008c0068311062a04f41b290c3100e26ec4b2888904ee4542795c9ad134e314c5b18be726093be656292e522a62af25f3d36d17cd3bc60548ef1089d3bde328803300621ec400888231c42498429580a90a5a4b04908869f23d60c52063cac31576454c0634285946a0a145164d6b84ee0b5c08d40c7818e2b0a328c01110463b840548d6b1e5619441b280fd13c2272c9b68807137626e46298b7f265e3be4960948d1dee12d47c54651815214b4042810d0ca2113ca469317091a12ec0068317027a1a32795c01110463b8401980310f6202a42958eed034e38841b29211047b272c4f081f9047a1c6c18a81410e460c640a189df0fde26b44d388c716c6201c7668f2598d6271a776c52b0dde2d040ae92109ad7004441180a91dda27849b68d6b06ca03f44e58807137626e46298b7f265e3be477892c09df3168c2e6934f194e1fc4296806d24ee0c640b582ac9ad7208c77080a90a5a021408681190a560c5c6f0800d269e009c09e844f097635aa77bc0a9089e523498b81d69ddb00cc01887b1041e3bb408c8f4729da009a778c657096a5232776c03300621ec410785150cae17349a78f4729d93b86054803107322b7418b8de10a5a0c449a7852b2646003434f813f291a1ed40118362913b28cc50f8a3113ca4fb444e87f697e30ebc5f88ab8936f26dc9d14edd9426286c50c918b14213b5e01180210ed53b266298c609d8b49fc3f64eb5aa962a02263c4c70ed13ace2be8f809d475424561432b94820cac52b4551949615445304e9b93b2350c4ed4e418b72390274cd4cd06293a2e52889ed1f962822735ce6b14d93a2655589f30d96518a73dcac314c227f453a92ed159228cc3658c6106e64c82735ca6f2a9a27ac8748a2098b32b0c53089fd14ea1b2c62c4e598fe21fbca7f872b24f13906a2591bf14b21fb4653944b0e562842717d37328522022716c9cd0aee273a714c5b914c13826a0189ce9bef272c4e28ca713bd37ce5198ca7140137c623a8473097a145a6ecd539149135f615f8ddb27b535ee37782ef05f1344e5548aaf14d630645564d0794a21e2c5044cc385d23e02008c525002132d684b8ac113ee1b4c5374c91949e429c52e4c599592286456189fd271e28ca616ca57155e2ac45569421141d30865648a1914c22b3492389fc983f276c60bc37316312db64c88abe96bb50fc5424b4f958a298c55e8acf13fe2b2c28986c1248e2d3c50d814326952d6652d8cb114b92d2e39187fb23092d165fc8aa915722adc53689f5188626d47ed4b2f872e452a58cd3211871264656089f70e4a348a4b3cabf21d227e247ec2d705b6278a432ca01145e287c518924713c920363ff84c916151e5652f920514b11c3e3878a168f170b5c6104785945628bc3928a308e5f2034a14880d1a86244231eca2f143e28c431e89e488031a1c3ff840116151cb62e98b0f1702473a33dc22502e516fe0fc935f20f61c6c166849304aa1ec22dbc22702e514d663c9476890b09240e843ef84520d8a1c6cca713950a4e0dc9362802300444e841c998b2201a08dc1b10fe10046008811a82f309dc4e340119056004208dc011103e0a4c00882ed02f20d041548055023620940e48167128a15c455a8ac11586501c39a8539176243f20e4c11b00220a4c4128167128a15c4176817906820aa402a8d3b02860a2c1d882f5039216e429c8925125624a45b18b21135a0e1c3d487ed0e7e499c4d685b90fe21fb42b88d1723bd0e1e55e931b186d0a4e008881f02360e1c9448535075e0e344a2816713be550424285b90fda26b44d3896516c60fbc50d8abd159e0a4c36086768a6b2094008438782f22d1408d8011104a25140b389df02f20e1c4f085b90ae214d45098ab5158228b413b87350cde43f4498894f137226b44948e7a8a6b16e49cd85351572285c7ac8b4b186d14d62f985b90eee08c461b8a1104ee38321c3c825128a0ec417a82af07160b9c5d490d700e2127c4f085b90ae217cc762893117a62dfc4a889bb1a2e43f43f88643186e2e8c8ef8ff7047e0e1a08dc011023605e4aa48d3a890b15c42dc8539124a24a45b189ad0fda4c241f7c5f317750c7e2dc85f32ab2202208dc0111056004440f811b002220941c6831f139d0e365558ac1158a2afc561940712cd0c7e008882502360c7c5078aaf15662ab455883ef071a28a21f7c7270cc209dc5b68e2b111245841c283830c0226b42e085c328550e36008882515622ab40bc838b05ce0b340ba852d0a5600340c78d4d13e60c643648d5919064efa18fc9e10ae219b49b685f3100a26ec4dc892916fe277c2dc931d268e14e41488e0c823705e45a289cf13b200440bc820f23e2477418f81c9002205e408d8365071e0e341f78a1b15664a1c5678a3513fe00dc2dc827705b205fc26582bd242a23444d68b6b132a1fb47448fb51da6198c332952a87df05e4008838d071e0d9418f811b07de4b145078a2913e600dc4dd827705b2132c90a420f841e2c4a1f7c1c900220ec40bc83ef06ca2c4ca5a83cd28250fbe2f985b90ae24b148f089bb137226fc864892917a62dfc4aa86ed0a723b1487e8a0714e6) (q (ReplayFast.packedGroup 6 0x6341d64ee18c1a03f47784ddf9bfa26e45bf9364969f06345a74bcf9df22782232cb1302ba11925a7c20f002208f41b2811d1046277c1d680330c1a02a429587b10b7e1c8c3a9934f089e4844a3c871702ba0c640a0817513c21fbc4d689a711a62d8c4038ecd1d4e2c6682789c68b7f4d849a78dde823b08f41b28011003a160c6618823023a16fc5e78b4e8b7f0e641cb803706ca14ac24985bf0a5a2c4c16390830a1707e42db8140823b004400e88230b06330c00a823d072e0e641b286ed0fae0b1c7708b19023a2b145678a63143627fc98485131f81047600a8dfd13722dfc28587ed0b4600dc304850d08ea195c274811d0b412c665618ad1159a2b2401b89fd0a1a1b2423a841516313b86295852d1dc23bca7e0c6c91fd93b8601b800d092607e40a0868520f52f3e1d7936d1f823b822dfc49316262cec2df876d0e463b847e08ac5159e298c55e8a1b179e27fa7e0c807137226f45bf8ca30fde4ad47ab83310b8e285a7abd39914b53b865618abb159a298450c8bcf13f937d613b8df499eb004441183ec847b0044411823d07d922c658a89e0847b004400e86ed104633d411e852d116108f667a801110460074376823d1dc2069c2968f569dc314b44118ee10b06020c56e937d023a165c2ce850d0cad08f611e801099eb33d40c6c52d006200d4295800d031a05749584fa793722dfc4e58ae513893e2e5099423157d33d600e801110461bb411e8b1319ea05745e08f7b0d163534202820b004d33d667a8b129ef72f041f7423d9c4200dc304823c916317340f9830f062e22c405183ef0d11173672b83ff001908f624983cd0b9a08f49a74f579f163e9c7ab83ff080a1a147bd800c9eaf3d5c3454fa79eae1a227c5cf8b0d161a1c5e0945e9f170ffc202800d11621a247bdc20b0ed122c64ab88b128bd3dd63bb81c8803b0044414801c9eaf255c1874f2ba0ee0c1c47384bb0b4102ae188830f014602ac88890c29df3202477bcbe10fdd39ee113944e9bbf02a4296844f291a1a7c38d422184de085c110830e99ab3e5c4e54cb9818e0c5a62cc031006a093c8628317061e0734051945e8ca3002c72b40c78a5a07cc588401d8022031c007c01d105a003a063c011105a031a285c9db0e4e277211ec1f11e8e1c7a063c50b002208f42f3862f0b0e208c0b380c7162a2b1454c930d14ee2b3c55e8c15212a32e2285c011104608f430685e7002e335462c89cf13c24db45dd89bb17a6314c2858d7b196a4a4ca2c9375278a276464d929a8a1727845dd89b916fe277c28586510fd627746ac89da8ca32eec4dd89b918a62dfc3284cd5802208f430686090ace48fc9be4c598a5614b42ce859b001a2cec7e79412960f337c5838686847b0044416823c87b70f6c5484b159bbe27621e6c52b0a5a420c1e685a08ca33d5c982450b8a1633546fe94292396244462c8c8e8a172a5c5618ad1159a29d45308ac9162a28ca11ec6510022208c3178587047a059c063850b050a39ec1d78ef91e564b7418c8c171eea37f44dd8c5316264c148ff8e6b196a31ec1fb93c89cf70a142c3862f02ce031c295852d001a07e473d8fcf075a1c848f5859f1d3139ee296852b2826372c6a0859f0eda0c6484187231f161fbc4d38b63100e305ea1491cb06e63dea285c587002218bc411823d02ce031c3288e7b0bc20ebc77c852b0a5a00342858365064a3dd2285c52d182e167c2cb850a982f305c18b450b8a5610fc296936d0b42028c77b936909ee142c01381ed061e0c6411292dd041626b44d78175031e314c6518cb50f8652527ccd01505a53e1e80a82ce9cf7161c008862f104608f40b380c70a5614b400681f91cf60d9491f849321061c84391876d1f160c947c34f8b958a2a6453b916d15793e1e40389bb137225945bf915115ca25d64ba8a5a9ef708c452c4e7b8a5a0034a098d410146167c841832507dd08f6008823d269e17242958597162607b40b0831511ce11f26fed36d100d33564dd89b918a62dfc982932f194e49da62cc9ad1e56314c5128f87144108f60088823047a19446fe8365162639ec1d692d502c6057465a8cd526da31647ba8807264e4d6c4dd872711a62afc52e869d142939ee00888230a5a0d94589852b087e178491f8e7b0146167c18393690a16102c013816119be430c23e86bf0dde1c8c7ba8a6326ce2b441988a1a9eeb4db440389bb1372314c5bf9305265e3d5e57292769cf714b441185a1262e13842448e7b004207b40b0831508fa513c1f74e7b804e1da4343868d1f1604f406b83149bfb14ac21f852d047a17843288011104637f40068f570146167c73d830f03da07cc01380370a164da273dc52b063239ec1b1945f07de009423e4e7b865a058c65a92c728fe1a3439193671cf63e647ba8ac1145a3dec55f4f9994be287c52e8f7b9e5635627bace7b196a3dd479587ee9eeb28c4a3d89e49cf72b0c56486611cf53d5e2d08de1062e4c5c0f9813d006e1a3424487689bfb14ac21f852d002237f4051859f16223bdc9b4850b004e102c0f68161061e08a43464ef7a02a4f326fec52d062e2c4c60bc1f301062b7258ac41f0d8e305a11ec011047a17349a78f47297108f6296852b047a028c2cf8f47210508f6008820f0a56102c2968651104616842498dfd162a0d9492d8fcf047a2c4a58ad4132956) (ReplayFast.packedGroup 6 0x3c2e985a30526181429683af25c64a643f68d53135e269c4be8b630ce610d4006859706220c5c6c281d5027e1ed493a9267298a331c7dd8a828ce706e4302800f05264b8c94c83af0b461fb44d78ca30a5a14ac0068b370b2e2fe418883170632075409f86bd0eda47a472842939ace0a4c69045d38b6e06e4007852d175e14ac006840f0ba61d8c3399069243a13a42649077216541a697192990ec60ebc0078b3721462fe4055831920ee396424484c9135e269c27b8ca316c649d493387c317ba1dc4a2146738372003c2db8baf25c64a646a98763075e14ac207852d001a19cc90e84e909921684051802703da0c3c18c945f1cb2082c4d38191033a2d8c97c927520d2531440183f7191919ce97192991aa60ebc0078b3721462fe431e90691d9609dc93589ad25f22594444865b0ce62a0c85cc67d14e141a61d78bf90c7a4a646a9947316ba1e541fb8373273e201a2e9c00f0b6e2ebc29681b9001a103c834921d09d220342e9834b216747fc05545d38e4642cc35f86e50d621f8416689db0ba61f6c85a90b704ee18f451a50b7941e285c5048a071d9646ba31eca25145217cc31e50b5942209dc51550b388021fec6a650698a5a00340dc800f166e41a41a580aaa0d316dc296800f175e00348518b370372103c834876d09da139c406872313b6174c3ed8b4b10aa26244ee85c704ee2f9a834c5b70a5a003c5d7800d21462cdc0dc86bd02ea2d164ed89dd1396361c4f08771168a1c9483450a39876346c2769322a12b286c841cacb13fe491c55e506996ba1e545a2886506e607244038277137a283c50b89e3140e28546518e5e968b49ec5a24baf8a5a1e745d750459b86276a305c60b141140be7109017006d16de2db882e97d31ae435a82530f5d031e007800d081e3d443d78cb9018e4ef4051859f061e13245f450258a5a003c710852b001a3fce7f98dcaa01f10ec7fed3b71fe71e7c01b45b78c0a16da75fc77115052f7675f8ab297870dcc0e445b797ba06e4007852d178616dc371852b001a115c3d780c7277a0c3c1a6908702e5115e35b819b027e115c01b45b7801e2f0c2968bdd03721464295843b081e00347a887af1972031c9de859f101a421c2db4f518d7a4edc09f84569ddb30ec68d8ff30f5d174e2e98ead93b639ee75689e08ba7272c4ea89db13c227743a48be717b6275c7a889ba852717445858b0f0ba62bb40f8829297bb003c5f886e50a5a14ac0068b370322105435b876d1bf2272c4ea89c713c22f744e84ddf951e2af45ee8a2a998329e453e8a8914462f762f98bdc99431f9c22f81d0978749943aa84910ffe2f0c2d04c178eae1ffa5f8c2e91a491e5652c8a5d0cb61e525f3ca23145228845178a2b0cb6428a5eecbd512d12cbe8aa8a7093232a3c55e927b0aa5259e35c90c50d6922e621d8b37001906e629281b9105d1ff636b952317b91cb61f1800c8d3f10ec2e68b408373003c36b81b9006600d4200844f086247bc273869f20ce10145898b0b1a991a7e0c88b1288cb13b427486b4889f14b42959485258d100635b84f10d7106e600786d70802119422781bb0371113e36b860503ae028c5c08687089e1ffa0dcc74f257a1a7c3fe895703721c7a232c72d0d3e075c05484648d3f1d3c6af8687089f10145854401801e1b5c7768605080206ec2274605a8ae2c3a200c52d03ae028c5c086890d0e100497785cda90a1ae20ebc5a119c612dc0eb444f8e9e4af445c8686801f003c40e8010879b0ebc94487f719822fc2107d271138d063600e8036823b5534537401d85d22cba007c5250022003c008882d002220a4008811d031a0f342e68365041e00744118cf50b320a1463d936d1bfa3d5c4de896719462644126c23121d227ea00ec01d023a0f342e68ddf041f0044411820f0c0a093483b876b0042537c73d424d8b9212442278fcf075a0934390420f841e18143a9934f232a07dc38b844f0759181695f936129760eb49a7852d0d3e113a2e6c3cd031a04742e680ab06320d2c83b82850c0a305c63d92dd134e2d8c2cc8be71ead305e30282850a5a3ff43918c17158a2b3c5318abd13fe19641b5876d175d305e1428c170fde269c2958b63001a32844034ffd8a5a52f458845cd823a00742e68dde9ff7005423b4ff795823f345634fe594ba3e2c4fc4fcd8cc21c2a7c5c6c9188d377e376852d0022208c589816317b933d65618ad1159a29844fe8a3315922f9c62a92e68b9b083ca5543cd864a047211ecad115762b3453089fd1afe2b220c6c11d002240bc00e411d99ea047411e8365002200742c186ed1046063477885bf079a377c6fe85a3137626e49938ee111a62dfc1d68f8b006a09347e687ef063242cc2e6800b25aa110474c81610146009c287840508d93f369ad919d0e4e1a7452e45bf958a2b3c5318a35143627fc198826702fe233a1e6c365079a4afc3918f4701463a6418c87ef135a269c4d988c716c6212458988070fae4b547668ea705aa050c7e643cd841e0d941d681a700661834054852b0f6216fc3918753269e0f34a3c92110e2e0c643eb81410fde0b540a189ad134e26cc4638b631092201c7668ea71f9b31ac7e38a3104ce2792778cac315a229845198a1913fa4ce447e8277169f05fc0e4418d8022208c00e811d047a0d942c189df169e27846ef85a31dc2))) (q (q (ReplayFast.packedGroup 6 0x201c4ed84bf13721cac32d94248fa31b7435b86b903d21a2c23e84590fa20732428cd8519c61e4e0118d828c172c4c0f78821001e1b7408f83650f261e4473881f91b722ff435b84150e36028c208923f02ea06443918747062a0e3c18c85250c162a245598a63143628d45688abd11fa09dc2dc88512755182e626860b168a15bc79a82d5192a1fb477c89ad1366234c4248baf0be618dc1dc8a52992b2ac42b88a96968b2d143f68ef9135a49ec49488c711a614e429b8baf0be628945058d9114a52ebe52b8baf14512d165a28a96989b502c6268ab1150e15c45a24c4d8fde3be49f689ad11a617cc52b8bafa09e283a5a2d291146628645308553189a413a4b4ca591bbe2aa246fca1b15962af432d88de83df07bc08f8365001e2c4c0058baf168a0e2c2928bfd192a1b9436b86e3285e1d8c22e89691a76057c09d813d062a46542cf8597204932560078bfd0a4a00d40198401032204ec69d8cb912d210c45fb876d09ce419c1f48c9492d34b8c4b49299284e53fc9f68d530cb61dc44038df5216d32e6292800f258e1a2c8f783e90eda32566fc9083100e26ec49489df1ee2273a5fec49317f9300632d8771044125a61d792e32532354c3f689a725f22d8c4b4880710120fdca2e8bdc97fb1e7459d4baf904a2d1608f8b13001e149400381ef006a00cc1d6819d08021f848244b3f89da13a461d4b2f83da0c520f7c11f29ba07bc0078b2f0dae1b8c372811f1626002c0038365167e17441d792e32532149471e843b1aa632349db86bd015204fc18a83191cb23be44d69267298a259449483f718324fba59fc00f165e1b8c36b86e51626002c003811f03f2149480780a9062a47ac3578141044a05cc79594ba965f047c0f7800f08220e3c417467394c639544ff4605943e28cc9f68df28823259c5cd8b3f0d6d07be08f800f0a5a2c4c005923f0a4a07bc2e884110dca1b5c371843b276e1af41c780a902ea04fc18a834b1689104608f800f162607bc2e886b717360e3c05484108ba309543d74411801e047c589852503de48fc1b28175032204fc18a831906962c2c2e881d70b4211e42088acf14c6286c51a867313fd1046208860496474b3c4324b05a0d228ba208c9dd13b61dc4392865b04431c24a45880683df46ec0f781f90ffe2c1418a411f8a4a047c410852d001e1b742088033006a1e5c2008bf70d6a10d40068dcb0322067409f8d4d062e028c4158319082a1b741108d0f0e461d745918a89156629dc4ff8ad1157a16e41fb8bfd1b392c8e71e84bf1cb226b44d3892917a62d8c4c88b2313aa16e487c853707ee299a591ca7914fa29445ed8a228feb38f422785390a760fdca3a44bfa5222ac454b8a61146643842a9444f8fea2a3a208c82b104214b400786dd1626302c22b80370f2202a46f08311062e04fc208802301be338a208c36306871ed4149c0851645047e292811e83732ab45638b2f156d047e00781b9104a14b41a1915b082200cc01a844f05262c4c25f84010dca1b8c138845d023e50ea25fc00b180220946a6819123e212fc22e85d38862419a22eccb925c5113e01a915b0dae100422784c70d121a1c09d84c303fa40e2227c79d1b96389421a800c88230d0c00781b9104a456c296844f098e1174589800b08221b9437192e3087632e47a8830f049e1eba208c00f104a456c263845d075e2fa422b84150f5e093c18783190822277222ec6d70d121a1c5f483dd098600348f88d5c889f0d0c00781b9104a113c690902e889f40bc3a890d6868706e4007852d104a0d0c0198035175e14ac006844f0ec611742d080a3212a1b8c2188bf70802174c8518b370eda52146a683e91a760c646e18a8915664a1c64a4dc3875e42cc8688d531cb2196c4d6888912ca370c6ca8a170d9e278a868cabb159a28cc4fe942d143142ce5568a93159253fc99f5095904a1d8c971840f0ba61b9465c8d4d061e07b401390258992139c27186bc99734a646a983af06320d0472c89a725f22d8c4b483f714f229f4542911f150525a65338a6b14e6447c53845d3880235348f884c909ce138c35a445d806a13b4232848909d230ec37291f1211e1af2227c52b0a5a003c36b8401290a3534227868b080a47c21a1c1b9104a14b4007852b204a00342e9876312d21b8c5f484570d661ebc12493bd049e32e4187859f068247c41a1845d02e60bc40e849698372209481285d30ec614ac29685190876031a2e9c00f0a5614b4812800d0372209436b869f03ae2fa422b80a3082a1ebc9de824f02c20c3c0138319080a27743438723082327846fc841113be35644d38b631886538c4e8441188222a0a2dbd2dd13bd10465568a9321f22b220dcc5250b6e00d401981b9001e174c371843117ee139c2088b1300162cdc6009066882316dc00780350066174c3718bf709ce1e743b6840102ea10c40dc852d0a5600348518d4d166e0c6483383e9082213144b488e5105d420e5448ab3192b2b3c565927315a125a64b48c95159e42545314c958c0a2194834865b210609dc50b8a05192a278a841cce7132a373446888fd1f2d41a68348a148c0b28ac85a860492d31c3c4b48acf2106298a4b4c70f0f0a09dc30290690cb61c944ca8a95155e297c4dc8968a0d32974563891113f219ce13388ce8c0b296493d88fd18b5174e71e85b70372) (ReplayFast.packedGroup 6 0x2acc9438ad111be182e26e89310aa5181640289b916fe12fc72c87ef0e4639fa25fcc4d097d17265308373146517162a98a248b2f13bc27986b48157010c00780ab0a5a2c4c00585250b3a0cfc018810b28261ebc22b8f831ea10cfe01b81f3062e104412a86e3087636ea160c7ed0fe21cd495a41bf837e0c5a105c249048a1ada0f6c24b049e1ada055c043001e0e4c01a8033162616740ce90ce8087010c4148043105a02aa063c77113b502ae589800b001e010c06382c1006a00cc41185c50dca1b5ca178763041607b419f907701560eb459f82e30b420a9c154815f15a50cfe2448bca83db003c02180c7006600d4589820b0b8a1b8c36b86e50d7e0b0441181ed033a2cfc2d084cb06ca0c2c0a08143047a32342e4833f1d960ebc2cb8acf14c64bac4ff4597991a172419f8ecb075e165c74f8ae5135a259464a45c98b9217966108aba8b930ebc2e48acf14c6286c7f689fe8b93201c4dd89b912ca2dfc96e92b50b2e42c450a45c38e922a522cbc3af13724e7c5bf83f715ca293a265c19d06131f8416641ed801e010c0638033006a2c4c10588230582171436b8763001650bc37186e50a4a132c1d6859703da19ec0a083090b4213a427686bc83db0c3c18881ed0146167c5e580268b2f161c0ba813f1a9a0c5c05185c284174d3c2cb81ed28ae0c541d68225033a082a2e2c5251626002c003800f0086031c16080350066208c2c3840108ca05d40c8819d027604fc1d683171a9a028c2cb85c50ffa3dec34445c589961d8c2e4840f0b862f2c83b45c397f20c641d782610fde269c5b189ad11a625941b182010b8a472c2f285c3067e18147888d948b871fbc4d7897d194626b44b28b5d168a34c42e185c10dd639346ca45e58fde269c5b185e50c160cfa2e2cbf90b8a32322f2cbf90bca2d748e589ab0e921bac8c8886514ee0dcc52745c98b0610c400a914289f33afc54242c197fa2c4a063c0431052031a0f7c3311395031e021882d018d0716005800700620e3c3d78f50818f1494589800b03de003c0e286e30876031c27c82c1006202a43d78315027e1af227cc13b027a13e435e40c78a4a2c4c005800f038a1b8c21d81ef0086208c36b83af0dca1afc0038319018e0b0401887af1ea21af461d836502ea323413087ef135a259446985c520ee4b342e48ee08b8b1794765833f160a1eac6ca40c786321494589800b001e0714371843b0086208c0f786d70ec60ebc37286bf000e050c09d82250d7a4d3c3b685d1018e3bb427b82610fde26b44d789a712ca328c5b187c3159e472c64a41c5962607bc00781c50b8a0b0401880a90f5e0c5409f86b68b8b04ec09e86b709f3174418741c5801e010c2928b13001607bc5f4843b0b061f9c00388231972071483b8349053e41ac2e4850f0582171466e8476838b0ebc18c82d500162fa421d8007038a19ec16080310f5e115c35b906106ca05d427c85e50fde3b2c19f89ad1366234c4248b050ce62b3a582cb050ee22c8c8278a5e838b064442e87af049236f42e881c518b132e602185830016001c411800f0ffa3dec344868702c2517c229934f01ae195a64acc8d100e0cfc5d7d0b1217126ae3f689a716c626bc65189ad12ca1f1419f8d950c1632341fb89ab14ed2d162f291cb0f8a1bac59a8911159509865688261146526ae3b88a708c17472c3028f69151118164019274867f3a8455e426194c20dcc11e41ef801e2c4c003800b04c21b8c292843b1ffa003c0218b1304c2149437186d70dca208c0f7923f03f2002c00380a9071e0c5418c91eb0eda1abc30281411e560d1ca674261801e010c4118b1303de07e4292841107320e3c0548315063209843b6833f0c163caca5e90768c17003c1b2800b000e18142c187e705aa182c2f284f88fa31cd43f744f9959a28cc4fe8a19157629849bb827709f1182e0c8814113be050c4f08807137626e44638b7f0fde26ac14a90b504ee1cd4518460586ca003c45c89df0bcb278440389b9264e2dfc3f785118e6a275a19fc00f03de104407e85250016001c34f93810b0641ec34486870b2a04ec32b84530d7109860fc81ef082202a418a80fd0a4a002c59d86b50d6e47ac2ca843b02761a2c2c1825b88a6195a0f7ce211fe5047e7a2833a8087003c0f786dd023e2c4c6058043006610040ce882b0759010e305800f03de1b745898c0b0016208408f836505ea104491f838f01521494302825b0876098419f85e520ee0d1c795849f0a2209bc02186b30fb1010e18c828b024a1adc3b680428bcb001c18a813d2186008c9a28ce2867f07a40eb81630bca03749944261800e0bbc1c0425b8516049436e82f50d6a2cdc35c876d027604fc18a831920ee0d2424f8b430087096c5448ab3250e298c51a8acb13fe2b4455e8da30b720b6c3f7865b23d226b44d98043109222cc10183b684b7201c4dd89b9137e27045e98b7f12aa212472c929115622a5c5438a3313fa298489a8c4d2096154c16d83b700e6096c130833f10a6108441946059626047c91f81ef1042003c36e8411071e1494054860b00160d94428831503aa04f409f86b90d6e105421d876d0fa22d1446f89d5100e26e45bf8605175e31347208e8a989b32545434baf91be12fc7208cc114a12d1600586dd03d21f3423e47d18dba1adc3b686b9082a37e43e888df12d2)) (q (ReplayFast.packedGroup 6 0x1b3c4eb41958a3e361410a800f032a1862432cdcd14b118666ce8bf8842b361410a89dc88bb0bcc72d421593b6147c30b8df90a3e003c30b80a31cee11747c285e70c3221944e489d11396275c6c387a70456271c392865b06ce09fc4f3886d13862754478898b042a099c60e8f9f11b1219628f800f032b1e9c0ca46199f0a1e9c1158d9d119e18645468a53151e299c43289ee8c3318645278a59143e0fdc32d87252659186630c8aa914da27d43758a2b05b60d9c13f89e711e225444c5911918ba30bc7ed924f1575279e4698bd3057a2fbc2a946198e4a279c5108a2913ca3064281861893cf1c9432d827f19d21f74444886d14d627ac42489511316085413382db183a412c46ccdc91999233e51b89e7147111766fc87a70bce30b437189c91b3a45fc8b48f7316ca0d9c4678a0b151e27bc18d845c919f0d9c46c865b0d6e284437581750636233a5b2ca2b14022d944f248d986ce23f462587dd082a23645f686ba985b367440c8c2d140e29b45278a3913d651d48498a74985b0ebc7c18fef164230b44d794ef14c13fbe60c8d1314222aec28192791e7930b65908963135e2624a778c2d185e099c4fe4f8393ce28da7b9d169140a27a47b98a5899d31c9467449e79482290c4f388658a0621926c2c51f001e1e9c30b86d71f0614ac6c24f8585c648626cec6e51b39325664a8a409f07465c0cd8b129ee32ab45548a0f10d227ca7b4d45515093d465558a7d14d64dec5464d139a2629f2795c53914f93c46018803508224952776c19723b53b861d093c29db71cd450b4ed995762eb456146f18de2480a75fc6d919bd3a2ea968103102d393639389af12fa367a710d4a51db6474a257c4af095219020cac6e70329387e50a8a171ab228626f9ca8d274a2aa226fc66309bd377e7808fe71ac9370e0b08688844b2e0401387ff044a1a226ddc9770f8533762328cdd0d0e2f045834cff959a27f46238a60966b0ebc5bf88551b764b7467f8b3529ed36ee5668ac9210a2aea231c8c516fe4dc42318aba9b3b1e9c0ca4cfb949e28847c489ea992b28a467d8a56989b283c50b8c2f140d30d662689d5186a269c4d98baf11b621244e28c9513912d964c78b6510d1364651988fd1731361630d861d1609360e08983b89ad74ca41a38219062935761f186b49a1f2fe49b889af194625f46238e51166a27d2660c43b0d6922fe3d288be836309dc19881b0973329844fe8abb149628641338151063609e45cc4cbf9db237c265cc3a1102d1ea616e89c28e670cc46b541b183624082324c96d1f15191e4b287a887f7140c4a789890e66191c3248c2f0bea0fea64ac3312486520c5e28113025200f41164c8d8d9e4272242c037218a121263cc581172530d699b93a30e6a30d25d7d169135a231c5d789c498b3392c4eb4c4d989a28dc7de8a04989b30d48b489ad118e42bc4e24c35a9de40845014c2195de27725fed35114892f2e3b789d8975f0cc414a4b458f3e0652591c79d2a352c1621d896690a32d0472b816d004a102a41dc19705d244fc69247f5946e29244f38a4714964924501445788ca0f8c4b34343a44226620f4c7230d0e0eba054c79f0e41028e00781c5014600cc30e839f0152207c92a881d103214b40f48311062e1494428813f06920d0a227c3af10761e5422787f5125624a45908ca3135a394462390ef13f907a6054839f03d1028e0e2881b038a003c22b80a3162606748b7911d0fc21ada22bc81f0389028e0e2800f0146185c30d84570dc62c4c46fc00b006e10ec3d38dba90cb1c9460c8619972e333222bc1c50146186c0078457162518161778ca088af00dc59687a708ad057e3d3800d085a1ad2051c605038a003c30c852d01461afc37286d70dc62c4c0058037285e1e945fe8819102e1f841d7876306ca149443287fd13ae003c5fe815f14a22a1454189ed28aa2a1ca4d89891999057e0078bfd038a1e946808143027604f40af86bd062a465427184e9063213244ef85a3186a2eba3fece3d075e1ff2432ce3d06ca0ebc183804b05521ff64ef89dd13b6275c3fe8a5113da4bac50447fd90ca51d42dc8c19108630b23fbc65b235d18661ce919e8147003c30c81c5006e1e942008bf702764b1c3028619006e003c0e287a50d6a10e45fb8e3d102e0d94200813f0276064440c8bfd08ca1ff405185a1062a168c18c83af1a020b544ef87f7135a26cc4948849139e14dc46f8a59157226ae37583b691bf3fbc432ccc71399028e051830721851ff630c8037001e07143d286b5087210040c88bf70c0a161465f4619838a003c00684350822467c01b44358f4a10d435a4605903a07122cec8d30f1511763928f84838b02ac41581c483d300c40df41c5808607a4054810b1c3e071219fcc791009071602181e9021602a430c80310156003c0df803100661ebc00581c51f06115a0f4c043001e07a4295852d0a4a0cfc0068bfd0c550cfe2ce85250a56003c304833f162507a605588250156010c00781e90dca1b5c371852b0a5a14942ce800d067e0e4c304813f08ba0c520f4c043001e165c01b841103da4d02055c0430bce003c05586dd1042165c589800b181600dc30686190152042c084833d062e504c22b8d1b0632075409e813f0eda1ae420a843b0ffa41dc0f48df90c0a25a456591e915a11ff63028a891532) (ReplayFast.packedGroup 6 0x57c40d80d90dae07fc3d381b907ea2c4c21a83fb0eda049440f80e30cda028c348844f13be1fb44d689af136624a446388d3194621242318617134637e44ee89db07d2331230bd1690c3a28c49dd8a1711fa185a30ec3210c3a28945148a2f13ca280416e82671d2a36749578dc90f8d18761b388fd2232278c30bc893209d118e5208a3d143a44bc1f4868b1346050c8958a02889f2a1c51d8a23150a27b419091191fce1fca21ac19102ba1bc43448141098a08743b443fb82be147c007881b0f4e03640ff83f50a5a14ac40c86d719ba205c8fb92c1290a456c263868887eb1b5c5fb8b3d032907fe06c81ff0603147c00786d7086a10045a0852d290907fe28f800f01b21b5c295852d0d3d06e628f80a3001e207c45f40d98a4a207c40c851f0146003c40d83af03fe1b8c1fd876d10262c4c06c883b033a1ed416685e505aa53d44d78ca31386276c4ee89c90b8e267c4eb40d99032147c06c9405139d036628f80a3103206e440f881b075e118c29683fb10261db400781ff0dc6057c1fa844f1bf2277406c83010fc641ac17789df27ee26b44d78929194614dc1f4847709ee1f1c13389c2889f147c051881910360ebc0dc881f08c614b41fd881302be45a4227808701b300cc0428293021a008c06c8ce288c7118c528444f875e185c4e7861d1486292c707954087f7147c00781ff0dc6206c0dc881f00662064051815f102e2fbc1b283a3020614ac29686b702ea52144ee83fb0b4653fc9ef8ce300464b5c8618f73089e2d94a7a87310c610fee1d783f507f6118e52b8a5d146e296432d89e687f70ebc1fa86e307f637e400a8d0113be1f8c9fb89ad125214dc29c83e900aa11dc15692d70a2d0fee23188d111de0fec31892b9140118c647e8dd2889f434456443fb943a413c50143f5950e2a0c51d8a2314fe0c2613f865b22c107fe40c881b075e06e440f80330a3e028c00787a702be0fd43b688130a5614b4006843b11722fe418481ff0b464f7ca13808b0f2a0fec04385a108f22cd44c48cff188e16e44f943fb8f2a1e1430b408b81162a1a184c19d06122dda0ffc76d01460ebc31887951c7a0fec5fc800f121e3c5c13f83670f0a1ff404384790b42456c0ff91c3089e1ae40ba94851492118c58dc8fd11a2374a524d3452185113e3b6879517f238f41d787e10d5e05040b982a900aa14e4227892b0642328c67f43e387c610ea487cbe714611e161d78b1b075e1e147bb8323159118c65438a8514fe3da43188a648ffb1e541d78b35131233fc6878ce887eb206c0dc881f0066206428f800f02be205c1b2852b0a5a22e421d86bd0d6a52143f08d010ff906e62928bf50a3e003c3d3881303721b8c5fb41b98a3e028c3d38bf5103e0e94409881b1032003c0af852b0a5a00dc006819d167e30ec200885d082a1afc3f082d11492456c0ff91c3028205cc15480550b4638f41fa8539125624a4590890f135a06e49b894eb157630645664a49a02a16821faca8714762a141fa808a8c631b341d943fb9492290c5258cc714710fd671e83af14fa29e45438a8314a22a1453f8a6527ee196c3b986cd135e26c45bf909d194625541fd83f5022618c25fac51f001e1e9c0af8bf5102d3c5e514827f1c7a2ab455488df0cb63092726ce4d21511b5636a86b49d1f296c5378fdb13ed341e6838a2286570cac5554e119e0248ac837488b827e06820efce1124a9045649485bb12523b4c747866903be20cc280888b022933a656383af1572196caa0432394ea1fdc55d430390ae214c41c8ce900e611ea0efc8331072214c44281df0646025c1814efd9f3a2dfc5b58de91ea60fc441e885710ea417c15f807300bd39de7cf9186995f10946574e6584ca1ca43e244ab8f8a1f0c255903c9b3b0c6c13c836903ca3c5c71b4d858e52098c3e24ce990be20cc0399018995f17c42a94c2fa63e28aa5f7c6e7195e2c4a571c19108011e163c28be691bf29f45718aa88f4f14940af851f001e467c128851f001e1e9c018803516261adc37188de96372b347bb8a3093cf298450f827f2a8118764ef8f77138d185e5208ab114522ab452b8aa90e563dda2fac5f51f4912568a6924a842b40f457f831d076d065636b896682bf2c6c30b851f032a003c24a82151c7a1b8c296815e8c37295c5f78aae892b147c00787a3033e1adc3f09218842b39dc0ca851f001e2fb440c881f10361e8c24a822b0c3a186c30b85e717be08544f38a5329d2289454a89ef185b0c8488949e797be147c2f386170c3618741158195092a1e8c007881b103e206473b82150d22279c52b8a5f143e16e413f8c2d082a154c498866f1cca137452c4c2d9c4a259c52c86e31813464452749e78a3e003c5f687a31812502451889fb277622ac13f82db13ce26b2604c3210a3e003c5f687a317de16e445589ad136226cc4948bd312aa21248978c5d0c820fa467d84f720ce10542a94bef945227cc13f836722323c1c47742159482292451b8a3d27be2fbc20a855312622f4c5b58b7f12a24b2410a4bef949238944b38a430dc628e41fb8e4918b92fb63728b44842b29045248a4b27be412c89791650c8212bc6e482151df9065640f819491b30fc4367901b2161057e3d38c0902bd065640d8194919f225c69942158b72412c8b2885f0666214a0cac9dd1b0a08540ca86199386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac3e686d481571054414804302c639fc3ad87590e461b7488282e305aa2d0c605800b1056206c3e6919b02ea04fc055851d1b3502ae055806913c20ab4994851f1e9a0c646cb89bb1372234c5bf8c9513be3bfc3f940ab8d160fa45a091ef13c227546fc82c501564ca404d8a1d1baa015418683650a7e2022162cdf9139e33bc8b882c51ba6271a162c8d111a62dfc4dd90fd2522365a021c6dd058a0024414890d00862efc25e8e2520c235d225ec829058a1f346714043858a12f421b82c5097a0f7449686dd0d0e1f348cd81a1006205d43ae87230d16208440d8415180a2434414882b19d23cd416a829f0546189c09088cb008632e44ef89cf21fa271c3cc89ac919738f42ee89e101c2021c4658a97151a294c51290e7151512f636e86d5198a12f2674c8290dba0b14602890d0b0930161ff842d125a12f2486c5210589232e4e985fb0aa624c45e988e11376163c45e8bd9144616bc51948bd94c216bc52847d9917a2a5a3ccc8d30f2f272425fd1711ba512f660286d4858b2b6436e800d065a232c4148523058a1d740138687080a12f448687d90f2e1e6421d9128858b20a441086dd001a148c2968a1d15b2206c6ea8051065a0b1436a86b90eda1e640d08b851bf20d944f0880b13be43244e742c59052208436e800d0a4614b450e85dd15b2206c6ea8053009a20ac20a8ce9058a1acc0908df901c20d2468082ab05c612fa680ca1d0bba37540908df901c20a7c72d858517ee067c25fc9cf13c212fc8648d9699d3105441488210dba0034291852d143a2b6440d8dd500a60144026832d006600c421d8df919d206845df82e3170a115415483650f560c6439189e1101226ec4dc8bd316fe154c3f98a9699df28f451d90f9149533a64148df9104228742ee881b1baa1b7435b87cd1cfe1a1c1f4845519723cd414f80e1021e273c7248642858b1adc200923485872fbc4dd88d305860b149ed430d86920c3229fc9bb125214fc4e74ce38dba1a1c3cc8ca507ba1ae40d08bbf0a4e14841ff8584998b1f346524cb9905227523ecc6b70fb2082c0d04c358dea2da220ec17f083a1de4354459d97b20dcc2ce89ba983328a42f68a2697eb2f644e34bf39d320eb25f7cd1f2726201a5f3ca9f0bda2aaa5b2d39d004d2cd616b81b096471cdc8754389958a1b2451a817f05b209dc3f683b3135a234c1c48a35158a05fc8834b1b8276389a521c4070b02153402a868b02860a7220cc1510d9e1cd457e42098832107457041ad96921f140938209035a055251bca7f153a16945544a1d9aae2a9455885a5150d279e71689d493473e4c3338742933f09a413d87430cd22652491c33119dd243e372883a917f311c4da8d1e917b289451e8f7714a522e6232849891470424312489f907e241c2ab855319b2000c214489b885a0ffc238462b804e2e0469546258c4a0364315486b90d614e2449c4310a1211c2435cd570b4a2a921edc3db15311ff64b190b116fe196ca6d8c268f571b6434347a782c641523c2c06905c62efc15582a90d06037c2a645f185da371a210ccc3241a160c2be800f15122acc54c9167154d0626154907900d22fca017c189113e228c41a802f0be210842a946db8dae10048fb46319b2e2f849fc461d8662099c7e983b68c370cc41b98ca7018626cc46388d310920a547e48f968c2f234c061461582ea1aaa074c0d90c2a158c5f440e781d2039c15f45339136248a231ca890f562af2227c65b0e4a49f462140d9903a036221ad0c710d626b44fc89f513d6259460c408b81162a121fac7a319710e9636d8ca48603039476041df994613dc66641b98e763eaa0afcb5f1999045699d8a0281b3147c0af87a7001e03643cd81151c4a0c040ef852503710c0628f800f08620c020dcc1150a3e003c36b80d90f36028c35b87a70372068409d868b07d2207c40d8819139e277c1d293df0b72186a1d2c9cf1bf214dc49481ff935a535a0dcc51f001e03643cd81150a561b5c35b819124210456292851f01461e9c0af800f01b249543cd881f1032206c0ff83a50a560d940dc86e30d6e05d41fa92c1242212442968191027e04ec38d87230ed6080401082292186028c8b486fb0b0e277421a8d91022a4f7c9f68f07163510d65308a37143e29644f491571409045608a8d9087770eec51d43f5a2b6348475d871a83ff49540ef83a30926359ca868b228373206428f815f001e03643cd881f0146495429583650df6206c3d38587037210ec45e86b50dca1f847dc8007027e04ec90989cf0e363404248872313be1dac10089cb13aa16e408acd8718690366292851f001e206406c86d71036337405187a703fe045440f8df90a5a41843d283f507462c4c68d819d27aa1ed42d1915b098e1a1c1f489df27f226b449483fb8a6e273a08ac51f001e036436b80a31032057c40d81b9103e04542d194ff03ae021c1fd8a511c52295a1fdd42727be277c9f687271eed045628f800f1032206c06c86d71626207c05181150e4607a434483e90286058c1fd8a5114a6295c5308a5d14be15c466243fb93be4d6c9fc919d289226b208ac15f0a3e003c40d87a701b207fc0dc83f5103e038c36b80a31032161c1fd8a5114a6295c5308a5d146e297c50f89e70ae214cc13f8cc509ba26b44d383e9129e236c4d1811514090fee28f800f1032) (q (ReplayFast.packedGroup 6 0x333e0bf8807039232e64dd87db1d912e0e13c8b829937402c2fd8e3a98cf17ec64d464d8c9a1f5a627cc4f21c9302e2fd8c5a8c9b1f843268474980700840f891bc97930bbc0234afd8fce1bd441745e3886615b206fc0df0bc5268e21983e12285267e54485b915a10c3618685368e531ca4785498185da1ed45ba819d009113f627e880492d70c647ef41ff808e0b8c0ff4843886631946ee84e717d11e5e8e08dce8f073894396d1b90d711c260b486851ff51c0629c8a8889630ba46c5429189021e0c384400396fe2dac7ef87ed0a6e084c06284b110a620f400f887511fe2604380800300be0a4439689a31329000e001803f0cde0ff2380cb6b0a6e12c447083f707d61d0c396805f007e00f44ca87010b211cb65b5853709623b4c4cf883289af000c01e85910b1e135c24346fd8be617a451a80d9144d044e08980bb077d1b7e72389be8da315d48d344ada15a2f22231c7ed108639e21a1cafd2aa9018e03180f590362782031c7e9008e0bbc1718043100203d465c8f4b13ae011c17189c71002011c17182ef0fd203d423182d506861b7441584ad0fe2333c18c86d11376234c4ed87910d6e05d43cb8581008e41ac36e85230d6e018c2169485055a01a436f89da8da320244028d971a920d943b6853b9b964152256c9a716c62f644e544638dba20ac1a1804705c60bbc3f4880101ea118c28f88290a4612b4605800b100214747a68e27027e14ec019843b0d6a1db43cc853f86320cfa29dc13f075a353418b8349015d12b602382e305de1fa4400905301e9118e02382ef05c61fa440080f50a3e200402382e310560bbc3f480f5068620a428e88010fd237546778d96808f208402389de83cb079417e40479056272c23189c900860d0c79a8047095a15f44e7856f115626b4494872c895b2744414881b095a25ac4ea4463895a011c410881b1e6a0d0c4148043014637542a7857d19c6118c37e8ab088c715bc29d853f0fda26b449489d30bda2fec23185368a7f2b442f68aa48a7714fc2f6853a895b011c4e786d110423cd441489df095a2a3460186fd9052010c55480471e6a0d0c6718aad199e2ec467444ad9036278441583431e6a20844ef856f18ce2dac494894f135a19043f684ad29ae20ac02183431e6a208402386d113be24a44d687f1042624944608b6301462744671853b13b616342408ccf0dfa2964801880a99c71b742af8e7098cf1b444e8804306863cd42b7857d0e5b14dc67989d68dbf39c43c88db90e5a36da368c54f0086208402386dd1e6a15bc40d8343105220ac2c286d113be1b7c52b8a29156645cc5208d7518ce26b44948bd31e56155c02a807124522662633c82900862aa436e83430fda333c3918aad202e1e448318c6717ed1b7e41589cb105620a41a1881b10423cd42b780470da2271c36e804310520d0c40d88211e6a15bc02389df0a9e16144f089cf22e627246ba8ce3245a065c00e83990dbe00da6bac19d19cb44fc1664ce3809226645c2805506ca0c7a368c9df13aa272c4f08bdb0f72273a023c82913aa208440d89df13c21b7441583431e6a15e436889d1132e005c023918119c626e45bf87f106320aa4033905299c72e8c671851f0155338e4e590e5138d1b4667180479e6a15e44cb86dd1042206c1a18829008620ac145851f1baa011c3688a5715662ac45468a9b22e62904672893117a62dfc47089bb0fe2163c80083191f6133964cd856f0aa610545bb90528da33cd4672882b13961b74145882b008620a41a18f35103620844cb85790a3e011c6ea856f13c235d432189d713be27344e186d11b3226b44dd87f1076a20226ccc96517a6154c20a84471ce236644ed4d7592a225345e98b6310120d945c280712016274a023c9e113aa14c42b789d313a237544e58d8713be35d45e98553082a36744dc89bf11c225542c6858f0c86190425080b7008e271a6cec8051b231db435a4d7593762f6c4e34cef93722dfca6b4cc19aba119466043438686147c410882919dd359e2d489de9a5737045684d21951a2a5c2d48a8a99c71b7441d43439052338c17188211cd22872024c99900920d0a687c52b0a5a00340c88e2699c71b744148ce305de20844ea8e0918f2415400b918099c7208467189de9a032d8c8724ce399c632e43eac5a91e91018e35a87d508e9011e1b98bdb0be626ec4e088d317a621244e189cd02ee430420b885710e620e4031828300e63b940234cef93aa3bfc4ef4ce3903607fa64fc9cf0b4a274a0ffc82101eb32e407a89df13c220ac4e58829143a010c4e389d713a617b487290e713721c8c39588e119c6276a07ac82b193e028c67781ff13be27244f088d30a9e272c3ac8d87064222ac4e3884b134e09fc6ed8b6311b645cc07a8b8f1bf533be7048cb899d329f446f89e70a6d338e2c687911e3d327e41489d513a220ac64f80a31042272c4f089c710522874021828b17b60dcc4dd89b9138224a446988491bf2273c4eb89df1b0e14dc77e8538993f208441589cf197227844e489cb13a2327c4ef4cc58e461fba602c5fb13a5243650f90891465232e19089ca8f330c5418781031f9d1d6e1b2830f0eb33ae48b893928dab374c4e4453f9b462b4229dca9d154a1cac55044bd9fba14ec186ca7507ee2aea162c5af28d502ae513837314a9010e02181631cfe) (ReplayFast.packedGroup 6 0x274c1a9cc9b13a10c36a478ace85d700d43ce90bc839720940e582eb061a0d4c5a38bc70552089c02691d70ed50d4e18691ff16260bac37287e70ade20b440f8825039617143a88025143a47fc3728723204e20ec02a835314f62a1c51d8a8914fa288c3f685ed1c250d4e50e89d30a7224944948b63135a0d4c3f68a4b156228cc2f68d928b8b0c3441282eb054e22d41c0c2270ed50d4e3f68ad0861b20940e582eb0e460d4c7a3830d0a5a0e04589430d8dca0f04916834106320bac3f3856f105a207c50e85c50a9e15f400b8c2102860c3463d89d3197a2a645fd8cc98bda29f265eca6b0bda29da63dcabd155217b454e4a9987ee14dc4958929164226b433e87ef0d9a2b32186c9e1143a36c44dd89b912522dfc3f7830d150d171650e8dd513be1fbc4d689a717a62d8c4e485c5082a1ad43b6833f13c117162a985c51b262a625b2cf690c811b861c7830e84db1adc20087ae839720945b284c50a4624b417590530322056c0a081cb0ec61c5442e41cb8dc209b40e54c2185d61b948ac4bd596c640044e94b6585d6371c1a88b64976f12fc39890c6974f1afc5d3861913b92e2655486cf13e52df654e86cf13e12d5655d86cf13f92d463f3920f1ba1266e0ba81c892ef17b46b180c18c7a03024a3d00116b6402a000c14b00022d4414a80c51c2924161d083a31dda00da475cebb0e41239606c88e50e361c648d680252345239606c87510ea6468c8d68720910f1bbc41d472f8bf62f5231ec805047e20222efc6dd0dca015a2a3c5030b520eca297ca35143e24343ac908117dd144e376895f080e41ac23b865319921532261cceb17de2df414a4421910e275a1a5d1210e3d0aee4a38a84843b02cc0b7c12101c1019e033852302dd086601a83ac82df05bc033804d084105be0b786910432019c003882110322094411834b01420aec00a84c30a263a64188821d1abe1d3c00380a103460024026805105522d5c3f087e3075a1a1c0198cbf180d144e0298066898714a4033421d86960c54a308021043905be033852902dd0876012821d0bbe2392210c21900ce001c411834b204e009401085df1c4105be4e88825057605bc4e542bb8a46019a0b7c8231032019c10c8dd513c200e441082f502de0d940298b888433206428f81c482df37e44ea89d3200226ec4dc89bf17a623844aa8553139e037682585a522ce45942c7858d099e02541ea888513ba24147cd842880cf208440c882306960374472872300ce028c10c8f2d02de0a9c154805500da012c0118d19062a0c4438a81f90e2e44441b2800d05760e640c6852707ca37e4499862309ea05d40e1819709ee146c2108ac5153e2a0478d8513155510866ea84c30a5e2a245598aa70842169482b452f8a5e2a8c5578a850a27144c800452f8eee44044058a7f15522a74289c9bf12aa459a261ca951532440454742bb86ca050c05184c30fbe149c1f286b50575130e0a18dcf0a4e0aee4ec82bb151a2a545458a2515322a3c3608bb721c90aee4ec8dd51bf227544f089cf0576289c2d2955920010aee4eb89d313ba440432c90910eee0aec64d416f8432019c05180dd11ca1c8c4108819104a208c1a5828b05de0b8c83587e10fc605bc15690c3009602d468c83151d320c4438a81f903420d9435b800d0a4e0f8477989e117f227646ea94771bf226ec4de896512522f4c65189d713ba3d449e091011bd21ddc0d6416f8696089c888816f210e0c543cc8cbd0016040c0118d19075a1c8401a849684330d2c26182a90fc60862261c0dd11ca1d843a7834b0142019c051872310422064412804b062a0c44a3081d506ca002c8968163027e1f845a0852f16aa27642618a63159e2b2c4ff85131f9a25dc6cc44c3a6da201c4dc89bd10aa328c7e68fe51fed08661a580a1002a0374472874f00ce028c39188211032209441182a91fc20b8c3f081630d0a003429383e51bf237543c18473196a27644f0936d0e5e18f494b89bb17a6314c7a8929b1e825162033c0dd11ca0d2c0338b810ebe01a40c48fe10fc607f6342854c80cf086406e88e510420d2c26181fd0a8e23ac03380270ece01a48d84067898a130428f8067002a266c3f0847691d73cb4472872310422064412882311d6147428f80670a42266c3f08bf9177e389c4f08c7b251227649b692a91cd6308449d48eb95da1d54034840c8a8f0d2c125813f1ada409c0348aec83fb208441288eb06961f8c3ef8581054e062400b813d22221d540fe824b03a1130e06e88e51042206441288230696421c18a810309860aa428f905a89870c5408182e320d61f843f18799075a496c01a86950a42147428f86b7211a416c81b854c843303744728021043a147c65e40dd90320d2c3fc8e092056037468582190a8e0ab206eca49027a086400684c301ba37ec15487e107c21a1a261c06d004e0aa481384c30fc21a1a704c5cf038937ee01080dd204d373e7e18e5b222132f61a58cbc9b93140c9044927924e317a4cdc34b054e0aa44cd911100d232f68fa908680cf0d2c17791ff273a0aa40c4806700d21d5465e80af0062040c0fe90869b8337446f84db9a2220a9a493c927188936de71383e50d71368e39a8d469b3b29b43928a709aa3354453f4d998ede3e2a6bac74f1e5135261118272842f085c0e64cef95da1ffa671ceb11da9))) (q (q (ReplayFast.packedGroup 6 0x26c18b4323939e1e545d78acd15920c8c5584baf975e4fda784cadb10263c9c784901983222172793cced087230ea784c8131e122074292851d1032287440a881f0a520bcc72d89df131e2cb41cf8f1d887202042b6498fa7f226b4463898f13913c263ef855f0d69357e411851d0a4a1b5c41089d913aa27344e789dd13a627842d28fe086b301f4410874f10fa1b5c28e800f1e3a20644128adb0a4e14a46af93171e12255c74a871b092e1ec401184b900620954057941306b1357e2938adb0e9e35d483d9127180e34246af4f1d8a3a21f43f08ad9a25a2b6a43ec07d0a3a091e3a78687257a3fe498b80671e4d01f6293887d00fa063c56d407d904a1bbc43e882105d23acc00b81d1244e091c78e807d001921f643e8ad920321fe48b48821104a1bbc0ae92bd13b63f4c9b68bef13764c1c4445037994621b23fccd7b05de1fe2817c51d139d21f628e9019104a40ac43e89cea057208c4ea487d8a3a003c03389c513a620842d289d91fa6272c4ee85ed1c8a21f44e650258bda350a80cd019166e2b6a80dcae9138d4066219851d24a62b6a23fc48108fd263e4eb89c31396263c4e250138aea2752786c41f1e1a30526c4c2cf1b120b32664ccc914f5403e5488cb1152540169c28a889ffb27ac4f78c1513ed3fde28f800e989f16946274ff393f227ac95289ee9b1f2ab45358d8f14f901ee03d800c9fc7196c4ed4f9185de0aa2679ca910bf62a7a17dc2fb1539313613387b3140e1b4c62648a5a48e2712427cb7f11c21fc42c78319010e0c4a396cfe305991a9e332899502621a9a10accf3139d06de39686b480270b6c1b38267129a2294476916722ca13ec2808215109e2b7c009817b036d3d6e2668f5a8dbf1b7c79843a586e62812111c2ef02d20e940e982231f213fbe3f3857b105d3e460b48f909fcf37046f8856d0066471a632c57d0dda31942198f1509ce37c27c1c6d31f053f9600590049fc317b47224fdb9c8a2732232cfbf08ca40ca7e9c81913c13f2603282ac9f7301940064fb18ec248ba229c45324c53eae56d8527200a15f478a84330f4a37c27d2c6d31fb53e7e0388c9a9137226c216851709ce38927b0c065013e0aa418880e105da3d82711c7471c453e4e37782f91b161a2c23380169f073f6c4da8c9c9ef326d44024d358dda18aa583c6d7160d13be2778d349c4f002c7134f73a06613b438d43898a060e227a9c1f90d0e3a54819907a9e97298c19887230e8e3d1c5678ae51366212433983651e6b3504794c0d128253c7e3f386f3105d194620086b91c4e4bbc3284f1b8016001ca4286af0d113c5e0038b7720c213c43d74f0b9ef21fb277ec6e705d21f9c776c583105d3b26360877929521f0a3e8c80721fe26e42d78b7f15461f4454e421980660862760ca0d140a286c5008a0b141217ec2d7918c9ba717740704cf784fe33dc6e94eb993722dfc5724e978cb21a8274ac71b09da1c7a6c0c79d1b0137d66fa803503ee0c3c12a8e7f8a4e149471fc71b0e4212ec24b4df59c7e37d41534e3f9c7e0b8c73581f915b539ae1878315075a040c37f80370c3e1e843f1856d09d21c8271fcd3b06820bb46fad11105520c5428e804a9a4f37d45ec49198aa61aee2f489d28cf30f0c17683c51e320c42302c3971d2d16b6019803507550a3e71f91d8851b011c37b9229245a065c693810702ca0eac7fa82550c0a1aea0d6c65907e20fe46298d290eee245c4448805026226e447088550b1e163402284d5107222cc48c84870e4a104c59c81e70405055609886c10cb216b42d881ad10ae3dfc450867902aa0a3c14641ad8d82054c39c81ac927b09f41438a0f00ce2902146c13102aa09dc146893d030d392655c8e4514d92d965b28a7c897b25444a7892916fe12f48988fde9bf729cc53a8a6d046229ba5face211c8a277206ec0a30bba019c06e89c48ff33acc00b40dd93aa028c2ee882113a6277405185a30bba37ec41087f901ba273c40c89e11cc239244e5887d1c5a385429b86ef219521f62a7857d1d66330c16a89c717ea09dc2ce89bb1372316c44488e1026616342c783d901da010443e80789c9324945b58b63129e317c4e6857d19862014a3b876d1bb938865608a6f124e2ad2692ca73188a2ae206ec0a30bba20644108dfb00ce168c6fc89e1138a273c6ea89d313aa274417a8d25137626e44df892917a623844aa8ed30b76340c2a9858f0b1a27744e5903b095e03742238e031c4203cc7154d25a06a40041b28e13138e27741748d2526790eb618a830f02060eb271dca4f190e296a714c777206938862b89059137626e44df892917a623844aa8d031da640ec2c7858d209a23de8b28641012a133447b4e1593ae273449389dc9c270dcc4e5498d931a1902707c9d513a617a44e84e0993a617b44ea4dfb814620942ee4de98bda463a6e3d1f1062135b6011879320260c42435cbd3125238f47a8886b278133ae5448a7d14f63da48914cbd85c644140b48c211fe22efc2b0808298f746645d8cbb11fb930861718ff10062041c0d187b497f707e418a4bc78b523de46a34b878cc6265254cd2270062121210bc5230a42003420386f082b3056410b93a681f7405404180fb01c1292e0cd8dbd0d6d259e344868702d62e1a063c0c713c10e4e01b81a1072522d677c89de8ed7165c4b345c593c2) (ReplayFast.packedGroup 6 0x50c41c88c112aa076c442858f0c86044404a42759042177450e892516d624a4460894f135a16342c7864327f249ac3f88479010e043c391831920f6038418a8e41027a1ba45a142619c5a045629b821513ad0206416857b042214a429380810aca159c309860f022a20a4411876b0fce09841dd8b7884c314742938adb24a2127208ac1150dca130a08ac8290102183c309821104c21be46af811484c302043078613006e159c2b285290a4e2b6c0ca93b724721e7c68d8260822b084401b85670bce147429285290a4e2b6c37c8b7904ea04541ddc2f3247e4f3213ac5250a522b6c3839239282647546a0411596f207cc08a81410bca4b546a6411596f25214168859919ea38bc4e989bb1372234c5bf88e1022a0c6418a80870b1e22f42d783311411045667a85990a6a3f7c70f88bd0a0e2a02040c57b0422147429285290a4e2b6c2658115077615a441488230df22de4040856d21c610f42718033006a13c410c81a716761ab40a0827507591ab64ab85e5062221640578d770cad17963c985e48103020437f810724ba0c44a098d6d12ae17967bd847c8ad30eec08a84c38dde1bd4411849d84220fb21ddc211099604542bd851d0a4e2b6c41488230fce0bcc92883ec874b25d4530434395b637f440381f90eda39fc10c8bbc82b34fec5614115899615ec108851d0a4a14a456d8569022a20a441187e705aa0bcc0c8885d13c21db40ac85d10f5e07b45258143074a0c3c1a1415995b6132c2bd81150fce0bcc0c8885d0eda147410889e1002e056416a8823105214a42b4852517da09cc0e68143027a0e94735834393960d0c4ef43a58f26488ca2f4343893a282419884c2822b14a42bd84cb0ad2084456d86dd0dae1b9430f8823022a1ab41308e7f03f21d644e5876313ba270c292851d13a6187c1dd85af13ae187413389c70e6a1e5c5014261904608444f0861f0d7e0ebc4e189d7138e09841a185e50fea0e921a1ce9f1d960cc40a88342822b1b94108851d0dae278436e86bf0a5215a42928adb0ada020437f8031020e045435e813f062e39fc3ac89cb1386179475093d71afe4f8a08ac61f13a61db43d794130eb2272c08a876397322b3208ac61f077604542d7833121fd15a60198f1c8997084456d8763033a243c3d686dd0dae132c1b28569247e10e46c08c3b0eda208c2f2c9e1075e270c4c787f50bc9263e50a8a05142e35fc50847f58d7e272c19892dd1fda26b464c8ab88997132c56d456995b606742d687e105a215a403f8b3118751eb63b1890f0c3e2b6c108851d0a4a20a44118b770ad2346c1b2924113964c444ee89cf13a627144e187a98b5e18723c5c8ef1e6d045650b811513c64ba450847638af6084441488230ec612c41f64763842232d45bc89cb13ba27144ec89e113be270c198877704ce34c4391872713b61494294852715b607e483d871b1d2a438c24b87b104aa35b42b646a18e7a0ccc7c6461f93961ea44e2449d93a627144e485af03b509d674083168423147482385250a52149c56d881f093a084413a46119c6e270a108c819103a08443d642578e461fb2108c81d13b220642ee8a1d10260d94494825704220e6c1d1835b0166048407089cf13ce14dc1f482152a3e275a2e6cc731fbd08464e38211138a234c4638a1d139609dc3c58b1f13be0cc46358297194e00ec44489b3106221247eb4257903a206c4ec881913b6198430882570d42271a12bc81b0736277412b86bf0d8e425c8a9925114d9095e40e89db103627743b78819002e095c174917b0fbe1732308d301143117364ed89dd0ede287412b84b1075e1d8a12bc7f5011627544e6825713bd09d624e881f0a3a14942e682750c3e489440c881b103a1eb430889c68f5b28744d68df68c2327644ed866113be1a8498042758b9a127440f851d0a4a14a42938adb087a184440b88191036207450e82750ada01c404086ff2a5a504c4ef93f9135a234c4e389c5139230a44e54763939e275c4e6909f13bd09d640e881b1032005c3f187df04ea1eb43b18a99290a04fc0e98d4904e61c7c01284968ec7069c4e58a1d13be2714242814302822d040fc898e890b0cc465389ad118e3c9213ac7df0fc6207440c881b002e00c43d1848513be2764980876304ea273a308c81b0c22147424e852513b2188440c88110e0e277c3ca8a8514fa29945418a7b05761b1c39385468f2b09d44ea4763945227cc5568fa1155d09d64e6825793ba429c4ed421f84ae050410f82748e0f2b6c0fa8e7e8b9b14a429385cd0c42187c2b393cc8b9b127440f851d102e206440d881d0b9a0b3480682e913be2c0c38345cd9036147440f849d103a206440b8adb031e17343d089df0e0f32d44ec93010ec61c1c52847638e0e297c6488a568e0f276c4ee935913851736293843d218a01fc87d856c893b2b6c78487070f2a467c01b849d033a403224ecf090e0e1e5424e881d1036206440f851d0a4a14a429382f30ec61b5c72d8b410abe17323cac5290a4e15943108811276d1d8e4ef8bf9143a205c92a876d13860ebc5ae87ed139626b44d789651252328c6898c471a491276784881d0a3a149440c85dd143a206c3838519103e005c2938adb0dca494c59b819110760564207855f0aca21747e1919f24aa1db459e82d504e612743b181cd0992050c6a780270646)) (q (ReplayFast.packedGroup 6 0x9242e8803101d20c8c21980831a36089419282f119410c969e389de864703fc06c800f0dca2b8c0c886b70f5e09243b6806d038a4b8c00b929903a2073441d82d505e2050c4e7832313ba275c264938a81d3149400786e5001a064435b876d01b20714041882d1a3627843ac880713722dfc4ef94ef139101b600786e501b22f2483882ef0a5a0d54036859701d22fa42c2845f085a4604006406d8a5a01b424485a12052103a036c00f17921b9406c8457064a008c0368458891314b4025840e88b30a4c0064355801e41c437285830af6343a192c0d9091a115a184c43b17d108961d7822515962acc5268abd146a2b444cf8308844b0ebc112926725221fbc4d38b63064a17cc5ee906d14810c965128a93147a502c3b8884a844b4e344dc8b7f0b6d03fe28f80ff161e116419283550449116607f8b0f0a3e003c36b87611b862c4a192c51f001e03640e283250dca179422c883b22d11166192882501fe172c06c88210a3e07144ee800f08b2149424444c98ee227343fb89d48913275c10589b91fc6265222cc36517e21d62192c82501fe172c06c88210a3e0714a0e4229838a4aca10fca67151e2a3410f8a92844b14ac29693351491087e9658a9484173d7c9c441d785d23f0a07fc52d104a147c00780d9038a08a436b80ff170208943ff86892a92342207fc51f001e08a436b821f01b207141058b13001603fc2cb840110461684a4280cf01a20ab495940ff8a4a036428f8229001e2c4c41186d70416071407f81d7013a00dc5258163256503fe10f88210a3e003c1148b130016208c36b869f064a37e406c81c50bce189431380ff013a506c78b80e10db61d644f089cf00aa5214404868b1cda26ea192c00b1042147c00786d701b203443fd85a10d12189c09d941b0db5082e410851f001e036458986d7001649440ae8ae303222cdc378885d08b21ebc10581cc8453208428f800f043e03640e2822910460c9468c87ff01a21684292852b0c4e0034a0d901928390c9606c851f038a20841148823043e5074410851f001e1b9406c81c50a4a1ab45898ae303221ebc42e42299042147c192806d0452103e1498b10864b008c68c94a484532c4428f806d002a003c29291f9004e08a43ff82a9055a131426087e10fc604ec23b8e268453147c036821f1046147c410800f001603640e291f9004e08a4a1786e3064a1fec26443258a3236b40198c408453208428f800f01b20714292800b0452103c4118df9064a1d644ea89e10d5a12240198597188112265f487af082a115435b8bd70fce05d416a84888d5b03640188627188108a63fd82288913289474e84888453208428f800f01b207142928015104613246fc83250eb227544f082290fce0b5414f8a4b240e05040ba86ad0066139462046ad93b62fa420a89d70cb62f5c512848999ee28f2114c58508b6224c5f4421f9042147c00780d9038a08a43ff88250d5a115c011848d1a1201b40068293096e2c1c10f429385de2b5210fc82101b2147c00786ad08ae1224246800d17d2105411488230ffe07144128d090a4a37e42cf859b004611e419283a7052600dc0f6819b043e27843b68bef12d226e442a91a913b91ab635688210a3e003c36b89dd1286275a356c2290fc2208428f800f0dae1b9437186bf0ffe0364411882508f2071435694a506ae1234244806d001a0aac292813b1cd210ec35e87590eda27845f789bd194627747288c0113ad08a6410851f001e036439184bb08ae1afc37186e50dae1d9c11488230fc22bd4356c8210a3e03644eb89e1139e27341fb8d9512c626244ea89c313ba397c4ed445788ae357445c4613886e1ad222bc4ed0f5e54ec01884568c1f29dc49b8ac48bcb03644f045df8a3e028a2b4c8d311121984a9a8a468acf09440d345658c5e006497f93d7269a28e47f08a3e8abf1ddc5e145358d2228144f18a1b1d9a0dcc66744f984ee0abc348915d06e63bc40e48331289a05fc87f85af13e1083636983f70419132e10c87991cfd118e13b843d85ba186a13ac2dd15ce0cc420c89ac841b1cd423140818102275410889e115b6149428e8275138a38b421e8081041a2a1429a876d09f21ddc54084cb14f633245b2894f11c2163423c8b3b242628ec2ef86b68a6b332471684cb173e2d92265c8251439083629289d315b6147413a89c5087a132c2f685a51c5a04944e689dd1386317c2818951129e254c49488e1194616ec29b8ed30b1a0fac1f980051066247410688528a0f050c5a044cb8bda169428e8e2d0a4e2b6c178849d04c224945b188c10b1a11e428385ed0b4a3884724880509961ddc539450795b62cdc2af8fc2899717b42d28e21130a20145dd8723195912763779250841b1b4c394820d0efa121a21ec9c504ea084428e8525087a132c292851d0422020413a843d139a141c03e849c8a0f278450e8e2d0a0e39844ef89cb194e230c4ee4507943a29446648a8716ca31cc65344cb93c2273c4e985a50bda3852261c151138512761ac851d042209d421e89cd0a4a278471689cb13ba273c28189d31386031c2d285ed131a3e9221ec08113a90eee6ab8bb1194d09d604082110a3a411c56d85250a4e20ac4ea89cf104227844ef8e61104227347168125138a28744e982751396098476985370b76329c374925116820fac4d389b10c3e) (ReplayFast.packedGroup 6 0x13960b1869b1b964b540d3439d83fa01943a8907706562074192874f0e460e746a0881715b641542f38a1d13be27344ec8df913a226a460a439d8ea21d1c03281fd103a146c83b832b03660cb41928f470e9e159c1cf839d102a1a6c01b90550bba3d8400683e507ce13d2195c7a30f421c5401b839f061d07f60fe87e10d0107f60d9832d064a3d1c3a787470e4607f416a82ed09ca145c33f81631fca47cc28e831913ba4ccc19588f1131626b43f989cb0ece18844ec476799f628e2310c9d50b52140c3d789f08657234c5e9832b28723bd44ec85750c4119fe56d9055143a37e44ef87ed135a234c5e9832b28723bd44ec8621883e24622a8c1630281145e40e806489cb019440e81fd05da0cb400a81b300ca0c947a387510e9e1d1c39184e50a2e3e3c2a8856f0afa160464b89cf143a19fc342910b08e1154600a8723211a1c2423b851d07d228742a889cf0a7a0154156831926661fbc4d988491392271c4e589dd2232270a2a8ca1d124a24a457889ad1d461fb42a845178e8e1d4403281b303fa0bb4272832d002a145c3f18dd10c4119fe34583e907fe14dc00689291f9226b418c87ef266518863f18811211a18843834517865a00540d98065244a205c3f187a30e2a423438481a702822b6a0fec32d002a06cc03287510e8e41cc3f3881f220a1a1456d881d20aa1614272847107ca11046d481fc89cb145c27281fd9f1e48920d9c32d0ea20b8c3409073220a3fc40288cbc80cb3d1c3a881b320ee07f41718c330d020aa40328cbc83fb1d9c0d9832d0ea241dc1928f470e9e1d1c39187ad15b619fc0fe885913c202ac43e88b98bf628941b98a5291271f8c32b487d90b2472c3fa877728ee26e44de8b7f1946272c7c587f690b327744f0884b8fea1ddc40389b9137a2dfc65187f70d923e2c67f8a55233229423fbc9fd13da46644f847f5958628b452d8a8106f633cc8c647af8d92333238bc0cd02322fca0fec0690bae15fc0fe93288cff06cc3a890770ece1eb456d83251e8e1d3c3a387230e2e0d9482a867e8e2f277c6ea86230e460c44187809f013607dc38b8715001a00dc29083e5143a37e427a87ed09ee26c472389d48f5b07e40b187859a824b541d6476783661d4483b874f064a1d4c7a387470e4617c417682a915a620b41888365225a2b6c33fc9e10a5a277a0d9cf47036617c40d983251e8e1d3c3a3867f0f0a15fc417467f905e1d644f080690e46175c2bf85130f5a153428e8cb502b219fc34287e723e60b5418c87ef1df226b44d38cf311a62d8c3b390011de91eb6177876b82d23e4a380c9f713e627ec4f689eb1c8a096e4f985ed13e106ce3a783251e8e1d443a38723065a096c34087e720e615bc0d98351105a0aa450e805500ca32f44ef87ed135a24a43808a1d0fda269c5b189ad12524f4c29c8cc883670cb412d87e70ade3fbc41787d703662b345688a9715862a946338a7483670cb412d882f0fae32d43f38fef0ade44143b58cbd1fe2019403882a906321fbc4d68bd313a61eb47fe81b313fd1eb64f0900b15222a547c6900b04ce294a3b5ccb50eb24aec4e787610b5e1d9c1bd425b85aa0bb41718759257605643b0876304b616bc55189f10d921d9a12dd44d04b51d9e55189f1147e29543bb88be8ec70dec54047618fda51ac4d689b31d4e234c4248dd90eee2914516911913ed1ca63bb8cf28e2728746ea852d27a64324802452da58a28745f141599586154462b815889271b244f84325813a0c941cac51f00210c960fa86d70a5a0c94176910516210c9606c874f0e8e027441741f58a3e177c4e480d9013a00643a7809d01b21d1c7fb832503ea14942c241f58e8e1d3c06c809d1fee0c943a985df0dae124c39189d517da00dc1ca857d03ea277a192c3251f8507d64f087130b72502c2f981f48e2734f43f689a716c636c236dc7ed13bd0e560cb83951df9124e249879d11d61002306cb450df918265268a3914821b4451e425b94762a14544900514462a0413f8f7483eb28ec5048a89200a0c9c77c409d8a5a2c4412d85df1e8e027428f800f0dae167c0fa879d2426100212dc753269e3d1c28f8525001e1b5c30485a109261c4c6608ca91c4a1b6c2c1813b006e1a2c08c825a8c131834304859b03eb00dc0fa80a88db7002c0cd86da8dff504c91c8b3a8dfb00dc3ce8bf68d7b153c31785e90d7a499a378c2db0aee16bc1988277194e0eec2e589ad00ba016c494888921aa198c773464b8bf6192c80046bd81b22a8a356c5a91bd1174616d85d08c2f185c827469f8be624945b5892916c62e2c4a78d171a2a18f476a462784ee054475b460f89d62cea2e8c33104ee32022e5cbb9052916de43e80fe8a33002c21b878289931b8c2198ba10d721db44cd410b82161042246c43316ee2b6a244c8f911fe22bc42f801f040617bc2d544598b023c7a22bcaab1d862aca207c57918690d561d7928906aa4db46fd84ad18fa2b021aacacb0c1e2b3a192c2f1105d0c8e50283731435092651486fd144903a640289e080db147c074882b0a4a01b20e2cb6317dd01b607f806d0bca03a406c81c51052275c4ef94f5134e2d8c9c4865b0e56273c4e489d5138a09e4aa04225a306272a074c52d01d1083e5728331041e31fa074c52b001e03fc1d7806d0dca03640e2800d15c6064459b86b70f5e)))) (q (q (ReplayFast.packedGroup 6 0xc940328f47016a1d1c3918cb5105a098c97f9383128226bc4d38ca316c64f4c60c80f71006096c1be830d1e8a3a4452042638e8e3d1c07d882d076201bc0328325016a1d3c3918cb504c62b345688ac3154a4ce453a83371561098e17a8cb5038a098c50b8a0d1d9a281c50783378bda3de46184263996a098c4f989fb071227aa131ccb513ba132c54d8aab145229ac3bb8383070a13e42d9826315fe2b7c2248c550839098e13183371f1913e61c187ed0766463c4d784ff0b16328c7a28afe89970e245378a690eee1ab21c4c3890b522a7c368851d15150e2628187ed0766269c4d887770efe1df44018b6312aa28b43228d631e4107165678a1b13fe29dc6958389156503ee3a7832500de01943a3872301f632d40e284f90eb20c8c2e484cb13fe298c16e8f4b20a9132e3a7806f0e461d1c192806501f632d40e284f90b920c8c8e5942901561ddc26589e9143e293c0bf851d14a640d420f8c8489f33bc42df84f91d4e296c50289e9143e186e13b82d9169d13e62df84f91582285c4fd8a310c3e05fc30b44f98b7e13e450089e5145a1ddc7f644f991fa111429a8a12888b2b9419889a71df22d8c403851d0e51071665a89dd038a3bc42228a1b154e27fc51a8a6315120b643d444459de20dbc2228a2714022794511915d0f5111161b788fd088a3b343bb827713ee1d8c30d444586de23f4a35876309f214d21b7cea714aa22f4a3541c5864618742e4836f285202ac3bb84cb14a227a450f8a4f117a46640bf83b3135a1114aa340fb8e8e01bc3a78065064a1c8c33f81c507d2277407d861d8c3a17262e48ad08c3b0c8c1b7861d28510c8e1918a008c3b1ddc05584cb14a227a450f88bd23321b241c1827702fe0b648c79161076626b433286630b1624a446988350a7a00ec88344cb8eee0dcc7e089e486df2b1450d8aa713fe28d45318a890b5e1b2413b873306e23fb41b7916100b61de473940fb8e8e1d3c032806f0cfe277419287231de203ec4258ec1154e27fc51a8a63151216bc47e861c81f71d1c3a7806500de3bc433f89dd0e460c9407d81c507fe1a143768fef0a520b54006867303f20c643c241c58e8e27743a3874f00ca01bc7a38723064a19fc07d86ed1cae1a2c09e86f11de207147f782d50ce60c642658d408ce71fbc4d389b316c621241a186728de30d94794875a838b1c8c3a3874f064a03ec778884b1d8228d453188fd1e9503ee9eb92bb02b24f1c3ac934d0fde1d841bd89a70eee0712059ca2d13ee296c7c48a4480df01bc3a78325103a02cc03287470e4603ec40f86ed0d7e277c4ec8a1d139e27544e68851142e27ec5188a5f0de22a8a428c9cd0a06272c4e29021135e328c6d540fb81f601bc03287e7103e0bca3cbd0211a8e283235dca910d9227ba272ca6114a617a47854211800e002c9858037165a21620fdc85107c2395a07dc06503f6084407d81fb816615f4376856f0e9e0c9440e8a1d00ca1c8c64b8e5707d2273c29b892913a627544d68d4713bd01be19280b300ca01bc0fd86ed0afa325c72b83ff001a01443f18ff083f70194040806f01f702cc40e858480df2074059806f0e8e1d3c40f8325143a0194391801513a2277407d89df1396271481089b112aa27544e98f9b139903ee19280b300de325c07d86ed103a01943a987471cae32fc01a87a11b6a07ec40b872111ca453423a40fb8dda01bc059881d00ca0c943a3839b192e395c65f8b51244901be40f80b3103a01941928f470ea21d3c3a38adb00de0e6c79a406f8a5201bc2ee872306b60874019900d2242484c3b689df13b227144ee89c31f82272a059c51d0e8e20743a784e5103e1d9c03283251e8e1c8c2918521001a02cc2a2854913ba277c3cb80fb0d270e6c6e540fb86b603ec34983a304391a4e40b82d3242613ac81940b38a42148c272881f0ea21d1c40e87670a3601941928f470e9e1c8c0598521087e148c00689d113be27743cb887d01061a4c45f839b102a13d423c89d5278e1fbc4d68bd313b21aec5e38f4114d122fe3f082ce90fb00c41d188170fc236223cbccb5016a1db43d187a119da00dc07188590f2e4f1c65a8d2f1a62140c28084fb207a293a42cc09b28251ebe6188c47149d02ce0068747196a207403283251e8e1d443a78723103e1a2c30f8143027604f44ef80b30eda1e8c3d08813006e0b4c92e93c7138a1fbc4d689af118e328c66b953c8f2f2abc50789f31fda295a059c721092e00cc2758121242e0d6c05987970b46038402a87af0b52283c7de8a408f5f28347de8a3e8f2f277c4e281db13911d9e3768581080e1a0600a8ef289cb019440f84e50cff0bcc4af44e58a3a207c40e8065064a1d3c3a3872309ca2742310c051010913964ef84e50a2f274c2f489d489cb27744e69013251624c449a8b7f1946272c5728c4d13c50e7619588d317a63bd460a89d88657361c4e541b3836628920fec2670f2d06ce54b8a91147a27bc6eb8a5280cb01941928f470ea21d3c3a38723065a06cc00a81fd20ee2074195881f073a1bb42728adb20aa37e42ee8a1d1ec200341f083e51de611c43f184f7055201544ea867f0c42145a33fca97151629e46098d468c431af42f489f114f62a7c52a87af1d1a14e228bcdf913aa19044a88517125214e4542451792a2254c4948ca30a7227644e587af13d9) (q (ReplayFast.packedGroup 6 0x20e441a886306f20792291c19d20a913e67438e74879b1fa41e644e585ae185a107c28b041d134606c89d2851b483414642c3855e0b0a265c7e929e912fe4009476893b08c47ac41fba0aa07ea242c6591d9111263638aee86d719641b54445855e12fa20ec1051d150fd636493568793002c24e41cb9792072a148c66105210aee2b88cae82a71b040a941ff8ae243e2057cbc903fd027e28f8e68801b027c006409981320032029c05300190136026800c80a30144006403980720032004c009015d02160048084800f001c0574083800e020a045ca8114760aec04543c5939e274c7ef89de870727c42d789ec86df4fdc1a18321147e16bc51d4343917a2952138c51d0a52149c13882d1290a40fc6c68080858b019474a42718ac22b6c28e912d12ba020212ec5ad07560954383425b93ba272c4e18e37139108ce0b18ada839b16947aa40fb936a30c203bc035006218941fa4065864a1d3c3a387230df601940378141039a01dc0d889df01f6160c41684b113ba3b044f087f50eee272c57289a716c6201c1b989c681f703ec258856f13a227744f089cd13b2319c4e940fb93c220b407d89d0843b17ec51341b18e461d1c3a7832500ca01bc0a086fb039a207403bc9cf1c1e287436d89df043a277450e81b113aa37e415789b112aa190427d89ad125214dc4d88955095e14e44d388c117a6274c4e88f0b0b1e3ffc777903b090e03b403b887f123906c650e81b0843b207c50e89df13ba1fb44d389d913a627444f08b631c51073603780650e9e277c0e684b10afa02020e6c74f064a05040e68a1d00de01943a38723043a207c11981b1938a0bfc4ea86ef035627744e589d90f2e26b44d789b31252328c42489c7090a09dc0d8814322c2016c345883107d2308c13285370c7e1342119c141139d087650e87ed1362255441782f11b1a279c6758211848627820e6c06f0dde05040d58065064a3d1c3a787470e4619b440e882d0af63fbc25882d513c22b6c09289df039a08440fc86f106de3ae41a14211839a45a43ac93c706de1fbc10789ad134e26cc4638b6310923f641dc83b702ae225411941cd864609c20e2cd671f35050603782170dde019419287531e8e1d3c3a387230a3a148c290800d02ba1a2c2a085490a8a12c46c582d505e2071440e89df138a005c0a0835b278e08743f78031135a09cc4698bd3039a05d464a821113923b4436a4211945a288451282491e81050610881f90f422ef40a08b3b06ca05d423c825b15ca26b44698b1884b7295452b85a909c9071603786ef0a461484006815d0d1615046c582f10962147403283250e9e1d1c39189df13c203ec5058a25152a294c1b9844481f730147d3947680df096c13182c504ba1d1c3a787511e8e01bc07d825b038a0c943918cb507060f14561933927f626d467f43c58e8e1d447a3832500de03ec12d82c5070609740e280650e4614749aa83c50bf6283402b8a3e878b4f1c77b8389900a4fcc98a43838afe175c290851d0a46003406683830cae145427084e716750e0e0fc838301a2026c187862d2472183a1c1d4130dfe13ac91f40cd81ae03345fd42c584ba1d1c3a7806f105d09763a387511e8e01bc07d825b038a01943a9882d04c6097428e801910f618249f2425b838a03ec3a7832500de01943a98f470ea21d1c391825b159a2b0c55289fd26724c44364825d19fe261c5b19035100e2a5c1b28f3515b50976173838b247647c4066872d0795096e0e2832500ca1d1c391825b142e28345098ecd13c628248cc89af134e328c5b18f8b100a28142f6917884b7071407d806f0e8e096c12e89d913ba0c943a7872315f21ddc1628fed13850b163bb8e1d0dda36343eb8df91baa2874864880484bb03ec12d81c500de01943a887470e462a14540934d13da1ddc3648fed14a20b9c91d8ba91b1a405212dc1c5064a1d1c3918cb504b62a145408a7b13da29943bb8fed0a8e29444168a7c84b71d1c65a81c501f60c94032872313a616bc8cc89af134e328c5b189d913ba1ddc12d9035010227ba12dc777055e3fb43e2825d13b203de224805728d6201407b8bcc848727344ea8e091ccd071603789e081f71d3c192806f00ca1d1c3918243038a096c13182c50e461d1c19280650e9e01bc07d8243038a096c416852d1b1a0f0c1c441c581f620b40e242c5958a286c55389ff146a2a242d7827705b21fb43988b1e84e3283476682c514110716121806f0e9e01943a381c504b72b4450c8ac3146627f499c861a838b01bc3a78747196a090c07d83b1064a01943918019038a096c7a68809137626e44de88d316fe328c1388a0f155628a44f982771c6509c66a38aa3153e3a94534425b943a1c04a3587ed1d9a26b44d388d316c6202460c827705b22c7c5f3424381f601bc3a7832500ca1d443a3836504b60e0c1218271078a47c46a081fa838b07145684271905a03ea121c38304b60d9407d806f00ca0c943a98f470ea21d3c3a383c923e2090ca1d80cd0621090e1388243061d0f2641683c5943a006443d856514810e0e12d836501f601bc03283251e8e1d443a787470e460e0c6c6838995b60f146a08b788707411c3768c971cae0ffc0068053066e15bc2c189e11b8e1c4c4ef433792ba0f241e2882d1ba5096e12d82638dda1604203851d0d01096e07d806f0e9e) (ReplayFast.packedGroup 6 0x3ec469a8357002630cc033868b07fe0a9c17682ad1f721a2439189e115323abc4e480151046325c63289d917de26ec4de88d318a615a465195372a6a09fc9348d9913c9004e3768fb11a6a02d401180150286058c0168823113620940098bbf05c630847f8857d2341004e41186ed00ce2a6400a84430416278475789c90656004a105c57d08563f9a016c0670dda3ec454c81631a6a0d5c05a84431f724dac15491ab05aa058c0a189e11d5e019c4e4882315b6004e3ac89dd1bf2082c4ea89bd13822d8c6518849139e272c00985a5005a099c4f8401393a2270c4e3801313a52a6695e874f15133efc3439033080a0ffc01a902d1481191e6d186471359091e36b824694ef1d447a3835114eb3ee49b54a739fbe25d47ee4a639cb6010c41582f2947f148482a81f914823a5451f4a4d85c61c1c4564a498206001a523d05503f22c245fd4a418e361c7c2768496947f1e4c3b94a298dc60fb24d4c36d193a015c4e089e310923952482cdbd0f6123f619885af0bf60cfa401c8030f910eb61878799075a094435b4773a47e0c3a35dc035006218b2249c00f0b32124c54f41b586e606d4a1044898d765162103c489040d174e1778d8a8743257c41782f1002a138a0efc8fd018f1a044e88eaf13c2077c51f89a9018e15844e38a2903be0e8417780d913ba27544ed89d3138a1c9c2f483a28743031c4d48a3f03be2754514868113ba03644cb856108861a446fc83a08ac324145f8455585ce419c2e9842d246e440c16682cf0ac200da0efc1df1d5e2784277c81f1395077e0ef89c2874709dc3fa41df83be3ab406c83b114520cac4ea8eff0745132e5239196874727741338a2913aa271c06c89db13a61dd43b98727191e17a45e389b30fea120c42482830502307457043a1938e276c3938a4113a5077e75785e51d5e278451489dd07621fa451f89a9018e1db400a84ef07360e841d1803723de10c48ed8ba7075e0b1c4cb84cb092a20544d781df09e913be4d48a3f0eda031c514868113ba205c2f382af07621db435a86b722fe2fdc20a842d09de06740718039170a48f482a8d571bf24fe44ed89ad0eea1dcc5e98cd90aa928a651489de948f101c82a813b0d1529165338a9714f2331c5474a3f8d0228fc4e84a418bd2351c3fa8bc7135a0a0c1408bd31bde154a51fcead1032277c75680d913a627747568819139a28fc4ea85a928a128fe06c89b112aa274c0e289d4947b1c9c6a34a3b8d1604ec72b48fd9d5e23f2340c6811d5e3c0a51cc9cd146b1cb44eb468193522774063876d14523ab406c881d0a3a287456d86b71bba064409d8d9b075e1a0467486db925226b436d4a299d5e3f4a513cb7f1fbd031e75780c6943716946924a0394e629c44f58a6d1b3a28843138a06936b27cc5568aa91452283c39286278cb6189a063c9e11032031a4d1ca7315823c3454a40c7818e3abc2f240c793b6031c40f8e7a818f27744d180c70ee223f2063c81d018e2b1a4d1c9dd13521b5c4d186e513aa1a064e183af13be272c4eb89d3139a368c2818d2d0d0126a64ee8c6913b1268e4ee89db0dc62f2a4cfd3391585146636b851893371b5c343498593a6261444685790af615f42b789cd13c238244ee89cf18be25444a7892916fe3f743f88055063246ac040497580aa25d24c6c503224526162bd89d4911b15e42bd888d13a925d618c91aa92db1e4438d49699c52315469444e3880e1bb42c0847708e6138c30b4953900240042fd875919a649d24a1c6d70a3a3eaa4a0c27f169d24de2d49464926b2ca458f45359426278c4008a170d9214d2488c9db07ea270a47ec81d13c116662cc936d11d60e0c1a1876304ce23f42d791c914465134541837319621c9c2c4822091fb289c55093eb12da394a475c8eb143e27945168a2f26b642946cc48eb91d650a41b98911283249a2475d36d1bfa51ac4dd872711a6314c52e8abf195627e2067c0cf001114d65028a13140223f429a43f58e4e0fd2472c965208a2222461c25526b907f64f781fd152922fe0bf865919ed22f639a90c6915b266481f804d243e41f244ac5af115521fe54985af191d21f694589d081d703ac4e2487b9fbe2a8242cc0571409214680b905520f607e459f923f006e497468d484b988e200e4da90348feb16a45e3870522c104069448ab5254629b455e81011551000e2d780028f5342ac3f847979a02269a3c2c5750e5515ae2b58cf08e5716a46aa8552808f0b8c023460398ae2faa256c60321b504062568a8e809f276c39589d68013002408080068013013c08080088ef3288c8cc8a268ec317fc1bb88088ea70cc47ef47478dc631c2398c57d086620b47f3801505e23f0a396c577198d1a162bf82a302d61a142ea854c8e531e9c344471385c60b345ab810723411c1e171819d059a2d5c380c10701051bc62bf85130b151a063698ccc82db04ec0b646738d9a140c81e88ad0f961dfc42f8b228c7f1b5c7fc461d8d922c7c3ed8c608c3715cc63346178d2a2ed22adcd4313762f4c629855b17ca2e52307c2e915f918262f685a50d8238a44dd8929035a14da2ebcfbf015916fe3668739029e19f22c5c57d17260054371843308e614744d145658f4e36fa2b0c19d00f515263bf8375100d000e5b580031fb9151613e805b053114b626287688a5319a438541e584fe))) (q (q (ReplayFast.packedGroup 6 0xc7c4f6411993c2035c1d78eaf1baa28748c789de81c7003c6ea83af02ce25141ed8a1d0ae23b1455d8acd154a182456140d793c2004c04c80d702320bb46c6816b01c620b46ea8a1d032a277a071c09902320bb46c6816b0dda441400980d713c23abc4168e5b01c628746fc8dd50f06201420a8455137626e40f48bd316fe154c3f68a9682d71bb408c809905da44146c6801301ae2784757800f014620b472d89c901c61e0c20a845503d2277c0ac89d503fe273a0acca2524660df4a3540e38dda0bb483a816b01c61eac2aa84c10ed1046604c81590026277c0098099105a287406b89e11d5e04647048804832b2eec08cc9b901bf2dfc06f40d78132046406b815981463dbc4e440d78132035c08cc6ed05da441408c806f0d121a1c0b5840507fe0d4453a802682331bb417691051cb604643c1842d08aa29dc3d541198dda0bb483a816b105a396c07187ab0aaa116c34a879d1c49038e37682ed220a10141ff8351004e3ee48d540d781321bb407b80d705ce123441692b31752056480a87512475035e04c80130dda1cc47b789c902b2325c7a38e570f060ffc22a800d1cb619e419b40998dda026406b8d8d05e6038c246800f01ef1bb4037815881c7004c06b80991b1a0bcc00a89e11d5e065400780e313be0abc4ee8119041603dc52889111501082e52a8911153d046652e8911157d03de2d78727191e26b44d38c5316c604644f48a5b0d92496407b411992222762071ca19140a278c50b8a09141a467450a8a13233234b46cc40d78132187c00989e101ae3abc07180a313be046450b8a09141628348ce8a1516e205865f091988233274408c8a85154623f452f411993960cc408c8a8314f608745b841198232269c5b1903513a50466198942110f5038e4f08eaf13924c444ee8859267626a206bc20b0132004c37680d7001e028c0fa835b015a1eac8238b1312ae05847df840516ee1c6c013859f0b2a11543cf80e10e8e046437e40d78132004c4f080d713924c4442c934d261e015c50685af0bf645ca06bc01304160abc04c86ed13c2325c0ac8e570e4601947a383ff001a00e402886050dfa038c1cc831706221c5418c80d71c4a043420a85e7043a201431e89df0fde26b45e989d113ba15743be8cd8843b26e45bf83c48417026400982f30fae20ba0acc68904161a1a04cc0130dda2784114832b01323abc0ac80a313921d6468f89b913822dfc42489dd1396277c1908d59076e099c4fc415993c202643768013045200540ac81950546087467a849315450a8e67a8a8513da2a043648598843b33d42d788eb13b90656376884282b3004c4ef80130dda08a44ee89e1013220bc3178eaf088605641fd80ab100e26e44de8b7f194606544f88a8b154218043938a5504ce2d7c3e341958bf621fa055c8b90155056604c89e100261bb4114927513722dfc4e580df02b20e0c2d189c1109226f46518015105e160c757832b04ce1c9c6ac8f8b0ef21f1c18c836f0ec60dcc27b87d7077a11d40878431112618b4085810500620c4c445826c82b32a842d78a8281bf51444ee4099802620bc376801304520564195801513c2160c16487590132058c3448a4b0e46027437e803301be1ae471281950c9a15b40ba876d00e20b0c5188a33143e2794486907f0ef1037e37681630d1202742198c9681331bb4009822905921d644e480150b06139c0ac87d7065627845898783085a10cc21891a301be0a8c156845302d6021c0138099006e1e7c0f68ca90e3605d439187d9043a2a945198a6104fe302a10ec32b09e20d0c5db821d22e913c63ac87ed17aa269a151c2a31f723d1c3444453802a139c27840df93c20c6414f80df0d161a2422987231e8e035c44985e7116913c6156816b1f7e009c38486530caa0382164c6ed002a160c2738013045205644f090770f5a1e0c2168039009a014c16444e78a1e101423b42c985ea0cac14590771ad60eb474c8311004e06841b28717016a465c4ee80e10eda1c542d187ab07d2277ca3590ff05921cec8ef42c9900e270442489bb125251ac6b2873b05910fee4308a788593273c29e883d10ea017a114ceed177d056603786ed0d121a1c0b5816307f6101401383ff0432056483b897882b30cac009806f0dda1a24343816b02c60fec007801513c2272411481590eb20b2438d876d09e2139c9fe84750b06355a1fdc00f20662d9a114c9c9001e27840ea8ebb235a1ed419581590eb20b2419082291bb22a145518a2711a10b264f48a1f14b63a9c4a04229864208a44fb83830eee4ff2114c2671306522429741958f061ae471281951e364e0464b420b92ae10141ff8a4080272784009820b045220941fd89c30dda208c2388eaf0afa363400a8c6513aa0bcc2e28c5313b627744ec86610d921a8c20a8dc10ada11d46f882c909ee1424585830f12ae1a243918dbb169517164dd89d9100a17b455089bb204a274a1fdc9e10dda004c10584711d5e208c1fd8569993e2752238d2bd0e9e255c3438f730e3d10ae681857107d21904659855281e726fc4aa89bb17a624a46818571209a40ec76980f31c190fee6ea801513aa201458b8df9100a26ec4df8bd312aa2744320855309ee105423883e907f508a600989c910460062105c013104608a2009c6ed00ce004c96d80fe805b01c42e240138dda) (ReplayFast.packedGroup 6 0x44dc515435b903a1b943cd881f0d6a105435b819115b6206406c89cb13a227544e989df0bd20d6c4e2872b20aa37e21adc9d30b5217a420a86e520e22f242b789dd123224c45e98b7f12a2368c62e89d7139a117c11143438b82379a19bc9e11dba31e46fd432782d20a9a18fc37322710c4e171907485ef16a465342eb8db2132c3e68ede8593206406b42c38dae1a220ddd2bd03763ec43a786871f7e2a6425b93171a1652920ddc1bb2925091e4108819058611c428f8099048d0b0e3a78687257a019c96d846485472b6c1f2843b09d2256c175429b853616d42d9885a85371fc43f683350e7e216a142c961134e19dc3f7814306324a8212ec6ef2399062e32c8a8e805300044f0818b16fe1fa440e80288317036400089e082bb00042f2815d13a5042e2cb810a82bb00044f0881d02ba16a44ea415d96fe32220abcb1f02fe457a04bc2f11b15000604b8000826f0a2c07589c2800327545bf832716c23d2400040bd8d12057482a400196fe025c0008fd513a9000604b8001026e20045bf8a7d017a4e844158a84817b2dfc19387f1222e1c8c6b485bd001e231413c828b05ea29fc36b868902860a6c4158a851f6a14ac9a6883d02ba21d401c8060812f20b4000c001139500a650e8c88800323745bf827915ca0db4391948303aa00a404b866d009e055c4b680011bca2a02000c51f16fe2b9439188dd06da520c0ea8029012e19b4027896d0762000433688c504f20a2c17a8de517f90006014851d105200a437a8b7f194e2b9439188dd06da520c0ea80970cda013c4b683b110021fa46ea8d211e6226ec5e98001241a183c4ec89cd0ade437c4e94001812e2dfc5728279118a0c9c00082d50ce22652000cf31138221244dd8bd316fe2b9439188dd06da520c0ea8029012e19b40278157064e309c6538bc5017a12cc13c8f05118a1f9c2b78b5313aa3b940008f390459055e298813712da003a09bcb7f064e1fa41e2409796fe329c57280290f6623741b68bc5017a12cca4182791e0a0c9c42d897f0e86062c381888880532dfc65388dd06da2f1405e8ae50966520c13c8f05118a0c9c0ab803d10b6215c42988b710e622040308895012e00a409b899482af0a5c14d82dd0252277442d8ae702ad08f61e9858d0aa6128c70084d507fa2404214422989f617ac320421d8d0e337c3b441cd8bde07320bec42709aa136c2c641579132055a0afc00b148102260718089105d03a675783af1aa6081485940a9aa262f846cb408993ba022406b858b002a038c37182290b062784074876d1d5e1adc05480a316260e9c310819b24261bf41ae859f0b3611dc32a810c81532784074877d1d5e1db404480d70b16038c37182290c5e110c4e589df02fa274405489b9137a2dfc65189d70e6a46643fb8b7d02bd02a635b89d30bf602a439a9124815317ec2d789531b2e3c2c0d0847903ee02a20beca51150e27b453c8a7b14fe288c0158373200103a604480d70b16038c371822913c2277c07481b902fa272a0dcc8050156201a0bec9b9137a2dfc65189d70e6a348c3fb40e993c2277c19580a313921d645f789b913822dfc42489cb117a0c844d540898c5e038c06b844313c2003c1d2816701d2277410e8805137626e44de8c5316fe238465181b913fa2aec5528ac316aa3b641338c4702fa1f2439b8739099e141448f892110be2bfc2d880890b1d06e686c81b902b22a7455a89f50dd616bc36486a10f923d6c2c6421d82ce1dc44cf877706f627dc54f8ab50e6a056478589a71182046608c858e81d303a44ee417d82fa1e341ba897084171cfc84d949e81d3179c06b816713c2038c1d2800f0c5e110c0b5820b043a0dec4fb8a9f156a1b3c2ff85fd0e6a05644d689af134e24a465188c1188e33343bf885f15be247c28283f9094203a42c8421d81ae059c4f080e3074a003c3bb8231153a27d42d786c9043a0a141b982db02fe201c2af89bb0fb6314ca4b421d874a4ff44e4800f05c62b6c88487b506ca1f44a3583191bea0eba105c58301ae278407183a515864b7c1718adb0416272400a911b221244443da8365247e08f4286842f1bea11bc74a84c520ed082e1718abb13c20bd41b689a5047a10542b6807f032b442412e87b482d70f6c17d8cf30bf608c455240e3905a038a0acc2310e6a0dec3f641198e6a1fb44d38b63135a24a440288090c7a1df40778adf11ea03a425183f1090d03a6646853d007a3b1a071c82501ae28a406b882507da0bb463180e301ae20944f080e9137626e44948bd316fe04643b6879d032a27740ac927b25221cd43f694e3281505664dd8bd313ba0bb43f3856f13c205ac0518b131392442435c89df082a26442a9873502b1065691b898082d728744f089dd02d601549b58319067e277a0b5ca1d13722dfc4dd89290a723cac5438a7b1b4629fa08cc2ed0fce15bc63188250d6a1adc20a910928a62c4c02a8dd5143a154c29c8a7881d30bb463180e90eda1adc88488ac81d303a44f08dd5014627245268ae90491038e4f08eaf01ae209417680e3002a37e408c80a3139206542f3929102d626e457482490e0e260497a8049246e0f040258b5708620a9c876849522b616820cacdf913c23abc07489b913be05ae42a8b7f075e3abc1768d531cb21fb418c94ff2816509c9b58b392936015417b8b890d9e)) (q (ReplayFast.packedGroup 6 0x3de06c80f690b72aac55789f30d922ab40ef87270c91175e2be846e864b0c942eb93171335135e42c8aaa818b2dac5bf88e121aa14dc3f88c8f07d6031442b88531072245426b485994d638f46338a8c90870b9c40f8e5b0a4a261241fc5ed173a364a401c9e7139a273c4eb89d50b4a33e206ac0d502451fde41189de8d8b297452f8a1f14b627a413f86c488df11bc41747db8cb221023ecc0a30f920224a0b44e792622f4c5b589bb0a6e139c29c426b937609ac4df45b1937223844dd89290b6214e405c858e8faf1d8431e8ade8fa3063ca6c47c9921e003a3d7c8e310be528a301c6031bb51eb62c08f808f57086471f45bd905a20ac04b85bc8d471604351479f82c62cb43b89431102d1e36360896f13122eb447484851bd51dfe3608659132a21b44488ce712de26244be822f117623a42428e65040d12ee125888a8703162c631906b18c90d2e06c838118660aac1a580db073644745c281a30012504a1c0d1110efe1ed440987210e3612ec1c0477f8276068a1a5c0d918660aac06d92d72a2a0d7c83987a104360d2a09ac135102d0f7e1ef86868ef71b5c3cd92551e2238946548d7923461c644ad8721240246b490b81a08b131c9c4bd89ad1b3e16243f6477981a200223b8c1b10d111d8e54686471529033e06791aa8ebb0c6419091ab1392033e1cd8ba5019e2e123a8c6a521a6408a111c1690dca2da4111868b0a96119c38b4747a3424bca3a1c9f309a227ba248c491242517ce4e884d18be617a426889e08a2f275428b8d3d13c119265558aaf13e61924989451793a2036428b45d98f5e30c44f545cf94d637cc55540b18bb2342c2e78b0b01622cba103c76f1b3e3f3473e82070f891d060f890268e7f1cd41338fea8e6326244c38b7f16c63ccc6b0885e8a5b019c42890550eae067419cc1f921e10be64ba87f085bf33345cb8e7884d724a45e9833881c727844158ba901c6505a0e9cb6317b5072e1768d8d105620943778169002e0b7c0e982f904d624b465281cb0a5911ce66f868708ee11cc606876888e71a1c23b84730ea23cba38bc3c9002e06a2312c6ef06b602f60a080bc848b20a404c86ed0b02147437341cf80de28fa0d4c1690dde0bbc0e781d3048a088c8188c330351090603e88210a3a026209ac03500621892098c131026a09020c3c8631142061a38ad2ab25391c2658d86888d7b1af44d14703a5161c062ba89cc8c03272c4ea89c713b218044e942b5856a1b3a37ad2f118424682373c4071de51b560fc90548da728144258a0a8d9f4b441d546c5926a4b9a351c4070dda3bcc10b80148d2f20744ea40fb81f64092300c17f0c01175e19285d68d2b0e6c7cc8ba48cf31c1c82a46718a06273232ac03500622c120bdc6d51396274c4e1817502f63e2413386b7063a1db473b88028ca72094179425b93920db412d464d8a9a342ca9f90548c97192c367899c8c9727ec3628ac08c5b415428e819d1b6d17962f290548c43299c3698a948c3b299c3658a908c1b273436989dc8c131b4c4e14601a1ca315c7cb45fd93c6281c3698a168bcb0644713454b82d241c4177892d0a960aaa2e4cfbf0d1917163308777217e20144dd89b918a6215435184d51b3d06fe01b8399037d157e02787ec89430b4416781750abd105e3bd870c870b241c48181530296007c04688348673255421542b39b721c6a14cc5310b0227344ea85a90aea0a644988bd316fe25444dd87f1126e25da14cc2770b5215d41c2841708363ffc2fa8299137226fc5bf89551ad224dc2d38e92853301cc13b8ba30c7a12841598863118e21cc41c812d15e60a6419c8060894325442504385a12226544448385129e26e425045c191c22dfc50e8c8f0fda1fc42c7858d0e7a1cec05d83d509aa393a2dec3a101ad167e03389c48b3726ec4948ded1c1916661978d828b2b4cf44ee459190421fa456086590aa9062e0c58a908abf0d948da455d81ae0fb2061c2d70186234c34e45559572208455d452f86e61ddc29789ef02fe0b6c2af8cb9100d14be297877702fe0b6c68891e3236626ec4698c530c3914be4f889eb0c9627b2295d42914b627dc54f8fcb2001143e4fb823113e914360bf88051376314c354928513a105ae1ed85fb02d62a8a27ece51157e1b1c53844fb98aa4e92278cc5d13b913ae2b8860889d31ba43ae896684173b3c2fd85af206a20246a1863d0ec220fc48e820b17a2154c58e893109cf0fc427e420b8cb217ec2d786970846082c2438f0b0b1a1d0445d89b12005118e50589ef14a62a5c2318a24887b284451590b514b227d421e8aba897341ec25c815e89b70b4438082cc899f1c842758e3e89971b9c30644b386820aa215cc5f317460ae42ab44a18c7a345c67141198b5e1cd478587ed134e2d8c4608c430231124e21986e715ad11be37187470e6111963fc82ef04e1116e2d48d470fe216342c78213094e02ec82e445585022bea229c2e3149a01247f8442994f2169454642e1832e48b4170913e884f2b0c3b194c087cb0dcc2e48c0914b10f8e6d189d687bb05744dc43c78d6a546c1f189a084932ba4124880486bb0d7451941d1943a0f720b8c3c703a2074c0c8817087bb09844ea43c5934e2d8c80d43a78372028c5f743838d160f745a0437b8aa62c744988bd311be2dfc4a88c5d14d20dbe6d18a6c86bb) (ReplayFast.packedGroup 6 0x1ecc2dc89e116fe1fb42f688e10b1a129c3f882130b1e02ec33683d1003e23fc1fe8577000500e64ea89e10bda017400d85b901d200e47318fdd0a6e01541f481ff12263a6a0ffc9e1100a1db4a3b8bbb27a60194343868d0e361bbc4ab82ed096500e64ea801b00ba03a44f085ed0cda14c42dc86d7100a1db471286b7082a0e0c09d80390e46266c1f481d39c5a14da01cc9e10bda18f440288090b72351c5e381ff135a269c4d884d9118225542c780ef10be2b7c47c88830072364c0b8853d0a720f44251857707f905c601e80b9012900e63b6869113c217b42988a21144a15dc62f86130a6e28c43c7803907d602bc38288350f122802074c9e10bda16e44928929118226b43f687f10426163c05d858d094e2024402863d01de136458040c18b7226ec4dc89bf12522dfc4aa8a1b18be0dba037c1df18ee157a02ec05d13ae006c41589d50b72277439689cc80bb006c4e689d713aa16e400d805d13a63ea4037405d80ba27842dc85ed224a03a42bb8c45124a2dac49488c1129e26b42c786430fda1fc40728213018103a651090e5149d01762dc89b916fe01bc02e89d280df14c43f8800f01464f1c057951280bb16e44f089b916fe157c37d87f10fda084c4df895511c217b42c6858f094e02ec02e8a6d18be417202ec5b9137624a462289cc803727544f085b90a6203a400789d30bda082c037826b003634748b98a5314b6127452c401b84d601bc4ea805d01d205c43d989e10a62003c4e985ed088616e44e481d3135a269c4d88b631182255440288090c7a44942c6858f28521364077865915be22244418045012a006c05b87af0c89074e29880e9001e274c4ea89e11fbe0c6403785b90abe09ac105805d02e21ecc2f68df903a60a7c4e2880919a60d943ad831103e2012c813426b81d20174415817080df017407481711056082c4ea805d01d205c437987b313c214c400789d30bda16e46fc869f138a09ac14f8d97100a2024717876d06ca244c037922f177a11840fb826e853f000c4dc426b8a621bcc4f0800f13a617b44ae829f04d6274214fcd97101238bc66983651226388c1ff829f00a60c42105c9c70fd215f410585bd1b1a01744ea80e902e21ecc16a89e10a62003c4e985ed0b720ae44e4917313950ae633685ed0b720ae44dc8b7f11c21fb47ef858d0b1e084c25380bb1386417442b86010906115215cce2f19a62b6a105c9d701d227644ea805d01d205c44f08531001e274c2f68659041620ac4e385591392272c87290e71372013c5bf896b1be9082e4ea805d01d205c44f08531001e274c4158405138905c629880d7116103a63f4817101d215f4415846e81d3082c0b886e300ba27544f087e90a6216e428b82b901d20224a0b80a3071e10c421684cb100a334c3b686b71c7e07dc0d044cb8a6227544f0820b00ba0ae43f48089282e028c3cb89d2871f06dc35a86b9027e1db43ce90c50a7e1b8215cc51704161b8c02e89d513c214c42dc80af003237e44e480a313a60e3c738804f0abe27444d689a717a62d8c4e389db100a0ae43fa438f882a10c4216838f0e46013c80b837f0f220684231c13f1c7d0e3e0ff89d0841705c402e85311056035a0b8c6e300ba27544f087e90a6216e40b880d7015e082c28b84630c6215c426e80a3219224c44e98351900a352c6ad420b8dc610cc78a87830d721f3478d41718dc627544f087e902e215f4219846f0a4a377473889d30eda013c35641718dc61a4402e844313aa27843f485310b72145c10580a90112028c231843d13ba274c2b88da30e6a26b45e38ec103fe05c463d420b8d2227843f485310b7202bc231843d0c6215c405189d309ce356c20a8e71009e157c5e38ec118f626b40b8c05b0f7637ba02ec20b06a2074c3be835113aa2784298866f0146274c2f6820b0516017437b82f1105603a426587e7071e1e5c4028cd30eda1ad4216845f014a05c418840e993aa16e429887e901d11df64f0805d0efa20ac58a477d86a2074c105435193aa2784105805d0b721df41a889bb13722dfc6538b151056296c50f8e9714b10d463be89d513c214c433780a313a617b410588050b2a0d444f0477d8afa14c433780a313a6082c4ea89e10fd211bc1a8c3510ef919be10589d513c214c44e48029137219bc6e288618bda1ee629289d28cdf082c4f08531005226e428b8dae8417017429889e113aa082c05189c90a4a145c6fc85b9138e36c44eb827f0cde26e2105c05d13aa278429889d30bda082c415879710120d9443087b9138921864f085ed1b611ee6575834100964daa3cbc9b916fe0f8e1f189dc84171fa44e2882f13aa27844e9805d0dee14c40578b6905de15bc2be89cb0b72276410587b921c9082e5158a25093a082a02ec9d513c214c402e882b0d3e1df443089d30f2e271a430c00f008627123cbd0e513722dfc7ef8319014227123bec82b13951a7e4ea89e103a614944e9840593960d462dc8ca70f2e271a0e9c9e113aa16e40e9405d8fd2017441741d39396329c4e389a703a6274202ec6f7088627544f087e90b720ec42de82f10ade15f428b835100ba43244e28b4727a501764f0805d13b90d461d8844306a2277402e89c486a30c9c496840506a101764e3866d0b721a7c02e89d101e6137461b8d630c7a253c3be8ed48d3f16e44e8869f0a71))))) (q (q (q (ReplayFast.packedGroup 6 0x16344d68c5312ca0b3c166807102ea06042bb857103162a445478bff1756527c32383d5070a05f20c0c5b91fbe31d44d689a7136225944948bd318a623044aa85371da616ec7ff858d0b1e08a425783d103162a445478bff01ca054c0c041e985d2084a0e8cb8313ad029e001881b000607a440f80a701b2274c4ea85b90a621fa40e88cc304260b8c5df911b0d7e050c10e875d079a0d2c4228ada843b297c52c864714b5084e00180d913a627541098a5f14b2296c50289e902a2191a109c61f000603644e989d50b7207fc4d689dd138a0cc4105c9d70832270a0ffcd470fe2329c76d92b483a3029c0e841e9814e000c2be881b03a1074e2dc8a5f14b21cb452741d198b227542dc85310fd21b6c13041cb8db60742053c0a709de000a0acc5370362432a053c039000614c40e581590ade279c25889c513ba27644e180f7014d072e171827082b3275401c80030b721fa40ac801501021bb42be80f708e60fa429b8929135a329c9a3415985d209c2077c9db0183050c3b840a787ea276a01cc81b000700e441580390f66000c3f489e113aa272c06089d3014e0b8c077856f0aee3c7c4e640ef851617b42dc829f101218f43b080ef129e190c75883b510c63f7c439805e81df16e4645405f935a269c4d889291182255429c858f209600f402f40a793aa16e44f089cb0182274c2f691731392029c4e240e986622712060c039000614c400780a3015e27243e4801880bb2d8c460880900ba2012053c5ed0b7214c43f48ca7066226b44d3833f12522d8c46088090c7a1d842c6858f1f660d9426c80870f26217c56f8de111f2220c47a802702e202d41dd853d012a15dc1e884a304fa0ff4755848680bb18f42c6858f01de13645e640398006275429885b90072145c05380c1001e274c0e5805d02b226e40748b7f11c21fc42c783191f5d056601c8517018227842ca880480bb14c400789d313c20abc3f48edd07b601742b8844302b2201431e81d3135a269c5e98b8b13ba12b4714889e83a716e43f88fd5194e0c644e48ea705ce2ea480a831082b314c400789e10fd216e44dc8b7f13ba056407941cb93c200e40608531001e029c28b89d50fd216e41b292c5137226fc5bf895513ba056462f81cb1dba03cc1ed41cb93c21fa401c80c106ca4b14001928301d1065e4df895518be299c0798a0681d326e45bf80a713aa16e44e493f90032025c377856f219103060538039000614c407480c1032e035c36b8651033f0b1c228419781820d944ea85b913c2000c01c80a701d2505c1c589dd0582269c5b180e397462742060c0e3000614c44ea85b913c2029c07486d7282e030417391e50d5e06745d480a313a61b8c02883e72282351c4d88955042103064ea89e10dc61b5c01c85170a62000c3f485b9014e03a4a0b80a313a6030471e8691055e27741608a450c7a26b44d389b117162f4c4aa84ad18be227a071c7e9105e000c3f4853113c200e407482e7059a06740cf87e70ade065c3ec80e313a601c40e9807b085a072c35a41d397ee072e3b68352832f000c298803905ce1142074c7e9032e20bc17286e5032e100491b40a78006029c07486e505c103a601c800313aa1fa429885b9011238f407489bb137224a45bf87f106322c948d540e9807214c43f48089014e000c28b89e105c61c1c2c28e5b00922e141b28808814f000c01c851713aa27843f485310b72029c04481cb01d227720e5c531001e145c00189d50fd216e44dd89b910d62dfc17c40e9a58a20141b28777170a29bc54880710c9e317a053c00305c60974458405d8b721fa46fd80c11c42246c1c34039800627544f087e90a6216e401c82e300ba003c4e985ed014e3acc0748bf51bf503a60e58716814f003c17187e9011226145df8ad90df10176001803905c627544f087e90a6216e448785d713ce017429289d3014e030425e882f0c8226041b283c1101646ac4ee87b700aa31ea02ec9d510c2278201cc05d00721fa42eb8080814f1fa4421882e80731fa4298855d0071017600182e91d66020201cc9cd13aa2784298800f13a617b42dc89dd003739144ec40038a62275400189d30146272400789e10b72006c057882b0c624fe49e38da5135a269c87f88c711b60bfc27c89c4803714c400d805d13aa000c4e980bb0146272400786d713c216e43f48cdd03be00e42f380a70d16266c66f81e9043a131c12b946b0b4226bc1b2837d0eb2328c5108a31145e34dc2818e5f0f8e279412c816905e20d841e540a78a62006c02e89d50006274c05d81df014627244f085b9014e0f149a440a793aa278401c85f70a2e179c298801b00ba000c4e980bb03be003c36b87e919ba028c4e4832d1fca14643c1840b180e10e424f85a1014e00dc11580e9061a2ba45108a2f26b627943988e5e81d317e42fb85b913722dfc3f687f11e26084c58040398a62006c02e89d50006274c05d800f0dae028c4e48e2d0072278205dc00f01460c9201cc5b921923682001c05d0036275429885b90072000c36b8e2d2191000e4ea85b913c200e44dc8b7f0fda17b4470858d094e1fc4109858f017626fc4aa89bb18a60174336800301d20f4400f88ff07fa15dc62f844722462b0422d844b187103a601c89bb1252275400d85310b72074a001c039137624a44dc805d003627542dc853103a6) (q (ReplayFast.packedGroup 6 0x36429886d700861e6c3bd881501c9010e36b80bf0086062c29880a11bf2145c03b89d50b7204d42988df90d16058c0db84150c16274205fc1590cda14c40508df90a2e000c06c89d313aa16e44e289cb194e0cc440d89ad136227744e8892917a6255409880be8317028428b8077000603644e989d50b72062c336881f0396272c4e28ca7138e27444d689b104ee24a45e98955026222220e5c0430445062e001835b0a6202846fc851701b2274c4ea85b9009e062c1458bc9103e077c2af8bc7135a26bc4d389b1125225f446089550a7214dc4e5858f2096277425783d100be00f44ed89d710de21d459c883303ba20f20c5c00306b614c40508df900ee27542dc81591396275c2af89ad1252231c29c8537138e271480f912a82b3207c00140a181422754298800309260d6c0ac804f01b21fa42dc81ca82b30284372815908662b5a0acc0a10a620f2456d413587d214dc053c929135a277485489da8143000c40f800300ee005409a80d913a6275440d80a103be062c36b81e08143000c03b8015026a206c06c89d313aa1e6c05387e10dae14c471685b903a602844d6811592520452053c0030f3601dc00a81350a62056430986b520a2029c92a41e182b2000c06c81e903c21e6c3bd85630d6907a63a2800283c3000c03b8015026a206c0ef80d913a627544e689db0e4e18242a341c3939a28d44ee415982b210dc21c800301b2070c3cd8e3f0d6e04fc56d41c3800601dc00a813510361f9c17980d913a627540ef894303171fa42dc804f17f2157c36d89af1436328c2ec415980ee1f9c1798003002a04d440d89d50a621ad435c81b70eda1e6c3d28811218a04fc7f2856d24ba013c5fc81d3139210d44ee41358dc615f4219881b1fcd039606c81350d6e325c0d040cf992e493205bc5311c7a1fa41bd8a44814f036435a86b7249a325c09f84391cfd02862dc8fdf0fda07fc18c8723056501de03b8003014215ac0018077014202dc0538816816f1e949228ced2461029e7938ada814301dc00180d913a627542dc881f01423f7c3f683190e46206c0538f851866033c81693f70f361c6a053c9d50b72000c03b881f0142206c06c89d30fda1c8c7ef831913ba062c9fc8da305d223ec95a895705850286001874513aa16e44d889550a6237e428b89d10c8213dc00189ad00ee140c494853707d22f4c2a989cd082a1b8c2b0906680ef0abc00180d913a627542dc80a70a2e01dc2b7881b014202dc4d689af134e26c44948bd31182255429c858f0c8627444ee8229007a03942ab8cd913b2275c39a822e816f028403b87e30006206c053881f01b2274c4ea85b92a263f7c0c58319019d028603b87e3014e000c06c89d30a62056489680b71fbe0c6415480a11fe230843a340b78cda01dc001881b014e14c42c2881f088615bc28b80d913a627542dc89ad134e24a446085390a6e16342c789dd016e00f425183d1017e382c33289d882b319b403b87e30fbe000c05385310b0a207c221856f0a2e03644e989d50b72062c4d68181125205620c5cfdf27f20c641cd8f87174906062dc89ad134e24a446085390a6e27644ed858d0b1e00f425183d10cc2382c444827b138905f677489d8829f16e42e68c5e817f16e47ef8c75135a269c4d889291182255429c85370b1a163c11484af18be00f41e880e507fa382c47c8881122a217c0b884870eea0784599407780ee000c053881f0072145c06c89d313aa16e418c80bf028e4f1c95a8ba5010e163c46089dd134e368a0a3c31901b2274c3ae8c330286087205fc3190006207c28b80d913a627542dc80bf129e277405b8c5f124a23042c78087174a27249e3832105c6257452740bf863203644e98b7f11c21fb42c6858f0e4611e40438ba5278e4fdc5df8c330d06172205bc31913aa16e40f789d10ae214e402a91ab138901de01c8003014e145c06c89d313aa16e47ef89ad134e26c44948bd3118225542c789dd18be01dc05b8993008a051c05f82e312ba27320a3c66d0a2e275413d89d10ae244bc81d84af1c1502de03b866d0072000c05380d913a63f7c4d8895513aa145c2dc89dd18be26b45e98929016e02fc4e881318ae2154c6ff9166817f282c50386ed085502de00180d913a627542dc80a70a2e00e43f4881f1fbe269c460858d07b226c44aa89dd18be163c4d689290a620b8c5df895d1c6a38f44358a4f14ce198463a8537095e00f405f889711ed01de4ea85b9014e145c01c8003103e1fa406c89d31fbe27744d68bd3125205f405b95312512062c1718bbf00ee15c42ab8539069601c402a9343038630f205bc00301b2274c053851713aa16e401c881f1fbe269c460858f132601140be858d135a2594157853103020b8c5df86bf016e15c471e8a91151e330c3b187351996527c4f7814f028e0f440478288816f16e47ef89a71182163c022858d136225544d68929135e31d429c8537045212bc05b80e500aa0f441558143043a017c81e886f1102245442f883302e2121c3ba8369026106067ef89b112aa26b45e985b9141628145088a130ae2155c8b2913b057633620bec00301b2274c053851713aa16e401c881f1fbe269c460858f0b1a26c44aa89ad17a624a414589dd18be06047be89c9073607a40be4181831615c42a991671dca38046ff417d8b723f7c4d388c10b1e) (ReplayFast.packedGroup 6 0x10c00180d913a616e40258c5f0c8208a428080a7135a26bc4d3892912fa230429b858d0b1e16ac1e88093012202dc39a805f0d021bec243891d000a007a02fc5b9134e23042c780930b1a26b4494853707a216ac02f8f7f10a6197c48a8e05090d017e2dc89a71182163c049858d135a24a429b83d10652001448e848703ce47a2002c66d0b72269c460858d135a24a429b83d110ee001402f8149043902de1e883fd1c1623e447f891510be007c243877503b21cf429440a793aa140427b89c9001a00e4050804300ee000c06c89d30b7214c43f48895084e1fb478995131e02287c52787bf0f6e2bfc3fc827f0afa1bb41bc8015065627a423a841502ad012e4a8894f12522dfc47085370fda4fdca89858d07d21c8c23c85c8801b275403b8043007200344ee89c9014e012c05082ef00ee010c3b540a7814e05644ea800301b201dc02180a10072145c00689dd13920a2c02580ef0dda06c45448770814f05643f489d5000603644e980770086028401c8517001a27744e4828b0a6238f40538717036602dc5378a5b0642053a05bc5b9190e233c52740a78b7214c43f481d31c42233c522404b938e276413f916313ad003601c89dd001a000c40f8517008627542dc804b1c76294a025c04313b200e40068043009632d42988e3d0fd2000c28b80d913a627542dc80a7029e317c1998951129e314c43585c10d4e0312053c00d1399012e298800d1c7a00e43f480a10006207c03b80430a2e03644e989d50b720bbc38b84bd03a638844ee8c5f0452073452280b706ba29b42118da30e6a458c22a89af045e218a006c0390142000c40f8517008601dc06c89d313aa16e4298800d03be012c3768df9014e14e429b805507d202146bd80cb01be24c2065c5311bf216e43f489dd025625444a78c530b8240442444085802a41ac6b9404b8072077c021800301b2274c4ea89dd0b72157c4d889550a6237e44ec89cb13ae073436080cb13b5003602580390142000c40f851701b2274c4ea85b90a621bec64b800d1bf2021406a85390a6e01541f482a9204e0ab4835802503e2089c38e914d23461f9424a40d58072000c06c89d313aa24a44d683e2801b14c400180d90142325c37d804b0fd2207c02185170bba274c4ea86ed036235e4042922f0e32009c1ef9121009a0034019816e80970284001881f0086145c06c89d313aa14c407b86fb192e1e8c3d08037073e012c37681b1010a1a1c18883e10149012e00180f70f461e8401b839f0a6203640508c970df6207c03b851713a62754042833d061e012c3a040858a6237e417a85b9063241dc3f8849f135a269c4d8892917a623044aa85390a6e272c2c6858f13a238c477783d111ed012e06a804b021a021497940f78eda00e40508003103e145c02180d913a627542dc85311bf2029c29c805501ee0bbc7c882ab0632050c0b48c75043a04444ed89dd13b2275c36080ca81ef000c06c89d30a6237e44ea85b90142207c053853900aa14dc1f4876d0a2e00544098d4501ee325c686884f1262253c095c5311bf219044e884f7187e154a07bc0a70a6237e401c85170142000c06c89d313aa16e435f86ed0fc2013c645894f1312272c4ee81cd0452412c25540a78072029c4ea40ef8b7203bc4d688ab139503be19588d32a6a276477a89cb0cc234ca072c5770a620fa498b85370e3224ac3b68ca3029902864e28003103e0282067c2d913d1028607780e5014201dc4ea85b90a6238b44e3827701ee26b449488c71112033c4e585370b763b4c89586630dde27341f98ee7138503de2dc838c81df0394050807713aa16e437689c7019e26b41c640cf84ee010c00188c71112272c895866101dd028602189d913aa000c06c89d300ee010c050854f019e00e440f80f70cb205e44ea85b91c96458207bc5b9156a28ac85a8a5903fe0b5c39989ad134e26cc02d88d31112230442486630cca20d441c8879110a03dc2c7812b01ce0dc4921412b80f230a40b840f790f217ac2f78adf00f211ea072c04313b1033e050854f008601dc00180d913a627545008a132a62284442380c18b72368c39687350d82191c4d689af16fe458484e812b18a6328c117828307e20fe40028835090a1e3448e8adf0ede17bc2438bc6814301dc021800301b2274c4ea89c713b2271413b80a113ae196444489ad1b461d12050c0a1138a01dc4e3827713a2010c4ec85311bf2145c00180d913a627542dc866d103e1bbc17f89cb0e56329c198841f0b9603040c040a1938a274402189d900ee271c2988df90a2e000c4ea85b9138604dc05089d7019e19844ed80f7139a206c64389dc819f03644e989c713b227144e181370142275c0bf827709be26543ee88891326312c6128931127e249420f92850bea163476985bb01ee128c7058ee713b604e40f181dd08fd028613b84df0cb23eb40a8899510da1f744c98c25084a229c498896f1642233449283f90bea15142dd901c808701dc4ea85b90316010c0508159138a272c4eb89c70ba2270a05fc5b914710286001881f008627542dc80a10dba1b8c0e140a180c6010c0c58531014237e428b8077000603644e989d50b7202fc2af89ad134e26c44b289291182255429c85371396163c82589dd007a12bc4ed89d711b2270a05fc0d90f36039406786b68087062c05080770006))) (q (q (ReplayFast.packedGroup 6 0x27643bb8807193a0d944e487b502ea068c129824b18562ef44ed40ad80522dac5bf8a7280ef402c4e8404b9396000c40e89e1001a00e401485310e2e003c4e9807713ba000c40e8531001e274c2d78029001a00e438b89e111d6012c4e4889506424ff44d98777109202ca025c065009501de298939513ba02b403b8a910a5e289203bc5fb25162d6ca3b4035800620742988029001a3f9401c871713c216bc86483a70eda077c65481a104a2092c01a8bbd25de27243ac899b20021c8c52981fd144900a601480399052000a014c003103a278429880290072028ca0b4039801a27344e985af005201dc4eb89c5138608344ee4029805201dc001881d13c2243c58a4029800620b40018829138a000c40e853113c20bfc01c800f014627248b48759005223444dc89c7057a2ba405f805680730034001881d13c2274c0408038817f1db40ba885c80ef00340408076816f323ca254089905a117203bc08900ee274c001881d13c220b401c40ad949e294c30d8a5a811300340408003105a0abc03b89c513a60034001881d13c2272c3a989ad134e24a45e98b630ec216bc29889d1139a557c77d841b20163b4c1ba8cd880ef000c29880770146272440e89e11052505203bc003105214c40518003105a4f1c4e4800d0176003c40e89e103be01dc4dc888717dd01de29887e916fe00a470f400d8fd214c4001881d13c2160c006895d1052035c2de8cc3011201dc4e9800f014614944e480ad074e26e401489c4815b1db47578e1903ea070405640778fd2000c2c1881d001a16f441485310112035c66189dd13c21bb42c385af007201dc9fc87ed191e1c8c060944a80ef000c40e89e10fd214c400685831052035c2de8cc3011200e44ee80771c26000c40e8583001a20a429880d71986271a03bc9a716c6201c3bb849313b100e64e289d11396271c1b98efa801b000c4148003103a00344e489e1016e015c00180770fd2207401c40b7800614c43f4881d0b0602244e240778fd214c4001881d0b06022400689c913c201dc9e380b71dba284450b8a0514161b8c39a88bd06da1f9c8c19175135a0b543b685fb11a61cfc4e989e30d6e1f240ba9133140102de3f48531000620742c18089001a01dc4e48b7913ba14c401489b911de000c40e89e10c5e2c544eb89cb03ae1cd41b682ff138e3d8c7bb8b8f0602490a03bc82d00050036001882d0fd214c4001881d0b06003441480890146274c2d7807713ba0b044d38b6313a6272c4e88003103a27842fd8bd9162a243c4e34077800620743f48531001a20a42c180890146274c2d780b70c3e285c03b8a5e816f000c40e89e10a62028c4e985af0fd20b044d38b63118202842fd9001206a01bc2c6858f06ca1db423c80870e320c4476b83ee8143282c54789ef04ea294a044cb93011101de6538331135a010e10589dc801b000c41487e900062074006803989260fb200fc1a5034e159c1298dca801b1fa42988003001a007c371882d091a0bcc631401f8fd2000c40e83ec801b160c40e8b9310520222001c03900062772002c1df2a3a157a001c00d13aa010c05080050006119405f4003801a000c00f800513aa028402180770a621fa405f881f0362012c56d800b02c611f401192d71d79012e56d81f90d361c6c12981a6803f276c01c81df000a275400680a1008601dc00180d913a616e439390a9135e328c937801f14de1cb42a38ab50ff232d200fc9d5000603644e990a9135a314c002800d0a9e02840218077214e4b9c0258a6d0ff227aa002c00513aa00342a780390142010c03b800301b2274c2be8b93103e007c52d8a1f13d2012c364817f14b21bb400a8fe7018a10540ef8a5d0d52314c2c4401f8142000c006857d000a2e4c4ea80d913a617bc2f58039008601dc2dc801f0fe226b44d78c53194602dc37680151fce105406281df13b6276439385b91c9a120c3308d9913ca45843558283164d03161198770816f27542dc800301b2274c00f87f1135a24a4050800d0afa207c0028b930a9e00e40218077018a14e402a89d70b721fc44d689af1946259439a864b016e18e406582d50556050c5a48a2d05b627da065c5b90fe226bc65180b70e6a26cc42485310fd20efc11b87bd00962272062c5b90fe226cc42489af194618dc31a80b714561bac4fa82db077d02de39a864b199a02da00fc0a1000a00342be8b9313aa000c06c89d30bde17ac01c804306320cd4199801f1b461cd432589ad135e26cc4948ca31092031431a8daa818b1cd42dc853906860154429903d0552217c3e587c505aa18e411f83bc803f000c03b8043014200e40068005064227242f389d70afa2e4c37680151fce10bc3cf8ada800b0284001881f13aa00342a78039008601dc06c89d30b72271c4ec89cb0096275c3fc89c304ce00144e68795036203948fd8ada800b010c00680a100ee275400180d913a6153c4e389d90096275c3fc89c3000a207c19589cb08861bb400f87230e4e276c060cf5315b5007e0bf82670d9216e429890a1178e26b44d789b3003e22a46518849037a105c60e884c816f279402589f6814f35040fc805f94920c52025c659018100164ea80a1008601dc00185311392001440f856f1c5a271c4ec89cb17260c844a489c2803f133426c83b2800b000c40f89c913aa003401c80a10516) (ReplayFast.packedGroup 6 0x3fc0c083b706ca0dd4088803f0c2a0b4a0c0c25f04ce00fc48b8a6d198627d20bfc0ff0fd21fdc40c8dd5104227845dd89b910aa077c0ea89d713b62ce448441799042077c07f87e90fee1ffc391805f03aa1c2c52e8ac7157e3e2c27e920d13f1017e02f830e82df243c296416d8b0e077c4f0903503be27846ea8bbb121e1d220b5c9bd194626ec4b285d91ee104a632d8c01167219dc241812922fa080c22a88b282c31dd43864159865e0a5a0abc2d122123fc201fcee304fa265201dc03f0075053e56d81f91d2902c62ed80b0829b3504a09810501a2001a0a4c4f325a218a209cd07708121e9c34641358cba235a098c7730ef20c5a08dc33109ca09dc7f4411987162dd4845800915d5045e32c88670ea212a4299850482230c3c18b834f001103de12782530c0a0c3c3bc82d281e30c6c13c88f111de231c46e829705fa4c0c11c80f1007a02e45c640ef939e000c4ef40db934e2d8c70d406b85d601ac10b80150b02101c75f86d90c9a15342ea847280d71b645da8217080e3afc34580ef02da465c2a18117022203dc02a83a912ae147428f9055002a01ac78c847701b60c5427b861710460b543b6872317821e6c41689e113be274c4e489dd1f7a037c5058a05206a099c79f89bc822f101c3e78ffa8223085c36c80ef0196150c10b86d9080e044400a84728223150c36c80ef042e20742de867e81ef1b642918ce481df101c82a81630d15039638f871b25a213b486240df80ae278a06ac7e90fee208427140cb8ca6265a062cca717660cc40ed829d0b1e163419f80b909b202f2061c291040d024e4d689a711b623042c7858d0122024c2418481111219a40f240c193e203644ff40bf8b6a16cc7148777137626e44de8c5316fe23744708ca3089a3bac7808853011e22bc48a88330b260a1c71581eb090e1fac26687c2801b00343fb40b5817602d205ecca7134e2304404837706621f5c441858f02e202fa05ac28b0c3e278405987e913960cc428f905513a600644e480bd101220143b08cd306ca115c2d48ca7134e23042c68fb30b1e136404387d7286a220c1b18171016a02fe08d827d012902f6059851f13a602fc4e540bb93c202cc3f489cb0006183c4e790550a3e3d344e980bb139202f405fc9b916fe0bdc4ea40bd99a638ba05dc9e10fd20a2c17a801902ba183c4dc8d96816f15fc258881d12be483c12240b3801a272a056c1f91a821e4c0af404b8a3a00a201cc15d104d003640e89e1001a20a458a403580da20744f08bbb0a3a05aa006c029001a00d437780bc806b20a44ee881d13c200a4414800d0afe12c44ed8eaf036a271a006c02910520cc440e89e10c5e0a2c3f480350072015c4e4851f13a6073c7578059009627e416e82670d9200347c6873b015a26e44e08b7f109202dc85d8fc70b6a0ddc41e888f022d02b681a851d1525012ea1083f5134e2d8c81a804a80b320a44ee404b8a3a27ba01cc035005220a440e89e10afe0a2c3f48ac113ee099c02589c90072147c2d181cf194e3abc55f89af0e4e328c7f687c70d7e32d47a184f7080e483c23b4039903a27840148829158227dc02589c9006a0a2c3f480390a3e073a025c15d0f1500e64fb82dd15820cc47578abf0e4e50847f689ad0d7e32d44638a42806b00a440e89e10a3e00d4516852b0a3a2a4201ac81d005220a44f0805713920a2c3f48035146227943bb86c907ea3fb4517872320aa07e40af871b0f261e6201ac373018500a600189ce801b09943504003800620b402587b90006012c2bd803513ae272c00689cd007227741fb85af007200a43f48003103a278439a86cd233242741f689ad135e269c83889651252328c5b189c30a7a36ac2a487610b7e348c27f84d310be2b7c42980591d8d012e01a80390052003402582e3015a2a545478a67017e1cd436683f713a646642d789ad12ca24a433e90090a7902b601c89dd0052012c17180350a6202cc1b282cf00e202b405d89d2815b000c40e89e1007200343f485fb015a15bc2b98a6d1bf604640eb89ea815b000c40e89e1201602b449840b3809600d40068003103a27840598a6d0ae602fc4e99001015a26e205fc04b006a00a429880bb801e1f2452640b3800620744f0804b0a621cd405989d30f9200d4298800f0096293401440b382c2400201dc03b057d012e0258003103a00d400687e90a6227849ca80b313a616bc522835d0bf60f944048115137502ce001881d006a00e429889e101462724059804f1d5e0892059c9c7139614c405189c904fe000c40e8759001e012c01a8039001a1fa4059876d1e0e23bc88c89c30dca217424883c68167000c40e89e10a22460a025c03913b900d601c89dd00520034059804b0dae14c47f28adb13a2000c40e80b3001a00a429880390e2e0cac4f0803513a6028c05d89c91d5e347c4e389bb137209fc4698b7f111235f44ed8e110cd2199c0398832806b02cc006802900964e5436b853100721c5c7f28783065600d2025c029001a14c401c8717196a012a059c02905c61fa429880390006207405986d71fde24e44e989d100520b8c72d856f0dae000c40e89e10b5e02b42fd90c912622024803900a816700e44ee89cb0a62003c4e9802905c644b400680b3015a2b6c9ca40b3805214c4171800d00721c5c65a912d000620744f0896f1372)) (q (ReplayFast.packedGroup 6 0xb440c89e11baa20144ec85a513c2391402289d101ae13ac0798a10805b009c051881903162782013c0a300421fa43fb882500ce208400e89d300f6009c01680dd103227846ea89dd002a110c4ea80f7150229e406189bb1c5103de99e80e1836e274206ec7e90fee208405189d31c7a03dc1b2839b01ba27846ea80e100a64cf472e40f790421fa43fb80a3103227846ea859513a6038471e8c9b100a01c44dd82d317a605d4a7e89dd12d2276206ec7e90fee38f4410801d17f2028c41289d306ca0e6c4f08dd5101603844dd89bd00a62f4c6518e5d29fa3d449e084eb1d1d02961cb80f6805b009c03d80a300421fa43fb8825192e037440c89e10c46044c6fc80a50eda00b441287e90fee009c0518021192e037440c862300f6278408980a50f3a007400a8821059e0b4c35987e31be102968bf86b517ee10b40528051062204341a7812282271fa43fb8e3d014620844e988011baa0384088811313aa04862d289ce8227090c5b2411192a225345e98b6306a1038654a8a8d151e29e4214892714cd037601080270fd21fdc1cc839708221bf40cf840080a71cbc80040278042037437180a3192e1fa43fb882500ce20844e988190fc227846ea862302220b4416786af0d620d941cc8b9b180627448238121200226e4470805315da35bc013405380460d3c28d84f508f20f9c2c680530b460382088ce3d00a20f9c03889d1202a468464d81070eda0c44586871881bb00740518021192e03743f08ff081bb028c0108c9701ba1f8400e80a302220b340fb81a281bb028c0108c9700a20e648d040c394a227b45048a7f14f205441e7407b8042019c00e80a3192e11c43a787e10dae3f44168805107ce0f846ba402190322094010806704820202022c5ed1fb500862a787e90fee20940338821003a028c4e98127088606d401080c7251220644f081a50bda2b6c0928b5d0b4a276440289bb137226f44e08c5311122384651884913ba163c2c6804500f6192c5d684d507aa37aa03dca1114b22adc4fa86eb05ba1b246c2811318210086093857d036a1fa43fb80671042007405180211042053c56d910f247e03dc40c87b080431d5c586817315b6149c0fc94d91a8248fc47d82cb085e15b40a484ce803b028c174801d01de1fa44108067104a1fdc06e890f1032030c09587df00f601f4759801702aa33bc3ff80211a9234e20aac34d206234e203dc0ef121e028c40c80c302561f7c0cb815500f6325c0328d3f00a101ee077819702aa405403887e90fee037448780a31032030c09587df0ade273c41280671042007417489d3031a0d948868d71062209cc69c8b0b161a119c23581ad101a00dc247807a831b27844a38a95151a06f4548415581de065c3f487f701ba243c40c80a31baa030c09587df0ade274c4e789e1104a019c410801d05d230f4167817506ca0e64962818d024226ec4dc892918a623844ec8155035a2bb458681bf0a72163c02a808701c106fe4e985a5146e34a455741ad8ffe0d3458590311a72142424584671019065e07787e90fee1614095415580ca0c14343412b81de1fa43fb890f1032273c05189e110420ba44e98d8b0fce330c35f81271baa38f4095807102aa135c55741558fd21fdc41089d30b4a38840aa8365059a05d40cb85910d7a2a520cbc5a51c8a1ddc64d8a6682ab16949628947137e2a5484c8a66825738f44e982e9187a0b3c0ba8365258a26ec5e994fd1ea216944ee91011c41049e0338080818727843f4882100ce1fdc2f080c30cda12c403e86ef192e37543118bbb2056273c4df8955137223844dd8bd3125215bc00e89d30b4a27742c7858d0a6e19040cb808708f20fa427b81bf0256117c27a40c390421fa40ef87f7104a019c17481ab13a627840618aaf14ae2aa45078aab155a29f43608725024e37542ff8eb31a26237c5358d8f12c2336c49e827b16c61524104412790421fa43fb8aaf0d82350c658844f1c5626ec4de89c1035a24f44b28c53194621240aa40c39042077c41289d313c217b40e08a7f14a22a145418a811aa21b046a180fb1962104c22789bb137226f4117826512ca238442a8ca3024e030a0e0c9e113a617b441087e903be1fdc4ec85a5100a26fc4aa89dd042206f64f082e90dee318c4e884eb13ad062e00189df1042077c41280670fee274c298818703161b8c0da8dd51bf206f4174802d1e1d06f600189df1042077c3fb8015034a170c0dbc5a50a6237e481a89bb137e24a45e989550a6e0fa409541a5955e295c5548a0f034a2ab20dac6e30919062e298800313be061c03380810315069692389f28317000c4ef882103be019c17a87f70a62274c6ea8e3d043e326c81a89bb137216c44b2892917a623846898a1b1ab616940cb93ff188a163c2c683f11c06281a0c3c06710421b5c41d80130102325c0fd403f81fe274c2a792891042077c3f487f7132a09dc13d827d103227846ea8bbb13762f4c0c0803f0ade326c2a984231c2d0606629854f0cd637ca01fc54f01fe1fa43fb9289132a09dc4e388191baa20844f08bbb137a328c4dd8c5304f621540ef8181007e271c16a82dd0fce1afc3e294b10d4a36740c38cc3046a27d459c89f8807f03fc944899504ee271c13c89c9103227842a787e90fee37544108bbb1376314c13d817f10322784944882103be) (ReplayFast.packedGroup 6 0x12d401585170b1a16a462487ef0e6a2abc03184410b9e1604992846c805715fc32b401d998a277a009cb031f9d0026009851f00120e6c40f8819005600743498d41282607e458180d124ba2e14016c3ef015900ae00990550012206440d839b005600b41698ee11a9a2b74068841d000d00b6004881b002600b428e8082805b54b408492168057002440d881d018e277c40f839b0026346c0ce851d223a1ed48f389dd02621a540ea813d0fc20c647bd868925ba26bc4be89db1672275a00ed05500250026009800920a900364f78a671f4a2a52004c00d13be209441087f7002600740048f4d0a3a0234351802d008e07e4162802b0ec9011e4ef88210fee077c41089e1177626ec6299305137a328c65a89dd008e01de5568aab151a19849e740479d1e3fcc7d289cc80130074009800d13be209403388210fee274c004816f03be1474487807713ba20845fc804680ef004c00689df001205bc00e88210dc63c5c200839703da04c49e140478e9220840d289e10c5a011c3f08d9d05a215d47cf4009803a004c004851d005b0ba426d4009803a004c00689df0162209403388210fee27844e9805d03be06942f6800914b62ad401689f680bb536433d8c1702e500b64ef88211582077c4528abe8013007400689df104a019c41089e100ee26e401689630cf653640048a5913d2297c502886914b9002600e800d13be019c4f089d3104201dc016867b29b200244dc8963137a328c42a88e1004204943fb80130a6201744f189fb13ea27cc3bb815313f21c942e2816101f6081c227402d937a328c4dc8855002602c403387ff005a1d5c19c4009869e0c1c00482d280ef334c5dd405d803a00344ef806700ba2fec33d94d880bb00344ef882500ce20844f08bbb137226f44e0885519462124016831900ba0c5c1b2898f05ba3aa202ec0130a3a05fa016d289002602c441288210ffe34640bc401d801a277c41288210fee274c4f0801302ea067409f818f1e9a147400e8021005a334c07289b9137a1c8c58688e1194635045fd82cb058e021c2c984790e421db44ec84a127721552016c02113be20844f081df17762d6494789dd201e26f44b48ca316d900864ef88210c96155455a86c913e9007600687f70026277c28e8623027e04ec0ce800b1042007435191ed0bc210fc3fd875f0ee6146c24d84f4801b00341738ba923ca0e2c0099055027e353418b925d068a001a00ec013028241540fc80e4801b00844f0802d162a00b4006802100260bd402e851d0039009e5bf8d46803b013c3f489d3003a26ec4dc8c5316fe351c22b85cf014a0b8c22c401d8a2e013c3f489e113a62014404845706ca16a43f6801d135a01c45e9802705c6116408e807700f715d44e8402793a6278440280272a9e3ffc2b780b4803b145c02789e1055e2e1416782e9014a269c5b18805003a115a02ec7e90026017451f805d002600344e98723014a269c5b1851d0026278428b8cd320a9017600982e300ba1d2c83b818880bb004c36a8e95247e04c45c2402d80421fa4009802d028228fc82a807b02c6388a016c7e9001a20bc00689d500261ba401682e3220a415202cc9bb17a63ffc4e8402d804227844e985ed0b5227144e586071d35009e5298a912aa2282c63b8ae480430284009802105ce148c8f240218026016436e80210a460dfa010c9d313c20034010802d014a269c48782af05ea009c28b89d5003b23045b1861f0b5201744e285a9018a130c4fa801d156d02966a387ef141e0cc452b40598fd200344174047818e05ac0b6402d801a1fa40238119105d00363f489e113a6004c2bf882d001a01640eb88290142296401089f5157200b41718f430a3a2a3c425876d03be214436a90551dae2c2402f402d9572075c52c80210026147401640a18026023636b806b0c590166009882d0afe1fa44f089d3016601642588829016e32d40468ecd142e278c0e7919d0a3a1b4a046c0130afe12c4414882d016e32d44e989e105c601ec0ef905502c6486c15381390a3a1c8c499808d138605d42fd89dd10962d62046ca9500260b8c82a851d09b62a44549813f21ba4974041407b8026050436a905501ca154202cc00d13ad00ae05287b08043004c3918851009d003602c802713c200843368013105a15fc3f487b304621cd4015920d03ae29bc0068cf30d9a3b7403d92891eda2d8c142407ba0aa056c3e8402b8e6a278411887b3004e00843368013105a15fc31787e913a614c403d8a910a1e00343258cf310963b740ef8bbf0df24154221802b19a501ee39a866d002620b433c802d8f661fa44e98013014200b40ef88511dae41541f780a6805b40d44dc89bd16fe328c57285c6804f14740094021802620b42bf89e113a620a452f8f5703ae373428e80130afe075c41689e114a617ec82a80210cf22812010c19d13d219b4009828b00422974285885080433daca4c4013802603ba00ecca706620b744d3833f16c623043c380bd0b1e163406287d7011a120c0a288348027007405189d30fd2208403388250fee008401380c71212004c53e802d10322aac4f0885901ae0692009c021004e20843f487f7018e2094033801d00f62d7440c8a7901461fa43fb8de3104200744f081870026201454088c914c901ee0108027121220843f487f7018e019c00e80a313a6)))) (q (q (ReplayFast.packedGroup 6 0x28493a89bd194626e45bf858700ba077c2bf89df05160bd428986f10dc601bc3f785b30b6a0c6405580a70d76042c2cb826d006e12ec7ca40ab93d2297c432811e814f025441489dd00ce277c0058041012a20b4414881d13c200244e380a124ea26e45bf805d065615fc28987ef06660dcc03785a320aa04944e08849137a328c42a81df05ea00ac13386eb13f23eec14d88b7040500ae3e383bd09ee043c01540a18b0e025440e89e1008220b4414857f0012017400585fb014226f465180a70a261bc47a782fb01562a4c4f78d7f1529029e04a882d1052002c0ef805d00f2294c4f78a950c42311a050c009012a20744f08041105a20a400581df0a3a06e204ac06713be010400580950be2207c4f0882b03be177c4e980a10d5a2752050c723009e1b5c4b3409580ce277c04a8063105d025602e806713be03644e9881b13aa025404dc00b03be277438889dd004e26244e1860d0bb102564ea80671036002c0ef80d913a6277c02e804100d6013c013898913ae270c4e58d2313b90176020800b00ba019c838854b18f22f244ef856f0af215fc027806d0a2e27544e980270b522774040c94f00c90176372804100ba0bc45bd89970bc9009600589df0a2e077c40289b916fe274c0128a93152a34846474025801200944e340798a3a010202ec0410a3a0172032c6710c81017602086e500ca002402e881d13c2002c020882903be177c0dc89b916fe01e44ef804f0fde0c643729055075a06440f9826c80bb010428f808100f2002c00489c713be274c02780a500ba26b2043c9ad11a6002417f89c713c2036c66a82770645020602086e500c901e602086e50a3a0184032c06b0bc9018600489c710322784005882103be03fc0dc89bb00bb271413b89d7009b3f8c444404783be275c4ee89db139a196c39286cd1eca21b2020c9cf0006277c40c89e1139e000c4ef88251396273c00187f713aa00c6051800313be019c00489c713a60bd42d285ed0061007601487f68017002c00e87f6807b294450482d71a0e166401d806110e201e2019c0e706e21ea200fc0b9007a04b4741401d800600744e7400b80160074077400b80162b6c00e80a30ad2007c00e882500ce20644f080a313a600244e382f5139600c64e2802d84ee0b5c5ec859d1a4e316c4dd89b90266231c470858f0b1a010407683d9107222140b881590129007e00e80a310323752009c69113c2004c5c389b9097d004e6ea89e1138e12fc6fc82ff1376234c5e989d913a233542ab8ecf1655002e00e80a30012002c0fc801f161a2bb46a08bfb0136209440c80130f55007e00e80a3192e07e4033882113a600244e3815f20f6443c74a8825206612d43b6881913c2007c2f68a0f14ae020413b837305ae15f426481c9120a11a40e38eb2803f007405189d303f220644f0907b08f23a548878c9700ce208466989b911c2164c0439413257e48e446187b1010215f42f1401d80120074026876d0a3a147c4e990551a82504c068808700ca007c412881915da27847a6907b037211e479189b8803f019400e90552826147c6a080870632274c28e804d13be145c00f802d103e2784019803120f500ce3918ef719a500c64f085170eda11e402e8592803f007482a8d4120ee07e47d180650a3a277c28b851f13a6504c043804701a20c64026876d001200c4391874d1e8e1314417879b0066153415294d9003e2e4c3f789ad134e314c46085cf0faa163a019c9df20aa16042a187e305260aac3f78bf9028626b44b289d91692275a018c01d20aa35041a380650a3a277c28b851f13a6504c06880070066021c290907b027211e42c9893f17a600c42b785810a861f8c3ef843b05260aac87686b910f900c600e90552826021c28f89d300ca147428b907b08f2164c45d89b1127e314c6a080d1000e00cc8198047027200c4026876d0012153415082a50fce53643e986af034e2e4c1f185ce80cb007482a94130a3e3504068800701f2011c0a6857f1046195c416802d20ee130425a907a805b504c6a080d1005901768328804809b007429d40258afe0a644e2401da0aa0074290830b0a3e29240118a41004a2094a6e804d0f9a1e740328ed6809b147401283910a3e278400e8a4929ba034c06689d30a420c2c0438b3b099e11e4270802b1baa164c47089b919a5009600e830b0a3e148452480231482040c00480131c7e133c10c881b1032028200ec3650012271c28f801d20aa07e45fd851d008e01340af907b221e4afc74a8025096e12d43b69239006e537459680fd0f26278401588211baa27747fa87b1101e266c4dd89bd11a6328c4ea80a700ba05d43599067015a09dc88a80cf057902b65028a071f4a278a053c51d00162cdc0c886e508763284a6c8581038d013682a8bfb07820132046c6ad1289013682a8bfb161a1c8c18c851d03f2002c00e851f06ca0fbc026808d165a1e84267881b01433b5c0d886250ef502364ef8517179d013682a8bfb161a00741f780cd0f26147c02381f90016002440e8219092e38fc37f80130f9a00ac9688ed700d61452023c1f911ce12e200ec521003a0d049b58bfb0099007628f89d300ce277c29083650012415428e86d517f60c6483b8349148e1db491c8255002600cc07e839f13c2201c4dd89b918a62dfc470801d097241ec09c8479096e) (q (ReplayFast.packedGroup 6 0x28240188a0e807f01e44e88009138e02144ef87f7007e0b5c0438009138e002c04289df000e01e43fb837310424b144dc89dd007e09dc4de8ca303be00b47ae8ab70d4613f201fc067001620844008079000e4adc3518a10805b019c0058821100201e4003802d0e1e1a8c95b402d8e46002c07f89d300f2001c00489c706e6208496289c1109226e44dd8c5311a627744008dd503be0bd413b904f1f8a00b40c185a3106e1ffc18c83b7077200fc3e0863b0d4601da042c009138e0dcc1d880951376270446388d3109202144e282d70d3a046a042c08d0052002c0278007010a31e41314085876200244e38373012a26ec04680290016013c629800700f2005c6bd808503be32d4056807728b2145c4e6857525190216004800b011a013c0038029002e35ec4e6851f076200244e38373012a26ec003808d0052002c02789d313b2314c00388290012002c7448bd3100201e405391d92aa20212053c6cb138502361d88009138e0dcc04a89b916fe26ec6298003000e01e4005808d014e02ac0518a7b15062a0453c91c90fda1fbc84888e9044216d41998283182102ae00583b10012271c1b9809513722dfc572808d1376314c03c800701564b4c5088c79254d02ae1d88009138e0dcc04a89b900162dfc57280a7011a26ec629800700f202ac41480ad0d4649da056c57f18a6234c00489c706e601e4003800b0ba6144c4ec8c931fe502ae1d88009138e0dcc04a89b916fe2b94053808d1376314c3f48801138a20bc042c007001201e40058089010a35ec1319459139a276c63689d8814f000c40080070016077c75a882908ae009c7a44095800e002403c800b1bfa38bc4148516811b26e45bf80030012271c1b98801000e01e400587ed0fde0324199808d01463ad453d8a8314f2472411085b30906424422a8856811b26e45bf87ef06661fb4064831915ca21544dd8c530fd200244e3837310020ec403c8095011a15bc2bf85810a2e029c154882f0112275a053c079000e0bbc94680a18c3a27ba046c6bf011a1f9a04ac801000e01e400582f52a9e284c50a8a11141619847e686a30442281c252841f10a653245ca408d80f2001c17789d70d4632d482a90cd011301a42744087800e2762037c00b03be277c0278007011a2782030c00b150a35440ef8a7d14fe001c54080a313a6299436180611412151c03389de80c300244e3827714fe001c5408a650d86002c94481df150a3da46a890370f85017e02f88011fa5017e00489c70006277c3fb88250016028c4e980072512278402f82771c5626542f689b9063e295a02fc00313be1fdc4128067141e00c4502405d800606ba020ca85147a29f201bc51d00fa03ba00fca3d19064b9a003c05d000e007c391803700821b5c004806b1336100c28e87090ca219540d04037803e001c005804f13be2094015c07900c1008e39289f8803f007c36b804100d6001c02e800920aa14746db819b147610242a087e7004647c41e1908e8047007c36b8041000e0174035851d1b6e28ec20480090976148482a87090bbe00ac011800b006e20645e08f7b00bd00de1d68b0b105d00ae02e8041003e0024015857914c500ae020801f0dae0174003882b13a620844ef881b00d6008c32881750a2e021c052401f80823d2400f882113be00dc3f689ad103627840118089076201bc0154089800e01740058009138e271421e8277009901be00f882b0012271c003801f1042277c35685ed001627141d18a5c806f161c011801f1042277c62480070b52283c02e89f302a200244e38277041e00ae4158a56803f007c40c800b003e03fc03c81df0046001c02e80410012271c4f08dd5100a26f465180cb17f2280c0158c311369007e020851f00f2008c4ef8517000e002c0ef805d0012274c00f881f13c201bc40286ad1b4e31244dd8a0f0cb6239200fc9d3008201e401189df0a2e001c00581df00ba14c400489c713ba069405285a9004e26b44d38989178e231c46085c70b1e09dc444803710ca2cd400f912a806f1f14375865b14ba3fb44fc402b942e2b1c55c862713f5008e00480410afe001c02e80890bbe002c020882903be20744f087f70afe001c02e8009138e147401186bf005600dc07589e2806f04dc015c9c513a609dc0158805206a0bec74e8a9313de2a547b38868805709dc4dd89b912ca231c5bf87ed0b46275c6ca87fd07d227e465b854c80470024020857f000e01743f3882d05e5001e020800b00ce277c01180071e91008e391804f0dae1ca2003c5870012271c04a881d13c20174020882d0656019c414800b03be15fc4ef828b05ea028493a89b9137a27045bf8ca3109200dc8c785a30b6616d400380230dae396c39486850d1610243b487ef04020cec40e89e106e627744e182670055008e04a882913ba00244e38095103a278417a800b00ba0a2c03389df008220a441681df014249d44dc8b7f137a328c8c785b30b6a008c1b989bb12ca00dc5fc85870b46001c4e0884910aa0cac0158c470dd604a44fc402394ba29640558c26800f002c04a882d105220744f0800924ea26e45bf800700820254414881d0016148436b85970a3a0c22003c06713be50440048095103a0104416851d0d762e442bf805d062204141c9905b000e008c20640378016019c0208095105a20a440e89e10012) (ReplayFast.packedGroup 6 0x21244698c790dc60cac30c817a80c301344e38047000a27244e9804f13be27742d4806106b6544c4e189b31092018e88c89ca80c3274c02789df0b52013400284d101522782026c54f0cf1011e2a7867913a6013c26880051392271c4e589db00ba277402f89df0aca275c023804d1385017e13f83210e4e16a404987f2809b00144e4827f0f661c940ef8d23009a262a023c0051392271c13f804f179231e4023405d9042018c4ef405793321bd47f8404f80022752025c00113aa27644e880d913a617a402589cd0aea107c4ee89c510421cac4ef404b81b2274c2f4881913be16a414789cc805b008c4ee89cb1386276400289c9139a00b4020c9e1006b206400e402d8eee3e0a011c821003b012c4ef400b91e6272a000c01d10520002004c0051392271c13f9040800347f43fb87e9103a15fc00480010ba641c41f64001801220744f087f7000a27240058023121e0002005c0090afe20744f087f7000a272425880018eb2147c4e99001137200044e240098afe20744f080051392002400589cb23fa015c01689dd01be17f428f8267103a278400289c90fee0c841b689d30bf640044e08849076e0b5472d8ecd006a284a016d1fd1396002c4e189dd103a278400289c90fee15fc0168bbf0d7e1b5c28f89d30bf627643bb8035817e4ff2016c00513921fdc190881d13c20db44e3832b04fe3e2447888ed11a62d8c8218e6f20021b5c4ed89d3013a1ca2005c9dd139600144e487f7064220744f0836d0a3a275c4e887351df217ec7a440098fee1fa440e800b00120b544cb83ec80131fdc3f4881d13c2002c0048997074a00144e489dd06420db4287873f04ce2ad41db931b27e9002600289c90fee2774465881d000a0024171875900161fdc4e589c30e7e275a011c7f70fd220740598edc801715fc3fb881d13c2144c03580b3016e14d2004c005103a2de2003c9891b650016011882b00f200d428b8023000a001c004800b103e27845dd89bb18a627740168aab227a4c4a016c035009e277c011881f001601e400389e10a2e2eec4dc8b7f005a26f46518041074236ca020c04f000e008c009c81f07d9001600289cb0026009602e89ce802700d4009828b000a01e4020804f139620ac40f89e10a3e0092027c0051e59010600280411e5a277a020c035000a01e4003800b0fd2272c17880971056207c3f387ad128a0f6c35f83548027004c01ac82d0045004e009882b004700144e54013800a272c2cf881f0016004c69d802302d201bc03689d28047277c0058079000e145c40f89e1177626e45bf8023005b000c00580a31506010453d4023800e01e428b881f13c20bb4011895f07d9008e00581df00f2001c0048023138d00ae2c080d68047270c4ec8cb50a19004e4ef800300f2001c0058edd14120e8495b4005810e001400589da800b001400189df0046004c336805e800b008c05189d300f2004c3368007001600244e38a83150229e400287e91042019c3fb81df150a282453e8d5104ee00ac3bf400580f2008c53c80071502002c54180a313a6004c670866d0012271c4ef804f005a077c54281670d82207453e8de3143a01040158027178e1dfc84e8005135e269c477898909020a0415b82b1030a25f44608d65040d00b6005801313be008c0038a83014601e440d89e11d6a0fec102801d143900ae22180230146274c009866d13ba37240304023812a002c0098023010e00244e3802b0d86107c40d8c1f13c100ae011802d01ea008c03c882113be00ac28b800b002619b40278009138e0dcc4e68ef918f203a2016c0231042277c015800b002619b40278087076200244e3881b13c224ec8738f48805720a4011c087002619b41d8800700f2002c0ef8023005620743fb8823016600d41ed84fb066d00ae03c89d10026021c336800b004601b44ee86c1005a274c0ef8531000e33840048079138e00ac4ef8517013631e41428b4d125e1c0c2e7409b8d8219b41d880a5135a26bc4d3896518a606044448ca312fa08bc4608b49199623a413b90d3090a045c1038a148057004c33683b100ce00aa016c9dd002619b400583af00ce1c3c00489c705ae208c04380790e4a2a4c0168fd28047002c0ef8087000e004c670866d0012271c32580a701360ebc033870f04ee210401189fa814f20743fb824d13c1026e00380130c96002c0ef80090c92277404385310016001c0098ce1001201e44e3836b0e8627bc4fc84490136277c11880c11b46009c5e385a90efe26bc4d3898909024274140897d045e230486982068137002c003801319c2021c03c8009138e0dac4f7844913f214c407f806713a6278c13b877e8027001c00989d8810b24c48ec4013810a004c07a409580f22742042c0850026278440e80d913a601e4005881913be275c04a8a93151a2a5439380271312341404d8a66812b004c4f080d913a62074042881913be275c03c85170016001c00489c7012a026c00b8d7b13ba2734363841f138a09dc3c28c6f1559026e03c80070d45025600989e101b2274c1d8881d010a20644ef89d700f2001c005800910b61d9c04d408d8b021bb437340858026278403bc9cf007f000c5ef4031904203ba009c3b1000e002403c800b100202144ef87f7104203fc0338dd5007e00c400989d8806300fc04289df00ce1fdc00489c704ee))) (q (q (ReplayFast.packedGroup 6 0x4a2402780051392015c4e980470a62000c2d289df1042077c00582e300ca055c0108049024a44243da8365020e20641d589e1045617b41c4917d13720a1c65d88e10b1e163404883d509aa2b82032c00313be20844e9804f103206f44ee400b8012015c4e980470006277c41081df003a4a2400080051392271c13f88891376002c1778eb3103209244f0400b80ae274c0238009138e00749448005139209fc43689730006277c00589c280af00740008394808f00740049289009e000400289c9008e0b8c03289cf0b022efc35f86f300ae20644ef83af0b52051c3f989ad134e259446089d70cee19d40a182ab186601a41af851d0402415428b858f0b1a04941e884a3011d015e00481df05c60074944804f000a27842f683891376314c352817516ae1ed4083851d0106015a032c04705c6161c004801d000200144e48c7917263acc5418a5114fe03bc2b7881914f2378c41089e11d6a326c2ad8a8506da4404038869921b9011e0238c79139d011e4e189c7000a272413f8009003a011c1b38759185e206c32581df0125011e19580051392271c13f8009003a013c58f88d111aa2dfc4b9800b13be01e42d4802311561b12005d2890fd220840ef802118c1002600489cf00ca0074004800f008e002c077807f138e00144e480870ade2e4c4ec89d71da222fc4e14087803a002400789d300ca011c00580ef00fe021a049ca590fb627a2043c04f0b4a00144e489c704fe20644f087590bda156441f88090b2226ec4df892911a6255429c8537088a039c114803b07a62c9c4ec4065803a00240078047001603bc03f89c7000200144e482d506563acc40c89e11baa05f42ac4047800a272400589c704fe0074004800f0002014400b8009003a003c00580ef00020d646bd88191baa011a028c9d310062762005c0090062002c00e800900a201dc02cc00f13a6013c090805880a3002c171801d001244b41968157184203bc1ac91a100a10166027800f13a627842f680011c5a00144e48059071226ec4df892912aa019450d405994a22a14a2a86de80170b8c002801d0012003c4e9804f000203bc410800b00fe021c40c89e11baa0e2402c807116e62e140c985ad0d9e40fc0b28ebb01ca1d54890872080b337e402c4087801e325c229407f800a1bb454c400b8012007417180ef000a3acc6c6881902ae01fc0ca804880130074002800b18f2160400a851d011a00241718bbf00ae1bcc26d813b027e06641558c3300d22c2415a8b8501064b4440c834a801300740058c79002a14740468079001631e4195851d003a00040028821103227843ac8009258901e6027800513be01bc06c89d3103616a403c89ad2a2501e64e380051392234c4ec89c319fa272a037c0010a2e011a005c51d003a2764027801d0016208440c800513c200047a68067939a0e244dd866b13a1018e2f9804e80570a3c4ee400b800200ac4178023005600744f080051392013c7fb89d30016018602789d3003a27644dd8bd313a201768ec89cc808f278400287590656011a004cc57001101564f08005003a000416a82ef05c6008c3ac8517008f002462b8d96805700740278001000a03644e9881b00560bbc171851d139a27740d98517038a15d41ce89508057206c00e802b00aa15e402340558fce1e9c37c815b20a9011e40d80d913a615bc3d389df0002145c02785a9000a544c4d8895500ca2772015c2ab054e01a406c800525ae0d7c29090730436057c978401d803a206400e8047005601843b6882103be377428e805d0fbe1f8429289d3009e38b44f085ed139e16940328951129e24a447085390b1a015423c82ab1b9e1c82030c76d1042077c6ee80051b22184c35b84390a4a118c151402b808e0074410800100561b5c1c085651fca2b6a015c01d104200ac4ee405d92120072015c047003a162c02e804f1c5a00144e4852513a620644f085ed139e1694032802b1299017628e804680572d8c60789ca803b00ac00e89d0809b277c02785a9138e00144e489dd138630b4455404793a200ae02380ef0a9e011c000882100ba1b5c7d880630b0a18ac1ab8819009a0c9c015405d9042277402389cf008e018437180630886153c0008df9000a272402e89d3009e134434885a513ae019c835801508be364440c89e1051a139c8058805138e272c03989b90ab2313c470823c80cf01744e9854f008e00046fc8fd3009e169437184d10a9e000427380e11a96154a031c8210fce206402640618a9e011c0008df900ba274c02784d1139e1694032811512a1017602380d9015e01344f0804f09a200144e4809f1a3a27744df8955137223744dd8bd30a9e011c0008df901b227842c3804f09a200144e489c7139e272c0018557209a412c4ef855900e604d407f89d70dae06ea026c9e10002013c268854f000a272416a82ef05c637e44e387591a3a09fc30189bb137e27044e780751252234c5e989551092154c4e589dd13863e742ac904d02ee3e241eb831d0605011e28f8005009e27244e98047009a271c02e80610a961b5c035824713be27744e681c512b2212403189c280c301344e389d3000a013c26889c900c220644f0875917d626ec4dc89bd137e2f4c4708ca312aa27744eb85ab1396019c4e685750b4e106c2fa867280cf01344e3804f000a27245f589bb1382) (ReplayFast.packedGroup 6 0x244e68825000220ac00a862f0a9e002c04680128017000400289c9132e207c17680188013000417887ad1399000600089ca800f05744984001804200444e3800905ae00144e4800f11a6013c00580070002278406c89dd13a60d9c00b81ab22d20afc039801d13b220644ef85a91bbe076c4188888803b00044f0801706b600144e48011138e03644e9804f09a2002c4ee89db00be2f7a007c04f000a272400089e101b2274c004831b135a2d845ef40018022271c00289c906ce003c02780011376038a000c00f13a2002400f8011138e0b5c00289c90636231c66b814b06ce234c0039169052e00ec7cb804f002e06ac007800109a22fac4dc89c11092166400e853112961974703401f93ae007c010c00f13a1007e00889c7009e002416b800513920c6c1b380170356003c0039169000213445f58603137626e44e0807500e6316c46e884904760bf4097801d003e085c380401f97a6007a00ecbeb1382212416b831b047626ec5e9860300e601d41b38df9003d005e00e8016803f20dc017401d8016004406c89d3103201344e5400f800e000400289c9001e00d400c400f806e00040038005002245a428e801f0d22003c00e8050803f2764003801f0022271428e801d000a271c00589c913960d9c18d89dd0c2223c4463842118d61b5c28c8506803f272c00389c5000a272402780070022271c8b4801d0a3a00d44f08759003e277c00589dd05fe273c03e89d71c5a1b9418d89cd042a313c4e9806d0df600844dd89b91382231c46e826910920a5c7428fd926060bf402d822c8043013c00889c7189e00144e48c9d1e622e3c6c880f1082a306c8aa863319a1007e00889c713c200144e487590a3a153c0039169009e000c5048a5105ae057449188d111de26e47db803c803b00144e4801d01b2274c400854f000e00448b489c7009e3f4c4ef8003278e16a45b089ad1366231c46988490a3a4ecc5048a5105ae0a5c019803c803b147400f801d01de09044eb401f8022001c00289c713c20bfc3ac9169099100760058005000e277400889e10eb245a4027800f13a617b44ec87770cb245f2008c007000200144e48011003a15f46618019007e008200ec021009e14c400e800f13a6169400889d9003e0114020401d800e271400289c9000e002c0108011121e14c40da801d13ba2fe430f804f1c5a09e44e589d71386273410a831b0a06314416f865d0cbe1cdc39c8af716dd0076008890f004206d400189df00161b5c2db89d313ba002c00189df000a14c431f81df0dae001c4e2804f0b4a001c30f80051392272c2988e2d003a262c4e68fa5138500868178010803f002c4ee40118022000400289c9003e003c4e9800904f2002c027802113c237544e793f313b216944dd88890cb238344e84021802201da00fc011139e007c00880010b0a075c00189df1032005a00fc01f13a603644878016803f004402781210022273c008802913be00046fc8587000a2724371800904f2002c027881913c237544ee89cb13a20db4088880900a64244114859a803b0c6c13c8929118e14dc2108e4305290046004800b13ba0044906801f003a0044487920d1e9200144f0800b009e17b4033401f809e00340008005139203644e9881913be145c2d4815d01010076008890f13b100464e58007138a013c4e884d10022007c00e89c2803f002c00289c913c24fcc71c825a803b001c00a8011000a2724025808d03a22762008c011002f00144e48001000e0062008c04f01b2274c008806b1032277c2d48007138a001c00293c7001627244db89ad0c3e010a008c62d20aa148c3f084da801b1c044e8400b9036001c00080051392006441089df0006273c005890f13c220844ef851d0021002e41089df000e00c440d89e100160034008857901762712008c007000200144e48517138a0f7468e400d8002278400389df0c1e15e428b89c5000a272401c89ca8017000440d8007000a4aca004c9c5000f001c28e89cf0012005c00e800b000e00fc28e80588013001c006801d000200144e48821103630d420789df13c22234007800314a233248b9400780120074003800513c2003403192e113762f4c005804f0022274c4e6807b13a2437c4ec4017801a0bbc00580170dde44140d4401185de09740364007801a0bbc0058009003a013c06c89d3103620644ef825d075e009c003400d803e206c00689df00020074005801f0046145c004800513c201bc970805513b226ec4dc8c5313b600845df856f00220284942855a80230074004800b001a277c00f802313c2000402a806f000a145c97089b91376314c4ed802113b21e0403080110e2a526c0ba810116ae1ed43898089062640542d691ab1146471496b84990b41008635f86e929364a9a00fc00d000220bc00e89d9001a277c00e8005000600240058cb50116277c02780d913a616a48fe84d100562732006c01d13b2013c00480ff13a620644f085ed0016007441081df000a27244e593f3137626f45e98ca3005a0174006400b8016008400f82e312be03bc41082c88043002c37682ef18f20c9c0b4868f01dd007e005801d003e208413180ee803f008400a800b0012007c06a88190131007e4e3804f13be011c06c89d313ba270c026801f14b9011e00083a10131008600e89d8801700744ec801d0012)) (q (ReplayFast.packedGroup 4 0x5628f800a800f001c4ec40118a3a002a007c00b0a3a00044168516800f004c004800f13c22774000800b105a275436891fc8007000441289df0052147400180010022207c4878825105a27844e3800713bd0046008801390560002008c9dd000220b44ea80090002140c412851d0022002422180051392277ca0b851713c203644e985a9001a3cec4db40118a3a000c00086d70012110c416882513be207c4f080070c5a271a003c517000a27246c980111371000e7fb8003139e00040038f02802305744e2400780022094003856f000214744ef882b0022274c2d485ed001200144e48013002a140c3688f3d1415005600480051392285c54a815d0109001e4e980110bda14740048001000a2724412882b13be16a40098015051e47640038a16802b2004000800507b6025c987401393a600442d48009000a27245098a91158205744a78f9a8023004428e8003139d00464e98001000a2724412882d1056207c4ef8a0f15562a3455789e102ba26e4714400380061fdc4ea800f13a6169400489e10bda006c001890a801f207c000400b804a0002004c00b13be0024014400b904a0002004d1fd0012273400080051056002c4cb881f001d002e34b8001105616040058005001f0bb41788b78801700044ae881f104a20b44a240098002) (ReplayFast.packedGroup 2 0x11e06000441689d5000e000c4e3801300022094007800513920df440489bf12aa277c00a89d3001216a427840078006271c0098001104a20b4007800513920df440489bf12aa277c00a89d3002200242218a8d152a00344c640038016001c00180110cf1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h58 h59 h60 h61 h64 h76 h105 h122 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3211,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1057,Z4048,Z1057,Z1057⟩,Z1725,Z2399⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z3441,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,⟨(R u57 Z1231 57),Z4117,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,Z2580⟩,⟨⟨(R u71 Z723 71),Z3642,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1452 u61 61),Z2025,Z2706⟩,⟨⟨Z911,Z3817,Z911,Z911⟩,Z1550,(R u124 Z2263 124),Z2817⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 (R u124 Z3301 124) 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1097 70),Z4065,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1757,Z2427⟩,⟨⟨Z613,Z3501,Z613,Z613⟩,⟨Z1307,Z4135,Z1307,Z1307⟩,(R u6 Z1909 6),Z2613⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z3690,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1485,(R u121 (R u105 Z2098 105) 121),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z945 u67 67),Z3861,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1578,(R Z2326 u125 125),Z2846⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3331,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1132,Z4082,Z1132,Z1132⟩,(R Z1798 u67 67),(R Z2456 u64 64)⟩,⟨⟨(R u6 Z647 6),Z3559,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1346 u59 59),Z4154,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1947 70),Z2648⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3739,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1508,(R u105 Z2145 105),Z2771⟩,⟨⟨Z979,Z3886,Z979,Z979⟩,(R u128 Z1617 128),Z2346,Z2872⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3384,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,⟨Z1174,Z4100,Z1174,Z1174⟩,Z1836,(R u57 Z2499 57)⟩,⟨⟨Z682,Z3596,Z682,Z682⟩,Z1403,(R u71 Z1988 71),Z2680⟩,⟨⟨Z878,Z3775,Z878,Z878⟩,Z1532,(R u105 Z2200 105),Z2797⟩,⟨⟨Z1015,(R (R Z4031 u12 12) u76 76),Z1015,Z1015⟩,(R u105 (R u65 Z1675 65) 105),Z2378,(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1069 6),Z4052,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,Z2410⟩,⟨⟨Z584,Z3456,Z584,Z584⟩,⟨Z1237,Z4122,Z1237,Z1237⟩,Z1880,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3652,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,Z2038,(R Z2721 u61 61)⟩,⟨⟨(R Z921 u3 3),Z3827,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1558,Z2278,Z2821⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 (R u124 Z3307 124) 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1103 70),Z4069,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1769 u3 3),Z2432⟩,⟨⟨Z622,Z3510,Z622,Z622⟩,⟨(R (R Z1318 u89 89) u122 122),Z4140,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1918 6),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3710,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R u121 (R u105 Z2106 105) 121),Z2757⟩,⟨⟨(R Z950 u67 67),Z3874,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1583,Z2332,Z2853⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3339,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z4086,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1804,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z653 6),Z3568,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1354,Z4160,Z1354,Z1354⟩,Z1952,Z2654⟩,⟨⟨Z852,Z3756,Z852,Z852⟩,Z1513,(R u105 Z2152 105),Z2781⟩,⟨⟨Z998,(R (R Z4018 u12 12) u76 76),Z998,Z998⟩,(R u128 Z1632 128),Z2357,(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z466,Z3390,Z466,Z466⟩,⟨(R Z1184 u8 8),Z4104,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1841,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z694 7),Z3610,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u124 Z1410 124),(R u71 Z1997 71),(R u124 Z2684 124)⟩,⟨⟨Z886,Z3782,Z886,Z886⟩,Z1536,(R u105 Z2211 105),Z2803⟩,⟨⟨(R Z1025 u5 5),Z4035,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,Z2383,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R u128 Z3245 128),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12)⟩,⟨(R u6 Z1076 6),Z4056,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1744 u66 66),Z2414⟩,⟨⟨Z596,Z3486,Z596,Z596⟩,⟨Z1275,Z4126,Z1275,Z1275⟩,Z1886,Z2594⟩,⟨⟨Z749,Z3658,Z749,Z749⟩,(R (R Z1477 u89 89) u125 125),Z2049,(R Z2726 u61 61)⟩,⟨⟨Z928,Z3832,Z928,Z928⟩,Z1564,(R (R Z2301 u41 41) u61 61),Z2833⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3317,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4073,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1778,Z2437⟩,⟨⟨(R Z631 u69 69),Z3519,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1324,Z4145,Z1324,Z1324⟩,(R u6 Z1924 6),Z2630⟩,⟨⟨(R u1 Z806 1),Z3718,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1494,Z2117,Z2761⟩,⟨⟨Z956,Z3878,Z956,Z956⟩,Z1587,Z2336,Z2857⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3353,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u71 Z1153 71),Z4091,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1824,Z2474⟩,⟨⟨(R u70 Z667 70),Z3574,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4167,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1967 7),Z2663⟩,⟨⟨Z860,Z3760,Z860,Z860⟩,Z1518,Z2179,Z2785⟩,⟨⟨Z1002,(R (R Z4022 u12 12) u76 76),Z1002,Z1002⟩,(R u1 Z1647 1),Z2363,Z2889⟩⟩,⟨⟨⟨Z474,Z3413,Z474,Z474⟩,⟨(R Z1212 u72 72),Z4108,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1848,Z2548⟩,⟨⟨(R u7 Z701 7),Z3616,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u124 Z1419 124),(R u71 Z2003 71),Z2689⟩,⟨⟨(R Z896 u66 66),Z3787,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1540,Z2224,Z2808⟩,⟨⟨Z1039,Z4039,Z1039,Z1039⟩,Z1701,Z2387,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u128 (R u124 Z3291 124) 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1089 70),Z4061,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1749,Z2421⟩,⟨⟨Z607,Z3495,Z607,Z607⟩,⟨(R Z1293 u58 58),Z4131,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1901 u69 69),Z2604⟩,⟨⟨Z769,Z3665,Z769,Z769⟩,Z1481,(R Z2062 u72 72),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z935,Z3839,Z935,Z935⟩,Z1572,Z2311,Z2839⟩⟩,⟨⟨⟨Z368,Z3321,Z368,Z368⟩,⟨(R u7 Z1126 7),Z4078,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1789,Z2444⟩,⟨⟨(R u6 Z638 6),Z3531,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1334,Z4149,Z1334,Z1334⟩,(R u70 Z1940 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z814,Z3724,Z814,Z814⟩,Z1500,(R (R Z2140 u41 41) u58 58),Z2766⟩,⟨⟨Z973,Z3882,Z973,Z973⟩,(R Z1610 u64 64),Z2341,Z2863⟩⟩,⟨⟨⟨Z428,Z3376,Z428,Z428⟩,⟨Z1163,Z4095,Z1163,Z1163⟩,Z1829,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z674 70),Z3579,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1377,(R u7 Z1974 7),Z2676⟩,⟨⟨Z872,Z3764,Z872,Z872⟩,Z1528,(R (R Z2194 u41 41) u59 59),Z2790⟩,⟨⟨Z1008,(R (R Z4026 u12 12) u76 76),Z1008,Z1008⟩,(R u1 Z1659 1),Z2372,Z2908⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),Z3424,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,⟨(R u57 Z1223 57),Z4113,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3632,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1433,Z2016,Z2696⟩,⟨⟨Z902,Z3803,Z902,Z902⟩,Z1545,(R u124 Z2252 124),Z2812⟩,⟨⟨Z1048,Z4043,Z1048,Z1048⟩,Z1710,Z2392,(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3231,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1060 6),Z4049,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1727,Z2401⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z3443,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,⟨(R u57 Z1232 57),Z4118,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,Z2583⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u61 61),Z2028,Z2707⟩,⟨⟨Z913,Z3823,Z913,Z913⟩,Z1552,(R u124 Z2266 124),Z2818⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 (R u124 Z3302 124) 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1099 70),Z4066,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1760,Z2429⟩,⟨⟨Z616,Z3505,Z616,Z616⟩,⟨Z1309,Z4136,Z1309,Z1309⟩,(R u6 Z1912 6),(R Z2615 u59 59)⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3696,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1486,(R u121 (R u105 Z2100 105) 121),Z2753⟩,⟨⟨(R Z947 u67 67),Z3866,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1579,Z2329,Z2847⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3333,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1139 71),Z4083,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3563,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1347 u59 59),Z4156,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1949 70),Z2650⟩,⟨⟨Z845,Z3746,Z845,Z845⟩,Z1509,(R u105 Z2147 105),Z2776⟩,⟨⟨Z981,(R (R Z4015 u12 12) u76 76),Z981,Z981⟩,(R u128 Z1620 128),Z2348,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R (R Z447 u2 2) u12 12),Z3385,(R (R Z447 u2 2) u12 12),(R (R Z447 u2 2) u12 12)⟩,⟨Z1176,Z4101,Z1176,Z1176⟩,Z1837,(R u57 Z2502 57)⟩,⟨⟨Z686,Z3598,Z686,Z686⟩,(R u124 Z1405 124),(R u71 Z1991 71),(R u124 Z2681 124)⟩,⟨⟨Z880,Z3776,Z880,Z880⟩,Z1533,Z2201,Z2800⟩,⟨⟨Z1017,Z4032,Z1017,Z1017⟩,(R u65 Z1679 65),Z2380,(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3235 u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1071 6),Z4053,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1741 u66 66),Z2411⟩,⟨⟨Z586,Z3469,Z586,Z586⟩,⟨Z1269,Z4123,Z1269,Z1269⟩,Z1881,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3653,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,Z2039,(R Z2722 u61 61)⟩,⟨⟨(R Z924 u3 3),Z3828,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1561,Z2280,Z2823⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 (R u124 Z3308 124) 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1110,Z4070,Z1110,Z1110⟩,Z1774,Z2433⟩,⟨⟨Z625,Z3512,Z625,Z625⟩,⟨(R (R Z1319 u89 89) u122 122),Z4141,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1920 6),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z800 1),Z3712,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,(R u121 (R u105 Z2107 105) 121),Z2758⟩,⟨⟨Z951,Z3875,Z951,Z951⟩,Z1584,Z2333,Z2854⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3341,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z4088,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1811,(R u128 Z2464 128)⟩,⟨⟨Z656,Z3569,Z656,Z656⟩,⟨Z1365,Z4161,Z1365,Z1365⟩,Z1958,Z2657⟩,⟨⟨Z854,Z3757,Z854,Z854⟩,Z1514,Z2158,Z2782⟩,⟨⟨Z999,(R (R Z4019 u12 12) u76 76),Z999,Z999⟩,Z1634,Z2358,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3405,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,⟨Z1200,Z4105,Z1200,Z1200⟩,Z1843,Z2511⟩,⟨⟨(R u7 Z695 7),Z3613,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,(R u71 Z1999 71),Z2685⟩,⟨⟨Z889,Z3783,Z889,Z889⟩,Z1537,Z2214,Z2805⟩,⟨⟨(R Z1027 u5 5),Z4036,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1695,Z2384,Z3178⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R u128 Z3246 128),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,⟨(R u6 Z1077 6),Z4057,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1745 u66 66),Z2415⟩,⟨⟨Z599,Z3488,Z599,Z599⟩,⟨Z1277,Z4127,Z1277,Z1277⟩,Z1892,Z2595⟩,⟨⟨Z755,Z3660,Z755,Z755⟩,(R Z1478 u125 125),Z2051,Z2729⟩,⟨⟨Z929,Z3833,Z929,Z929⟩,Z1565,(R (R Z2302 u41 41) u61 61),Z2835⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3318,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4075,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1780,Z2439⟩,⟨⟨(R Z632 u69 69),Z3521,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1328,Z4146,Z1328,Z1328⟩,(R u6 Z1925 6),Z2639⟩,⟨⟨(R u1 Z808 1),Z3719,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1496,Z2130,Z2762⟩,⟨⟨Z962,Z3879,Z962,Z962⟩,Z1589,Z2337,Z2859⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3372,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u71 Z1155 71),Z4092,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,(R u128 Z2475 128)⟩,⟨⟨(R u70 Z668 70),Z3575,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1968 7),Z2666⟩,⟨⟨Z863,Z3761,Z863,Z863⟩,Z1519,(R (R Z2191 u41 41) u59 59),Z2786⟩,⟨⟨Z1003,(R (R Z4023 u12 12) u76 76),Z1003,Z1003⟩,(R u1 Z1650 1),Z2365,(R u128 Z2890 128)⟩⟩,⟨⟨⟨Z490,Z3415,Z490,Z490⟩,⟨(R Z1213 u72 72),Z4109,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1849,Z2551⟩,⟨⟨(R u7 Z703 7),Z3619,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1422 u76 76),(R u71 Z2004 71),(R u124 Z2690 124)⟩,⟨⟨(R Z897 u66 66),Z3789,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1541,Z2225,Z2809⟩,⟨⟨Z1041,Z4040,Z1041,Z1041⟩,Z1704,Z2388,(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u128 (R u124 Z3295 124) 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1091 70),Z4062,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1751,Z2422⟩,⟨⟨Z609,Z3496,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4132,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1903 u69 69),Z2606⟩,⟨⟨Z781,Z3666,Z781,Z781⟩,Z1482,(R Z2063 u72 72),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z937,Z3840,Z937,Z937⟩,Z1573,(R u105 Z2313 105),Z2843⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1127 7),Z4079,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1794 u67 67),Z2448⟩,⟨⟨(R u6 Z641 6),Z3540,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1336,Z4151,Z1336,Z1336⟩,(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3733,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,(R (R Z2141 u41 41) u58 58),Z2767⟩,⟨⟨Z974,Z3883,Z974,Z974⟩,(R Z1611 u64 64),Z2342,Z2865⟩⟩,⟨⟨⟨Z431,Z3378,Z431,Z431⟩,⟨Z1168,Z4096,Z1168,Z1168⟩,Z1830,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z676 70),Z3589,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1380,(R u7 Z1976 7),Z2677⟩,⟨⟨Z873,Z3765,Z873,Z873⟩,Z1529,(R Z2195 u59 59),Z2791⟩,⟨⟨Z1009,(R (R Z4027 u12 12) u76 76),Z1009,Z1009⟩,(R Z1661 u41 41),Z2374,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z512,Z3425,Z512,Z512⟩,⟨(R u57 Z1225 57),Z4114,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1857,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3633,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1440,Z2019,Z2700⟩,⟨⟨Z903,Z3805,Z903,Z903⟩,Z1546,(R u124 Z2255 124),Z2813⟩,⟨⟨(R Z1051 u69 69),Z4044,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1715 u2 2),Z2394,(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1063 6),Z4050,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1731,Z2404⟩,⟨⟨(R (R Z524 u67 67) u76 76),Z3445,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,⟨(R u57 Z1234 57),Z4119,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2586⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,(R Z2033 u8 8),Z2712⟩,⟨⟨Z916,Z3824,Z916,Z916⟩,Z1553,(R Z2271 u76 76),Z2819⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 (R u124 Z3303 124) 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1100 70),Z4067,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2430⟩,⟨⟨Z618,Z3508,Z618,Z618⟩,⟨Z1312,Z4138,Z1312,Z1312⟩,(R u6 Z1914 6),(R Z2616 u59 59)⟩,⟨⟨Z792,Z3707,Z792,Z792⟩,Z1487,(R u121 (R u105 Z2102 105) 121),Z2754⟩,⟨⟨(R Z948 u67 67),Z3868,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1581,Z2330,Z2849⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3335,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1142 71),Z4084,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3564,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1348 u59 59),Z4157,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1950 70),Z2651⟩,⟨⟨Z847,Z3749,Z847,Z847⟩,Z1510,(R u105 Z2148 105),Z2778⟩,⟨⟨Z991,(R (R Z4016 u12 12) u76 76),Z991,Z991⟩,(R u128 Z1626 128),Z2351,(R Z2881 u64 64)⟩⟩,⟨⟨⟨Z453,Z3386,Z453,Z453⟩,⟨Z1178,Z4102,Z1178,Z1178⟩,Z1839,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z688 7),Z3602,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1406,(R u71 Z1993 71),(R u124 Z2682 124)⟩,⟨⟨Z882,Z3778,Z882,Z882⟩,Z1534,(R u105 Z2207 105),Z2801⟩,⟨⟨Z1019,Z4033,Z1019,Z1019⟩,(R u105 (R u65 Z1681 65) 105),Z2381,(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z3236 u59 59) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1073 6),Z4054,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1742 u66 66),Z2412⟩,⟨⟨Z587,Z3470,Z587,Z587⟩,⟨Z1271,Z4124,Z1271,Z1271⟩,Z1883,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z735,Z3654,Z735,Z735⟩,(R Z1475 u89 89),Z2042,Z2723⟩,⟨⟨Z925,Z3829,Z925,Z925⟩,Z1562,(R (R Z2297 u41 41) u61 61),Z2824⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u128 (R u124 Z3309 124) 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1113 7),Z4071,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1775,Z2434⟩,⟨⟨(R Z627 u69 69),Z3515,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4142,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2626⟩,⟨⟨(R u1 Z802 1),Z3713,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1492,(R u121 (R u105 Z2109 105) 121),Z2759⟩,⟨⟨Z952,Z3876,Z952,Z952⟩,Z1585,Z2334,Z2855⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3351,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u71 Z1150 71),Z4089,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1812,(R u128 Z2469 128)⟩,⟨⟨(R u70 Z661 70),Z3570,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4163,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1962 7),Z2659⟩,⟨⟨Z856,Z3758,Z856,Z856⟩,Z1516,(R Z2169 u122 122),Z2783⟩,⟨⟨Z1000,(R (R Z4020 u12 12) u76 76),Z1000,Z1000⟩,Z1640,Z2359,(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3410,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,⟨Z1207,Z4106,Z1207,Z1207⟩,Z1846,Z2541⟩,⟨⟨(R u7 Z697 7),Z3614,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u124 Z1414 124),(R u71 Z2000 71),(R u124 Z2687 124)⟩,⟨⟨(R Z892 u66 66),Z3784,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1538,(R Z2221 u123 123),Z2806⟩,⟨⟨Z1035,Z4037,Z1035,Z1035⟩,Z1696,Z2385,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R u128 Z3247 128),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨Z1079,Z4058,Z1079,Z1079⟩,Z1746,Z2419⟩,⟨⟨(R Z601 u5 5),Z3489,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1291 u58 58),Z4128,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1895,Z2597⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z3661,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,(R (R Z1479 u89 89) u125 125),(R Z2060 u72 72),Z2730⟩,⟨⟨Z931,Z3835,Z931,Z931⟩,Z1566,(R u105 Z2307 105),Z2836⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3319,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4076,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,Z2440⟩,⟨⟨Z633,Z3522,Z633,Z633⟩,⟨Z1330,Z4147,Z1330,Z1330⟩,(R u70 Z1935 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z809 1),Z3721,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1497,Z2135,Z2764⟩,⟨⟨Z966,Z3880,Z966,Z966⟩,Z1590,Z2339,Z2860⟩⟩,⟨⟨⟨Z421,Z3373,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4093,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1827,(R u128 Z2481 128)⟩,⟨⟨(R u70 Z670 70),Z3577,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1375,(R u7 Z1971 7),Z2674⟩,⟨⟨(R Z866 u2 2),Z3762,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1525,(R Z2192 u41 41),Z2787⟩,⟨⟨Z1004,(R (R Z4024 u12 12) u76 76),Z1004,Z1004⟩,(R u1 Z1653 1),Z2366,(R u128 Z2893 128)⟩⟩,⟨⟨⟨Z493,Z3417,Z493,Z493⟩,⟨(R Z1215 u72 72),Z4111,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1850,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3620,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,Z2005,(R u124 Z2691 124)⟩,⟨⟨Z898,Z3791,Z898,Z898⟩,Z1543,Z2228,Z2810⟩,⟨⟨Z1043,Z4041,Z1043,Z1043⟩,Z1705,Z2389,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R u128 (R u124 Z3296 124) 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1093 70),Z4063,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1752,Z2424⟩,⟨⟨Z610,Z3498,Z610,Z610⟩,⟨(R Z1295 u58 58),Z4133,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1904 u69 69),Z2607⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3670,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1483,(R u121 (R u105 Z2093 105) 121),(R Z2750 u125 125)⟩,⟨⟨Z939,Z3841,Z939,Z939⟩,Z1575,(R u105 Z2315 105),Z2844⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3327,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1129 7),Z4080,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1795 u67 67),Z2450⟩,⟨⟨(R u6 Z642 6),Z3546,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1344 u59 59),Z4152,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1944 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3735,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,(R (R Z2142 u41 41) u58 58),Z2768⟩,⟨⟨Z976,Z3884,Z976,Z976⟩,(R Z1612 u64 64),Z2343,Z2869⟩⟩,⟨⟨⟨Z440,Z3380,Z440,Z440⟩,⟨Z1170,Z4097,Z1170,Z1170⟩,Z1832,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z677 70),Z3591,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1386,(R u7 Z1977 7),(R u124 Z2678 124)⟩,⟨⟨Z875,Z3767,Z875,Z875⟩,Z1530,(R (R Z2196 u41 41) u59 59),Z2792⟩,⟨⟨Z1011,(R (R Z4028 u12 12) u76 76),Z1011,Z1011⟩,(R u65 Z1670 65),Z2376,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z516,Z3427,Z516,Z516⟩,⟨(R u57 Z1226 57),Z4115,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1858,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3635,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),Z2022,Z2703⟩,⟨⟨Z905,Z3806,Z905,Z905⟩,Z1547,(R u124 Z2257 124),Z2814⟩,⟨⟨(R Z1053 u69 69),Z4046,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1716 u2 2),Z2396,(R u128 Z3200 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1067 6),Z4051,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1733,Z2406⟩,⟨⟨Z580,Z3446,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4121,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R Z2034 u8 8),Z2713⟩,⟨⟨(R Z919 u3 3),Z3826,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1555,Z2276,Z2820⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u128 Z3305 128),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1102 70),Z4068,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1768 u3 3),Z2431⟩,⟨⟨Z619,Z3509,Z619,Z619⟩,⟨(R (R Z1317 u89 89) u122 122),Z4139,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3708,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R u121 (R u105 Z2104 105) 121),Z2755⟩,⟨⟨(R Z949 u67 67),Z3873,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1582,Z2331,Z2850⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3337,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u71 Z1144 71),Z4085,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1801,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z651 6),Z3566,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1353,Z4158,Z1353,Z1353⟩,(R u70 Z1951 70),Z2653⟩,⟨⟨Z849,Z3752,Z849,Z849⟩,Z1512,(R u105 Z2150 105),Z2780⟩,⟨⟨Z992,(R (R Z4017 u12 12) u76 76),Z992,Z992⟩,(R u128 Z1628 128),Z2353,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z457,Z3388,Z457,Z457⟩,⟨Z1181,Z4103,Z1181,Z1181⟩,Z1840,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z691 7),Z3606,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u124 Z1408 124),(R u71 Z1994 71),Z2683⟩,⟨⟨Z884,Z3780,Z884,Z884⟩,Z1535,(R u105 Z2209 105),Z2802⟩,⟨⟨Z1022,Z4034,Z1022,Z1022⟩,(R u105 (R u65 Z1684 65) 105),Z2382,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3237 u59 59) u61 61),Z141,Z141⟩,⟨(R u6 Z1074 6),Z4055,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1743 u66 66),Z2413⟩,⟨⟨Z590,Z3472,Z590,Z590⟩,⟨Z1274,Z4125,Z1274,Z1274⟩,Z1884,(R Z2593 u122 122)⟩,⟨⟨Z739,Z3656,Z739,Z739⟩,(R (R Z1476 u89 89) u125 125),Z2048,(R Z2725 u61 61)⟩,⟨⟨Z926,Z3830,Z926,Z926⟩,Z1563,(R (R Z2299 u41 41) u61 61),Z2829⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u128 Z3314 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z1116 7),Z4072,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1777,Z2435⟩,⟨⟨(R Z628 u69 69),Z3517,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,Z4143,Z1322,Z1322⟩,(R u6 Z1923 6),Z2627⟩,⟨⟨(R u1 Z804 1),Z3716,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1493,(R u105 Z2112 105),Z2760⟩,⟨⟨Z953,Z3877,Z953,Z953⟩,Z1586,Z2335,Z2856⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3352,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4090,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1820,(R u128 Z2471 128)⟩,⟨⟨(R u70 Z664 70),Z3572,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4164,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2660⟩,⟨⟨Z858,Z3759,Z858,Z858⟩,Z1517,Z2170,Z2784⟩,⟨⟨Z1001,(R (R Z4021 u12 12) u76 76),Z1001,Z1001⟩,(R u1 Z1644 1),Z2361,Z2888⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3412,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,⟨(R Z1210 u72 72),Z4107,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1847,Z2547⟩,⟨⟨(R u7 Z700 7),Z3615,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u124 Z1416 124),(R u71 Z2002 71),(R u124 Z2688 124)⟩,⟨⟨(R Z894 u66 66),Z3786,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1539,Z2223,Z2807⟩,⟨⟨Z1037,Z4038,Z1037,Z1037⟩,Z1698,Z2386,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R Z3263 u123 123) u125 125),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u70 Z1086 70),Z4059,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1748,Z2420⟩,⟨⟨(R Z602 u5 5),Z3491,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1292 u58 58),Z4130,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1900 u69 69),Z2600⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z3663,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,(R (R Z1480 u89 89) u125 125),(R Z2061 u72 72),Z2736⟩,⟨⟨Z933,Z3837,Z933,Z933⟩,Z1571,(R u105 Z2309 105),Z2838⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3320,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1124 7),Z4077,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1786,Z2442⟩,⟨⟨(R u6 Z635 6),Z3524,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1333,Z4148,Z1333,Z1333⟩,(R u70 Z1938 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z811 1),Z3722,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R (R Z2138 u41 41) u58 58),Z2765⟩,⟨⟨Z972,Z3881,Z972,Z972⟩,(R Z1609 u64 64),Z2340,Z2862⟩⟩,⟨⟨⟨Z427,Z3375,Z427,Z427⟩,⟨Z1158,Z4094,Z1158,Z1158⟩,Z1828,Z2483⟩,⟨⟨(R u70 Z673 70),Z3578,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1376,(R u7 Z1973 7),(R u124 Z2675 124)⟩,⟨⟨(R Z868 u2 2),Z3763,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1526,(R (R Z2193 u41 41) u59 59),Z2788⟩,⟨⟨Z1006,(R (R Z4025 u12 12) u76 76),Z1006,Z1006⟩,(R u1 Z1656 1),Z2368,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z3420,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,⟨(R u57 Z1220 57),Z4112,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1851,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3623,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1430,Z2011,(R u124 Z2693 124)⟩,⟨⟨Z900,Z3801,Z900,Z900⟩,Z1544,Z2234,Z2811⟩,⟨⟨Z1045,Z4042,Z1045,Z1045⟩,Z1707,Z2390,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u128 (R u124 Z3297 124) 128),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1095 70),Z4064,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1754,Z2425⟩,⟨⟨Z612,Z3500,Z612,Z612⟩,⟨Z1306,Z4134,Z1306,Z1306⟩,Z1905,Z2610⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3689,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1484,(R u121 (R u105 Z2096 105) 121),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z942,Z3854,Z942,Z942⟩,Z1576,(R u105 Z2320 105),Z2845⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3328,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1130 7),Z4081,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1796 u67 67),Z2453⟩,⟨⟨(R u6 Z644 6),Z3557,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1345 u59 59),Z4153,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1946 70),Z2647⟩,⟨⟨(R u65 Z830 65),Z3737,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1506,(R Z2143 u58 58),Z2770⟩,⟨⟨Z977,Z3885,Z977,Z977⟩,(R Z1613 u64 64),Z2345,Z2871⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z3382,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,⟨Z1172,Z4098,Z1172,Z1172⟩,Z1834,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z679 70),Z3593,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1402,(R u7 Z1978 7),Z2679⟩,⟨⟨Z876,Z3769,Z876,Z876⟩,Z1531,(R u105 Z2198 105),Z2796⟩,⟨⟨Z1013,(R (R Z4030 u12 12) u76 76),Z1013,Z1013⟩,(R u65 Z1673 65),Z2377,(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨⟨Z519,Z3430,Z519,Z519⟩,⟨(R u57 Z1229 57),Z4116,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,Z2579⟩,⟨⟨(R u71 Z721 71),Z3641,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),Z2023,Z2704⟩,⟨⟨Z907,Z3816,Z907,Z907⟩,Z1549,(R u124 Z2261 124),Z2815⟩,⟨⟨(R Z1054 u69 69),Z4047,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1722,Z2398,(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
