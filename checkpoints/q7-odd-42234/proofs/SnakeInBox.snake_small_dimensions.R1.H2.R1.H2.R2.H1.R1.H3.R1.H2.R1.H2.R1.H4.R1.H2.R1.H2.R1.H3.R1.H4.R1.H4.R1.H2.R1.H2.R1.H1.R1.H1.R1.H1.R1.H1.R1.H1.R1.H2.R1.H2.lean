import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375425) (lf 286739) (lf 286739)) (lf 11879686315) (lf 127008023109831) (lf 6913040425)) (node (node (lf 954862087519248530) (lf 3252619) (lf 954862087519248530) (lf 954862087519248530)) (lf 33538661834789) (lf 8781650092566125297862) (lf 132507192058031)) (node (node (lf 12684861595) (lf 126455917625396) (lf 12684861595) (lf 12684861595)) (lf 35738222026805) (lf 123709622493337) (lf 17181941996)) (node (node (lf 55528894308389) (lf 131955757547606) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744825) (lf 122610245099679) (lf 3383707))) (node (node (node (lf 630829) (lf 3342673) (lf 630829) (lf 630829)) (lf 7449468971) (lf 119310502109321) (lf 8120770601)) (node (node (lf 31338296188949) (lf 3539325) (lf 31338296188949) (lf 31338296188949)) (lf 846777897163571348) (lf 1080978823360118984) (lf 141303419363565)) (node (node (lf 10805829783) (lf 2064508) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 122610245001371) (lf 141304358756543)) (node (node (lf 1368103) (lf 139653010145376) (lf 1368103) (lf 1368103)) (lf 9445602263833815416992) (lf 141302345490641) (lf 3293455))) (node (node (node (lf 1812111379) (lf 3342685) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 14698537163) (lf 68726792429613)) (node (node (lf 7969714099905612644488) (lf 119856968712216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703145) (lf 14497259668) (lf 811059)) (node (node (lf 10625612834976808796184) (lf 117660629778496) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9298023808194401697948) (lf 8389402701) (lf 141304358904033)) (node (lf 92919941079177) (lf 11953868503918762827842) (lf 6913024035) (lf 3277083))) (node (node (node (lf 46732801155093) (lf 3424613) (lf 46732801155093) (lf 46732801155093)) (lf 864788446912544936) (lf 7449747535) (lf 139104127590605)) (node (node (lf 120409073885339) (lf 123156577386536) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665770) (lf 999917878962077846) (lf 136905775325369)) (node (node (lf 6644080675) (lf 136352864600136) (lf 6644080675) (lf 6644080675)) (lf 140200686117039) (lf 69825364451359) (lf 9482770506746634698944)) (node (lf 11611234467) (lf 1630279) (lf 7449927779) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 1035945575865442498) (lf 8121016393)) (node (node (lf 1252017190694215698) (lf 3449251) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11363446580124630417428) (lf 12396644407632502292552) (lf 16040911055)) (node (node (lf 846764701413228692) (lf 139650057355316) (lf 846764701413228692) (lf 846764701413228692)) (lf 33539064504349) (lf 136904298930377) (lf 140754468831420)) (node (node (lf 99517145063587) (lf 123159932829786) (lf 99517145063587) (lf 99517145063587)) (lf 106115557171361) (lf 140202699579551) (lf 3293449))) (node (node (node (lf 1679533) (lf 3490133) (lf 1679533) (lf 1679533)) (lf 91277957943850287122169894) (lf 972891882211819656) (lf 15906463915)) (node (node (lf 88520954929301) (lf 3441023) (lf 88520954929301) (lf 88520954929301)) (lf 1515577) (lf 5704933443) (lf 141303419347121)) (node (node (lf 12819095707) (lf 116560715481146) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 14698496154) (lf 1153061708850118878)) (node (node (lf 127005338443943) (lf 138553766936676) (lf 127005338443943) (lf 127005338443943)) (lf 5570617411) (lf 123709622460577) (lf 3227925))) (node (node (node (lf 5570256915) (lf 3375457) (lf 5570256915) (lf 5570256915)) (lf 62125695672361) (lf 630853) (lf 16175177933)) (node (node (lf 7969822190145161560200) (lf 131951596797976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 1761367) (lf 2015410)) (node (node (lf 123705863954585) (lf 126456722931776) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 12839366270349736509468) (lf 141304224751841)) (node (lf 101716705222793) (lf 125907571876035) (lf 6778806309) (lf 3195173))) (node (node (node (lf 99516071190675) (lf 3195245) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 7449862223) (lf 69826572574823)) (node (node (lf 120409073868947) (lf 136350717116456) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124557991190806554) (lf 123709622509781) (lf 1153058410315055288)) (node (node (lf 6644129827) (lf 119860995244116) (lf 6644129827) (lf 6644129827)) (lf 864796144299262110) (lf 105785658228184424664121374) (lf 3187075)) (node (lf 12550791339) (lf 56630687899719) (lf 135805726941383) (lf 3473717)))) (node (node (node (node (lf 40134926082057) (lf 3162439) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 114912455614661) (lf 7584129097)) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (lf 101716973740181) (lf 123709085573321) (lf 140203773452495)) (node (node (lf 6375612447) (lf 1736788) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 8265118743802991411352) (lf 1720444884832075838)) (node (node (lf 125906229436579) (lf 136354072559706) (lf 125906229436579) (lf 125906229436579)) (lf 141300197728417) (lf 9371950412022486253726) (lf 3244301))) (node (node (node (lf 647215) (lf 3424599) (lf 647215) (lf 647215)) (lf 16040468655) (lf 1486230763086635074) (lf 130857723052202)) (node (node (lf 101715094462601) (lf 92369177608216) (lf 101715094462601) (lf 101715094462601)) (lf 31339638497305) (lf 5839151123) (lf 1085498367919390896)) (node (node (lf 14966841503) (lf 125356808634426) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 8389402715) (lf 1148553160883421374)) (node (node (lf 126455515512999) (lf 138553901154406) (lf 126455515512999) (lf 126455515512999)) (lf 13624713411) (lf 1153045214564909216) (lf 3375385))) (node (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 15906480331) (lf 15906676909)) (node (node (lf 50031738707987) (lf 98967321215016) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184537) (lf 1540282755446358038) (lf 17114783975)) (node (node (lf 123708011454621) (lf 139650862661696) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956079) (lf 69825498701915) (lf 141304224555201)) (node (lf 828755251310133384) (lf 117111747322053) (lf 13134568224772871192612) (lf 3457321))) (node (node (node (lf 117110136283283) (lf 3309935) (lf 117110136283283) (lf 117110136283283)) (lf 3959840787) (lf 14966989007) (lf 69826438291503)) (node (node (lf 1946378261) (lf 102266661453876) (lf 1946378261) (lf 1946378261)) (lf 105015911211163) (lf 123709622509769) (lf 8389615707)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (lf 35738221944865) (lf 123710025195679) (lf 3285391)) (node (lf 3288703019) (lf 113812943986883) (lf 135255904018630) (lf 3277113)))) (node (node (node (node (lf 11275534473) (lf 3342667) (lf 11275534473) (lf 11275534473)) (lf 3288719403) (lf 114912455614601) (lf 6778593321)) (node (node (lf 117658348609682) (lf 3416479) (lf 117658348609682) (lf 117658348609682)) (lf 103916265447573) (lf 132505178579145) (lf 7584211053)) (node (node (lf 4228112407) (lf 1867876) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 1794139) (lf 14093884496544365527102)) (node (node (lf 125906229502117) (lf 126458870415456) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545776) (lf 1585320401457250336) (lf 3162383))) (node (node (node (lf 1695919) (lf 3391835) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 13758980291) (lf 68727060930661)) (node (node (lf 101715094446217) (lf 105563317338136) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023593) (lf 5704933397) (lf 1007715)) (node (node (lf 53328528793625) (lf 138550948364346) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 8389353501) (lf 141304359002305)) (node (node (lf 3825541157) (lf 139654083887216) (lf 3825541157) (lf 3825541157)) (lf 46734143692867) (lf 6913040483) (lf 3522841))) (node (node (node (lf 1220629) (lf 3228003) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 1062963875027697860) (lf 132507057823949)) (node (node (lf 102815008792731) (lf 109962437656616) (lf 102815008792731) (lf 102815008792731)) (lf 1116998273120764056) (lf 119311441649815) (lf 2039929)) (node (node (lf 1008911880453079196) (lf 123158724870216) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 11732417495893935505438) (lf 69825498701855) (lf 141303419248833)) (node (lf 32438613270563) (lf 954875284611965122) (lf 15369535652) (lf 3260715))) (node (node (node (lf 117110136348821) (lf 3391859) (lf 117110136348821) (lf 117110136348821)) (lf 12550824099) (lf 16040714443) (lf 16175194319)) (node (node (lf 237589) (lf 117659824472116) (lf 237589) (lf 237589)) (lf 855787295844155546) (lf 119311441666201) (lf 8255135803)) (node (node (lf 1351717) (lf 119861129461846) (lf 1351717) (lf 1351717)) (lf 11806208975238511067168) (lf 140202833862863) (lf 3449251)) (node (lf 7315267629) (lf 127007486189767) (lf 1108016365720617126) (lf 3506491))))) (node (node (node (node (node (lf 548883) (lf 3408193) (lf 548883) (lf 548883)) (lf 11611234469) (lf 963883583378350274) (lf 8121098343)) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 1712209) (lf 140203907735759)) (node (node (lf 10805813397) (lf 131953475846196) (lf 10805813397) (lf 10805813397)) (lf 35738222026797) (lf 136903762026697) (lf 140754468831420)) (node (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (lf 106115691323553) (lf 140202699612367) (lf 3178761))) (node (node (node (lf 147339658756124) (lf 3375445) (lf 147339658756124) (lf 147339658756124)) (lf 4228243495) (lf 972891882211819716) (lf 13282196226605524254760)) (node (node (lf 10330428900450345598996) (lf 3359103) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 828761849185206420) (lf 1080987069898670284) (lf 132507192107217)) (node (node (lf 12819112095) (lf 2080894) (lf 12819112095) (lf 12819112095)) (lf 139101174472891) (lf 14899962058) (lf 140204310388927)) (node (node (lf 1324083581899038754) (lf 126459138850916) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 4765294659) (lf 123710025113761) (lf 3326223))) (node (node (node (lf 5570207763) (lf 3211615) (lf 5570207763) (lf 5570207763)) (lf 35737416622121) (lf 14698504387) (lf 13429734148748914294828)) (node (node (lf 7969822190145161576596) (lf 123155503644696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703129) (lf 118761551593620) (lf 679987)) (node (node (lf 10625756950164884652056) (lf 119859653066816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9298023808194401632412) (lf 8389402653) (lf 141304358904001)) (node (lf 101716705222823) (lf 11953940561512800755778) (lf 13060754226330580041762) (lf 3178785))) (node (node (node (lf 46732801187861) (lf 3424615) (lf 46732801187861) (lf 46732801187861)) (lf 1080961229026328744) (lf 7449731147) (lf 139104127590573)) (node (node (lf 102815008776339) (lf 125355600674856) (lf 102815008776339) (lf 102815008776339)) (lf 94905178124558541550665754) (lf 1108007568621101206) (lf 141303956054201)) (node (node (lf 2886000675) (lf 138551887888456) (lf 2886000675) (lf 2886000675)) (lf 140200686117023) (lf 69825364418639) (lf 9482770504547611443392)) (node (lf 12550774955) (lf 43435608825923) (lf 6913024071) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3391811) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 1646665) (lf 8121016361)) (node (node (lf 1252047977422446610) (lf 3473785) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 11363464594523139899412) (lf 12396716465226540220488) (lf 16040911023)) (node (node (lf 1302559) (lf 1523770) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 123709622395033) (lf 2089087)) (node (node (lf 125905424130211) (lf 125358956118106) (lf 125905424130211) (lf 125905424130211)) (lf 141300197728441) (lf 8265145767599913156766) (lf 3326217))) (node (node (node (lf 13691617436) (lf 3539285) (lf 13691617436) (lf 13691617436)) (lf 11879702699) (lf 972891882211803272) (lf 16040681643)) (node (node (lf 119307280507029) (lf 3473791) (lf 119307280507029) (lf 119307280507029)) (lf 35737953542185) (lf 5704933395) (lf 141303419117745)) (node (node (lf 14966579355) (lf 117660227125306) (lf 14966579355) (lf 14966579355)) (lf 139100906021037) (lf 122060489179290) (lf 1153061708850118846)) (node (node (lf 127005338427555) (lf 139653278580836) (lf 127005338427555) (lf 127005338427555)) (lf 6644359235) (lf 141302345375905) (lf 3277077))) (node (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 893005) (lf 16175177901)) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 52232641470535) (lf 17114800375)) (node (node (lf 123708011454623) (lf 131954281152576) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244527) (lf 12839492371139302883356) (lf 141304224751809)) (node (lf 6789194545579406164104) (lf 117111747289283) (lf 59930162520101) (lf 3227941))) (node (node (node (lf 117108257235091) (lf 3309933) (lf 117108257235091) (lf 117108257235091)) (lf 3557187619) (lf 100949364644900102929465414) (lf 69826572574799)) (node (node (lf 837756402579759250) (lf 138549740404776) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648939) (lf 119311441764553) (lf 136905708208312)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (lf 1144019871287591070) (lf 123710025195735) (lf 3195139)) (node (lf 12550758563) (lf 56630687883331) (lf 135805726941351) (lf 3506485)))) (node (node (node (node (lf 145140366901257) (lf 3227975) (lf 145140366901257) (lf 145140366901257)) (lf 15906349229) (lf 119310502125765) (lf 7584129065)) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (lf 103915996995749) (lf 132505178595529) (lf 140203773452463)) (node (node (lf 2080595991) (lf 1753174) (lf 2080595991) (lf 2080595991)) (lf 68723839311925) (lf 9150593986187843240088) (lf 1720444884831944766)) (node (node (lf 99517413531813) (lf 138553095848026) (lf 99517413531813) (lf 99517413531813)) (lf 106115288670369) (lf 1843297) (lf 3260685))) (node (node (node (lf 148439304618014) (lf 3473751) (lf 148439304618014) (lf 148439304618014)) (lf 11745452199) (lf 1486237360290627659) (lf 15839346858)) (node (node (lf 88520954912905) (lf 98966247473176) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119913) (lf 6107586627) (lf 9445818464107209818288)) (node (node (lf 8191210140627843104918) (lf 126456320278586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472885) (lf 6510305309) (lf 141304359002361)) (node (node (lf 126455515504802) (lf 139653412798566) (lf 126455515504802) (lf 126455515504802)) (lf 13624729795) (lf 1153045214564843680) (lf 3408153))) (node (node (node (lf 12013723795) (lf 3539297) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 14027432133) (lf 16980484301)) (node (node (lf 10404224882845128286226) (lf 1376296) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614182553) (lf 1540278906820018198) (lf 17114783959)) (node (node (lf 123708011454617) (lf 116561655005256) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956063) (lf 53332690001999) (lf 141303956250849)) (node (lf 828759099802173576) (lf 125907840344261) (lf 130307497435301) (lf 3162411))) (node (node (node (lf 99516339658901) (lf 3457393) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 16040730831) (lf 13503521126143398363182)) (node (node (lf 237595) (lf 105565196386356) (lf 237595) (lf 237595)) (lf 102816351084699) (lf 136904298930391) (lf 8389615675)) (node (node (lf 12013854883) (lf 136353669906516) (lf 12013854883) (lf 12013854883)) (lf 11806208975238779568176) (lf 123710025162959) (lf 3326211)) (node (lf 3020251173) (lf 118210990497987) (lf 135255904018598) (lf 3359035)))) (node (node (node (node (lf 13423018121) (lf 3457359) (lf 13423018121) (lf 13423018121)) (lf 3288719399) (lf 119310502125705) (lf 8121098313)) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (lf 101716973625493) (lf 132506252353741) (lf 62129856946257)) (node (node (lf 6375596055) (lf 1884262) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 6376087579) (lf 141304358953183)) (node (node (lf 810742502202319010) (lf 131956428636256) (lf 810742502202319010) (lf 810742502202319010)) (lf 9445602264933595545760) (lf 123710025179345) (lf 3211535))) (node (node (node (lf 13825851550) (lf 3178845) (lf 13825851550) (lf 13825851550)) (lf 16040452263) (lf 14698520779) (lf 68727060930637)) (node (node (lf 119307280490633) (lf 109961363914776) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023577) (lf 1531270608053633044) (lf 1007699)) (node (node (lf 53330676293663) (lf 139650460008506) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971869) (lf 6510256205) (lf 141304358969585)) (node (node (lf 89462576903014139050622984) (lf 138555109113976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042021443) (lf 6778806339) (lf 3162395))) (node (node (node (lf 29138736029715) (lf 3260771) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 1695823) (lf 132507057823917)) (node (node (lf 120407194837147) (lf 116559507521576) (lf 120407194837147) (lf 120407194837147)) (lf 1116994424494424216) (lf 122609976533143) (lf 25233924152)) (node (node (lf 1008911880453079192) (lf 125357748158536) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115691405487) (lf 69825364451415) (lf 9482770506747171700960)) (node (lf 32438747488291) (lf 1026932878649893058) (lf 129757741613220) (lf 3309867))) (node (node (node (lf 810733705035423890) (lf 3424627) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550824083) (lf 14966972615) (lf 16175194287)) (node (node (lf 499741) (lf 119858847760436) (lf 499741) (lf 499741)) (lf 846779546229620890) (lf 136903762043033) (lf 2072701)) (node (node (lf 29139809902627) (lf 123159664394326) (lf 29139809902627) (lf 29139809902627)) (lf 11806208974138999439392) (lf 140202833862815) (lf 3482023)) (node (lf 7315234853) (lf 127008023060679) (lf 7584145509) (lf 3522875))))) (node (node (node (node (node (lf 548899) (lf 3440961) (lf 548899) (lf 548899)) (lf 12684992683) (lf 1035941177416278210) (lf 7584145481)) (node (node (lf 47830433718291) (lf 3408249) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608782372) (lf 53331750412361) (lf 140203907735727)) (node (node (lf 12684894365) (lf 136351522422836) (lf 12684894365) (lf 12684894365)) (lf 68723839311931) (lf 119311307448473) (lf 17181941948)) (node (node (lf 10773348923201055662114) (lf 138552827412566) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 141300197744817) (lf 140202699612319) (lf 3211529))) (node (node (node (lf 1417373) (lf 3391829) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 936859236700815496) (lf 16040960203)) (node (node (lf 10330428900450345598984) (lf 3383707) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 846776247694688404) (lf 5839167571) (lf 141303419363537)) (node (node (lf 14966595743) (lf 105565599039546) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 14899962010) (lf 140204310257855)) (node (node (lf 96218610196643) (lf 131956697071716) (lf 96218610196643) (lf 96218610196643)) (lf 6644342851) (lf 141302345490593) (lf 3178773))) (node (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 981897982156300482) (lf 16175177957)) (node (node (lf 7969822186296669536392) (lf 125354526933016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184565) (lf 14295793812) (lf 1666398938913718322)) (node (node (lf 106113677910173) (lf 123158187999296) (lf 106113677910173) (lf 106113677910173)) (lf 9298010295745849426076) (lf 8389304397) (lf 141304358772929)) (node (lf 101716168335497) (lf 112713432342723) (lf 1876069) (lf 3211553))) (node (node (node (lf 10182981046451145187346) (lf 3457383) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1080969475564880044) (lf 6375989319) (lf 9298240007367613317292)) (node (node (lf 120407194820755) (lf 126455112319016) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124558541550600218) (lf 1108004270018969750) (lf 140754200477912)) (node (node (lf 3422871587) (lf 139651399532616) (lf 3422871587) (lf 3422871587)) (lf 140200551866543) (lf 69825364418591) (lf 9482761497348356702400)) (node (lf 102816082649251) (lf 47833655337027) (lf 61029808365639) (lf 3391797)))) (node (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 4899528773) (lf 6912811049)) (node (node (lf 87421443301523) (lf 3506553) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608667668) (lf 114912858317001) (lf 17114718415)) (node (node (lf 2214846491) (lf 1572928) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 136904298930329) (lf 69826438225983)) (node (node (lf 99517413499043) (lf 126458467762266) (lf 99517413499043) (lf 99517413499043)) (lf 106115557105825) (lf 9371954918371161129118) (lf 3178765))) (node (node (node (lf 385055) (lf 3359063) (lf 385055) (lf 385055)) (lf 11879702695) (lf 1663051) (lf 15973843146)) (node (node (lf 101715631349911) (lf 3506559) (lf 101715631349911) (lf 101715631349911)) (lf 35737953542169) (lf 6107619411) (lf 1153054011731837136)) (node (node (lf 12819095703) (lf 119859250413626) (lf 12819095703) (lf 12819095703)) (lf 139100906021021) (lf 6510305365) (lf 1153061708849987774)) (node (node (lf 95668787273890) (lf 131956831289446) (lf 95668787273890) (lf 95668787273890)) (lf 97322144410151951708749891) (lf 1153045214564909264) (lf 3211543))) (node (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 14027432139) (lf 16980484325)) (node (node (lf 50031738724379) (lf 138548666662936) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 52232641470487) (lf 16712130791)) (node (node (lf 106113677893785) (lf 136352327729216) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244511) (lf 1826911) (lf 141304224686305)) (node (lf 828759099802173604) (lf 125907840311491) (lf 6778560549) (lf 3309861))) (node (node (node (lf 99516339626131) (lf 3342701) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 14027448523) (lf 69826572574767)) (node (node (lf 1286173) (lf 139649252048936) (lf 1286173) (lf 1286173)) (lf 103916399583387) (lf 136903762043093) (lf 140754200232120)) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (lf 1144019321196232862) (lf 123710025195727) (lf 3219847)) (node (lf 837765199746654370) (lf 56630687948871) (lf 131407143297191) (lf 3522869)))) (node (node (node (node (lf 145140367032329) (lf 3424585) (lf 145140367032329) (lf 145140367032329)) (lf 8707709976289488486564) (lf 110514274869385) (lf 8121000009)) (node (node (lf 86871620378770) (lf 3375485) (lf 86871620378770) (lf 86871620378770)) (lf 99517816152213) (lf 132506252353743) (lf 9372026984762097385646)) (node (node (lf 4228112411) (lf 1785946) (lf 4228112411) (lf 4228112411)) (lf 68723839311917) (lf 9150562459341049888920) (lf 14093884496544365527102)) (node (node (lf 125905692598437) (lf 139652607492186) (lf 125905692598437) (lf 125905692598437)) (lf 141300197630113) (lf 6510338129) (lf 3293453))) (node (node (node (lf 1433759) (lf 3490135) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 120410416455883) (lf 15973564586)) (node (node (lf 101715631349909) (lf 1245208) (lf 101715631349909) (lf 101715631349909)) (lf 66524279119897) (lf 6107586579) (lf 1153054011731607728)) (node (node (lf 1318945) (lf 131953878499386) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 8389353557) (lf 141304359002353)) (node (node (lf 1384489) (lf 136355548954736) (lf 1384489) (lf 1384489)) (lf 111063963566275) (lf 9445746397715736690848) (lf 3424537))) (node (node (node (lf 12013756563) (lf 3162467) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 15906513101) (lf 16980484269)) (node (node (lf 10404368998033204142098) (lf 102265856147496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 864792845361676440) (lf 1540282755446259734) (lf 16577781975)) (node (node (lf 864779649745649816) (lf 117661166649416) (lf 864779649745649816) (lf 864779649745649816)) (lf 69823216705583) (lf 69825498701911) (lf 141303956250817)) (node (lf 828759099802157192) (lf 125908377215173) (lf 15839568068) (lf 3195179))) (node (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (lf 12148170915) (lf 13893198023) (lf 16175194343)) (node (node (lf 2214830101) (lf 109963242962996) (lf 2214830101) (lf 2214830101)) (lf 855787295844221098) (lf 123709622509721) (lf 8523833435)) (node (node (lf 12013887651) (lf 138552693194836) (lf 12013887651) (lf 12013887651)) (lf 11806208975238779568160) (lf 140202833862871) (lf 3350935)) (node (lf 7315234859) (lf 127007083520195) (lf 130857387475110) (lf 3391803)))) (node (node (node (node (lf 13423149193) (lf 3178833) (lf 13423149193) (lf 13423149193)) (lf 7449485359) (lf 119311039013061) (lf 8121098281)) (node (node (lf 18143619768341) (lf 3473789) (lf 18143619768341) (lf 18143619768341)) (lf 103915996881045) (lf 132506252353737) (lf 7584194641)) (node (node (lf 6375858207) (lf 1966192) (lf 6375858207) (lf 6375858207)) (lf 106115557187765) (lf 6107586587) (lf 141304358953151)) (node (node (lf 1026915284316102818) (lf 136354475212896) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9445602264933595480224) (lf 141302345490649) (lf 3244303))) (node (node (node (lf 1204243) (lf 3195229) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 120410416439491) (lf 68727060930605)) (node (node (lf 101715631349897) (lf 116558433779736) (lf 101715631349897) (lf 101715631349897)) (lf 66524279021593) (lf 119311307415701) (lf 1007667)) (node (node (lf 53330676293661) (lf 109964048269376) (lf 53330676293661) (lf 53330676293661)) (lf 7084401006900703232156) (lf 8389402709) (lf 141304358969569)) (node (node (lf 97318121824421) (lf 139654620758136) (lf 97318121824421) (lf 97318121824421)) (lf 55531042054213) (lf 6778806307) (lf 3195163))) (node (node (node (lf 46732801122323) (lf 3309923) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607917) (lf 5436465223) (lf 139104396091597)) (node (node (lf 102814874558611) (lf 117659019165736) (lf 102814874558611) (lf 102814874558611)) (lf 1116998273120665752) (lf 135804116066455) (lf 141303956299993)) (node (node (lf 1335331) (lf 126457259802696) (lf 1335331) (lf 1335331)) (lf 106115691405471) (lf 52232909938719) (lf 9482770506747171700928)) (node (lf 1342097980676988962) (lf 1026937276964839618) (lf 129757741613220) (lf 3457325))) (node (node (node (lf 954848893111279762) (lf 3506547) (lf 954848893111279762) (lf 954848893111279762)) (lf 837768498751226002) (lf 16040714439) (lf 140203907735783)) (node (node (lf 10805813403) (lf 123157382692916) (lf 10805813403) (lf 10805813403)) (lf 855786745484361882) (lf 123709622493385) (lf 1711436586065690684)) (node (node (lf 55528894275619) (lf 125358687682646) (lf 55528894275619) (lf 55528894275619)) (lf 106115691421873) (lf 122610245099727) (lf 3514795)) (node (lf 7315365933) (lf 127007486173379) (lf 8121016421) (lf 3162431))))) (node (node (node (node (node (lf 141841429446674) (lf 3522881) (lf 141841429446674) (lf 141841429446674)) (lf 15906218155) (lf 1035945575865450695) (lf 7584145449)) (node (node (lf 47830836387863) (lf 3424633) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608782356) (lf 62128917192777) (lf 17114718439)) (node (node (lf 12684861589) (lf 138550545711156) (lf 12684861589) (lf 12684861589)) (lf 33539064504365) (lf 136903762026649) (lf 16980476092)) (node (node (lf 95119098552483) (lf 139652339056726) (lf 95119098552483) (lf 95119098552483)) (lf 141300197744801) (lf 140202699579599) (lf 3227913))) (node (node (node (lf 1679517) (lf 3424597) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 972888033719779464) (lf 16040960171)) (node (node (lf 10330428900450345582600) (lf 3408255) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846777897163456660) (lf 6107603027) (lf 141303419347153)) (node (node (lf 10671579287) (lf 109963645616186) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 122060489179290) (lf 140203773386943)) (node (node (lf 127004935774371) (lf 136354743648356) (lf 127004935774371) (lf 127004935774371)) (lf 5033746499) (lf 141302345441489) (lf 3195157))) (node (node (node (lf 5570224147) (lf 3342687) (lf 5570224147) (lf 5570224147)) (lf 35737416605737) (lf 663629) (lf 16980517101)) (node (node (lf 7969822190145161576584) (lf 126454038577176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 118761551593620) (lf 2023603)) (node (node (lf 106113677910169) (lf 125357211287616) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808193998979228) (lf 8389304349) (lf 141304224751857)) (node (lf 101716168319113) (lf 117111478853827) (lf 6778806341) (lf 3277089))) (node (node (node (lf 86321931657363) (lf 3309929) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 7449731143) (lf 1957999)) (node (node (lf 120409073901723) (lf 131952670539816) (lf 120409073901723) (lf 120409073901723)) (lf 94905178115550791936065562) (lf 1108007568553853078) (lf 140754200477880)) (node (node (lf 3422904355) (lf 117661971955796) (lf 3422904355) (lf 3422904355)) (lf 140200551866527) (lf 105784551419033653416149022) (lf 3162371)) (node (lf 11745452195) (lf 47834058006599) (lf 13208364209366475784230) (lf 3424565)))) (node (node (node (node (lf 13020446866) (lf 3342661) (lf 13020446866) (lf 13020446866)) (lf 12684992677) (lf 12101424440460528091144) (lf 8121098341)) (node (node (lf 118207768879251) (lf 3539321) (lf 118207768879251) (lf 118207768879251)) (lf 101716973740197) (lf 132505178595533) (lf 17114718383)) (node (node (lf 4228128799) (lf 1638472) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 136903761928345) (lf 1720444884832075870)) (node (node (lf 125905692565667) (lf 131956025983066) (lf 125905692565667) (lf 125905692565667)) (lf 141300197728433) (lf 9371954918370892693662) (lf 3195149))) (node (node (node (lf 647199) (lf 3408215) (lf 647199) (lf 647199)) (lf 12819243183) (lf 50033081278531) (lf 15973843114)) (node (node (lf 119307817394327) (lf 3539327) (lf 119307817394327) (lf 119307817394327)) (lf 66524816023605) (lf 5839151171) (lf 1153054011731837104)) (node (node (lf 14966579351) (lf 123157785346106) (lf 14966579351) (lf 14966579351)) (lf 106115557138605) (lf 6510305357) (lf 1153061708313116862)) (node (node (lf 126455112851618) (lf 136354877866086) (lf 126455112851618) (lf 126455112851618)) (lf 13356277955) (lf 1013431976446263456) (lf 3277079))) (node (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (lf 11216124826914795126824) (lf 13758980293) (lf 15906676941)) (node (node (lf 50031738740763) (lf 139648178307096) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184553) (lf 1540282755446358086) (lf 16712130775)) (node (node (lf 123705863938201) (lf 138551351017536) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956091) (lf 53332690034775) (lf 141304224686273)) (node (lf 792726454291169416) (lf 125908377182403) (lf 59930162274341) (lf 3162407))) (node (node (node (lf 117108525670547) (lf 3285391) (lf 117108525670547) (lf 117108525670547)) (lf 3959840803) (lf 14027448519) (lf 69826438291535)) (node (node (lf 2214830107) (lf 1474612) (lf 2214830107) (lf 2214830107)) (lf 105015911276699) (lf 119311441764505) (lf 8523849851)) (node (node (lf 12013838499) (lf 126458065109076) (lf 12013838499) (lf 12013838499)) (lf 1581121) (lf 140202833862875) (lf 3227907)) (node (lf 1417261) (lf 12027736546106405347394) (lf 135805189808295) (lf 3227961)))) (node (node (node (node (lf 110512261243017) (lf 3195211) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 119311039013063) (lf 8120999977)) (node (node (lf 117658348617879) (lf 3391869) (lf 117658348617879) (lf 117658348617879)) (lf 103916265447589) (lf 123709085556937) (lf 1974385)) (node (node (lf 6375596059) (lf 1835104) (lf 6375596059) (lf 6375596059)) (lf 68723839311901) (lf 9150593986187843141784) (lf 1720444884026638398)) (node (node (lf 125906229469349) (lf 125359358771296) (lf 125906229469349) (lf 125906229469349)) (lf 7121298999747529801888) (lf 6510338081) (lf 3326221))) (node (node (node (lf 1695903) (lf 3539287) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 13893214411) (lf 1941613)) (node (node (lf 119307817394325) (lf 102264782405656) (lf 119307817394325) (lf 119307817394325)) (lf 35737953443865) (lf 1744981) (lf 1153054011597390000)) (node (node (lf 35736342749209) (lf 136351925076026) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 8389353549) (lf 141304359002337)) (node (node (lf 3288670245) (lf 138554572243056) (lf 3288670245) (lf 3288670245)) (lf 1613893) (lf 1153045214162190496) (lf 3490073))) (node (node (node (lf 801725406134829203) (lf 3195235) (lf 801725406134829203) (lf 801725406134829203)) (lf 132504104607919) (lf 15906480325) (lf 139104396091621)) (node (node (lf 87421711769747) (lf 105564391079976) (lf 87421711769747) (lf 87421711769747)) (lf 1116998273120764072) (lf 122610110881991) (lf 1144050661371723990)) (node (node (lf 1008894837821505688) (lf 119860189937736) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 69823216705567) (lf 69825498701903) (lf 141303956119745)) (node (lf 1400875) (lf 125908377247941) (lf 15839568036) (lf 3244331))) (node (node (node (lf 117110136316053) (lf 3359091) (lf 117110136316053) (lf 117110136316053)) (lf 12148170899) (lf 14966972619) (lf 17114734831)) (node (node (lf 270365) (lf 116560312827956) (lf 270365) (lf 270365)) (lf 855787295844221082) (lf 136903762043081) (lf 8523833403)) (node (node (lf 801734203301724323) (lf 139652204838996) (lf 801734203301724323) (lf 801734203301724323)) (lf 11806208975238779502624) (lf 123710025162911) (lf 3416479)) (node (lf 3288703013) (lf 118211393167559) (lf 135255433986214) (lf 3440955)))) (node (node (node (node (lf 368669) (lf 3211601) (lf 368669) (lf 368669)) (lf 4228243499) (lf 114912455598217) (lf 7583899689)) (node (node (lf 31337759301653) (lf 3506557) (lf 31337759301653) (lf 31337759301653)) (lf 846777897163571364) (lf 1008921229322191048) (lf 13577312605488510795824)) (node (node (lf 10805829787) (lf 2031736) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 104576584825607806998102042) (lf 141304358887647)) (node (node (lf 1026919682631049378) (lf 138553498501216) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9445602264933327044768) (lf 123710025179297) (lf 3260687))) (node (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 13893198019) (lf 68726792429645)) (node (node (lf 6789122479188201341064) (lf 117657945423896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11511308769138242289688) (lf 14497259716) (lf 811091)) (node (node (lf 53330676293657) (lf 116561118134336) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401697964) (lf 6510256157) (lf 141304358969537)) (node (node (lf 101716168335525) (lf 139654889193596) (lf 101716168335525) (lf 101716168335525)) (lf 55531042086981) (lf 6913024067) (lf 3244315))) (node (node (node (lf 29139004497941) (lf 3391845) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 6376005711) (lf 139104396091565)) (node (node (lf 120407060603027) (lf 119858042454056) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 1108007568621101254) (lf 141303956299961)) (node (node (lf 2885984291) (lf 131954818023496) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 69825364451407) (lf 9482770506747171569856)) (node (lf 11745468587) (lf 1026937276964864197) (lf 1892455) (lf 3457327))) (node (node (node (lf 954862087250813074) (lf 3539315) (lf 954862087250813074) (lf 954862087250813074)) (lf 1482805) (lf 16040845519) (lf 132507192058063)) (node (node (lf 10537361557) (lf 125356405981236) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 136904298930389) (lf 141304224653501)) (node (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (lf 106115691421857) (lf 140202699612375) (lf 3547567)) (node (lf 90673421238059478307651620) (lf 127008023044291) (lf 6913040457) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e0e2a9859908ba133a5c0c02700520cf25bfc2a3053e041c03e4b7d88aa127a43cc8790d892dee0c585d696f31a141b2872a96ef095434286b496eb08e40d64b738d9e13dc3724b7184160cf25b7c26912152db6155890c96d713b42604b6986c200ea5b3c12d09cd2d9608085288f3322443cc4b258d8a2c942674b63806602243cf886f0f5d2d86134828496b71ccc5ad4b5f8d961cec3724b5d8dde2c7a5adc6cb0e51209e444882685e70bcc3644b598d0e1ca2430c88910c11ed644487b496af1d545a74815911220525a8c4eb16a12d5602a80ea96a7199c3174b518daa277a419c86510652d3e36686e4969b069c2f94b4b84e61b22439c87510e52d2636984de968f0d3c3884b458da61ca25a1c66907d22d0656e870e967f0c0413482868f3b1e740194431874e10c259ec2b50db5213e428884e938f0aa41cb89c6967718dc2eb4b39905a21223bbc777112d2cde45087ed05092cd634a862c966701dc0644b3194fe212a597c3490e550b5e16b807705b92cb6333870e948329040194b2b89ee1baa594c0610511218e4448862964f0aec36d4b25905e226443c4b23905a220a590c2c90dcd04e609c8598900f1cd4380477f8efe201a58fc5550e1d2c76257876696371d343804b19895212ac4f64b178e8e1b9a3b5c8930ed527c64f88032962b017c14347d180c21f423c6c2af04d20c0414247698f1a008a3b3c7690ecd2c4e1f484ce962301841434b0f806619cc3d0884510e11c561a7871486830ec422783dc867f0d04012833e8cbf1d3c32f4abb89362aea586c05301290cd619b83349617115422985d496131a04583c1ab0be52c16330870095cb10045724b038be217dc34081ac96032c044ac84f312a92c0627b850912f52bfe34086b495fb25f42fd897e8cc71c04330866315f9197e380865f0cba2bf601583370e092bee57d895d0c32239257dc5ff0c02236257cc68309261ad257bc2cd02a6031a57ac50b0b692bce19982a095e30fe42f84a2b8d0228aa577c2af0db52bb635b82310d592bae12c81d495d30624573c1a503a12b9633f85f095c70f542634ae194ae2252530c66914c1228e33b8a228f031e044518ab895bf155455c8add9492133a56dc889106120b6452882c95b3065c2eb4ad186760ce45684ad7832e2b5632285d688c3117c2304ad385822a3a536c2c114d92b4632e802a959f09cc18e829e959b0b0412f83968f47211c3bac0330eea1e8a565c30b05c52b2636184ba8ef31f9c17187790fed2b1e1d78404958b0ca43834ac381d20bf2560c65900552afe19987048cdf19bc3874abd87aa175255dc6590d6d2a9e32e8aa693af275c3f34ab98aaa1c4a55bc3fb0be12ad652b8848956708e401d4ab18fca200a557c557155b1664230c4610e1d2aae16286e88fcb22643f24aa98ad6138a42fc89910bd2a9e32f802a8f6f21443db4aa58d9e28d2551c3d1097d2a863bc8886953f1f843ddc8910f752a76443888910092a6e098836a95331c4c2348710952f09cc17b479b806603543cd87bd91261ef2548ca910fc52a5626784670e1d2a4e335870e95231e044518712951f097c1cf4a8d853a176a545c3d700551f4625284ba8ef71dec3e84a898d8a1f8c4528876950f15f4220852a87970f2c25f4a858cc600aa537c6d314dd2a0e16786e6950319f43954a7f9132225a53ec6cf09e629ee3ab86e494f3295c3f14a7789da1baa53ac2c50dcd29ce1af89e494e315443894a6f89d215d42714a6d84be0e82535ca5f050929a644186da94cf0c0417047ed8efe1fb2532c4f3147d298e342803a94c31e04451871094bf1f943bbc77714bb221436d4335866a00aa414ca590db51df63be8828904b22644124a5b85921baa52cc88314af22944514a558ee20352529c7690fa60772528c2e10fe71e043f94a4f87f6286a526c3d50855292e28186e4949320c444488a8948f0b14522c7550dcd290e1fd85f694831e74409c88110251db6019879b0eda1f540ee4a1b89d613923ecca1b0fc91dc63e087710fb2077251fc7530dc928f643787d8947709a4185828494730a9451bc331065e00aa51ac4ed09c528ce2ec85d708ae196c0154a318bb2175c22b83d8944b11f45124a2f8d2611f401d4a2d83d618d2515c67f007528a633a8634944f1b343644a25847a00ea511c6cb0e761ca2510c4510a51287e2288700943b0d9c1b2803a943722644424a199186018447e486590ea219250bc285142b05e42ed4a1380a61b22508c6d306ce16243984a0f85ee04c42924a0d81d21492505c477007528262c28a078b0600ea502c6d10d91280e3c0882d099d27ae003818313d5280619689e893ff0cb4195802a93fb09e44fdc27b001d27e63178635042627de228802a93eb08e40bb49f3887600aa4f8c79b0f1f008c3b6878e8ecf1d9c00349ef888618ca4f6c00713d7008c3b388910f1927a632a86530055279e22085830a452796139831d05ed278e31c89e186261bf24efc3fb09bd277621e83b493b7001c019876b11261e6a4ecc79b0065275e3bc889a93ab0ec431649d3832e17624e8c9010c06240a4e3c9c71389273e157890c938f271c0cb89cd921a272e15c88d2939325bc3018970938f0aa414f89c5921a0abc47749c39386269c4d785fb1369270e4e189a30c0626924e1c5fd0c1e26b24e0c0ff0055) (ReplayFast.packedGroup 6 0x1c4a627cc4918de313a067cc4918de033c4c3898518fb237447c8a9118da2502067cc6f019e265446f88fb132631ee5488c6d1285313e4d08c7b11c1033e6378c7d11de12b46378269019e23b44758c4f1072229c630c713069e31b446b4c4f84d212dc2dc85bb0b7a23943668c6d11ae0d3c1808ab91152229c45787e70fea1dfc1718bff019a034445887670a0e1e94374806505520a1a067cc6f189e09a425680cf1072229c3898922819f14bc2998181095a16e42dd85bd019e26fc4d88ab915221b34454894f18e61f9c56d88cd09a20ac40428c6116c1033e0678c8110ba0aac18087e50e02200c3238373049a26e2067c5bd0b76060413484ad157222a445387e715b61fd4268870505fe0a2c5b082e3007e0ac4067876b0f5a0222639c50718e531fe08c83550e1e119c3c987990f5609a4299852f0ed20c1c1458b61007e0ac40324c4f9242313c3f2885d18fe3206636895098ff31b45c84c4f914e248c16f8c6d189d31f64d0899f11c223f463dca9118da251263cc3c3000f001c4074c7784d220e263aca9118da24fa639c2d10dd131c6365872c98bf317c0694c6f8dee1be44ca4c6d8e021c14635c33713d12d8e1aa8b6298d320e44534c678a5a245a632c1410ee61f1a631c8fb0a9e23e2630c30713d92a461a78a9110b9317e3de89d898bb12b42684c5b955e14ec4f84c5998b20ae415788d098b3235c15988f298af22a455086db18ab234c15988ee98a72444628c9170a5a2452627cc4d18392176180885c989b1bdc37a892c98971bdc60e4c499892312c4c4855b12f5312e2a8855512f131264d089870a9e2652623c99d0a622642622c5870b1200ea621c47108f610a2620c30506e530fe46b8613129530f60f58b94987710743584c3980f20cc41504c3791a60af445a4c35876214a2619c9a10a6226520abc12502ad30c6560802b07ae176a617c237047605da616c1ab0bf130ae0f58bd10c5d30a65e8862c984f00e423b8c258c6a081c0f64c2388f611dc1da4c21825e025a60fc47b081130764858c1b97221c4a60cc12b01d5305e23f8695182b00d42c74c138de61bbc49d4c1184ea1b22607c2a1054e09d40ce4c0d91a60adc45a48a5879e110c262862d040e14a432789c09133265c298898a9127246443b88ee911300340ba84450c691ffe44088890ffd224613b86c891131bf418588fd0a6223ea440c6f10de624b243fc263041a21f6100862e90f70c2c379863910ee275c37e48798c5a081c332485582da215243bc181147521d615182a1041e0672437c44308760f6c25f48698a061baa42ec2690556216e0c0828490b30f3c42bc4430769081e31682070c692156101819a908b27541eb84450c591ffe49785311259008e3ff8022800f1ffc003478b8ffe1e2a019c84500651e2642287888f4321bc3d0479390de1e4a3b9c86f0ee51e7e440879e8edf22043b747ef91021fba3e5c8810f951ea644087a88f0f22043c345c39126170a428c89310d120f6449883c902f224c40b47d591261f523e4c8930f911e9e44987a68fbb22443ee47fd91221ff23e9c8910fa51f3e44887ce901722244054839913221e21d6c8990759202644c88388feb22643fa47df914a1f7a3fdc8090ff51ee640487b8906b214441a446b90ea11aa114c875045107fe43a81fe8d8b21fc362481b90fa1b12405c87b0d891f7e43b86c48b87215c2e147dd90aa170a3d0c85b0b851e7e42c85c28f2f21742e1446b903611aa1d6c80b075908a63ef822883ff1f740ff40338f4200ca3c9c79f0065008e3cb80228f231e4401147738f26008a003c773000d1dbe3b780069817180c30588e7032e18244af8c0987aa1762603c6db13391c5637b871497670b4c5d94a818da22a025d6c2d31759301637789e098071bbc3884bb184062ec251ac6cf146930061628ace97430b045d04a4f8daa293a5ffc13f055a0dd25fec017018d2fee220852297f3006c0e98bf783aa2fd60b581b297e716cc2d681530a292fc60a683a097df11fc23886b497db1abc23986b6956b2d7455a8598912f225c36d4beb802e0322572c6d515c92ade36a8ab697d320a45ae4be78c5214a25f2c2850fcf22243f348879112221c36d4be38daa1b225f0c1950bad2a0e3668a8297bf1b2c3954bdd87a617725edc64f0c5a113c2ea4897912e22125ecc12b05ed2f5e256896697ab126c2d94bd380b6028a5e8c6490c9600aa5e7c9e90e052f360f182f48f331e640194bcb8ab21c4a02fc05f06360a1a5e4c0f9050d2f164fe8bc4978f05b417a4bc581c60bda3cac023108a1e525e1c55b095a133a071c0e3001d2f062988968977f16a435b4bbd8d5e115435a4bbb824a0e7a5dcc6cf09f61ba25dbc6ef0df91dae3b58006901b22044064bb580b20a1a5d9c50f0dd920c6444883109a12ec60b6819e975f005c05f4bad802e143c06348979132225c37e4bab8d0e1cc25d4c1eb05e92e9e1f984e4974b1b3c3754ba3879217525d0c197159d2e7e1f984de96571b3c5954b9d823e03f40ab4b9b895a25a25ccc759093a1ad25cbc3d30ba92e5617e82f5020227e2560c65b15812046448881097271c445c8c34f12192e3e3828b8d8a4a148c1098101143e00aa51ac12d026228d25c5c5650e252e26470899b134224bc126834f06e52e1e201846f08fa1ac25c2c6bd14d5)) (q (ReplayFast.packedGroup 6 0x130268ac8a9109a1f1468a89d8998b297c6624d17915221343e087bb0f261f0c2ab8d1588c205042cc4d1384d20c2c11082e10fee1fec3f388a116c221dc37e81791676265a688c7db03b9343e134889b112a1f9c40587f305c60b840b481dd003e05fc06a805d05153426134830b1a1a2a6445488a70fce1fd461f8ca705c6151468487bb0ed13436134830b0f261e643e08d0d0dfa15142a3876914a3329c0fa8a510fc53436134889b112a1f9c3f98d0905c5342e4708269061626741598c07110a220c53f87f514ae1bf417087110c6e2d4e0eb8b5280c7018c14547719a1205ec3b84d0984d230fc143805d01a9341e0678d058a7a245a54ac5631529340e23384ce95bb158c56e866e97732ee44894d01856609a4185888514fe1f943fa86fd198a2d8461f8287089605ec02e87690f761f4c06a81dd05cd33fe159891e819f033c4774cfd8d9a17e267dc6470e0133e64818669120133de2de85bb0ed533d62aa8cce819f033c48b4cf38c9a175a067c0cf124133c625484ab0ed5022e022808a99df05c40f64b6386ae2d8a5c7c2830f19091e36d88850fca329c61f888d109e220c52b86f705060d5c1aa81ba819f2e3c06782470dee248a123c247124533a61808cd898b7143c372488b894a261a3bdc4f907f61392112c3bd097506ee674814118b5004e13486db110a1f94144806100ba329c61f888314ae222c3bd87f50e221c4c2ac855719da0874110822503760ba406a86210f7e1e1c00945c78976171c3ef4797844227c21d2c83909760e943cb42838db6220c52b87130aae156438888850fca30fc3fa882502fe05ec0c082690a76331c58c879513b220e433882210f2e0e941708283097533b666389d899d71fb444786db123d33a666387c4848f234c12382ab18da2432673c2e319cb032c2924247848e234a671c4f7169d334652b8c1c848f31b41238cd1183533862eb894699bf19a44a4424798da091c1ab8cde848f1464457877f114e1fd4454824712192ee61688bb899bf22bc3bf813b121933762878b4e99b713dc21542478fce30fc134834f06020dcc5b0828705c60b84121824702f6017452a4cd980c22ffc558828699af003c4f48cd583c218ba669c6cd0dcd333e25284d082770c0409d8374995f12944054c3f84d20c240318286971f033c16f8b8f0dee23b44df897716ca30fa5c7c0cf199e2e3c4904c818bb217540b58cae98eb1ef43ea81dd05ce010406a4c618ca2176a077c885111e1f943fa877f01dd2e3e5c788ed187f26f43808617183319344d54b8f971e31d2077c269069e0c040774b8f98322e3c15982ab19012e3e60c870118c230fc2a68b8e987f1c4c1a78c6d0e0219343238c3f128d318638282ff0a3222a464487e7110e25345b086630302269a60cc7050e020b7c4748b8d18c222a44438c59066e0cd450f84570a5230642624c61971a15346304ccf819e333c4904c89915e1dfc45387f511521f9c134834f060232222a5c599088e008c420854a999f0b7c6678b6512ed333e6678c7591b631d4668c54d1719322e110879a81df0a1c171837317fe0dd402080ef048601943d4879c971b1c145c6870098eb09a428c8c7512da198c49f834f06020aac6458712990f01046434ccf85be2d96380864d16c9333666482e296cb1c143808213171e2d94083802b143e14a460cc04d18312d9610984c1098a140c22b83db00560ec45b24ccb8cea17c2067c0cf122d33263fd88ae997f19342ed40cf819e32fa663c53f0a761e3a662c2b3194f09a46534cc38a5e1e3a58cc17b02fe2c6265fc915196714b44884c6f895212ac3b34b8985a222d2548c0611161033e0678c6f19322a444cf88e1132e23f45c4861713392e2613488e113420b7c27686cf0dd20aa46368945069e217418087e30fca1fcc52b880305c21c445c481d70cce191c3174a91952223ba25ac4b50edd2a464918c99019e31bc13488d315220acc30b89a9131615446368947069e0c0438988a9115e1f9c3bf8cb3050932ee02c84c0952324646378cc11522184c65f8cbd197533062a88914997f26ec65ec4ed0d9e1b9265dc94d0cbe26d265cc62112b532de1808286996b1e34659c1b706e532c62ec85d5195f08440cd4cad9616127a655c8e9191e26d2654c24d06e5329e1838ca582fe0a12501ca031105328e1db81790bb132860d6800d02d628c264fca490e1d32765a18958993714b44b840cf819e32666488920992f2ae45ff8c958efe22ba649cb4312c532463268700991f09341558372991b0b443764c8b9152229c45787e70fea1dfc644c28705c62ffc1ba80ef00820434643c0d500ca1ea43df4c83914e1c3a63fc47d080531f632b870098f71b342f84a5380ca294c3d2478188de127a067c91918a612dc6248c6f019e1e044c9899f120e26ec4c288eb137e12b4627818118fd1e066248c6f0f0231f44c347818f02234430b89048f0331246378781190631ec4ca4c8586ae0d544f84c8384d212b43ef8883190626f462788ec9907234c13484ad1072229c389834f0fbe220c6278c8198da2532627c2b30db51e066278c4918de32043c08c7b98f6237a640c9bd11da320442e87d915dd1e0664188e918da316446b86db069e1e044414c838d7e12dc0c08a9118da253415986db18ff221444187e5105a295c26784d118fe) (ReplayFast.packedGroup 6 0x92465387e90fc61fac3be81d90d3207fa0ecc66703ae07643178cf10c9a171c4d343a580c20ac437b871306aa0d5c1348b3d198a221441287e5051206040bd8ced0f2a19bc58c83a483771bdc389834f03762e3e4ba8d2d12e50c261848bc8837714fc48f86f70e260d3c1aa8357198a06ea045c8d30aae156437b8b8f0562022c4ba8973189e03bc696c93f0e9e349e30e89708ef3112c3c7408b8562155c2ac854d0a321bdc134828313761494065808b0e2233a44a6874f136a19b44ec8cc7060e1de4653408b850614ec29f82b10b2a155c37b870d1a2a349c663874f060e329c4da87e90fc61fac12488730fe61edc045869e971f244428c891f0aae004e6628cc71a2a004a141c5570ab233b41aa828280270acc62788850fca1bdc5c780129a5705ec1444b1584d20c2458a4ce984d233a2694c24705c10a0e03082b10dee09a459e88850fca0a0c1444ced998a33b2123c1d70c5d06ee627888d109e06ea009c2b30dee091c0094cc585663312693c70d17271bdc5c94d17861a1bf40fa82e09a2b0d5c1aa89d89a270d3c67540cf819e23ba683c06f02110b9617082e504e2035267fc44d093d33ae1828ce5827e0dd2604cbc1122d033e06789168fff262416f899d0c2e265c1f18c090fda22843ff86370c422af44ac4c098616267430b899713120f8c5b081790c4230244ac4c358fea30d21f1c53512d5033e1f180cf178314c448a48879322297c4438d26822714f45e040458226011406a43e387c6248a052c119021e0292632c1151a3530d602082e717a7087c0ee43e387c6245a556c26906161f1444d88950fce1fcc52b828705c61c443898a9901e2010468981170f351f16134830b0dfa112c3e2883f01e603e4171828710831f9c3fb483f8a921dcc41f47a18eee0c2c30b82690dfa221c3fb87a101f220ee52f82868f43112c134830b0a9220ec420883f0f76008c65381f50fc60b9c06a80010006012430587a10fbd0f8e68380cf07c62ab4469479784d2221444187e50fea295c5b082e10e2207ec3cb4aad84d20c2c16f8c1312222ab415482b305622f4c38988a9114e1f9c56d87f505c60b8453f81d701961464134830b05be304c2a186fd0a8207d448f83a90dd2130425f86c70d9a1b3c61a88b500b201ac29285290516003c23b81790b1e05dc01a81b087530ea42304bd38aaa247c23086e90d9e244a556c54314a1232e2a188ca8ff3150c3fc4a518a3209a41858a510a32232e134830b0dfa15043e287f91195294644d88950fce1fcc52b8b61194e0a1c17182e10e221c4c0bd80410442156452a48cb8e2622a445387e70fea2d8417182e10ed205ec68d87d3005a07721d4c7690ee61e443dd87ab1a42019406a828b022605ec26a84d107521dba40ac5570ab209a418587f9113622543f387f314ae0a1c17182e10e22016c64547f98aae1564134830b0dfa15043e2878f0f2a276443587f90e2222a445387e70fea346c17147f984d20c2c110866d05c2190c3fb87e710ed1f161348a508f5b25cc159845d8db609a4185888511061f943fa8a570a860b8c38985410ab2346a1f1c3e311a507ce0af81f303b902263d687c513b2050422e404789aa133c023808888b70d3c1aa835704d20c2c22d86db110a220c4468a7f0fca1fd452b87b70a861bf45b082870a8207ec02d808b0f1e1dcc3b487950e1e27643e087d310d619ac06a864305ce05f40ee445b86161b6c4428883111a29fc3f28a57109e150c37e8b610a8207ec22d43e39a0e0b7c0678c1307c61fe448882b1055222d428386ec88b71e3c22d89d888bb16645c1845d0962022426a47f9819e0b7c6098d0719fe0f8a242c17f0515103e242859887c7004428c83e3081e0c2c13487e700be2d840bd8ca706aa0d5c3fc88950fe6150468847f9861609a43f3805f10ee329c5b0835506ae1bf42a08d1b0ed21e543cc886b0aae1fe417387fb115e1c3c33586428ff31f9c02f85410ed21f4c2f0c17b03b9103e28c840e88c313b428388be88b7155c230854118ca1662207c30b0fce2d840bd8269194e0d3c1aa83570a86150468d87690f1e1f4c3e281410f32155c0ee82e70ff21fec42788af15590f8e28c87f7113622a469387e30fd61edc1f1854106161bf42a1851901161c3c333830b0dfa18dc28c840f08b619bc3358911123a246c5a7862d0d5a140c2e1c43b093d103e1aa83570f2627643e0840e81170d541ab82690aae15542cb879313b21f043d7878f03ea0b9c06a808b17a50f8e28c8d270fc6226c2a0830b0dfa150c45487f7069e0d541ab8d1707c63454387840f8a820c2c37e854306ae09a43c781f50c820b9c06a80490002000c3ef85e10b850f8e1aa835704d20c2c2a6855719ca276201fcc7513b100462a1854119d61f9c40a8adb154209a465387730f560c2c14380590f1e21dc1aa83570db625cc4d389d90aae130426283b707aa2584242803f00b6004469183e3081d00fe4b980651196010c01f84ef09a2260a688cd1b1a2133ae28c8ceb1a4d33963c781f519ca0b9a693c7f70a82150c1aa835704d20c2c5b08ca71a3605ec688c7951a220b9a68fc34f06aa0d5c68f4d2587aa12fa691cb61194e05ec4f64d21896201142684d1f8db622143f28ca70f1e27642ab8d149a3b0f3c25f4d1b84d2329c143877300821f0406a4d19976a))) (q (q (ReplayFast.packedGroup 6 0x33e51d8c6502fd0046077830b0dee09a425b8011019e15442ac8b9103722db42a188cb113622543f387f3050e321c17141b98dee0ac42a185511029033e25b86f7172214c42238712808f12bc2674011802203bc06780470eaa06e448e8b890aaa11842cac6070753050437541b98ab215443aa830b0dee09a41588543123a06e43fc889b112a1f9c3f982871476329c17182e100b605ec06a87c1147a295c388866d03b906e638685430aae15042ca8d15190a1e84124863d0fd221cc34f404781de011c5e040898c7a3212023c011019e1d541b780ef06161bdc64480471152229c45687e715b629fc3fa884f0a861bf42a08c1b0dee0c2c37e863d0a82150c28c84b704d2022446582e30752130402c81b881131bdc18586fd0c7a15042a18269011211842608059050e06e60dc828a81130d541ab878f0111306e13488c90a0e130402c830705161ebe3ca81810d3721ac32140478dee1c4c1aa83570e1e1d5448e866b0cd2050402384610d36226c3f38d150a8615042608059060e1e3a34dc30b0a86306a0a0c6cd1235011e1b786f717121d5448e87130e1e19ac334814115b6199c1aa83570dd6141c46387930f5e17c41f0804682831bdc387866b0e260d541ab830b109a226c2a186fd0d3605042cc4c898a3203bc18586f704d20ac42a18c891152229c3f38a7f0fea28ec65388cb02f615041ab83551a21322600880ef019e1d546444ba589da2e92644c6f70e1e1c4c48e866b19161f9c6444c8b9a2a15043d04c8986aa0d5c37b85430616226c60dc6fd0f32150431e876882770ab467440ef91a6004406780ef02762482603c4fb17492c561688aad8d9a2952529c4a5099d04ee37b82690e961d1c09d8a53155a0d3c18082ab049a0dcc402880310021f9c3fa8a57050e2d8465382e30e261c4454c80f102f6045c2a8866d007d2ab649f852d1285294e4b8852d131d04ee28c8a531152229c45787f50efe04ec528890c94ab143c375477187560fba09dc7e70dee09a44b8894b069e0c04155813b06e62d8417182e1194e090c3b84a538a321bdc134891d0ffe1564486834f06020aac126871106e619b440288030fce1fd4653828716c20b8c170804101e205ec52a47ff8dee306a3d6c4f713bd1216366886881df121407789208f430ac458a8ca70f1d03be25b8011019e1d2c3a380ef0f4222a445388af0fce1dfc3d687ff14a30d3c443c301191d1ffe3a5890c8f5b1fd437b826912960d3c18082ab06ea0dcc1438b6105c60b84653813d0486010452947a18dee1e841a78cc10e251e8606780110e961bdc16f89430aa230723cbc34f0e2503be06780110e9603bc457877f16322432077c2b10e8e1d2c5c886f704d21c4c3888a990aa215644a1898f06022c64077866d100a1e4c3f387c1162a0a1c02d80d4890b24843cb8519002212dc37b80cf0e9612142238710890b033c008874b0a3212dc37b8667090a1e84223c44712191e863898ab90a9a11842918525098212fc22783b1050601d40358cd71381121606780110e96243428c84b70dee111c077871301961534292430784d20c1c2424797819e0044490874b172111762818d2488b72dac141852483ff07fc29140118022247a009c6450ba9004600986f70022238415987ff0a32116c4b58c071a160d5c1aa8d0088b712dc15986f70a322ab41ab87a08023315441480130022116c29888de88b71bdc28c845b0e262a642ac86db0dee150c185888514fe1bf42a087968023004c29e86f708ba004429887ac80231bdc089853d0021117600986f719121544528888708b929462a184b70dee00445284c89896e1bdc38980110a62221a62bc8550c652ffe42a85d68027004c62b891e94a705ec5294b8f8cae175a58cc34f0f8f0c045ff45c7860232d2223c6f705563222009c917123e248400988d283ff04ac29440138c3a033c00981fe828305043c987c68613111c2cc42e9866a0762141c0ff009a01ea0ffc6f703fe1c4a009c013123d03be134830117fe0b8c3fa88028027248418482b50db622143f287f50aaa15442a680130dee09a406780ef11be23742e3852509d6032c46c82e905c60c0414142e9869e0a0e46b874f0c36239a077c309056a1b6c44285570ab2154400984b70dee033c66282830e220ba407789430e9e18744c742e98fea153437b82690a4a032c17482e305fe1c1c110854d0a4614942ab855913b21f540ee844313d205743d3c0df001d0a0e14180ce8bc324343a7891c8b8f1304292805901fe0a1c17f83a593d21c1a184c01312421544067891511a60acc62788850fca06ec3fa8cc50a9a149406585570ab212dc37b826905061c44174822113b21e9c3ea81dd000205ec0328288850718740ffc91d0e9e2e420ddc269061105fe2f082e68027004c48b408b84d20a1c17182e100ba045c6454013819e022c009817f11be14b446d417f8dee1c4c1a7870f02fe0ac40dd897512e625a449f8b3d0e9e331444289710fca19ac58a8cc31a2906ee29689910a7e14ec1d2417f8dee1c4c1a78b8f0dee1c4c296853f0a7626441598c4f1542347a009c5510aae237c4b489910506004a045c0cf0116234c37b8713069e06ec0bf8b8e83b31934383417f85621bdc389834f06aa0d5c38782690a7e14ec03083a5137625343a789b50cd62764663830702fe) (ReplayFast.packedGroup 6 0xc60bf830b0dee09a4018817b02fe0f9440087e319da0c1a1f2c5351a190c1e0bf85470dee21ec2a2830b0dfa18dc29a826908c228ec0bc8d350aca058c67040318dee00bc018855f1a1109260bc8b3a82ff0c2c37b82690b2605fc124817b913622543f387f314ae28ec65382e105c62a140bd876c84931bdc3fd87c482ff1bdc2af8a9915c21f12067c91d0112164c38680cf0a1a13fc284817f056222f40688d13113a21cc124417f875603444eb8ca71a2103462b1861f1601033e044891d019e05fc1aa86f7060e226c44a87f30fce329c61f853501a10c1e2a68d130a6a158c5c887570f461d5c2d8814b122a244c3678aa9161a1b22067c089019e05fe15888b50a9a05fa067c089123a0c2c134887b1222033c44d87e71a31058e45a87571771033e1a789110e1a0d542a6830b0dee09a42c986fd191e18ec06780ed037603e407b80f30fd21f8c3f588650fe61edc17383070ac634543ea81dd02ba05a40b187df0996133426084bf0bce028c0a088b500d60f944a383cf001d0f963ab8c72860f244c5b58aa5009601ec0bfcd1f1721033e41f855f1909022618586f704d2033c28684ff09e614240bf80890e2622a445387e715b629fc3fa86fd191e0b84171863b01e61dcc3e08307056222f445f853516c50c1e134830b01e61e543ed879114760a1c0bd804103ba00b468d876f0a6a14744b383e512a5022604482b1117a22fc41888ba811309a41858089113622543f38a571222118418388be81130eac29a8088881b1ee441b43ab8c3e254a0bfc30b04d223244b8898112be118403084a50fc61fac416877d099e103425d40cf86161bdc134891d19e2033c38988a9114e29fc3fa86fd191e0b8417186370c7618e40bf83aa88d7035400186070fb910be3f3817b02d20a2c25c880a87571f9c134830b050e010451d817b02f203cc37b87950fb607740168d1b1a46147440585bf0282175c3728757128d033e48e80cf02ff0aa42ca40cf86aa0d5c18586f704d2033c44d88950fce1fcc52b8a3b050e329c387817b0cd627643ea81dd05ce03c40bf878e819f1bdc18586fd0c76323c1aa82690d3232143c887950cd61f6c38788a9114e22ac3f387f514760a1c067817b186a1dbc259842f10160eac34e846a81130c2c37b86fd191e1a6431d83551a22022433580cf19921c3a34cc6f703761f8c52b86990e1d076e3c984a506161bdc13486fd191e151c2a286390ee61e443c787c113b22a1445488a715b6202c3fa82e105c6076c06a80450006134c1f4879e93af275c68947fb8ac2157c18586f704d2323c28d85370a720b8c3c787fb13b222bc5424d3586161bdc1348d091a3633345424d0d86161bdc13487f314ae0b8c5428a99022e34325b1c045199d20c625283071152229c56d8a7f099e0f9c68943078112129437b870f0cd60c1c689805d11362d8c418469b8f2a1a6a680c35506ae1bdc62785351a0134ce48e861d123d344e37b8c8f1a210c1e1838d118a8e15146424b118a6e14e464240d18a8a033a066c0d1019a019201fc03f11a5171e1568b1081df129446d403f8b8e1bdc13487f91a26344401f89b7129e0d3c18082ab01dd00fe2a6826905be1d2448e8d330a1a13fc27985091a6a00fc4a08967117e0c041558ced1562118269ac7010e0a2e04109833d0202041429385b308da1282676c34f19d934ce3a482df0a9a34ca01fc6f704d215942b1855b12860d3c18082ab19da201440188010fce1fd452b8b61050e329c1718a8502f603c401f4d338b621c0438281051a63084c19e4d1f8eae1e8e0a985b0844b129403082248acf1e8c2b34d139a26347a697c3b308ea100a68fcd1f123934b62d885b708e2128268fc90d19e30aac6784d138b8e1fe4688c9210eae31b22e3c6f70b8e23ac47488e71a22235c62c834f10521c44333860f18ea238a688c5c711d61fe4687c75118d9335e2bb8573007532ae02c84ba81df03bc6764a858dee0d5433687108cc3198454245c79956171c66b4cab995631b44904d0b804620823b6c1170ed933c637b834f19da32543894cc58c42257a655c7f9198a1d742e3c5c7172233c43f28803195533c62e38b910dee342c3338cf09a171c44457877f195718746554cf18c3a253442e8c75134d03be402880310021f9c3fa8a57194e2d8417180ef05c133b61808ca899d321744c545c7936a252c1a78c4f136a0acc442888f0fca1dfc2e34ce589fa34924efc4f113bd32ae4a683011955171e4da85c71295335e4dd861d136d33163a889209987063c01542b7856e344a65acc8f0a8615043b44c8f861a322e31e86fc991307ec37e4c87856e04fc1bc4c758c9a2ffe5ff862e98cb0ec422783da983714945c4c28309891fe63fc88ee96db0d3c67243e587ca133a3c3c7870f2128f61f2804691970f5440a481d80b2131240ac4eb097d1fe600889228f4305a40ee44898fce0a1a008c011122d09261ab83550f3220742a28547190a18f4124861f09121a7a067c7950fb60c2c13480ce81130c2c37b87e30fda295c450870f0dfa19ac2a28547011103be54c871102f6045c110876c8023234c077801103711e4e44a8a570e22018e13488950fe60b8411082e311361f9c019879313b21f6c3e08d0f095633c406a817b00c511861588b10888f275c14341b98a7a24420bfc53718e9)) (q (ReplayFast.packedGroup 6 0x1b2270fc00900f534de3798d369c3b1bcc18584469c370f3c2624e1986161bf270bc1971c2b0b0414f4e1382e61b22708c16b0359383e36686ea9c1b05b40ce4e0b8a0a1302704c1eb0c5d381e163850500ee2faa702c1f903fa0dea701c6470e0d38060ea81d302d6067a6ffc3b3080937f63a38cfa9bf7013c3644a158c6e28526fcc4ad0ab62c4a29bc5390a6e1e3a6fbc00901d537d63898119823213421d1c245074537ce18a863d112d37c6030828c9bdf021c2b284d09a0711a46814a95905a295c54a4ded83220a926f5c6f3060a1bf26f4c4430a45379e0f6863495931f0c0a140cf856a033c0308ac89bcb07e41b94b1b8c8e2c6a6f1c0e905f5378618582869bbf0c4c1434d0b9a16122a40fc81f0915377617f828c9bb703a42944dd9895a31a46b24d2b84d634aa6ebc82d14ae0f9c33586bb0e1d375606380c9009602626e9c077098137460d381ce9b9f10a4591842a9b9b0c144854dcb84be1aba6bbc6d11aed3726457877f06e5371e005807c9b8b07ac3194dbd85460a7c0838dbc9b8709cc14f8dc1864a0c9c0154dbf84ea0a8c14f85d70bb2041c22b8dbd842600aa6ddc5d70bb2191443289ad04ea09dc30d800f079225721f7c5550e1e133c23383ee93eb189410889f5172936e60f482f5047a18ba6dbc131007536d6073803a9b670b2416580189b63172c3214daf803210926d6c58101ca149225ac4ed097d12ce25984b498bf147c08a80f318bd36ae3828701065a2a9a6d4c9e906761c126d3c4c50ba60a926d2c49d09fa16b23fec1a90be50d66185831906b21ff43b44da387ea17da6d0c3630e59367e5a88a4f025e02526cec61d13a6234a2cbc74f04be1ada2a9c5970aa5366e13a8d9984ee003a6cbc7111532043c10e89d89b2b09dc3638275001e09cc6128d93876617c26c8c49d0eb216da6c7c5cb149933c667885248747092c4f840478746011a6c6c45707b5362e37a855b0e1d3626282807a9b0f14140604d858e9631b26c1c44f08890bae10282ea9b03080c0f64d7f82060e72418c6d10bf10efe39b870087770efc1dd883088cb19d42fa411189a6119426840a3810e134408880a29afb05f413582889af714245a74d798d16348a6bbc6870e5535d635185b29ae714243724d7187d235be256854f099d35b62b1866e9ad712b42ad84d09ad304fc0514d6786a627c26b2c6f50ab61c4a6b1c4ad0a9e13426b0c73f0dcd357e2918d5d88fe18b26adc68d0b061cc2087c10f02221c4a6acc22f04c9088e37986fc8437088c10d83729aaf1d4c5a74ca5861e32920fbc30f050a07dc1b94d5589de130a6a9c30f050d35463e581849a9f07a431a4d4d847a0daa6a5c1e906ca0bf254ec31306e5154e36d8a9d06e90f9e2b183e7099d103e2a9840e9a931d543764447888e1bf2645c3191915173640d86c50efa1fb425d85cd051132d63798cb49a8f1f7c4414d45863a0bd26a1c6f706ae2f2a6a0c2b5019d34fe39b87289a7b03dc1ba4d3b8cd6155c38742eb85d607b2044c563011134e62b7872c9a6f0c2c44b418383060c3c1424d358dea3072691c1e90c5d2d1e37b8b469a3f19d455b4d1b82a60e7a689c13102560be2688c25f03a92aae3ab8aaa8b7b16ec2de87669a1b0b4c3744d09961a00dc2024d018c8e18b24f6c3bf077627b2678c4770a51312e2aa8c4a99db13a42604ce18ca2193c0154cc980ee0a82653c2ff054931ce1f583ed13b5313e19c833b005530d65b2870517731c04195832d16c7115c0154b4181c214a259dc49d08512c8e1d78408960312742db4acf85ee081417e4a4d8d820a124ebc4c1050621bc29443898e021c1410989d7005611542d685b7071227ae092815493af041c2604865832e20de328864f053e0a8c083802a906305f44f547fb8632190437e47e98b7a09ac41c47dd85862b3a3eac12701291e7e02d826d050d1a6600b842683b70f4440a417b82f6076c48f463b8c42243a0edcd0103b505ee0ed87f902f61e7c31d84fd0d311e7e3cf8911123e140427e862111751e7e3cf891e8f8b19d42f9479f85620c2c37b8c4f110a29fc3f286fd0f27092451d476d82f2175a0bdcb9102f6246434ec617123d1a6634c89610c32269a34cc617197118ee4b985958c2e25b20bdc0d10ff224440bd890f0c42247a0bdc49d0eb205ec00c81530b6d1336272847b158d132e12b803a885f05e456a41db81a21fe40ed842f124111ae5538700885f2e443a98c6c87cb0f5c2ea43ab8ab625f21d4c49b0b6d076e1a780d103b626ec32f894c860f012c03d41db81a21fe41a7861712421d34380865f0cae251a0bdc49d1499058e3a6870481a300c446940cf80c22cf43ec8286811319ac1f38b4080c705840c2403f894a134459186da806300fc3fc85931a66022448e80cf0062143427f84f30a120c2c37b8063056222f445f88bb01a215942ad81da80c70eac185826907ca14d42a285470fc6118445f85651a6900c63098031055205ec18586f704d2058c44a87f314ae0b8c3888a99022e146c031416380620aac15482b102f60c2c37b8269191e1fec2a285470ee61e3c3b487c102c615942b184a513b22a1445488a710161fd417082e3085e11aa0b1c163121905ee37b8593060e229c0bd8710860f0c2c37b826914fe1fd437e8c8f0ff60b8c31d817f81e620fa0bdc6690751) (q (ReplayFast.packedGroup 6 0x242a7d7c891001d3eb6185830511e53eae02b800e9f5328dc1504efb847a3bea7d3c03906d93e961e4800e9f4737041524fa1941a003a7cfcde9001d3e7601d84771bb53e6e27384df09f61f527ccc44f07620f6249bc937137a03444824f97927226fc06889069f2b24ac06888f89f2709a418082e29f2300e41b44f8f9c9623c27c6c071001d3e2e7b784c0856f0adc3cb4f89875e100a7c3c2c70541273e4e7891e9f0b14f44974f6f809a3dba7c1c0510faa3dbc0644343804e00a41a14f81928e0c4c47f4f7f8626225a7bec4d708053dee0a8802a856f325415b41e583ca05da7bcc36700753dde60986f712713d5e38987111eaa19a47ab4f75847a08d43174f739bd625427b8c1310252149a7b7c0ff01d52b2e1348aca9edb2664499894912021f1c4634f6b926a252c481899b027623227b4c4a512253d9e4b884a513013d9619a87069ec724ac25289289e8f3d1c4b64f61858633227afcf4f137d3d764d889990a7a25ba7adc2c9053d3d664df89850aaa267a7a5cf4b12f93d5e4cc855512fd3d564dc89810aaa266a7a9cc9516213d464d683e912bd3d3e4d0853d12ed3d36383870106461d8a7a5c555132d3d2636b86c89e8f14f44cb4f45853e0a94163807c9e8727847a0c93f1e7f14f44a24f3d88a60f6279dc6d509c93ce62c0803a9e6f00ac21d8c289e6b09cc317864917a239d66e08e749e6704b409382fc9e63049c02880989e5f26c429a898c9e5b009c01483449cdb1d647364f2b84f60bf2794c19705820a9a1d4c75907513c9e12f81d29e4b366c152483b898a016441d4f23878a109422683b493e700ac51b89f29e43062472c4af5893a2bd278fcd9b0d913c760c58a309e3710041ff803b1b5a3c66608800e9e2f064c1534f1589de374a789c2b91951355603b8d549e230d042124f0f988a2d42786c7350cd53c2e470861d13353c262ce84be9a7f15e469f4f0784a6072a782c13b118d3ac63488eb09e0714d44a74f0187fe003a77fc31306e93bf625085b69df708bc3594ef98d163bde344803a9deb1ad4356820d04c13bce3e587909de3110c7484eef880200ea776c61d11c93bae00c84289dd3074c0e8820904c93b9e34687309dcb00ac1eb84be9dc7009c08184a10b5d3b866c684c49dbf08241314edd88de100a76dc50109813b66348869300753a1e2b88e869daf19ec76ac2550d613b4e0b9816f039d3b462528b2496c708b41314a9d86c61caa4f9c07305411de65b584b5020e2d8a0fcc5250a4603844f940f786261bbc402889b11522a741ba8c0503f2365c07b87789d9f18d41038cee96e71d545b94ecd8d9e13b426f4bcd86562f32765c8b5057624324f5c5b713d616b2643c50316bd31fe0c585d8962309346434ad183120a7a335c70515a21c022afc5f318fe17da29bc6f9110a220c53f8a570a6e2c44335855f0e1d2c466478b108a6f220c52b8a85110a29fc64786f90e262a642b0853713b13b2623f857b1d8f1a3c01d4ec583ce00ea5b4c1310af22da2636c73918d93b0e0f582fc863f0c8418f802a9d8327fc3834ebf8e0a1c0419686609d7b07ac0074ebb8e6a36aa16bc29f05ae0a926f2c71115322c3a0fec1fd1bc90bc61788e8e9d7319e433d803a9d6f01ac7054eb59352185c4754d47894a351c36d4eb38cfe3ac61fc85f49d5f083c0cf4ead855a1e7a755c585007532963b5878f04d63292754c457098920de0cb883715b13a9e4148d649d4b084c10882a69d4701cc1618c0e9aeb27a431746a18d4235d26ddc1971b753a8623c85229d3f012c04a4bd982622f6274ec6c71d3717dc2f88e99847606b274bc00b00120f74014819e9d2b130426284fd07b53a4e74989bf0de22652749c6ef0dea264a748c6330c5a08dc0f647238e4618b2747c23503d936a66d487009d1b08440154e8b859e3522744c47507661112743c43b0056036c2924e858d9a17ca741c18b185d3a0613c800e9cff1a4c3984e7d8b6216cc27884a09c93049c7244e7b8b621a9c2d74e798152040c0aa4e77826239c273ac0e105f539ce00b8dd49ce304a42924e6f8eb2372a736c1530b6939ae34187289cd30d8c5b440938126003a733c1c9003139961698bea9cc711b467f4e61811a003a72fc14b007539762fd89028403080413045a38b4605445e886b29cb72d1c5708dea9cb3069c0e84e5789e6137a72ac47b1565394e10782f49ca323c4727cdeb15c21e5a726c49d0a1216b2725c93103022352449c89311a5392602880ea9c8f17fc2fd895e8227044c4b5853513113916236844d094535a603082ad1ad1390e0ac815b0206005c0624e41820e0d1a71fc5871c7b1a343944e3b8d1e1caa71cc4091c6f109c214845307b938d609d88cc9c6708bc0e94e31802e0752717c01703a538b611d803a86b30c4c1ac417b84fe05ea018c1b50061312e1b78c4a81a31c2c068401184fe00421acc31b06b105ee0da817a80631c2c01840d184fe034268bc6f31a2d004638580108f2f1bdc3cb4ca585563292715c65907c9323e3798c8e984f11fc6134e198de63862714c6810ff91dee36a877a90631a1c4184dff8d96248a3d0c1f50f4133be1198cee85d711d46ff417582ea0baa6c0c16d1b011f5602887d495e32bc401d4e2787aa13125bfc00903222dfa712c2790d91388e36986c88513016c1444e21852a) (ReplayFast.packedGroup 6 0x3c1a898ca571f7944be081810505412e7e3638b9f1b3544b62fd898099ff010c03246b38d6633fc318512b8a0a374a894c151220137163248dc4a1e306740b690f0a24f0fac1d6512597a2440a891c27905f5448687782f6a23f08d417b45a384ae19ec2d1511d8582064c0e5511b9042003a88cc0cb1f25445e18082af06e54456497826911f9359e4108d67001e2f442218b40a22723c43cb88f2a2230c7c86d510f84be0b043ac8a37073143a632590e8a21b19041868bb6a21703fc884cc650989441e0a7802aa20b1fec3b45103a15e440a778c00d1de1440e01d867b1fe944063ac8a6ca1ff3d1c4d44f699ed2244287ece5f0b6543ee1668153074143e62218206a1ef1d640a58a6c9b8b10ec6e250f1a1e239d287ac443215e348c85250f381c214aa878c43b0c6539d61398e75005543a6192825b03c6064c10a4d67904243a261ec0e904f6283454382fd0b0207a401d482184f230f2245c0f706a2359a09cc0230f1e20844ec848b027143be1ad90b2a1db185c46a50eb82061302874d09f0c59439e324843b21cb12641e8845880d701ac0074e0393fe380a871cc4f0e0d19be3378c850e2543866e0827321b70bdc17a80e11a79156668289208aaf155c2ac90db13b134f60f1802a862f223c3bf83171a79437e21d8458a1bb13f425f50db8a861e3a706c2031c19359e2a38d66a1b3151c3c750d78eb22bd60a98af4823f047c0aac0fd02a9435624e84f10b590aee1f9800e85730ae415d88b08fb31f643c650d380e21312868c1d9041e19340c88c4f08763a42789c91d11a63c4c48650cf8a8e43362a2876890cb065c43285daa19701cc1534a158fca29fc70c8a151475432603c84c496a71e9c29247f78fee22a41708b530e21431e185826905c143164e085249d03378c74050c386b600ea860c62905f53f467e88fbca17f19a448d50bd94fe27827cecf9d141942ee3428257047d39ae2c18e6a9bc709ec6f150b99b820bda85bcdc503d605dc220862f04761a5217cc85505f2066a85ac0e1064e2a5a4f9c2c313e5348e33d8d229cdb13d473650b386ba00ea858c0e70a49394e729819aa15f110433c862ca15b0d6c84b50ab897e131403b8516a1532a544f850a7841e0d1a17cc20f05f1429601d80e70a55428e36784e697232e44491506b9b8209cc83550a18d9e395a84fc443001d427633b89d4a0270694809509b863e0be279cc57d1e7142662b69088a12f095c1ce509591ee060446d500b8da2402a811c4a51625357e0ff8d5f2045424e365873b16f10bce1798632975309e45d4509193fa0bda176c2ed0a513b0e13c8ec2a11f161413d80e91a963e72846c0e705f9422e13d86c8a11315c401d49fb93f61b222fcc47b08fe17e2843c27903ca06ac01d4bf38eb22fca836d06d12e142168188912a107039c2b8852683cb079401d4f378cee3cda840c62d20421a52176c2ed0c65305601c8c14a0ff3fc4260507d8bf624c283dc77f20f324744698887121941de48580d112452cd68108d5f166941d62868aaaa0e741a43644ec79d8e1caa838c16f0d9141be8128984a0db26dc29e899aa0d70a9414f82cb00f941a629481ff16a934e6365873d1a71419e7d6903711e141965c9890aa0c71bdc3cb8cdf0e1d4186493834f1279417e2808dd2a0bb15ac291505b926a0344481505980a2003a82bc7f9125d4076499834f1291222e44589769f7b40743874b1f963e2d1c49c8fbd125d4156345803aa0a7042401550519216413e06888eea09b01d4260504b8056412603a8eda9abf11046af4d5d88823572823c92f0aaa24aa66fccdf1295411610583449f0b3ed43fc8f851f2d410e220856d0a4540ee81d8938a08324fc81fcf3f129d40f6170811501a92f4e1738bd305c53fee3798ffaa07724bc29e8928a073404401550378626249281ac6770e5d40ce4f3902ca0571cb4815872a994b32944ec5031921e2c4c48d4d7f820e35fa80ccff50f4e4062817c30b11ee14f447e502d9d8e1cc2815c68f141140a649090279a0a2442812c97b0a7a259a811d021007521d616e8874a00340044b650218c5a08dc319501f856a22d280ec91b0cd2247280cd0190055406e0d28176a033404401d50179fea003a80ac98512ea241c3e888cc9fd33fa44dd5013830e05da808c68f03be18ba807c0e5001d403631c8e1897571b445d5500b8d2606a42fc500983260a7a803c919200b17ec48e50038bf6252a800c9710bf625ba7ffc20505493ff60a58d909ff70c2c1734ff989ca3fde025800e9feb3b143174fef81b603947f74b1f92a225044a28f77163d3fce7f2802a9fdf3fbc0154ff18a463f842944fef99aa003a7f6c4c11fd7013c0074fe9933a14f44b94fe79f1a13027f2c06f001d3f8e5b788ee9fc304ac7b74b2d94ae2cb27efc9cf11dd3f76498834f128d3f6e63285229fb324e41a7894e8f8f24e44cf894f120e1f1c4664fd7858a0a827eac235045e08527e9c6d509bd281e1b28a069fa31bbc4904fcf8daa3f364fe86c89f971f542704fc985f63f1e074800e9f8b19dc3174fa384e63e8a7e1cf7503c618bc31984410d293f066e2800e9f7f04b401d4f959f2a261a7decb5d12553eee29584410075198e3a586629f7323b44848461119d3e9e01b8fa69f6f28dc7944fb5925225dc06888f69f671ce43314fb18ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x356427984e3200a395c8ce86c900a609f40b785d9082239226accea12306356416282cf1f621b3c39f8e3f0dc935668c18ea10d9e356485186e323a5428e8d48ea09c7f1b3c5a28c711c7e1a3c8da4d599d4240143678d591bd21b2451890a32419356675086cf200a13dc37284e309be0fcc90787610a461b24029800f02de05cc2ec85d7082a18dc32886250e620d246ac81cf124223bc83dc90b20f6088a907cea10d9e13dc26f83f3200a138c32286c90bae014c906c16f001d482e1c781d4a35746ac306860511cd46ae4af860711b1469e6df819703aa074412981b2a307460c8d58ea0a3073a843679005165637a43648a3102de09f4851c05500a62a1c20290a29d4340148c18ea1058a40a43ab8c8d14ea1bb43638509234e28dc2918f9923ff11442ea51a7854201f42924b1d89622c726dfc1911b7d3dee2ec83c91b3535863658d609d43460c80290291dd63a8448587571246413c16786ed0a12469c6f49043146212840ca8f7b0b653a863ab8ea09dd7323432291fb215e1754284849d164647fc7754e658a1e39928ffc7551d16097c20e86b6a307460c49051fba3fe481a8e8c50d2409460e8029029230647448fd920992362474901c60711a547ee16491fb106e14243638a5aa3a3479c9004ca380c2209c3f387d119460a328c1d2032306242c486891b1f5a3f8c6098923069e24743348b47114e1fd46735183a052460c80241558b66055429351838e7a1b2c37285091a721ca411e8369230617542eb8f9923a1480e81492032009481e32285d50bae3e6462b5203a3ce480a902c2d30dd912261a78488a40719148ff91a70baa175c1ec885513dd331e1808269094a04fc156813b0b8e0d341a587e30fd61f94416884f10062e0c1bd89d90496331a900c6450baa175c7cc819903223a428ffc6450baa175c7cc819503163a428fecf990ba947ee0cb8de9146147e67cc91f7a04247428eec53d23b9445660991f323ea14f488a91dd9f5a251447e91dd134147d629e88c2a3e725ac4b3893f12ee23dc45e834f192b2c6464a8ab8a3e33e4439851ef8212048c0ad51ed82de175a8f3c50923c946a636791e7205132363ab850d19193a863658d390e520d8475091a8a00b401448c51a5a34a24ca802d0051235122618282690911478e365873d0dc940168f19004a3d70d0421183b308ea10228f4d17904452bee57d8918a3cf13cc37251e39236246481491e323be47963a9849d0b59478e814850923bd478630c88dc977f097c0e981d502d63abc0cf83a104222efa2d4c25f03a607540b581b3047608e435a85a9073d477e2ff890ea3bb0d3c244417f9a2e05fc171489391361f9c44951b589ee00ec094812d236a14aa657ccaf115144ce4cb913313313d664df89851eb2452a244c2ad00c2122407b51db894a1e5c8eccc77114d475e29e892080fb013407f807ca3ab0b4c37551d3973e46628e8cd810c6538d64df894f1fb238d28e7c92b12ce25ec4a0813b117d47361b481290e662d6c38086250a4d3dae7b58970a3971ccc6d451c98e923242582c705160a313a8e3c947126223fc4d5896d132e23141a7813aa38b23fc06889aaa1bf437c871466b8e8e19aa83dd07b1141470e15888b4a383416c4dc51bf847206ca8dec9b70cd226fa8ddc9a50cd226aa8dcc5b9123146de49c8975137e267c466894f120e3f6409d51b585d6428a8d9c5fb123146c60cc8c60a35f13fc25f51ad88da113425051ab8d9e3c625bfc27516fd2e7e5cf86c8a353368401d51a78876148a8d2d07d1269468e0b5800e95bf0fa456f40ef81de23728d0c7f92075465e8cb8f9b8d9e3e6c292519f801602528cec6cf233713cc8ccc4df232f0bac29151958fa607ca8c9c93f11e62ca445c4a8d951a1c1a8c8c28511dd463e0ec8525041e0404015518d8e6e2e328c5c8ff0b7224027c8c0371f2136863a28da0a31319448c35019a032149278ccde90d92149402a8f18a30f3a1c2915185840627ba8c1cce10c4a036c2934865858221928c0c441040d45fe2dc87dea2fb110443c517b824604b40634e498a4a16bc724814f0fa945e631c891ca2ef0b040c482a69f530b047d4515384b20e5a403c03b0cee454a391c657100d170e33b86450e46170c35651758cee191484750c78de6431a8b9c525098a04a47b7508f9eea18bc6c085da9acf28243428365211e359a89ac441226945c63238806a2df2f44857516d860a1bcc53f87f51bd60b8431b8246a2d70d243975169856621da8b3c95b134625b4811897ca2cb0c0415782691075458e0a885b2a2c30b341cf515f86ca446a8aed15b044624828add0ed1261088e7d682229e6f3cdc292515984aa00ea54fc0d5153e093a79bcf6f0989170e2e18583093d1c8e0138f368b8719dc394872f0e4642bc2e14d5f8886357a79bc0291e6d455e36382a0a1770d8485d51558d8e01cc7c3515386c61614397515180d2003a178c72105e214aa8a7c0751c1545367f884c494032804382514b894a320a3c5c78b101d452621d8b34a28f1d8c380514591e20ad445b514383c6378a8a0c23302e206ca641c6f7190631de37b8c76a27f023c007513d8a0a12fa89dc949055e24023fbc6f7069e0c0413487f697cf03845f38e74a273142c1638073029e2faa89bc193005544d610381f8a26717ec4cd4f07834a) (ReplayFast.packedGroup 6 0x1e5c45488a70fce202c53f87f5095612a425c8d1705c20a2c3c8815f0edd1d9e4a885c7119d18f6252826904fe1d9c379881b0fbe20e441a8895114e408c111803b0c6e18f45768b2f12452bb63a9849d15d918f649e879712c915a64a385c7118905fe134893f12ee25d418086f7069e393c3cb844b114e29fc3fa817e800f41842b4891b0c7a361481d906f0d721afc62d863d0b722eec13f87f9122217042df854d000e2cc45f78f4f0a7a32744cd4bef8d7e1ae44df8c93136d001e0039027133d001e13f853d137e26dc8de88cd16861c3c454882715b614ec80a8cf5078602140034bbb84fe1fe4439c755059e097c5f7858f02622eea31ec90b18b630542dc863d182e21cc812897d130a31f63268cf315bf3604317487398b609fc31e87f90d721afc63e85b910e62b7c5988e4913563c144d24adf84fe401466f91c690e709fc3fc86b90d7e31f42a6887316622e4456f899b193a268256fc6bf0d7214f44df8adf12c521ce360827f10e647748fa463d98b616e435f86b91bfa09fc63e87f90c7a2cc48fd90fe8c7b09fc88a863c98fb24a449f896712d625dc3fc91f3069e2cc456f895298b716142c190290e661b2c01d91b916fb19343478f750e552d7e35a8b7d0d5d15a648d90610ad22d7c8128d8513092d7e485891116be211c2a68d85094a316c29e899b1906268262dd1bd1eb12d7e2c285830e7e1b2c01d8afd86c238ea44ec2d10a1e3522423c65f205115a648590610ad22444813854d04fe211c3b387f9113a2cc45af89811c922bf25afc4a5165e26e42fd8e4913552cc628780171886163c097812517592cbe8ec9062913b09fc8028f6b0cd232ba423c569204e227436589210e66316c42391aa913b418481385850b0615a448888730e661b2c13f889d1c7e00ec1a48e3a913b243444e891c94c30ab445a489d916a331c48b4873933e253c4c289b7198e2332423c2d30dcd15a62b4890a908719147ba4569a0c22444813854d0ad237f43b3c94f130a476c4df463d9c6a267a2b4d0270ad2178c4904569a0c2409c488863d0ad2409c39d8cfb135217fc4b1463d8e7616142c186cb19f618f234fc7e3105a408a31ec269133e253c466803b060233643428b2e8bc71d1c63e45698a1e2d7a22fc45509450e4e2cc8b311bd50d2e1c986b6823709640ca8b9e82230f4c01540458b8216fc2dc86f3094a044431e824b191e226c44e889515b621cc3f985e309a6133c08d80450cd2396a08dc46908be1a7a022c11b0ad2210c42387bd0eea01141a58f9282231bcc18082690a8a1f2c08887e3069e2982088c6f3060209a425287cb0ee61da43f187e70f821f4c3b387f3105a226c5e980451a42044485147cb8ed21e443b387cb00ba0a1c14582ab0309423e32287410cee1cbc356862d211e12747cc50a386021bcc37e844b04d2428c08b834d1f25428e2b48843108e1e3c3ba834b1a2d4186058891e990719a46414dd98dea37621c4c74907113a8e1988ea293eb09e44fa4cfd8d0e1b2c39e87290ade15e43958131156633f401d82350c6a3dd42288e88811711a40454f1b8daa3c6a5dfc759177d2f9e5f3802a963f1c2c58f4cd9855a33627fdc02503f1375e2b18dd682f71c2c0bd438989fe0e2256ec3ed15b93e0e0938f829c9b1d547264ea3804a3a8a4fac1eb13e900c613f80308b4716942d141e584f2079278ec00d1e3929c637a8a709d3b003474e4e1d84d23872625c2df18953df6347915e9b4315ec6d04f7784b244727abc2691ff52b2e3798aca940f04c4503477984261de24efc6d513bd39fe3688e7e94871b545214d2b856634aa750c47b1ef938c63858f769b070ec46c14b9f859a38c240fc04117a502c65cf8ea11eae02c48da881f232e1b3c27b86eb0a4636cc7228341085522ee8308959127a23d409d88ba81633a845cf8f57103e02c48cb4cdb92b224f447a8b19117502c63678f5709ee138c37585231c8a428c1a08cdb0162452e3ea8524a1471b3c32685d70d92014c0b7827c9eaf1d245c64ddd8c0a243a40fcea1173e36148d4881f1eae39246ee4f57926a26b437b91829e0b2bf43348e4712da3d2c4ad88ff094a2d0c49886b91905392632685d519f347e42eb481f9d422e7c67c91b521462e7c67c91b5081646a47248d851d42207c6eed1b31235207e4cd8935135a25c47b38981129623247aa89a50dee16e409f8797115222b456d880b109e14ec267826f04e216645c183eb0ed6207a67cd1a91c922e7c7508f57233a337e32685d50bae05e41db8d85239a377437b914b23e6337c67c8669069e3c144cc4ddd925224ac49288b711e2018415687d110561fb46ee81d8a29719342ea83b71b0a1bdc8f98b93172222a471f882711de1f4445a4f57973e3a848ce91a91c922e7c6c28ea11eae471a657c6f704d232bc4a289410aaa452a7abcfe312161bdc5c891f31eae38fc45488af094a202c3bf85b91ed947367b58934a36b193486885d6a3533924491519da14619342ea85d707a6463a8c1c99b126a3d9c4c0894b12be0d3c56f50a38a1e148c72291ea995f0d3c5a38caf1c7d3dae4a5834f1ed540164c388cf121225444d08cc713713a866fe8b9e9caf1adc5f6849e9c932e7c3998b5b18e208f46c291cc9c7f473c47c4d598f7603525cfcea10d9e35642798e3f173e467271fcea10d9e)) (q (ReplayFast.packedGroup 6 0x16145df8fa097df00d42c280e7141a3b0c0078bbf888642925ddc68f03d23df4221863496fb3b0c0074b2fa26614f48004b058db2011453cd0290e8e36aa4c3c27b17b22b3c7208056917f1c4c38783490cce2082445c6cb21261cec7358eab1145206622090f322dd1d9e2218ebc8d831424376427184e210b6803891a875b44b44be4271816215b416287570ae209be01d82570cf6168c1d08bbd146d085e48588ef0ece09bc10b891a84df1d24582421784de222c0588819122215bc3e5856d12422e442a69063114e24343fa8a7f0d82345c6f583050a8e45b42a282e10d2a085c1d6426f911602c42a688190ade15b44888913094a418c4538a7f0f96247441c890d124209c41378deb0a8e323c2a286370f221754840876f076e10b4893488b816215b4900881b8ea6142424e86ed1b66373a40cc0b10ade248a3efc5090dd51d9e48d88ef0d3e244c058856f0ece1f2e37986f7137d1d9e3b390068eeb400c4a34767922202c42b7856d0ae215345c889230e2622a4486803b12422b6c72790230c6e2bb4487469f8e9236a22b4c83708c30f246cc4433832e36fc1dcc1d503a208b40d94045923e01144888d850ab1011648d890b086616e402284610ad20ee434f91b512311a7e0588c170a9a244481f86c11722475c4d0899f0f2e45b445343b98162242447b83b90ff2462c7248b3119bd15a605885830b0a15a48e590288ad31b2c47b88fd231600ec29e89070e662df2230c461095319ac814446191ee0ee42f1918a8867246c4858913008a02c44888461095240a48da8569008a244421985c19232247430988d28ad301140588911086611842548569059202c460a81971b7e06cc0e68265041a2b622b4c045122210cc80344a9894a15344848fe30dee31a48894461a0521ccc6d488ee886702c42a68433205219ac48488f90dee444c252869e88671cec67d855887d337ac79f43b991fa14f4483434b8eb2095c322867b0d5d011648f8007a0c2001c1a5890b0ade15b42a680451236361436086b90b72244449183b908c20fa4490830b123a19a438788a714fe10cc37e43e98b721afc35c83e912f9118613f8c8d23f6006c13f89a912fa256c462830b204620bc3f284610956238a1dcc7570a1212a4068817f859e1bb2022c6c10ade15b42a6827f008a1d24382870105fe084c5c0833d020a33ec0bf896f1366252483180d111521f9c2e388c70a1a2ecc77e417f8e921b042dc8c1902fe0ee425085b70a1a222c32685b90d7e1ae41f4c9a51686256a1dccc190e9219bc32691bb128e1c5445480d10fce2ecc2b4417f8c9a25b2022c6c10d7215bc2b685710b26153428c817f008a00ec4d989491362085c80e8e4f0e2615142a388a714fe1fd468b90c7075b1e543ed87a0808b14642a685930ade05fc35c856d04fe16e41d683b9008a418c1f488a915b617044c28719a046258a2e0d063114e29fc13f8223086718dc2ea8f99210101160bf8987137225444df854700890ee61dc91fb07d33f744be895b0e26292481143b9a3f626aa1d6c5b90a3215342c9856f02fe09fc19f86c10ada15c428483ad1246418c06888a9114e1f9c53f87f5077216941f48433129e0c042e388cd05a639ca219c27f0616088c31b85d50bae0f4c1e48179032a062c145802b001e016406f810887d317042df85b90d8226a47ee89470616151c68b85450f950ee63f385090dda2ecc15483b9122624841858ca311690ee64d4830b0ad10eb68dc864515da00ea1a5d061000e15bc2a6834b12de25fc49989b3094a31dc45383ad077236144d843b98eae25bc4bf84a5126626cc37b82690fbe1f8c1858c8d118e0184143814105521b9a1d6c79712910d2e83080070ade15b42b8854d069624ac7b1893b00760eb46c28929125609fc71883b9124e0fa47f18ed0877338c47b184a9126a19a438788a916de202a1d6c93b125209fc28c83ad0e921c043828213067a04141dc89270c8e181449a43b98e9219bc49a864d20f90eb64928217127238c438c892707d2408c7688add105e2b6c135826d1152151438983530eea276440c876b08660ee41d647199c6209fc38c89350cd21c3c34fc69f11511c6649289391c6209fc5768637180a226c34fcfe310150d2e83080070ade15b42a6834b1b0a1d24380870504260bfc134827f17020cf408281071512244438c84a10b6e1434445881b0dee259434f8766911709a44c38941130222fc33485c714f21c5238cc749122209a42848b2f0e32222c2528f67128219a438a80d1115239943f385c7117d2cbe37b8b259bfe1b9238cc2691072229c38c892296030b54376471997222474334871895131d2467d466f8a122c021a5d061000e0d2c49044a9991a18f21a5c5710ada15bc2a684a912220d2c3ab8c8d0cde0b3c376859f0a12006c01d8253073e2acc0e9481b84d2129459283e91ea2320c4b2466f8de60c2c134827f01a2222c5448fb886971bcc13f84a9122209a4646834b122618f4252881b106a3bac8b3463d8a12127474580191b9d0d2e2e2827f069618f44aa801b0956478231ec5091d16180446e434b8de609a425285ff0fbe20e444a88a70a8e38643fd85450c6e0d2c337896486971d5c284849d1b220d2c6a444ab859e2efc74544a984d2164c28c817f0c7a261c4a089850dee0d3c18085450a8e) (ReplayFast.packedGroup 6 0x1bf444d88950fce295c7de8977119e2424433c06105151ee611d863485e7092400282f316e61ee23d9ce251f410bce124800505e629e459887b30d9e2db23d9c5810afa430c61e42f397de0bcc433900085e700143678e2505e61b2413d87b297df36141244a45859e2912433d1330a7a26a44db861112c512a60d981d2849309242548866851f1b3c32292010d92175c27b828f0dd5219e002886717de301c5828fb0980f409c8db4bef9bfa09225d6c3c919612e9e88f82fa96db38940074b3188863ce433d8d4e96231adc356823104c129e68cb80049443003c04a8ba6917709540e9486794f20922179c6cf002619147cc8d2305e63ce42954249924609244338b310f7202c42a68be7115e1dfc48e91b31621219e4918249166200143dc86cf10ce22ec27b8a20894710a421384530945288651086e4962326644a4901d11ca2c444634a21a36a1d82433ca2120ae244416a8867165646aa598c00509f609243dc86cf1f620b2c37548bb849220ca459c2cb180d09263dc80b10a9a0014367824909ee296c7f18b05123a248c5f388a90fce22ec4598b31238d22ce3dc8005049213dc3678a5b160a248c058854d16561b9415488b30ec12cc648885fb166122ce7f18be711521f9c45988bb925e25ac4a288c311fa0c042e348b397ce33cc0bc81d905fe3f8c45488af0fce1dfc8c9828511e22db445942498f7202c42a680050d9e2eb460c801b04922fbc5d680050d9e1ee4058854d1832006c12490010ec22c8445d891884931d845e686e71ebe0aa44908e311fa222a445387e714fe23bc81d8a3b04923d0a60cc76109f648125f7c9b3137217ec4d54be78ffe242a5e6c2c908652eb63dc8e49085922ee45d891c9663219c4a448bb9216184445d4b0585a6301a510c7f91249219e80e88c7120204ec4994833a35626b4472861f12b9203e0ca85dc8f7324443dc880f0a7a44ca415c23103a5208e22b83de901f001449086cf0fa31b243e7c27904f6003c2218d5f168227a23dcc0050d9e1ed6364827b04f21ece00787b18886198e59a87890a51001648889170cc6001432f91d68cc710b448889170a7a198a3c4c0e119c11e161688a548cc700143318920861f306401d42998d961cec59040058db201140028785061e222c14c430f84e607ac3d98f350cf200ec07382fb1b8a370214cc0050f0a0c3c36c804504e61ecc3dc87b101d23e743c487b50f9e0a6473b8a968f9f370c21d8dda8f731b6402280050f0a1ecc13982c921d21ec47ce87b91eb6370c324843b05d91ee607482730f6a1ee414e8bd903f11ee60748057184228323dac069011a015a3d8c6d9008a00143c287b30f62003a3d9c67b03d23cd23d8c443000a1e1436c804503fe00ec1b590b522dd1e166498784853303a41398dc1053210ec02b8c210a551e26706819d041e378a3c2c30f0db2011400282730f0a07ac3d881770f1206c411c823b17291e2636c804504e63d6c19283270f1227e23d8c6d9008a0014187878503d606240c690f11cea11445168789982e07e23c2c6d9008a001413987850f621e2414f82a5059601f417d8a9703d239dc1b547899b820c9421d8789001e03a43c5852b1aba42023d8c6d9008a09cc3d8819d1c1a08441078fc305e91ec636c804504e6064c3c4800f01d21e2c0fc8d5d0b1e42045ec843b1b811e2e51086648f13110c3c4866508ae37a40ff8c230b1d1e262218b348f0b09cc1948da90f0a0a7c36fc6df0d911e161398785033a08447e18bcc8f0b064c562865317cd1e0e32c8b968c4700940cc8a32861f001436c8045061e40a22f1c2cb078514ee3279148881b0b2441b43c384e637046e182a1033201cc015430f8c9a2b12002c9131236001448b40a78b06161462d4005922214f436c8045193a001449086670c9a029c0d1d1fd0c59001664e86d9008a1ed44548005128a068c4a78b5d12a20bc6365821b143a160c346918108821ca451682f10c69086e5dd8bee8347178c4a580a70c0a24f2053c64d014717541e98ec0800b245c64e800512221b646578044800b1ed400288a9014500160028c9d24063362002c8ef193a2444002860519bd028e4918b5d124100164888c9d0db2011465787b5109a20144888c9d160a22d409f82ad00c206d425285c50db20014411882b105a1ee45c180a3014e00543c187890f32219c311824506f20d444914005836a17146a4853b0fa214fc09f82ad00c2103404281a3014e1e2c0028833008d068e3d987b10fca20b402383c318f2203c1358d530045001600a878b0f061e1400283eb0b7e1f3c3c785e7061e086c0d14b05993a1ed4454892316ba24842f18b308f6b24344778917160a181c4698911094a2b6c58286050d2e324c64e87b51246155467a84cf01060f8448782d3002e143c5d686990852390c1e9803709451ed64888b050c0a181c6498adb0f6a209c64e85c5116a0184156813f0fa2029c29d878b1a92011a598cb31121d35262aa89228f1700543c583c29a43038417e4caf995e475a66fd1d719b3178c48e4ccf86ce1cb25f7cd5b17de00ea657c7331d7d327648c8c9d1235328e308890e993b17ec582440d9ad210346674b05960a2472598cb31233928065008700965f2cbc80389b099271b640228c8393ce31a650e8bef18b700ec5ddcbbb04f603a46a54c19806a))) (q (q (ReplayFast.packedGroup 6 0x12fc283890d1242246c48c88b1179b37ac48548b1979a18044584c0798ca18d2600c5071a192fbe3658a230e5616141b44bcd981a22843bf890b19d6245a5dfcc35097d2ede1898284972b2f34769827c96ff1b2c39f8b7f15fa00ec2c18e3c96ff1cfc2c2836318e12cbe13b8a2696131a2c3fe4ac3880609ba3d6c6cd0f5928965188cb1033600a41ec4a1d8e921b9213dc68b0c6903a6002827b01d216141b38baa8d27003401d84030d2630b24c3c2cb155903a613d80e90b06316a3b3c693001e0e0e1fa85f081d309ec00287670706001413d876701d23eea3b3c3651cfd0e0e1c1803b0ece00121c1c27b000a1b3400783830f130bbc73f803a87071a441fe85f0851f2c2401d427b851e0e0c13c813101ce3b0c3c4800f04f6444421d81fe8f13110c0ff8383851e00141c186cd141a09bc50e858e87070014366856d05de0e0c2b687888bf306b42fc47d192263da4267427984f2001436687d084f3001413c8986943b0ffc7e74987944a287414780050d9a261c2c7826f05de30f47804987800a16a414780e7130e003c53cc44303fd261e0978131130d28960028a1d051e1b342b882ef0f13422434581e90c6a1e2484f422d846208b42f9459b8b3616843724237846608dc2f94a1d851e00143668a0d88f611fc2f849fb880242820fcc1f913bb078c325862e904345e448c48198bda1ac23b3c4410ecd1ec651380048ecf1a245164663807200dc1b542ef84de2acc51285f2851f0a3c00286cd0d920bbc292463d87fa27722d4c273144d14ee3a58a8284f309e4513428f851e001450686891bd2446a147ca0d000a0a3c6f4800f07074154410427187ea3a72137c5f71c5a17c210bc68915e1055623c84750be102c62f9847d0bed001600281550ade02c469c86cb0e7a1ca40f2c68d143907263a991d082ab0014003856b016215ac85086cf1c4a05541f989fa82ab1b3c2b5919a800f001436c81550392001c10b88ef0eae0b1436041c9800a05540e481e5113a18f42b68e4c83cb00140e4875702aa14240f2835d06b600ec2b684910b590796216800503921d5c0aa85090dca1b1c29d9110839300140aa850903ca072440d856d23c90726002815503ca1d4c24e81c923ce15c46a6866306d5072600281550a1207943a986ed093a09bc8f3856d1b9e072458080bd0cdd07260e4803b0cf61ad20f2c1e50706001438c85a904e21d9c6e08665004a450c59747678876420c6a6836b046a18d22d4c53b04e2194473a81e90c52420c1b54383885a079429d90e084e33dd47e1836b0ae207e20f2c42d000a07941a48a79124209c411e82351eea18d431b8ce108860384292854d07060bfc5b6892287073a045d34271800a07941b580370ae21a548c485710ecd0796216800502aa29e41c18271006a07921c1c27103d20e0c3d88789001d0e0e13c8e83104109c61c1800483cb00e40f48271047607942d4878984f62b0a0f2c1e5175116a67d28cb084e307a45ca827b0b51079613c827103c916a60f488210c6a32c41efc3b1001d0e0e137803b0ada11043c4427190aa3484853426f8ae20a3a0aac0050db209c43a98155000e02c410b88ef0ada15c4162826e82ab00141388155070609cc600831d058a0a841ef8c8d003601f417d85a91c190f7e646807d0a523e64009438382aa09c4002875307be0d741ad803b0cf212542b686b5070616ca1efc271103219ec138815510322dfc1ef481984e2001484c8819051e00ea255c7530956474400d4b7f800a323400d92070b531d4c16785a91d150f7e01c840707bd2df617f8b6d8dde1c4c5708bb696631b1c0f48b9487bf07a4317864917a20f7c0708f2b1042215c0074b2f842241aa3b3ca0d21061d9c3174a878422067a43fc5ff123105560aa891b0f6b477c48c4663845e1ad2187c00d19610556138800502aa15c42b6803b0c8a348a0aac00504e20c3c3a980130c8a3e6487a83d9093616b42868154861f004c1478f991ee109c600286d9061e001c10b88ef04e2001436c8007042e23bc1628757016215c42b68c8d00362dfc5e686630f6a21fc1178f7507420544670487f87360e640a882310456338431747b586da1a5443f83988cc728dc197843b0c9e3a42187c42d0cc60c3c3da853b000a15c42b686c7218644423d9c50d0dc9198e331842c8e331d2450046638f6a1b1c0028a79061e15c42a686631f3214843d9836b1eea2e9c31b82ff12463f4445488a715b629fc5db898512ea1c644d84a798e923afa4fbc01b03a927d617989f70ba90eb61d6897e8f1337a45068fc10f12149a187c00521620c3c3638a0d0a46410c0fc8f9f007627d46dc820f216d043e08783748f670bf431485d4861f37a43d942f38bb208442ea428f851e039c5068b7c851f00d401b8bbe800b0014124857f01621b3c7128bbb061e1b246ad82ef150d092600282f304920a3c59582c5059e3ec2147c2491b0a001417986cf051e291452391a0851f09246c2828f165d233e48084fb9cba23fa147c2f30492001436784fb148a0a3c90344fb800a092417980b11b0a1b3c36484fb1f0a09dc60882c50afa1bac26b800f0886215c84083cd0ba628dc7f882a689f709246c2826705e602c42a680050d9e0b3c37584fb00362f3479c825303a60754119823b02f218bc31b8921119e40bc81d48cf9826) (ReplayFast.packedGroup 6 0x15602a856f05e2149427e80a7009a1302053c0550ade14941788ce5231a279c053803b1cee2eac02a82f101ca33944e140a7806a1a3c3c580ea80ab318439882f1014e0f54072852500aa28144e14c618b061cc42c2803b0d1e029c17880e518c20bc43688a05009e130420985f099b30b6c1cb473181ca0bc405383d519b21cc44e14cd981ca0bc405383c7160e31861ea89c2960f1a1c5048b07001d055e16c81cc814f029c07289e71bd2148c292843b02ae4324869802b01d636d48b9800f175606346308919123e306e2fe891a81d700d45dd80ea82af029c60d82f0814f029c2bf82f11a96055c89590c921a613147f884430876391460f802b05e236bc504800f03be09d4809478b804e009443c86650886405a0abca090afe352c05384c51fe2307c722843b08860bc40ab878b00de3364015478b897e14140078c7f1b5d055e6a987250e361a3c2bf8d4b014e13147f88c1f1c8a10ec22182f1097e14146a485850b0603946d7878b1a7201bc129815700560e7410990109aa7029c2628ff10886354c364804f001e05bc2ec4d5b9362240469b89329aa71a3c05384c51fe2110c1788d490b0a160c6fd878a99d7407c477478b897e1414262828319d61e2c0074d4b814e352a6a6cfe3138a23bc4858de112411e2e012878b1fe9352e34386d1098a28147f8804f0886003c0b985f29a93039426280a71fe210ec6a490c913d2438a6a4cc6d1a73247c48588ef22ca2432690c27705412ff61668bfc983744f460d4b078da22c1a60fc3b3183d34361fa83b48d2729fc3494ceb897e36242624cdf86c21a3c3974cd999c24042657cd811ffd32766f485230a4a10ec06d8bd11fdd324e56385d498f32c7441c4c5b8f3232d261ec6370c61308e63283db0c62114c6114c35845618ba616c95b0c12182c3228ad911b1308e11586b085e3039448f890f05e23066304891a9803300460c860312bd30663048c0192ba186c4d647a38a021e8a5ffc6030c12257a5e6c25b032607525cac18f0bad256e2fe860912b52dfe330802b0e0e083c2eb4b3984b6075410886b0945f0b1c41b48a5873641141cf48218c06186c4ae42f185e215fc398cbab0da2279c292812905dd0bc639882f11bd21a1c36889e70d191cc639888211fb645cc5d548218b06161439888210da209ba410c403075e208425f488b9d961b6a42cc61b12b520ae30889a68dcf09641cb81bf04291a4e111915a85e31b442c185850d260bc41e786e690433a841d783b322991cc63438bbb141244d47bc8baa8c7b18f401d4727879e3f321c9c6150c2e2362178c56f0b0a160c36880e505e6176413790ab0336282451787fc81cb1b2c178850301ca1a1c50285f10be60fd40b98fec85e3039436582f10afe3b342008bab146a0bba178c0e516fe1a1c17883930b061c9c7c48c7a87271a1c36583931bd21a32393c2f101ca281436585830b0a1a4c2628ff1009e427a373c5830b0a2b0a348c1a90be91a3620185f087271a448f841e58d961cec373415982b23752072c2f101c90566875815881cb039436585070dd60b4c0f2873b1672117441940e5872603948a58aa481cb0794399892101ca11740f2873b085903965bf890d07261b2c39388210d1a0394364468d87261b2c5bf81e500361c9c34690331ce222943718f8b0a491a3641081e507261b2c47786c90e621a3c346803b01cb149406d80e519c247b413e47318e762dfc365873106922ffc31b907a90432dfc3658c111042356c203888a904322446088f91080e2164007472783ca1cec48e801b07262dfc365882110661c9c4158b95006a3f6c5e6893317df18144934bcd9fc61bcc182822311361f9c4778a61088e28ec02c817909861b8c7748e1307712ede005800d04fa1b225cac3930d96356c365902c90571b2c1648b950e62356c01d8e2d10551c9e4108bb71ce23e441b48ab3114a08bc15481cf02f21c9c5e64bb7859222945cac0351dd230440d948a59f220da45598e328727079439d86cb0726141c45291d508ba2ce648d89191163180446948a592361c7e6ee891c87272dfc48681e50e6624840f2873d122e242c0f2873d0e7624743658b7f0e6615342c185850e3e10b422e86c9114a056c1c986371fea18b421d85210b0a160c01d8f1f001e404419f804f20a50e4e1c988b48b8731942944393827e243c24383928437140c52d41e58b861b2c0f2821a90af2ce42cc45c38d962dfc2e18c710e521a3c73883688e4f3f8c44d87e7176e23ba2e1c6cb0b061614763856f16fe1b2c4588c010b0a056c5b28857067e292c00d872706d2170c11a822f0d9218bc31a8b9519c2148402781088b872d943658a4b12422dfc4868b7f0b0a0da436588b11f222acc11a822f0036281c2e188210036215c4588bef0396067c108901097df006c42b88b10552073c0cf8211005227bc1ed84c500b22f347f1889b0fce377c4774a079da61b220f2c6cb03c922c636588b1043607960f28a070e5122c63658b7f10ae1b94373850705a9215e65e86cb20561b2c5258b7f1f221b2c608840710ae222e42c8fae90af1b2c78c86cb18222dfc2c2872706d208d460386b390ae434c00745c38d9639ac6438677114616142b785c322b22d7a2e1c88b114615bc64385c30d9619dc39583491cd633ec5bf8bef046a08bc3598637180e)) (q (ReplayFast.packedGroup 6 0x1414055850b0a1e0b3400b89c309320e440c48197084a0d041e28457001e09dc5798b3504be1ac40e9823b03652cd68009133166a044c5fdc52d132512a62548ae9807200d412981d315660e5a4fcc2cd002e2fac2148427029a114c4f3ca371e2e00aa1c8c2cd002e0e4404783f707e602440078ae900750e4616680170722074c5cf816b072b06cc01c803518690e4612f825313ce0e3c1ca91771cca0e4413b8273001e0ecc1f886951849279e1bf82cd002e2c841c8827704ea0ee404c8293025a051c1cd439184be28bc4e1437f802e0b348ab837f03a61b1c41b825f071e2ecc4e182cd22ae005c1bf81d3071a02fc12986c7054606247d483910076137604689e7001d0e461fc86890be90dfe16686c7054606248ab831d1f522bcc00b81bd06fe39945f5850b07221b440d485eb0bde3c8c0078b1706da00ec1cf848d0eb6109422b8c3a87230b3436382a303122fea1bfc2cd0d8e0a8c0de818922ae3ea400b8153028e0dfc1c88bb309ba031427c89f9036600e411d86d7008a162c39749f9859a455c198832f063a33bc2f589f889bb005c05784dd035217bc01d848d085113760d9803904762ef425184dd186b1024005809897f70b348ab832f063a33bc19881b3047627e25a4c9770a6a265258bc08d028e2eba4f3c3f51e450a2615a826d051122261628c38900f1d2438045898d9a2c5a2c3c2730542370c03c8e8c87770eec25d456f92163864477436982e61b1c05885f30d1618940adc1ff0075014e5a484e50b0e1624029800f00761a3c44440ff897a03fc14189e921bd01568c28ef0808b01540ad800519fa01120adc91f13ce056c5fd80450ade0da466f880712390da60ad8bfb008a15bc5ac8c6900aa247433b872f211e21f48c38369045e1ad424e82f090fb192c43e86ae97f7056c5fd4c1f8332175a5fdc0450ade2fd45acc6d116b1056e022856f17f601143a0815b181f24745fac6031235056e0228741123a01143a087450e6e31a42b78bab06921a1c490890d12160c140ad8885111e29fc8b6877f1bd63f8c78986370c722b6448c415b8e8a1b6c30d860f02b62fd215ec8d7057a22e25fac2a90076271476589cb121e24640a480170a16274c6df80c701920f247fb4bbb8c6e225a5c6c18505192c1e0a39160808b015402290288ab30ecc201404580aa156400280450d0e2d6a32dc65b0d6115662ac891e95e344ec6ad4a09991e433a4d1c7432069156602a8559205105c60b881ac8fb31f6436d4559990615647d991b519e63f8c4e281790db622143f281d905fe46422acd1710ab21a1c4e14559934631b42ac8c831cee0da24d1c04522e2320c2ac8bab18fa270a4afcbf5173d256e06a82e691ff26642fe899690b3065c163829e9057186c30e88d88fa315fc4da878b934a18544af457f8afe20ac4b04559808a01542ac815b00091ace1828ce68aff183c42c45598d6615fc2ac47899332180c4cd476794660654015457f808a1d9c0228bbb0afe00d401c868f0c9a2f6c8088ef1203115fe2bf89c28ecf1cd45c647219c8a3c4238dc91d0b0b183c48c458381f60c0c3c7457f82b6011650480451a0a1aca022c04500aa00142bf8d770e6624822bfc055000a1b2c2c2858305dd0116359804518da1562022c055008a40a2072c603123901168b88bbb0afe01540728045138619348da8cf30e0227440bc871b0d92076413382ff138a29aa077c883105a1f42072c0ef123e1c841f086d122e238a42bf854d00aa1acc0728731939a1b6a390c6d119951ae66f5892881df247c368868f01de2c2411b878b0c6a110c78f40ef923a220c41686d100aa15fc2c285830a9a18741378b0901de0f8426788dc8d6701544884693933218244ac42f192b6257430a89a281cb220c4168a5320dd0156178805501ca15bc3a08da481d71b4457840e593ce03ac07280550cee327401d40eb8e420bc407580e502b60f5420ecc1b1231056e01a80390da21e22075cbbb006a3cdc072c0e5141201543a182f121ce19dc12b836111fe1ad46bf84c5083a1302072ca09177603ac07282f100aa439c33b91712256056c47f802500f2432426083b707aa107435686b516ee18dc11782dd0e56303c49086c705fe36f40bc891f111630dc44b88850d721bcc42f85d11261056e07582f1225615fc02a90e70cee1c6c608815b078e003c13b807109821a4c06f87308d272f4401582511875056e6088bbb0afe0bc426290d30d663fc43b38c1e81d7282402a82f121ce19dc07588ff229e015433b82f121ce039407588ff22e2357419f8d39078e0f542c2815b05b2341c583800f220618dc3498b7704aa069420f81d28d271a4c63048ff97a200ac12886ae8d531aa461a40eb81d61c86072891e81d7161417880551a720f1c6a6815b22e2357419f88ff0e420f5407286771ace341c58380ea9acf0bc402a90e717a240e26a6ceb7229e449400748ffa1ce1aa412891030056003c8a7815b1a0d03ae16c833f11fe221453f87e51a9a016408485210c6a4084119863701d64572683c0df1a0d34e66ae80e51a7135766b38054816b0e7405a83989aa7005c6c348ff8db644ec6a985fd11fd354e2fe8b3d1189352e0d48d49802e073a630c9a7135e1804474469391163ad434988848f17316436d47319842015a075c1cd176208fa053c5fd1231) (q (ReplayFast.packedGroup 6 0x1b3c2668aa486ff13b41be8037025e2b1c766437d9d3e13021b6c7471979012e6cf8a4f0096130215dc4ff1439080e0b5855e833f1d5437241139b521c1c1998762822333bc3dc40b5825e049a057c11b0221020600b82cd186a02bc28284f90a160202057d17b0075020605a8017059a30d401d8147010209645cf820f074102060288113002e0b3461a819f00760d740f6808d010217bc2f587210c6902060288113002e0b3461a803b025a051c05f8059025204c41b18349011a020405783f50be21c8421286670a4e0edc6248203104a24447b484ba810337ec040419f83a6074412c819e8227044c368836305dd044e08d90ef022502be01d80af001d044e00b80c5059a30d41b68147025a02fc0078067022600aa101c8a70e2e248a089c3d319c2175205ac08d002e0b3461a8051070a0e1c0e98b9f007645ec09683630a1e142c28280bf0eb602d40cf80b7015e468c062c3f50792109205bc02b0cc22e5a05ac025032a020474b804f084a17bc364408d802e0b3461a805104be3c9c5cf803b028e023401282110406083c0ca86e7074245ec0968505017e020474b80b50bda105c59c40b5884a1a94317408d802e014412f82cd1e4e2e7c0d3808d028e00ac0cf80af23460fd41e48425016a2c1c1d0812d020e02fa05ac6a70ba902be1668067162d023601380290932067c1e98ac110321092028c2cd002e014415d808d186a3c841c8802b015e097c7938b9f016a00ec0a380bf00d203141fa91a2816b12641a0867f08ae1ac2057c0af0a0a0aec1c8802b00a2023400b82cd186a142c05a827700d22c5c01d837d175e0fe41a0872108ae02dc0e98113063a33bc3188017011a0b3461a80b500d22c5c77b4113859a02d40348d20816f0e3415040b585760e44015808d059a005c79080b5016e0fd400740b7811a0b3400b8f21001e02bc00b808d0a0a142c4e987211a1902361ca8333057602bc27c85050a1e0b3400b837f04b2094c01583c500d202dc046800f02260fc47a4873906c60e6a1f8c29507710f161998051059a005c5798baf22ee09dc0a383c486ff0e5415d82cd002e074c1bf81ca878b003c089c3c500760fc40894395815e1414285850f059a005c8d38fe9072a25b42fe896e872b23fc7ae853d0bfa26a215dc051059a01cc0a68bae83970b3400b895f03a503161668017179a00ac00b8499084a02d61e2800e815f01441668017018a2bdc0578bfd00d2051c0e5839508aa0aec05a8435072a01445fe8147002e0b3461a803a886b373c21384a308a62f3401540b580a2005c16680c500d2072c5fe8147072a115405a807715ee003c1d9852315a50aee15d84e0872b072c057839508e6096401584350a4511ce0288017059a031403480af03a62e7c0b5800f03260fc4791802a872b02d40288017059a031403b8af715a5072e00b8c4300a22ff40a38017059a03140348af7024e115415d8017059a01445fe814708aa2bdc05781cb072911560c48f0700750e5600b82cd00a2454406241cb824e003479d83b91e4644da093c58b008a163a05ac12700a202bc5fe8333016a0e1c5e740b580a22ff400b82cd018a01a403b80af011a003c0a383f10076094c1f983f5066602d439c874b0dae388400b82cd00a203140348077015e02340078bfd028e0fc401d82530766072c11d82330c69049e00b82cd00a203140348077015e0234007812700560e460c98259173d0dfe11d82331ae9049e1e2842681d72b4400740af859a01cc055c14d17d502a67bb802a8133129c2528978811b062413a83331e8901460468051059a005c04c80370122051c8d38e070152003471c40a980a20b3404c814717d601cc048808d002e00dc6e78127025a3fdc05583b9084e0a540c9829d076600ac22a82f723ed02660468051059a005c054837f13f2469c52d80af00760fdc04c80090366074c12f89c2815f01444fc808d059a005c1298b9f03a606241ca808f057502a60468051059a005c03b806900e602a40578ff70156109c1f98098815f00340c48dbf15ce00ec04c83f71c6d02ae7fb83c5146e00ac12c84a8811b01441668017186a023401d83f913f210a40348473156e0262046c2cd002e3c84028808d025a051c0078beb07ea01cc214842708a628dc8a9802a80a30b3400b83911e42014401b8ae909ba28da028c017059a0e4461a80eb01560dfc05784f90a0a142c287803b07f2014451b8c3b091a0a9a61dca37186a00ec1fc837d0132002c13b8af307ba0e8421284930eb501461c8801700a20d0261ac1a917f7094c0e94ae981560e441bf82cd002e3c8405782a715d200ec046812d001e0e5c1fa848d837a17da1a0c3f902271234212405181560e441be80eb059a005c79080af0a0a142c28783c508ae003c13b8b1700a22bcc1508341063a044c0e981a906da0e7c3ad8a2b1875044e12f852902250df65fd8fb681d70e4405582cd01d60a9c5cf837d071e35da5fdc3d313a5044e0898b35935226dc30789ba81d70e44055837f059a005c79080eb04a606f459a40eb83a606a40758363025e2eaa075ced901d52cd6758803b011a368c0074af9808a2b4e089897517f6267a1c8c391002e0b348d380af0a1e270c12f874315f238bc569836315650e4600b82cd234e143c4e180af059a005c12f8e2f173e05ac2548a37032e) (ReplayFast.packedGroup 6 0x274c1608071034e06240bb85870c4e3a1425f87d103a2106c2fa458784be0732038c07102520e4422b89d308a20b040078d0d18c201dc14e801b0b0e34443e8458785821b349058a7480e304a416082a1053e01c40c4800f0252289c094839108ae274c1608cc908a2343425f82a100e20a7c0c483b51e02006c61a83fd0076161c3e8457f8afe1e2a2c3c29921ee145a1c8c2c1187228dc1c8412982520a5413a86c700f201dc03882c1001e2bac2c3802b04b2075400d83f51a1a31a631285f095d7115c1e3802b00362baa2c3c6c7161211446ca83b51a1a17b400d81d0825331843638b0902523aa42c34c619d523ea22c3c2c11d4a3edc7d486650cea3652094c2c10c9a27a4635865315e60a9c8ab91770b0e09dc0078d81098a0f1c1d78c070bee1a240de8e2d028a04240948396889b19d432486b1089a18b2624c0db0a5130ee29a89769867192424d86ac97f30c7c1ae839c97ef141c5fc4bcf8a1a355a5d9c9730a6a26425d7c5b30b62127428a4b9f87f6402c7874b9b8ea20cd41cd4b97931e266c29889b682af35240ab4b4380f200aa59dc7410aea1cba59cc50b002e2cea592cd65149235aa583c951008a250a57eccef0c6911861638197145e36fc23085d8951f1c3c11387128fdb0b3454747eb8d96368439e8afd0fc700ec2bc8e3c86b314d449040a5814a0d6204ac57701291df663b88ee8e5b248c6c589128d8b248c486848d0932372483243bd858a1d5c3764213896e1d245008b6f0e0a0bfc6878b070fda0ef42848b4f042600144928949128616e425386f90d890ef668787490e0a0bfc5008b6f160e1fac3be87e300c21cb4366890f096e1d241de84bb0c2233ec7b38a8989e62872396c4b716de0014544872c960f171c4864a89877a018425d84a712291cb6493895712ba129c37c917e84271d2438282ff14022dbc2e387e314ae12dc2848b4f000a242c3a48509169e1b943768b250d9e084c1a785b9131a35944bf4703928633a446f42138e92280454486cd0e5a00143818dff189a2dbc13f86cf0132343c37087050e02084c19e81050b62153440588a91f791cb637087491402343c1c484c120be1c1438080751a611c0e687874914021b2c24c86cf0d9a00146d48dff1fc623ec6ec88f88dbf3e44395847f0e5919562608079160e01c4581800f031a0a7c32a86df0e052c1e0158b390e0d2c0e1e384be958b2c1c3a48ac501d2314a574c5d3098d2b165628b0315d12ce622b84be95d32ba45624b1980f21302581cb0706521b8c5814b17897e130422b89c0960f0ca43824b038ca6161a574c4c100f227a2563cc430945133e0be84b3107110c6256855b18be10c42674a47855e03da50dc25f1731284e6b5855b193d281e25686f50ab62d0a4fcc503033d1aae2848b3a82b3141c00b8bb305a6056401b80351b9e1aac5fb8e2e92bf1b541fd85f10bee277c11d8cd6811f0244047828f001d206e36a85f089b71b5426d812f04dd20663668c7b1d3217da3e7c1970ba6006421547c78ef62adc0488a2a8f731b1c03c8da68eeb1b1c85c47399b9e310c2d646c18d9e1b34284849d0ea6206c3608039058a36cc77a847d085105fe3ab850902fd1bc637887388e8f15542a7873992461c8602289148dcf13fc26046a5916a2434477891109121a3648585ef8a6a17ba335c27504ee3c0466545ef81d224522c4cd9302aa1a3226ecc33137d0ade4bd89850a6225e214cc4730d9a0adc1648a5b0b120a64276902885330adc14c86cd059216242398a47122e243448989231242155429889150b52242c72786371abe137215bc4730cd60adc2f5c92109f7245c266c04517810ade26682b70d9a12fc2c584fb09b9162e13a8a268a4f19d435842b78d9a291c23984cd0cd6248448b8923121a13b4283891311a622d42aa82b70b52242a287c00d0abd13ee1d78b0289bb1b346088b2f001d13363358473205112a64bd84a512d511ce3668753164211cc0068b03076619d42f981ad046e18d2246c90d1b9a2482239c6cd0ea62c845238a650dca142423984031dba00e424644738d9a332a04cc4730132259a24ccb911215123633f8ef488e702645cd4455895a245221ac94f082f14d449f4395807209821c6c5750b590dfe1c38ac7006e3a7a1bece1d206e111a132cacf1c820bda03dc07b0a9a116c660891680f713b465d8fe300f620143f388ef121a32dc485407b9c62307445487e700f63f643e3407b9fc623bc143831306162492025c37f160a13b436782650096296c25a8b6b06fa0ebc1ed80271bf601ea1bec4e506fa137a1bfc4b507ae0f3c5b58cf3032a062c7f9436d831633ca132cb0504ca12d41ea837e84cb12d458286cf09da296c65e836d04ca0f143678a1b07ee1ccc5528749072a16340958a3507a20f1c3a584ed098201641c689ff21210e36552854d07190e562a683c507a21d2c39984ed0982160402c8283082e0e3649191a5123613ec1ca8be711521f9c7f1891b071a1dd220bc7cf13fe436c5d3836a84cb2c1436784ed14b60f141e38cbd0e960db420b8ecd082a10d40128b6b1fee3a7c01a8265140d10d621a84ed00f6130221ac6cf1425105e276837d825e0df21f8c91711de22d44868b1912150f16276837f097d0e5646388c50bf623221bfc37f070d0e46804802a871b0ab465b438789da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24dc8e08111127634dc4844111a09e03be30e88d480af138c27384f1080900fe32686450012376c01f8057088218a431280ef0221056e36a85f2822300ec0d580450c6e17cc36381770322062c03fcf97126e315403f86da81df015c3288e8680af00fc02b904302b501fe19f888480af079c13d403f8ca2376c670803f19ca4124821806d001e037c03785290a4a33b47438ac318421b1c02b406d88860f3c8a6403f801219446ed8ce1007e003c6f48443213215342b5852902221a2c08080fd0bea376c328844304f63a3c1f0891f045608dc36389c701de1b6a01fc6512086338406f80090a52189432686451bb6193c31b80df0a4a15c401d80450ad6153403f86c7007e01b402b8097029e27cc517810909320bfc2d289cd0b1516964dd8b6d1379162e2b8856b0a9a01146f18c13112d00fe2c585f5035232c449b8fb51f2a31541db84a50db600fc4428083104a32ac02b458b87c22484489891114a620bc19fca7f0add01fe01d80450d9209bc3fe827707c224dc7da8f9518aa013e2528a030db500263288ddb19c2193403f80090016037c292904318d615ac2b880050d9a2cbc56186c91af6013c3ab85a5067e042203fc65100fe003c6f48443213231ac00286cd046e09ea03fcce11be201fc2c580051bf701e43734df18ca2193c4e086e7000a1b341b486c896df00ec762827a80ff194467085290a4a410c74386250a9a00ec5b78005209201fc3734b6f83563a1203fcce1020601648218ddb008a193c32686450c6e01fc22e84ff094216dc3ab892316de241c72888f296df38c45b78dab1bcf0df44904ddb808a248c6ed8ce101c214a4326854d05f624826f1c9850106025c01f8edb12e93786326902896fb187446d42fb8c6e110c31489fd05fa0bec1a48b7c9bbf19344904ddb9ff633826ecc4a51529373e0a9850b0b5d085e10b803a9b9b08bc76f4dc980e22b626b4c9b9008a263a5f2c98f0a62266a017c02d005e19ca36fc507098201d41d245f98d9a1a1c6bb8cfd16b21b7c6b483650bf2049c23b8a2c951703dc1898be484f309e463e8fcf07fe2a2a6e2c00d07fe20626dcc13105dd36d60258db297ef0b3c745875504be140c5fb803916bd36ce27686cf197a1bac16787609b5f28ac2fa4dab916a23bc156890c8e8f245c3a389128f5b1eb455b4da78be6070c35a4b3793c20c4c5308b368dd309d43744da58d9a296a6d1c3ff0be10a76083820f053a0cf211cc23903610d664888359122936862ba8b449b3f470c4694d99829615dc2d84cb78a6a263a528c80314a1116649f8f031285071e0e386cf19e6116451084ed18af1b240b78fec944319342ea8cf31c923e645628c56838f071c22cc64d19e617541e683b1196d0db6006800b0d9e13dc1f984df09ca04bc51041c786da012c7248459009637f400286cf15122cac27b864d19e617540e391f707a63a245634cbb82f233ca1b6c6cf21160db4007445980961b3c6cc908b08b2003c78e8a43834e290a22cc04b0d9e0ffc2f887ad197619341e68b0b23fe11626ccc04b1b3231ec3d68e489b330fec0258e488dd309dc7808e9a8dbf35dc5ac81310dbe049a1c4c4ff07121ba26c9c7f911a936262ad891488ab11544894d879232234c30c890e9ad70fc44914d698e5604c43944a238076049c3428a22931725fc2ad898c87570eac4c5485b91de246442d88d28f5b13dc1fd87ad08fe2a2a6b3c1530eb20e826aec25706c20e7a6a6c55b0f2d352619d81d887bf09d41ef4d39858e432a698c7510e11318e47c8c630aaa01144844d0787c2341a690c4f323c52b1e56384de9a230ffc78f4d078cce31ea67dd1f702aa360a674c06d001d339e5858b108823104479e4c9f8af2327a66fc6c7081933261d7881887bf09cc13b83df1d21108621986eb0bb2108400d4cc18206098e1cd83a1045e098a65bccb723ed32ee7248cb78c9a3b0264fc57b0075157e6c184790c5d0c3e05885f70abe3e241874c9d9d0e07fa647c27305f5320e31784790c651146317863508a2111263fc3131be131f63678401141a3b3263bc6691b1531ae27f8ee5098234747f24c6983d6448a630c67106aa1c4261cc75922c530be1ea8c7e88470fd41e38422847f00ec0d58ec50d1608fa612c1ab185e17ca568c3ff157f3f4c2b98a8b9e76136c7e949e7824216ba3e8c5d70baa066454545f98bf200ea332ca0d04dd17b601c86891bcd0ff62288e8918d10a5653a80eb8eae2b4a05dc8810df901a616089e700d202ec007827515a102ee07589e700e2014420d87d119c2208c1d980bb052a0ff436486cd0c6a2afc0ff8ff103d218f21fec5e90d9102ee07583fd0766279c20d87d119c2014403882c116ce199434585ed0076074405d8a5b03fe2afa332c2c116ce17cc07583b3001a06a470a8273184903ae4f3806900e2014420d87d119c2208c16080eb0cca17c45b3c6c7053d199610881890cca003c22883b481d7279c034807100a2106c3e88ce110460b043128b670d8e0ed40754b67876a3c7a575cb090075279e160841b0fa2279c2288ce100e20b040288aeb05412cd6747823521652bae139906915a6323455fcb350afe2eca3e8c027004a0cc40398f290cc9106e20d8abe8f17183c48e462782622d9a20dc1290c9a1d3c38d891e82531b343a58a7480e304a41c8845721a6) (ReplayFast.packedGroup 6 0x3a03fc8bd118214d4466406f80ea2b8a005c06d0c9a191431b806f0b4a014c0058ad300fe248404c891d191a23bc7498923123619a422c89e1112a295c3968914813302640bf86a51245026674989111246026429a8978813302643ea40958a6a245203fc6370c8a193467080ed00da01bc029800b15a602648f187eb00fe0d942868dab06923f8c22c89211102419c05d889b112a228440587f30efe242c48882e106e632dc0b48245049607743ed85450f29002e326806d00a62b4c326892100de16943678b0500160db47e680531a42193453e892300da23bc22c890b1222122445a400b8b4a014c690864d14fa01b47498b050d9e01bc3278637001617640bc892111de1b241338b371219002e27986cf07b2002c1d790a1012a1392029c5a500da193c322845d01be1b3c58284ed097e0f3c1c380531b6a33b41bf8e9f0aee3b32029ce231a12014a06fcce104ee1174037806d0ca23384327864d0c8a18dc1dc85ed09fe31ac2608b1723c601640838c691b563a4c06f8fe312460df413e87e3095a23e21dcc45d00da19343228833172e245c15b8915095a153c8188adb109a243c2a784870b3214c41dc48338b4a11740368645059e3584419899b131226644ac897b140e2682419c6450c9a01b42d2845d059e358406f8531105f263c4c6860512ad1ff660489208fc7244c3eacd891f7a22a456d90308f970c3448a47b98a6a25ba371c53511ed1b863648bad13f917b63ab84ff02a234b22d2c6452411163e667803a8813003420443b9933e253c09f88cc84fb23ec70e892c84ef141c826406f8c8a01bc365827704fa478c284883284ef0ee413a8277001e33846f080791c35162e606890c86cb1b2c39e807f06ce0d943f1440d820a040c15243b980de1b2c36440eb832205da03fc73d0d9631c4764872a80df01fc139840d0c9e01b4670864d0c8a03ac1dc806e8ad3156c48944218b5e1b8c2d943e991b614d446f43b980f213fc5748fa281d701fc13986c90c9e01fc3268dc100da33843dc8ad280ff338432780eb00f201fc1628a37054e0da62e984c480ff03ac03f8ce10c9a19146fd87611642292c41942959aca244a075c07f0c9a01b432280eb05290c3629a8910852b0a543b08b2100dd0a56037827d8592065c210850d0dd503ae03f864d00da0a5206fc9b7137e26144d88993140e258a037c92101be244429a806f131d037e797896e80ff1b1c0368ce10c9e1934322863701be36f42e990c90d8e44bc66f807f146e03ac124c3a11b9a0e6a03fc6cf00fe248a06fccdf0d9e19340368ce10c8a18dc16286e112462c6403fc91d124201fc499898b1c9e252203fc9110a6a01be30388de80db33840228ddb007e015c037807f0492432403c806d0ba6130436386e1054501fe6ed805700de1b34036807e816340ec6f583e9127d01b60368f1e80df377c48f80451246376c48580570c8a01bc154891d0c3618746ce890f1b7e15a4469406f808a1934322803f1bb6044436d8885110629fc52b891d122e34ec5428d4318b5015e186805700fe19446ed806d007e011467086cd08ba1b24058836904fa037c037852509822dac1dc858e861b01fc3228ce1061a01d4705891f09a7243c30d891c861b01146ed803f1f6201fc02b803f1bb60c341b4818b034e2f8c2ec817707aa18a428b907e861b19446ed807f00da015c01f8ce1061a003c06f806f0a4a131426083d50a2e3a8436a8dad04dd116e66e8b150ec102c6220868915fa02c21dccce101b6312429286251d4231ea186c4410bd908e6584821680ff1934490803f204d015e3228c0f008a1934322803f1bb6044431b8057136e26e44da89351206092470c8011112a36d452b8f551f79015e6708057047201d48268e0b0a0e01fa02bc0570473001448f40578c9a00fc6ed8637123e246c022892308ba0114088823900ae2fba11cc60512c5015e334845d00ae229c53f8e190c0a23d202bc70f0a9a116c3a3403f8c8a002401f823919ca0c3402b807f935e18144b040578472002432680570c8a33846ed803f00da3394824830d003618dc03f800f00de13142e984d305520ee461b44d38c06356a03fc6510472410c64e803b00ae19146708009007e3394824830d00fe05bc269407f80fe1b22269c01b10562b9c16c82531da5015e6ed823900da015c004803f008a134c00786d71821134e02286d711210c3667289b517fe26b211cc645123a002448f82390552015c01f864d0c8a376c67086370c0624cc4b789b112fe129430d861d12ba23946dd89d115e2386415a81511136231c4138adb0a162ff45f5808300b2134c25d83e1076e1a6211cc0570012011401f864d0c8a376c0888ce101da18dc11c89b7137225c44da89ad126a1ddc37e830d0a8a1da436d888314ae31844c08dd9190a2e2c3cc405799c241742b580570a4a110c3d34239847200fc48d4239801208e2202cdbf19d20a8211cc603123d04463e58c13127101fe02b8009008a00fc36b4057801200fc3288ddb008a3384327864d0c8a18dc82e856b20863a1c31485250076270408080fd1cfa1d7402b86c702220cfc11c819100fd08e60bb8a3904722d8c66c433f8316406a088ce7d0eba27cc27a85af094201fc1668bea80af15ac292800d008a304402b87d509ea466426f85af08323e0c15482cd1f2e)) (q (ReplayFast.packedGroup 6 0xa6c1528421033200ac04c803b0d1608dc31786371226248422c8d891c9d0a6e14d8ce919c2175a210c01907d209c42c5429792460bfc14b85d90bae104431b8ce1020a10842a68b6d1241162e152819923ee00ac3e785ab021112062d4824c87d3125c1e9842a849b16942eb85d5033206441f483d300560f24331824d1b82003c54b424d82e6224c12643e9800a360c840424d800a248c2c58921121a24741f4824d217e1b120b9c173130e169400285d70baa0f4c1e485e308f247dc22dcd810072360a0b9c89317161b3422d8173092228340aa83f90d1212020b9cb8b0d9a05cc2f98c81124641440748e251b06353c0d641739716224c0b983f5155a0aa4366891d0cce3f34491890b1f2e29947d6860682e71b3440c85f702e6289a5c5c5a5000a2d8e2eb85d510aa0f4c1e4847891272d8c449855f99e6193442a85d50abe18ca449cb632392224a5b1cac5236a2b145ad427d812609f25adccf30c9a47dc2ea8d8307a60f2401c8d8108f12d3e1ea801296471b241fa89fc84e309c46cd4b01a2560012576c0e91c9123463278ce1146e201e6748fd68d8301ac26046ab8eae1fe223cc62f0c6611e42224607869e2d1c06888af11a21dfc654447d88fa201c6bd80b90c0e1aac00246078172247448a8d7b0d8223ac30389b08d8302e46bd830d0d571174216447d817235ec2d2842c817b2efc00240b98ea6127423e80b90052115c58840b988fa02e436085090ea61bb424e866f0b5a02f40a4814f18861aac01d83af15da2b041ee447d8ea6127428486ed0d8210ac05e85b681731b0428487530dda127423e84c3017210aa23ec753197a1fcc36085090dda127423e86ab01723b6a4edc039006a164223ecb23007211f477a46c18ea6142451f86c11601021e043808513b52cde01c8f8884971b345ad8db9049511ee23d8b5a965f1ccc3724a498afe29246f7413786a604dc77f44e589e61b3c85084e50aee467a374c6cf0dd21b2258ac6750c5d283e6748faa9417283c5d38525141614a2507c0e7141d293618c8c8914992c1e124829e960b0a0c1324afd95120a8a40fc54f0aaa2c1a352c0650002207a237c3d50a0610ac213846f0d492aa63858d650ab622fc24c4a8d9ba62712544ce1b1b35297e52f866100f20cec26285d3079e3c9252fca8914be2a32544c4c514bf0f5c87148b39b361dee1e785da851b297c14644f98c3e243a26fc6d50ef613e426f458f993e163a449c7f901d2242a250c195039d088e7f586c8831f22cc056c73d09e602b453e86cf15121bac582818f085a2b447e7418f855224744858f971126088c31c91c4815b247427986cf23aa482455f840109422bf43678a890e7a13cc3758ad115523a4c55f8401055229f48ea8b6b015a016403a806b0aee3b9401d8b95031e18dc612908704ce379c47a861f11a12bf636784f323aa48245688a25944a41c451840ad89e61b3c05684e2955313cc367856b155202b6056842095e334747e64ae9800a1f2a573d04f12452b8e29c8790958f08f47df473da3c633f439e44a19616128239ecac709fe1cf40228911122a14d464c4ac7923213fc0228ac71bfa0d62563c91b0a12391a549d1c311dd29ee1878a7b007200d40d58ac304de0ebc6584a7b99420c3a532c0d111e5294e3a984ff0dd9180616a88d30c020a6448d4739893a142435b86ed1cce1ce22aec4ad0aba021c2684a2f86a62f2a087c353021d280e0bf84aa93a3342c2cc49c78eb2097c24e86b68d0b1a1435749938e822de464f8728919b1b54466498d88f611d4291497994562acc2fa466594922d722c3c1890b0d137e26f80910cc9023e1ff84010daa023a4afca2b0d6124de2858d90925b15946fa49038eb228dc1cd839902a2097612e802a8e5f327c39748fb89261ab2466c4e90802137a463c7c510fa33ba448c25f1b961ac43ac8e628ac315841a987129103054c3ac87ec89ef1b3427b8ce307f61d5c5638019059e383a419c50d14391fce27f8d568fd713fc53d41c7838e0c3a3f1c503169d1f560b5819a8d671d5c6bd45638ac62a4a354c3fb0ad63f4a352c45f1579169e2aa88a90a8635b42bf8a8f13e101ee27686cf1bfa2c1452d8a451b56299403d438fa3ee175a105c5070dd5044e283904d05a61b7c25f84c120fe0a7419e820b19e6075400b8c6481ff1bdc485403f8dee24d46268e31022624bc687803f0e0e1c0407f87d519e60f5c8c7829d0b3a130207fc4c5097e3c2428085a701fe149201fc03f0fa9044e6268e310dee24d438586d90b261aa408984c51fe210ec3f186a4822724d436c87e302261c1c38086b311e2451417f8763170a0cd41c7817907a20f5c00d81d51f1d1f8e03687d58c1e24c2354c593189a38c449a870b0db21aa470587118c36249a359c7070e020e2c3b146a980ea3fc44f4843b0d4b3d948a3446988d208743cc45ed89ee1b3c52d801907f6257c56343878ce20e1a2bfc35317150ee6336838786a21c421bfcce10fa10d960158b9500d509f604c8faa84ef14042608d1d00d5092e3998bde811730fc04542458de61aca0acc89d02b102c637d80b0846319ec61141dd8db215fa0b4c6f718c103ae1568c7e81bf08c435440dd985a2ffa06bc27501d5001e022800681771a1c316400f81ba003a04cc0d7001d019e033800e809b0134007403d807a) (ReplayFast.packedGroup 6 0x28453f8e1907b61cf43fa807f0c6e11fc5f28639113112d60fd8ef300c511fe365873d0e76321c45186770e560d2409890c703ae18c46038477096a288a03fc3db00fe2d241ed86fb0e7a2b4a050c0a107b70114158c07f12450ab61eb8e568143028448a4181941a36e2050c07f01420604155c73d046314c448b41818df6265426e84ff187502863f28a7f01421bac15487931c31056616786ea814337fc03fc7e5061609a40ac80a109fe3464050807f02b213fc3ab82a90dd901fe0c08159014213fc03f87e514fe09fc4a58e190c7218dc4a38d1d046203442eb8dab03161b02118c76d1475060603f890d0142056427f87e5061609a47458c8d1b3e0a1c02c86e68143245c0508181085e02840c0815906161f945b082a9174a09a414585c514fe1bcc70c844b0a8614c434b84b700fe1c2c3fa869b1a2e07d41ab82e70196010406a87bf0f52019415889150a4a243443988d283032464298891514fe38641858637014205643f2826905be357c0c0828b00b213145b584c10a060f6c63282311fb6009c01484210a5207fc23f8df703da301a0c0c15900fe05e40c08245921a16ac46940a194fe0284806891c844b00b406a40a194fe1bcc18586fb0e163864225863702b212dc3f28269014208944cc899713361174645801112b236cc2eb897b02f20a2c07c8a07107d08960508a7f06161bec3858e190c6e05643f2826905be14c448c845d002236cc41785a5098a0f5c1e783df0bae305c60a8ade8143245c48c891d02b20c2c3f28a7f1c3218dc2eb817916c20aa45d28e0f04d20a2c22e86f30a8614c422584b70fea322c65a87730fa61eac35282b1014217541e783d7122a234c3a3890f07be121c750859918f62cb442441598fca29fc185826904fe0b7c3e580050d9a08940ac8911048a14f44cb8e190c6e17542eb817923ee0a2c7cc8785143109160ac822514fe4034155875514fe0564806824505571bec83642458f96001453f86cd05be386431b8675118e18ba0acc2250f960014366827f0eae09140ac896d0d662a0c53e8a7a82b3091411287e514fe09fc2e2900d12e2323450188bd02b20ac446d4245844a1f2c00287e5048a1d5c6694245861609a415482cf05a228ec143815902f2018446285d90d660912112c7cb00fe1f9453f882506161bec134827f208224fc155900d12961d4c11286ed05520a1c43b806111ae162c45c42258a1213cc286893d1282089445c42ab800a1b343f28a7f06160b7c4a38e190c6e17542eb817923ee2d847cc82a90fbd0916518800d199105661858269050e28ec13f88771522425203fc7f514fe1bcc1348c05069e18dc8638acb03ae0aac15685c500fe2c540ac896f000a16e42d4896882b309a453f8c050c6e1fd41a790c703ae0aac15685c500fe1f9442e8acb01e6112c68b870b04fe0b7c28d851902b220fc2c98d9282b30d3c3fa8a7f180a0ab428d8269048a153456580cb19e214a428c8637218e075c1558b1501e6112c68b836f0fca1bcc185827f05be056403d8797115e1dfc20184ff0a0e049c7b6810b0b7220e43b480491ab1100e37584c105522ed20acc54d0b8a0d3c1b7830b04d209fc367862f0f2e3ae445785710efe171c260886f00b2056420145c785be140c2838cdb0bfe3db228dc26914fe301431b87f5069e431c0eb82ab0fca0c2c31786330cf2360c25f84c50a0e0164201ca61050d01fe1b787e5061609a425b853d0b8e14d403f8b15000901fe3f286fb0e0626240e4807e855b29fc60282ab0d2e1fd41a78acb01e6112c1348d170d350aae53f87f5069e2b2c0798c050896431c1348d170fca1bcc18582ab00821e543c887690f9a1f6c3d487bb123a278c2018b61055a019429a84b901aa00b43d088388807057c0c280f3069e09fc16f81b520b6221c0f98801005a19b452b80d50a361c52155c28705160aac0af891d0f2a278c20145ab9d160b3c12f85070a0627da2d4c51d1071169602c876d0515162e0e48c8d23d1018e2e5806289030ed47d5447d8c3a26e21efc3df0bad10860ff81270a45100e3e681848757099c50b42ed8876194c176429b820e31242218faa82eb15c429240558bae01140ba80550ec2130414e870680ab175c8fb8abd00aa05d462b86cd05d61b3c21d8045075600ac82684c1053643121d5c90b032a0664573417589da05d455e85d723ee110402a84030a0e242c21d804505360f7c49180d111de06640c883aa87bf062c0ca83ab96a600aa14dc5d723ee110402a8045182a360431786950d9a334c2fb8f1f037e0b520bac5070bae47dc21d80450ec21b74868918f0d921c1c2a68c1502ea18bc333892309321c5c457877f1ad50a5e14b82710f620d6204cc0990e1d0a5e0b9842c849b0eac2fd898a82233a4c074811082e7002414b8173000a03a4126890a82e700240b98297858a36fc14b85a50bae17540cc83d307920f7c51b880700550a5e1628dbf04e2383c40c83f5082623442ea417382e60024366824d12163894370424d8ff21aac6bd41738b4a2d8a004c00902e6224c49188ef05aa034448580e916c6002c3668cd30fbe1d8204cc56912290026449824d04e200243d88ad28013224c04c81910bae00241ac40999126120424c890b02e6006428483e9049a1b343ef847d04e2248c3d8881907ea0fec1fc8e89052e))) (q (q (ReplayFast.packedGroup 6 0x12d410f883918aa1fb41a490c71596057c28e8c6f107d00c602e82b10fca0c2c1348043136a232401880f9056a350402f4043848e137400881b5008603e418586fb15a612dc3f2828b1181010e02d817915aa146426e8a7f0616091c70c805b104a010c7a385cf056614f406788c285671f9418588bd05170ad402fc79f00bd010e53f82471c32146426e8011036a1bcc185844b00b607ec3fa87e504d212dc80f828703761dcc3ca84b50f561f6c41c86a50086017e53f8e190de60c2c225805b03f601743fa87e504d20ad402f87730f2a20fc34d87c10fb62cf40be8bd31106035452b8d42848f0ac448f87e503ea407c112c1bb043f1bcc134805b14fe0c2c70c844b096a20e40fd85930fca0a1c25c80f9107d07d602d8a7f1c3207ec225805d0fca45a415981bb0d3503e602d8a7f1c3207ec225816115c5022605f80c30a16007202dc7e504d20c2c145805d14fe386422580f900b6171434d87e504d20c2c1458a7f0de603e470c8b6100460ac43fa81f51a2e0b9c08a8041043e14d443380d50f7e1fbc11289bd069e0222112c7e504d20c2c53f87f51a2e087c29e834900c62d843c6818584fe061462a421f8fca09a4185828b0de61fd453f8e1903ea0b9c0208d17022a0d2407c806316c209fc26e878d056a315403287a50f7603542988185922e2434440901e811305ec15f405b8fca09a4185828b01f22d84158805b0972010c0448065056a247a044ca7f0de60c2c70c844b00461fd413487a50f561eec3b987fb03ea345c4d582e706ae147406a405b8fca09a4185828b14fe1bcc07c8e1908962d84158883901120ad402d89a70b7a4412044c2690fca0c2c145891914fe1bcc18580f91c32112c3fa82690ff61fa43b987950f821eac3ed86a517a614d41124063923a017601182b10fea1f9453f86f3061609a470c8c8b0c6e112c31c805d096e061428c853900c62d8414580590f1e1dcc3ca87ab0fb61a9415a809f137a269c6238abd06c225844c184ad011234545924063830a1fd453f80230d2e1bcc6458e19089614e43ca87db043e14743e682691072018c0188922830b017425b8a7f0de6008c70c844b19161f9413f84dd030a06d415987f90376164c41f418589ba0d5453f8e190c721bcc64587f50719017653f82b1073e008c34b897314121f4c3dd86f30a8e26f4123830b1c321fd43f282690062061414584b900ba089441c834d05c50e7e1238a7f00461a5c70c86390de6322c3fa8355073e25dc018838d830a03cc7ab821f02be35443eb418594fe386431c86f30616112c64587f504d21dcc3ca84b50f821f343ed8839030a087c024838c873f0d5453f8e190c721bcc185844b19161fd43f282690a8e28243ca87bb0fa61f3410f8225050e0acc0c28001071b057c81e422594fe1bcc2a38e190fea09a425c805d1072035408a822486ab29fc379830b004638642258c8b0fea1f941348b6105160ad407c87730f2a1f043d587db0d4a12e402e8839044a248c1a6c35506ae1e844ad4225a18e2b2c11287a0848f29fc379830b0562008c34b8e190896322c3fa87e504d2146429a8539176625dc3b987950f221eac3ed803102c22d8414582b50d49058653f86f30a72386422587f504d212cc1c640238fea1f9453f830b0df609a402284fb02c2386422584dd073e28ec14381bb03f61dcc3ca87c10fb6008c22c821f0082091c18680d4848f00b41a681f383e6431a011c7e514fe011427d824702c213741cf81bb1c32112c51d81fb004621b43c88593096e20fc23f894b07b6190a23fca7f02c21f9402284fb09ba0e7c0dd8e19089628ec0fd87950fb61fd423f821f8de60c2c13482e31eae087c0f9447f8de629fc0b08e190fca011427d84dd073e28ec0fd81bb04d2112c25b8593107e147441c87e514fe011427d816109ba0e7c70c8a3b03f606ec22587950f9a1874031439f8df60abc15a845911721404546438d896a20e21b0cced1765094e3a286d10d0e146a0b0c2b1123e13ec3a2824704a60d8464f8b59123a011448a830b0fca1bcc53f8c8b03761fd41348e1908961dcc3d582870f2a1f6c29a86a50f3e1e4451d84b3107205843b785bf12350d8601c84fb04a601143478095048e011453f830b04d2386431b862d1b0620ec50a89710c7225b2129c74504fe0aa462a838d193e0d84129839f02a6407a1c6c745008a407c48a87a30619091e53f8e190c6e091c26e847f071a29fc379830b1c32112c34b87e504d20abc41c81bb149a363c34d447f94fe1bcc1858e190c6e13ec3a087f504d219dc31781d708fe45ac170447f84d20c2c27d8a7f1c3218dc158894d0cee011431686fb08b215e46c1847e871b1bcc18584fb0e8201143fa86fb04d2162c22c8943095a14744a082e30aea13a45378349071a16c459d84950242298a2c5ca7f0616386422584fb0b26011415887f50fca09a42c58bb3055e1e3414381bb03f612e42d2458b89f61d0425b858b0aea13a453785b1024239e4676458b89f6164c02282b10b1629fc70c844b0fea1f94157878d037607ec2d2c83f09661e422c5c991095a260a28dc72b16d21ca226ec2b1123d091e27d87410fea19dc123872f04ae1a12123c349048e431a267c4771b06176a259c51d0966057c7ab447f939e20ea1edc7e50de60c2c13482af0f1a363c26742b18562) (ReplayFast.packedGroup 6 0x1b2c49180ed0e32245c02e891518ee22a456d80b9001624846fe80ed00ba1b3438c842d01f31174629405d865a1b1c02e40ed801624846fe891d0d9e244c0a086cb12461c641d28a01122e27fc36e82ed122a314463b8911115212fc56d83d1017335c4487400b8172245c5e080f901721b3c21080ed08fe247475c86c70c5639dc005908d1215002e0e4800b077a11fc48e80ed0c56110c36789131232199c0a080b9122e1b2c4918b5d1152218c2ff890f21ce22b442788a714fe19ec2dc87470d9a1b1c000910d0a8623bc7c68079160200ac45a818d02ee06840d885e7036a0fb4122813f06122742076c2fb0016072423f891d0d9602e4366862f0c5a10ec22180ed005633540f183bd1216248c7c6806b11de1fe41588bf710060fc2076c1c908fe247400582fb0c5a110c31780f9028224642dc86cb124602e437786cf122603b40fc890b032a18fc320876906aa05740b68b1d077a01e44778fe30ff2202c0da87f704890ef626284c10a0631921aac02503da1e9c60a852483f31b1c0fc81eb016a3f941aa42fb81f211fc48e86cb124602e436787470c6e2f442108625032a242c07082fa832b1b2c49180b90d9e1d1c23f891d03921b343638e4f121a2fdc44487f881f3072423f891d001619e407c90af22de460422086490a52148c4e080e1162e13146138503001a363207cc0b91811002e05c891708fe2474366800b01f242bc5e040f98d9a002c23f891d0026072422e890f0172245c367891302821b2c49180f9122a21146fc86670cc903e60e4847f123a004c1e783d70d9a002c56a80b90d9e108423d86c707be06540c580b50a4200ac7f28faa81731b3405c800b01720ef423f891d0ea6072427f86cb0d9e1b1c5e8864b097e130403a8107020639ec2db866f092a1a8c6c689d70b22301c00689db17b207b205cc47f123a1d4c36786cd01f202e439c40f9877a11fc48e81c9097217542eb805b07ae0f3c42a84790c5e3ae407c8b95193912e6487887f02810ef623f891d039213fc58c84b51232417c52983bd0592180225acac10fa112ce58c837e88ff050434b9007039211746ee41c98d9a2ba205cc1c9113a02e223dc8d30282116622e860d121d0e4e1c98cb911c510e65a18e9488271bdc7de44058c1626b21edc7431ab9030e0a38091018504562828114873f349c46d4115822a3d82138c6ef0de1098e131827100a20e7c7b083db080a2454423804505861b64209875b160d104e1618af300e60e92202c263122e09c47b08cb287b70e7c1b7814d080a24841ed891d0bc22a9c38443db8c3a0f6a202c26304e20e7c7b09026873f44ac199902904c70f6c13187590c3a2472131c50b02a6098c6c8891c84c71a5c20282c30a16054c0288263146e125c2db4263873e0924131839b1faa04c401d84710b6d1016138850b02a6014416185b515ea125c51b8b0684e30f6c028860b04e2246a1edc05111a50e7e1d0820d04c504566cd807702290e360a9893683eb366c20241cd8e562d147ba8c448167065c160825f1b7e07540e683611e5207d48df801b01662b321b0c197066228ca05ec00509fe1d2405e43558f4e3eaa1a6cc6311f9038e2ea89c281b307ac0f180e301b210e4015430b828e39845fe42e392160b8c45382b112410b9e2f8917d0ab221e2171c7470e1d026604c80e920c90afe2ec83af1461092e343824b12420aae02282ab12290ad61a48baa84971b342f8847b049500563c3801485671b4410f428b87f6137a123c4c507ae0f3c6278f24844b12745bb8c9f14361a0c87e421f8e82264c5bc86830b1d071e12f81c683eb065c7bd829e83e7000452e41c7859a38ba0ddc00f005505ee2808edb00ea3b920bac3ff09c905863228b1482bf33cc32685d523ee113c87140099922193467986cd1bfa1ccc0b0855f10aa057c4f78c57001228820b0c6cd0c9a17546798ac5236a33ea0afc64d19e62154317868b1c221b3432685d50bee104c0e34115878e130a07cd00f02e903ce6cd839081ab0b0c6b340cf80da2af204dc2590055018e27e8aa280bf2a8c015405d81c2282a02dc5d703160654635404994022d92021c44313f900c627886a8805b4124560402389fa3642000c0231246000401680310fca09fc62c801103ea0892000c2b100621f940da8001139e06ea000ca7f1c321bcc185844b00b607ec3fa82690ee612d43e08000805b29fc15880311c321bcc225805b03f601743fa8269129a0d3c8638acb02be03cc3ca886b008620e428e802c808707ec6d8403180ba010c018805b0fea29fc70c81fb0896012402f90c702be1ebc53f8e190de6112c02d81fb0f2209a425a8161005a20e202fc05b14fe3864379830b089607ec018804300921dcc3f887ab0562026c1b787e504d205ec25a82bf050e20e425c8cfe80930ac402e89b50fea1f94379830b0df609a413f82df01da150c07981bb133a0b8c154875902a60d24452404386de1fd43f286f3061609a403180430a8603cc0dd82e306920612021ca7f1c321bcc185844b00b607ec3fa82690ee61f040218011036a12d4000c83901f200b4000815f05c20b9c1ab80d4805b016c53f8e1903f61bcc185844b0f2a1f6c3b987c10fea09a45e9804901aa00b408a81f28087016c53f8e190de6112c0fd876900c600c43fa826904fe164c3ac815303ea)) (q (ReplayFast.packedGroup 6 0x5ce55e8172853f37f449080311222141c48a80070dca1d4c118420b9bfa24840188911121e082c30c88d2852f0ae415e427f91be011447640a9892a126c3ac910f146e29b40918151156602a2124c19715b220dc2ec84571b363edc1e483cf076201f400d91a70a52106c1ac423380a60522109c6c70a3506fe0378ce0831f14c46ef417f832a01d45e890e722063ae401590f900d505560398a3282230b345f840d184be43ea02ec05300622444068805d078a1d1a02ec05300ba242c018891104fe001c48b8531098212fc48a82830e4e170a068c05312462434068874700ba242c377831304fe1bec26084bf078e27f45828349122e22d464b891281a31bec02980070dca1d84491827f00f60db44fe80070dca1d8422e8e2500da46fc3318a3500763ae412a81e901a2001c7578779039e1ac420c841f1ff2130a068cfc9174e104c82c84e280db2c14260405d92461bbc16f82b1114e3072029c05709fe0174216805700da014c02d40a18142294204ac0070e4e46ba036c73d00ae0bec27f892301a21394485405780622442024c1550ab100c604a803100da012468284b70eae001454180e9000e2aac83a82c50222015c124859f0b521ec2088ca37066210ec8394057854e0a7c1098d9a8063012425b8d05006213cc29a8915000a36943744031812a341439e84b701d2242c00280310222015c03686fb1246246448686391cb6199c0038e850b220b9a088c06d1239027e24c829480db012425b8d0508e601b204cc03b092a15cc736407f8ae627ea024cd0500921d5c02b807f01322a0c216409980fe341425b873d124623bc068868c80ff015c02480311a0a12ac6c34049806212dc682800700921d4c03f86e509e614d448a800519a619d466582d51b4e166c6f48edc80ff341402484b7179e01b60028094809312dc2f780311a0a015c477806d031e143437d84b70e7a0444491890b20ee01fc16988a71c1e3074002804880db1bec682873d096e24740888dab012a03a47f18919116a18e4030837c80bb001c51f4057812a12dc03680318df612dc682873d0222248c0038509013e1bac51f817300ba08cc29a8915000a03a4018890b00ae0264453807f11dd015e00386670be6015c0df85d6813f3414003809f0df612dc682873d0a1208cc47786fb096e341439e850904660a5c0bf90671216001c83b91d5116a24741348d050e7a248c03084891a0a1cf437d84b70222251c31c8dab088d05fe37d84b71a0a1cf42848233052e1d5c0bf90771af6233a14bc4b70bdd08ce0038a5b052d01b6074806d23fa0e3a109cdc7004a33020a4c92102921a7c4774149867e24840a482131c92001c15d4213924208cc3a48007071224644888233042622d219fc719124108ce3a480070f65052649080070a12287204fc7531ae502163b48827149202141d189d90b7a19b41a8880b029227b425d809f013a0de20d5c00710d1067e426884915b6295c5e18d071b150566513819513fa1c9c31e40d7800e29dc00d85730aee0f1401d8237045a06ac06b82d51da60cfa018c03100090176003819f02b201720b8c23302e116ae1d885d484eb09d46f645a99bd2366a2d2c3a306f5164621d8ece80ab01b402a4043874a03845a08043141502ae03a80aa88370ccc20d87068b1f17541eb82e88b1b005c6e840ab859a02aa2c5c1b3228219ec317457587f2124c2144315862a381444b452196621cba28ecba916463a6a287c74b1b51082e00382d3041513960038af089bf2154729440f8dde0c4c09f85430a82226c44a889f0fce2b6c52b884f0f3e28f45478a2f081e32920c0cb59030235da26ec857162508a64f4800714962edc7f28ee082cf09cc6a24165807200d4093414982ca059c11440c18292398406042038406175a26dc86507ae0e42263c3351a6112e655b8b51149e19fc26d44a198fa069c0d48cd70076024c552447f8262395223dc9570a9e2562209cd130b190e3e036838e881b1b5468843f1807200d456143ed8e960b521efd04d13d10ef616a8a76875b0f3c4fe43958cba43921aac077058e065c57e432d9622395c1ca849e860f07f434d41f987ae07e217dc00709fe28fa176c4e31dc60c1a106c20d09410a6e0d3850e8413009432d8209146509360cb8da50592274c25e8afc848b444c48441ff8a0a131a0fcc6590bb907266e08ba6836303ec41f41a18d8e0e0a0caca7901ce14944fe8131025e07fc07382f7159e10ec761829b0055063680f8a6a82db0bb44ff415d81263eaa0a0cc55123d044e89f84e281db06443ee40bd8d8e2b640cb8ac1081a16ca05cc1e10055017622e817280930eb42ad824d131d002e4a2881f1281001e36589230d9e1b340a0800b124237f448e866900ba242c05c80071b0a02f40248b930dba22bc83f877f01f246d4076886e81f3242c6c28b911bfa23bc6b5811320f102e60a0800b124202e448b874901f2243c2ff8c91123103e602e800b12422d6c00589211bfa1b3c48986cb124624542ad86cd00ba242c20988a708aa050448c85b90efa002c49080b90d3e245a05cc00b124237f436680b9085903b600589210d8e03b42818aa3189d03b62818654817324543678913001624846fe86cb1246156c366805d1216104c4548adb028235c4487859301f1017600589211bfa247436789130282) (q (ReplayFast.packedGroup 6 0x124487891d0022187c469407f858a2e9202ec05d00f700140088007029200c448884ff0dd60b543738291144d017602e804900a624840088d87000e085c01c868b045a08dc177826f156e08fc6ba86350c5e0fd40b28b5307f9017602480098022014c004892080a70044002891d0032234c018891100a611bc27c40538062244437d891d1232328c15587610fc501260088005000e37f45158921006224443f987c5199605c414c805d05aa29dc24287471226243c0248c3d00a5017600387c502e2332c5ab89f909da012451440539bfa00444698005152623bc490803112221fcc48b8271116a243416a89e103ca103c4914011800a22d4003801100a6245c03d891300ba24746fe8299148a24844778531122a01140438195000e2c246658fcd075e18f202ec005116a014c48b807b12260044003869700fe248429d805d121e02140d58a4b0436140c39988ef010e08e401b8b23094607142fb40879246243448584990dee3252042c053122e001445a801100fe248429d890d027e01ec4898747000e24447b4808711de2c8456287331216126449186f71896292445488ab115a22bc56d884f0efe33d4184853f170631441d18377236a0c0c2c180851231021e488801100fe248429d890d00f6244c0298917000a22d462880e9198e242a02ec053122e001445a801100fe248429d890d027e01ec3a380070816121c2cc88530efe021c48885111b4a2cbc02e408780a601ec3a38005116a245c4898487002201fc490853b121a04fc2cc88530efe021c12680950e66248c6b5819f008724540b68042812b01fc4908c91010f0044003807b08160a6c03f89211232021c5908a0104521c02043c01100f6014c3a38005116a245c489848700fe248429d890d027e16644248a57109a2b6c42580070e66248c6eb8c4b147a242c5628fcd11de025448a84551aca1bd46b187e906a2021a04ac0430dfe357a03fc69700fe2464651803112221bec02980070356292c16782ab0ec101fe018891100fe1174487407f80622444008824d11de09c40028053122e01ec48987470816006c03f8923012a0b3c61a86fb000e14c448a80ad02b20b8a056c0070cce31ec024898d0841025624388ef04e222d44868dab027e0c4c2cc8c971092214c2a0854306a6375c3bf85a480ff092c008407b802201ec125892280f71c2c02989170022001c03f891d1bfa29144908031122213b403d8279178101fe385805300221a5c6da89110062248403f853b121901fe385805300221a5c6da8911000e01fc4778c5116123ce478d8f9a80ff014c48b8005116a0dbc34b8db512223144074890b093204ea02ecd6b00b703a462840538022052401889110fe6014c02a87ad0022001c0a4803112221fac27f8da511de1cf44918005116a243470782a90fe6247413880531232278c450877f026e225452b89130772158c4ec81490022001c01889110fd6243427f8da511de0c4c00288b50fe6247413880531232278c44d87e71d5a33dc02a88610c72016c2e883b721b9016e0a48011000e00c448887eb121a13fc6d288ef0626001445a87f3123a09c4029891913c6226c3f38ead19ee244c0be876b095e202c13386c880ab2474651891880a700440a48031122213fc6d280070fd61fcc0028d250036016c029817500fe12841068ced18d6035c17640538022001c0a4803112221fac27f8da511de1cf44918005116a243470782a904e2016c31b89e111421dfc09b889514ae226c3f38d25121e0c4c3f9891d036a244c14d83b91bae27643e485c509fe001c2018c6b098209ac0f780591719004600380ad0022245c0a484ff14b6014c4774011815a246c0038011059e29140d5871e809736144904011815a001400380110436140c477804b00aa2482025c45d1bfa10b2008c005116a012c48985930e8e243409f891b121e01746fe891d090e137400885990d76011442491311245017602589131236243c002801b0b261d1c49085310a82245402e82c9086621fa02ec90f1236248402289230c0a24741388005116a243409f88ef1b560c4c2ff891900ba201444d85a71c0a278202ec7e715b640c4361842f0509012e056800500960f1405684ed12420014003821b11de0156155805c8023245c3a3891308aa1372002c0050a0e001c02a86ea800b24440188149000a00444888031155a243c4908095123237f4308891c812b004448880311242001c52a8aed012902b6488803101430524002c00518a100464888011012b00c40a48c508023244401882d302920b2c00888ee80ab0b4c46982d1121a0b2c47780070a0e1b9402a8921015a03e402289230ea6247430989190142025448540ad8a0e0b4c469829f123a184c48c820b23c602b40df8172815b0b4c46982cb11de0b444868055124209c414f891d0c2624642838915041608cc8f189231a3a001c056830f12260fc40d68aa90406229c31b90bc84171ff402ac0071066015410582b0857317cc0b8862e856337f416985c084170b4c165855e82ff130425f807507ae2dfa07cc0070a0e1b941688045209a130425f80550ec203e468e8ac107ae0d9207cc04505a60b2c48c820b02fe3ec202ac5070982011416982d105960aa40038dfd0dbe0f7c17f8d5f00d638947f180f900aa2ac442d4011808a03a449180111215) (ReplayFast.packedGroup 6 0x1428a41bb800a25ca053c0051209025e00286d6810b00144d7406d8c2a243a022d17100da0114042891480db245c0f1806d0e82025c540841c812f029c04b82b31235025e05386770e82025c7c8891b035f01145ac8131193e2acc11a883104f60ecc22840a7800a247c03680a6824714d482f891081b30014765891e812f025c73484950cee1d0428d87250d5a30e45e84097800a01b43a086770426094c6d089a30e5e168c2bc857b04ae0f6c1ce80d90c6a18b461481e7066235fc080809702460b6c112882300121302091c38d1db6208a04bc005012e0b6c1c68afa812f1d041668225012e101c24040d98e8219dc39789a30af201b4129804501b21924314891b088a42ec00681af044a1ed206cc2570e821aba036c06d0e8219dc322862d008a1ab424a8d8301b2210c01d836722e9036603686770c8a073c316804503760792036c1ef039e07a433b86450c5a01b41b3803b087e11b4356871d1f9901b600981ef03e201b40e786770c8a382431680d903c6011484e8d83089e27f409184771dce1dd40338bab1f56271436d8083110620b40f78ebb03c60734022891515a60adc5a78c5d0a9e11ec304899883e3073c33b86451c1218b406c804506be1d0c6e58a7313460be4267406d83de3aec0228ad3000a07c436381cf0cee19140f78e090c5a036475d81cd157a065428b871d097e0bdc036844f1b8107c600286770c8a07bc0e681f1157a145c0d58fcc83e307bc75d8af883df19dc322862d008a073c0f2c6450bae116c00941cd8c8a19dc36981cd0e6a17aa0f1c005123d073e3228fc4838b18bc06c862c837f019c7d540e9800a35dc0748baa83771d04290821e836f09c449041ad8a0a34920d5c9d5097d060e157818283431af41888bc8833f131412383d70ba6438a0cac645157a06463168e630d5904a6639826d0251063e2a183090ed106061a78d9706e21ef43c781f105c905d61a788290aa61e5a0b9c449078105be136876e82db18b473186b082cb19340c890e307ae32fa0accd810bad01fe581807e82932c0c7f3413b84aa18dc09bc6af0b421ac2094c4b11071048e69e8478822f1d645ea84c6822b097c55d410d893a1ab206cc1e903c6036401d8437087e06ea04dc751066a2e6c1cc8151013503e61e58fe681eb054c28083a9166628dc8808115003903ce5428799141103c612f8d6681d3327c3b24041860209a440288030fce1fd414382e11f26088408b804101e21e6a06bc30104d20abc45488a7115e1f9c3fa877f0f1a0a1c1708f9306ea07dc1b981b701ea08640868041153d031636d88830dde2a542a289f0817f0b3403380be815b2af40568c2f19c203147f28e26818b2af432283d51a1a189405683d50bb20fd406281c10be902b655e86450159033e51585f2815b0f5405690c906fd031667283d5157a0314686846d08bd02b6692850500320f5417985d90faa32c442a800d02de33941ea8abd019e02b42fa83f908a102b634486c908be17a421240a18582092204ac18b1cb1021e09789e680ff12fc26083d11fe501ee00b81cf1a96069c01d805d80d6030202dc247097a176a029c25f0cea11341c881a101e500c612f839914da372c0918a2a8013001448f803111a60024280850509de245c4878747099a2484636890d00a620d4446861515de24641aa88ee80a7011448a8455122635bc84283e10da21a1c2f8400980a6246c0048057921e0014304891e80130024029891b008a245c48a8057123200142fe891e80af063c55e40538012245c45a803111a6011448a8005123e1b443438053173e244c2f885f307c20fd40d38d6f106a223459e8faf11dd014e004803111a6001428b86870da201146d185f10be62c2426b8401034e2eac01d845114223a3c0148e89040d0026002891f09fa243c30d8609123a246c3a080088097176c0bc881d051901261d683aa8063001448f8031123201243228abd0c7501260028d328063001434e40118e6e36a2004c6d10301001e0428916800b001c002891b123200444584007800e001448d801108b2234a003c91100620284002c005123a0044469804b09f100160248009002200140038dfd124200c414c83bd1221012e02480090022001459582d505320014024801100122cac2f682d480930024002804916e613da024c01111a6243c0248755010d012600480491bfa248465e8056809300240088007009224646e28cbd14ea2892024c009009201fc48880310a1e2482024c0490012014c48b801111a600144778a93123a012c43d890b032a2f02029c4f30eae3662004c0070012052401889110fd601ea004c01100ba1a5c004805b00a6248439985f880b7002402483630e7e35da004c05d0d2e0254490805b015a012c004405b8e8e3614488891700b62434491801111a6001445a890b09323d4c3ff40ad812a2484491805d0e8e245c00888d3000a22d40568ac512161bdc094890d09323d4c60e40ad924200440028d87090a0fb43f1409580ba004446980950c26246204ac0311222017400888d308ba13e202ec9170092004448e829900ba1fe44858195122a24746fe80858a62248202ec04900220014003873b03ca19f454e82d48093017402489110062012a024c05d009200440038085090a1f8c162838b07021cfc477851d20ed021e30f891c810b))))) (q (q (q (ReplayFast.packedGroup 6 0x15e0c281110b26019c4908141029a2474002825f00ae246c33f8ae50d62244c3a384831569015e00380568267164c0f18921036e097c4778397034a1d1c0998ae5183106962c9870f114e409c000890b1c560c7a099c59303c615343a3855118321b54714803b012204cc27184e701ce036c27783ff1e5a00ac1ec880e830b053448e8645015504460f1806712420504055814d123a001412f88ef19d60aa448b81850eb2359c08a8349063e242c00088a71806199c3228dca80cf1c2c0a080ab029a2474002825f000e078c4778ceb06de0aa42f0865702222fb40d28917030a054c0338d66834b164c656418b80560384176416b8b1209ba0a6c007121e186c0f1411785aa02fe16c826e816f3b9403a8cec815f13d456840ab800e026e48781e30c2a246204ac2cf04dd019e3ac8335066e0c8c553849b1f4e3bec6db8116806b13d42d8400782d6078c67580350282019c48d8007000a046c056902901030cdc05b406783c6026c0724007800a078c6758007029a051c0a08017055205ac08d80af0056019c040400783c6026c48e800717e902060f1809b181d001e055809b000e078c6758035122e050400b800505520a2c489816b023602bc04a80ad00560d0405b80bf03e202041cd416b83c6026c38d40ab81360aac0f18ceb006a245c00281410156244429e81d91241032616a862c8137078c6758035028203240d680050136195c814409b835a026c6e5874f20510326002814103c633ac04d82a9038e005c12f81d502d62ec4543862e8137071c12f823b039619fc046408784be00e4249895f0395019e61a830e800f078c675800718da0012003c721000e00d60a0801703c6001415481530a16019c06483ad092e026c01a89230e8a0bec1cd8259020e0c7c1a2403583c6019c2488141002e00142858af7055200d4043809117f600ea043c03503c60c240a080050552142c00b815301922bdc4898087034a10b413881d103163fda0d2c0170a162bdc0a98dd5025e3cc404185f50cce0af417640878282005c28582a9000a054c6ea81e3061224740e882ab0c06062c48d83f5061500d60a080050552078c18480670922005c2858af702a600d401d8091034a021c20481b2834b050400b80050a162bdc0f1806709220aa40a98309006a00ec0d281a7084e0c2c1e482aa834b078c1848c0e806b005c01a406799d60c240a08017000a142c57b81530552019c1d88035806a06a40d28dd5123644fc80383f304e10ec600b850b15ee054c6e7812f19ae3752043c50b02a6005c14581a707ea0c2c6ea40678a16005c0a98af700ce246c14580871ba9019e285801702a603240e98259200e0fa421481d1085600ac0c583af00cd0eb62858141002e001457b812d076210a40a08005055212441d643b18282005c28582a9000a054c57b812d1baa0fdc1d6c03b15662fea184cceb0282001418490d7167211fc0e341118e9e097c2cb865d154e0cd408843a381c20bba05fc91d017e0e7630d890e817f244448e86030c1e246448d85931c8a05046758017000a0aa404a83a3017e0e721d1c4c91e6214b417740bf802e0f2405f80ae873b005c04a85931c8a046c68680bf161600aa1ccc4ad0dea362c547892d07de340c520438f85ca0bb2117c22f047a04da1c5c14b145504563ac811487133e644fa4385892a0b642d9437d81ce0b6c176420384060e6a1bcd0ad00750dde3ac825f02962aec5fc42ad957a097c15685d486e70a84152819704510d9636a8e9a846f27f401d828f046e0d9205fc14d017d09e634081a904aa17d435882790ba90dc60568e2b06da0c7c2eb837106ba0d6c5158e111b5e3b745c383850d590dc61b689fd0bae2f1c1b689fd09be0bdc00787d086db0f3c2ea436585ca0bf21b1c2dd05a600ea1afc26f1fc20bba1acc50515450cfe4158cc511cd013e4c281e7009e25d2074c6d1161203a20d7c6870da21cdc69f81af1aed0c46297853307450c3e1a0803a861333ac440814086071b6c05342fb8552346c67541879396078a067cab3019d01ee59c83f9002e1274211825b00f608440c386b100d6030451541c59c12071217cc57311990bce28c844485df14a448a42ed8a4a2452173d00f12290b967e3891485c71e9c48a42df887a245206dc0db12290386070891481cf039c48a42dd8b02245216dc57112290b662b6891485af15ac48a42d588822452169c57d12290b462218914859f10ec48a42cb8daa00341ff8e9a85931bd42184031858200c20cecd9b03390abe78981e280bf13f402f4185855e0612162c6f50ac10af637a8a1281eb0b0c07a40ab8a0a02aa15dc67f11f501be282806e856f194460f42b18daa368a155c71b03c50a7e022892284371a4c10d429b8f12086a14ccf0b04350a4675a81e6837727240dd4279875e1042138c3c90d3109be291891484db14ac48a424d8dee1c4a125c6b10d5a095c0f7422384463eaa0dfd13f037d06760158ce914723ea40ce4005800a3f7a0a0c00502810926002887481c700140714247800a2eba0abc00502ad08fe0028bf2846b001416b4233800a3d32114c00505b90896002875c84430014474421b800a267210bc0051299084e0028762841700142894207800a0b62101c00505b507c6002875a83df00143af41e7800a26ea0f2c00512c1073e0028516839b) (ReplayFast.packedGroup 6 0x13402c86f5000a12dc03788a9114e22bc3f38aa10fea1dfc593808304d20d3c180878d1f26445c14382e1043203348ca87a4810724c445b85fd051624ca037c05b01360094001803f009a34d202cc00510520912026c54d0aa22d4447f403f8136000c012804d007e1bdc68f89310bfa24ca026c04d0136000c27584c10022009403788a90fce2a8402c88f3128e01ae59e85fd11720a2c4a440598022001402c809b102a0f1c0128b2706062cfc49888b70c2e17f403588d5148624ca037c54d1839013604d8003102a0f1c27584c1004a076c008805b05da032c7b7804d1382036c0f0830f1fc612646ba82ff0cce242c37b8ccd1725000e008805b000a009404d840b0db622144418a57105a020c37a806f053a0c8c7ee8163044e000c492894104d20d5c6b784ad1a0620e43ce85b910261dc2001c2270e1a1bd44048797058a24ac6b784ad1a061fa400181290731020e008805b000a1b6c446884f110620b452b88850fea1f94012809b096e1bec0198245038e1aec35e803f122e1bdc323892b124a24c438384d10342060c17f80830a962e141438135027e392c02c8d53116d071e008805b000a1b6c44280251106295c3fa8033183906b6168824a8067411c37b854d069a002c82382ed069e4462012c92303c6026c01984eb00b600440d680248233016c48b40338066067a001c003074e317a019c05b0022001436d888314ae0a7437a8323044e20b444288ef1232244c2568bc302321fa454a803310e2280410986970ce604a62dc8128833f016c0cf41ad8a0a0d6426089ff00ea0c3a0cfca010426191c383812b13fd05fe4148c1c82c7071c4a2412b859e0bbc083c1ad01ce3ae204fc1a70be901be47c855b0489016e0f1805b077e06bc326841c80b7016c280809f00de1d3424e85b7029e11aa037c09f00b6140403781070a02004476d8359097e01d401583c7074a083c0358b71085a16342e0410786b20f7c7604105802223ba037c0ad07aa01bc33080e2813f2c6c02d850102fe015203fc6671052419202dc12b09fa016c3a6849d13d616dc082816280b7078c095805b11960aaa02dc9230022222c441805b14ae04ac27e809f004b13041418025020e0cac70f807e804b0e94634802500fd016e52b812b09fa004425f84c1078e0a0c17782ed05aa153416d803b00b6248c01f8c1c80b7016c4fe8ba682572c6c0f1812b033e33b427484bf00aa07643268d1d07ae041c01582050c66320c179419f825601540ec892305fe193400880070db6220c52b88850fea067c1f289fe833f1bd47f1849920ca35943338d29125504ae00880070db6220c52b812b03b2193402d8923007e3074832854d0cce0bb43178101040a0cf2095c011000e1b6c4418a570256016c491803f183a1534176826f05064422095c011000e1b6c4418a570e0a0e940958923007e30742a682ed047609ba095c3a301c2319478482ec80b727fc15e8a1f17722e241774011833e313c02d801103fe0c2c09541c793420d3c497412b833e313c00881e31e2a0b7c19482fb093236a410982490ca60b3c13782ef02563ae43164011833e313c17f81e305f6071c3908f0d00220cdc0ed890d122e22d448e888b027e220c446888f105a213c3bf837b122612b42ae8b8306210cde0cf805b038e0c2e7868054802300440e3c19f189e0ca40f182fb1b520b7c10981c703b60e5418582ce838f0b7c0cf832903c6071c49184991116220c52b8a71122d0c2e24c824986161b6a0e3c2df1b52084c0cf8c4f0ca60ca402d833b059e0d7c0e3826f05de1314260812b08a6073c6fb83631dae092216fc19f06760ce402f819f1636016c02a419f85be44ac0cf433585e618d20cfc33505be067c0048148866b0e9403c87070c8e36a416f821309fa1302191cd8b0e1e15444bd430f861e084c382430f954e1c1a185c88314ae0a7449142df83b21c1c3238054817f0b7c05f429d94e235944bd41ff80ee07fa07cc0f90055067e0068d9b074a01e415282a1031208a20b2c0bb0d0e162202dc64d033e05941948c4f053a016c07c4309839e13020ffc3d103fd0bee06c912b14be026a0c3c06d123104760c389cd042d046608e8118857b0af414182ef05da113c78442bd898213142ce844f04dd09c601584c1020e1c1a125c3c71a1908ee1d281d92215084616a826e804f00346158a2d004e0bca106c07915b2274c1eb83cf00563e340d3820c83e30b3c31941d1832e22cc26d41cb95120a820e3c2ef04de04ac5aa41b3863a02346bc90ef0076039c54b41ad81c2061461582e4834b2244316418585a218b20a6c08d059e3a44177826f02562dba0a3c2d521dd044e08891fd04dd02be27a8cd7015e1b540894141a04200ec16d826e819335e4704862d05aa0b4416790ef00760c7c5e2408d8d120322043c08d006e021a099c62d13ba0b3c015411186da2dec1c740ab802e380410881d480cf0b44177405781b60bb2003c14d123a0a7c0888593000e06140a0814d123a001412f80570cce05b202bc185000e243c0f1811100ce24840a080ab029a2474002825f11de33ac154805702660d2460188a700021824485891b21de0d7451586b1112211c4298826e80af078c6758005028e04d40c28007121e04442c980670e16053448e80ab0282015c60c803b145609e41258e2b093d)) (q (ReplayFast.packedGroup 6 0x17020bcc2db01cd05be019813f823a0e4a017c919005e026e14f89b8805f1b6c082813f11de2214441809b123a08c4019802f007f13a456886d50cea332c5848b4d1dde335c04984e2805f00044048a7f0bbe00cc017803d921e043c489402f81021fec29c8a570bbe127427e8423005e27840af8940805f177c31f87950ee621c43e0856901021c3c5478c1d122622fc0178673095a00f4231803e8137041409f809b0461059631b85270cea11340b1c7811035026e30a816500aa026c0b1888282cb00cc011890e82c7177c4c0815f810220b452b84ad0ab6362c54a892d151e2c3a0adc6370cea39ba09fc129123104d67bf88d68253185c469407b89fa127400b807b08560f44825411f85b6015a011c0230716286a08ec4fd071a3ff400c8a2b0aea132c5cc410f810220b452b84ad1aca362c49683e7044e2c3a055c081021d00ce01982aa810f02ac04341078c6e034633a80c8806700cc05dd027020902ae12f82cd015500ce01981e2815f03845e881068067246460d81e3008a244401980bb0f8e0e4c36a867516122d3405740bb923202ec08288ef000e19d4019892301021b6c4428a7f0ff62a8444180610eb20e4c0688dcb05fe2eea062c0810db6220c4168a57125a031205dc10511de246404080070db614d444288831542046453f87fb1246018648980810a8a3764245890c8067078c4888919017623bc08288b50daa020403080070db6221453f87e50ff6151c6be86c904ce2ca42e4803318de433208dc2d713bd02ee0f18911123223bc0038105116a046c36d88850a8e1f94412890d1ed202ea08dc535030e04663ac8675093a2e64619887d04ae00ac0a88c39070a012a082c003124102ee18980ba819b291c4924081800606da019c0610b99000e001865f00650136070909a8067078c0198c6d0005010e1e782e28067248c001811d055600cc0218119019a01347d880030102010c7244033809a00cc4cd8119193500ce01982ab067e2fd43268c750baa33cc34483d307922154179863280670aac00180cd0066020608d8080806704142a880070556193408c86f50db6220c52b80330e1d033648e8003019a047619981d905550336066804d0ff20474021890a823b0aac32680cd009a1fe461b86db1106295c37a811d0aa21c3c3338c74823b0134119892e8233047415540cd855604640668d9b00060ccc794811d1a92371a08cc04d0232001c15586db1106295c08e864d00062f8408f80431c92020604081d8823f000c37a83230cce2f6c174411d8c9a163c001411985562fd4679817917c6099c477818d05fe0762082c04d122d04061b180e784220bb4073803a81ff09bc17682eb1f95034e363838313f9033600183331c2d016e47b84a511f1013668780028073129c5eb40038072000c390852d0099000e48b8039000619341df403f81a6147a001c03f0072000c02d8720807f033401f8038819b06bc01c40a38da21a1c56c82b8807300e4051800300b7319c488403983c6000c01c864700b603340af80a312161fe45bd8e490baa0f243c1876705c60bb42a68923000a20a43ff40e382c209e46c040db8cea056a02dc05b03c5033601c86470256380c01c405b92461074051805b000a1b6c447877f1106295c44287f50072191c34b85df0cea18bc0eb80cd093203fc4868fe320ca036c5178de5043a242c88b88ee81b724bc53388fc819b00e432386750c5a0b3c0c281071af238244fe89ff05ee2a6c1c7405b883a00e4323867500b6340205dc0611d5a0eec14640a3963600e2037c11f05d900e6155806f0072001c06c8461023900e60f189231052028c07f82ab0c9a419460e86670a9a18b431780bb19e62f6c2d58d8100720bca05dc64d0c5e18b438382cf040a00ac08082ec81470aac32680a300dd026e278842d07f62afa037c4d303c5016e16790e2809b000c488404b85b600ea019c6670345004617182ec8007078c4868033000600441ea80ad0e461934071401180b62084001864d0066012c00888ef000a1b447f1806f0602026c5f18bb714ba1f943fa83ab07ae013204dc6d102c901be025871100b700cc02cc0451239013639086f90d0e02ec31782f303ae11dc15a82e08097000c00888ef000a193438382ff13fe0f5c0254033806601bc492801111e6001436d88850fca09a4001804d0cae1c1c17f809a8067000c0268657157a01bc02c803300b6032e4b286091365016e008800514d2016c10d85510dea334204dccbb050900ce03781050006004400286db110a00cc3f2893b19761e32019c01100b601640378003009a195c38380331702223c3bf809b05ba0d8c75c862f03be09c42778d6a81372e0417681010056083c5194033800a1b6c44288830fea295c0198797010724cc304892680df248c0088003000a01340cf81190db6220c52b86570dea154438786670e0e2f6c4ff406b84d605ba02cc01100b60014001804d171e05e4082806b00b21f64002893b125e1bd42a8817e80d7000c32b8e2b1d81016632b836d171e38ac056870716fe083c0808271162a19d41768ea119de17d2026c05b0006084c64840038006078a01fc0450859000e48c8003008a1e2a012c47505e5000e49181e3004a026c008805b000600fc026805900de251c69a88a9154201aa037c01100b6026c0128003007e) (ReplayFast.packedGroup 6 0x3fa000c00f009e3394000808503ca0124306822080030414007804f11de339406686db110a00040414049822a011c08f8766808f1914023400f83c6245c0828531009e003c0b68111053e0414027800f0192038c36d888314ae012436d888314ae22140e9800100c9038e0278e2b02fe1d9a064c00f01c62684064810707c6041c47e804f0bbe1a5c05689590db622144418001125e0574087897a82bb1b5410940e381c60412064c04f001e0574064816c82bb003c027816d009e02b412f815c82ff1b545728e2906c6015c01d40e3809e003c071816d82c2215456a40e3801e05b40278531019319d432280c901c62b520b6c25f001e013c056815d8cea05b2093c135000224a2007c917001e0446488853d020902d6057826d05a20b544fe9120801f078c00789228093050c05a400f922e003c3fc80491216013c36d81431106295c05ac1950cce19ec0b2854d0aa2039a024c923001e1fe448b804f0db602d44418a570092033205ac9330c162352024c5510c8a29c40b281c70692199c4ee81c503361dec61889fd06420bda007c04f037e050c0078049121204e447e88f902ba2fa2024c00f0db622143f28a7f037e013c0db810113422544000831302fe24ec298863702222dec1b6804905ca0bbc23b8127016a04c40ec8faa836f003c36d888314ae06fc0a1804f036e086e04b82138c8a1b241b689fc836f06dc0aec6670329003e0df8143009e0574484800f03a723cc47e813911e2419c0ba415d809e232c0ae8191821a182407d415d9246013c0df8143010e003e00988cb07ae0f3c4fe864503221d9c5bd8eb9001e3f940ae41bf91de06fc082416d8c8a05b20dfc04f043206fc04b87270026013a0dfc21b009e086412f86450026084c5bd836d07ae162c4fe831f0ece003c0df82f700360e040e9421b969e013a10cc1f31215084e32282ac81030df408b8ef9007643bc59881e904f60b447e6404f80b2078a001c003009d0106040804081af020406b421181020c52107c081125908160408a2e8403000c7af41ff810215fa0fbc081077107be0408dd883cf020454741db800610d20ecc00304c9075e001848c838f020445f41b780062c7a0dac0031fb106c60018342835f02046f241a3810234ea0d0c0811a8d067e0408df2831b020454a41838102322a0c0c081112d05fe04089e082fb020456e408b8102022a0b9c081153105be0408ab882cb02043874147800608920a1c00303dd04fe00181e68277000c4a741398006241a09ac00312e904ae00189b6821b000c4d841078006267a080c003137d03ee001896281d3000c4c240df80060d1a069c0810df9034600188ea8137000c49c406780ce02bc87782d30135007e0408a7f180a112c00088090fca220c4478aa114ae20b43bf8a471ada15fc1c389d90f32205c41e88510f86190c00f8e0503f615240a18289059103360578067028e0bba033c0a5015e0c7c17b806713f9016602c8918814b1924095409b85aa09b2037c6db00db057c44140598bfa005448d40478eb23ae435686af092a132a00ac9190c1e0052019c0030da208e41b380e8802b016400a402f8a62265a011c6d515a22c244fe8cd70076138c04981eb1e6500562c2809b123224740018047002a00bc4778033020a008c0f7806f00d9021e24c807b8db622145508001019901be04084b90db62214441800114ae019433a80d300de18dc5e888970746038417f90c080df06b433a82bb0266071470482ed1fca02d47d540658102411c60e4023806601bc1be8a2b00ca008c01f8bd107460b542c48d2f007625e4598406580660df4515807b09fa127403282d9007606a412a869115fe081c0e984151e1101be01988ef20ce01bc33a84991fc6021c2a682db05b22db409d803a810f09bc632883a80df01ec27e849d093201942a682db05b22db401d86371dad019603785ae8043000c040894f12723f64134830101ae2d1c3cb8a990082445c0558375043a11a43f0824f003e00840fb88410301011e0018081002a011c4d489a51f02225c001806503de0292023c5c100060054019802f11de177c25b808703de041405280d1008d029631b809d8cea18bc43e86af04560982043c08111de05fc03286170269019631b8393009b19d4317849d021a1ac406f8200804719d404681851af23824025838e802b2464032802f11de041448e80230066097c00a84b902ca1b6c4428a7f009a15ba00ac08100461b6c4428a7f0ff602742a0806d01021b6c4428a7f000205bc37e831b111a1edc4418a57036a102c043801501021d1c45a8713151e029204ec91700472474019802300d90196019802f11de12dc07d89a511c604fc3fc8931020e0e4c3108d1f000602044cb89a912fa3d2c5f486db112e2214441888d06320c6c3f28a57105a213c547854102021da43b98b1d09621eac695806502722abc233809d09a90406040882d14ae24b485440fb8b8203ec068cd1f0725013606881010c922f441ad81e9009905be31b80d1121503ee0b787f9005e23bc2ef8033096e05fc0c180478c2a020436d888514fe1bf407d87fb110620b452b885f0c2e237447080470a821da440881730ba21afc2dd83ee82e702040be85c9050231e2023c0fb089206c43c88555101a011c0b941838c6e19d406490ec82ff000c148416f82de))) (q (q (ReplayFast.packedGroup 6 0x54419880790212131413a804280b712d400040598c8a061478f403d807a303a027c40511cd00f6000841d0166234c305891a8073020c4ae862111c900de29b891c80670004160819715fa01e467081d0805b000427e8148804725ec4b584a90045007e0008193031203e2007c30502ea2662003cf15000100162ab8799031d00060f188ef020a001c00280010072007c016861d0c36248c52e8721007a0004003800f0a6a236c0198952805b00b46b4401f800e001452e801f007200dc0038a7f000a060c36d8883154201844884039800e001402c803d015a016a01bc0390626001c002800112e2260436d85450a7a06044428883111e2a842a387e514ae07bc3bf80f70156122c1a88036808f0c34390403d807a078a01cc007121900de10881fb0f3203ac56440358c9e0b3c08b814080432e9c045401585ae02540c5400783c6001c02782530079001e082800711de248c01e8015003e000401080ad09a5008601e80210bbe00d401c86db0ab622144418037122229fc52b882d031a011c0f3820f13b1008601e804f01020082011c5470189007e003806b003e008c30e88d2804700f40278535122213a417c8023004101ae01e804f0236016a027c04f0209017629883e2809f001c027805b873a007a027c917007a005405681b88093068c4ec85410f1d011e0c1854521b101062b28357049900f65fa801e805b14d44b8401f923a00060038000801f14d40164001808a0002001cac117ba00aa000c923001e007c00185df00021a5c0f180378db601b401ac05b01d100b609388f6801f013c001816d005a013c00180ad003e177c000800f0d2e021414f81e3111600f4441402d8006013c715800f0eb2011c0a5802d006a0ddc1ae807a806b013c00780b7000500b67158501005a41343b3402d8a0202b400e802d02f60db45ca805c803f013c00780030002010436a84e915a2007c2bb84e30242024c8388e7b0bad007e5f186d515ca0a3c2748ad11fd633b2001c1e30002003c2c9804f0b8a1a5c01a803700060644024806b082e14d43dc801f12ed01ae065869700d601bc4bf406b80d612dc2c985c50d2e007e36d801f0c122552035c9490c1224f2001c037006a0004007804f19ca02fc672800318760402001cce50072026c086813b01d204d42ad8ea702fa000c03a835106a60fac2f2879d00d6068204dcce50f72339420b853519ca164c2e28697014d00de01b800100830c34082403791de246c04d8083001e0104274809b0aee00dc01a8105009e243418981810c6e34742608b7b19263fdc27040418082000406481390dc6003c067804e8193246c064809b0105033e27486451d72033c7048ced1dca06ac7f240cf9d722772064c91b013600d4000800f020a032429a860912a5032602784e9121a0c4c0c086371a3a130425f8b7b1fca0f5c3b340bf8dc604e204dc001020a003c0278ce50619016e29a8966806b000402d8191061a00d4020821b009d00d6020800f008e15dc01a804f06ee052c3ac85b306ba052c3ac849b00f70c7c10140358aee052c3ac8034808f003c023804e80b7003c027805b021a19144e3860b01a101d636d8a5902c9016e007804f19ca010400080470f72003c02783770a6a339430588da8083078c0828021843223ba000c1e3009e0004007802106fa010403a801b1456016c03d803b040e05b4043c1a9117501ee24a82d901360bb471580e1041200aa03ac16d015a01d401d864504f101d675982d9017e069c1c7404186fa01d403d80c9145600ec043805b0082026c06780e10746162469786c70bea25e40b882fc819f2b0409b822f045a094411586c701be0bd2064c2d901370bb413780e10711021e0208087007606a413c8daf158234bc1d1408785b2044c17680e1158101ee03a805b02da142c24e8b39002e0fe4215803b035209e412a85d302ad016e1be87591456016c0a8807a80b71d64515805b00f72b0435686af0936097202dc75906420e141bc40418daa2b9402082cb06fa033c11b404195ca1b54714807a8043008402d8100804323bc00085df001e1a5c06480e3010e04ec074809b036a008406b8797168e07fc0b98041222e090c0d740759c56140401684c10bae09dc03a8cc281c7003c00080c90d2e046c04380210c4203ea043c00f0002021c064c04f016f0584322834b02b10006007804f00021914691808a814f259c00f86da8117045c03dc1790075007e00f888480030004491405b921207cc49d400183c6000408282190093240430488f480030124000800f0d2e01ec02d8139027604d404d81b50db60c0406b88850f2e2d1c3f287f50115016e833821911ee240447988f111f2016c1a786db062e0604441888f14ae1dfc0b481fd018901ee0278759093a011c0a582db0b650126000804f0b8a1a5c024810520ce01ec47b88f311e20d3c36d8317111e06042a2877f060d01ee10c810480930004027800f0092191467c801280931d6416b90d48003003c027800100f6248c024813f042e013c053890b04d20d3c2178a8a80f7003c0278ce50196003c027804900f5020e305860911b10126024837d0c8a3ae404b81851f99012667284e919da0b5c064804901062e5405b40c989d20b5c07f4085805a2dec13b407b80021264477807b0209020e56081031cf5012627482d704ee) (ReplayFast.packedGroup 6 0x2b32036c67f091e1ac2020cd1f0021001e0088009055201040038001011e1b54335806c811f1b54048808f145617c2036c009055202140368104810b00040d3858680db2b9436a8aeb0daa01b41ff84e700ba0b72036c00122a23eac02e82e680230004004801100da2732030c001001203644e6835500af44ac0c3404b85b2012a026c001146e443c8808fa7047a397a017c0c70122026412b802f0741010600084f502a603c4017c3a9146d00460088001001230dc131803880230004059841c801f00041608836801702840004009820a01040058009001e1c8402686db110a29fc05180a6801f013401786db00220024007800b009a00bc36d888314ae221453f8041028e015c049808500c22f9c2a6826f00020b3c8d68f990b6616b48d891070399015e000800b0c6e2b6401786db111e1dfc0208056812701043bb80b0811b050c673832c80af126402b404d8002002c055863719c201e426283cf0ba6366c0264041813e0024129802f011a1b6c00880ab013e0234017800b0012018436d8885110629fc0348041012501a60008ce1066201a405040ab800200bc005800f15b20cfa030c00105ae2f8c030826e814718dc0518000813f023405d409381de24d2046c001001e00bc00580091b920cfa017c00b001e00bc004406f92a6188446d4043881a0d9201fc00115b202840cb83611a722b0201bc0011c5628dc05b802b00f209d46e48043098a072c26083cf0586366c17181cf1f5613641b2402f816e19d40b08ad5002633bc6c080db166e17d2005c00f00aa00bc0058037008a0a7c24c8a6914ae0a5201bc037061a002a01bc009005e003c1c980010daa011433a803f15ca1f145a682b102862d7c6cd8f8d038606f4151402f805e003c02a402f8002002c00780370c922f4451b802f07260004894805c806f00240078063072500be007800900be0e4a00fc00117a21b5433a8e2915ca2d341588d95007633a413e400b801e01540078393000200dc00486750e42003c14f801f005e002c36d888314ae2f9c2a6816b00de18dc5e8818105fe0bb48aa80fd039a39ea037c675011a18b40c28d2f013e11940d4803b05ce0bb200fc0010cea007c5e8864b00f213146c68c07075e33bc232401f8002007c33a862d0c5e06146978d9b013e11947c681a9195e33ba01bc00f0726000401b800f00120034160825f089a28dc031864b00de006c7938f2119de28a4168819c80df000412f80d5204d018e33a81a4801b000433a805f00c619245e8864b146e01e47518309022e13143ac8e9502a2301c00681ed166a425a031c00100de18bc0c28e0d1b3628e403c80b91f19017e000867500e2069201bc01f001100be00086d50cea38a45a68ccb05623bbc6cd809305ce088a00fc0010daa19d460882b11f5d003e004802f001e000436887210d0e0adc5ed85f30be233bc1fc83f50669003e007801f093200dc36d888f0efe015e0eb82ae806f000400f802f00ae2b62017c00f0e35007e004801f0e42094c118401f801e002401b801f015a00ba00fc037001e007c017c0110db5007e000801f001e00bc0044037806e003c36d8885110629fc06080090236409a01bc001003e003c00480ad005f01c42e0401f8156007c36d800f002330ec01b8010803f003c00480ad0b8200040558009005e13f403186c71b362c6402f83f5049617c400f832f04b218ac10a40638002018c1c8402f801202b4007891d0c1e00ba055c0090156003c36d8883110a29fc813811b0183242c020c041124502fe0c9819c81570004004800f015a06b46cd806f07221702037c0290299003e022806f001e015e31b80aa809b329c0c0400f8012015c037804d001d02de311800080af015c31b806f0157075c0c040a783b614d435c40958002127428582c7002e2ce4790857507ea029c8a880c080af02ac037800f093a002468f829f0db6220c52b8be70a9a015c52b809480af149c12d8675011a18b405382cf00ae00aa055c06f001e0024055800109fa2c645e8804c8157002404d800e814f28ac76a803a8137127427e8423005a00046cd80ad034e0624031817703c210e204ac1db0a6a25dc4948d4d12cd02167b9893a80df0024037800e81071d640a582db048d02060008a1b07164402037c065061a0462032c001023a01c44e3400f808a003a005c6db110a29fc05886371106295c032888f0efe12640a180090cea1abc14f824117ce3104005400f801e01bc36d888314ae126414f891702de244a032c0651275003e007902680df347c004400f80020024056891900a604a2004c1050012011c007400980de003c0008009096501be037842c80ff417c000406f808a003a035c2630001003e0828923007a003c0358933135a14dc36d406b800200f4007841d1816016629a81ba807b246c20e800115ae182c46940118a6a24a2007c91b01ca248c48d800f012e00f420e807f00b20002007c00f007a126420e864510520b5c264859320ca2f9c0b986670ce20614317862d0ace0b3c16a810b00763b140ef80110055003e0358201007a01ac007860b00de01ee46d853d11c101d656b800080df0004036cad7083901ae000806b083a339456b803880d7248c20e8b4f000200f406e800f9266003c4a4404194ae244c488804103de03cc48e406185a2366a021c05b0002)) (q (ReplayFast.packedGroup 6 0x107400380770025005620e8015021a180c305812b00ea034200ac021007a06ec29a802b083a001c04f8015006d00ae01e8021037614f414d40298012001c04f86450f062e8c041802b04520282001c00700a6014400140218042004a011c06900b5004e009841c8043107400380770072232c0204017800e14d400b400f800e01dc02680551c5602dc015804b00d20dc41b4805e800b01940048007001e004c01682290052001401a8083005603840104005911a213c4418a57123a3d040fb819f0046068c1028005027a0122016c0550126193c670808301c200960198ba70059004e003800900aa026402880690155003e03a8645002e050c04e400180aa003c0b086450cea05c400980010c5a17d45ed89d500490196003804b80aa2f8a014c029009601e2027c047012607e45608069011100fe01f808a8063001c066801080430154010402d81ce0bbc54d82cf011d009e33a84fd005a15d40134011800e0044027401d800e013400480550122097c038806d006243bc3ac801d05ed00162a08004809f015405280af0106025470680868083025c0198006807f0d6c0f480a2803b2e740354011800e002402a8017011a02940578083012200ac17b806923dd00260828009061a01fc00e4009803a00240088007007e170419f8731110a29fc027863701a60bfc0208ce0809f17542eb83d30096020c015804181c201940a78108807f00440038055008202a4155400d801a013a00ed027002200fc00e833e807f001c02a8041015200fa008c045002100060d980008163083400040ab86e60002018c031000102a641b8000814f02f400040a382ce0002050c1f50001027e15b800081330dfc0004095991e0002038c0710001024e56c800081230e44000408f8eea0002046d0e9000102267d18000810f08d400040839b82000203ccdc3000101de5d0800080e7274c000406b959a0002034c07900010196039800080c32794000405f854a000202bc2a100010156139800080a70c940004051864e0002026c31d0001012e0cc8000808f065c000404385820002020c2c7000100fe02b8000807719140464037812e00ce5a58000803f165446d401da2560002008c105003a00440918000803b08c40084017800209cc05782ef01160b3c0e440118012002e0008007015e00440008007015e09cc0058c8f174e2a5c54d836b04da04b431582d10c5200bc099401183d631a46e0864903e1002e0008007014a3702004c001000e09cc18e800910b2002c131833e8017000400482c3000e0f0c139831d054203b48a883cd0cb21752004c0010012098c0ee4009801201ac1c940098002001c02882f10002097c13990e9089a27ca003c0090016001c06c400b8012002c61b8007820a001c390830d00fe0042005c1050016011c003400b8066001c0058253002d002e005842c802f0414008c4fb000d002e02280078012002c4e6800b00120364000800b00120aa449181050022005c003819708c220dc56c89d3057e1b1c31b8f990be217dc33381a920ca229c53f80b1014e012c1374007800e0aaa00bc00b00c100460008007123a10b4230839c801b180c776400b8016002461b8007001601ac19f400b800e0034005871a801b0004006800700a2005c0088000802f001c02a400d800e0034600800104c60282008c06915b100362168007800200241548011000e273406c8499124604140068017106e2b644e981970d8e366c31b8ac1075e0554153814f0be20bfc5b6854d0d41005e0048007002200344e680d9030e000489c8bd1012900360008009000e041449189cd0022050c00680170e8e01840c38be715b2229c31b8a7f0161005e0068009139a036433a80010daa0ac45a68d9b22a2005c0d88f86802f058c00f86ac801b000400489cd020a0364154828b2256005c3a380871e422f345f381ed114e29fc05886371629001e000801100120aa4003801d186e098c00680f502a600dc05b8dbf007619fc515803f093619642ea823f079a04bc8a88088807f00040a9890300562b1c039808880771d6401d849b0cb21ab201dc0011b7e02dc48189f316ea1b1c2f940378002002400e8c3704c60e4a006c001003a002461b8263020a00440038917017600342988036801b14c4006401d8002001c00880090552097c00e8759007e041401d801b01521ad435b8a2b009a01c40a581cd075100ee0ad80811436019417f86671456034c01d8082807f00043ac825f00a203d444080f1146e126c5de8a2b026208fa00ec011003a041448b805f037100ee570872c803b0004008800700120aa4131801d041619d4000825f089a28dc01d803f07ea332c2fa81c116cd00fe000825f089a28dc042803f008217c43e2841903821ac41538ce917a101060008a37017e2d9a01dc00104be113451b803f1e4e021c5e6857519de00ec015814514da01041fa862f07ba1a9c215404188521a9c58a402f941e000200ec0530001001e00080090552001c61b8263003a01043ac815309ea00ba020c0010012001c00882a9008236fc0214041800200240038c3704c6004405d800100120aa461b807709de355475180c318ca28ac61440078012001c00882a904be010400d808703aa00040478be305262c3409681211599023e00086d517c6366c1498ae507fe00ec2738627024a) (q (ReplayFast.packedGroup 4 0x3c29a87210012002c00382970006003436d80050001001e0078535000e00fc00840018002002c23e827e801f0004007800b073d0046000800b001e0a6448e853d16f900060078003000e000439082b300b900060088013002e002c0068001002202dc01d4013801e002c0374001800e00340008002802300340058003000e0004014400f801a002c0018009000e0154056833f1c56008c0418057001e08a2006c00b0b82003400f801700f6185c7a3400d801617041c98003001200640038031004e08c2005c003000e01545028009000e002c03b8047012601cc22b80830112003403e830d0025003600380470006024c039845701120024056801b0161002e1558075008a002c00689110a5a005c48b400b8016003448880110a6a002402180070006006c7938085009a015403380af00c602d4030809517a2208c3148c2108fe0ed40174011800e01340018081204e003600880150006001c02a8be300190056008853100290036004800d0d2e000c2ef829f1116220c0af89190c2a255200ac0030136245a008c00d0021004e02a8024801b0074001c009000e015420e80150e42003408686030c16182409580d101f6013c02381350006017c03e852d174e041c64f821f0e821274053400d802a004c022800c80270054390803d00b2) (ReplayFast.packedGroup 0 0x1e3020a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h46 h52 h53 h58 h59 h64 h91 h105 h113 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u117 := (R (R (R Z4072 u27 27) u53 53) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1086 70),Z1789,(R u52 Z2651 52)⟩,⟨⟨(R Z472 u66 66),Z3854,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1274,Z2005,Z2839⟩,⟨⟨(R u70 Z667 70),Z4057,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1482,Z2262,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z860,Z4128,Z860,Z860⟩,Z1620,Z2421,Z3341⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3696,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1126 7),Z1840,(R u52 Z2667 52)⟩,⟨⟨Z539,Z3879,Z539,Z539⟩,(R Z1318 u122 122),(R Z2060 u72 72),Z2887⟩,⟨⟨(R u71 Z717 71),(R (R Z4075 u27 27) u91 91),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1510,Z2317,Z3247⟩,⟨⟨Z898,Z4146,Z898,Z898⟩,Z1639,Z2469,Z3388⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3749,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,(R u117 Z1892 117),Z2771⟩,⟨⟨Z575,Z4023,Z575,Z575⟩,Z1412,(R (R (R Z2166 u105 105) u110 110) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R Z760 u8 8),Z4092,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1530,(R u46 Z2343 46),Z3298⟩,⟨Z980,(R Z1715 u2 2),(R u57 Z2503 57),Z3446⟩⟩,⟨⟨⟨Z437,Z3778,Z437,Z437⟩,(R Z1210 u72 72),(R u7 Z1968 7),Z2796⟩,⟨⟨Z616,Z4040,Z616,Z616⟩,Z1450,(R Z2218 u105 105),Z3088⟩,⟨⟨(R u1 Z802 1),Z4110,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1569,Z2398,Z3314⟩,⟨(R u117 Z1037 117),Z1746,(R u52 Z2595 52),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),(R Z1798 u67 67),(R u52 Z2655 52)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3861,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R Z1293 u58 58),(R Z2033 u8 8),(R u117 Z2844 117)⟩,⟨⟨(R Z682 u110 110),Z4062,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1487,Z2266,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z873,Z4132,Z873,Z873⟩,Z1625,Z2427,Z3357⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3713,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1132,(R Z1850 u116 116),(R u117 Z2736 117)⟩,⟨⟨Z554,Z3883,Z554,Z554⟩,Z1375,(R u57 Z2072 57),Z2900⟩,⟨⟨(R u71 Z726 71),Z4079,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1514,(R (R (R Z2327 u105 105) u110 110) u125 125),(R Z3258 u125 125)⟩,⟨⟨Z931,Z4151,Z931,Z931⟩,(R u1 Z1655 1),Z2479,Z3415⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3758,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1176,(R u46 (R u6 Z1923 6) 46),(R u117 Z2782 117)⟩,⟨⟨Z579,Z4028,Z579,Z579⟩,Z1416,Z2170,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125)⟩,⟨⟨Z772,Z4096,Z772,Z772⟩,Z1534,(R u46 Z2351 46),Z3302⟩,⟨Z994,Z1722,(R u52 Z2545 52),Z3489⟩⟩,⟨⟨⟨Z450,Z3811,Z450,Z450⟩,(R u57 Z1223 57),(R u7 Z1978 7),Z2811⟩,⟨⟨Z625,Z4045,Z625,Z625⟩,Z1454,Z2250,(R Z3101 u122 122)⟩,⟨⟨(R u1 Z811 1),Z4114,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1581 u91 91),Z2406,Z3318⟩,⟨(R u117 Z1045 117),Z1754,Z2637,Z3568⟩⟩⟩,⟨⟨⟨⟨Z161,Z3642,Z161,Z161⟩,(R u70 Z1102 70),Z1826,(R u52 Z2659 52)⟩,⟨⟨Z507,Z3866,Z507,Z507⟩,Z1298,Z2042,Z2849⟩,⟨⟨(R u7 Z695 7),(R (R Z4066 u27 27) u91 91),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,Z2271,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z880,Z4137,Z880,Z880⟩,Z1629,Z2434,Z3375⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3719,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1146 71),(R (R Z1875 u5 5) u53 53),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z561,Z4015,Z561,Z561⟩,Z1389,(R u57 Z2080 57),(R Z2908 u116 116)⟩,⟨⟨(R u71 Z732 71),Z4083,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1519,(R u46 Z2332 46),(R Z3263 u125 125)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4156,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u65 Z1673 65),(R Z2484 u110 110),Z3432⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3763,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1193,(R u70 Z1941 70),(R u117 Z2786 117)⟩,⟨⟨Z599,Z4032,Z599,Z599⟩,Z1420,(R (R Z2193 u44 44) u59 59),(R u121 Z3036 121)⟩,⟨⟨Z781,Z4101,Z781,Z781⟩,Z1543,Z2385,Z3306⟩,⟨(R Z1001 u116 116),Z1730,(R Z2566 u58 58),Z3512⟩⟩,⟨⟨⟨Z457,Z3824,Z457,Z457⟩,(R u57 Z1235 57),(R u71 Z1993 71),Z2824⟩,⟨⟨(R u6 Z638 6),Z4049,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1468,Z2254,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z830 65),Z4119,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1601,Z2412,Z3324⟩,⟨(R u6 Z1060 6),Z1773,(R (R Z2641 u113 113) u116 116),Z3585⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3670,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1113 7),Z1832,(R u52 Z2663 52)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3875,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1307,Z2049,(R u52 Z2860 52)⟩,⟨⟨(R u7 Z703 7),(R (R Z4070 u27 27) u91 91),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,Z2276,(R Z3237 u59 59)⟩,⟨⟨Z889,Z4141,Z889,Z889⟩,Z1635,(R (R Z2460 u44 44) u64 64),Z3382⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3735,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R u117 Z1884 117),Z2764⟩,⟨⟨Z567,Z4019,Z567,Z567⟩,Z1393,(R u46 Z2124 46),(R u57 Z2923 57)⟩,⟨⟨Z746,Z4088,Z746,Z746⟩,Z1525,(R u46 Z2339 46),Z3294⟩,⟨⟨(R u52 Z966 52),Z4164,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1695,(R u57 Z2490 57),Z3439⟩⟩,⟨⟨⟨Z421,Z3769,Z421,Z421⟩,Z1200,(R Z1952 u110 110),Z2791⟩,⟨⟨Z609,Z4036,Z609,Z609⟩,(R Z1424 u91 91),Z2205,Z3052⟩,⟨⟨(R Z789 u72 72),Z4105,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1555 u27 27),Z2392,Z3310⟩,⟨Z1009,(R Z1741 u66 66),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3522⟩⟩,⟨⟨⟨Z466,Z3835,Z466,Z466⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R u117 Z2835 117)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4053,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1478 u125 125),Z2258,(R u57 Z3124 57)⟩,⟨⟨Z845,Z4123,Z845,Z845⟩,(R Z1612 u64 64),Z2416,Z3333⟩,⟨(R u6 Z1073 6),Z1778,(R Z2646 u113 113),Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1089 70),(R Z1794 u67 67),(R u52 Z2652 52)⟩,⟨⟨Z474,Z3858,Z474,Z474⟩,Z1286,Z2011,Z2840⟩,⟨⟨(R u70 Z670 70),Z4059,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1483,Z2263,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z863,Z4129,Z863,Z863⟩,Z1621,Z2422,Z3351⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3707,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1127 7),(R Z1846 u116 116),(R u52 Z2673 52)⟩,⟨⟨(R Z550 u44 44),Z3880,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1319 u122 122),(R Z2061 u72 72),Z2888⟩,⟨⟨(R u71 Z720 71),(R (R Z4076 u27 27) u91 91),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1511,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3255⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4147,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u1 Z1644 1),Z2470,Z3390⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3752,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1168,(R u117 Z1895 117),(R Z2776 u53 53)⟩,⟨⟨Z576,Z4024,Z576,Z576⟩,Z1413,(R (R Z2167 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R Z761 u8 8),Z4093,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1531,(R u46 Z2345 46),Z3299⟩,⟨Z982,(R Z1716 u2 2),(R Z2511 u53 53),Z3469⟩⟩,⟨⟨⟨Z440,Z3787,Z440,Z440⟩,(R Z1212 u72 72),(R u7 Z1974 7),Z2797⟩,⟨⟨Z618,Z4041,Z618,Z618⟩,Z1451,(R Z2219 u105 105),Z3097⟩,⟨⟨(R u1 Z804 1),Z4111,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1570,Z2399,Z3315⟩,⟨(R u117 Z1039 117),Z1747,(R u52 Z2597 52),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3623,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),Z1799,(R u52 Z2656 52)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3862,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R Z1294 u58 58),(R Z2034 u8 8),(R u117 Z2845 117)⟩,⟨⟨Z686,(R (R Z4063 u27 27) u91 91),Z686,Z686⟩,Z1488,Z2267,Z3211⟩,⟨⟨Z875,Z4133,Z875,Z875⟩,Z1626,Z2430,Z3359⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3715,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1139 71),(R Z1851 u116 116),(R u117 Z2742 117)⟩,⟨⟨Z557,Z3884,Z557,Z557⟩,Z1386,(R u57 Z2074 57),Z2905⟩,⟨⟨(R u71 Z727 71),Z4080,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1516,(R (R Z2328 u105 105) u125 125),(R Z3259 u125 125)⟩,⟨⟨Z937,Z4152,Z937,Z937⟩,(R u1 Z1656 1),Z2481,Z3417⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3759,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1178,(R u46 (R u6 Z1925 6) 46),(R u117 Z2783 117)⟩,⟨⟨Z580,Z4029,Z580,Z580⟩,Z1417,Z2181,(R u121 Z3026 121)⟩,⟨⟨Z775,Z4098,Z775,Z775⟩,Z1536,(R u46 Z2354 46),Z3303⟩,⟨Z998,Z1724,Z2548,Z3491⟩⟩,⟨⟨⟨Z451,Z3816,Z451,Z451⟩,(R u57 Z1225 57),Z1979,Z2814⟩,⟨⟨(R Z627 u69 69),Z4046,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1459,Z2251,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u65 Z821 65),Z4115,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1585 u91 91),Z2409,Z3319⟩,⟨(R u117 Z1048 117),Z1760,Z2638,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3645,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1103 70),Z1827,(R u52 Z2660 52)⟩,⟨⟨Z513,Z3868,Z513,Z513⟩,Z1300,Z2043,Z2850⟩,⟨⟨(R u7 Z697 7),(R (R Z4067 u27 27) u91 91),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1494,Z2272,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z882,Z4138,Z882,Z882⟩,Z1630,Z2435,Z3376⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3721,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1148 71),(R (R Z1876 u5 5) u53 53),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z564,Z4016,Z564,Z564⟩,Z1390,(R u57 Z2081 57),Z2909⟩,⟨⟨Z735,Z4084,Z735,Z735⟩,Z1520,(R u46 Z2333 46),Z3291⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4157,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u65 Z1679 65),(R Z2485 u110 110),Z3433⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3764,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1194,(R u70 Z1944 70),(R u117 Z2787 117)⟩,⟨⟨(R Z601 u5 5),(R (R Z4033 u27 27) u91 91),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1421,(R (R Z2194 u44 44) u59 59),(R u121 Z3037 121)⟩,⟨⟨Z784,Z4102,Z784,Z784⟩,Z1544,Z2387,Z3307⟩,⟨(R Z1002 u116 116),Z1731,Z2586,Z3517⟩⟩,⟨⟨⟨Z459,Z3829,Z459,Z459⟩,(R u121 Z1249 121),(R u71 Z1994 71),(R Z2829 u53 53)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4050,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1471,Z2255,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z832 65),Z4120,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1609 u64 64),Z2413,Z3327⟩,⟨(R u6 Z1063 6),Z1774,(R (R Z2642 u113 113) u116 116),Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3684,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1116 7),Z1834,(R u52 Z2664 52)⟩,⟨⟨Z527,Z3876,Z527,Z527⟩,Z1309,Z2051,Z2862⟩,⟨⟨(R u7 Z704 7),(R (R Z4071 u27 27) u91 91),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,(R u46 Z2280 46),Z3243⟩,⟨⟨(R Z892 u66 66),Z4143,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1636,Z2466,Z3384⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3742,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1155 71),(R u117 Z1886 117),Z2767⟩,⟨⟨Z568,Z4020,Z568,Z568⟩,Z1394,(R (R Z2141 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨Z749,Z4089,Z749,Z749⟩,Z1526,(R u46 Z2340 46),Z3295⟩,⟨⟨Z972,Z4165,Z972,Z972⟩,Z1701,(R u57 Z2496 57),Z3441⟩⟩,⟨⟨⟨Z424,Z3771,Z424,Z424⟩,Z1202,Z1958,Z2792⟩,⟨⟨Z610,Z4037,Z610,Z610⟩,(R Z1425 u91 91),Z2214,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z790 u72 72),Z4106,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1562,Z2394,Z3311⟩,⟨Z1015,(R Z1742 u66 66),(R (R Z2592 u113 113) u122 122),Z3524⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3837,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1261 121),(R u71 Z2002 71),(R u117 Z2836 117)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4054,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1479 u125 125),Z2259,Z3158⟩,⟨⟨Z847,Z4124,Z847,Z847⟩,(R Z1613 u64 64),Z2418,Z3335⟩,⟨(R u6 Z1076 6),Z1780,(R u52 Z2648 52),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3616,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1091 70),(R Z1795 u67 67),(R u52 Z2653 52)⟩,⟨⟨Z478,Z3859,Z478,Z478⟩,(R Z1291 u58 58),Z2016,Z2841⟩,⟨⟨(R u70 Z673 70),Z4060,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1485,Z2264,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z868 u2 2),Z4130,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1622,Z2424,Z3352⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3708,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R Z1848 u116 116),(R u117 Z2729 117)⟩,⟨⟨(R Z552 u44 44),Z3881,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1320 u122 122),(R u57 Z2067 57),Z2893⟩,⟨⟨(R u71 Z721 71),Z4077,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3256⟩,⟨⟨Z925,Z4149,Z925,Z925⟩,(R u1 Z1650 1),Z2471,Z3412⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3756,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1172,(R Z1900 u69 69),(R u117 Z2780 117)⟩,⟨⟨Z577,Z4025,Z577,Z577⟩,Z1414,(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z768,Z4094,Z768,Z768⟩,Z1532,(R u46 Z2346 46),Z3300⟩,⟨Z985,Z1720,Z2541,Z3470⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3789,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1213 u72 72),(R u7 Z1976 7),Z2805⟩,⟨⟨Z619,Z4042,Z619,Z619⟩,Z1452,(R Z2220 u105 105),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u1 Z806 1),Z4112,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1575,Z2401,Z3316⟩,⟨Z1041,Z1748,Z2606,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1099 70),(R u52 Z1802 52),(R u52 Z2657 52)⟩,⟨⟨Z501,Z3863,Z501,Z501⟩,(R Z1295 u58 58),Z2038,(R u117 Z2846 117)⟩,⟨⟨(R u7 Z688 7),(R (R Z4064 u27 27) u91 91),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1490,Z2268,Z3231⟩,⟨⟨Z876,Z4134,Z876,Z876⟩,Z1627,Z2432,Z3372⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3716,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),Z1852,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z559,Z3885,Z559,Z559⟩,Z1387,(R u57 Z2076 57),(R Z2906 u116 116)⟩,⟨⟨(R u71 Z729 71),Z4081,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1517,(R u46 Z2330 46),(R Z3260 u125 125)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4154,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1661,(R Z2482 u110 110),Z3424⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3760,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1181,(R u70 Z1935 70),(R u117 Z2784 117)⟩,⟨⟨Z590,Z4030,Z590,Z590⟩,Z1418,Z2183,(R u121 Z3027 121)⟩,⟨⟨Z777,Z4099,Z777,Z777⟩,Z1537,Z2382,Z3304⟩,⟨(R Z999 u116 116),Z1725,(R u52 Z2557 52),Z3495⟩⟩,⟨⟨⟨Z453,Z3817,Z453,Z453⟩,(R u57 Z1226 57),(R u71 Z1988 71),Z2815⟩,⟨⟨Z633,Z4047,Z633,Z633⟩,Z1462,Z2252,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u65 Z824 65),Z4116,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1586 u91 91),Z2410,Z3320⟩,⟨(R Z1051 u69 69),Z1763,Z2639,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3654,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1105,Z1829,(R u52 Z2661 52)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3873,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1303,Z2045,Z2857⟩,⟨⟨(R u7 Z700 7),(R (R Z4068 u27 27) u91 91),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1496,Z2273,(R Z3235 u64 64)⟩,⟨⟨Z884,Z4139,Z884,Z884⟩,Z1633,(R u46 Z2437 46),Z3378⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3722,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z1880,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z565,(R (R Z4017 u27 27) u91 91),Z565,Z565⟩,Z1391,(R u57 Z2083 57),(R Z2910 u116 116)⟩,⟨⟨Z739,Z4086,Z739,Z739⟩,Z1522,(R u46 Z2335 46),Z3292⟩,⟨⟨Z951,Z4162,Z951,Z951⟩,(R (R Z1687 u105 105) u113 113),Z2486,Z3434⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3765,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1196,(R u70 Z1947 70),(R u117 Z2788 117)⟩,⟨⟨(R Z602 u5 5),Z4034,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1422 u91 91),(R (R Z2195 u44 44) u59 59),(R u121 Z3039 121)⟩,⟨⟨(R Z786 u72 72),Z4103,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1549,Z2388,Z3308⟩,⟨(R Z1003 u116 116),Z1733,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3519⟩⟩,⟨⟨⟨Z460,Z3830,Z460,Z460⟩,(R u121 Z1251 121),(R u71 Z1997 71),(R u117 Z2833 117)⟩,⟨⟨(R u6 Z644 6),Z4051,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1476 u125 125),Z2256,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z835 65),Z4121,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1610 u64 64),Z2414,Z3328⟩,⟨(R u6 Z1067 6),Z1775,(R (R Z2643 u113 113) u116 116),Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3689,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1120 7),Z1836,(R u52 Z2665 52)⟩,⟨⟨Z528,Z3877,Z528,Z528⟩,Z1312,Z2054,(R u52 Z2871 52)⟩,⟨⟨(R u7 Z706 7),(R (R Z4073 u27 27) u91 91),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1508,(R u46 Z2283 46),Z3244⟩,⟨⟨(R Z894 u66 66),Z4144,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1637,Z2467,Z3385⟩⟩,⟨⟨⟨Z368,Z3743,Z368,Z368⟩,(R u71 Z1156 71),Z1889,Z2768⟩,⟨⟨Z570,Z4021,Z570,Z570⟩,Z1395,Z2158,(R u57 Z2925 57)⟩,⟨⟨Z755,Z4090,Z755,Z755⟩,Z1528,(R u46 Z2341 46),Z3296⟩,⟨⟨Z978,Z4166,Z978,Z978⟩,Z1707,(R u57 Z2497 57),Z3443⟩⟩,⟨⟨⟨Z431,Z3773,Z431,Z431⟩,Z1204,(R u7 Z1965 7),Z2793⟩,⟨⟨Z612,Z4038,Z612,Z612⟩,(R Z1426 u91 91),Z2216,Z3084⟩,⟨⟨Z792,Z4107,Z792,Z792⟩,Z1563,Z2395,Z3312⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z1744 u66 66),(R (R Z2593 u116 116) u122 122),Z3531⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3840,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1263 u91 91),(R u71 Z2003 71),Z2837⟩,⟨⟨(R u70 Z661 70),Z4055,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1480 u125 125),Z2260,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z854,Z4125,Z854,Z854⟩,Z1615,Z2419,Z3337⟩,⟨(R u6 Z1077 6),Z1784,(R u52 Z2649 52),Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3619,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1093 70),(R Z1797 u67 67),(R u52 Z2654 52)⟩,⟨⟨Z481,Z3860,Z481,Z481⟩,(R Z1292 u58 58),Z2028,(R u117 Z2843 117)⟩,⟨⟨(R u70 Z676 70),Z4061,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1486,Z2265,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z872,Z4131,Z872,Z872⟩,Z1623,Z2425,Z3353⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3710,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R Z1849 u116 116),(R u117 Z2730 117)⟩,⟨⟨(R Z553 u44 44),Z3882,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1321 u122 122),(R u57 Z2070 57),Z2899⟩,⟨⟨(R u71 Z723 71),Z4078,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,(R (R Z2326 u110 110) u125 125),Z3257⟩,⟨⟨Z928,Z4150,Z928,Z928⟩,(R u1 Z1653 1),Z2478,Z3413⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3757,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1174,(R u46 (R u6 Z1920 6) 46),(R u117 Z2781 117)⟩,⟨⟨Z578,Z4026,Z578,Z578⟩,Z1415,(R (R Z2169 u110 110) u122 122),(R u121 Z2938 121)⟩,⟨⟨Z771,Z4095,Z771,Z771⟩,Z1533,(R u46 Z2348 46),Z3301⟩,⟨Z991,Z1721,(R u52 Z2544 52),Z3472⟩⟩,⟨⟨⟨Z448,Z3799,Z448,Z448⟩,Z1216,(R u7 Z1977 7),Z2806⟩,⟨⟨Z622,Z4044,Z622,Z622⟩,Z1453,(R Z2222 u105 105),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u1 Z809 1),Z4113,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1576,Z2404,Z3317⟩,⟨(R u117 Z1043 117),Z1751,(R Z2620 u59 59),Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3641,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1100 70),(R Z1821 u44 44),(R u52 Z2658 52)⟩,⟨⟨Z504,Z3864,Z504,Z504⟩,Z1297,Z2040,(R u117 Z2847 117)⟩,⟨⟨(R u7 Z694 7),(R (R Z4065 u27 27) u91 91),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,Z2269,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z878,Z4136,Z878,Z878⟩,Z1628,Z2433,Z3373⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3718,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),Z1863,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z560,Z3886,Z560,Z560⟩,Z1388,(R u57 Z2078 57),(R Z2907 u116 116)⟩,⟨⟨(R u71 Z730 71),Z4082,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1518,(R u46 Z2331 46),(R Z3261 u125 125)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4155,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u65 Z1670 65),(R Z2483 u110 110),Z3427⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3762,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1186 u8 8),(R u70 Z1938 70),(R u117 Z2785 117)⟩,⟨⟨Z596,Z4031,Z596,Z596⟩,Z1419,(R (R Z2191 u44 44) u59 59),(R u121 Z3028 121)⟩,⟨⟨Z778,Z4100,Z778,Z778⟩,Z1538,Z2383,Z3305⟩,⟨(R Z1000 u116 116),Z1727,Z2560,Z3498⟩⟩,⟨⟨⟨Z454,Z3823,Z454,Z454⟩,(R u57 Z1234 57),(R u71 Z1991 71),Z2823⟩,⟨⟨(R u6 Z635 6),(R (R Z4048 u27 27) u91 91),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1466,Z2253,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z826 65),Z4117,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1587,Z2411,Z3321⟩,⟨Z1057,(R Z1769 u3 3),Z2640,Z3583⟩⟩⟩,⟨⟨⟨⟨Z187,Z3663,Z187,Z187⟩,Z1110,Z1830,(R u52 Z2662 52)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3874,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1306,Z2048,Z2859⟩,⟨⟨(R u7 Z701 7),(R (R Z4069 u27 27) u91 91),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1497,Z2274,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z886,Z4140,Z886,Z886⟩,Z1634,(R u46 Z2439 46),Z3380⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3724,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R u117 Z1881 117),Z2753⟩,⟨⟨Z566,Z4018,Z566,Z566⟩,Z1392,Z2117,(R Z2911 u116 116)⟩,⟨⟨Z745,Z4087,Z745,Z745⟩,Z1523,(R u46 Z2337 46),Z3293⟩,⟨⟨(R u52 Z964 52),Z4163,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1693,(R Z2487 u110 110),Z3437⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3767,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1198,(R u70 Z1950 70),Z2790⟩,⟨⟨Z607,Z4035,Z607,Z607⟩,(R Z1423 u91 91),Z2201,(R Z3050 u91 91)⟩,⟨⟨(R Z787 u72 72),Z4104,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1550,Z2390,Z3309⟩,⟨Z1004,Z1736,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3521⟩⟩,⟨⟨⟨Z463,Z3833,Z463,Z463⟩,(R u121 Z1252 121),(R u71 Z1999 71),(R u117 Z2834 117)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4052,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1477 u125 125),Z2257,(R u57 Z3118 57)⟩,⟨⟨(R Z840 u113 113),Z4122,(R Z840 u113 113),(R Z840 u113 113)⟩,(R Z1611 u64 64),Z2415,Z3331⟩,⟨(R u6 Z1069 6),Z1777,(R (R Z2644 u113 113) u116 116),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3690,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1124 7),Z1838,(R u52 Z2666 52)⟩,⟨⟨Z530,Z3878,Z530,Z530⟩,(R Z1317 u122 122),(R Z2059 u72 72),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z714 71),(R (R Z4074 u27 27) u91 91),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1509,Z2302,Z3245⟩,⟨⟨(R Z896 u66 66),Z4145,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1638,Z2468,Z3386⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3746,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1158,(R u117 Z1890 117),Z2770⟩,⟨⟨Z574,Z4022,Z574,Z574⟩,(R Z1400 u27 27),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u57 Z2926 57)⟩,⟨⟨Z758,Z4091,Z758,Z758⟩,Z1529,(R u46 Z2342 46),Z3297⟩,⟨⟨Z979,Z4167,Z979,Z979⟩,Z1710,(R u57 Z2502 57),Z3445⟩⟩,⟨⟨⟨Z433,Z3776,Z433,Z433⟩,Z1207,(R u7 Z1967 7),Z2794⟩,⟨⟨Z613,Z4039,Z613,Z613⟩,Z1428,(R Z2217 u105 105),Z3085⟩,⟨⟨(R u1 Z798 1),Z4109,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1564,Z2396,Z3313⟩,⟨(R u117 Z1034 117),(R Z1745 u66 66),Z2594,Z3540⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3841,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1269,(R u71 Z2004 71),Z2838⟩,⟨⟨(R u70 Z664 70),Z4056,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,Z2261,Z3199⟩,⟨⟨Z856,Z4126,Z856,Z856⟩,Z1616,Z2420,Z3339⟩,⟨Z1079,Z1786,(R u52 Z2650 52),Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
