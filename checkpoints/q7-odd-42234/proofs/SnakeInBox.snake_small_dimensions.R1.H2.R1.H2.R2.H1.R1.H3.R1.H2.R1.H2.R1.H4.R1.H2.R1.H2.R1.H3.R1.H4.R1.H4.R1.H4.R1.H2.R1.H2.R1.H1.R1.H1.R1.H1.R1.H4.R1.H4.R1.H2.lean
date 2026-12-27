import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2311546 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1144045712696983758) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 109962437656616) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956063) (lf 5973286937)) (node (node (lf 647215) (lf 3195139) (lf 647215) (lf 647215)) (lf 102816082665643) (lf 9445602263833815416992) (lf 69825364451359)) (node (node (lf 3246879176145877778452) (lf 3350935) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 91880723694654925561987088) (lf 119310502125765) (lf 486445941139456068)) (node (node (lf 4228112411) (lf 11275395112) (lf 4228112411) (lf 4228112411)) (lf 4362543129) (lf 7449862223) (lf 495454789460115498))) (node (node (node (lf 873787397950718084) (lf 811091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 138550679928886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117051) (lf 414381199000682522)) (node (node (lf 663569) (lf 3293453) (lf 663569) (lf 663569)) (lf 3288703013) (lf 55530236715075) (lf 140202699612367)) (node (node (lf 1269787) (lf 3342667) (lf 1269787) (lf 1269787)) (lf 4094107699) (lf 1663051) (lf 495453140528414790)) (node (node (lf 1318945) (lf 15436144742) (lf 1318945) (lf 1318945)) (lf 279255615845777434) (lf 5436465225) (lf 59930565189709))) (node (node (node (lf 9740061028098951421958) (lf 141304224653533) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486322024707295297670) (lf 128655746220096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371806279240076607646) (lf 6241869901)) (node (node (lf 10403111059) (lf 3178785) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 1026932878448541828) (lf 436900846807679008)) (node (node (lf 837756402579759250) (lf 3342701) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307581975) (lf 1053955576194228418) (lf 860263)) (node (node (lf 106113677893785) (lf 12886089792) (lf 106113677893785) (lf 106113677893785)) (lf 8389107771) (lf 745555) (lf 139104127639725))) (node (node (node (lf 1679505) (lf 140203773386943) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 125359358771296) (lf 128104984289445) (lf 128104984289445)) (lf 106115691323553) (lf 139103053766861)) (node (node (lf 30238650327059) (lf 3260715) (lf 30238650327059) (lf 30238650327059)) (lf 11745452199) (lf 13893165251) (lf 9445746396616225063072)) (node (node (lf 10537361557) (lf 12885991488) (lf 10537361557) (lf 10537361557)) (lf 4362543159) (lf 14027432133) (lf 128108608430249)) (node (node (lf 6644129827) (lf 17046839422) (lf 6644129827) (lf 6644129827)) (lf 139101174472877) (lf 50583038361620) (lf 8523735087)))) (node (node (node (node (lf 548883) (lf 1144045712428351662) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 126455112319016) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 69823216705583) (lf 6510288921)) (node (node (lf 1695889) (lf 3260675) (lf 1695889) (lf 1695889)) (lf 129205167038635) (lf 5570601027) (lf 15101321435)) (node (node (lf 101715094462613) (lf 3342661) (lf 101715094462613) (lf 101715094462613)) (lf 106114751766697) (lf 114912455614601) (lf 15906709733)) (node (node (lf 6375858207) (lf 12483354682) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 16040730831) (lf 131407411765419))) (node (node (node (lf 1613957) (lf 2072805) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 119859250413626) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117039) (lf 121510733373595)) (node (node (lf 1712273) (lf 3244303) (lf 1712273) (lf 1712273)) (lf 7315234853) (lf 5167980613) (lf 9371954918371161129118)) (node (node (lf 10404224882845128286226) (lf 3195229) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094107685) (lf 12175328513094859710530) (lf 131407277777063)) (node (node (lf 53330676293663) (lf 16912539772) (lf 53330676293663) (lf 53330676293663)) (lf 104466222637226) (lf 6510223437) (lf 8389501029))) (node (node (node (lf 6198790635083801870468) (lf 16980353213) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 123158724870216) (lf 57727649128487) (lf 57727649128487)) (lf 35738356162593) (lf 68725718605853)) (node (node (lf 1677893651) (lf 3178789) (lf 1677893651) (lf 1677893651)) (lf 7449485359) (lf 56630151028807) (lf 141302345490649)) (node (node (lf 2214830107) (lf 3342703) (lf 2214830107) (lf 2214830107)) (lf 279253966913847318) (lf 6241755211) (lf 7047274537)) (node (node (lf 7084274890716363292816) (lf 14630920282) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4362575901) (lf 6107586579) (lf 1135037413930598572))) (node (node (node (lf 1417373) (lf 1153061708313116862) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 139653010145376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728441) (lf 1135030266232520908)) (node (node (lf 100615582834835) (lf 3244337) (lf 100615582834835) (lf 100615582834835)) (lf 16040452263) (lf 8486430125394151096454) (lf 6778806307)) (node (node (lf 12684894365) (lf 15301910628) (lf 12684894365) (lf 12684894365)) (lf 35737953558569) (lf 15906480325) (lf 128108541313192)) (node (node (lf 11476983971) (lf 105563317338136) (lf 11476983971) (lf 11476983971)) (lf 1135012671898730652) (lf 14564253847) (lf 69826438324303)))) (node (node (node (node (lf 1335429) (lf 7449747505) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 102266795671606) (lf 56627600613411) (lf 56627600613411)) (lf 96111964126363120197550110) (lf 14564270233)) (node (node (lf 1433759) (lf 3178761) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 6644359235) (lf 15101321423)) (node (node (lf 119309428007063) (lf 3260743) (lf 119309428007063) (lf 119309428007063)) (lf 483379) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 14966595743) (lf 13422878792) (lf 14966595743) (lf 14966595743)) (lf 101717040758936) (lf 14966972615) (lf 129758144315562))) (node (node (node (lf 319495) (lf 8389492828) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 128655343566906) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866551) (lf 999920078253801626)) (node (node (lf 3422724115) (lf 3162391) (lf 3422724115) (lf 3422724115)) (lf 12684992683) (lf 11953940561512800755778) (lf 53332690051105)) (node (node (lf 120407194837147) (lf 3211615) (lf 120407194837147) (lf 120407194837147)) (lf 32989107339300) (lf 120410282221763) (lf 130857454854310)) (node (node (lf 53330676293657) (lf 10201735192) (lf 53330676293657) (lf 53330676293657)) (lf 104466155389082) (lf 123709085573325) (lf 8389500973))) (node (node (node (lf 368657) (lf 69826438225983) (lf 368657) (lf 368657)) (node (lf 3837174995301750325284) (lf 138551887888456) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666468384) (lf 68725987057741)) (node (node (lf 1946361877) (lf 3162407) (lf 1946361877) (lf 1946361877)) (lf 4228243495) (lf 12027736546106405347334) (lf 123709890961569)) (node (node (lf 2214830101) (lf 1089543) (lf 2214830101) (lf 2214830101)) (lf 101717107859607) (lf 7315529805) (lf 7047258185)) (node (node (lf 1335331) (lf 15302008932) (lf 1335331) (lf 1335331)) (lf 8389107757) (lf 6241804309) (lf 1957999))) (node (node (node (lf 253969) (lf 141304358772929) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 139653278580836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197695665) (lf 1135030266232406172)) (node (node (lf 12282175639) (lf 3277117) (lf 12282175639) (lf 12282175639)) (lf 3288719405) (lf 48933703852103) (lf 7181459523)) (node (node (lf 14832607389) (lf 17046741118) (lf 14832607389) (lf 14832607389)) (lf 4362543145) (lf 5436465227) (lf 59930565173323)) (node (node (lf 55528088969251) (lf 125354526933016) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244535) (lf 14497136790) (lf 110621361574202983892762670)))) (node (node (node (node (lf 1597575) (lf 60480388137008) (lf 1597575) (lf 1597575)) (node (lf 30239724199971) (lf 123157516910646) (lf 30239724199971) (lf 30239724199971)) (lf 96114251522628260181950494) (lf 52233044189259)) (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 13624729795) (lf 140202833862815)) (node (node (lf 7969822190145161576596) (lf 3195211) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3691405347) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 12819095703) (lf 15033491552) (lf 12819095703) (lf 12819095703)) (lf 34638576115755) (lf 1712209) (lf 8389501035))) (node (node (node (lf 1368199) (lf 68726725247036) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 119859653066816) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 6510321755)) (node (node (lf 3422773267) (lf 3162395) (lf 3422773267) (lf 3422773267)) (lf 15906250925) (lf 125907840344261) (lf 53332555735073)) (node (node (lf 102815008776339) (lf 3195235) (lf 102815008776339) (lf 102815008776339)) (lf 32989107224596) (lf 129206509461699) (lf 1908841)) (node (node (lf 106113677910173) (lf 12215001142) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026781) (lf 941365585509941392) (lf 139104127639781))) (node (node (node (lf 630829) (lf 69826371108926) (lf 630829) (lf 630829)) (node (lf 92919941079177) (lf 126458467762266) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421873) (lf 105181121531399715726917660)) (node (node (lf 85771907383428) (lf 3326247) (lf 85771907383428) (lf 85771907383428)) (lf 11879702699) (lf 127007083520195) (lf 8302034753247350751392)) (node (node (lf 6241361941) (lf 10201636888) (lf 6241361941) (lf 6241361941)) (lf 101167352037526) (lf 14027432139) (lf 860201)) (node (node (lf 6644080675) (lf 15704662122) (lf 6644080675) (lf 6644080675)) (lf 106115557187741) (lf 6241689621) (lf 8523735143))) (node (node (node (lf 385031) (lf 141304291655872) (lf 385031) (lf 385031)) (node (lf 58827831861283) (lf 138554169589866) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 53332690034719)) (node (node (lf 6715326495144419672198) (lf 3244351) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737416605737) (lf 3246987285079943315464) (lf 59930162520133)) (node (node (lf 2214846487) (lf 1187975) (lf 2214846487) (lf 2214846487)) (lf 466985) (lf 6375989323) (lf 495455339820105802)) (node (node (lf 6778331173) (lf 139648178307096) (lf 6778331173) (lf 6778331173)) (lf 35738356211759) (lf 6510288969) (lf 140203773485263))))) (node (node (node (node (node (lf 286727) (lf 1144045712696983726) (lf 286727) (lf 286727)) (node (lf 125905692565667) (lf 119858042454056) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148527) (lf 729113)) (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361732267) (lf 1597507) (lf 12913153249393756454942)) (node (node (lf 3246879172297385738248) (lf 3178821) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 97318524526761) (lf 128106595147973) (lf 486445941139456036)) (node (node (lf 6375596059) (lf 12214255623) (lf 6375596059) (lf 6375596059)) (lf 3825541145) (lf 14027448523) (lf 131407546245323))) (node (node (node (lf 1122437) (lf 811059) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 139650191573046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372719) (lf 423388398255423514)) (node (node (lf 1187977) (lf 3326221) (lf 1187977) (lf 1187977)) (lf 4094042157) (lf 5167947843) (lf 140202699612319)) (node (node (lf 32437673631771) (lf 3178833) (lf 32437673631771) (lf 32437673631771)) (lf 4094058533) (lf 58829979623499) (lf 495453140528414758)) (node (node (lf 53328528793629) (lf 15704342535) (lf 53328528793629) (lf 53328528793629)) (lf 105016045559963) (lf 6510223439) (lf 59930565189677))) (node (node (node (lf 9740205143287027277830) (lf 141304224522429) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 8389369947)) (node (node (lf 84672462880915) (lf 3211553) (lf 84672462880915) (lf 84672462880915)) (lf 3288719403) (lf 1026932878649892996) (lf 436899747296051232)) (node (node (lf 981871590655615122) (lf 3162479) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945638) (lf 1053962173398221003) (lf 7047274569)) (node (node (lf 123705863938201) (lf 13422362641) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860077) (lf 680003) (lf 139104127590605))) (node (node (node (lf 1286277) (lf 140754603065566) (lf 1286277) (lf 1286277)) (node (lf 128105521160357) (lf 126458870415456) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744817) (lf 139103053766813)) (node (node (lf 10256524826167014998022) (lf 3309867) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819226795) (lf 127007486173379) (lf 6913040483)) (node (node (lf 12684861595) (lf 13422862408) (lf 12684861595) (lf 12684861595)) (lf 3825655849) (lf 14832771277) (lf 128108474212521)) (node (node (lf 3615787041520735256611) (lf 92369177608216) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139101174472861) (lf 50583441014804) (lf 69826438324327)))) (node (node (node (node (lf 548899) (lf 7449976937) (lf 548899) (lf 548899)) (node (lf 1026915284316102788) (lf 128654135607336) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 69823216705567) (lf 5973286937)) (node (node (lf 1302663) (lf 3293443) (lf 1302663) (lf 1302663)) (lf 102816082649251) (lf 6644342851) (lf 123710025195727)) (node (node (lf 101715631349911) (lf 3162439) (lf 101715631349911) (lf 101715631349911)) (lf 797232803100295312) (lf 128107668906183) (lf 130307766132933)) (node (node (lf 10805829787) (lf 12885426183) (lf 10805829787) (lf 10805829787)) (lf 106115288604825) (lf 13893198023) (lf 130857723322570))) (node (node (node (lf 1105927) (lf 2064612) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 123157785346106) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 122610245001371)) (node (node (lf 1204243) (lf 3260687) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 55530505183301) (lf 1843297)) (node (node (lf 10404368998033204142098) (lf 3277149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094107669) (lf 113813212455107) (lf 128108608413863)) (node (node (lf 35736342732825) (lf 17046683655) (lf 35736342732825) (lf 35736342732825)) (lf 104466222637210) (lf 6510223433) (lf 7315693645))) (node (node (node (lf 7379382255801213173892) (lf 139104127525053) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 125357748158536) (lf 26940786647049) (lf 26940786647049)) (lf 35738221944865) (lf 6510321741)) (node (node (lf 1946329107) (lf 3195173) (lf 1946329107) (lf 1946329107)) (lf 3154468903) (lf 56630151012419) (lf 141302345490641)) (node (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (lf 279253416822489110) (lf 7315497035) (lf 860261)) (node (node (lf 8264866511433774596240) (lf 15033171985) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8389140541) (lf 5973368901) (lf 1067481769849749676))) (node (node (node (lf 1679517) (lf 140203706269886) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 126459138850916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557105825) (lf 1008927827197264028)) (node (node (lf 10268893331) (lf 3309873) (lf 10268893331) (lf 10268893331)) (lf 16040583343) (lf 1646665) (lf 7181492323)) (node (node (lf 14832378013) (lf 15436128358) (lf 14832378013) (lf 14832378013)) (lf 4362543159) (lf 15906611405) (lf 128108407095464)) (node (node (lf 93469629776035) (lf 109961363914776) (lf 93469629776035) (lf 93469629776035)) (lf 1135011022429847708) (lf 14966907031) (lf 69826438324271)))) (node (node (node (node (lf 1597573) (lf 7315726417) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 105565330604086) (lf 30239724216359) (lf 30239724216359)) (lf 96114251527134608856891422) (lf 123709622395033)) (node (node (lf 1695903) (lf 3211529) (lf 1695903) (lf 1695903)) (lf 837765199746654370) (lf 3615931174303144902723) (lf 17114603743)) (node (node (lf 119309428007061) (lf 3293511) (lf 119309428007061) (lf 119309428007061)) (lf 417827) (lf 128107668906121) (lf 15906676901)) (node (node (lf 10671579287) (lf 14630469639) (lf 10671579287) (lf 10671579287)) (lf 105565532782744) (lf 16040714439) (lf 130857655943338))) (node (node (node (lf 581639) (lf 8389492796) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 138550948364346) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 120960977551514)) (node (node (lf 5570207763) (lf 3211543) (lf 5570207763) (lf 5570207763)) (lf 15906218155) (lf 112713432342723) (lf 53332690018385)) (node (node (lf 102814874558611) (lf 3277151) (lf 102814874558611) (lf 102814874558611)) (lf 32989107339284) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 87045020344130017658339344) (lf 11274616849) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1548349) (lf 123709085573321) (lf 68726792429645))) (node (node (node (lf 630801) (lf 8523726942) (lf 630801) (lf 630801)) (node (lf 3837174991453258285064) (lf 139651399532616) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064398032928) (lf 68725987057693)) (node (node (lf 204821) (lf 3211559) (lf 204821) (lf 204821)) (lf 7449468967) (lf 12027736546106338197510) (lf 123709890896033)) (node (node (lf 4093911069) (lf 1106053) (lf 4093911069) (lf 4093911069)) (lf 105015642742935) (lf 6241755205) (lf 7047258153)) (node (node (lf 2617548835) (lf 15435874321) (lf 2617548835) (lf 2617548835)) (lf 8389107741) (lf 5570600981) (lf 7449960551))) (node (node (node (lf 385041) (lf 141304224555201) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 128658296356966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197695649) (lf 1826911)) (node (node (lf 10671546515) (lf 3309885) (lf 10671546515) (lf 10671546515)) (lf 35737416622121) (lf 44535120453641) (lf 7181459491)) (node (node (lf 8117414157133615939732) (lf 139271) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362543129) (lf 5436465223) (lf 59930565173291)) (node (node (lf 6778298403) (lf 126454038577176) (lf 6778298403) (lf 6778298403)) (lf 35738356244527) (lf 122060287819926) (lf 140203773485287)))) (node (node (node (node (lf 1335443) (lf 60480387940400) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 125356540198966) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405495) (lf 52233044189211)) (node (node (lf 139273) (lf 3195149) (lf 139273) (lf 139273)) (lf 3020251173) (lf 111063963566275) (lf 14967070927)) (node (node (lf 7969822186296669536392) (lf 3244363) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405331) (lf 8560262138234951729288) (lf 61029808365607)) (node (node (lf 14966579351) (lf 15301640199) (lf 14966579351) (lf 14966579351)) (lf 279256166205636650) (lf 53331750412365) (lf 7315742797))) (node (node (node (lf 1630343) (lf 17249050861) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 123158187999296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084410014100092207262) (lf 53332555817037)) (node (node (lf 3025491222364862709779) (lf 3195163) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12684992677) (lf 918844288368394372) (lf 436900847076180048)) (node (node (lf 120407194820755) (lf 3309923) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 129207314800843) (lf 7047274597)) (node (node (lf 106113677910169) (lf 12482723857) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311931) (lf 1008921229322190992) (lf 130307900350669))) (node (node (node (lf 1207006484530167824) (lf 141304358887647) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 128104447402149) (lf 128657491050586) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 123709890977997)) (node (node (lf 1237015) (lf 3162411) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 13893181639) (lf 9445746397716005191840)) (node (node (lf 6241624093) (lf 11275378728) (lf 6241624093) (lf 6241624093)) (lf 855785096552431766) (lf 13758980293) (lf 7047028777)) (node (node (lf 2886000675) (lf 16912449553) (lf 2886000675) (lf 2886000675)) (lf 139101174472891) (lf 50583441129540) (lf 7449927759))) (node (node (node (lf 647175) (lf 141304157438144) (lf 647175) (lf 647175)) (node (lf 10994520702001000833058) (lf 139653681234026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 69825498701903)) (node (node (lf 1253401) (lf 3277119) (lf 1253401) (lf 1253401)) (lf 3288703017) (lf 3837319124235667931144) (lf 59930162520101)) (node (node (lf 4228128799) (lf 10200743943) (lf 4228128799) (lf 4228128799)) (lf 466969) (lf 7449731147) (lf 495455339820105770)) (node (node (lf 6778363941) (lf 100066832859176) (lf 6778363941) (lf 6778363941)) (lf 35738356211743) (lf 794713) (lf 140203773485231))))) (node (node (node (node (node (lf 548871) (lf 1076488969238724782) (lf 548871) (lf 548871)) (node (lf 125905692598437) (lf 123156577386536) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 6510288969)) (node (node (lf 1302673) (lf 3227907) (lf 1302673) (lf 1302673)) (lf 102815948431523) (lf 4765294659) (lf 12913288357932668928030)) (node (node (lf 3246879176145877778440) (lf 3195205) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 106114751783085) (lf 119311039013063) (lf 468429893160960036)) (node (node (lf 4228112407) (lf 12214919222) (lf 4228112407) (lf 4228112407)) (lf 106115288719529) (lf 14027448519) (lf 131407546245291))) (node (node (node (lf 1220741) (lf 679987) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 105565599039546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372703) (lf 122610379350219)) (node (node (lf 1319057) (lf 3162383) (lf 1319057) (lf 1319057)) (lf 7315267629) (lf 55530505150531) (lf 17114587343)) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (lf 4094058517) (lf 58829979607107) (lf 468430992672604198)) (node (node (lf 35736342749209) (lf 15704580202) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 53331750395977) (lf 68726792478797))) (node (node (node (lf 9740205152083120300038) (lf 16980484317) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26940786663461) (lf 139650862661696) (lf 26940786663461) (lf 26940786663461)) (lf 35738356260913) (lf 6241869853)) (node (node (lf 1220629) (lf 3244321) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 1630279) (lf 123710025212121)) (node (node (lf 981886983952621714) (lf 3211631) (lf 981886983952621714) (lf 981886983952621714)) (lf 279253966913945622) (lf 1679437) (lf 7047274537)) (node (node (lf 123708011454621) (lf 13422960712) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860061) (lf 679955) (lf 139104127590573))) (node (node (node (lf 1417349) (lf 140754603065534) (lf 1417349) (lf 1417349)) (node (lf 128104447385737) (lf 128657893703776) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744801) (lf 139103322218701)) (node (node (lf 10256632915856606773254) (lf 3178801) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16040452267) (lf 15503777987) (lf 7181475939)) (node (node (lf 14832345243) (lf 14630821978) (lf 14832345243) (lf 14832345243)) (lf 3825655833) (lf 15906513101) (lf 128108541542600)) (node (node (lf 11208532131) (lf 100065759117336) (lf 11208532131) (lf 11208532131)) (lf 864795044787617948) (lf 14967054535) (lf 61030076833871)))) (node (node (node (node (lf 1161964990027153414) (lf 7449976913) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1368103) (lf 138549740404776) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 15101272265)) (node (node (lf 1433735) (lf 3326211) (lf 1433735) (lf 1433735)) (lf 129204361715875) (lf 5033746499) (lf 140202833862875)) (node (node (lf 119307817394327) (lf 3211591) (lf 119307817394327) (lf 119307817394327)) (lf 864788446912544912) (lf 128106595147913) (lf 15638241477)) (node (node (lf 10805829783) (lf 12886007872) (lf 10805829783) (lf 10805829783)) (lf 105565532897448) (lf 14966972619) (lf 130857723322538))) (node (node (node (lf 73735) (lf 2072701) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 125356808634426) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 122060556427466)) (node (node (lf 1543675923) (lf 3293455) (lf 1543675923) (lf 1543675923)) (lf 11879686315) (lf 6778593349) (lf 53332690051161)) (node (node (lf 10404369013426501148690) (lf 3342685) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3825508373) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 53328528777241) (lf 17046757502) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844155546) (lf 101553310987325458780586000) (lf 7315693613))) (node (node (node (lf 7379454313395251101828) (lf 1153060608667254972) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128485) (lf 126457259802696) (lf 57727649128485) (lf 57727649128485)) (lf 292768064666533936) (lf 8389402717)) (node (node (lf 172051) (lf 3227941) (lf 172051) (lf 172051)) (lf 4228243499) (lf 12027628456416746422278) (lf 123710025113761)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 105015777091751) (lf 5436448837) (lf 7047258185)) (node (node (lf 8265006124671624773776) (lf 15033573472) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311917) (lf 5973368853) (lf 1135037413930401964))) (node (node (node (lf 1679533) (lf 141304359002337) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 128658162139236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728433) (lf 1135030266232520860)) (node (node (lf 100615985504407) (lf 3178813) (lf 100615985504407) (lf 100615985504407)) (lf 8781505959783715651750) (lf 44535120453701) (lf 6913024067)) (node (node (lf 12684861589) (lf 15704563818) (lf 12684861589) (lf 12684861589)) (lf 3825655849) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 1351717) (lf 119856968712216) (lf 1351717) (lf 1351717)) (lf 1135012671898615964) (lf 14899937478) (lf 69826438291535)))) (node (node (node (node (lf 1204359) (lf 7315529777) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 109963377180726) (lf 56628003282983) (lf 56628003282983)) (lf 96114251527134608856825886) (lf 123159866572952)) (node (node (lf 1695919) (lf 3227913) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 13356277955) (lf 15101321375)) (node (node (lf 6789122479188201341064) (lf 3342663) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 417811) (lf 8560262142083443769540) (lf 15369543845)) (node (node (lf 12819095707) (lf 14630838362) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 16040845519) (lf 1941613))) (node (node (node (lf 1122439) (lf 8389361724) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 139650460008506) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 122060489179290)) (node (node (lf 1812127763) (lf 3227927) (lf 1812127763) (lf 1812127763)) (lf 11879686309) (lf 125907571876035) (lf 53332690018337)) (node (node (lf 120407060603027) (lf 3318163) (lf 120407060603027) (lf 120407060603027)) (lf 30789681315860) (lf 129207314784459) (lf 127558852591782)) (node (node (lf 87046200935750735069642768) (lf 11275477032) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4362575931) (lf 123709085556937) (lf 68726792429613))) (node (node (node (lf 368669) (lf 8523726910) (lf 368669) (lf 368669)) (node (lf 3837174995301750325256) (lf 123159932829786) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292766964886405152) (lf 8389369933)) (node (node (lf 237589) (lf 3227943) (lf 237589) (lf 237589)) (lf 7449600047) (lf 113812943986883) (lf 141302345441489)) (node (node (lf 6241394717) (lf 1089553) (lf 6241394717) (lf 6241394717)) (lf 104465954168998) (lf 7315497029) (lf 57731139051561)) (node (node (lf 2885984291) (lf 15436226662) (lf 2885984291) (lf 2885984291)) (lf 95509714830349899919622172) (lf 6241853461) (lf 8523735147))) (node (node (node (lf 647185) (lf 141304291885280) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (lf 141300197630113) (lf 53332690034767)) (node (node (lf 12282159251) (lf 3162431) (lf 12282159251) (lf 12282159251)) (lf 3288719401) (lf 44535120437257) (lf 106993846205060452603936802)) (node (node (lf 1302559) (lf 1187847) (lf 1302559) (lf 1302559)) (lf 532537) (lf 6376005711) (lf 61030076801099)) (node (node (lf 3020234789) (lf 128653061865496) (lf 3020234789) (lf 3020234789)) (lf 35738356244511) (lf 14899789974) (lf 131407411994831)))) (node (node (node (node (lf 1597587) (lf 60480119504944) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 126456051843126) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 423388948615282762)) (node (node (lf 270353) (lf 3244301) (lf 270353) (lf 270353)) (lf 4094009387) (lf 1613893) (lf 17114587355)) (node (node (lf 7969822190145161576584) (lf 3260747) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840803) (lf 8560262142083443769480) (lf 56631493189671)) (node (node (lf 14966841503) (lf 15301927012) (lf 14966841503) (lf 14966841503)) (lf 279256166205636634) (lf 5436465229) (lf 7315742765))) (node (node (node (lf 1122313) (lf 17249050845) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 125357211287616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751483038) (lf 68725987057755)) (node (node (lf 10134659219) (lf 3244315) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 8412634141899923931268) (lf 436900847076180000)) (node (node (lf 120409073901723) (lf 3195245) (lf 120409073901723) (lf 120409073901723)) (lf 34638307680295) (lf 129207314768067) (lf 7047274597)) (node (node (lf 123705863954585) (lf 12483436602) (lf 123705863954585) (lf 123705863954585)) (lf 4094124077) (lf 1008921229322158224) (lf 130307900350637))) (node (node (node (lf 1286289) (lf 141304358887615) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 138553095848026) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744829) (lf 139103322218715)) (node (node (lf 30238247673875) (lf 3195179) (lf 30238247673875) (lf 30238247673875)) (lf 12819243183) (lf 127007486189767) (lf 9445746397716005126304)) (node (node (lf 3394471143134332141588) (lf 12214902838) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 104465886920854) (lf 14832738507) (lf 128108608659657)) (node (node (lf 3422871587) (lf 16912621692) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 50583441129492) (lf 7449927727))) (node (node (node (lf 385055) (lf 3162371) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 139654889193596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 69825498701855)) (node (node (lf 18143619768329) (lf 3309887) (lf 18143619768329) (lf 18143619768329)) (lf 4362477613) (lf 3837319128084159971336) (lf 55531981545509)) (node (node (lf 6375612447) (lf 10201653272) (lf 6375612447) (lf 6375612447)) (lf 35737953443865) (lf 6375989319) (lf 495455339819909162)) (node (node (lf 10773348923201055662114) (lf 102265856147496) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823350956087) (lf 6510288921) (lf 140203773452495))))) (node (node (node (node (node (lf 286739) (lf 1144045712696787118) (lf 286739) (lf 286739)) (node (lf 774711505958748292) (lf 125355600674856) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823216705591) (lf 53332287234073)) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (lf 129204227498147) (lf 5033730115) (lf 12913288357382577569822)) (node (node (lf 3246879176145877762056) (lf 3227973) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 106114751783081) (lf 128107132035271) (lf 486445941139210276)) (node (node (lf 6375596055) (lf 12482723847) (lf 6375596055) (lf 6375596055)) (lf 106115288719513) (lf 14966989007) (lf 130307900137643))) (node (node (node (lf 1351813) (lf 6577340466) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 109963645616186) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 122610379350171)) (node (node (lf 1450129) (lf 3211535) (lf 1450129) (lf 1450129)) (lf 4094009381) (lf 6778560579) (lf 17114587295)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (lf 3422855189) (lf 12175256455500821782594) (lf 495453140528185382)) (node (node (lf 53328528793625) (lf 16912449543) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 5436448841) (lf 68726792478765))) (node (node (node (lf 110512261243017) (lf 16980484285) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 119860189937736) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260897) (lf 68725718605901)) (node (node (lf 1677893651) (lf 3277089) (lf 1677893651) (lf 1677893651)) (lf 4228259887) (lf 56629748359235) (lf 141302345490653)) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (lf 252231819058266134) (lf 5167996997) (lf 7047274569)) (node (node (lf 123708011454617) (lf 14630469649) (lf 123708011454617) (lf 123708011454617)) (lf 4362575917) (lf 6107586627) (lf 1135037413930598604))) (node (node (node (lf 1679493) (lf 140754602934462) (lf 1679493) (lf 1679493)) (node (lf 128105521225897) (lf 138553498501216) (lf 128105521225897) (lf 128105521225897)) (lf 106115557171377) (lf 139103322218653)) (node (node (lf 87421443301523) (lf 3211569) (lf 87421443301523) (lf 87421443301523)) (lf 12819226791) (lf 15503843527) (lf 6778806339)) (node (node (lf 10805813397) (lf 15033475168) (lf 10805813397) (lf 10805813397)) (lf 466999) (lf 14832738501) (lf 128108541542568)) (node (node (lf 11476967587) (lf 102264782405656) (lf 11476967587) (lf 11476967587)) (lf 1135012671898730668) (lf 14967054487) (lf 61030076833839)))) (node (node (node (node (lf 1204357) (lf 7449976881) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 139649252048936) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 15101272217)) (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (lf 129205167055019) (lf 5570617411) (lf 123710025195679)) (node (node (lf 119307280507017) (lf 3227975) (lf 119307280507017) (lf 119307280507017)) (lf 450611) (lf 128107132035269) (lf 15638241445)) (node (node (lf 12819112095) (lf 13422362631) (lf 12819112095) (lf 12819112095)) (lf 105565532897432) (lf 16040714443) (lf 1071986469458493610))) (node (node (node (lf 188423) (lf 68726792364093) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 126456320278586) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 122060556427418)) (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (lf 11611234469) (lf 6778626117) (lf 53332690051153)) (node (node (lf 102815008792731) (lf 3162463) (lf 102815008792731) (lf 102815008792731)) (lf 4093943829) (lf 129206509478091) (lf 130857454854342)) (node (node (lf 53330676293661) (lf 10200743953) (lf 53330676293661) (lf 53330676293661)) (lf 103366643761306) (lf 114912858317001) (lf 8389501005))) (node (node (node (lf 237585) (lf 2089087) (lf 237585) (lf 237585)) (node (lf 2066251531580122365960) (lf 128656283091016) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292768064666533920) (lf 6510321693)) (node (node (lf 1946361877) (lf 3309861) (lf 1946361877) (lf 1946361877)) (lf 7449468971) (lf 98531217785703672605851654) (lf 141302345474265)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 105015777091735) (lf 6241787981) (lf 7047258153)) (node (node (lf 8265006124671624741008) (lf 15301640209) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311901) (lf 6241804357) (lf 1135037413527748780))) (node (node (node (lf 918828892453732484) (lf 141304359002305) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 138553766936676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728417) (lf 1135028616763637916)) (node (node (lf 10671562903) (lf 3195197) (lf 10671562903) (lf 10671562903)) (lf 1450033) (lf 40136939708425) (lf 6913024035)) (node (node (lf 14832345237) (lf 16912523388) (lf 14832345237) (lf 14832345237)) (lf 3825655833) (lf 1695823) (lf 61030211084331)) (node (node (lf 2751766563) (lf 123155503644696) (lf 2751766563) (lf 2751766563)) (lf 1564735) (lf 14899937430) (lf 69826438291503)))) (node (node (node (node (lf 1335431) (lf 60480388137040) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 119858981978166) (lf 56628540153895) (lf 56628540153895)) (lf 96114251527134608588390430) (lf 1794139)) (node (node (lf 927837191354318982) (lf 3260681) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064430763) (lf 13624713411) (lf 140202833862863)) (node (node (lf 7969714099905612644488) (lf 3162443) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959873587) (lf 7969930299079227113608) (lf 1062977070777794724)) (node (node (lf 14966579355) (lf 15033171975) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 8781650092566125297862) (lf 7315742821))) (node (node (node (lf 1237127) (lf 68726725247036) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 109964048269376) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 1810525)) (node (node (lf 5570224147) (lf 3277079) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 125907840311491) (lf 53332689952801)) (node (node (lf 120409073885339) (lf 3342687) (lf 120409073885339) (lf 120409073885339)) (lf 32988704571412) (lf 120410416439491) (lf 130857387475110)) (node (node (lf 87046201075363972919820304) (lf 12214255633) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738222026797) (lf 8265082710607389065360) (lf 110016824868412175078228012))) (node (node (node (lf 630813) (lf 8523595838) (lf 630813) (lf 630813)) (node (lf 3837174995301750308872) (lf 125358956118106) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691421881) (lf 8389369885)) (node (node (lf 86321931657363) (lf 3309863) (lf 86321931657363) (lf 86321931657363)) (lf 4058562945784431853606) (lf 13490512067) (lf 9445746397716005191888)) (node (node (lf 4093878293) (lf 1187973) (lf 4093878293) (lf 4093878293)) (lf 104465954168982) (lf 7315628109) (lf 860233)) (node (node (lf 3422855203) (lf 15704342545) (lf 3422855203) (lf 3422855203)) (lf 106115557187757) (lf 5973254165) (lf 7449960527))) (node (node (node (lf 253959) (lf 141304291885248) (lf 253959) (lf 253959)) (node (lf 58827831877675) (lf 139653412798566) (lf 58827831877675) (lf 58827831877675)) (lf 7121298999747529801888) (lf 69825498701915)) (node (node (lf 12282224791) (lf 3211583) (lf 12282224791) (lf 12282224791)) (lf 4362477615) (lf 3837319128084159971396) (lf 1876069)) (node (node (lf 2214846491) (lf 1105937) (lf 2214846491) (lf 2214846491)) (lf 3825541145) (lf 7449747535) (lf 61030076801067)) (node (node (lf 55528357437477) (lf 138548666662936) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 1777753) (lf 131407411994799)))) (node (node (node (node (lf 1597603) (lf 59380607877168) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 128655075131446) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 423388948615282714)) (node (node (lf 401425) (lf 3260685) (lf 401425) (lf 401425)) (lf 7315234859) (lf 4899512387) (lf 14967070879)) (node (node (lf 7969822190145161560200) (lf 3293515) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840787) (lf 8560262142083443753096) (lf 61029808136231)) (node (node (lf 8191210140627843104918) (lf 15435874311) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 270248416591036442) (lf 53331750412361) (lf 68726792478821))) (node (node (node (lf 40134926082057) (lf 17249050813) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707362447494) (lf 126456722931776) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588483047582) (lf 53332555816989)) (node (node (lf 10403094675) (lf 3277083) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 1026930679425286276) (lf 436900847076114464)) (node (node (lf 120409073868947) (lf 3309933) (lf 120409073868947) (lf 120409073868947)) (lf 30239992635415) (lf 981897982156300482) (lf 57731273498665)) (node (node (lf 123708011454623) (lf 12885426193) (lf 123708011454623) (lf 123708011454623)) (lf 4094124061) (lf 1008921229187940496) (lf 139104127639757))) (node (node (node (lf 1417361) (lf 141304358756543) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 139652607492186) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744825) (lf 123709890977949)) (node (node (lf 30238650343447) (lf 3244331) (lf 30238650343447) (lf 30238650343447)) (lf 16040468655) (lf 15503794375) (lf 9445746397715736690848)) (node (node (lf 10805813403) (lf 12483338298) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 15906480331) (lf 128108608659625)) (node (node (lf 6644097059) (lf 17046683665) (lf 6644097059) (lf 6644097059)) (lf 139100906021021) (lf 48384015106068) (lf 8523735119))) (node (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (lf 10994736881380318609451) (lf 9445602264933327044768) (lf 69825364451407)) (node (node (lf 48930482233367) (lf 3326271) (lf 48930482233367) (lf 48930482233367)) (lf 4362477609) (lf 3837319128084159954952) (lf 59930162274341)) (node (node (lf 2080595991) (lf 11274616839) (lf 2080595991) (lf 2080595991)) (lf 4362543145) (lf 7449731143) (lf 486447590205374506)) (node (node (lf 95119098552483) (lf 105564391079976) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956079) (lf 729161) (lf 140203773452463))))))
set_option maxRecDepth 524288 in
private def p2311546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8825e6c82913a21d2c41489d106ea276437280a701462f3c0f681f9179a26d45ea826d0ec227145ebc79717392f56043805f041a08ac118829513720d0c1f783f117a70ea44de4bcf8dca2f3a5e8c4df0a312f2e5d28bb913820dd44ec882913a21b942fb897501320ecc3a5887f17962f345e7c7970e052f3618789b9104a029c05181ed03f20c9c4da85df046209b4256876113892f2e5d2809912ea27642fb882913a20ecc5dc89c106ea1d2c5e589e110fe0c3c4dc86e513aa1f8c3918855041a0fbc3cb881906aa0d74381844901b60444193810113612f2e5d2882913a22ee44e083750766017c02e83e50e9627644ba8099179610c44dc830f10fd2f2e5e58ba5107e0224043880510c92f2e5d28bb9138220fc41489d10e96017c02e83e513b21b9405380a317960c3c4dc843110ca1f443cb8819173a1c0c17f89c503da26d43b0823104d92f2e5d2882913a22ee44e0837507661d2c4ec8975013221fa5e4c7610e5d2f16118835c97732e9441489d113b225d405380a501322ee41d98849107e0f6c4de83110e962f1443f835f08fe0fbc4f0831113b220a44e886e5073a2ba409089c910ae19cc317487f8dca209c19983310b8a170c2e980d503e607ec006870110fa1e8443f8bc79132016a5e2c6e5178a2f1c4324bc58622029c0528bc507de2f225e2c3110dca029c052839d02422f145e4c47f06be0ccc19880d303f226c41c589b4978b21843178ae913912ee64ec8ba5177220a44e880a7014a2f145e5848110de2f225e5c7d10dca117c5e38bc98faa27825e3c42110c626f41888ae90d3a27225e2c3ef0dca029c052885513c2108421389bd062221bc574848113921a743cb89b90dca26f41888ae91392029c05180850ef22e7429089c50c2226c4069836506860cd410681ed072209b42858b8e977320a44e886e5014e029423e883d10e621bc4e689e10f2e1f543bc88530a4219cc33b8bb89787029c052835f06ce11dc20d89b8974b27644ee8ba5139a2f063268b9e977f0ecc41a4bbd878220d25ddc42108f92ede4e68bb18c9a20c25d2cba513ba2ec43648bb6973b1d445ce4bb793b21e645db4bb98c5a27225dbc9d90112021c030805f106220cc32183b307960f044e489c1137a18b4438854113c2007c3ea8295176b21541f783a8956321fc5584bb1974a02a405286dd0ce627644ee8bb10c86272434689e117671f544294bb18bee1a2430789c913622ebe2e08baa974b277431b8ba4975b2e9c4dc4bab81a617725d4c79510612e965d28830974f109c23f4ba58f3227625d1c3cb10692e860698332973f1e644184b9d895a1c0248bc94d122d0fa624b855b09810f9e1f4806907cd2e6e1c2823104e12c3e1f18b0e973308d439a4b97870a0d525cac1c50cce1b6a5c9c56709812e461bb803f020d2e3e31a862d0bea030433181408a0b17bc28285f49587198c5614b8d89c2126a5c5c42710cd2e261c581c702392e1e26e872e970b137c2f84b838ce62dc25c0c23106b12dfe3e8885496fb1a4426d85f296f71f444294b79841a1cda5bbc20d06852dd61fe885496e708341ac4b7187fa215a5b7c083082223ee455894711f52db6106872691df253c4774b6b87ee215a59dc575167524be4a6892e915f0c1c23b488f8106223c4574b6990b2114c5b3c8110d812d961e0839c96c716ac3604b61892a13a25afc5ab09fd2d762d58b5b8ce61b025acc13f07612d5e3f6885296ab19ec42c4b538fb22d463718720969f106c1ab4b4d84621cc25a5c43107552d263528b478ffa218a5a2c4df0e5d2d0e3f7885496830b9c04b4b3f898a1c8259ec67b0d822cee2bb8852967318342f74b378d1217ba59ac317068522e64a688b8966719cc42b4b3190ae160442a4b2f8d3a18ba596c0830256229c45dc94f11752cae1ed83aa96530fbc42b4b278fbe214a592c74116471bac3914b21877620d258fc69b0a7618d258ec7c500dd2c6e339885296330c3c19a4b178cee215a58ac42706ad2c4e34f85f4962314f431a4b0f87c201ba586c4c50be92c2e3ec8854961320842ef4b078d3a17d2582c63d10692c0e264872096031bac5744aff9296235257ec8250bbd2bee26f873495f322a4487c94b121d2bde375882695eb1f8c42a4af390e2183434986de95e322fc470c94711c12bbe18883c106612bb6256870495d71b8c3814ae98b82209a56fc59315bd2b9e3ff8593012d2b96148879295c71b943cb877a95c31b943cf877895bf0bac04b4add8a7a0a440104adb8fa6298a56cc28107592b5e3cb870095ab034c4f74ad38fa6205a568c12f07552b3e21a86a710d52b3609f862e9597085c1a14ac98ad61e2a563c88100192b1606685dc955700340fd8aaa958719840374ac187be2a9a55fc78d0f260af42af806e957b18442f84abb914e2ae602d8ab79106226a55ac7d30e452ace43f80cd156321f40064aaf8a7a1e42556c00d1557016c43e894d11312aa63a58702954f1f043df806e954b14ec551c6a10c592a862038854953f0f2c4194a9d89be17b254dc4ad1491135626a8a998a6e126a54bc86310d620f41d3862e952b087410f8a93801a020c440894f114d2a464538082951f03140614a8d892e1e2a545c38902392a2607885f0950f137c542c2310e692a0e1b3837514252a063a5874114d529fe0a0800f00dd) (q (ReplayFast.packedGroup 6 0x2945de89bd106a2e8c1d989c1083611f256ec66f0d8a18dc6298c3318aa27542f780f1136217b426280f501b6277461c895712f230945cf8bbd13b226f4654829115ba008431a84d7074e271430580d3185a040c410803f17461c944da89c1041a2e5a654c9dd185a208441887210f2a32963e8878c98ab30cc36285ef01e226c407a80db0bda314c4ee895712f218dc26f84e5138a00843058237184a2e7c4ec8bbd137a0a440f5882b01a60804081803f136930ce62989dd0d8a18dc6528c3313aa17b427289b906ce3152653c4ad0bc531565cf89d901b626e44ab8979106a0ecc5de830f137a0d141f783a919320a440758020986726e465280db18a6277461c86c50c6e17b465389e118aa30cc3e8886b07de2f5262ac6c50152029402e806106d619c44e088710dbd30ce26289b90e421c9c41086e3041a085c4e889b51866029c0518ca907163152654c2710e1e09a2653c4c51372029c05287d9106a1c9c42a8aa10766085c1f783fd137a26d464c89c1071611da652c6c50bdd314e62989e10d8a19bc32e89cd0bf630e42f684c5193e275426f89c5194716ac650c4f7105212b44e84c9f96a6320264ec3ef10a93266042897901f2323e06083aa98a71b14337865d139a30e42f685ef01b6323c07889b918a627041b5830f068a0fbc41e886698a721bc4338bad18a5323e06d84c50bf602144bc808900c226c464789b901f20dbc00e80c10c6a150464c89c110de218c43387d10fe60fbc4ea83451937208c3904c99836231c2648c3ef08a5323e06d85fb18d62704643c1b1070231c6069810098731d5c61c89c48cdf1b1405480a500ba0184638866b0cde1b7c6438873108621044f089c1191e215404480610fb230a44ea8c910a7d325e0fc833498531f446144c9584561cc2649c7d90e4130861f783f7184130e605480a30e721d0461c851c991f0fbc6474c9189ca17b2647c08500ba0fdc4de83ab028603042f74c8d8fb23212645c5ab09ed32262ff85da990f21b436f4c858cee214a641c72118f713142f64c7193920174030863718e2183433789c50b8231ec640c82913a131fe24e85da98fb0fdc42a4c7b8bee304263cc311066531de372870298eb1c944118342975b0d7c5d648a99152020a639c6f3104d31c602e80610cd531be3f1885298db101c42b4c6b90de2e2a634c0a7014a0fbc1f8847f1381319e00e813f180531963ca8c638c6e20c2630c0db0689317e3c4854098bb0ecc62dc637106931660fc89b498af2efc5a54c5597462702629c3ef08422ffc4de4837878220da628c9d5042e0d1a627c795106d3136404878a98970ecc23b4c498f5220c2623c41b13792e9e05380a510de2e9a622c7d30dd61c82621c30f066131060fc8aea987f127428b46c580c2017436286930d3a19aa610c3ab13791b164f08c210d8a018402e866b0c4a19cc5d989d9108a30f65bd878a98771e543804c3989be275257cc4cd15f2020a61bc7d910a530662fe8c18986b034c19a4c2b842e1c8a613c5f90b561aea363c1f906611b164f08689139217043628c2b138230d44dc830f0d1227243638c210ce618dc05380a5184e212c594847c986b18dc6188c33985a26c2618c0a5014630be0788387023930b63018baa984f17043398c26984b0294051835f06f63092613c61d104e214c29087750fa2309a615c6891392170461086730c6e187c30e885310ae048429087d107de0fdc4de83ab109630a63ea8c278f162762612c9b1184703c408e4c2180c2017433886890cdd307e1da839c983b0c3c4134c1b814a028c1af8381023a26c260cc1b10d79305e0fc8338982b0bfc12a4bd78dca2f5a609c2ff1031304625685da981f1f443904c0d8ea22bb244cc05b0a4e245c44c4c0b846e1cda604c2370e69301e31c85dc980b17042ee4c038a8218d2600c7e30e412d7e2568b5e97ff0c5c1a24bfd8b56205a5fdc5ab103d2fe605380a3046209a25fbc7e30e452fd6339862c863f0c7c4134bf38f3e20ca5f8c5df0c9e2fbe2e185c515592fb61f883448f431b943d084af0e012fae125810697d325d404c80c901a22ab25f3c30f068d2f96372879717c71d2c3804be189de040a5efc1ab019e04025eec3ef06b922064a78880958f02a4051876117a1220e44184a7158d2aee55d808297b720cc4ee4bd986222ba25eac30f06892f363f18b74979706a41fd8452975b029c052837506ce2eb44e04bb9819e0cca5d2c3b5089d2356057833290ff25d404c80dd01be2a521a7c5f713b22e9441489d1177227045e58bcd13aa21fc1a789b4910f0834391487f8e7a07e45ea444b86ea0c441da8330869f17dc5d28bb913822f2c5e689d513b21f4c46a888713c217dc5d28bb913820dd441489d117962f344ea873d13b21b944ba80a701460264030805f00ba1c8c390820d17aa07b4134834f161a19cc42f87cb0f2e213440c86370d8a273433586bd15c6189c225827510fe0ebc18889bc869f04441a7838e97ab1e5c57548d58bee2e945dc89c117962f344ea83751052274439e89d90fa625d404c8ae304ea0ea44de8311076a21fa443c5f7174a2ee44e0882913a22f2c5e689d50e7a276437289750132021c02f87e30e461c844298855041a0b442be818907de0ff41fb8083137226f4454835d06aa0ea44438111052a23541c981d10486) (ReplayFast.packedGroup 6 0x26240104935932a0082494c979004124064bb8020811b0234010408b8116008201dc03b004100e601c8020806b00d4010402b80560082047c08f004100de01b802080b7240402d400d9202003247fc90111fd236648088d8810724d4041488b926a222a48fc935123d244e49a8912913f251c44f488d928e2232444c947111124764a3891c9223251c4884897928e225a442c94b110923364a588cc916b252c45a48959296225237ac94f0de924664a7893c91eb253c49448dd929e246246dc94f11b9232e4a788ca91a3253447a48b1929a236a456c94d11a122ae4a688b08deb24e437a48a392761bd2041c8ad0105227e455808280b7228c02d489d913a016a446c89f00b50036446800c9117222c006488991120032442c885001923ee3ec88fa952b00c454a4c538032314a664c6e319912f7e1b98bde99cb1cec6724cd38076334a663c387198d310639f8c40972b21cc5ca4ae780762b9a071c02f01c506ce04e81b2836f02740db41b5813a06d2180c09f0601039601780e4844700c4111422180620882112c0310449133601984cc89a700cc26944d180661342267c033099d16b605085ac9a2b0abc68a4d77814e35da5b0c03b16c12e4e0148b928b7b02a42de44e9807613a225fc029097d013601a804c8b7f02a42df45b7815216da2ddc0a90b7516e605485b881b3009406c430b814e0c2a0e4c0a50391073e05281ce809300d4024404b806a012a0e5c0a503952b7e01d8ade81f300dc07c423f807208fa11dc039047512ee01484ba861b029c186420b804e082a0e6c0a50399090601c8240847b00e411e44c18052130225ec0290979130e01484c28413009c1044207804e081a677c0a519dd345e0128d16996f156c65b43e980520fa243ec6e30dda1bbc00681fd10fa25344644d77855a0c326bac1b106e6113a6b9c047023935c63ea88549adf1a6c3164d6d89ce1cda6b5c53b0f1535a60e084809acf2ddc3984d658a761fd43c54d638a76165a6b0c4df0be9357e30685ec9abb103442a4d5b808e047a6acc5950b2617d26a2c7870c65229e0af847a913735243f48083114e253c44d8d450f4e1e9402d4d57896a126a6aac1970755354e14483a89aa3056441a48a5914a020a6a7c2b30529353634988669a970aa41984d498ca6351e1e988349a8b20cc41883d307a2194402d4d4385aa0b4c1a14d41881e34fe33e8856819f033c1e983329a7b0c3c1b38d3b87a620d469cc159066534de2c5878a9143016c49a88a09a6b20843804d3382de1b62698c799106534be30a85ee9a5b036c1a34d2b838a11f25e4c4df179134a644988819102003267ec72701b633f2693c72701b613142f94d258c7a2e7a55bc30100b62adc47349079296241a691c2c7058a0d0a690c28f0751347e0f68cfe9a3b1f4440c4d1b87660ea268cc3b3018a0cca482c94f1209345e05f816101b134560f382089a27011c08a4d11834211da687c3db10e934360f483a89a1713143974d098fe621aa683c7d110d534163e88b1a9a07087437787229a0320cc67fc7950e2d23ee3ed87dd010623ec20a4cfd898a2c6c2fa4cfb85220ea267cc193075533de33985ec99eb1f6458d4cf38d3a21aa678c63d189133be0c5815f039533b613a8ae299d71ea44194ce98c7a20c255fc3b10752058c55f47c98f2a207a3e3c7c700da1f22673c8e5121725344854ce58dc61f643914ce384620d52670c74f1825337e18b840707393376550885519b70fdc5094cd9846e0d7266bc06b00d21f2a66ac653106a054c35e4cd3885e2b7a668c2e50529333e332866700dd3336234845d06a90f96035806d07c9332e2d587d30e861e6440b4cc98e7a1c92663c42501da0d5a662ca3107762902661c31719830fc41a14b4180722d0265fc5f90b82304265ec311061e284265dc4390d4e219a65cc6e30dca29ca452c94d114932de24b8540996b0dac1a24cb390d6218c210887a928725344a14cb186220cc2657c86f175932b6218835c99570bfc40f4ca98e761c02651c3ef18c1327e37587e3185531a63e88b7898b30c3c1b38344984b036c2fa4add803a03046014ac7936203c44dc4849958e26e461286c5014e029456e85f501b620f44248367061e0d141f7886708fa27841fe89c0981f101c63483f113c221bc4e04add8cde309432e89cd15ba17dc2628c0f09be27143ab8ca2981f131461289d50e821b146074ac7984a1b1456389d50e8231642628c0f907a20a464f89d113c21b8c607886298b318dc362866f15ba309432e8ac70bee17d406d80f11362185462c834f0bea03c44d8853d09361274650c0d30bc53166337865d139a02a405380a50146255c0308829107a2124260837b0a32034c3b381010362270462ac38509012b1e3378c250cba273456e85f70d8a2b1c30880f1138a17d43ab85ab098a3282619c4ad09ed2b1e3378add184a197430a89b10bee18dc1bd882913a2034c61685e3104a127419a8ac718b1309656e86c500ba018431b89dd0ce21b3c306860f136230cc4ea8c251362029c052808512ae25e403089b906de20c441a8c490f2a0ecc4e88c5309760c3c0698ba3066a27040f684810e2e1d7c1c84c53803a139407c85f498731fcc4314c338c6e30944dc836f014e029418780d3177a0ccc4de83b30796270423e83ef08422c2c4f04c25814e))) (q (q (ReplayFast.packedGroup 6 0x174c3a587049c9317ec4148a0712fe26cc18886171c9207cc72e8e6f0ce619f433d88511cca18dc70c862f15220484739c2cf074139960f98e4706222b14738832f1cc939c62ee85e31c1212bc5e34e6f936625fc2fd8e491052281c0f98e5d1c8e110c42b840b081236b473181b301a61f7c736c8a515222f1c70c84af0bc539762fd8e4710a6215433e867b0812396e45288a915222f1c70c84a3158a221272cce5b1cb226fc4c58e5d1cd717ec18881f90ea636c46dc4e698bf6378c723898b137e0c4442a8cdd081222944548a9111822f1c70c84a3158a22140f7833501a627a40d980f10d8617bc2d28611146d2b162e28ac48947170c25185da9cbf04841ce4e59876a32c430b8e5b07ee21541da8e5f0cf619f418881f91052266c4e78e589b7b0d146a18dbd01c5399e4d7897b1ccb0e74596839a9cbf0c4442b840b08120fdc4df898b0bf6391c6f18dad1cc6397c0d94e639182230c4528e191cc32cec35d4e5f81a60cd40fc8e5d905228f272dc3110c2e26cc4bf89ff07ee0ed442a88570cfa19ec72cce4706660e741cd80cd1659395e2d58a4a9cab12b43834e538fb228fa578c12b15e209f2728c7d514d9393e3ea8a409c9b0a1c3c64e4b876a06a42274e4983f6380a723c311077e391606a83329c87006400a80389c8300fc12a454b8ef6152c3c04e3f9176236c13e839f1c7b02bc0954e3b841a094271cc2ef103d38de01f84fe9c6b139439b4e338b52205a6fec1f90dc631043f78dfc9c631ee45d989d89c5f07e46584e2d83f21c1a715c7d914e92cb61678b2c9c53163465b42078576081a713c6e70a511dd63ba8a67140a388652a8e211c4b20a45304e238dda1bbc5494e2186f217044e58997062207e43a988271c2e0cd437386e901aa03345588bc7095e1eac3834e1f8faa2a826e1c7d914c51dd63ba89ab13be283c53e8a5f0b820de42fd8dc31c3b20a45384dc383f236e26d7c2ef10391dd66d787750cee370a70dc82914ad3866327864b1571385e1bc8de38622378a3bacdaf0bf61dd46e1cdc31c2b295c709c82914b9370e1bc85fb062207e43a98dc31b630cd448ec8210ba61c123bac85707ee10242058dc510a60c442e086391c1636c4413861d0bb6177435e800500f61dd42a380d5123938463ec8aa09c1f07bc0fa8bee9c1b13144be4e0b8c7217045d54e098b8617145584e078c9637aa702c5ab0c0e1aea6d7c311141a280c6d78e039052281a6d7c67710ae102420585fb0b8225fc4d98dae9c0303c408c4bab8bfa2eaa6ffc57b157537f63828a910aaa2ae26fdc48509a537e663689fa9bef274c4cf8aba9beb03c42f74df38de237c62e388269bdf06cc3614ded842a08445494deb8b4a1aea6f4c2ff0899379e1c38de581e20d5a6f1c3bd1bc307d41984ddf84ae09540e982249bbb16ac5274ddb985a36c26ecc2f31575375e2038aca9bab0bfc1b8844c9ba7101c1a24dd1841a078a6e7c2f51039373620584091575372e5328dc98dca209a6e3c5ab09f93716050809d0d8127264e48019002a005c49a4dc39326271c50181f906f236e2267c4b1001a2422248c4910ae617742ed80cd09da15342674dc18dc61b9452c87f314b536fe1888826899f12c4481890b15621bbc2674dbd916a22a26ddc1b3111a231a48ec1b30a5224744634db98622209c19a8cb10dce1ba406a80cd077a2ac45e38db78c9612bc2ed4db5910a246a6d9c6e3104d36c62e086390d761af459d889f118e06cc0a4861e9b5f18e441385dd0c3e187437386e90d7602bc2b88a929b5b1af459e864b157536ae1ba837913fd36a61bc836713f51b1e1da86c69b4f1a9435380189b4b161c2c8851c9b470a4455f4da18b52168c55d4d9f946229041f8839c9b3b36744fd838313c936761b7836d13c5366e0cb81429b3329a431e8a5e9b2f0b9417481ea9b2b08d439b4d89807600dc2f84bf78dd62fda66dccdb1b11364e1fb84071425336e42b8c6d19b5362e6c58a7b0f3e29c26c8cc6d1766287a6c7ca7b14ee36363e987789b1729ec6c28a709b1328945b88a109b0f253c49e8d858dca1c026c1c0910d513606203839a9aff35fc302860b13dd35fe5248d7d8c1227aa56dcadb14c90136051804c9af71e643d48a6c9af3298430489f0930334544c04d7781ea0d5a68ac3c110652d4e18582b9055a1e32595c9350c7a25da4d6c06b028126a601d80390e6d26963c589950f9d26460f3899093432f1c0bc88a49303260441846c786220dc4363499d87e20da422649998a7a126a4cac78b05661e4a4c8c2af040d263618b83f106d22b2a4c0ca2b0c7a28a24bec73b16a500864b0802092f325744c0496f92de25f24bbc96712f125964b88976929f25b44a7494d92c625324a5c9591295251e4b58946927b25a449e493b92b624ea49cc95f127124d64b289349313106c595409792ae025a494c957125124064aa8900806b008c01a402b92a200aa4c2c0271a29254e16c8d76809b008c026404980460122025c0230095010e04d80428083026c020404581360112021c02d008501060168040808b00b4022409792a6025a00cc019012d005e00b8096802b005404b4021931a00824c0c985004125f64d4802092f326640104977935a00824a7c9a5004125364c88020929725f401049479342008249ec99d004124ee4c080209273) (ReplayFast.packedGroup 6 0x17f41bb83111c2e0cd40f78e9d005e00b40814149849a28344d989b512b625fc2fd8ee310ae214c205840907ee1f445d987df1416229446081489dc7278c4bf89b30ce619f433d80f10bde17d430884c514023b7c42a85fb0b561d5c3f088a511223b8602084fc9dbf0fbc1fb8de713fd09361268edd8bf63714734414986221af40d98147077e0524553839f1d1b09d43c64e6990ae0fdc2058e171db61af435d8e678366230c2d48ab891c320f4317424d8bf6238442a82f3049923862fd8e6905e7028404e86c2849b3b6c33d867d0c2e0c44126897b158a3a0c1da8e66849b19ec33e83111d1a0ed41b8844d089e0e6c1ce82f305f21adc30b8ac5025622fc470889f196200cc001802d0062093413e84fd17ee263c744899e9d1b19cc30b80f10bde17d430884c51b8f3a0c016898f0eb6371a741c3791d1a3a0a734ce691db70de47234e699c2e17ec1fb84090cf619f476e835f1cd20e1c4bd8eda9cd321441fb867b0cfa19cc7344edd87de3b746f2897a9dbb0fdc204867b0cfa3b6e45288c11db306cc6d086c29b9f1f846e74ecf881610245484dd3862e374a75ec0db0bdd3aae1f78de69bdf2a443d78ab89b3339844528ec1118215446f7424f849e3aac75e8d9917793af6755824f1d9e0de4755824f1d7a3b3e5028ecf14053af6755824f1d7a26064c08a5507820c445de8ed7873a186c42b49819bc62954204840b1396265c1ca8981177a155c3248ab915223b5633f8b269d8b190c5de4ebd9d56093c75e8ecf138e3b1275ececf1d793b4e4f88a1b14963a245354ebd938e264c75e4ed18a52248402d897300193b3e31e8bbc82ff05fc05a812a9d9b06140bd81049d971b8c39f87049d6f060475b4ec9917604aa763c01712753b1618883c1177a35241ce88570ca219f475b4deb8ca237aa761cde713c53b0655c8a910cf6398459d86511b761b023b9c77304f93afe078811a9d7b2ef43288d490812102c18883c11962378c75b81ef157222841cf8a9111c619ec13e889b10a53ac61fb840908163ac275dccb11bc63ae60f78aac9d63378c55c8a910cf63ac275bc3111bc60ccc44680af1d6b22fc0954eb39bc62ae2758c8c315222cec0d986c09d57093c7558eaf9d4a29a2755c24f1d563a943b74ead9142238c13e476f86220f04419839b10aa1e543b782750fa21e3453247778eee09f271ec3111c8e38f41994eab849e3aac7528a049d57102420586171d4a265c4e58ea986f20c441e08bbd1066385c6588e470666155c0f780cd0ba22f1c44e8885104e22e445886f102563a9e13e839e9d4b19345de4e618cf6398274dc8a51d362a42751c4ad098a13da065c5fb114a2a4470c8e930bba176c25784a7178e032c4404ea1895a13ea74fc4ad1d26176a74ec5fb114a2a4470c8e9d1d26177274ec0d101923a6e5e384a311013a6626f873691073a5c4138705063a220a74bc6e90dce22026dcc5c501c91dd63748224849f1dd41278a6714d228146dc8a3b076a0dc47178e249b7320a453081f91396265c18883791c5e0ecc19a80cd01a627bc6dc885710aa19cc2c08e97143236f40c383449d2f331c1c389cd12ce03c42fa835706b21314211820d1cea33245314e5d8faa29926dcc75307de101c50c838708f20bbc128820d01e20d6a127c7751b72283453e824f1cba27da74ace1917563a4e2e185c511013a46177847e9cbb034c1bb89db134e0c4430b8e471bc60cd40f78e491cba102c20487df1cb53a3e0f48292849f28341bc8a0d0c2e276c4d3824f14860fdc6e8ce490895093e07d89db134e110c7468cb113b617ec6f18443134e03ec7468e830812102c7238e630cf62a4470c88a5178e224472d840714420e1c1f7831107663744413847903be0bbc12785db0952010a746cde31c8e07bc7248e5d081610244288e629ba320842218de31c8e03ec4ed89a706223a0c1f7840b080e10241cb8e63144219ec1c380f11cb637441ad4db99b721dd2745c0d5019a2f1c44e8ab11cef2254108804304a536e66dc8e77141d3a1e1da8d749d0329141f88a229cef0de44ef89ab1cd638726dccdb91cee36a44148e811d0e215a744c0f117093a1e503837b13c617ec33980f10bea17bc262861114021d4425684f70d5e176c2f18821065a2bb2740c37b13c60d7c1f78de49cef0de46dc4e759ce608dc2fa869b1c852e163088b849ce708dc2738e429cb312b42ef4db98622185c72c84431b7239dc2fd8e471bc60cd40698e811ce639d4741840b0812398c33d8e869cc717ec73181b31b593a0e18885fb066a034c0668de31c8e215442b867d0cf63a0c743c8a5152223045e38e191d0b06cc2d486c29d070b2416782d3049e0e84128812b0eb622f444a80429d031d4c73e8e6b1cff00b401882529cfb026c04f82569cf704843174e79895a1d542ed882115d939de22183110c2e07e40f781f50bf6391c7398e751cba3924428840b081236b473181b301a6396c59d8b570fd21aec3258e0f1142228e41385df0916228a72dc5fb1cb539d6414899a9c9317ec42b867b0cfa215472381ef062239240fa81ef03f20c443258e191c1e228454888270fd61fbc16788a309160e6c19785de9ce720a44e74e49958a39242e185db1cdf122c4134e499112221445f88a9025639ca6dcc311136625fc41485fb140e392419a8db91042)) (q (ReplayFast.packedGroup 6 0x3c861bb831110523bbc06983b5066a07e451e4f1f8d8e295a78ec67310e61ab61bc86ad10aa1f443ec8a751e3a27dc30984df0e6e17cc10680f1166a288278ec37906220b3c5378f1b81a6325a78cc0d30bbd1ab6339840714421ab44fb8f178c2637d2356c8511c2e1d641bc89db134e0c445dc8f1514ea3abc78b8ecf0d5a3a4c6164f17967615f440e8727048a30d278ac6730eeb183454e44d990ae0fdc2048407081613ac188885309b2290c6d589bf13161d643ec87df1d9e22a4414889515fe28f470b81f91c5e0efc6e68f150f56010c381877504a5136642987d10812101c20583ef09d60c4443989a713b628841bc87590fb21f7c53a8ecf1152225457f8eb313ee010c0e38613070e377c1778477076638bc1998a6f018a1d7408c87310e5e03a411b84d912dd3ace3ac837913b6269c1888eb31e2a0b3c5374f1583f21eac19a8703018e3a5a789c60716593aa61e18ea9178e3c4632887af10613aa632983c5106937ae2d586071c0a37ac36086531d513c3e17d881e87870f0c786c7b110651e9e3d3883286fb0df40d884529dbf17ec18b83451b7a171405680b51dbe1772785c4c516d93c2633986111be93c1e0f88e9c9d5f1bbc10887229cd701e47578e6a9e0b1eac3d68f01912a2272735c079141e277c4d58a6906f23c047358a709e071aec0be86c29e0301e44148a7c9dff16a42aa88169dfb17042ed4efb835e056435e4ef9815a038a77bc2c704a937ee6fd81b48ee707843b94eb79142238c1e083111d6d37b63768dec9ddf0ddc5d04eb795de3adc7774ef585f61ec440c4ef384ea1f443f0827d11c622843c689d69de302846d04eef873e07bc13e4eed841a3392775c90d09993ba659a8a129dcf3a4c4134edd8f163b6e420862c9d670ddc5dc8eb29db30ed46ea4ea9834e2aea710c5850b7526062c585408edf3884316407980f23b644cb89cb140a0de44c086170ede102c2048ea89db33a9403c4ec38b521aea758c8b104f9399e35e86bb02f2399a732c3f71d0d398e2d3879b102d392613a839a9c7b00fc5c88105018e0392712c61f0a92188a710c1970c65380e0d98dfb913e231a6edc2390e6d374611983549b8f1cbc5354d398afe13da596c03f049f13f46fd84fe82930c4469c4079862201e45338a0506f20524636885707de0fdc51d824f1432379c4f74149940a0de41888149049f034c19a81f91c490526502824f02923882167c75d168905264f78673140a0de44e5899706220b3c76d8e1702921d644148a6103f20cd406685d10bb2209c38386e90dce155c55648a386220ccc1ce839b019a060c59646ad9d9e3b9c2a78ab8859f17dc2ff8a491bea286455087d9153a298a0a4c61713de19cc50283791396265c188814914760b3c42a8b310fa21f543f08a65049a060c0c383a1068a09d450c878d1c92210468b862e859f27bc1f784071bce2862126c89f12661a0a0a4cac51c2e3b6c18883f7076a112c42a8b3107360e740f782cf03063a6a03cc14900f2215c205840907ee09344d9897f1406170431c85fb1bb50936356824d1cc91ab642b8edd0c72193c3258993138e0de42fd8eb080f319dc33e867b1326271c50185fb00f2385c76d8dd108120fdc767889f1c32231c76c41498c2e0524356885710a6102c20488a3136625fc3ef8a9111763864701837b1b8d380e63689fb10ae0fdc4ff83ef1d85371e1de8311196238f414d839e9147371c126c64f0c96034c2fe837710ae102420588530622385c19a8dc503f207bc12688a100f62d5c3f48e0f114534e61df8d389b8f193c42b83f70812102c1f78c6d0bf6385c6e28e631c06260a356c637062219cc33e867b0d5a26cc4bf862f0242371c4f1837b01a60ccc1de8e191d9e3ba26e3c97f136619ec33e8dc71dd3215476fc3a1073a0a741678e191521371e2038edf13f51ab63568dc69dcf214476788171d07155c55c46ad86ee1ab435880d31d06026c0834e838c2e01e2734ca9111b609f2724c0f10bde18440268e489b8f1ab435786730c2e0c446e38e83013626dc4d78379080e0d1459a80db042e274c5c28e690be93a0e33d83111c2e38647418ee5880e260c7674dc78d5a1abc3398dc7013626bc07885ef0bea1844734c4c513861d6c27e4e4981e20e1c08a84651bc9371e325864f0d5a19ec33e86730c2e0c4470b8e19178e22e47248dd1006600044bd812b01e20e742f783b50c22371a724c3ef07ee3b3c701c98b1bce25ea0a4c1491c0631b44fd89b70bf639947344e03862219f433d8e03136625fc4fd85fb1b52101c5508ac51b7a2cd46a180d317562a4419a81d31d25380e7248e029d0b09f41d04e039c06028404e85fb0d85380e30b83110bf63b6c7018e839ba200bc018834b130537461bc8dd11d05380e1bc867b0cfa101c20483f71306229475888c11d09052618881491c06215c20584091cca26cc4bf837b0bf6034c72383330d760ef46d04e6590ae10242058e649dc707bc19a4e658bfa0bcc730824c9c07185c188867d0cf6392450689b312fe0dec2fd80d30bc6391c1998335076a0ef477188551cca380a771c67b0cfa10244288ecf114a368455c88e50aaa0c0440d4bb986220efc5dc4e498c2e17f417980799dc601e237ac0090de901e606983770cf619f4188824d00f2392419a4ee3881219ec33e824d81a6) (ReplayFast.packedGroup 6 0x9f2593cb271e8e3d141e083110666034c7a14f478ce6101c4fd8f4706f637d44f14f498e96281a7a3c6ab0ce6101c4fd83f7081626cc5de83c30caa195c55c88c31bea17bc0db89e301b6180c6384f4586f63d0e30789e2964f25fc4d98b271e853cae0ec81fc9de7034c0814eb788f60b6c753c2b7061538fe26c8e3f07820c441bc8759177a20cc1e183311e5a05243ca87af0f3207bc753839b1de62152753c14906220f044288f41178e3adc458861b1d4d38fe26c885706f21024203840b10a62ecc3ec8f2b1d8a38fa795c7df0fb2378c204840707821d645de883302921ebc407889d1b9a2bfc7954f43977a0f0c32b86551b9938fe57781ef1bc63d0c11288d306220f041998bbd029238fa7a1c09b013e3cf63ac82549e5700b46ef4e01870e3802794c63717793c7617b844c9dcb0dcc5d04e918b0616e2734c6ed104d12f62818495097939260698e589c7b1b6c37085870b7137e641087209b7307e45e746f590a62ecc3ec8a7289b30c4426c8a0d136625fc37a89ff07ee0ed442b8f2d10aa2cc43e887d51416220c50387b91c921e32441c3b50622112c1cd839d03e607ec0c18e688deb13644bf895b136a26cc50683111cd621cc37a8a01110619cc2ff8f2d1052281c2568be514163a44501867f0d02170454888270bbe033474b488394020134221897f13661aac6fc833b1e2e278c305837b1772215c4298f2d08161f7c45288a91052230445a8a07036e12b406981011b72177a37ac4d9141a39ac37a86730c1a20a450388830bd937b649185ac9107131426f897d14111bd67358df910a618344ad89b50fa21f6450484df0e6e08e411b85ed0d5b1a543488e4289b339ac35684d906f238f46f644d98d5a013426c83111cd6110c37a8a511e3a0de43398f2913ee071c3078f170db61b7c5108563080e0d142dc80db0b0a17ca37ace6b0dea220a748c65d1d2218b436e8535038a2c3c553884c9d233cac31646f5809a0de43ac882904a63ba479686f51d222154550840b1c2e0de435585ff1c8e3cd459d857d1e4a13dc01f84ad13e23c5c50d4e9186f21d641298ee91e5a385c35585811d221a0479e4253805a00c44cd81f904a53a461bc8ee91c2e17fc7238e911dca295a748c5ff06f20e5432e8f431c5e12b47484f438ce61aac4cd8eb31e6a183c0be89f101a62e4237ac311131e292c0fc8e7f066a247437a88269e83028404f881c9e7f029405488490db93cf62ff8e471e693cb62048b1d8fc221523e1c7c316393a461d98e911c593ba673e81f9139d3b960fc8e2f095a39e41d98e2d0c6e3a463ca884c9107220c7354e8582f206da441c85710a61f443ec87df009a20a43b58e1706f21d64723888303f23a1473f8e7d157237347728f1712f5220e525899b139e371c2ff8dcd098a169c25484f68d8b220c05280a90d8a1b8237ac6e70dd23cda356ce6b0d5a0de437a8ded9e5a290a37ac3791dd20de47968759137e262c70b885710a61f7c4148a3d1c5e0efc73f8dcc8d5b136435686f498031bac60046ad8ce639ac35683791c2e0c443ac84eb1cd6391c4148ded03f239fc73e83351572034c48e8893104e010c37386e904a600c479b4ded86221d6433983950c1a3acc52b867f0d02170441389cf133617b42f784c509be036c5358e911bd93ace5ca865d1e7618bc0df814101822cda6f6c7d91bda1c9a748c5c10622033409380ba9107029405486de8deb13ac26c8e6b0dea269c4ed83790eb2215c636885307de102c2048a210fa21f643ef88a9152229d444a8aff1d6627dc02181c7070e3a446ef46f58dea220a79dc65d0d121b6a79cc5ad00b6249a79bc3111bc6391c19a8f2f95662f1a73fc4af0f5638b2441c4eb06220de43ac885718da214c3ec87df10523b4c0fc8e7d066a24740668e7f11063b3a790c3b308f51bd6735837708860c443558bb910ae31b44298bb3081610243ec87df1d0a20a44cd89cf1d9e22a445280d30c0622d44608335036e07bc0808e9301ca1bd44134e8586ee0c4478d44d99cd6136474288771c7b0de471e8f210ce60c443558de31e5e3c8c5988855137e262c51b89e90fc2183c2ff8e471e6a061c1a28df514253cd644f8a9112661a0c2e08ab91e6712a4798c6410bb53cbe33983f71b2627a4793c60f1be93c861bc86ab1bc62ee47908b3110aa3c8c3f089bf131628dc3058f269e431d641fb89bf131628dc01f860b1e4a3c8271ec3790d560e547968961138238f44f4885710a6336c1f787d10fb228fc797860f01e20d7411c85ef0d2a39ca797c72f10521daa796c3f71e4538f65b589bf131628dc42b8c6d10a6102c20487df113e22dc4638e3c9d0b0134188844310e6269c4ed8a5106f2378c78e8f2913ee071c3078c2f1442101c1a28b351542083c598818705a61f540418dbd11c602d47424f2b8a7614d42dc4f2986f2378c3ac89db134e1aac01f860b17723c9479088550fc23c9e0698b9102fa227c46381b69e4b2cec2be84fc9e4321446e685a7102e155471b4f1d94a2276c4d38443009a1aac42b8c6d10a6102c2048a210fbe227c45b88c71c7a27dc78bc1c7070e183c6114e3d86f2182c5dc81b71c79136673584d91e3a21dc1bc8ee99e423c5c33988550fa21f6479189e9147e184c26f87370be608340788ee89e2f19cc1fb8d931e2e27a2791c3b51bd1)))) (q (q (ReplayFast.packedGroup 6 0x45408d81a1037617dc2df82ef08c20c1c1d583a9052a025c41481430a7625a43a584dd04de1cac30887648e571d843fa89630f1616ac3e444dd85de00a401180130022003c12e82410fea1e2c3ca881f0b3216ac4a684dd0a3116fe008800f12ce3b5c1ed895d00ca018c0118067004e09a4139820d06860fbc1d583a902860b8414a8097048214ec3b087f50e56258c2df8b5d0b2d3b9e1c58fa712ce3b5c1ed895d06ce0c3c03280630052008c0098011001e009c06d8345068e0fbc10683ab075209a40c982d902860a5404b869b0a7618b431b85fb1dce068408686c30b3216ac4a684db0a2d3b9e1ed883d08f53b5e4ae8b2b12be3b5c773895912e20d9c8008967038e0d9c2038317004a008c1a280db0c1e045a800c40712aa254469f885516623b7a773c0130022003c4b78971105225a4069836f080e0c5c4aa8951066a31b442a8b31068a0d0c0e981871a8603745488e971dcd3b5e4af895d16563b5a7d3c60f17a13d5e32a88309daf25c41b383c1080e0c5c4aa8951177a21546368b311dae05244514bd1804a008c7ab4b2ba0023e9c802900117a22194438869d1655405e24385269657259c0078011002625bc0318d9b1656405c752895ea02f2efc1d55011851e025a802cbd120023ea64378fa8a0032f448004c4f87521e341d98c4ea0030044007801310d6218c210887110de257c4b38ea512dd3f963268c4897a325740098011001e40047f2842b01261f444aa895100ce0c3c7b486a712ce219c437896f0b762f4480287f3128e340c8088b2b104e352441a88310dda0f443d7889d110a17ec562501180260044007864d177a24e409e90110c694016009806720092f4601480230026004400787390e821d5c4b58bd11299405600980670f061502809c13d0c6240463c483b0a01f0114081500787662132801c74f1b713f964ae87d1200205d4353842b0126004c008800f10ce21c4437896f200e251c8018fe512d1401e00980670fe640164b685412009400e39d882512a2004c008800f10e221bc4b3896f0f520d9c62488170ca61ed440c8d231de13f96215806300260044033800f105225bc2e08fe5126a3da44b386711d4a18bc09e8938a003257403180130022019c0079003012a10a43fd87ff0a82400480788290b823f9449a862d1ed219c2800c95d200610a43ff80130ff6019c04a854112da401c1879000a00f25a48038fe58026004400785c11fc9400e4ae80970b2a163c3fe87f92006403e0098011001e251c4b6830f15ed3f3601480230026004400787390e863f32800c013001e0044800500d8842402e1ed83a8a00725b40098011001e400c438886f12de40168028b9ea007018c0079003028240262108866a00f004c008800f10ce21c4437896f189240160098011001e18dc3168b2aa007004c008800f0c6a170449a500195ee251a7ffc2df0615392e1fa8e4a9a7f102c69f4ffd86f62e827fdc0130022003c31b865d180a24d25aac7df16a93fe6229815308993fde43688629feb0bdc6a1881c9fe718442f74ff19c323fbe06a85dc9fdb207422486c29fd717046164fe98fbe19ec4294fe796e225827f2c69d12693f8e17b8d4310313f860818e85020d3f7e18382ec9d23071c36d86dd0c263a427eec7ff012d3f6e0118f169fb308b4211835a9faf350c5484fd583f60f1c1984fd3881a350c42a4fd1851e1e3207fc1a101b6009401185f701fe045c4ac4fcf87fa0d0a7e6c51912993f2e35280969f9338247e3c8271f8b1bf42ef4fc39c5a07e47e0c5d906691be641386f90bb53efe19a86ff0bc5329665288549f7b071c23f4fbb89be25aa7dcc75303f21c0a7dbc1a102293ed60d0844e9f37018c01280231f353e8e0fc895512a239fc7d18aec9f671b9c3748ab09f630194011802704de09cc16d830c9f5f17142e18aaa9f5b0bfc1284fab8fb220627d4c8651f4f1a9c3528429012d3afe01280231d7d3e9632689669f471b9c7d0c6e91559267617f899c9f3f25a47cec4ed128d3e6e08f811b031a0732710c0290046019c28d8e210a3d3e6616a8aba9f2f12bc7cac4a715593e4e0c9862e9f23009401181bb01da04527c7c191039931de0fd8c769f1b1ef43dd806e9f17111c0804f8983f2283a7c3c3ab05620ec27c2c2cb03b609ea7c1c2ff0eb220727c0c3cf035611527bfc3451ec20fec4524f7d90460cc27bdc43107513de64e68017002a25da7bbc62f0c6a05c42ae806e955707cc55547b587a21ed44194f738dd20c4c41344ed8dc61cec3ec84ed0e413dbe0198f7289db1f64429857d09da00cc42a8f6f03121cec37187a91e82223c48a87010afa3dd624284cc9ee72ae47b244ed8fb21cec37187a9102e13b43804f7182b60a8c55c4f6f85a233927b6c827068a0d0c37680dd01be2a527b5c6a50ffa21aa7b4c8711a993d9e0c980f89ecb15f47b1c18915213d861a282d1068d3d7e0638f5d862a0cca7adc763008e146a55ac6eb15693d6600b8019006d3d5e0e3811e9eab19fc5ab4f5386f238ba7a8c0a1013613fc4e14f4f8cfe214a7a6c5c10c3d3d1e3058e369d671a247594b279166230c07281b70201136673584d91c7e2c9c7a34f4b9e860e6a7a2c3c106222ef41e18f4510ad3d1e42b897f13660f041888bbd07863d1632a865715720e747968b3103062a427a1c1d50536) (q (ReplayFast.packedGroup 6 0x4c008800f12de31863268ba2837b0c3c1b080250046318408b410b80ca018c26e810b07da409c4b886930b7e25640de8fe71dad3f763fe8fdc9fcf13744b0895d00ca004c008800f07de0fc449c83a91fce21aa0dec60f004a008c0de80ef022d3b5e4ae830f09ba25841b0800f0022004c085896f0b7e256463083cb0c1e00940118ed6a04f13744b0800f0022004c085896f079616fc4ac860f12ba0c3c1b0802500460ff41a280db1daf3ed408b410b821625c481386731dad40ae5858946a04f13744b0895d021625c41fe830f06c23184813502985c21e32813c5bf12b2183c2f74d8795fe088a62ec2eb087d042e2df89590c1e1a4c436886310ce317417590272052042c0778d870dbd40a63078957004a008c08b85f3037a2b7a813c95d0b7e2564307830f09ba25841b080250046318408d4c5d89ba25844ae80630026004400783ef07e2219c43289390d2e1a643468c5ca04b0a3c21983b0a047190c5d150118796113275cc1f51d7139161e48e4484930bbc1068023004e1ce4124826d12b52e961b083f117493f9e17280970ff20a5262fc3ab127116fe4ae830f09ba25841b080130022003c2df8ca712dd16fe26e896112ba317c4b385bf07de0ff44b88f9590da35322dfc82912d2257418780d309ba25841b080130022003c62f89670b7e0cd40fc895b03e6180c7f383c9078e03ec1c7895512a2008c01383450686036c06e820d04de09a439c82ef08a603f480889350b8219047ca85dea0231a2459b85f50c1a13147508962a003215c598824c9fcf0c3c5d04fd791023d922dfc0130022003c2df8feb126916fe62f8967001e004400984dd12c225741b0830f194e25bc32e80d301f61a243178f670b7e25343068b369f3f0ff458545bf956616fa76bc95d09ba3f9a6c3c589012d317e0098011001e257426e80fb071e0c3c4b083610046009c30481b118be0d0c229820d05de09a449d824719fb034c0834c5f89ba25844ae83f912aa25441fd8c5f183218240d886c30aea227c49983fd175617043434c5f801e0044009895d09ba25841f8893907fa25c41fd83f907de0c3c1b0895512a2019c31b8ba10c72192c32783b3078e24d455c869d07522a44316886b0ade317a653c3cb174131766cd809717530b941d84b2b8202068436d4ab38c02329a3cfc96900260044007896d0f3e361a26ec0130022003c26e893b0eb2257459589710026004400784dd12760d9c1878ab3128e085c1a387d919f92ace013895d165625c476b80130022003c26e893b156625a40148ba912de3f5c38b830f06ce3e944aa89510eba258c80f85ff18ba215442983ef081a400432686550cae3dbc7cf8ab9105e2a441998b3b0bb213da800d01f12aa25440098011001e20c45cf88350f5e253c1d983d307560ea455c828f152215bc33f8097027a24d262ecb2b12e23b5c009801100ce003c3e887d5129e1e2c3c6828f04761cdc2c5853f012e107c34f813d075631743174fd7861e0d9c3ca88311066193432a865707a23e7e4aa8ab9124a3e947eb88171f3e2cec2d64fd792aa25447eb4ba980260044007893b0b7e2ace1ca8ba9156623b40fc875306ce0c3c22183350662055c1ea82a30556095c71684ad1f4f22440698042956707e43a98367061e254419a83311f4e2acc7dc4fa782ae110c4aa895105560f5447988a10aaa1c14559c6e90dce2aca7d2c40f068a061c42b4ba99752312267fc0af02512ea61b381f9061e1d4c198882f1f85137626e8ba91f4a2574595897109ba2ea476b8fa719fe0d9c31b8243061e25540098011001e19543218657126a183c4a5901d1742034c34483b307a220bc19a862d0c5e2f1c44e8521027a23340fe81d303b207541a188270efe0fbc800894f075215bc8084cff86ce17dc67f8963061e1ed432b90232043183c4ac4fa799fe258c0098011001e3e9c810894aa04725544a8865501a60cd42568bc703e638242ef5021861e0d9c80e80cf12aa254480f865517422ae44178f9f1faf1f7c7eb501f87a23c3280ec40f01be0d1280dc4ab0a9e13da7cfc75712aa25444298855102e062420685a10b4e2aea67fc0130022003c7d2860d19fe1d843b18f9e99ff00a401180130022003c013851f0a36166426f894709da1f643a0896919fe205a7d3c38b17a12ea626e8b2b12e22574187895512a200a40098011001e009c62489691752258c3ab883510620f4c1e887950f5e1c5c5e3889d0ebe251c3ec85ff1a062b147048e6911092ea662489690052009c3b18ba90e2d1376121895d1dae2cac4b880130022003c4b784dd1f4e252a802c0d30c06018c0338ffb0cd53e9e0078011002625bc1ed8367061e0e54221872b1f4e40144b350198cee215c30f83ef02420eaa802c60906ce0c3c4aa80d317420cd41538ee7200a193c3258b5ca00b35041538e61200222444769005035a0f52802c6c3020e16ac022500192aa254470488a503a607542068d231a860b5a7d3c00f0022004c4b7844312aa2544439882912d2180c0698ba1066a3fec15381f3109a1e5477388210b8617147498b9d0e02221444984af113a01140a981069dcf034c3018955185a177c0ad855316bb0f5444688f08f9317047e3472b8e9616fe414896889bb0044007838b1f4e259c76b83db12ba0d9c187806500c6009401180271dce) (ReplayFast.packedGroup 6 0x313c62b8097198e252c0698da10d4e24d47b4904a98af003c0098011105225bc4ab8bbd12722e7c4a78de901fe018c3fc8ff510d6366c62b4c4f8ff60b846274fcd80260044007882912de3f344b8895717453fd63fc86a110d5255e53f8de9001e0044009882912de03fc0148067004e18dc326864312ce24d4346886b12ae18bc31682e90b1e064c2a0901506ae1fcc38b825f04793f3603280631052110c1f68a7f1bd2004c008800f12de25544a88029004e2a7c5d1901f0f2a1ebc32b86430e2e2f1c49a8ff508020fdc1ff8939114a0eac1d4856f027a0b8404b4a7f801e0044009882912de29fc4b88de901fe0d541af835d01b61bdc4aa80f11296034c301901f02023f3432b864d0caa227455c88cd118641640db84430796329c81d905b86720c4c12181fca0b305ec0be88569f9b004c008800f105225bc6f480ff06aa0d7c30180d312aa25445d185dd106a20c4010882507a61ebc5cb83351c1e24ea53fcde901fe0d740098011001e20a44b780f701e2252c06986031b4224d434e8867209621c44b083cb18b6255e6f4886b12ae0194031801300ce18bc3168a7f0b1e3f342a0504b9bd221ac0098011001e20a44b7806300ce259c3388ea50c9a24e45cf8fcd129d3d161a985f49bd30fbc0098011001e20a44b78f45209625841ba83cb20b237a449d505980ca415c07f8023004e3ec41a6826ca0af0b74186504b804e00a47a287170f2a004c008800f105225bc82580fe9e8b0fbc0098011001e20a44b780ff12aa25447fa8021084e106c4b88f4512bd3fd60098011001e20a44b783750796113422782ff05fa06844ad876312c6415c4a58ca71ebe06ac18988250022003c00980d30bfe20a44b7895512a230b47fa85dea0af03fc012802301e20e2408a4ff58caa3fd282ac94b126a034c6d05053870e41460788b4ea09f03c43078b36a09b10c4435504b883634544af50499066411e0078011002620a44b783b307820ea449c5045886e10e404b504385ce08f2820c2e9047940fe1c381c708ed40f618a8826a07703fc1aa835d207303c41c95037837e1b6281ac42710c940ce2138970a05f0b44817503183ba074c198502f858a1132813c31b202717144134ff5893e2ab2584c4ad16122e727f3c64d10693f363fc87fb2026025a74fc6431069378659b89349b43170432185dc92bb0bfc395c5ab103916fe1e38de08b6f10cc1d444dd878e0cc4124c2a1089906f606680ba82170f240d7844e81ff13744b0895d01fe257c1f883b5174a068474f40ff92ba004c008800f0b7e256439585f709ba25840858967037a18444b18249032a065c0c5813d126a18e42e085db095a25a407f83fd12e213e6433882910f503fe2df89590e56137408581bd01de17dc4ae896106c2259c5628025004604541c68243061e3914308896302ea0d1407f8342849306f439585b7086a09244b840ff81fe0f1c27c45b7837a024426e896112ba019400883b107560a541d98da107fa16dc4b84da189ba16fc08581bd12c225741b0830f12ce0ccc066833102ea25547f38345089a068407182a101fe386445945b789ba16fc4ac810b037a03bc4b0895d06c20c3c0098011001e1cac4b38333019a0cc4722809300ce18442db896302ea1a9c435819f0fa21fcc0d0894709d23f342d58fe708aa340c7c18ff51b411cae26e85bf12b2042c0de80ef00c60094011872a9fcf13744b0895d06c2004c008800f089e2e9462fc3b318bd3e6e33b8b708e57045c7c785ee849313744b0895d07fa042c4b385bf06c2350442a8b310e5613744b0895d06c20c3c6a183fd0216259c2df895512a236f454880cd1c320f1c19941bd89ba25844ae824912e20ff408589670b7e0c3c1b0895512a206f43958d4110ae215459886b11a86113c54883c71c3106f626e896112ba09244b883fd0216018c0e685bf037a2562395c30f12aa25442fb8ac51a8221545988dbc849313740858967001e004c00882490d3a24d43398063039a16fc4ac86390bf61aec2cc872b184e258a76bc36117d9244614783b08e5700a401280230c22045c2d2c5eb0a2d092676b84dd0216018c0e6872b07663f9c26e896107920f1c2df89590216259c4ae830f06c2255401280230bf624441a2834301b6092408b81150c220e344b182430bea13144148969095a13dc27d85a51e020102488c10b12ce16fc4ac895d061e13744b0836112aa009401185fb068a0d0c22980db0352045c08a8611071a258c12184f9000e17140668ac50bbe0cd432584ad113a225e46681fc89f325544a880e3116622dc70c8ab9112e24442d28e070952128c020888109f208742be84d28e57257476b84dd0216018c0e689670b7e2564187896106c225440098011001e3a7c1f783f907f621ac3e88fdd128e1cac19883331a06409c7cd838d048639140668da1103220741548ef09b4317ec4aa895108920bf46d08e5b10fa1b04816c57d0e41409e4aa89510bee18444b185ab1c8a3fb440e85d905fa13dc2648e5a9d3f042c4b385bf12ba0c3c26e896106c225541a283310666113c22680ff054202b40d48e191166038a07fc10b12ce13744b0895d06c2113c0d4844d0b7e25641878951004a008c06d80ff022e0454308838d12c6090c56280e311660cc41a188cb0542074c74f81fc9daf1374085896712c2))) (q (q (ReplayFast.packedGroup 6 0x44007896f12da25c45958963129601944af8311004e3c6c49d402792ae25a407f802300260044007802704de08c41068c4a80cb004c008800f08a2255c4b4896d12e2258c07f806508362d3c4c483db07520d540c982e1041a29fc6778477061608c4625cce5128d2cae228896d12e2004400780130f3e2f4407f89631656313c62583ef0836257c73587612055312e03181cb12da004c0078011129603fc1aa8de11896257a6f0c06507b60ea423b82e104ba0c2a625c3111cd62e8412e8c4a989f114407f842501ee0d5a4b6c0ff084e31ac4b6819b06ad2cae228887317a2258c4ab89690022003c00980ff14fe10940df835508f611fc1d983db04ba257c717893a94ff1e7c306845110e6004c007801112961e7c5e880ff14fe313c1ab80db01a63fec5954c4f90e603fc21180970b661b5c32e900494ff19cc59480ff0052008c1ab83550bd61a4428b80970d9a0b6c23f49638f3e114407f8f9112da29fc4b1496d81fe109c635886f06aa21941748fda92c7114407f896d1bc924d6149878c8f3f258c6278739002600440078451088603fc3cf8ebf12963f344b88faf12ce255c4b484ad0026004400780d3126a177c06d85c11bc13ebe4ab8969095a25544a880d31612178c2ef85570c9e20847d78aec9f9b004c0078011129603fc031842706ae0d5407b8fcd12ce072c810896f10de219423f825d1fb940864ab89690c9a034c5594fcd81fe3eee2138f688f3f258c627873900260044007845101fe1e7c1ab80db01e2252c30a86ab1f763da44b84fbb88a2110c49a4b2785d240a249ac95712d212b45e880ff067625540698b090bc6177c08085571042171482c815515da2c9c0fd8ab88f3f255c4b48963095a004c008800f08a203fc03183ef0836108c21284270282025c4b888570ce61e7c4b78fbb126a18bc32e896d0c293eee2e086770bbe259c06990208f3f255c0098011001e1e7c58f89350b82190c2ed4fb190ea11ea62fc1f9192e208c5764c4f92c6255c4b480ff0046004c008800f004e1d4462f895b04de08b4118820d128e33943718c4f12e21c8c1ab87d101ee025c352886a98bf317c4b144a189421b9c3824fa392a20c541898ab098bf255c4b48751095a38b44ab8969095a1eb40fc8aed1042177c06680d51f45114662f845112c5317e4b080130022003c62f8fb112763eec4b880130022003c17f80290046019c7e685190a36166430686111f06259c2dd894b0fa20df42c383ef10d53f364ab896901fe004c008800f098a136c26f8fcd128e0d541068cc89f7725840098011001e317c7d8893b12ae25a482284c512fa3eea822c029004614642cc8f830fa21f64397896a9f9b411407f445198be004c008800f12c22f444ab896901fe008c0138751095a3cbc4ad826f046209cc4a382ef0dc62e7457681f303f63e9c069832f12b211447e64b7381b62dca830c6890c593e9e4aa89510bbe178c4128e090aae39145e34e8b92ae25a425384af03f225544a880d31f4e3a2c1528256a0bf255c4b481f912aa254419a85bf01a63a2a797c95712d207e44aa8951095a2bb473c8e2d1042208c37486e70aae177c72285bf1e5d317e5e880130022003c39c895712d2258407f8c5f12761d9c0fc82ff1b721b1c128894f127208341aa842f085a025c81dc7f51ad9317e5e880130022003c39c895701fe317c4a3876520be40ec1aa895712d21b8c07f820d045a1c8c67287d112e23f2e435819b1f95417e009800f0022317c4a3895712d2258407f8065004a008c01383ef20ae09a4106835319ca25c4218895f06220ed45d0844f12b206846894c5f81fe0194011802718bd41763268ca720ab20945d5504b88622192824c401157541061e58d74a0670dec4ac8ebf01fd25b607f841b12be259c4b68e6a9fbb00447ee90409fb7165404b4c4f8046009c137820d12ae25a407f8fb119ca40ca5e8cc4f17a2259c1bd8fdb12b140ee1ab80fe9fb70d7c1bc895b1f9a25b607f8f9100c6004c008800f07de109c20d842312e2050404b885710aa19dc49a80f1163e0d644b682310fc6251a7e6cde501fd3ede1d98fe69bd303c430785f088a303fc012802307de0d4c7db845098bf08c4671905704d12f465e88c4f86ea25825e8c0130022003c5e8837b12952f467ed80fe94ff184c5e8495781fe008c4ab86030bf625644b38f171f9a25824abcde900260044007882912de018c4ab809314fe24d40a18643177a317c41a4a7f80260044007882912de255c04a8c4f0a7629fc41886370c9a18b4345896694ff00440078013105225bc4ab8095189e40ec1e9853b203e29fc106895512a200a401387950f5e20bc38b878b113a2b1439c87d10e52251c39190478dda1bbc442503b8a7620d441986370f2a40563168c578b2a1e2a627cde900260044007882912de01944b682950f3241224abc0130022003c414896f12ae25c480f8fcd004229fc10680ff12aa254462786570caa2ae462b8097058208e44a387410fb22c2c3938f6510a5315e0078013002220a44b78643126a19344b3863712e237a407f868f0c5e04f40c9895f06ae0e1426c4c4f8022004c0078fcd004229fc6f4882912de03fc5de883512720ecc82383ab05c2025c663813d20a9255e0088013001e20a44b78fcd004229fc6f480ff12ae2e7c5de894f1272) (ReplayFast.packedGroup 6 0x2124043808501120fbc1ff83f7080226f483789c90c5a18bc41f853d027e0ea4838c291125141be25689750132170442985df19121f7c06880c90c822a4474b8ab90f5a2e725d0c873138221243a580a9014a1b643448ac716e2215c42989b907de1f644ea8ba106ba083411889b518370bfc0fc82509743021402e80f5028620fc6104ac786d6306c1c08ac695fb0dec5d080d315f941b631c89c8a0d70a94226506982b60cca833c35d04be0d5a832c45710c9418e07a835ca0bf04fc1d747b38f6620c2323c647106135461e98d51067141164ba8099113a2f1c44288b10626410e13f81e2a067190c418502b827e18ca5ddc0a7014a2eea79fc6931e7d311e1878311188e26e2814cd0d047540861e583329dc70c4c7715005881a1f8442c4ffb870600fc0814c9786f2325a7eec70510460cd27edc08311ae088225bc7bb096e3f463c5859309353f363af87ce9f970f8c5534fc38f2e1de2608c5ff18213ebe5088a35193e28c27d4c35920860d5a7d3c2910f2125264478948963b0b1c58e4fa3906220d43d783c5178d3e761ec813702e53e4624f85d906720ccc15481d7062a2ab27c6c69f027618ba7bbc56b02e201ba7b1c15f02853d6630e8f4d10ae15ec0c080af02960b5444f88a9152222fc4428e9702523cbe18e88269dcf08bc3984ebf87820f4420888d1178d3a2e21588669ceb21bc739c7ff08522192721c9b9002e005400c89789c5f2154598905905922a42660ca43146633045104b098bfe2c22710d027063222126f0c6fb1ef931a62038aa118d20d0a6d1c9b1002e006400a894a9b370c3c1b083429b1306bc32786bc88af0ecc1f780a701460f6c22b8427137a26e465e8cb1068607b40fc820d04d226d2680c2fd157525c62fb835f048613ac4b84ccf8fe62d1262fc7f30e5d003e0078f768d5b003c3564c4f801e3d623e1c00f0f85312e0078f8c97c7003c7394bd1801e390a595c00f1ce92c9e0078da2811b003c046408b801e022a01bc00f006d023e007808e8073003c01c4b0f801e362201dc00f007526a600789a89587003c6674abf801e2afa560c00f161d2aae0078ac280df003c0374aa7801e2a9a53fc00f158125c64b68611136125b64ba809912d7034c0d880270f3e041c74a8969912601124b3c17102ca0eb24b0c1630281257e3e8873692ab003c4aa495b8bf617724acc3671885255e2ba8f6292ab1f443ec89a9128d25461d086cd83b6088a2f3c4af094e2aaa07fc0d306f60ce40f68d00812f0e1420d8ce28053003c01c8037061e0c444bc8cad1271009e0f98313066900962138023870a0d6a009c0d30ea900461bd8c70801f009c007835f0bee40ca007c0270bee03fc01480250046004c008800f0bfe180c2fd894d12b2259c0788117012e25ac26f85f30d9a145a04bc95712d2004c008800f004e180c4ac80ff0bee3afc1c4893b03f2008c2fd89671e2e258404b85d71d95018e3fb8fd0804f018c4b580ff0bce2564009800f00222f44013838712c2255c4b4838912761d4c7978e89129924ae3f988648f9308c41c945e792ae25a40138bd101fe004c008800f01a6179c010838512761d4c0fc83350672208c41283110e061774155882f1dcd179e069895712d22f443cf844301f6009c2f3824307251d563aa8c5e8bcf018c4b58bd112b6034c4ab896912aa00a401180130022003c4af83351c8a07cc2f384af095a2ae44a688930ec2011426f81070a3606c430689668bcf255c4b485df1f4e20845f14063804e2f444ab896901fe004c008800f00c625842f382430712252c069879f12be0cd40078013002203fc01385e700c625841c4894b12ae25a45e8824301a61e7c4af8e45194e1cf4371895512a207cc73887c91f4e1c023e4c95712d2255425784ad15722234449892b008a041c0d887c90cb1257e069895712d2255441285df095e12b42538fa311222f1c02281ab020d1e7e1e381fb06711ca627485f483ef0be40fb82508bcf255c4b480130022003c49d81f90e7e018c4b086e317a23ee47658f2f012e15542538e8b1f46417a04bc95712d207e46208ecb06720cd415583c912ae25a44aa8555094e3e8c5e340638886004c008800f004e03fc1c3894b12ae25a41c2893b03f21b8c5e88fb9012e018c0698335067220941888ee680c7003c009801117a2009c07f83851276255c4b4873d0dc63ee403184ed12e1114607b835c80c703fc4ab89690026004400780630d3a179a031c95712d207e4765855500260044007845112ae25a40fc8ecb0dc603fc4aa895100c6003c6358fa91b361f444c487211d5e257c2428f368bcf31ac228c7a912dd025e155806781a60ce2032c84f09b1009e22880ff0f3e009c4b8842706ae0d54032809700ce2194433819b1fb9019e10680ff084e255c4b480290046004c0088067001e21c42f38947047a332404a84c50e51179e71080290046019c2f3886b0e5a1ff4394c5bb0a31025e22880ff004e25c4213806506ae0d544ab876704721ca4435819b1ed6025a032c95712d2004c007801108a203fc0138971084e338c4a3873b0dc60d5410683570e461f4407f822d1f95009e4ab896900ca1e7c0098011001e25b401387611f3925b60098011001e24ec4ab89690e9e01943d48bd118923ee44118fc292c72c9c11e406588a22f444ab89690026)) (q (ReplayFast.packedGroup 6 0x26f41f78849010e021404486730cee2724317862d027e417406d80f1136242463048c86a11f14f4846507f8dc61c8a82ec5f506ba131424c820d0e4e24a466c89d49f370dcc82e4c298c721af25b4cb6920fd2f4e3d68bc696d31f44614884916d226e4043884f010a110c21f8011139a02247cd89c9211e1b945b889d90ce618b4317853d211a1e344238e6b17a5423e4dc8011185221245b489b506d20ff4221884f10f20bfc22683b3109a37663ca8fb899c3085c6cd4c2993ba1ea45b489b5185227643ea8ce0985302140438089002227344dc8f9b139237645b489b5109233843e8908f185137664ee89b916d226d41b483fd002227344ba80990f2a20c44198d4116e22cc40ad86510d620f346ec8452a11f1e3429e908d170618ba846c08500ba422c00d82910281422e043805f125204fc1495077893213a25b4c24313720ff400889cd12ea02641b5874b16aa41dc30481b116d2114c17b88a915222bfc83f87d9101e0c3c1a28fcf01ba088c74b907983a61c0a83bc3fd048641dc4e288550fa21f645e489d496d30ff433e81a916d141de00889cd0bf62d543a585ab095a13fc27b80411122224c48590771616134a83bc4ad002227342fd80990dce123c2508b9d0bb60aa470c4f3f8fc220726ffc3cb187f0c3c19943ed841a08c44da803f182900461f680110152029404380850112170442489c90c1e41da1f6c0110c1e0fb2337cbdb203e2aea1f6cc3f21160fb44e08f3f13c2004433789dd015202940518087010a02244248f170db241e44dc86731392190c2ee80c51bfe047a61fd08b07da270433789dd1e7e278400880a9014a028c0438085011217dc42485ff0db241e44e28f170ce627244dc86430b8230fc6ffc97501320d7c1878fa5106a407c30e8853200a0f4c6ff4c3f81520294051811f023a03142f58c3f0bc1422e33789dd0caa20c433787af13b90fb6008860f07d942261e790718cae20d2610c6550952176a1f6cf3f13c219bc221801101520294051805f00ba212436c867316e2215c4dc80f1022e0fb468b8c20a0df0294051805d023e047405e80d89e7f3cfc0084f9186d60d22680c2f71a013d663d882fd10313cfe30780a9014a212434986d89e1b187441885211abb1e543c54be983d20ec25edc7e11ab92e861e68f0c91070e1467146c587fe2d0a008c9b100222744301866f13ba25d404c8087010a022436286730d261a244f089c90c8617042ee85db10a6129c7ac46c5909219bc4ee80a9014a1b6430689c50af71ea42568751173a2c2441988310e0e1b9c3748655054e2fa2008c9b10c06212433789dd12ea02a40528099010e021404480110c1a1b6433986930d1227844e486430b82177406885db1d3e20c47a6861d10a6215c2a3857a802326c45d08883138a3cfc84486c513c219bc4ee8011106620d43d7865717b5004633789dd203e034c042808701122724301884912ea02641e983c1137a18bc316813f1f22004441787990f5e17744ec8bc71c1214f48374f9190a62ecc3e889d90f1a14f483846c58d8a19bc4ee88711382180c4ba809907962bf45d18a9f0952195c7c850898cde2774843c5c10c8630b27ccc1dd104d3cfe301866f13ba25d404c8087010a022433986930d123e644f046c58c06212433789dd12ea02a40528099010e021404486c50dba3cfc30686730d1227844e28f999392190c2e085dd01a2176c74f88311e9a18744298857095215ee15581810af63e625edc60312ea02647c88afc9107220c1d987950cde2f6a441c795109219bc4ee80a9014a021c04280891106421c36e48838f2a212433789dd0152029404380850112220c4e2860d0db2421e34490331391220e4d8879500be018433787cd1106180c42489dd010e021404484eb01a636844e486890c5a14f43c384bb0e12421c4f0887113820f2c07f508790ae34541f78bd29f030eec4194ba186f626c2441c0a5109202a433986d90c1a27143ab86030cde2774355897501321b2400889e110e227041c082f10d0a24dc44782f71f02207c40c85a705aa016c1e6844c85e3061c0be8c708023029442480a90ce61b6430689c50eae1b2433789dd0d5620c432b86430caa004417846c98aea160440b40118c06061c0be801085e325d404c8683126224dc55c888f05e21f8440c466f9902220c43680a50cde02a45d086730db217dc30789b10c1a271437b84ad10761b241d98afca10b3f1461a4e318a7a18b2441c8830f2a1b1471889d10c1e18344d889c501a62c22718cf3f13c2220c05480a50cde1b743398e30a1071f845485081808a041a542c75f1509220e414888313a12ed639b872f04be1daa441c6c50bee19bc42683b30c1e18344d889c5095a2bf2364c66f13a2021c04280890d922724441867317422132441c66f0152029436c85f70c1e18344d889c50b823922364c66f13c241e442686c910e62e841a789c1110618bc316853d18fa26f409f892905222ed2441c0a50cde02a433986d913a20d3c3b68873138225d404c87d10b0221443f08c290f1a14f43178883137a04fc838507f96ea26e283ec7d516e941ee39087270dde08825d0c9e11742320283cc0a9014a41de34486d88cdf197433750758eb2304a839cb4d136941be0e8892897432e842fb86c910e62704307860d1362271442b8bb313b2) (ReplayFast.packedGroup 6 0xb4c0f889e10e7625d404c8087010a02242758ac718822bac4b681fb13823a54437889310c6011434e8107139206b431c8e70958f13ac00889cd08ae18240f889e10dee212405480a30f2a1e5c4ec878b07d214643b3824312da2704437906510990b4e22b89d503e22784424873b0dc6022403084c50e4a1c8416987db0fa6276456384eb09ae2da43ca878d1b5a1e2a5b4c45713aa00444e6860901a6009c4ba809918822bac0fd8e951d3a224c0d39080958f27543718089138a41dc6ae8b9c92a334d42ed445783e2278456387f30eda034c00889cd0bfa115c4e2895106f62d1439c8761136a07e473f8fdd067230d412884a70546208c4128311062a0bd42ee864f20892b1e22b89c50152028c4ec86e5200626d43b0874b0f2e1c041a78b68952f2b1c28f460790de10ea2bdc08700be022403087f30f1a1e2c398872f093208ac74789290a7e04fc5974457802227342d5875112a207c44f0857b0c0e2704657886f08ae205c3e8886507de109c21089b9166a26f222bc1f113c221244378caf0f2a1e5c42689d908ae24aa303c1f113c215ec00889cd0b56181c0438085011206c436186c10ce62f3c3ca879713b21fcc3c6886b07de3a1c4de8a9720d92f3e00889cd0b5606c430387510d8219cc0f889e112a2205c3e8886b07de2f3c6cd89b8979f00444e685ab0362181c3a886c10ce607c44f088170fa22f3c435457b8af6277268ccbc701ba2ac24a8c951138a1d3468c4dad8a7e1a74846862e9a3325444e28011139a181c2d5820d1a323a8c39b4d398dd241e24a4c9490fe134660f889e112a2271400889cd0fa21fcc4ec85ab19471e5c40b4c478f521c0a5fcc427172d2f3e1f784311d0e26f25b4c49d0a3d25460f889e1041a25443a584df0e6a1cdc3b087d10fe626d44ec82450f2e20624a8c1f113c207dc4ec87f31d3107de3a58bce83e31d2c0fb89b106f607c44da81f910fe07c44da81f903ee26c41bd8c35002227340f889b503f207dc4d889750132208c18a83131f721c142aa84a717561eb4558864f178d21fe4128c3483e307c44e086f716d20e544a8887f13720e1438c8c37109200444e680a70146021c042805f00ba02243398677139218bc3168141003603d410485ef0bea09cc285907690ff2da418889510dc6209c00889cd188e07dc4d8837b177234fc4ba8099080e31b45508345166a19dc6a187e310fe2a4424488bb11b61c140bf8f430741254600889cd16d2311c0fb89b106f62ee469f8311048625d404c89d517f226e42038c6d15420d1459a86771a862a4445488bb15fe05fc4a84bf983e2270400889cd16d2311c69f831103ee26c41bd86f712ea029c051809900be0e145cd8bf90ec207b410489c5066a12840e88f2d018e2a4a623c0111fd227325b4c011139a26f47f481f713622da400889cd06f627743da8d4903e227044278975014e029404c87a9189221d4419865107662ae448e847d1372311c80e8bdb15212da612181f7136207c44e083db123a26e40698b689863168c3ef881696d30c3c0fb89b106f60cd40fd8027203a00444e6860903e225d404c8e9511ce2da474e83010b461f7c40e4b69861e40143f08d23103220743578fbe923b029c0528385083611da0fbc1f1138207dc65180fb002227344ba8099186226e41b38d4116d20e2c4da81f9066a0354066891d104e3a5c45988c301c606cc7b08b3d15212da61b381f11382328c05380a501462da40f681f9136a09a41068343068e0fbc06d84771a320452618c01103e2270442786f7014e0294051805f00ba0e1c61880f1022a18445a780d9137a006c735820917f21d941394ca3988e0c3c6f389b896d30c3c05380a50146256419a83b3018a11dc6518114958f147424a84c0950f00444e68087010a022433986771392423c31746f9854a0aac22a43ed8aae154436141f1950e07c43ec89d483e32a1c0fb87e103e107de00885fb139907c66d68ac716d22a1c3e8905d03e2215c3398df50bda26c426f83ed138907c66d68ac707ee26f42008a8710a200444e68b690fa241744ba80991b121be40f889c5095a381c0fb88a5178e0aa41508bfa83ef167c69c41f1802227345b48a870fa241744ba809909be2d1439b8761041a26d43ef81f703e2032a37cc6f9138a137c5a287370ec208347d689b48df300444e68087010a02242568aed1caa208441186e50f2a1be42ef89d90c7203144e4878d0f160a4429e8929211603d40614dad802227345b48a870fa241744ba80990bee3c1c4e29093136203c484a909707de21442008d8906ae0d741af8389041a26d40fb81f91b5a11241285097895a00444e689750132425c58485e30bbe193c410885716622bb433e82a91cd9425e2568011139a2da44ba80a5014602640628115071226d40fc80cd0e0a128437488571662221433e88a8a12b1f8454350939e0e27142fb8b69150e1f4482e838107d9406e33e8f718802215a1f6c011139a06c45b48a870fa225d404c87df0fc216ac1f686c10d861cdc33e8851098a2a44229844f20363dc2783c011139a2da454387d120ba25d404c84df168a184439b8761136208344da87df0fc20e0417f837d03ee09442008f06a0e708c43b5505d8e721d4c8394a8796d2417439c87530e7a1d444da89d5150e271282ec853002227345b4885507ee))))) (q (q (q (ReplayFast.packedGroup 6 0x6b46f74c43880e2cd2597c3cb150f0d8462142f587662562030c011139a01844e081f119aa274207fc79908ad01860308c0f13b9018654384570f2a03fc04480610f32276417a87d10f1a1e2c546853f211a212459742f58022273417a8bad8c9a309a17ac4570f3227643ab87b10f5e00444e685ab088620746a48757002227342d5860501fe127427b857d098a13fc4ba8099010e021404488a1178e2ae446788eb11260bd44528f65060219e40c383791c6e091c4e48349136226e40788b0685eb13143ab81f113a20bd416289b500820dec5d689d50ebe317a5d6c1f112ea131c39188230dde07f45588b2d818e0cd2543c011139a115c3028975013227846a485ab0f5e1ec43ab8fe919022f1c33e88a50d8f2c7479f457b892e12ea07fc75703e2274441489dd002227343268bad08ae1e5438b8ba313822ef44de884909d61e6461389d90ce615ec543842110ce03fc1d48c99132103fe0f889d108ae1e5438b81ed076611a407f895913621b1c4dc4a87810e02244f0880912e31e34543878a8af700444e681f113a220a44ee86050c9a309c2d586c302fa115c3cc89d90f621ebc3ca8849175a25d404c8b2d0af62784630867b138235244b88bc713722f6c4524b2d8e3200444e681f113a220a44ee86050c9a309c2d586c302fa115c3cc89d90f621ebc5d687950e2e07b44ba8099136a26441bc878d1aa21f443f9805b1f0620744f0891505ea19ec5968d988bd3109c2f48d2988620d525d6c011139a07c44e88bad138233564148c6113b92eb65d68c0f13ba1e644ec87b10f5e00444e686050b5613ac4ba80a7014a02643268c270d862ef4339817d137a33544f088750cf6352441a8ab907662a4423e87e11939335600889cd0c9a108443587f30ed22efc64cc011014e029448e8477071632646974c81802227347f48975013233543608853157241648414c0f83e232025dbc01d02812eb60f889d108ae2e6e41489dc952f02a405186110a3d25c60f889d1014e028c3af8b9a8bd30fac23b438d8cf62d5a1a7c3fd1b350b4e15382a304a107c60f889e1175a34a416989b1071a17a44dc883b20de0d3c363c0f1010e017c1ab835910ba10c4747878c8bd307c44f08bad1a5221bc4e086c7136a0bfc1b5838d0e960b4c4d880a501460c3c0fc8db904a20cd44ec820d042e03144ea8115023e1fcc2f487368d8f07c44f08bad1a5221bc4e086c7041a0dac1c682d313620294051830f068e036c08a80c51ab91b1e36389bd071a1bdc05380a304d207b4187897107de261468d895892e3028c053838d04d207b40f889e1175a34a443789c106d60b4c4d880a5068a036c08a80c506691b1e0f889e1175a34a443789c106d60e3405380a3181e0c5c1a1820d04d207b4225438d83e227845d68d2910de270416989b10022273405280a306be2a5c4de86c713720c5c1f8834501b60e344da83b5174a0ccc0d780c5022e25c45db89c4871b090c1c646c785a626c41c486c713692a5e1af874b03e227845d68d2910de270416989b1152e26e41c48431136a07e417f8251041a3a8a54bc33b06be1d2c0f889e1175a34a443789c10dee0c3c1c682431c8a36b45db89c5152e1d844ea8f071bc12cfe59f85169e0f1b8c18781f113c22eb4694886f13821d2c72282d3136225d405280a301321eac3d68d5d113a2f1c06280cd022e036c1a38f7f043a1f6c4428f0589961c8254bc0a90146018454b4bb7802227342fd874b05a6026425685ab09fe2edc78280409b5b0c3c0f889e1175a34a443789c10e960d7c7228011139a17ec19d838d04860b4c04c8d5d1b5a1eac3d68ab9112601044b88b5f138925c60f889e1175a34a443789c1002225c44e64e7185221e325d6c74b175a34a64ee87a908ad2f3e06d8b06975b07c44f08975013221245e789c5175a34a44da81f91cfe39c478389b9061e256419a83b3019a03544268bbb0f2a26f43838703077a129c7d04f0785a626c40f889e1070e2e9a738c1f113c22eb40fc82d31362270473882ff0d8e26e412889bd041a10c4751c0f106b934a616989b11a520e2c1c489b91ce307c44f08bad061e2704424897501323914738884d0766256419981fb03e636b43d586fb178e38244134e71861e39143ca8de19aba36b600889cd0bf625d404c80cd1b5a254425784a70bce256438183c71f4136b60668011139a25d404c864b0bb21c1c38081fb03e61b9c5564d5d9c8a00444e685fb12ea0264013879f066a39c43258fc9178d34d611483549a530b4c4d88caf8c2241ba612c01b01b12ffe308851697e30fc45ff4bcf8022273430285ab10920b4c0f889e112ea02642568bad09fe2edc3ca87ad109a0ecc6f08aed03f207cc02088911126382470c85da976f12b41698975173a38b458486e90dce01040668d2896d318ac1d54ac78c2a17b222bc011176d0b4e00889cd05a63f944ee42d383e227841698381195e2702169c2d30fa2115c3ca8ac688af115c4ea873b0022273483f86e3173a205c40c85a3058a2da2563c011139a115c4ea860901a61cec37187d10e4213140f889e110922b1c1d9884d10b621bc4e081b1184a0402563c0d315fa1bfc19c496d92161332169c011139a115c4ea86090dc625d404c80d3004e0b4c4e28b9d095a2acc3d587ad17e10b4e00889cd08ae275430480d3004e) (q (ReplayFast.packedGroup 6 0x6600880189b4f00446d34cd38022334a561c01115852afe0088abe958300445604aab80222aaa573c01115cd01260088048809700440254adf80222b7a037c01100dd2a9e0088aa694ff004453f508b8b86171454a508380220ea41d58289026e01ba840c331066a1c140ab8555113941e639e81fb15d60aac1984c238712308a091c89d024622a283bc2bb041141be1c48de4a0db0dcc7af506590ca27341ae505d9432085c531414f86d6053a82ac6db0dbe158c2dc4dad80221a4c6a68863086a36b2822c3f1029d3f7e0088aa70f193f662f685f50c2203e2763c01100323b1a4eac01106b21cd44ea87309f93163c7e1c635160e18b47d0c165191d35560ce8d548b3f13242cf84fc9f370ba411d4f6787fa21627b2c7910f160b941494f3f8022005c00a801912713c6e04a828f0a853c1e2c584990a7d3afe32f862e9d63007c29c82949d47004429a806f0cbe04c43174afb8ec22bea74ac2011b2d3a3e3ff886a9cff1b6c36e860d0b71323e0c98c8e9c0f06747034c338bfe1d446194e6787de2cca71fc137075d38de144878c9c431a444ee4e07832a18ba701c8ad119137be1e682fd089912ae2d384ab09ed37860e386de829f0eec18b8b211f020f0c59a839d0736155c0a78799178e40bc0ed8eb099ff188430e818319fd36e613a82be9b5b2b7c2f64d5d841a41fa6a8c0f3011534be0cc80c281cf039c0454d2d845a2e5a05cc0b90251343e1f7847e99ab07947ef820a995f15742a04ca9945a07e44fe4ca78c6a18b40b28140993301a43384c8f81820502645c01110ce27544314c81949a31de3a684ad0bf2322a634c011002a313a62fc6e3195131465318a3f1f3627ca607c64d0c8629525e8c0eb01b2047a5e1cbbf0c6a18b40b285630ce12efe2c185590b75073e07785ee839b08b41aa4167839a073c0b3804702352eee008828f157d2e9e21b8afc973710ac21a8a43076a28ca5c3c6a516831fe44314afd8ff6219254bc2eb1009278635289dd89b617b24ecc011002e006400a896e93ab066456f49d1808e09ca4e6c2e90109271607b85ee810b004404249c180221a9c6d38017002a390c01c803706b926f618b8c688923208424849b1879626c24bac24312e9200e1bb8f1a8f471e8c63b480180220584037466d9002025440146698cd201ac33649b99b8a399a4dac8231c4126c61e98ebe89b3090c26c49a98e9a2ff24ccc60315f925d64278e3e8a571d246154079909e01e225bc52b096d25c604e8e0292af1b947e1492986e6329a2dfc3710b7d24763a78e7e920717e470348498142255a3b9c0331ec91c563f987368bd30e147ec451b853e1dca22bc2e11d1d07c62c5907681ff03047b340a98a36161428f40a78022005c00a8019128d02960088017002a006401040a3970e026600880150032005c4d4408980222d02042c01717a101760218256802300444e681f113a2335402e40618c9e177202fc3cb06e6019a02ec9c103e2274402e89b5173600444e685fb03e2274403089c50ec6029c05280a308ae19343ca805f010a26e4187808913620e2c139827103da083419a80c51a5a344a044c1f113a2034c61a85e303da021e24e8716810b2ef44de8bbf1239017e00889cd0c9a2ef44de8bbf178501764e08011139a0de402e8c0f13ba17ec00889cd08ae1e543268061138a07c44e880a9014a028c02f8717093a32642ed80c501a620944d886110a3a30bc08b84df1372036c628405f802227343268061138a07c44e881ed0e2a017c54b89b080bf00444e6905518690176044808700c227140f889d10eba275402e89e110121f645cd845701fe1e544ec884912e2214a02ec05f03e2274403089c506f21d744ea82431382029c05280a300ba26e41c88217061e0d1c1a180db07de02144ee886f08fa0ecc19980c50c22045a042c1f113a201844e283790eba275400889cd1382017c02e89b9061e085c1a38343030a213c39c89750132115c3d885e90f5e23ec61587270dda352402d8ab9122a23dc2668081082901760f889d100c2271404380850eba00444e682430132017421383871362303c4ee845701fe1ec46a485e90f5e27644de889d120611a45a583a9052208f41ae8c8f1252050c26b84b51331240e00889cd0c1207c44e88061138a0de43ae89d50e7225d45dd886507661f447af8eaf110a1bb4390848515f917a60088ea51399017e0f889d100c227143ae82431382029c052808700be0174481823d18be32044dc8ba70bd132064e08c5f03e2274403089c506f21d744ea873912ea029c05280a30132017c02e8217061e0d1c1a180db07de061423b847f076621bc199833113ba0fac06280ad03ea07bc22b8395022a1ebc47d89b11856033c3768aac98bf07c44e88061138a1d744ea80110486278473587d9137a327400880a7014a11dc687847e920707446408011139a26c430481f113a201844e283790eba275439c89750132034c64c8c5f090a240c02c8eff1d2a1f6c775490381a601840f88011139a25d404c84b1120624247048ab117560c54327833503ea016a62fc1f113a201844e2875d13aa00444e686090e72303c4ee864d18be37e46164c99802227344ba80990bbe178c412864b0c9e383c19a4c8180c232bc4e24c5f88ae1ec400889cd0c9a25d404c87db0fba203435d86c302fa) (ReplayFast.packedGroup 6 0xf9424e83e91726007443086350d3a45226c5c67307de362a8c5c8610c694316388883090c305940ca814087cb1c341f283ef07d218b43c5886116fe43128c4c03b160d461e01b85f2a30b31e451a518385d61e2a1f2c70d07c945ae566916b0c5940c600a858d205509168188244a2f328d48bc8a7ca30329f453d8bc114d13ebe5178faf13f945f68be8a328af7156c2bd517f946629f48bec975141945ee42a8a3522f3438453d515794c6299450c9157140945de53c8bb314f945d63cc8a30a2e71e6453d4c1f8622307a8b8ce6b146945be1da8ffca2db025421d516b996e125c047516986ce0cca8b2c3671445453634d8ad78032005458744bb94622f9451643e587ca0fa43168ad7229a12ec8b291678d3600628b2c3e9097e1444319813f161d0e8e1d1884ca2c7253c5f2893ca2af085c55a4ad787ca0fa41f7849d086618b4339915687cb0fa424e83e515ae18b48a4c67322912b5e1f4914d15462b5c319514b976228aa56bc019002a26b426043e587d218cc56b862d07ca452a5dbc163191d0f96048842910be21341f28163176e130256bc3e90c5a2b5c8a5c673229545860f68268a29712748a4c3ef22ad35ee05f914895af0b9c175868d093a1ce48a5913d15ae35ec3808bb114c1452e8a58736a2bf030407f9149023d2b5e5378ad714f145666bd8832a29f17fc5274561897e130c00e89ac8a1f143c2b084c2a297140c24a84be9adf0bfc51e47119af6456453744bb9ade007c8a5914f0e22456c8af8017027a06743188cb70a6a0a4425d878d0eba20228afc2e722bb0a2c0f5515b886610d400b514fa29635bc1f7849d07d23e9c316819d002e0224219914ea2b31e5c53c43a3874618ca8abc85722a329c45f28a7aa29f0a2c339873903d607b442b8a71226629ea8a5cd6f229e140c28891510e22452c65b9153002e06748a98017033217ca8aacffd13cd454e17582e30f19452e8a59155033a454a8aac6310262454e00b808905c607aa8a8c01f09820fa4035914aa29f007c25d806b0ab6452e8a5914d833a0654318514b80360504319514982c205026c5c7391b15451e1888b64a1d3298c51790e9147d451653c8a0d144229d48a1c7d322831bac295505da0ba2812854c427215144fe28885030bd9362e42b8d8b14f935be3868d6ea27b32e453686eb14d544ee7d3866d0b2d44e628885ec9adf0fa46b7513794f207dc53751358c9a2982899c6e50e0944c618783429997285450f8a1d19962862897c30f159544b654f88310c9a28ea895ca7917ca29ba894c70d09813db61ef806e9c473db4413840d1c45449e0cc81930761449653a864314b1448e39e907ea24317ec3448a68a23f100c2028a90a23b1f4c37587410e411f9e10a87e70e45446e34a8691218f005c86351198ac2159c3705117860e108c23f51158d4a1a9c72151138456435a888c72f0e6e1d7c11d510f81e617d2886c5ed0bde139c885c0ef18d144264498040a20f23941804417810623f420b510591fa1062881c7a91f0144063af8730a1ff0b9c11d50fd87d21462879c6a70d4a0212875c4390d3221aa71ac5ab1f051cb60cb83b11aaa0ac414a4237846e1a94396885f10b6270449dc23906ba38d42f58d948e5b08dc35286a70e5a219421b80988e5b08dc35287ff10c2270211bc72d046e24ea396c01b21861cb421b84391ad91cb6861886b0e5a418a11bc23710d6437466c90df0be908de21b843910ba08dc6b68099011e43ac791c3530e6d24ee5a48b8b10ce43cc6d583ef086210dc21c8f3f046e00540528f23127543ee078860f0be63534431843915bd43e607890f7870e0d6a87ac22d06b943ce21b8439003143c6116835aa1c70e2487150ef8d2e3fda876c30704d143ae00c84e11b4d43a674389f2a1cf1e6454f50e584622bea871c43901da0d6a870c7991a29437e272803aa1bb03dc8554e3588a20d7483190ab1c6a00da86dc6030bfe27aa228c43908a143262738cd3085a10bc04c50c5a18a432286cc9cd0e69435e3af8734a183139c212842321814356487889ca1a70e145c050d188360eaa867cf1913f143361da8a34a19718e45d550c9833a165417590c7802a00644b250c58b2a06741758016a18703d42fa50c1802e35b285fc7f70fea31a285ec8cd113942ee35380f721731cb42fa4f658a7a3d926b6c4e509ce005401d4237846e005c3fe8d6ca16f1e6440c50b584722f8c2fa4e7b90f6219a186c6371cf50ad6138826f056a0c32859c7f910d542c66078834a15f0ad418550ad8c6e2c82855c7fd0ffe31a2854c87b10c5369e6d385f4980f17ec6034ea38d1e3a8a701c1d305960a6c70150a7870e2d3a852c6430c41428e317862d026e3a0e29a806e848b0f2c817844d066213741228e038446380c0fe4e2f879640442278a9f17460a9471781551d05354e1ee8d52a14342844f4836b13c942861c0836f1425427e4fa8381148142763ac8816829f0fc40a7509b851a005a84cc3ef162d425e3ff8864a12b0fdc1cd4229846e08a43b4509387b20f5c037508f8eba028a846c3df07ba01ba835c2ab20d5092615382489f970da418c820f1f9d00460088fca9eef00447bb400f8022003a356c0110d59313e0088c4e8f8700443e14c4b8022312a5f1c01117c52cae0088b2a964f004459340178022005a00ac0110029))) (q (q (ReplayFast.packedGroup 6 0x36147168a0a89670ea416c8478892f424c894806e8417082c24b84b30c5915861c291f7172d12ce1058497096612fc386869d0ede18cc2b086890c561d8490e462b893a47222adc861145912ce34e820b092e1c3425f876f092a12742ad84b30ce61dac3b2869b003208bc5bd87368ab7082c24b8633026e156c3b783a700de0f7431583a8a4af29045328c8713e9495642988570fc64912929c2db057d482e14083a8a3b721d48f751679766140a894c281241538a6170873696d328f45b88a1a90b717fc524462b8502459a2adc70d1055140e5208b71143d12fe3b7901523ca0062105c4bf0416140c1d391290e1a216c24e924b0ab6423431591cf1c52476a42dc20b0e1a0e9c28184bf225218ac24e901516d240ac91d878b10b621348ed4b69874e140c5b491288c573e9c3159240a39f492c31592410ce60ec4144828f00de05b492991cf2061494e4a38c3712c949465b4923aa49718cc1d28790a39f066c0614e298d4604fc8129030951b00ec01b85f4897f082c3868a8d0a0638a41d3849d239212fa546c70d04162a3225fc49d097e473a923c30f1ff9473e316862f0ab604dc03742298e720a1492583a9041a08a41eb9163a2c6143c42a9245164645ae50f83fd1481458e53b8a7b14fa491c5914e298416140c8b586731c5240ac4a3894f0d3a31bc4b2420b8a060e9c1058d6500c6458c1488017027a0ec28b1c20b22c61c3428191cf225318b42ad9128a39f19cc8e783e92055493e34490a2a39f25944aa8852a2c70e9c3f98cf2898316442ca8736897f0a141d483b307ba473a105c70d0a06127426084bf07d201b43b0902b0ede18b410591630d3649368ae8235002d492e14281eaa493400c4fd52478faa439c5225245947e0ff450e48999a622e7c3cc815b10321dec3be82a30de22262921d0e7147d490614883b0a47f005c119915ca3b70234047808b23b545768ae8016a47b3e9c047923b8f164794404523989da28b291bc23906a948d63ec8726989b479480a8c4ca46728fc1f88a1ca3cf479c53a45038e1a140a918c4c5180148be3ec8c7ca45b46ac679859309d148ae41a91f9878247e2076c0ed18d148a641a88310f32331290ed171242a1f5490e5227807e06d2652c275194948965b58e5310a5375e5188a0b1bae287a911c2d10afa06241265221944e0fdc51b521f82aa11521adc08518d20d6a90ecb1b0c59486e68a8a2e9b2336445d98a30a4332a7c512521794f629dc5079143144548560328a30a427030401b4e819d0228d2908ca330c9a28aa907ca2f07ee28fa8e1d1c310a9099e7d8826708f9405629d9014a41b0a0c905c305057d375e18b836d1bad477e8ef8852a413426c8ca5207a13607aa011c0370072008a62bc53b18ad47061ba8a449d6b0dd471748d5997a28d453e8a232382235475a4bb78d1218bc5db85f2a3af024c8eb869f0c5d4816901868f23ae18ba901c53b0d1618b28cac78d139a465440452018736060409551ff898e2a528fec38f04d10a9640e82a5102d47ee1cf839d059a09f28eac015026a47528fcc3cb14493ad61e18833106a0e7c1cd8557080a223475a48a782c6229a8fbc25d08ed367e1e08d311b3d47d65328ab514c547ce0348135011a0a4a8f8cdc5139547be23c847d071633ba8f6cfe722ad47ae2ef81590bb547a665e88269adf35bc50340bd817a00da8f3c64d14c547963c582e50f21478e1b3837b13c947865168aa1143547568ea806ea3bf1f648eeca2f18da28728edc01513b2029c00b893d0f52317a8ecc1ff03d5475e048880923752a365468764a3ab1fec8e9c2830f192dee5bd9150a3a31ffc1178736a39f1c44419912aa39b1a242f651cb89da286a8e4c6730dea45428e3c58f196d471651291c387fa28428e0ca3514fa46fe1e0839ea37b426c3c651bb826204ec8dd806e9af718b46bd8632a377393404551b787e22882281cb93097e144426083e90c6601ac28191b69af7065c6bd51b984720d728dbcc8f0be146be5138605145546a65198407144146665198a7514f228843f18aa0a29328b41fb8a3ca08328cc1fb8a429b1728c41fb8a40951b144428191aa90c30fc451e450f8fb21f5453943a78e1a0e9a1f2c79914810e9e43091a907ca125c3c89153151a0e9c31a819d20810f961f285670986144428791a9092a125c43091491b1646648d5866d235e46dc20e80190d36165a8dbcaab07ba10fc17185ed0c4e0eba8d7c42d235d46668cc85ec9b1721848d4914907ca159c2618511092a12742f68d8b08661a8400c51b586ce286a8d9c2890f2145260ce9148a36303fc2f951af885e17b434d8017229946b634e91ab15be218a8d5c69d0bd946a61f291a78e1a2e4a8d2d15305121e343c8853b1011468e0cc8c68a3431e6450f519f8c4a1e2c2ca8808a33b0db4565518b803a14f48c5519b8cbe01ba8ccc19d0d36022400c82eb0e6d45d65de91751061465e1888ffc90c31c34430519583d602326f0c8711bc1460e5cf894ea083165400c4d759aea28cc5338a431d0e27da6bacd751456289482089e69aeb0f046ba5139945a2c8451e486190c20f942b39139033a189434d91830032130289cc3e50ace12f489c91938ace130a8c8c711106244aa8c7c5f3191e18d28c6c737227935d641a8a67148635d44fb51498126065465b863490c3) (ReplayFast.packedGroup 6 0x228455c88eb10922266180881c89b3407c3ec8ac5106a20c41e987af1d3622747b78b3b110a1c8424584f687cb05ac39c84d90ec63ec444c850f0dea215463e83ef20ce102c20486730e72185c83780f501ee329c0f885ed0c2a1aac1f289a713b629d453c8a51049a132460043e587de419c07b80f5177a345431b862f191e25840af856107c922662878617130e26ec5198a2714621e64429881722f616ac2d385a103122264166824c9f63185c7d8850f23320f045508d31143d3f461b38a149f63143c4c389bb1466289c5188a110f32205c429917b0b561684207840d0499136639c917f09b20cec03292150f32143c4dd8a2f13fa1bac40b885322f606246988b9f0fce153c4d84faf826a18ba652cca507353ca61e0831107353bde7fe89f29baf085477b4d999e5218ba586c8530e4e19cc586470b8e16082a26ccfaf1b3213645044d999bae1f8c55084d913f505ae384816a9b1f424c8684c4f90ae214c3ec9244971b0f5c15983a89323143c42a4967a30229f22cbca510c9a29222b1d03115990a1600c8c69231105ae414816a84530ec4176813d002d05ae10582290ac605ac26189650b2e315c1429153033a431a2b1cfa70522158c29a853b0f1a080c0378809026e454c920416b845205ac62b828522a6067467a80a6850b315c91d853d0c4a14d48e7925082d708a410582850986165c0b5896f247a29d414882030a6a1f64851806f10aa0fbc4b3416b841608a414284c30b2e48f40b585350a760a44101878d214601bc404915312cd165e09f913b159a18d48d291530a6a14ec0379263002905ae10584c3011e023491e8947101214d43ec878d10aa0a244c883ef214601bc8cd82630c6e05c40b58ba31f620082142c563050a29d43ec885507de44ec4b784c38a7a126c3c5859324750a162b184c30509158e7d3829103d614ec3c682e91011130e09f913b159a18d41f791530c6e14ec42a80151746107c7294285850a14ec7e8808e850b48ec29e8a8c845308a453e839514f629dc3e986eb22e6277c39c8b9f1a62407c6c7877b02b6152445088e31f0a2ad2114c50f1fce327411442678c5e18b409b853100dd08a63878229050a1d8c287866d04161ce40078137027a01bc2618267075207ac1d9820d044e005c296862d0c6e158c2cb84c5106a1c9c53a4267826e01bc2a2813d0a1e19b439c828b074a07a400b856f0a5a18b431b919b0ac6494c42d8597098a21540c4826714ea300453c42678a1e1ce442a8875239220d44188ba3172e099c1e983d1199633bc20680fb1bee30044eb8d98898704dc037813d2276130c1d483b3171a29d453c896f0a62126c2628c44971b313c5c6808c989f2e340478728971b14c462744c3826e01bc14a83a5011a0b64298862d093618dc8cd84c523b6472453a835b988a29e2114c2850ec6082c10282291f0e04fc09e84c307660e941eb82b7171a097c01c835b243a08b491f435b8a1e4574116835b0a6e313e62d862c971b143c33682ed247e45748338c4f171a00da8aec8551a6245aa261cf87027a04fc39c83a904ea0a0491f915d20ce313c01b85370986126a8aec13d027e143c8ae8852a47f27644b78b8d8a6e2e328aec50f10aa06247a0915d134629cc8a7894f143e120c00c8bdb1a0615bc29b88a90c5a22148b1c637158945763cc8b9f0efa18dc8abc5210c5944ee09f8acd1f0e0eac31a919b02e215743384285850a3f9e33986f4850b11bc1428497827a003e7c3800e88df143c64e42858e1e1da4287820b0e723274142800f026e01bc24b913b22ba48fc1068d0d228a458c1d988351fce18dc8ab85b50c1a1b5c23786d8a27716bc29684db2275125e2878c9d001e499424b400f801e0eaa932c13f026e0234037853116b3135c24d4497a4ca0a545ac42858e72143c64e87690cda082c03680691f0e04fc14280950502125c1d482b705da08348b1923f0072135c93385ec850b143c64e8f87027e499414281eb002e0ea410683d713ba136c933c5f70c2218342fa80db24ae2fdc6288a74a4cb08f426a80a7003231a4763894f06ba1bac2958e4289ab13540475263833205bc0615261a336428a92fc35d12f149768a98d20a337196c8cd525b8bea03bc30a525983e217d2394c01918d21ca287bc41b21ed1e9e1e887a699c30f4441a421183de0c4c10881e2993314dc00c4c5380da326242dc5fb10b51c365348a7d18c22912288ca75141a290c6708a20898718d409f8285050200ec27084bd803204f431a43a78bda183c629420b8416159c38683a70986144425e85eca323464411e4d939b263a0292acd4d0d9e46aa90eca7d148629d47cf8a20a39320c43cc91b7974629028d3c47d08f2071c1c85187a36e28ca8c0ca4314ea29e45e68a208a07495428151298076461a56cc5ab14a1189e84983ac874f487434e83a70416189c8c08aab234e44a456c8495093a1c348e4867322a2364442987d11bb538a61728e28a4a71bd45348c2714a54646170925295b30f7456c5181a43a469c10586270ce6159c31b83a7093a1a2433881710d3a44a48c884952302496492d875f22fe2e7c90a525b8dea460292cc3ad05c20b9439b86f49b33268c5328a1f1a82366290ed1a7041618948f29128a34f469c10551298d361a7c00c4d858b2a201a5bdc64d143121863268a648c57)) (q (ReplayFast.packedGroup 6 0x14d48468e5f1c7d42063088d5a9cbf011c3088282976f02f494a884702d61d9430980bd0766254c94a8617041646048468bb71c7f274c4cf8a3f241e28bc1ba83110666035463e92a710ad2ede4be84c5176d351629a908c817b254c94a80bd10f221343ca8aa7028e096c6a28a3f241e28bc72f8375076a3ed26a2c16b0eca13ac39c8ca58dc61f643818c5f1e82206440b897d054215342b9848512da2f1a131c16b194a1d9212dc1371a8a38fa05ec953252a05ac3b2876704b6098c0e180bd0f2a467c75f8e5f947e483c5178375076a0c4419980c51cbe05ca75fc16b0eca184c652c767008e2cfe3ec8739102e1664141c7390dc61f6461d8b3e817b098c0e1806b0c26011c10584c32406481414180bd07123afc51f8ca5145d3afe3ec828d99ba470c51240bd823a047c63480d7017a0a348ca428380d64a1c8418c69151610fa131caa70416130c9018c4d0a6a01bc9028303057e09d414482831e7e4254052425b82d61d9c94a89530eca184c0238739130a096c1318ebf210131e61da8c789d7f070c08f81610d123afa840c1ed154e2abc62690151fbe14d43e8880900de49748a9829903fe0d540468a83197a02ac7a08cdd130e28bc50886e315d6420438284a71a062212953cb311145467e034924e92a74a540b587650ece1ce455586630cba0a64954895307ba0adc9538389255a467a953c04704d24ab47768a3f18fa28ba4a9d2a9252a197455587c10532198c0b587650ece011c39c92ab255a0c0c14382bf12a609a41c4919f9e8233744c38a2f14562894508907f07fa340c7b3821f254d254e94a92ab15561f0410584c302d61d941708241233e38aa181c7c112a60c0c7ef87910b1e2022956c7d11ca61f647ef8a2f04ea42561da831121294aae55587c10cc246947b64ca587ee0ed41888ca4a5534a5432e8aab0f820a64331816b0ece1ce44c2825b04c60aec7ef87910fa2163c3148809075e0b048a9835519ba3d044c38a2f1456289450883fd1a063d9c953cb550195455e8ab8956a30316d48c04bcd979a31ba68dc3ef1a3522660418ef111d62262952ca670c1227da951ca630c1227ca950c827253f0c9c382529d986e29d294dc599103943b611390eca533016c496c92d0cb13f6e42a882705a207747ed5297930a09a294ac16b10554a4e14881eaa5231944418528f94d629d48f38c48a51b141c2f6528b8dae141c6af522f948648bc51951ef87b610748f783aaa5132f1c18fce09063e2ac218ec007063a07541cd839f07ea04aa943ce3f026e4a1617183aa9ef300647bc5283a126107423e4db19b62209a7a8c4ad1ea149de449927680470e1469a8d7700454a061da8375089945362f4914c8aff15fc2bb8c32a4ff178c2ed80d517dd488e9118af4a4fb023c2a0527b906234549084f65803e3d9293ccbbd14550a1e0ff8287057d49de02084fea4eb0e2c0e38480a4e72ef449c52718a7a2652937d12901d617ba936ca2f164228fa4bbc64d12ed34be89d8d2f002935763e88d5ca4d7491442a5269841a448a933c6cf0bd94996717904987fe41225acc53d16b1498e8499082a4a70cf44135251813a027c2294ec7802a3b1a91fc5730e413db68418d531ed947c68f8923d8bf6272a90ece6b145d485e0d8860907da1b0c2a68c5ea3b7354c55551cf842a1fbc83f51c98aae1c028ccc03300621c92774c3791dd1462655590a2a30314d42b6507187a641c23d9c6510f6530ee39c849d1876082a824d089209145ee06d85f2819719f4065517998fa28b27ccc579202d2f363f1912318022bd45e6857d07fe062404188a911ae243c1108f9922bb15f424784cca283062c0e4c15f039137f63f68dfca063281c6158a1a9fcf036c0824fb18bfe289a770ca2f0fc628c275dc6890c5d3ab62908e6998ae1de43758a4d17fa298a62bca651bba205a46ac62d0a421de21f2ca0b143e30ac539416b905205ac1f291791cd2235453e8a350e1634545de87950c6e130c80a8c4d0a6a475c3878c57218e454c8334e6987ca05ac53b8a0f14fa28d44d589df06220de41e0833301aa03344198bbd0f5e17447348eba91ab0f9453e816b146a29dc46a824314460c5c4d5916507820ccc4ac83c3177a03342e8887d104d23560b583e50c2e485c3b688d498cb195c32a8bc691ab28d453e8a23141e0db41e18a77062e2b2c20189df177a0f0468a8aef02921ebc0f78ead11a92be631a81651895136651789fd1462450450843e582d61c2c39c83e509b213ac3b1917f15f2319473586890e121c3c2618e2a98cb1ce4275876315f21c2c51787d910a619cc384870f18ca38ae62b850b8bea142c2f74af9997a36a40328987137628bc4fe8a110fb214ac10b8bdb1f4a214c37687270afa2be226cc3e502d61c2c3b484d91dc21c2438784c30ed238ac1f7906718af03d407b8037241214ec62b8ca69c570c447154ee18e1628bc3ec87090e1e130c42a885307de19cc83380f501ee24e4653853b241131967188c65098513663b4824307ca05ac39c84d9197a38ac8d484070812260c4db8a1d142a0f0c3ec83c11a2a2ef42ff8ffd0cae214c2ab8dcd113a3dbc59d88951dc138ae42a8e2b078234543ca8ca489b305ac65e876904861ce44c389bb1466289c5178a110fb20d9c429901f1a0621545ed8fa507fa17fc26c86570caa) (ReplayFast.packedGroup 6 0x1584410882321091586554870103f61582286c73902d61d9427580bd01961e542d2892d0a1e1b8c652850d0c9e16ea496c73902d61d9427580cb0b4a143c3ca86ab0a192356344928a8a1b143402b8c5f102e25f443fc573108f16b4242896d1245169639c816b0eca13ac94a80cb0f2a2a9c0a38ca484b729fc12d450d8fb22bac62f8f41102e25f40fd854d0a19158625785e700b624b4562450d8ae63ce20b0c2430c6e2aac32e87c1227a16ec2b040cb817a05ac3b28739019644f428781610a1a1694539450d89d6211c28785a519ca466428789f514ca0dec28680d3004e143c7a086f513223fa4357867d05a20a9474e484b93ea465c518484792fa1314312c6891abd0586065850f02d644f405e92950eca13ac3b387390c6e19742dd89d3133e27cc53992a306f630b40b081f7158a2f944128a3f1c8a179a2ddc50f0a1b3d048cc897d19ca14344f789f50bf61e5c5f28ae318de2bd45628d39094e0b2c7eb450d86f6034c61680271d261bd4486915c819705ac3b382430eca13ac94a80bd019627cc1bd8561133e274c1058b5901a6009c0e48a630ac628bc80a923b0a6a0a0c286456386f60c4469f8f2d17723fa47fe8c35054e396a286ca63147e21e4732884d211a28ba0e4c20b0a1a07222b0c9f306f6267c4e986371556197414c8a632546034c61680270bc63a4c70484af11262f1c02281ad020d0a0e80a8ac12106107c2b140cb819602f494a816b0eca1d9c14185610b5f14d46264561841614345ac91d7158233d480a862f0a1633bc07f8c6922a615822b1cac1109a420c92e845f0112469400b8563006a16ea286c87307474604306884d211a3aca141c16b0eca082c5ac9295019602f40e48879109a31343ec853523ae423458d862f0a1603044b041c984162d648c086890c1a481431781c9251a1b62132c289155e0e8a065d29515560a6432e86610c6e082c05e816b0eca1d9c39c8b5905062b0418482650bee144c3ec83a310a6339410687d91e8225f437191990afa14340f681f304d20e143ec85af1e5a2a840658a188b5f28ac508821f019514364be857d0fb23d0467286e3233213ac3828485099a243448a8ac51102086c42a8189111d0e8e184828705120ac415f894b03da0dec43f8c2c84cb099434d86252475099694a866105062b040b5876715560c24143876504162d6432e866322520ac41d1850d04ca17cc8c7920d01e614ec634446f8bf627ba181c37b13cd0ac6144905e850702f40b5876525521f64141851319ca083458d9295255605ac3b2820b16b2198c55587671c560c0c8fe42838fb22c6c0b58765050614342f6428382d61d9c3b2820b16b24a5432e87d924d2198c555866105060ac48ec83a28507082c5ac865d0cc62aac3308303050e0e8a05fc2e103d2090205ec16b0ece1d9494a80bd050602fc539850f071605842d28aab10962104184846f08f105860b085a592ae2ecc2908bf482c319845558ac1061207dc0f68ced057d02fe30882290716011c05f87bf154e198c0e0811f023a058458f85a4817f08a4531838b008e1ce41058b59017e16bc336c3db15820f8c29a86331af6323c08d45af933e274c07d8c4d202a14d48eb80a722a649746f28a2f143a477469f83671542101c33d8ede817f0e2c31b866115562b0418485fb050e251c075811b023a031405f81bb0bba2c7c4108825014e48342f481ed143a0d9c6d842838b5e05ac3b38765252a02f411480470c2219b43ec844304861ce42fd8b3f0f5a3d04672897d050613142cc85ed103a19cc16283010d763864473466d94ca1e5c59f45af82d61d9430885ae8b770824134830708c620247b689348b5f05ac3b38765008e16bc3ca8b3e8b4b16ec319862f07d216922d7c5af02d61d9c3b29295017a08a4023820b189a2efc706851688cb119483345af82d61d9c3b29295017a08a41c580470cc22aac3e0830919ca0a0c1068bbf0b7609a42c489850f1d161e6fa81bb22990e8e4be8283098a2efc2dd85870c6a463c131c13f011d08a643981c70c263cea05ec0bd0a1e05ac3b28739108e0ecc46a8229147e298c53983750f2e205c42986730d6e18446fa9245089d08a60b587670eca011c1148795176d08a646a8879108e05ac3b38765017a44f494a822914821e5c13142298486011c287873909d6448c10680311e8231f44a98bcd008e28c4308908d12fa1314105850f0cda1ce41418599177e16bc40e83a3205618cc24d82ef074a08a458749538cc22edc84687971461235639c816b0eca13ac05e913d0a1e185c35588d514e61e5c4a948d582d61d9430988470ece02f42878047252a3afc3cb8a41050631f42da908d1461211e05e850f02d61d9442388530ce618446fa926a908f05ac3b38765252a02f489e884710f223543ca82638c22098a5dbc611167d235642686370cc223544e9899f147e298c53983750f2e17ec5628be51552179c06a8e45104a177246ac0470c220a0c2dd858713b9211e39c816b0eca13ac05e913d0a1e185c35588470f2a2354539895397ca205c429854d0aea16b43bc8923122e405a46ac7951d7d211e94a865d017a143c0b5913d109a211c539879710a619cc46a484782d61d9c3b28613008e25f414184c50d9617b205ed295017a211c5db80bd0766254c0b587650ece4a5430b8c4d177e)))) (q (q (q (ReplayFast.packedGroup 6 0x9741434ba5832a21aa59fcbb91de12c3e214842b13b12636184847692db21ec214842b08c6117c00c8015014e021400b893d006a1b8c8b08c46929710a42c38c688a271d944a5851292a720cc6c68cc49297136c6af451390f6252c388809501261d943b380bd0a16136c7e185ed0b1e1844289886b08c642a422f8fd901fe006c31782410c6e09a441881ed226d252e05e87f90a76252c4a989a492cb486c53a49538ad618b24a5c53b017a1fe43c54285802a0a124a3c4352276022a49ad1e724d924b62ae863491ab0dfc2258e171c96391c0f78e5a87770eec7c0839b0f2a3a3243fc017003224f219fc725067e209a430c86114f119b621b88648b5f28f47c08a2c8b0f1a740cc8195097e18d2261ca07147a263450d44bf8a16496223ac38b08fd11962198b270119110668a9218828347cc0a043a38a7a12fa132c69d10c5008649c8b2100410726075803682d70ecc1ed918481970c4451a40bd817a05ac53b876704861ce40e48a690b0e110c0658a7b0fa629c43cb89ab13be17ec0fb80e922a2206455a84a705420c040e988e511ce2ac470c8ac4819702f40b58a7114ee26ac4ef92950e72032c3ca8aa7028e082e37183a281d31f7483f82c51031032e10580bd0b0e0724534816b14e229dc4d589df252a1d9c39c85fb01d227e4069837b04ca032c51a918506222ee41de8c3503da130c80a8c4d0a6a0ac40b080ab12ca475c90442b18f560ac45e3426593f20dec06980271356277c31b8661155630b42f18ac10532099470484af146a2ee45e340e98416161c0e4816b017a4a543b2876701d2032c220884d0b5e2b02220c0e90882459480a8cc7218e454c6964441946a0c4439c8a7114ee1b8c4d589df1c8e41e4220870318be07cc25784a7251111065348a35062229dc53890791c8e03a42fd820b1356277c3d58bc7056203141c5804716b21844336811f0236070423a80eb191e259431982871d050ac601383351c121bfc2ef40e987161ce41058a7114ee19845558ac105320c2414382b1146a119424084790376454c26190c70882259429d80e9132a35741ac44658e7218dc43f846522c922663ee880d1e062a42232c0470c2203c42328c2290ff29a42fd8ac514e226ac4ef8e4702c21eac43f81f30dfe49fa43fc31114e21b8c6d842b185120ac455789648b0f02f40e48a6902d629c453b92950eca1d9c39c8a4510f2161c53d87970fa647045f28817093a166462284c51356277c27582430bf625ac4fc804717fd161e5228a7114ee1b8c4d589df0e72470461d85870f2a2a9c12d8aa918be051c51a83b5230a169606685e68b0f29a453889ab13be13ac121858713f218244b54587808e29dc5348a710dc626ac4ef85fb0b0e21341d98c4d0a422efc29a908d146a46141888e470896033483c85e702c207cc3d5927f178e17445588493098a2ffa2c3ca771356277c31b8aab25562b1414c8a351c8e112c2f3816103e614363d5927e839305ac94a8765039221cc28641c98d5605ac05e8a7114ee1d942758739039229ec3cb87d317ca205c2a6887f1889158e6da8526839302f40b58a7114ee1b8c4d589df252a1d9439c81c90f2a2a9c0a383a382c20c5480941c98392291453b91c10d5629c44d589df0e7203ec2b18a3506220ed47239079230a03340b087ab1572230c8278a23174a3b5c114c179036902f694a816b0eca13ac3b382430e7202f44e7899b14d61f641148a61074644f45368c01156a31bc57a8fe90cfa0b44447891522ba209c19e8fda874702f40b587670eca4a541148a6114d61f644cd89cf04861ce42c38d7913e20dec1d184430b4a23543ca87bf154e1f0440c8c31028e24b45168f2d1a7e22641de82a1196124b60a387951032110c1bd899b139e04dc8518d8f0ce6286c187901d200a226415182a112b1235639c816b0ece4a5405e8a6b0fb21d941148a610b0e35e41d185a5088627c41bd899b139e090c10580cb145a0c447968d3f17723fa444c85bb877a3ff2065c4c3019631322d2c9f106f6266c4e786370cc22aac56082990f82034c13285e3145a3bfc7f488551c8e37322c3c0bd02d61d9c3b29295045229ac3ec80470746161c55381c10f82214c3398611185e46248f0458782d61d9c3b29295017a29ac3ec82290746161c1d18a6b0fb2214c53587d90ce638c43088df50c5a032c8f045878716011c3308aab15821f041848287041618445ac893d01d60ac408e858723c10e8e53587d910f228f463e8a2d04b64aac4268d45249508a653587d91336273c39c86170d5608a453688531802488c55a422994d61f6439c82290b4a28f443983a30f2a2a9c12d8011103207148f082ef18a90e8e439865d04160e8a2d2c65d14d61f6463e8a2d03921f0458d90a2839319740e4422994d619743ec8229147a31f451685630f82493a2b1c65d0416460484690830986481492e904f087d158648f88ea8a1b197430688d48507209472241618dc6058212dcaa70cc6096a0b0caeb0bce1c02065c535050502f60b587390c2e032c3ca850d133e02f489e850f14e61c0440b881912ae2ecc42a854d16762c7480b88dd109102f639c850d017a27cc0b587670eca13ac94a80cb02c215845318aa706f6267c4e980d3004e158c12d8a2e8ac32a9c0a389f3133e274c3ca882d0c2e1aac1bd80d30c06) (ReplayFast.packedGroup 6 0x1484317850b01e2036c647806b0a82135c8d585f724ae255c4f0470f8e1e0a5a4f0ca6113e2321c51e42978eca050410580bd10c621ac437883d1c0e18bc316829712c2212e2858c8f018201ac7ec84d70a810a5e05e820b10c620f4316862f10d6381c43781410eca1da464c850b01e2212c06d80f506a6323c01b89e100d217dc14b81eb03da495c578844b16cb07dc51e4af183ee28b256eca4106d6287a4b0c09322d91f9e2858bcd0c222b7407c4769886e21aa0a0c20b028220a43b341ff814a112c79f4141841620a43b2820b017a05040ff827790de09da0ffc0bd02821fec3fc876504161c3c3178e310c5a048429a87830f121da43f389611c0e07fc41f886692c3029414f8c1e83ff04c409d806f03fe022a425c50b180631a23f3cc031e7d1da63b489cd002a31a44b0835d10ba21323b4ce070326419a387c20b017a1d9441e827689b3113422782c302ee2bc225fc86f10c5050610580bd10c621ac41e883b1dba18bc7188aa51c0e1e3429a91d5237a05021f3c55323910a7e05283f11c8508fe188844b076a4a040f6839b05de36e2105c0bd0e7212fc355823f04161da4275829f134e276c53a8a33141a29e48a287d30dd6161c521837f05fe3e0c40c8c450fce15443ce85730b5a248c49288a515720fd47fc429f897e082c3b4823f017a1ce414f83e7109645d431b862d0c5e163c0908a97100a1364387484b90e209da387cd15197a367c8d044d98c1a142c82791ab01ea0e4c26b8dd100750f9e43583ef06190a7e26c8a2f13fa28c42c387d30f32304c512420b847e12fc10580bd0e721d8c1f389a713b629d45198a5114f21f4c3758311104e170c7318c45098a46ac7e1860f0a4227dc3c08bff06f62ee414f827925110f9e05e84bf047e082c3b187090e1e2d945cd8b59152e20147b482e505be0f9c1e082bf233618b40f891ab0c1e34c44254b9b97362d6454b8f6896cb218c435887107de2e6c186c31122ea0c345b24b9b9462439c51247298f322ffa385c093012220122c3c871171514c630780f8847f12fc105870b017a161c3b487290e1e14c43fd823e92db21c474547298ff214ec4b6919b0c59161e05e85310ff6082c384894b0ec612fc39485871a9a2e6c0f886350c5a064c5f7c6cf166d2e6e2fa92551f252a3e3d78aac8a6302f41058709129612fc431886b0f161e3443891530a6a14f413a8bef146627645fa8311237614c40cc8b9b150639341998a8f01152fbe05e886b07de161c7948f3e92971fe46b54531a3363a8c31644bf841602f44a584bf0e121c3c5f7876916b22a5c402886701220b9417482df1b2e21ec433850b0aba00dc65384d70a4214c48d58fd90c220d54666835f057e01bc6188147134e276c53a8a33141a29e44fb8bff06222bdc61a879b1c1d2fbe10584bf12961f4405e87390ec62d6454b880510ce0ba443d8b97197a30c44d389db14ea28cc5338a5114f2288473185ab0dd60d9c68182a5104e391c5f74c31a2ea18dc8f388610c5a1e6462a455d81822b7431a855d0c5d2d662c98fc8897f252c105870b017a1fe43fd84bf0ec61c3c11fcb590a1631a40c980f301ee00dc31a823f0f1207aa57ccc5315f112fe4a580bd0ff61fe41058c310e52314c316862f032612fa618c0bd0e52161c57c84e924b648b257cc53d1c622be47b2494b841602f4289894b186232943b19144994b252c53a8c3114f21f4c3758a33017a144c510831714ce269c39c876914a2090c2d58863104e21ec2e182a5103a2ad46818443063e0b148834c558a422ffa61dc6ef1561252e05e851304161ce461d8763129613641e091ec989b136c8d544d989b228bc3e98a30929730ec4a584db1786358a61dcc310e7245d431b91e710c218b43cc87d31d5930c61058c31129702f4431894b10f530c629d87090f152ffe3758d8c929733cc4a585870852142c394496d8a762652289d0a910d509de13b88668417082c3b280bd10ce218c13bc2eb0b0e142c56f8fc918d1082e13b8a7514de1b8c05e820b10e2290c519851312da1d925fad0eb086e27624b6ca750e7218348d585ef098a036c39087d110d60fbc2c389d9086e288418b8cb484ef02f4105887112da09dc388913d12da254e4a992290a4218dc830496d94d628fc8818a2e84ef02f410588710a261d9413b87fb0fa21ce489f860d16b2142c8d5896d01ee13145a88bb7939e28b451e814f143509de05e820b10e2144c13b886a92ef063c0cc811c92db3cfc0528bff1f0109de3b280bd0c1a161c28591ab18d2141c21b82770c6e312489c42778c5e1b6464781c301fd082e3b382430e72185c43d8443041644f4388896d14ea29bc5198a790fa603a489587a10ef21dec40b88190ae2405c13b85618ac20c024b6c20b0a2625b43e88711106218dc89a915710c1082e43d85130eca1d9c05e8739176e1f443fd885d12ee29d453789d90dc641fc3908c03041a131431b8a670bf628cc4ed89a71f8617d45cb853501de288433889f7062e051c1b7820b01a63efa4bbc7650a2602f45db87fb17ea38c44bb8c038c5e064c2854977802a005c5ff897710612ffe00a80170f5224f25fac637177a2fd25dbc87b0a2602f45db8b0f19e52fd65168fe514552b2629a8ac8979b142c8d58c8f09ae300a5dbc51312db1d9c05e873912da21aa0ffc1ff03d6)) (q (ReplayFast.packedGroup 6 0x2e926b9c38b1ae516de219920a84cf099c2db52b58e9629b2959c9591441221e3e986eb110d069e0d38ef0a563154c2a686baa55f1d9c0248518a55b10a43fd8868a55733cc431842b10f54aa6718862f09d2064c58350c3945e430c50e4fe7898a13cc7f352a790f62bc2951cccd1ef54a561ba9020a187274c51f814f14e9319e34e809509ce32d48618c66a51b1d5c5255159941a304c5214cc58ffe3a3c570c863085221ea2d7c711251645646628ae10b5d4a2e53c895714dd4a262209284a50f345451252859466307c5214a999532006293ec22f220149b65328c27149d49ae2d28541195e01ac6475269845e1cca88dc1b113e132d63fe8cb4993310dc84b4c67994e3264633927c853f0a7c79f42b5856a273488d46a18d422d1a92dc7f71dcd49668eb849923c1493e29e8ca6a4871fdc3c95229827a10d4914522d88663a3a914c0911f0d488e52183fd144116462c885950e5d486e86f91e09f0f3e1c1d8521994f629c45eb8a52a41b1f5452752099ca229c2496c13f125a2b328b6ca3b1b362862633c58f0b16302a496c92d18cd2dee5098a2116f645b2902d1e101122b7c3984d2fa30234ba8fec7d512ad00e601c803b0e69479e53291e714d92a662718a98a3e7006400b8a8ca3df02540498c990c5947b61878a1a8027294c50789f9002629c272ece5d14d126a650c8a151352286a8f3cc77149d478639a89cd0e5d475e2c7858b0e5d475639885930e69473e2c286de801f04f40cc800ea37f46fc4fb51cb8dd61dea8e4d24314e5099e566828b0502099c04651c38512312c3c851bf93e613b44f851bba0b2113a8d2ca23202e287225ec4bd027a44ec920808a897b024404984bca33f07e46d851959346275c55d518f9336273c55d47cd8ad61f328c5ca21061e28844fb836586ca30d28c2ca6f1352294249ac93514e9460694283ae90070c3c401517581ee31a26bec5c30bc6016c48484b08bf317e46be516f8bda17bc0f8912aa2db2e8c5105161945628ec8b789ee8b9b1734199515f94c229245eb8a64856b021415a4caf8c6a32bc3174fe79fce17d28abc99f13a6298c51f89f312d717f44b541cd885a07328a6ca1f1436287450c8fa31429358e6b18a3c97ab0d845ea513f94361e5c50f513994ee29c45348a531f4629ea89bca13143242444f2512b81fe18d2894c5ed03e218b288dc2df04e1072e0b481caa22f14ec319494788ca005c8ad8946810f1e54043510780d601a43e64e43a3422ec2395c7430e5532b60428c69195a390a881c3c71de13e1e7c38294a1f70fe417b8452a1e316ac680881ca1d722445e3804303ea095a4a5c7950f322994232894b204a3de2351c6a3215310d44334e338f5e38ca852c64f035a1af2851c1a90d81425617b8818a04b10d44a3446588ca04fc8124947827a490404886a3128e12f629e84bc88cb1fec14784650a7a1e4a842c4330ff62eea833c85710a60fbc3e88b26a0830ff41b08e2ea05709dc1985017a3962882809c27304de0b6c1204ffb92ae1e842934ff1871243c27edc5571eed3f5e5228ee513f13f2651e8ee513e13f0e61b8a7c95fb10a457e4fa38fa635724a6c0150032005c4a64fa1958a0582102c309040a27427ccc4b900dd3e4e2c0857510353dde5e3889d156223340668333066e0dc40fe4f6d87ea307a030c0d500c13d8e6db8dfd1fe22ae26fec7ad03f62baa44dc73f1bf91fae3f5889a9e770f0c7d14985930a082249dc43712753ce63058ffa9e0b1aac03c472d833a1cb2781c5c1214906f618a81bc9dc71fcc132892b1692218c353809905c61e4c8a9855f01123c1c39b42b18f5a0ac24b5c37312d5228e2c088a29a5f04fc69744918066124266ac30723dd26164c28cd481d31cec07443a789ca0e9a259c41d09653b7e0c9915e92771ffc49d4bfb8eae2fea396c0910e59270635289c084371bbc10d4c478e7e473a3a6c74b188d12ae3a684aa9dbb1a747e141bd8b8a06f2759c8731d652cae11c8b2a88cb1fec232496d8d3225b25fac71917e9084637782109daf0c448df4ebfa31638c2758c385222d3ab634990fa9d3b0de47714be384722f8a6c9c3951b253a362a38f989d171a4c88d4e83812a3ac2732c547202d397e0c58f629c9b0af47bb49d18716274271fceff096138ae3a0907902c207cc3d58e5b178e1f6c7828ab09ba3027404f84549b7306a435e421b8fba086c3914db58fba40bc3914d9f8fb62a426c6c4391e7d35ee89e88269af3157c3e54d639476290451b8d5d8f2e26a26a2c0c9156133b63ee8970996b2584435437793d20fc44f2401386ee004a652ce8713e1321e3ec8a7c98ab1f645384c31946629f453389f71486410474347cf8ad61f3a601d1e114e12fd628787d314f52fbe2ac85b8979b12b4529443da2a610f243fc01510fd2e6e2f785ed03e21692578c86310ce2d6454b49e1a0c22fbc2d2c62d1f4218d215fc205057d0a5e437886684ef03542d2420b91623d0a0a0c20b017a050414b882904ed212e2258a408fcf30d44f4470f9456289464389e68a17163c2a042979fee1974436870e84ef1d9410580bd052e09dc285470f8c5a163c54b88668a17050414b870b0eca142c387862f0c5a163c425470f8a16050414b870b0eca082c05e86610cc62d643f3450b82820a5c3e88765017a1c3c316858f0c5a) (ReplayFast.packedGroup 6 0x2f044ed89a7144229441b385ab0eae205c3cd879d1c8e207427b84fd1a46127c55b824b1e6d2b665738a668e2324b434e80491e7623840918cf30fa21c4426f8edd162614840c9862f0c6e482a388c711230a457c62b881717822b62470c199032a4a2c58341238d3a012479d8cf3100a048c86e90bb160e336483190de82470124679869d100a219c43787d1125a23849358caf160e048426f88291ac63d2460f83f102453d265158a31145a357451348e1809233cc34e880510ce3cec2728b130326238279dc01523e52abe8c487c105120f7482f8aaf1e7633ec546492d80921a7449691f3027a48a400f8cae9e7710d48ad801915193aa651e909113e1319681585da87870f0c6328f3a9d0f3a1c51549ad8fba26b2743ca331fca28b2734c1e90475380e68487f308720262564c21704a912f619d84311fea12f46564aa3959219c23c7c7f910c614ec551918910820a243c74b25964a29e2662d13d15021c8c9694c3b93a207941204b8f89321692573ca2b21c22992570c01923052a6e095839e952f290450f814f14610abe1578294951f0bf43ce8818935b087c83f49a9950a08c448990e315cd244e11891008b6f1e7417d88188b2f380c1cd455b8ab6286a2b1ca8f146115763ab875914010f1643183c5011e08ac39b858b0a1720f431643c5a3de464c54c42078eb23d22091d13f1351044654d8a60821b17ec51540498d3a01243fd812315c1012634e80950b6e048c0488cc515c205049538a97139a043487c9063194e32dc024810f812a49ac95e808c80932f0c96585ed0c2a14645fc8048821b16dc091869d198a130c953844315c202543e882c125a61d047a083c5021a02ac2ae8b07098a0d6c39387211d5200c43768c3a821b158c091869d012a16dc662809115c2273416f87d125a61d0454b8ca7196e043465789ad0a15043634e8ca70a424a9c0a0801f25964b5c58385ed0c2a39a4086810f02221e5423b8271040e1c5a2b1c2c102461a742db8ae10fa2331495384430986025404892d30e820f1489e85970e4215742628b06878b3d045338a1914ca0f0c6988b9f216e450c1e292da898728ac5198bc11461048e34e85b702461fec43189130ac6130a489c091012a174e41d91bc8ac71fec435886305c63ebc8a944c38122493c04642e7946e31dc51e42b5945628b463b8a268247025434e85b7024646ac8628af110de0ad45398741105229cc3b487d1227a1c842628b0701b603c492b42b5812a024434e85b7024610dc3b489cd20c6329c65b8bbf0a421f4419d91ab218a2bc4437814105820ad437587410e461c842628b070bda036c93580f10906185427585190092090c387895717fe1e043ce82790442234c46b88ad1196244c47281fd099a15cc40e844b06010ad64ab882914d5048e2db869d218a2bc44378091012a048c5328a3114822b7450f831707e20d1406d8b070bde0ad427486111d0e27d2091c5b7218a048c4148a80824720a409142b5803a4b2a091c69d15e221bc04a81410582024430b913d23fe0ad467983ef05ce0b7409187d3188a13145c78b070bda14842ae80f912ae043c08882710985048e4e9899f14c628fc50e8a6b0ac60c5c1b5902703ee2f943d087d7104e0d0c12481d3094e174c2e78e09110a2f1c09181af0772057215ac69d15e221bc04a91ff227a050404886170fa249b42b18c45098a2e3c58385ed0a42157407c8957021e044415a84c28ac7267c5318a3f143a29ac18b836b204e07dc6518be50f42255c1a181d30b46129c2b1526da46631142628b8f0a422ffc4ab855b227d47fe0488095145e2a3c62284c5160e15747ec51ab8bee216c8d585ef09ae49aa5e7cc45068a13145e750c58b6e024404a869d1d1e1ffc73a83ef05ce4b349358caf160e131426f8829218a479a8c2c74b251943160908a8f183e2b6e51b8bd714792a3e5138bd7145916de2db84330122025434e8cf310ce2734172887b25462b6c2db869d0866119496c886710f633cc16f8095012227343e8913b245a1d042fd8f41218a287c430c7411a0629e443089a30d3a0d9c1878ac5230a1bb48388831203e2a3a8c2c7210e4613145838fd901b649b452783450afa45160c491fea18b1d0489d8bc1188a45142628b070bda03e4087838b021a09a423b81ed07664aca2cbc741227a1c443908817098a16ac7ec91850b2e431256dd2d908661a742db922d08ca0b044e58a6725aa28645328adb0dd6219c295887b08862e7c838901f216e4b6e32a8ab6a5b31a742db922d08ca4b4a2dbc4330d3a219c41f85b6a5af135c7ec52d58e82298a969ca6314ea2f0453950fd977e43f22dbc2670b6e2aaa968d2511a022ae41db844ca59f0edc55c52cd803a4b2c39b4faf9fbe21047d752cb8932329a02ec2ff00b9460e00a8017230538ae3718e2a9f5b27f46548fac82d311e423f9093057a05a41f552c99c9a11f2936c86124d93a967528a78a58f193491552c5a00628f2481c5c50b8638247498885121a240c26685a30d760a94325889c920716ac48182a5178d49a63b09268a5872994530900314094b063a0875714994afe08289aea5174a2c31a52bd886e08cc1ae52bb94de2d4453a52b9812614ec6534ae195c221aa87ac43721e94ade677847684b3096411d528b8b161264657520b8e2220c49454ba58e16))) (q (q (ReplayFast.packedGroup 6 0x2a5a186c79921861bac4a9803685e70b9c0488095006e1a3474783a707de32bc9358121166e183c85082f313ae28c450f904514810bce3cc928885cf29e45198a2114860c5c1f8836b05ce29d43a08bce85cf290c5108a3307e2024404a80370d1a0e9c657829782424a12133c03710da21c4048868d086648b489d8cf30fa20964262826504ce268c4eb8a4114e61d04390882319721bb437790891eb20f2c5d18fdb153d099e01b886d0d1a48b404884332276096426281bd04cb29e488e8a7484b300dc3468b070a6217b20dec0370d1a2e7c69886370766099a075c1bb08e9012685d8450806f1a7401b80eb00922d6428981bc8497024c2738c670a5a3b720dec69d006e01245ac80eb037a2c7c55292b9026a2a8a0dec69d037a2c1c06d804901d600dc5ac8cf307de130c1868c59144106f602480eb0d3a00dc5ac8cf307de131427384c3061a4b4c3a0835a809303ac01b80490d3a092c25e8431209a44ec4338f6b0b1e164c2c4887b0c5a18d458385ed0c6e048409b80db01e217dc33886150a8a159c275825909aa074434e904d0fa2012425e86f725a60994496803305ce2f040de89f5185a034c14b42e793ee30b406981bd052f170c26785e284b341343e892af198a08345fc424b81d600dc34e824b0ff232ca125c24b006e024c34e80eb04b2108489d8fd919e63dac2c7862d0c6e17b42fb92d30e822c1c06d8635024206f43e8856f1e82099414b8ccb1782218214bc741144229441ad8b2518b24514613426594ce252c41842598d3a092c58380db01d639ec1f78c5916f5092e07580370d3a164c65940eb905203aa11fc84b146107965ac896119e5048e51f8a4d12ba2822075c0370d3a03ac3fc853b170e2a947fa878f097e3b74555884310820fbc26284db056a08fc12540eb806e1a7407581e518d6048c5ac8af119e60fbc28585210b162c1c2f680db01e217dc92b90e90fa6255c7548a6082471a740f280370862048c82641e581d600dc34e8093009207945ac8af10c0e33ca0f2c0eb006e024c34e81e504b2136c5838fd901fe2b3431a883d0b1e099212cc61522dd079601b81e50c2231320f2c03701d645340f283ef04b22c1c143c0db18b1096634e85930b16142c43141e5806e1a74679812390ce163c28540eb806e3dac27387fd160e3c8c34e803709ce2c1c350886f0126012465a80eb01f220f456640eb89ce17b458387fd012603ac30883c50ed61cba01bc0490d3a3cec0918259204a0a1c0a08037087203dc4338e7b160e17bc415870f0ab614041ab835d070a11cc11e819f03ca04c46258716806f0a1c12c81230d3a012479d82970e1e11bc34e812300923cec12c9025050e0a5c387855b09d60b9c2158cf30fa21bdc0a081750ede443c76e8b130a6a14f43c180db032600dc31781d10c6e19c40a387cf0e220bcc5de89f7231607b406987170f9b12742f142f380660bcc65e8a1114660c0c4f38a2f22aa3d843a083d11756396c2be89028e231f34388476f8d3a012479d812304b24094143829705ce10ac67987d10e1e156c27586f702821314388876f0c6e1f363e687cf125b1d04390872710421bb437780310bb63bfc56284ce8f9f49e453347cd977a29d23b7c4d71f1a18bc3b7803b032604c429a87830bde01bc28082030e2d1c46515921113ce28bc3a08df917551c3e81280ef15b22c1c9548af909d10b9e09182870d3a012479d8259204a39ec1f78ebf03320654583862f09d218dc56c8d74852f0a1c12c81230d3a012479d82e7052e11be301846e852f048c12c869d00923cec8128287052e10ac1738cf30fa22a040ba928f0e1e00cc2628edd162614d406d81930c5e18dc3388147197a3a1c5de8f4114ce2884537918b06ce3d845628e2a8e1f4a3c39092bb0e4e1f3441086e30dda1bbc01889cf226a27c41e18d450bb9156e30a8b9a85cf40940778ad9160e4aa42748c530f9e3d9214bc28702461a740248f3b04b2409473d8199160e131449a82970fa22a0439092bb0dc62eda14bc2590d3a01249558f3a850f048c34e80491e7609643f992aa84b320a434e80491e76048c55782871d7e09640cc8b0709d22b64262843908562a0414b87d10ab50a5e34e80491e760a1c703883d10c50a1e4148cf30fa21a7414b825900923cec540828701ee2c1c26282e709d62b641ab835d07260834121872722ae29aa1bbcc8114d50a1e12c81230d3a2a0467988670e221f4414b8049155e3cec0ba8ae7221e3b7458985ed0a7a2efc1f480db01de064c01b85f70c2a42843178cbd255e2aac4218299050e458438782ef103a24b42ad913700660d141a3821f167e0dda573c25902461a745408cf30fa20a5c0248aaf1e761314173855b15b303bc7f9455b997a1f348b0892d0e421b8c51e855b194924b691990e88f9b28b45a88a2e85cf096417381228e231e0c76d42e78d3a219c0248f3b107a4aa212cc69d0092048c79d8d091dc620f4703424b85ce28ea091c69d00923cec4708cf3100a1a740248f3b11c2048c6798e7b04960cec86e90bb004a08da125c69d00923cec4708123178633cc496871104963b7458985ed238e03bc0c9926b0c2a18bc00f875d18a61f3439a851904b21c5a125c92d0d3a46ac0248f3b11c2048c73d844319e61f4426284e509be32bc65e813b21be07442618ad91d4a) (ReplayFast.packedGroup 6 0x8c43af91d51226418c01c8cd91d2a45d2425c9c7006e277a421c009015e3c0c7a688418af214a23e7ca23006e285a3c7ca1d191a288a1dcc3b9259d1dbe53e867714b91da63728a408e533a046c991c48e23285c1fe8a388e1f190c52146a39b262cd2264c21709921f6c39346a1845a2fe234ec0c514860dd463c8a328d1b28b44be8a2e8ce328ac7028a268c0f3ecc2d7c7ab17a516965118a77042e2f9a2b3c4c709922a4a2adc8170e42168c2d58f748a83303c52e863914cd14c66fa835906ae1a5434880888a5b0c3c5744513904e3dcc19c831515620f245e3450b8932475c2a04503840a3e62280cb4d150a109456f44d58716011c61d8270898707046ad40bd806e02f225fc22f060e09c225ec09501220c1c138808908ed125e1bd8315165911d62c485950dbd11ce2e08a5e88cb17bc0778f3a878b179c2ef43bb888648aa186c03714510a1668a8a28821f19cc01b91771052043a131c0d502a60cca09dc17b02f20d12087c673006e45dc0878689027619cc01b8263088619cc37a8a81227a00dc53b8a2314f629a489c8bf50a561e5c275872103ee328c2d180e922a2206425382a10602339c266413b821e19cc01b813b050a00dc34d869f0ce62ecc186826707b610741e284df07750f168f384c5077738a41d44285806e1a6c34f867314f629c45349121218e07dc0f6915101e6137c3d082c10f2e277c22187a32006283c3b0830724d227443e889f91032429455b410f850a00dc087882912cd0a160878689150219cc281913d0ce600dc53b89df14f629145388a6922a244845fa8fa30e42328c25784a70b4613345478d8921a9043e3398037021e459c53e410f90521a24142810e863b4824601410f806e19cc186810f04c50c366c88a7a821f1e5c5f2810f1b22433452242858ce600dc142916714f50a5e0d48b6717950a16339803704c61e5c3728673006e2f94554810f03da0ecc5d991f11aaa26ac5228a69224203cc6c48fb90bce283c05587610b22493490d413ba56a1d2c5d98a70821f04ec4d189d7143e2b74536810f12b104ee09d826394e24824429413b8dca2a0c5548bb323e226ac511810f84ee30fa079cbcd14e100de08780370d1a03cc5a0813a84b30ae415e847c8277043c07980370d1a30e401b868d1a9a06f479d8199032a2cdc58386350c1a07c2079c10f01e614ec09d80370d1a278209dc53b0ff200dc3468ae524c218d4938826281e7043c07980370d1a079409d825901ee3cea125c2fd055220620f2c7fb0ed104ee68484371c0503ce08781e5006e21c4436813b0d1a09642d2853d01e628845098a11049631a43fd8b211f0218dc3ca862f237a03044bc424b806e1a340c9824a81e700dc438886d0276096406d80f31486289418b828518d21fec67983ef15060d12142c0370d1a064c6cc40f384b2036c1b58bf1006e21b409d8259145e0c3c1b580370d1a169429e80db068a0d1c1f7820d042e33cc4fe87fb0f123cfc75180f323b22a3212cc0370d1a2cdc583860d0d9e38c427441e5821e00dc438886d02761a3468483ef0fe6079412c8a13142232f41dd4259806e21c4436813b03ca1a3468483ef0fe6096451292870f2a1e3413a8f2884b332f40f280370d1a34241f787f3077600dc34681e506d634241f7834501b62cdc307892913cd079601b868d1a120fbc43688711442290c519836b062e2fb406d8b370d9e0a5c317413b88ca251c8128284821f00dc346813b03ca043c5ac8862821f04ec08780370d1a35344708f3a849742b431741e58276043c01b868d0d4605046a688631e762b7c8d6858f160e183c89541418862219a09dc1e5021e00dc34688710282048418e8259146204ec5d28f3b16b233cc1f79146827728c452089d7006e1a341258f3b029e23840c9813b143e2c1c66c90de84b300dc0a0868d027e04f479d830d04b2287c2c9858b19e641841f786cf050f0a1c2f7431d806e21c40f2831d21ce1e64943431d828200dc0f2810f0d1a04fc09e8f3b061a09642c590610c6e2e7a186c0370d1a0c32173c31d03f9099e00c8015002e253a132c7af1ead079608780370d1a07946a6886311c23cec56f858f235a2d6458386350c1e10c407f41e5821e00dc346887110da29e41338a750dd61d043e98141174a276413281e50e4213141734265806e1a345d2813f04ca0c36218904d0b1e164c92a906084cb0994262825884cf00dc43688711486043c346826714660504125812113b223840c9813b160e437c66c8a2107e24a12133c03710da043c1338141027a04fc4ec84e704b1099e01b886d0d1a10c482687fd092e276211fc2ff042637ec229410f806e1a3408781bd9a9a0bac4314141806e1a34317928b24cd043e01b886d10e2024404a868d04ce10dc3b48e8f0fa20ba483181bd021e329c9658521196e4954583862f191e441c17380370d1a05042d78717239207b4394823e85cf00dc58380db209e28cc52189f707020ed417341bd806e21b4133868d086e3a3c3b487d105ca3dec1d982e91a520d7c1ae80db05ce413c43881bd148229cc3a08f5913ea290484489d706be20cc3d487af113a23341c98ffd01a6416a179c31303fa0ce2173c037209e1a3453c89f714ea180c37587410e4213142f6860d14a226640698be084cf00dc436887104ce0b9c179830d13ae)) (q (ReplayFast.packedGroup 6 0x220445b84c7090a038c4a6860d1ef2176c1be82f91c31086600b8019002a1dc449c80251d8e0de46348085088e44bc10c4447804a3b1c3a480150032005c223896f06f231a404283ef09920c3c92f4771804a3b1c3a480150032005c223896f06f20c44264c829127a1b8c8cf44478052431c1e68447002e006400a89d1004a3b1c3a48029218e240401584c910aa215c59887ef0ee20db410b919d069200d441189b5067e061c242888f0bb624dc32188f8899300a48638c37088e005c00c801513a2009476387490052431c480802b10a2062475784c90ee20db410b8035185608a441186ed111e0d1c4428937015a36842ee88f98c9a1a0a3b8c019002e00546348085043113264e880251d8e1d2401490c71d5e111c4838017003200540158c69010a311c10a840d0e4625e441086ed21ee22146d18379019a2b146eb85df0caa00fc2584447802e006400a80251d8e1d2401490c7088624040158c69010a0de483883cd072a0a7c22388530312132410a840d058e1c8c4bc8251104243dc0fa8da3113a195461644c991f222a420884a3842e08a2223c029218e005c00c8015079a0a7c480802b18d202143f687ef1152103c10cc21912f10f360128ec70032005c00a897512710a7e0148953218d08a65ab87ed0afa1c9a10cc41b06b900d641288210e9230ac428919c8053006400b8015006a24f437180251d8e1d241bc8029233d00d600c8017002a00d40ffc82912dd00d601b89c90c8600d400b8019002a00dc4e489d1004a3b1c3a48e9f1b42055c3218831055624042e085db0aaa2f1c48b88b9113a241c37b802b072a32b467f8487136a12c457b84c90a5100d600c8015002e49ca012c9d1004a02940ff836b12aa431c01b89c9006a18e47bc86450c82170414f82430032005c00a89010052366c26e889d119a086419a85df03a607f42568a93129908664aa90c7006e272401a86450032005c00a89010c820a7c01280a503fe0dac01484dd1572230c62c864312de18e47bc886d0c6e034c2ec8229089e0ecc197884d10521e544f08707127907fe4aa90c7006e27242e0829f004a02941218019002e00540158cad12720dd401483b5104e07fc19984dd14de0334555403592aa431c01b89c90b820a7c01280a513a2006400b8015120200ac0108035195a24e41ba8029076a177406a882718ca176c0ff84dd0c3a122c0ec85471eed00d64aa90c70032005c00a802912aa431c01b89c90b822abc4aa90c7004a02941b58021006e27242e0829f13a2006400b8015120200ac72285db104e187424586ef0dc613742a383cd1eed00864aa90c7006e27242e0829f004a02944e88019002e005401a8c69004225e4656893906ea00a41da8ffd0bba368c06283891f6a0452010c01700320054010896f12aa431c01b89c90b820a7c01280a513a2240419d836b0bba176c10c893908762fc418b8b35030e02b44138a6f0916029c54a86751f2a3de210cc9d1004a02941b58955218e00dc4e485c10bba0a7c1ca8447089e11340a8817d04320924543421992aa431c01b89c90b8227442ed8025014a0dac14f8019002e0054480802b094608645e3889d1172229467f8d23090e26d2251c955218e00dc4e485c10032005c00a89010af219d467f8f79117e2a4c44684a91299111e1ca844713a2255486380371392170401280a506d617740ab85db053e006400b8015120200ac1e684a90432253433a8a931ef1111e01283c7014908662e085db0946151c3108cff015e060c45e88bb110a2a444da821906850f362ee81570bb624040158bc70052366c562882703be122c558402192aa431c01b89c90b82009405289d10032005c00a8901005636842ed908900422c844188835195a0aac2aa8bc7113a22e448b8cff090e15e44da85290ee2209a14fc955218e00dc4e48025014a274400c8017002a240401583ef053e27642e086431d3e422401088310bb60ecc1e68cad0aaa0eac5e383f907f604844528f4d0af23c0a14fc025014a2554863829f195a0dac1f78f9513a200dc00c8017002a00a47bc89c90056391431c8ad7088e11144a586c295af255486380371392170401280a5053e32b41b583ef1f2a27447bc86390bba006400b8015005224040158c65105221fa14fc02507de31a4042835d053d2abe0538a6f104d2aae43e80a69547155c5e382a900cd25560128aa3014a006400b801518d202145b8885717ba25e204cc099014d00964aa8025152e431a551c6731e75255601290c7002e005400c8954951b18f46704025804a2a8c4a6803713922a347bc8aab1c16368a555cc69154b18446b94025954625346348085004a2a340d0803713923de44e880170032005401d8fd90ce630a2551c03713922a347bc86391e7619cc6134a8d8032005c00a8a8d12aa2a5e58d8f3a951b006400b80151d162a32549c0170032005401d8c69010a18342f986731d162bec61b80a694df005c00c80150076021438a873504ce1d7c372893c93c3005c00c80150076021439c87410e6a029a4e8c5f7002e2b5a4b3c06905123f7a4aec7bd1c6d254e00c8017002a215c3398a8c929f257c429494b979643ec8818454928f183426f85f2926b193453e492d998228cc18b8a20920717ac0cd91e081a303442ee48e19f361cd2430c82506f60cca01cca8509ca) (ReplayFast.packedGroup 6 0x2a145a6925b0b2625542748c3113ee14040dc83851e423ff2274c38906f911065198a7d235228841b38855166a1f441069100852f04d43dc802b0f2a49ea0b4c0370f7204d40158c4b0f76051c3ca816912ca1d0493d8a7d134e299c5198c871e5a34fc40b89f706223ff41de8ef082d31e540b48a751762298a0b4c795052e05a451a8a69126a20da0b4c2970e8221d43ca844116160fbc0b4838b1cd6452a0b4c79502d20bbc7d542978e8221d43ca8a7d190e45fc40c922f10aa0bbc1c583ef02d107ae6bb8d35011504d63de919b1896418434480170c5e14f409a808a82e315cc393401782e21ef48cd802b006e312c3dd87b90f2a418434492031d461e1c317801702be39fc43b81eb0d1218bc00f8037046a03fc30791290bda1b642cc85091dbe0e2c8bf8b6700ca27f451787d9213908d62f785f50c1a13a20f5c2330e2607aa0b8c171052e14ec3c18911002e08d4384873092230a5c3de8ea2852f1ef48cd906082e31ef48cd817101161a2471841718f7a466c62581351d7500ae566868902e22b346258795106604dc1d98795052e06746319117230200aa14bc3b3075505c63dc8acd1896299c4ed89a7006e29f433981470bf624440b88a2106ce40144a586370c962a1c1fe83c71ece2d5470c829715212a1e4ed8395028e290c54382a716b92a1e5108367061e462c19a80c51971252e18786bd0d7604ec2d18ef1078e0a9c1b2897082e304dc0b849118ce604dc4888a2102e32c7c0b849118bf6276c4d3803714fa051c1878367150e3ff452189f7066640140628cb90c6e1af435d813b0b4625c20b8c137122200546aa842f02e20ec43c3894a950f0dd41fe830f150e40146cd8b55089e13740e981a91cb52b366258137159a2b9c0b8862e959b312c09b8b110f7a1ee45668b7d011639340b78d2e96fb2b3429d81658c6a059409f806f096e022a5a7c1c70c261b62051c0150fea028a4adc60d16f912ce412895a8183106c805898907b612cc23c847b114e1324156806f169e34d4060808b052a397c3df91db07453306889911090b310346a1885899770b748574cb983823e7265bc3d11a9620ca298c0f10a610d4e86084250e6a2a4c1a990b4996b06749024cb389ca1cba657c435002932b6218814110ca1654385880520ca0b947bd83b107be03040a14607819a181a2fcc69310c502162fc8bab0bb602144f84ca7812606fc34a9054994b063c82a4c8da37e27e2640c7b11f5531e64fb8bab14cd31a651d8bab13d131366268a6498cf1fe43fd801498af29843cb8a6498a72f5c5234c4d93ea382c52d4c4784562bea61fca291c16279a61dd0f31b0930a63328ac097f328e41fb8a288187030c0454bed90ca067443149038b2a240a48fc57904f6238c48f80830d023a32215c8670856005257cc4271bcd15ae2b58e4d15f12f861bd89e31b5636a41af8de5084e106c507806513f92f0e5c5896d17851a5e2138c6b12da219434b82df00292f760e386130dc12f4e377882703ba1c925e7ca4f244235c2470c8e10e5d069e35e81a70d752f36439884c97871a5c00a4bb7970e2e9c65d80148d331a5c34c479f88f6120416e830a8d331a6400a473f83360052289c73f113a39dc7cb437186e207e439f86e318821c143cf83350aaa129c41285128563180c069837b0f5a2edc2ef8999104a0ac25dbc0d306f6009c37f84970672056c7cb4b9b831e06341ae4b7b8e761f6c91f881696e31b8c3748222894b22042528ab896cf345451a4b598f1a163c3c84b418f1a1e4c2af853e967f0e145a74911885a24423a7c2ff0e9e0942596c63914bd10fe39d8dfc875f0c9c2f04195875e0ea40ca843e962710d42198014960f1a9c00a4af987562e340b2806e86cb0c3c1b24acd9c622b340454af19f8629d2573c291075d1fbe3f7840910a92b9650c8c6d14552b863768df0843310ac214821885db005411a909b0fee0bb256bc695206d2abe2728aab8bda1a44481c5f1120617b254bc9f90faa27d254ac75d152716448f04a6f8e96295a4f0c7f513b31fdc00a4979883e0052130c261090119ae037866b061249d2403c73123aa201a4b7c5f50bde137c30a408f8dca0c72046ca5703ee296a045c08b011e023400a4953906229f24a6c5590f15252e0988632927b071c49e42b182b60ac249ec6131ae524e669b87369203190c52f48f98d5a17d243fc387193a0d5a3d2c873158211ea3b8c54f19551da64388e7289930ab418544478ed228f20b3c0471bea03c4611819102cd0df6489803904622a1456f819906b10d2601b82e322a61e4c3dd8f068053445435386a500510c6e017803117ce260a17cc85305aa215a133c0150d2e2d020ffc80f08a906f677292471425029e21c8014813328e478f8a02810b12b44f5403b943e2f5c50d40258d2606f200cca4b0f2e293a00ac015002e0064012887f03fe00ae01580a7003202648638015002e00ec01b89c9010a1c543218ae0804b009476380170032005401d802b014e021404c90c70e2a400c133429f8f4a20c2052c3350662055c1558b5c81332a5c3e880990057006400b801518d20214014897917ba0a7a014c0251d8e0864052837f0e92274401490c7002e006400a803b120200ac634821707fa3f2c1a48fcf1046209418d8b71045221543928673030e1fbc548889f0be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30d4616882305623ee2400c0f10c223a242f884c50d19144e1bc90031462247450882431376261c01b8a290b82099c515810d0c7201847058e790bb62b1411b8a2f087e144a133c86d04ce2e9c34c88668f7728cc1878379048620a41038ca9145a26ec4c387bb123a0cd41b28157019a20045548e2d1caa1ba47d98f97054643aa400ca33048620a46548379061e0cd406682070f76055c516891d1376261c05287ad0b5e3eb47d9820f1f2e1c123ddc829195225623c3c8d70445129674b87030e0207cc252476f8e96286a39dc4b10bc11a8e3068aaa86d316ac533423f86d208fa34ece47114517f639d8f628ab700dc65645478dc62dea28ac64d1071144619d86a289d3065c5d244178e96328a11bc33b046d0e3e2ff838e869b18145b143498bfa42920cdc73b135904fe3f9878a801f066c0074133806e3702045c133011504e609c808a81eb03d404540d781ae022a06cc13f011502ae055808a803b007406c4143803a050a0a2c01d0289006e00d814281f3006c07c42f18e1e28e20e1d1f91d3d019e3018f1880431ef462587bb0f721e5453a874100ce290c20b80210bf6180c2ff8a6713ee29440e18a0d22b20bfc3e88c870ab60fbc1a685108387070c52180471846288417883490a2a1a4c27445158ff61fe44e844e990d60fbc75e8bd4869329f4643859310a90bc60e180470d2a03bc2f9811709ae035c0b6880112221a72010c7b900ce290c53a8417005629742e0874113b6269c3ca82f10c8225541c785db09d2207c40b8a51093a283417b87d1190e1f6c3ec87630ab61dbc431887b0d56151c28a802102ea223c49b8684804300841a485ec8a2b16cc26d85148a8f170432085db0a8e18723b7c6730d264ac4533455b990e1f443c342f18f7229d43a08067082e290c0158c4b028e1e543b782f110321f442ad83ef0f0f341c43285718d2621ea2adc7b914ea1d043ca806710321f6c3ee87d11896290c1ba89db134e051c229844d069a28841e389a117a90d363dc8a43176e21ec349904d250228ca178c7950f72312c0a3802b14861dbc52e85c113b6269c17e889d119a0bc43ed8d010ab619cc1a6455b8f72290c0158a5d0b8215cc5338693069b31ec3dc8d0707de290c17f82fd0e821bdc5e981fd069a112c519434d8fa24134510836b18ea1c6c60e42f18f72276c4d38c4b028e290c37b87950056297417e889d0ae234043a088170b32016c49389210b821db41a686730cf2060c53385ad05e2070c36c86370bb61e1c31042f18f720bf417b89f707020bc21a6c7b913b6269c625814714861bdc3ca802b14ba0bf444e85711a021d0440b859900b6249c49082ff141a0bbc3b7876d0ae6299c2d6869309d6156c43589050c6e1b640e1804b069924162e085db0c3a1e1e24f85288ae718e46dc45718e82205c48385c10b421b242b885730e421bbc37686230962221405785de8edf1d0452e89db134e29f464381b91eaa1e1c40c44178f72290c3a0802b14ba276c4d38c4b028e1e542fb841714fa321c0dc8f55102e206420089551a01105e3dc87410bee290c0158a5d13b6269c62581470f2a105c306861114ce150443d89f70a12306436186730cf219d42d488631a02347220bc7b90e8217dc521802b14ba276c4d38c4b028e1e54528838f0ab6105c339869314ce1c262a08c268ab71f443fd87f9102e206400a85a102ea340220bc7b9005629743a085f714a20e3c3de879510c621ac43d90570c1e012c20b834d22b1105e3dc8a4313ee0e043de905707de105c0d2845305fe0d3450644178f721f6c3ee83ef1486276c4d38c4b028e2a446808ab9078e11321c7c5c11e650d36389870904e609b41a6838e85e31ee44fb89db134e312c0a382f11e69019e3dc844314ea00ac52e89db134e312c0a387950dee17040338a670a8217ec2ed876f109e24d41f7855b0fba1f6c6838673184e1af4958817b11f6105c5488317120a2b84258455b8b8217ec3a085db0886276c4d386f7102e20642d182c70ab61af40bd8c2d12e1156e40c82c7102e168c5fe8679109222a4482890f1c7e1bb42ad49358f7200ac2a08a5d0b82312c49a81c118f124d63dc802b14ba17045338c4b185a17042fd85dd018a110c3a089a7028e1e544fb893514a2309c2d58bfd0b0219e467686c2926b18447008a2118b20c3c06d919d1ae62832033c7b914ea312c49a887103721ee46438a7d0056312c3a08a5d13b6269c0a38795129627dc3018c370d0219fc40b8819163a2a444aa8ab905420a8c1bd806692ab1704320854d0bb5252e1f787b9190e29f40158c4b038a1aac3a08a5d13b6269c0a387950c1e252c52885ff186e19cc340867f102e20642cc82ef163a1b6479a8e4d05420a8c81f92b292971ee453e860f07de312c0e28795129646a442988170ce616642b586d89297183c61780f1214e011c8bf4935838a29d449a8a7d190e06e41f787410f2a30dc33988171032166417792c90db924d67b48b87161d2446573808a90ef21c45d38bc2906f011c545476f8ede2bc23c3c4011a011d160e28e3c8b27488c53e450994ce290c0d889f684cf2e9c21c826689d31d146554441890232ec23d4297926a29a20dcca7d190e215209ac64d1755028e92d80a2805700dc09a87b910ea05a401587bd18961eec14b8a7d146645fc1888fcd0882) (q (ReplayFast.packedGroup 6 0xc3c83485e2878b005c51384ad01aa17fc50885df0bc617040ad8a2910c226b2186c367061e3e92143c7ed1605070e21184251e7d005e00b81c3145e1d844fe875d145a1ce44dd898719520de44158755105a20e43dd89e71d1228420e1c28713fa070c00b87630e3202f4514868d0fb248e42628853146619cc6af8b6285571a047b84287850e0cec1dd801704861c6405e8a290ece20a41868a33144a190c2e08c2d13ce184c2984287802e1ce41bc82430e3202f45148a11197a085c5658be7030a1d9c3dd830d078a070e0e18a34802f2cac51784eb1376261c0e18a35002e28ac1dd833b06ce0a1c22182ab145a1cf465e86e31a820e3441384390b86422c7498eeb0e490aae1dd833b145626ec4c38829021a32f45199211176224145629071106a350473083d105561034760897107d90aae6de8854850f2cac51781c3146a005c1dd8f9f1449005e5958a2f038628d4306801706760aac3948cdb0ce60a1a155c01706ce0cec5958a2f038628d422182ab105232f451987411f4a0f16838833b145e26ec4c391df0fb22f6c80f826510aa2ae433788490452207410b8ab68557005c19d860d165628bc51686e3197a08cc5198eb312c9005e306801706be27041814017942218345958a2f1376261c155853113ce005c51686e30e7a18945198eb310e628a406986030b8230b441386370c8a0c540b083c50f2a401c19c46259422005c119c82d1055005e30682ab0a62279c5958a2f105228cc30180d31b4228a43128689166e131426d84d701ee03d49358f3f0466426c00b92070f1a07b43e88c350e82326a298c3870a610aae3068b2b145e070c155430d9052408c51942ab946a289451787410fb2214c33985ed1bea13144f3868d0e4220a441189291465070e5ae82ab0d2617b42f78c8b10da28cc4388037038628a2155cb5d006e28a41dd8b6306ce043451583bb0b8228cc31e833b1376261c2ee884304ca33a45828673061a19e415581570bde2ae406d8a91197a3d825b1c3bb067628ac4dd8987105232f4516810d06ce1b8c39e85c10c72176c2ee8ac515ee12bc06a827720f222847cb88e3043a086c8214b5d806e28a42fb860d0c2228ac5ae89e680530864014886696bb18e45d74b2b8d4628ac4818611165628d401b8c3e92072d1426f890315392cae3518b4509be1cd410687d10c220eec4f3836f10a619cc58fc96f01b62f9a351c4df0d452c4637e8fc0961f08c4441838513a92bc633e90a2959b137c8e64aad9596208c6154a8b942228943948d9a9383284429883ba887307cc3aa8f72831f21b401289c1146220a451686e510da1a644338863151610e456f8d5f031d2a2e01b8a2913a317048f449c1905221b454586991382219c4e88862951721b40124a87838e0e1c23f49d1945a024c5188adf0bda18345eb8a26938321b44e08a2f0d320864402886893831a645a3896d1e7d063e436869310c61f440128f95144e289401b8a29146226ec4c38757151e398c0c789c11d5a28bc4f386eb188a131c2e08ae9185a0c4c18a86451559063e512837507de1a4c01b8a291376261c5088cbd12c210ec1a28df3031e41543078ae91c8a279c3798d189383326434c8b471b1a219a4d6d04f13cd0bd60f682f4861b19ec33a830d146926862d58bfd103e1b2416488a492cb2ba451448438b8218e42ee883502ae176c418855513760aac5e388b90c3e02bc09481770d7901fe2e0861f0c3a210c094807f0a51253e213838508f1252e3728aa8926f1a540778946926b206440d87570b5924463d683c703f63df455448018fc20ffc42a45138ce617ac4a743cd8cfa416435e43bb8a2628ac508880107760f34482c0fb0bf61934416882b0606034c2ee8825187e178c4188c35017a127468f43cd877617ec326882d1056034c3af85dd0a0247e443043bb8c9a20b441583bb144a0f3443fc75f0a010f364f3864d0776289457c8a35198e20c43ca906f01e20fbc211887f162e0f343e88ee11ad628a2280c501110520064fe83790a26284451585fb105a27f432689bb130e0eec5128801104a170493d8d4914521e5448289e701a630d42f185551c1d241601b8a35070e331c078887f06b21f445958fa91dc207a43c648018bf6193409a85dd13ce20d4197864d0776289457c8a350eb219341dd8a25070e2ec4078887f06b2203c71d4607871218440b34513946628ac2fd8829145a28444dd89870e96144c4fe89050c0e208441285c10b8a1d5451481fb03e600dc7048a3511da20045128e450bce16bc3804801946620a45168443070a200406d80f113ce455406983d502a60402482ca2b0a2627f45088375144a241451a86a1084e21bc4e08b8a920b0dd4512830306be20a451680f11003434c1ac8eed145d181e5198829145a17ec03089fd0c0e200418a80cd1f8d20064dd8a33105228b42fd80611b6e181c0fd8bc7130e3ecc1e28327104d181e5198829145a1d2c4dd89870c0e2aa438285af094e228c4008ab091470c540668334900328cc4148f731459181e4148a2d0e9626ec4c388230dc60cd461a8a2f019a279c1188fb3071216bc1aa8e5513aa1d845134513905228b43a58a1103f20de42898a350c0e1d5641088251b61181e1bc8a2d03f21d2c2fd89bb130e018441c89e71002289c72a87550c0e2bb241cc37903f2) (ReplayFast.packedGroup 6 0x2eac705925d08e61a1c2f7856f001e00524a9c29712a51c3614b8c48821f043c3864b2d8eba02f22b9c6790ae514463748f2e8a1b168c21ec7d7082d043e0878a6922e24704065843c8997233c0fe443d946a29141da8ffd13f20ccc0668e1d148a28d47258e47089617ec12183b513be26ac37b874b122207cc2f3915104b618dc3258e19165a2f1c4698ab11f661c043ca843d099629dc28883890a19132e6da8b7b0e42132c72d45118486291438c8ce30a1b288c288902f044510f6703843c821f291443c8a6913be26ac087882914e21d2c8e085fb122214342ed825b03e61d52286ca69148a47042868a71122217ec562874b13be26ac21c8f968a1b03542598e4484b714344a8410f8c6e20a45388395148a277c4d58b2d2382193c617884d04b629ec8a881f7021e30c2617ca7113be26ac1d9908d185e29ec8a881f7186317647ae85e691e7223444e88bf110a121c67f405d83f21d641bc805d15160a8c7d990ea80bb228444e88f3112a01741ea4c2f8a6a1efc330924a983303c41ae823918172fd400a40eda46e03b41ab4bf58c1e27125f6c15302ae041a5e9ca0312ea28a25e1cbbd14690aee15d816d00dd13b627687a9224a20c25d7c64314b512e62da84b90a3d2e9e1d4842f085a00525ccc8bf02521882566c7d514b525ae5fa8a768a3329d43e98a788a17321c53a430b943229a472e8aa0821f00dc37b80f3095e12b424e87970dca1db422183b313be26ac41683c707923ee40878aa9178e283c29085e711622b341858a6910f22efc53b85fb12d61d8456289f90c6e011c42685190abe142a087c82d006e1bdc07984af095a1e5c372876d08860ecc4ef89ab078e0f247dc8bc7141e2aa40f9832f0646179c7048b9914d221e42fd896b158a27e431b884d19ae18b43198f8f021e048468b83890176036c6894b998cba4182566c6ab0f2e1b943b6803713be26ac30b83c9178e4a6455488b103e60cbc1858e090bba29dc2fb8acc86171e5c5fa91231f0a1df215bc427070e071c543847b056e0c2c7ff866c971f205c40f82a105922ada54ac76116992a2e3d68aa88b3719d431d859b0d7513e626f875d0e6a238410681e9171e2a543ba85f501fe03e40cc84f91cd60ec45454a95971e1d7439a88e103d22e644d68591152a1d9c65a8695032e39ac1d88c3f14552e3e5c28611171d2e965c2861109be2e3e167875d01de17b42ca90d89717218c432843313592df634985ed239e41525bdc7dd1b3d2d9e0498ca496c7190c50b4b5d85d6468a5abc86510c610cc34c4b37a1de2fb433680149657034c4f64b0789b61472582c6370db1271634a89c493ab10048dd49c1991617b24d6c6a5160d25963248d46920b316c36e48698d32218a41cc75109fd1eee1878fd28e67302c65980f50e6608e447c47678d3e1a6c00a4319863231ca383c3890c4919be2f885ed01de2a4a312c0f1170110962118425002914c634c88688a0314040c9801a8a03484c0c98142894b139c2f643c5978e16bc0fd870687772d5c3f6902c805727541aa40179376261c00b8a270bfe0f140158829145a1d4425681c30bb6019c2ef80cd07460eec00b8a27005620a45168751095a07ec3d6870687772f1c7d992a0874701642ab854f094a38b493b41c3895a1d442ff88210e0a2e740fc81fb03e638244488bc70aae15442f184ff01a60102015ca33078a005c51385ff1376261c415802b0386284465e8367158a20d441883d10f2a0e8c1dd8c210bb6209c44e849f116a22140ef8343068e061407143bb946620ac01581c31422005c51385ff06ce20c43ca83a3106a0f445628cbd174617042e18a29006e28d47d28fd30f5e00dc51a89e7078a005c51385ff1376261c44e8ec1110a28ac0e886890c1e2cdc2f68b8f03910e8e1e28017144e17fc4dd898701a60d942f18da10bba07b424e84a914521c5c70787ba838700ac4158a33078a005c51385ff1376261c56288310f2a070c4f3830301a617742f18da1104a170c24e84a9145230d40f68eb91071070e19d83bb146600ac5d18a2502d3183c298402b905628cc31b92110c8628a40b480d313ce005c8308689209e183c3178b37225217b40c983a70b163cfc935921300561fdc8de41699466190c5148037146a195432692110c6e20ac1e280171376261c3378169142232f4312836720820f448fc889d111a2ae446688c710860cd47d28fd3152215bc83086890c5e070c07f8c8f038e183c03585b90db1070e00b857b0a4207b437b8a270bfe2cdc30789e7172227f40fe876703b2075438b877f005628c20b4c66f1466190c5148037146a195432692110c6e20ac1e28017144e17fc4dd8a9f106628941e8888d118e210c0b489fd172226b20b4c037146a005c51383850ece1404517874703860d541ab8d35041a08b45fb8a3102d2480c1d18d511e7d210e82c81b6838700dc51a83ef03862bd49018a308cdf28cc3218a291056005c51385ff0f2a20bc33785c5062a177c19b8333093a07b41bc88398e2e1eee4fe87678ebe02f2337ca330c8628a4417865524220f1400b8a271376261c337849f0b9e1ec444e88850626209c0ec83368cdf005c51385ff1332177c4f38825209e0ccc1b38a10878b0f14516882920e228ca312ca11197a45a21e2c017144e17fc2568625078a0eea312c0d506ce))) (q (q (ReplayFast.packedGroup 6 0x1cfa350c25513660e1435089db102620dc12a89b301d6026c04e835720de24e606d92be9027106c40946a190521a8441bc83704aa26cc8378362906f0144029807100e601d402783ef084e277c41b8b0b1bed20de21389df084a0fbc12a89b3013e02841188b2d1e82207c6b887d10f2a24e44eb46a180a2014c038807300ea013c8c786a1106e277a39fccfd135d1a8639f89cb04aa26cc43886a10d32402463589bb10730f0c4ed473f8bf603ac04d809d0e7e036c08280f1135d1cfe2fd825513660e1403a807300e2014c0278051170237dc39e8b4d162a277a20cc09b014212b441c43638c0626ba075c73f177a276c075886f13be0d8c20c8837965a2d321b1c363247903ae0758363139609544d9837b06ce26bc4db8c731b8a17dc30289c301e241bc230883681d710640758c5a969b2d347a040eb86c6272c639809d01d637d4308834d138503ae12a89b306c603ac4ef835f1bca09544d980f10bd21d9c4e39099139503ae2138c6b10ca03ac2ca89cd21f131ce03a807300e2014c02780a100a219cc0788df5105217d4308918f098a30cc4e14bbd86ce26dc1bd89af06c6272c1af90510c9a2ef44dd436386c61062599cb330db90d8e1b18c5b86f626ba1b1c36304aa26cc1ba89bf038e2cb47a087d1169a277c43884271d6214c25a6c7d104aa26cc04d80a10fb2274c1188737169a13143b084fd13852cb612a89b30e961d045964a9993ae099c4ef48ff93861d447a8436386c61cfe1ba89be86c70d8c2ff89c286c70d8c20cc367136d0d8e12a89b30c0626bc0238f1684ab0d8c038807300a201d4027805304aa37dc3a487d91e810d8e4ef807100e6014403a804f00a609546fb8749013e02841b189db18b60f0c54c820d042e26ec4eb89b70862207440f835d0fa21e543c6878b209a0a3c2c6873e86c7277c038807300a201d4027805304aa37dc3a4809f014210644df886f103a0d8c3e89035136d1066416837f00e201cc0288075009e014c12a8df70e92027c04e80a11cfa07e440e8cab06c6374422987d3076a1edc20c88ff12812b2633b86f48c03034c3008b9086c701c4039805100ea013c02982551bee027c04d83631591318e1e58dd09027204c4dd4a99813e02843ac8799103d15a61d4828f19f6420c06c813d153200542b48d6484ab09543ac8c5b041a1cc43e88f4098b7027c04d83791e79095639c82551dd1257e07b90be84ab316c39c809f01360de412a820d12be3d0262dc75d13861ce426285ff187f026c05084fc86032c741804c318bf629a20bcc10302f2041a577c30900dd2a6e62f8a768b8f223444e8953117e221441385c7025525ce08a81190c26013228dc3ef20dd0f0e762851b1a2a1ea41e088350aae407c6988813062241c41e188a1117222c44678c3f12e60ccc1bc81fd000e07549004973a0e20f0441a8d15062217440668827025606044b9451b8782052441a8d150aae407c409831119620cdc1af837902b22f8444688a1113a22fc47185d1019a209c4b983ef0a3626ac8b28ce3208e29da28dc4090816146c54d49739e52451c4b9851a8293204c1e0882d062200dc5e18d15106a155c6188aef06660524154888d114222fc47182f11a6230fc0578c5b1d3e04aa62dc07d07ea3d0c7944c3f87820c441ce8ed7059a3d0a618c3c1106a20b41ba82f0985f1a4c43892ad187d2f0e5e18c2f186230fe4388b8712da0052618c3c121c200dc5d78834985f2f0c438802490d33da42148868978700dc1e090b092a70aa485e895292e701f409548df8fb22072409cbbd0c86271c32689cb07820c447fe89af102617444b9481390260c441e086431ffa26bc4e3864d1396237c066897386660d9c82789b691bf0c444138d1500e601c40278973117a237c095851b1dad25ce1888827136625cc02883c1119a254c658844b06ce26fc4db8bc3110a1bbc7b98b2c97871b9c3768b2d939e21fc4e949538df63caa409c64312ea212a244c4891cdd1c3667f85e088e717ec56285db00c23e5a164c06300290a5e1bc8a0e835b0c9425941a38b4619d435d416581fe25ba05ec74b021e29a4554870102ca068c2cc85ab0c9e02f20a9c0db12dd02f6529849d14d2277c4d581f903e6283c25382770bba2b144408473112601140a989f9008e02f20a9c1ad02a5068e327874b102e207c16480550886277c4d586c30d76068c364808311d63ee418041658e961c04257874b0e022aa44ef89ab03e607ec5e385e71c1240f20a9c37b020d02f630885170a3e137c05e400f94fa1c340078a7d12a645cc0878a69052e13ac53e87b10f5e29c44ef816502a629f43d887af13be29a453884eb052e05944fc9071178e242c2fd8bc30bb6184441084730b861aec59685a31026203448184cd0e4229da5e1c9df09d605944fc9071113a241c2fd84430962170c2ee80c50d7a26e40d08dbb0c2238040bd8c59144505962fd80d30bba41c46be41538ce629a42fd829714fa1ec43cc87af0f2a277c4fc9071178e22e448b8bc3177a054c6178c31002a14ec80a91b31f4e0592618c41d23ca14d49314c2f94fa297c2398da10cea33fc2ed8687890e14a20a9c67315b1003e53e895322e6043c53e87b10f5e1e5414b8a6914a616ac3028a7d0886277c61386c30ce605f441a83b302a62f1c446892f118e06cc07d86151786) (ReplayFast.packedGroup 6 0x40b048d58002013c46a49938002013c932424d809e0004126498f8002013c824498b809e000493f4987809e000488f4983809e0004717497f80023eca4bdc001009e388a0a7c04f029d25c6027908a927300044da48ff809e26c22f3c001009e179a424c001109123ee02780011efd1dce027877291bf013c7b748a98002013c6f548a580023a4a450c0011c11227e0278e18913b000474b469d809e000434e489b809e000444d488f8002013c72d488d809e0004736488b8002013c76748898002013c7074887809e00046e648858002013c7604881800225c243ec001009e3a6a425c0011de120f6000804f1b7920e6000888a801b000400647eb800222223cfc00111011dde00088848d5b000455845818002013c54845698002013c4544533809e000445245058002013c44744c98002013c44f40838002013c0414419809e22321b1c04f1141016e027805a8697013c44e431b809e2ae216cc04f178d0ae6000887c84e7000402788fa84ab013c00087ea8477477453b40bd94ee29c437180bc803f007c7148e68803f1e4c2c686a91682024400f823a81471d840514253a076276208cc1bb01de04620a6c04f00020c5c5508c6d080e374c7e98fa50b0236f404180b7016a238c4138cdf07420a743bb40eb8c2217b203dc2d9099101de1cd83a1029a05fa019c5c1180d00c624082b90f3d00be43886930db500b634886950029001626f88e080071d5c5fe400180ee01ec4bf8005135600044cf8031005e00b4383898b0006260a016c001133e01ec4bf8149131e00b44cd838b06fa0952016c5ff005a00cc075407b8eb20de403d898304a609cc4bd831b131620a44d38c612046265c82789928637414c4c383c31052269a139c02d005e180c7794005800a25fc000899f06f208dc18d4005800a265c01b89930c721704000899f185a25ec383825593060d9c18d40058002267c01680330d261dd44c785ff000a1ce43af8ea113350016000899f0d261dd44c7825512f60dec00242558c1e01c43ff8ee6800b17fc002416786f63bca0a4c76109be184433740eb8ea23a82050c541164101ee018807a800302844d58741000200c40178033188a1c9439389a310461f445db886513060fbc1a5407b805e2f9a03bc97b0c060dec002c02d005e3bca001c3fd1f2100063a080a1135600dc4c98031006600044c58cc9133620a481189a68003013c05089ab006e264c43789a710e2265c31e807b000a000c03b8001029233a45468d251a9246643d78ed1111a20845cc40a1806200cc3a09234813f10d41d48289075604bc037809d1aaa219c41e843519f604e40978aa710ce21b40c980910126027c2b685050b79027e24a8da6813b0a441448139025e14cc037409b88da01d61388273045641da039c795027d01c64d6910c80a7013c780804480a3013c0168aba809f0144029807100e601d4027809b231e1d2c028805300e201cc03a804f0136463c04f80a111be207c3e887950f2e1ea44eb89db06c6274c04e89df109626fc0758167136e106410689df188626ec1ed87d10f16148412a86ad10a20eac0908569138e170431146ad81d6059c4db8419041a44c212ac419041a059c4db80eb0e7d027620c8255136608bc1068167136e03ac04f809d0d5a0fbc2298b35137e10844dd46ad883243cc435436380a2014c038807300ea013c04d918f11be1f4420c81670e3220e204dc41902ce01d4039807100a6013c0288363013637dc3a086ad13ae3d043e88839817e1e32356c07100e6014403a804f00a6026c6fb8741110e106204dc419041a059c4db80eb04aa26cc117822b061e026c4e1834701b620e42fb860513961ab42f748398136270c3ab825513663d043e8875f1a1630fa04dc0eb013602745d2883886c7027c050879506c6274c47f87571386206c3e882ce91ff1e5404f80a1103d0d8e3ca809f01420d8a41bc74115a51cfe1f79130883320dc39f89c304aa26cc04d80a10bfe10644e790d7098a1d5c27e483780e201cc0288075009e014c6fb873f13861d1c07588ff1396027c04e8f41106e1f443e989df13ae1a4c617886b192226fa47fc73f1386181447f89cf01420274361864d1052276a47fc8ff0e7f1cfc4e9825515f626ca46fc74b1e81204e06d89468e7f1cfc409484b82ce26dc07583fd24a1204e4df80eb1096204c63189da90271d040b389b7013e028440983f107fa26ec4ef886d103a1f445ab484b8e8226fc0b389b7013e028440983ef07fa277c40e87d111be21aa39fc09f013a028439f89bb0e8220743e887d913be212c210886510d621bc438867313b6272c31e86be907326bc3018cfc8e7f20e404f807500e601c4029804f0142014439f8829231e1cf440e87d10fb2277c431886911bf19cc8f8473f90de277c04f80a10e7d20de04f80a10e8e237a409c0eb24a11cfe3ec874110391a86045806e86c71d0440f416781d6027c04e86a1137e0d8c22983ef02ce09544d9809b013a0d541ae83891271059e038807300a201d4027805304aa26cc1188df7041a1a844df80eb06c6318c4ed81670e822d3455a8a9886c70d8c0b386a1137e03ac12a89b301e22fd47938691002a3fc41f7925082cf1a8412a89b313961cfc2fb86090c0a26bc4e1838902cd1cfe35089bf01d609544d9809f0136027422983ef20de)) (q (ReplayFast.packedGroup 6 0x41c464f821d042216045598ac510f908463a08a5f04220c3c7e990710fda2cec13289a71039327e52f830f1fa60c348388be7127a1d04114493d8a66160426482d9156622dc4188ac50aaa32840714211861e3f4c186907107861d2454c8217193e08a42c088db156609fc562821110f913b652f830f1fa60c3451c8a5920e213b450187491532085c114853304ca0b62276ca5f105a0c3c2fd860313da29540e385ff148e17dc52c907104860e2c49e8d5b01b603145f3826509da407c19a821d0b9d344e3ba8a469273129c37e8939104d340601b8a2919e710847b44ced8eba137c07b80f5096a496424d4ce7879a39844e14ce1851e005266bc0832209332e84b869899270a9418d4ba18c7a309a5c8c84b0d812e060048b2c96c7087c1fc83429567195418d43cf87f604ec22742f3879e195c32a882d105e1ec455982f30636449446989010e8225641988f7d062636d4110872285e72acc32b86550f620d2c466831b11261ea452b83cf14062e044ac8b63150a4394179805f0672131452380410bb213ea5c0c757148e43945978a169567195c32a87b1069623343d483cf12a607f418989cfa04226ce2e888269203203c44b89c685e717541798332912f11340bd84548e4b195c32a882712a620ca2e7c8970695075e30180d30bbe0dec2ee86570caa04d480f831b1186075c61a836500be0ce4392882316c628e4417849f094e12142438a4714ae173c0298fe08b9f20b42a087590b9e44943bfc75d0d45173e41685410e422ffc3ec8baf10ee24020ebc60301a6177432b8655203e0d2c46685df093a20b42a081ed03ae002c24f84a7090a122424581fd148e295c191830f079e1d64698883316c628e45d7879510ee1c5c52f875d192644920ebc0d30c06177432b865506f6407c1a58907119a0c6c46182d90b9e0ccc7af81d70d59173e30180d306f6177432b8655026a177c1e58323104e2c440ec85cf09611c961bd80d3186a125c19c83130d5a0f4416c45cf83fa2e44277ce851e710bc64d9883282f3034c1bd8825066a07b443083d1019e17142e188211566295c2ff875704ca0bc44dd831b069612742e78a030eee20c40e987950e2e1d7c52c87250e4613bc0bc89c685e30dec06985ff0bbe178c41088250b86171443086550cae24a419a882f07a226ec1a5877703aa1d5c32a865700b6248418d88e714060b6441682f10a820f0c51489cf0b42149c3bf8baf185e297c18088190fb21f848928533012e0c3450b4ab38bfe12b42ef8ab30cae070a1e7c3cf19951dc6349904c879f0dfc17f83cf0eb21dc4326882d0a8218dc5c08ef51f06304c16c831b0b3220bc461892508aa06840bd81b519ae214c48086431742168452386930c1a1b625d0cba10a65335e49288490aea2e8616883830b590f3e1e7921e97030fbc3ac87711742100448087d1105a2e042a047718f5e1dc25d0c2d507de335c2998ba105b1335e41685410fb61f7c3eb912512022ebc3498d0899970dfc17f9010805f183c0e3802e85a71ec4169883287070e0c720436f93da28a41b78407062e40744e54cc790462c42662c7fb135932ee1878f6091d7020c4754cb9871635a2575c73d20d60924575429f8ca20a7a65ac2ab1eaa14ca657c0d313e9246e3bb891a99030bf46404cad815a0d12652c01d03912cb659684b0927724ec4d64ca381a627aa094c0af029604a264dc8bb0b01175e76585d706e1326609c83aa99230be42c04c8b836a13244634c878b5a016c4934c79963637d263ac2e11cd131ce753847a98cb1adc22a4c6391b6160262dc1630a0120e606680d513ad1e1e41c8786987f30cc4068b9c980f27b4514837b1771130e1c584c297fb0f0c5154bf598be298a5e6c3c3002d062e3718c1c823b062c0c9811c978f136c00a4bbd809a3c5a5ccc7df0b012e3e44a856897031a4c4354b7b8ad22bfc1104b6f95822f325a6c9c500292cd64878568965b016c4844b21922e0b6249fc363127e1eda58ac79714792b4e3e8891281870d4406140a7886e029a55dc5331bd92ae60d4899a853b0e8414e839c956f375450342c58e820b143ec86c910a50b165d98741058a2c2c0c485810fb22ffc8e588331062056c14e854906350b163ec8819058a2fda558c7d9163a2062551c5ed09ce415254dc7d11226143a457c095070a10944574a9983ea0f444ac4a91953629c24efc367143d276e3ee90948ff33fdc7ca87fb0ff232ba4eccacb0571275e35682d88b8f14cc16c404f85de424c23c40018002013c2e34953809e254a239c001009e11ca4e9c04f1b75096e027800104b523ce000804f11e50176027800100b9070e000804f03850e8e000804f0745273e0278b8e878b013c1e249cb8002013c80049c78002013c5bd49a18002013c4d049c38002013c5b7491f8002013c48f43b9809e0ee2158c001009e0ac22d7c04f0b5d26fe000804f1f41069e00081a69377013c0008eb886e3000402783708acf000402785669293013c0008948936f013c0008eb4936b00040278f969367013c55140a5809e02924d8c00125a108fe0278001047d26be027800118c917f602785fc9357000402790f0899f000426749a7809e2ada4d1c04f21d5267e02780012081266e000804f1a010c7e000831e84ef013c0008276913300040278898932f013c94c4161809e) (ReplayFast.packedGroup 6 0xc6c29988e710923e4c84e830089b31dec3be86f10a9215e4240cb210a4d0dbe0bf8a5f10e22192156cb2b0c063af408041bf888616641b78a5d0902297c80f81bf14b62b343cc8d31173e206c84e83d306022acc47341bf86de297424083c3145206fc15686cb02fe19ac41983b30a7e13643ab869714dd14fe2c1853f01261dd42dc45838aca253226cc59906de29742408a5f02fe0f0c51482ad0cd6207c17788170fc21f7c41983d3076620c4593901f00d6136404a85b30b06161452389a5222240fc4f686d382f2075a26cc4d91a42005226cc17515661602156ca5f087a16642218a590fb21d0440b87950f32296c3c5878d0b0615641448f1b212601bc00a812f0422434450b41bf86de120452f8a5d0b32136452c81bf14b62b343cc8bb3102e19cc3ab8d12837f136452c836f14ba0f0c514817f0cd620cc1d982ad038a06fc29f85b10aca0b2229fc06f132a0a242c1853f02860eb2156c36f14ba120441983b309b2296452f859902fe11f417782ad103e1d5c34bc2cf148d19ae3ca80630f161e342c18559051200548498ad100dd13662408a5f06de29741e18a290b3205fc3ec8741102e20743ca879905de296c3c5878d0ab20a248498d2b00dd12061b78a5d08cf21c45e18b5714510dbe43988690902285c1b3817f0d56297c34b846709b20f6c1b744d990e61664398847d038a1b4c037884d0f821f1452d8acd082e295a233c59910e6119c41482ac88cf1664240866b060e2b0423384d88d2f1664240866b142e21cc0bf81c7071611e423d85650ab20f6c514878b1c3e296a335c87302fe2f4c1ed8829055a469a240c8730b3205fc2408a03166e297c5e983db10521cc452b82ad200611f452d81c51aa601ba240c48110e605fc1c284790b6a012c335853109b2297a335c38508f201b4183822d10522614134447990e62b043d28479038a2bba26cc8730b3205fc2d885b50aca156400a8a47037e1d5c3c5847f159a36ba240c87302fe0e1c0e38a8708f61e9434b83db0b62297c5148065060e302a0bfc17f06be10f41b3837906f6297450b8a0313da21cc2118425038e0b7414285990b6616c45238ac116de1d5c24087951c710b764398667158619941f0866a850b071c26c86dc82ff0b740bf8a5f14ba0fbc35583c31452215420d87e1142e0c3c7d289ca82ff05fc16e8a5f07de0a14230cb0b14b221cc22c8d7110ae296c339845b1586259c4ca8a2917a63c1c39b89bd0462285a22dc873109a1b740e28aa688b301ac332884d154e35c452d428590e60fbc560845b0cca2cca0bfc2dd14be0a141f78459084a285c187841d145211841d9833319be3e947968b3118b2052c64d817e88c321cc23087318cca15944264461961616e42308a58883b10744bc4461861e0d0c10687310a0e1cda22cc8730b66160c2c285b1148e2b046b88a5b1052295c4ca878b095a01bc3ca8c5f038a29645da848085bb21c42fc428588c621a452f84591052297c14284590b320b7417783ef14ba2c2c52c88d51226285c2308757148e16cc4b6801488c30c3c80f8d3d103e2f6c5988fa50f5e171a22cc2850b32116423182ad94ae0bbc537881f103a1e543d48acd14ba21343c682ad15850a1623082dd08c60bbc1f7893d14ae29bc4d48a5d0f520a1440c881f083610842bb8a1714be312480f830d061e34f47e9854f0b8d26a64d4886914bd26a66b88a5b16a60c245618b32927b384c49e8421073d24f623082dd08c60fbc52f88d5127a25b620f839e927b2c2c52c8913142e00542b7830f17b6215c33986df0bee407c8388c591f4a24f246ac85516a62b3245ece6714bd21f635a8a5e8ed31b2412646fb8d56272a0dbc13b036d1ad6438876912da21a43fe80148b3b285c1b7ca2906de0c5c7e9455b8b6a2f7226cc6730d32297c429885707de1f644418a58887b0dec4f68367142e0dd451c835f20a20e7a1fac02d1e4d0e7e1e18a2885cf0fec2c042c38d3221ea0bbcd870ad102be4da8700813321b41338b570ab6219c3ff86988003110c1ca83c314ba02bc1f78bf914be3e5418883b5072a110c0578bf914be0fc450b82c307e60fd41f783750666112c52a800108920bfc17e8099140619cc43587d102ee0b9c2d5884b148e181c60342e785ce205a0bbca550c0a05da173c6c307da05644a989b28003295418883b5072a110c0578bf914be0fc450b82c307de0dd422a80010ce61ad435886b710d61f447f642c38eb2327c501409988920bfc17e82c3140500060008a55015e0fc450b839508862fe452f83f307ea112c1ba8311076a0ccc22a81510132280c2df884b103a0b9c11b8a5885cf1f6c46a409988aa06c44f681510dee090c4d48a5901320aa414d8819073e21f44e340999096207440f89011176232c173400194aa02bc1f88a1707e60fd41ba8311076a0ccc225844314ae02647a981f303f60b0c0a884491096207c2d787ab0df622c4413879723f602cc00042c394aa110c1a682c302ef05dc52342c39df62e420bbca550c12181c4f640af876a0dd422783110666054476c844d09ba112c1cd8c1f03aa05dc05782c309b204ac45e88bf119a106426481fd0b3a10f2650c81d10320aa42a8831a993f1d045378a5913523ff44f6487d815e3b223f6d05313d913b637787768423296418784ed196e297c1878fd3061a)))) (q (q (ReplayFast.packedGroup 6 0xa3c4d6428585aa0a1200dc1630035028649d80a084231ed40fc82d9092e25fc3a641d78a822e8a050c1d71452028463581cf800228e2050c06d14ba075c5148a550142109c68480ed9782296a050c06d14ba028451c407180920052036c06d147203b40008a290422073c03881d7a09a10c411b90dd178901c60368a39000228a410880ed039e48b416389ed0c1e01c20e7c06d14720004514821101da075c50b82c713da183c1798a5d21ce296c1a2886b039e319a1a2c1d7142e01b451c837501da00045148211058e27b430782f314ba37fc0668b2f07960c3c52c83ef1bde27644e7883485e71fe47ca8ff70e160fbc56f917b17a90b1e50b830f00da28e40008a29042203b44948a5d0ff221b452d88291b5a295c3068c5283af08440368a39000228a40768431013229741e58f2713da2cac43081d684230b1c1088a58858f0bcc076877484230bcc3068a5f058e03b43ec8c8301da084450b82f314be2ce479389ed0c06208c1a28b0a85e70bcc0368a39148e152429742f380da28e41ba8ba305e62a7a2a4c5ff06ea01541e48e4501aa0ce44128313062a177c2ee84ad093e0554356845511920bfc0fe453f8fb2208c18983151002159c390452f94ba1aac0368a39058e291c70d846786ea244426c434580da28e41ba80db01e227b45958f8b1ff9084652f806d14720dd419d899f061e0ff4722834501b6119c1088a5888cf2974076877508ce291a26cc5ff095a070c03385df191203341d1899688cf03b441485ef14ae183c25681c300ce27b2230d05908a50b1e07682c688b31c0c5ce8249190d0dbe4b38ac285bf083422842ada53e177a122c81317a908463888b0a8267316c1d840ed8422285c0368a390d26297c016813301da19cc0008a291776296c42987e314b246e411c851284231a4c52f806d170628e2099c693117903b6682869314bd039e1e58d9b061e0912036c0ed14be01b468280e681db1a4c073c0ed14b2039c52f806d0fa2110c1088a57026609646178a5a84b310fc3a090030f2e2f943bc88190a8e03a42b08e648423039c52f882914ba0f0c68040ed90fa039e03682ad14ba0dbc3cc8a5b073e11843d887af01ce084452c87f70c1e03b2108c06d0fa2110c3a08b0b10a620d40c483d306360b644739053142e10344248533103a08a410b830081db1fd423240e784b20ab452e836f08c2071c036879914b61f443d48a57073e11641ca87b1109e195c42a8853031203b4073909308ee0b7c32a85890b722e9440440e780d6039a076c06d0fa20ab44298a5d10aa0dbc3d887af0cae0c6c4178461087a213c221838b070e280c50b8759061e103410883331092237c2ea85d909ee344a073c7af0f62195c16c882f00da10f43cc8a5b0fa20e7c22c885510a6062407683330ba210f419980cd018a0cc40e3806d104e1c940f786ad0486120c376897314b2140485f924101cd03b603687d110aa1ec43d7831b11ee1e6452d839f072a213c221830f142e104416086550b121564076923a82f327b459586030bba170c0bc85e320e22cb2230c7a90f5e1ec44f68b2b0c06075c36990710b86218402d882f121212c42f1445987de107458587f514b10b1e3ab8741148e1dd452c42ad84b221cc16381c713da0ab442683b307b6465c51442ad858e071c4f6837b03421b4415642c790e6096403682c714062f4c1ed8829109a295c561900314b6354c8d9858f08390b1e439806d0fa20b1c56183e10612327423e42c790e6096403687d10d5621345b786dd07b616642da8a470eae15e440e885505de343a12cc79506de297403687d1088609640e28aa70f86296c52b8a6f20062ecc6b887a310321b240c482c7082f23ac18042598f2a0dbc52e887300da1f4412c86dd0b32205c4148a6e84b321cc3338ac3154e096452d83ef1ae10dbe03687d108861aac418901f10660f4c29f42dd87760932142c2cd09b106fe1198a5c82ff0ea467d852f0f1501b60df846714ba21cc0368a5b02fe0e541ed882910d2295c52f86e50f2e2b341428aa917ca214c0f981fb08c2255c57182cd123d05fe0bf828588ce297443981bf06ce0de41bd8a17140627b40e382dd1d620a120bfc06d14b6119c52e817f140620a48018a5682ff119c52e817f06de3e5452f436f86de1aac2bc436f94520c440368a5b08ce2974439817f08f215141b78acd0b06295c2a4841710a60ecc1de83bf0aea221c22c458388ce384a2a4ca5b14ae1b943cb8be508af0ccc13b8aa880db119c52e887302fe1aac4348a5f0a9228a45e983110af211e4035806d0cca1efc7ef884d04ea115c1d98b971b02285a2bcc35f070a0e2c2ce454988ce29740df817f07b62eec4b38ac3005a116a233c46714be41c480f8549037e05fc1e18a29164e15e43ca878b0f1a0a3c2c18655106a0ecc297c3ab013b0a3c144809d002a14bc74186a08cab1ebc16c892f11a20c6c3558637105e1954040868305f1195622185810ade2cc400a841115ae491c30789ec8b070a3c1448175061a005450b852f1d061a846c7457988861aac41988310a7e1f643ef87e114b219541d982d90a660c3450b80970752280c03d903f13da2cac0eb8e9d114114fe42988550caa0c6c29f892501022c7449a45498886296c3cc836f159a407c6988b9f1ae22ecc1e984d9059a195429fc18905b2) (q (ReplayFast.packedGroup 6 0x319c0768823061e1c8c16f8a1681db007c51c800114522974846854506ea0cc41548e4505b224fc37181f301d9084652e8a5b032221ac52e8a5b003e28e40008a2907be26b41478fde8323007c51c87950321075e18782c7142d024e00f8a390f2a296c52e800114520ecc0498178837f0ecc00f8a3903230004514817999f60eac1d4809f013a319c3c54093803e28e41e483c706ea29740008a2907de10c450b830f1b362f545b1821d0126155c16c893f0dc603b64508826812710cc21a89c90ade10c450b806d14aa007c51c8093063616040c381a91796205435f40938f56386a03cc3150eed00a6416806d003e075c51c401f80da295400f8a5d01da00a452c8079003e29741e18a2902be007c52e806d14aa3c440148a5900da024c52a8a5f0cfa007c52e901f1fd235241e18a29063616045ed8a17012e414c50189ed0eb2373c10886af02f1024e00f806d0cae295452f80930a820f32049c06d003e297432b8a5f05f2407c52a8d490126212c18d86510d75057e2108d08812701b452a8a5f1fd2324203cc07902be01b400f809300f205d43398a5d0052296452a8d49203e214c17c8fe90fa21604167831b148e1944613409380f2024c0afc6a714bd024e52b867310a61f7c0494079803e297403c8232812700a452c806d003e297452a885710a60b541e187b50f663524514831b0b02350450b809720a6280c10889ec80f301b403c86a90b2a00a452c856f012a007c52f867314ba10f452a908f09821644523820d0e721d7c1a68c2710ae214c501815502f6194416a82d30b8d01e60148a590ce601b400f8a5d14aa26b43ff8079059e2eb45234079837e007e0148a5900da0df4333801f012a360a00fc82914ae00a452c837d0cce297c036807914062f4c1ed900314b6024c35484e70b2a16342608b530f16007c553841b1312057c41d847c812700a452c807906fa199c52f8bd307b6355203cc02914b20df43338a5f00f21a5c3e88acd0caa285c187836718da28a41ed808d19f60974049819104be087a12ec02914b201b452a86a91ada028c54984c1148e2ed412e8d1106991a5e0148a5906fa199c52f807910a5097e27287371966097c8fb46679cea26b21cfc84b13a61b021bec02914b2159c52f865700f21a841be8a1718da28a41cf8a5b10a60c343f4866686fb01b40148a590ace01e452f837d1cd628a4829898919de106c80583db00f62ecc23e8a5b19f6027441d896f12be1e2a1bec02914b20e14872837d148e1a5c52b40798ce601e4350c02914b20d9c1bc837b142e280c4f6823101e243e486085f48d2f00a452c806d14aa195434b8a5a80ef1b3403b4697959a357203cc02914b219cc32b806d0ace295452f867b0cfa01e452d86678cce386a335c0cd11460a9c1994667805229640368a550dca199c3358a03142e0c3c7e988270b0222940f98027181a2cac0a48a468cd700a452c806d14aa1b943338a03012e43945148a471c8e070c6df46678dca07e43a987550e0a228c21c87a300c226d22b3c86f1cea2d1c21540798ce600a452c806d0cd6297c3338567142e28a432a80788cd721bc61c466780522964339806d14aa297c1cf8a2900f22a8462189bd0fa2083426284df2202291c63b8a568caf01b42fd8a548cab08c481d84251105159e0148a5900da2954339839f142e025c2b39053140627b41bc882912de2cac52b80db0202325c60b86b103590e7e1ed802914b20c3c1b3808d073e139c272821e873f0d9c2fa80db17ce083439b8cf904a5087e67d83ab075204e414789c8811b0fbc20e8b77207500a60368a55073e297404685fb00520fbc210841b083a297c50b856f061e0d9c1a1821d043e2ca433e897100c2223c83c8e1a8bab296c37585d480530e7c52e806d14aa02341ca871908861d040148a5b0dd61f4c591865514be2ecc4c8838d0cfa0b444e1830f12e2209a32ac86f10ca40244d682e5201900a61cf8a5d0052297c61b8a5f1c3619cc3ec806d14aa1d042fd825b12fa291c26285ed0bea184406d89ed16560dec08086b10d6e12cc7df88168bab297c0368a550cf6296c3f188550a961e046008b2305a2123429388dd0ee5158639187270dda1332046c5d514ae0234256806d14aa1814371873d14522bb40fd81f30ac2224444988a1113e176a2b0c73d0dc62bb40fc84ad0ac201041bd80670bb32ee40e145618e7a1b8c57681f303f62e74256860509fe13ec2a884c7131620e432781c30bbd096e25686050dc61cf42d58c0d18be07e40fd81f304b613fc158889f221102360368a55011a296c2ea8a570dc628a41cf8a5d0052297c2b08dbe805321bc1798b8715fa00a22b0cc370fde34fc1c6856112f902363b685d514520c4438c8d7b00da29543b685d514ae1cf42e185c5011a1f4c28681f312363fea2eac39f1c25174626489328ac32cd48ae439f8ac20e7a2cec2d113851626328858391021b0a2bcc2f919cd159e0368a550c121fb22b0c26500da29543a08515105a15042b085fb0b06280c5d8907105b20c6c2b385791d5e228228ac3d10f6214522c1c06d14aa20b42a085610bf641c43a08bb104ca407c624831b05b205e41c585670af222848288d03142d15e641385dd0dde1bb441c45678fb622622b0c1ad106914be06e897a868b10345a142f390de2eda163cf7b209a) (ReplayFast.packedGroup 6 0x2a0c11680f10bea43cc3b391c1162e000219fc63500010b8e793802d045a0b0a170c37514850b0e078838906b109d63a08722847b03c47f841e783922af20c1d01b05f214ca05cc61d0c42060c05c41978dc614b20cac46f0c0e216a075c4db01d5058e4d68f4510d505063f588b6826733a451540b7935a217c6904037806e30e40ce869901120b8c38a924309322d02024c82b0037006c7bd843102660d7468682e1052a079c6a780b70092464459f81628093006c218813306ba3dec17080491ed60052024c01b00922d2a00dc43102660d7400d81e905c20e947c3401b88620ec4099835d003643d41188b3f09d20b0c6ac8014803704cc21883b106ba00dc024801b028202547b5823c809313a40248ace828310c41ab835d139a419482684690ae104ce2188037028204cc1d44141806e10c40a0819505ca412c1708197075633342b8904c832f00dc2188141032a0b948268095016e0004909850100d6150c0cb85eb01e2126c607846f093a3bf20cbc141006e10c40ca82e50ee106567c3829500d214020a0c431006e06541458140832b449c00d414182821a642c380b702c700dc0b18baf236d058e01b80010c862e7a0a0c0b701e200dc6078b9f189902de2188037032e02dc826814100360a2c4d64141886205041ae820d14f2058c87a8239141a29d43a48ab482c702dc826869914ce065c21881410ce6412c01b833f211e1c245284141816e413401b80010d2603c45338e0b13ed02de0cb8431016e05040b18ba91f0d058e01b850100d2058c6688f7a82831f44218835d041a27343fe8b2514e902de0cb8431006e006c0f480b706b9006e1d4801b076102de0cb90ab14ea1f4453c827505ca00542ca8141016e00dc21881951a52000407889f7072621c47058a66816f1d0401b8431032a34a437580db03a200041c4838513ee290c2e086030f022a3c5ef8af7062a02da0cbc0f708620d741b0904d0e5a065c5f4436180921c2a19fc35d047a2cfc43d42c390ca0b0c435432392560b0c68442df8cee0b4e31c8c26855f31cc23f427f8cce159a13dc8630cda26b2130c0370001097e88d8a3c84bb06bc55c42339ff2114c59882ab1915079e0f382ae843f0984220421198c609ea0f1c9ff258a29020ebc6391475073e63a90ff075906560f481331a19044e0d48401089d03b64cd836108aa43ec1e385c6816f149429189d6815f49743c8878d032a163c5d3406d86ea3f52014c8b1122e09ec732877c803f07e47dc8c970662055c2d74001800200a452e4001803e28e41ba80af000201b452a901b01da29641c686c50b02236c70d86e302261db405b81cf062607cc0f1907904fd073e000801f147202dc0368a55203603b452c86c51c361b8c664873d071a160432b88a5104e0c543cf8485055902de0768a59000230dc0768a591c361cf400f8a3906ea10e40368a55000203b452c8e1b0e7a1b8c00f8a3920361b141c6856915fe16042998375039e075c085885505b21c7c44d83e70442485c1878bd5067e02dc41e41d7841a007c51c806d14aa00040768a590d8a0e3480d83ef0e220ff45bd835d06aa090c81c41cf8e7a1b8c1ba907915d607ec18a88510e0a1e7c2428b50822703b452c8e1b0e7a01b452a801f1472000480d86c5071a160446d80af109e296c63787a317ee3e142ea40ed803e0004076871107de28e41ba811313da03c4837835d140608344148a5703f21d3a089c001003e28e407683fd07fe195c0368a55203606c459e85810ad222d48488113158a03920dfc3c917be41b40724113a122227c07283c720d903b600080af1452215c33980ed142e030c4f6801f147201b40c88a54818703c46fa85f509ca43246f2835d19b2044c061813917c5064607d815382a64242076c00100da007c51c88570ce62f5406d896f0002007c51c837500da295418784dd0f762154598810b203603ec41e8007111d02ce1f69290816302c465640af803e073a050cb31062e0534003883c813f1b9c26940938eb2095a004c8211f89000652f800114b200240508a170dee29bc00f8a3900da295418783751c8a244404f8439012622842d7409f86ea39143a589110872024c41085c5015d024e21c85fb104e36dc23986e7162220e42ef400980523852000c02914ba000400487971c3500260368a5500120c540494009803e28e40368a5506ea1d0457b87d3106e024c2d485a3001202cc1998bff151e0f2424040938dd61d043e988370b52168c5ff877b188a2ad4246852703b6246a000c02914ba007c51c806d14aa0004514837514be024c3a089db013e0fbc218810b142e0c3c5ea8d9b09ba06443a080b701c2209c425871b102d027e52f801f147200a452e8a5b0e82024c076809f079206fc3dc8a570dc61c0c191882702f317140b0409f813e007c51c80011452075c00f8a3906ea1d041998179019a06460b08e1a82f3007c51c80011452051c5538178813f007c51c80011452027c63340ed80da297c00f8a3914aa0004514802914ba296c3a0809306ea276c846854501da1f446338817103205d42d1899b0216335c1878e4481db297c41f8864812700a452f801f147201b452a800114520dd43a0809301da0fbc21984350862042c226844f20d6272450b82f7101e06a42b78d03111d03b6049874114b629740c882110fa2))) (q (q (ReplayFast.packedGroup 6 0x15f433e85e4840b478c00e8a19011245946d48047150608140d081bb038205243088a1d0e821f6405491b50dc60aec24e8721098a09c428b42bba3c636a40a48a1d003a286454182050376070404491650fb202a48da86e30e8217ec347870518be193c19681f30c2e16ba138d1e30c2216642fd8b5b0bd902a63a091e30c2236a40238a8306be1d8c1f38f5b0152131400a830716da09c2102c20523c636a40238a8306be1844120cbd11ae5089e6128ca4840b478c6d48205029202248f1801d143236a48b291b5008e0d7c50e91a50f1e25f429d84c50c22047c68b800107d22efc28b4205a3c62a0c6d4808922ca011c1af8763097a081450e84d50e821f64177881d0b3218446b9851d01de2f1a10fc4b50f1508663a08faa840b478c0a48da883670f0c5084089a3c6007450c85fb23c6007450c82610366288431e8a83011207046d484eb189246d4102806f0a8a170431e8c490a2a41c42ed805b170224241e184b10bba002c47941b3a3c602240d0801d143220a48da876f04c22a0c2fd86390d7a19cc34785671439022600e8a1904c202240628032811336a41af9080803b36a40238a8306be071c3098219023e00742da84790112288c438859108f60c240b6909307d5022610c85b3003a36a40238a830c262e240e3835f109e06cc0a480ef143a00541838088836736a4541835f003a08642da84790b66011c3098b89221608bc11391a50366072210cd1e3003a36a40238a830c262e240e3835f043e459410c8241060e08bc113847f143a072443990170367135c0d94241805a184c02381c7023e2d3c0b78149184a090210cc21904d3052450e421fa3c62a0c21486991bc108663098047038e047c04483090332405c3b184b90a3a09bc28f806f0402125406b419990e62b0c370408984e211fc3b18873202d0076309835f1b52011c54181c7023e2e240cc8149143a141c10c8af30a3a145c00e91650ec61a44016901701120c1c4399119043d08666d48a8306be16d42d9801504320c1c8b28089043f09c413487630576405c439821e803b184c0238b4f0a3a145c0b78763003a2e4a283cda9008e184c1af8a83038e2e240cc8149143a135c26d85eb039200540448219060e43b48b282710402141c80b88730dbd1a3e37191e30c2236a402384eb06be17ec21f8ac50d1e1a5c36185990aea16a434d80d5065a26fc02d8705101a245425384cd16a11a6e2ee85e30b82127413085171c1a459234bc5fb23c60d7c0d0817d023e03142ee85c30b8209848b28e610bca25f2347c5fb0d7a068408f80c50bba170461b87ce8d1704dc00046898f3229d21bcc37917c11a1e1e18a308cdb28840248a328cd310741d5466789d208b2331c637180a13a232fd2370cbd19862fa835d047200b232fd17506ad197606c853c89e31304278806e8cb704f4291853c86fb1bc41be41398272067a32bc40d0a65126624c89808ca719cc29e437d8de620e213dc86f18d6109c13d837d21f118d6118880684230b3410846338a4208b2318c67312dd18be06180f1237206ba316c13d07550dce06983731c8a30d401382d90c531bfc30bc8a10bbd06be292848d002906a60d781a90b8d10de58a8a4082c721b430b407182c601c45a480a682c701c442e8437014e139c0b1407192763dac4358e8f00e1058e0b187368c4b496c19146179996219a01bc7f310da43bc01b892a8c0f036c077834721562de212ec6050b5609745fd454d8a9a06a435c86b70b02187446e86868bcb133448689150f3e086c28245d5904e170413045a38dd61f94581459f8c861704786425d84ba1b0a214cda910e210a4183859186be3ef48f1458f86f60c0c1e189f68b1b15d44aa824c8b0f20642a8881c8ae301545418dab06f60b8c4f4453f8e8614fa05cc82501710b163cc82c487db49f41f64099886202622a1c0692385050e30b8142828b185c0a245418c2e19a2000c633000114f6317800081b3036400045378a6e000229dc663000114d63148000826304c40004137826e000209ec13d0001149e33080008a4b1a7c00045238d1e0002281c68b00011406344800089e3197c00044e98cba0002260c65b000112d629d8000891b1a6c00044858a7a0002240c53500010e8e2a983a280ff190c03f446989e23f9a220c9af0665026e234809a887b0e548ef406b80d61d12219c37512210e0e3ad838288471d6c7a3419d833a2d9a15bc871056d0fb64898cc087cf1d8c28143ad884634b2075c6a501d50e263b08b0e86fb0ba461d42058ec608121b0c639197d0d663068e20813b0a4404e42c390da2cda0d9c4b51eb501566d58a8306be0dd41bd89e900aa189451f4115984e0d343298651203e0be482c888480ab0dd451d8359146e18143a3871906f627a46d58243150616ac07881150ce617d426281f118ee311427b84fd095201044488893112a246446282c30d8605f40d989a100aa41c43db42c38c6e075c116c62d00010456541837506f627a41ac8a3701e228ec2d586050e8e1c646d5835f069a309c0d08637045a13140f884fd007a308c08a85e51a2e075c3188000845b0dd41ac8a37147618143a3834d1b56090c1bd8c2702aa0d840bd89e9150608b416143618b5606cc46188c5112a01042cf84ff11024ac43ee8c9286b30dd41bd89e91b56181c541422d9b56) (ReplayFast.packedGroup 6 0x15b2209c28f0ff61e321f5c60f00c60bba184c60f05dd08063af878b0af61c5c100925b061109ae5ed885310922152115c201045609aa1ebc20104564a4a184c60f005a022493742bf86120f5c14482be87d3071c134841d07d20f5c4c643e9838e13c41f384812126000403743e7a3ca0054291822c84d312d42a1826887c7020434143e180c60e9c3fa841d002a06ec077813d033d0e9e0318e710f1612d42428481083a00548498c9886cf1f845cc433797b635045cc8852865b2f6c6a088530fbe220200ec3670039087e3fa821e865740cc41885010c6e17b411686d909ce2fba190c3210f150ca64399275109a0c245614321890201ba177c02d08c9047e43984e9109902ee05d811e857710342078884844f1a4425241c1838e183c06b816d8f8205b2008c873154e004465c8b95060e00b206bc1c701ae1f1a0ccc1c10a76000206bc87305761f2c2b28198800304dc573817301ae1214000416d958621cc0cc806b0aca01ba08fc611008e2a94176811f002a089c0b684bc85db03bc55242bd8ffe49f215dc309057a49d2137c4b5045902ee02387630b66184c6ad8da51a6502563ab883304ca20645ed82a3134d01d63af84e70cdd007603a8a8308860dec00e8fd1012a02ec50c826f22ca0a4c4148a2085272d542d5860502fe352480f88550cfa1f842c4888484df00747e880bb143216ac302837b1506110c130826f144218f45d08d49203e33a436186790f5e274a137c82900e902ee8f18a83038e00747e8875700ea0d7c1378a23085220a4510869910e20f0c508842108f611fc29882ef01761f4494d426f812a01d48f18da910aa215c3e887d90ce609bc50e428580de04dc29e426f8ebe183c6599101045649ba04ac075105200747e8875706f636a41218a830886288404a8a190b560f0c6a4901f02fe062408e8a230826098447b8ce90f5e0c6a0bfc605174204543e7409594420fbc8f18a83088636a41af81c7012a0f0c508817f08f6263423b8871060e45945d9885305f2277c3e887df138605d400a859f04d313c4117c4b50303140c116417f94422a0c1d9909310661e548d08e9f04c2120461e9164812b06248f18a83038e28841f7844306be0f0c80f8a11012a288c209826110e223dc4b2847b0636151484940959442407c1e181891b52090c5418443012a2c74180841111a2239204ac85114420f0c50881890ce6478c54181c707de00747e8875708860d7c40c881d0f2a46842d089c305820b4404a84770766424c41a86371d3e026a04ac59914420f0c50891e31506071c00e8fd10eae01d46d480bb012a287439384c50c1e17b204ac75f012902ee1d9846d1209025667d8095002a1fd40bf4095993202263078aae80eb00747e891e315060d7c8da875100ea02548b2822f038e09a41f7847b08ee21cc1778a210f521ed404488511031022651087a90ea2207c2d3808905f20cac194832107a623fc38182d90302061441080bb12fd09a68f18a83045e071c04a916500ea00747e891b50ea236a4134887324ea0bbc1848ac3109a1e5440f8599166509a604a916510ae19cc8da8a210f5202548d2822f22ca01d48f18a831ae2277c13481751a2a183c1d38a110bda17bc0e484e7083a33ea134c09522ca00747e891b514421ed46d482431506110c42a87e1166214cc47285810f521d44180881f0b4e0c6c1e98832845f02548b28075003a3f448da837b1b52090c541835f143208bc102c3ef040908be00e8fd1143216ac302809522ca46d43a8837b1b52090c5aa88570cfa12b427f885500821f845c742058b5618143a88443023a309c1a681a102aa05ec23b82ef103e20743d687ab0fc20e7a08ec67d0cf6214440e82a5163a105a04ac01d1fa246d4130809506c2286204aca83023a28844378075236a478c6d486b524ea0c245618094823b098403a91b523c62a0c1af882d19e228640e3887108f6108404483c1142102a60c482850821026e240822c80eb01d41d9801d1fa246d43a8837b1b52090c54187650e32026c50c86050b5602241ed8cbd142209fc8b28fe91a7e3cb429985691122243c02084ff09fa1224269409b80ea00743b28a8301362b041f08c290d6a4594541887323c6071c00e8da90c1e066465386db0b62005433983071652164204dc3b3011246d203ac3b3236a01d40448a1d003a3f4454180951852026a04aca1d003a3f4404a809b84b6286204aca8310e6478c54181c70c1e00bc36d8cf522c901d68da91e3150601d404a81c70135025603a91b5012a026e50c801d1fa2181401e875116bd02568da8da915060d7c04d8307045e09ac83b80950152164204ac091012a4812054ca831b520c1c0488095076621cc22e8a2105da2fcc4ef409b876646d454180a910e6022203ac3b3236a36a4541835f097e026c03a82ef061211ac04483db197a04740e8822b04de07b400e8fd10ea2128419b80d5019a395435685ae823b2a0c8da83b301120f6c1f1801d1fa21d4414980a9143216ac40f913f103a1f447ef40a9803a478c016860f154502266758a20803b478c6d48269040a478c00e8a190112459454187d9057646d464291e31b52011c541835f0c220474054816d0985047607781bb12ee0474292819e85771c6450c84eb0dee1b8c8d283db197a09c63ec87410e42209c61b85c30b8a)) (q (ReplayFast.packedGroup 6 0xc342968c591cb21604056889c81a320a406883f7036a06fc00b918507fa0fbc0b990db0bfe292c50a82e301e228046d5835d05fe07e471d417387de10041ff83fd230a1aac1438d530bd6214c0b9867f149615a4282853306ea1a842988927094e1a9403c8e4482e7354c2f591850d5620b4224844f08c20edc0b985490a7e0e3c76a8cb505b2266c2c083c719420cc21dbc4ad09aa0dd41db446194d612b42a4837508cd11266a991850bd611241c7846110a63b5429f85490ce6463c79383c71f910a1e1fe83ff08021aac50d8a15095a0dd4280822510a6491412686e3050d113e3fb87f50cbe005460c839301ee2f120dfc0d107ee005c0da80d107de10041fe87d10fb21f7c1b383ff0a66132445b8505124e21448c286ab08c2113c50a8503177600b479390db13d61a840df86a488c32c9c50d8a6b0d36139427380f50cbe306429a444f8bfe237445d83ff080214cc1fb83ef0eda12b46a985eb0b821a8472c91eb025216bc3118e27173911262568375163611221bac5c10d42214c8f5867f0a66266c2d78818852316bc34b40d19052034442a4249990e2072112c4e902ea259c22441758fee1fd40adc015027a14f2068c1b50fa203440b9815b055605d428084e9145a14f40908c1e82e70dfc1c0836b140e27c41718a1a82b70d9c0da80d114961f6453587e10fbe1f440ad869b09ca139c1128a2d0df60e3c1dc8ab702e60b8c4f8422590ae19cc06189f109a62e9c1478291002a10bc64c415b86ce1f843ef87d11436056c51686fb01420e3c347415b92ce17ac1c791ed0a92137418d40d18fa2461406882ab02ea1404274853d02424164112853102b5089660f8a2682b71f7c3ec8453013e2434485815a813f20444078c33013e2e720adc89108c212b42ff8811101e0bfc27f8b9d16120104064889c81a31f843ef83670fb21f448c2869f01a20dd419d856915fe225429986ab0492289c4e585c10a2208940a890db0c060b8c0218c15140105462e086a1077226c4227864502a21772068c3750a0a249c29986ab0492293428185c110ae19cc06190db13d61a840b986a502b60342352c5af0b591a862e084af1e6116b62d6899b103d1a7e3ef87e10ad22bfc1b385330fb21f44355869f06ea46141248a27149a285418b89cb0b82194a34fc01d0fbe1f842b48aff0a660d9c3ec87d1230a1aac1248a4d142a259c2f585c1061e194a124c5ff095a272c2e0838f23d60c6c2d782491ca91a6e5358dc720e61cda32cc4ad182213fc8f585a70cb11a5e44e8b9c86432a9c190450392ce112429185030d0b00541478667885a2afa329c343104e359c5b882430ed517ae280844989d2199c2408485211a01bc32e813715cd108e4298b3b0afa30ca1dbc24d10a505d60ba82ab0a0213a42e2853d04de120409b8015154e474c03741b58d5611242f58a7b1482293c518914f1b16215c42a880113222cc432986851536282c1bf82ff1baa114c7fc83b720b2465426484a90b1a231c21181b48d0b2cc4520880110aa2b7450f83171f4a160434280a109521a3e1dc81728ca729044008a6d095a194c3478a0b06fe0bfc23086848d1f29b425688550fa229041188707213e1a1482c84531022203c6198b9d098a4632342cb311002272c2c085c1071e47ac4d846539662215456e8a1f1ba60c5c7d280a11396160406e85c1113a209a2f5c8290bd518d61b58cc3062e0bfc7c1899d0426114c2d083b902761602316c75f122600e417586348c4f2ffc30bc5210b89184e2e0867f110e191406845eb889248645e78d7117ae45222e2c5010ccd112622485c5105229b22e2c449149e1d5c5208a7b0d5620b42a4843308ce0e3c1558ed5063620042c04449905211222d8c5ad1f05112690c83950faa11242e085b1146e292c5ba86e510a628542e286730ba33c9c86d45b1a30a0e3c56d8bb30cfe16c2224c7d5105a1404274822d0a4211244ab8a4a889314043ea91850d5617fc5eb8adb1cc62a3c5d98d710a6215242c58b750b620b644cb81891e4e2cec4558ac513e2207407280d3089204022d8cbb31ae206243ea85b08b8b167c4138019181a0c9c72c45b19002152454785c68b3f461438181fb03e608445ce8a4e84232ecc6b887d50d9206241084591942a2f5c50f458b947a29b4538907d1435162658987fd16ad15ee2c591108acf28bc9078c1f16d6048432940c7818e03740804079862601e2092c1251ed90fce1f98f1c8acb076415c800d0f3e0bfc4a089c71032161c3db45418ba21a1229ac7c906b906ae0d58a3a8a630dd42b8421184222b8a28fc88113a6350c15241ab94d20fdc5154173889a113c0d281aa828b05140b9451d9456397463e451596d6393c42941818a6e0602136cbf514c102fe3b280bf04d9141e4e085ee89ab1b8c3ed8b0289a70ecc846844d089e15140d5c1ab133512fe1888333077e16bc69f8f2d1fd214ca25ec6790b010b9e1fc82e6897332bc2ef44a597ca27d2250c5c100cd11fe51e84370e0100163ae800485db12043c8416f83760bb2017c613038e356c017816f048111ee2e08ae10e7511de5ac846488db02fc94b42418c22011c120446b90e60ca46148bdd0b6a2b02232c2892366107429a8626874f0f6c1d380630fea1074316801488bb193c32583d5083223c2214c64b1dfe178a20bc2610a82) (ReplayFast.packedGroup 6 0x1f440688852828f1cdc63a878d1fbe1e4c3ca81470a4216b42e084af0c821c32165c60d0e722a0426f8aaa854307e42eb41738bd61f040b9429d8e722d1454041778a660a4402c817680571d84118802a81d303a402b85b08447077c11142498b0e0922148c5810a660c6c2d784af18bd08863f087df06ce14cc45d8177095e190471281290bc10346219874b0e3203442e08ed50b0214142b4891509a20774411889d1c8a228c066831b0dfa19042f041dd8b82209c03c84a709261c1430c83ae81d30774110400b813e002c0748a4514f629c451a87970dca032c8e083b508ae4542143c4df24d2082e016877481d303a43a5820b1c9e290421b8a2509d61aac6b88f2d08160892105c4eb0d56082c5188d8b0a2a3c544c8420b8f2e1f5414340e9947a48248bc400b813e13ac355800b14f629c43a587970dca3ee48a88a0f095e06944b58a77102e1c842a388468017027c27586ab041644f4540850f01d210dc0058a6d14e625f47cf84c5143e078c6f489f483c71eac3d6860305620dcc4128c2c80171e5c5ba885310aa078c4008a6b0802090c39183bb049a15a45bd85c115ee002c03c40e9813e082c1ca84eb037e090c2878a81227a0a445208a6d14e62aa489181f301d21c044be85471f3e129c266822111b22452148c50f150244f41488a3d14d6205c4298b0b1562212446d877b151e3e1439142918a1e0a4451f82590b8205f2148c6ab0a1e0a1e42a88010802089640b8be5167612bc55d420b8c1a0e5427586ab09be069410381bf086e36ac0f18a6d14161eb43d582ff03f21d3c12b820d007a1cdc3e88f830b32145c24e87051fba1ba4373883883c71f543cb879b1ae220046b78401103a2cec55d41bf840e36ac0df8a4114da282c31584331f7207e448e84a710461ba441c8334837f1f5440c81e305fa35bc0dac4390421069626f860d0eea311c3b08695005a2abc2f89269242603d41728c5d076105f67b987a3042105de49186a482e713a42e285eb0a0214f4137848507ba0a2409e801501b20ea417591bc81932cc440082ab02ee0d3a045caa714fe33ec1d583a9025e022c3c2828f002a138c3978bb519c61daa04fc829013e05cc39480c901e629c452985ff0eae05f435085c11cb247ac06583c5019a25fc57441738192027c51a80f314e2294c3ab8a4502e629dc54886e3181a06945a89123098e074c18f85490b5d0696407928082e7032404f8a3501e629c452985ff0eae29140da876d0e3205cc0d28a2302fa1a842e091eb01964a041da844b078a0bdc105839a834b17fc3ab836b062e330c0d286a10b8218d472c91eb0a22209c05886e712fe1e1c2d78fe2834b0dac5f880db19860c5c2ff84e90a0214f42fa85ef02421314307839d074230cc25589f907720b2c2d080df0b0105ce0da80c9013e28d40798a7114a617fc522876d0afe05cc511817d0d4217048f59281024a266a0beca35148a140479380cb076a3f5a0b9c57f0fa21c641b5831719862fc46a1820d0fe2252439b894501c2131444e8c3e813f03240798a7114a617fc52281b5013e05f438c817307de034435085c1034a113c55f8067051e0fd44fc41a58eae17fc8f58e59148a288c1b583f907f60c3c1e28067019a22ac456897f01c630341a381d303f2088a0b9c0f314e205cc529417d94e2294c2ff875714ee2a443718b5122461eb43d58c0d098e152416c81d3114220e472c41738bfe1d5c06886a10b8239648f58173078a019c066897f13f230341718f8882e71d5c2ff91eb1cb22914511836b01622f5418783c500ce22ac4bf80e3181a0cbc1e740d18a02089204fc0f314e2294c522857f013e0fbc16a80d114ee2a4437187ad0f5630fc262854906360b9c5118de91aa627e425085ea81a31f442ff8757148a1db438c80d10fe2140c4a186a10a920f1204fca5314e215fc07985ff0eae29140b9809f14ee2a443ee86e30f5a1eac407880d187e13fc2628de913f20e047fc8453034a014204fc57f0fa217fc3ab8a450e32140c35085c11cb247ac8e083c5019a242c4bf809f181a0cbc226417394e215fc5228a2301a229dc3718c3f0e3e366a068ca4514460dac3e885ff0eae1db438c89670bd61a842a4830f078a350c4a187f0819306d40688a37105217fc3ab8a3d095a03240be8729144a3cb4205817310a606fc35085c10cfe47ac2998287110d06fe0df8a2482e7102c79684ad0bfe1d5c3ef853302e606fe25687570d5620b42808f2713d215c44cc8e47077a13620beca3d01920fbc256839502fa0cec6a9829110a6108c339818913860b442f58ce50b8228fc03381be85230fbc3e88e530a062afc2e0828f00ce00b40dfc0c313d105f606484ad0bfe1d5c509840d081e05f442981bf0d42170433f91eb0a660b64143c5af10320a8472a41bf8ce61aac126822509aa49120beca13081e10343e887df0a66259c2f581738d4217048f583c4819312b42ff875710aa2cc442b87e1019228940b9817d0d42170434091eb0a660f120bec8570ce61aac4e58f27030e05f44f4857118e105ce42b8b31095a17fc509831702e61a842e08681182247ac299861b053a0b620b9ca130d560c344e540c990ae19cc42a87e11ca62cc425685ff02e6089406185c10d0227a472c91eb0b0214cc064829082e7284c2ff87d10fbe1f844b385eb0b82))))) (q (q (q (ReplayFast.packedGroup 6 0x6a417e83c7089a11541f781b104be2afc061828f1da60b4c0d741838fbe060a085c7e10ce619f442883670322236c4f88245018628b2028c00b021e1f843ef87d1016217ec0ac8a1b07fa0dac8f6834f09ba042c1068e990e6e461452584c50b5613dc27e8af1095201420acc00b021e02c42fd8278816320a4005810f14762984058885510a606ac1fe8673143205640f180c313dd056683a8159140a439452440b18fa2002c530874b147602c40df811110b629240ac880d09ee131439b90730e5d06fe3a58e99152a0834502837f183505663a585ff095a25445ce8b091042208c37486e702b201b40338839019a0e8a058c00b021e1f843e88a61147628641fe836b037e083439b8e99098a2924619880d016106fe005916c816313ac5848b9d01622084411889d11a6194a0d4cd8905b2192c76141139052044a0aec5fb1475044e089913d1502002c087850f02ba290451e8437147e11fc0d486f515c6255c5b28ab104ea0e540ed829b123d0576005810f0226143c540815d0bf632140df8a6d04f3015415641bf8bf621545d98a8f203620047f485810a0a237444f89151fda16ac0968a6b188a45747ba85da825b04b45f2415d8a1e31f45408a6514c2315c8fa8a8f1a720842089c8290226002c087815d035328ec7278a41147a28942868ae31a7e3cb442a839904f216044528dc882bb14747f4901b1002160446d815d1b160914518415da03620042c088dd0faa2ecc6b88c7d0cee452425d812d9cca47f2089c829072a002c0878055037e315c21b85fb022618dc56282e514da1e745d9879b1002406c7f48677099206a48c788bf07920354096815c8227002c43c82b9037e10dc087805518ae21341d9908d022615141728a6d0f3a2ecc4008fe90ce619dc0d4918f0a7a193c06a812102b90b9621b82d58bf60ab215cc00b0f2a06fe1ca810f037e0ae4237814910b50ae61ca810f05722984728858b000608c457d8a4a8573015408782b914822d943a581fb03690ae6219874b04a60ab63a584331002406c7f48439051b1604143c88f114a0182129c1b514c9091618883b51e96112a11fc5cd104d08ce18a89b50559088603c834a8417069435081dd8f460b620d2c5c10c8a3fba0bbc6371586198c2ed8299094e20e2005c829001503d60328a2e81a341bc21683f48193049c15c409f85563d544008b7a801714c4005405782ee27ca005c09f00160b2c30686ab0192291451e80d10676051c51f8e530dc625f4672843f098a03d45128f2d244a21541dd8673081617cc126829101e2015c4f486030c2503d61ca81731daa215442980e983121672068c0c9147a291404f800b0596284c0748aa1144a05cc76a85c117b6215442981890b0215a40688a3f0dc6494c67240d1921e05cc2758719034a13444ff81f901a20772074c0c9142628f4522809f00161f4472982871d3227fc63a878d0f2a0c340fc8fb906ce0346451889c8193027c00582cb0c1a03240688a710416051c53b80e916a2131407a81518a0217b207ac6e30b82032c41340e981a2027c005820b028e29dc53882cb0c1a13ac3e880e909d214042e2853d138a09bc6fa85ef090a450407a85d30db5051e0a3822102a1082e06480d1146a29c404f800b05961834511831717e2330c06d820d041608cc53b86e316a213142f98ae90a0108ce4a38e9904431fdc016420b813e03240688a351446330c1068bf114e218343e88e9914ee1b8c06d8a35062e209c2e0814b8a0217ba068c0c9013e002c068814b2292215458587d1028e29aa0a5c60d029631f4429867302a231ec3464151828e257c4a3414b90021aac3e887d90fbe051c517920f02960aac1b381510c0608cc4f982ff02ef0b8c504414b89d2159a068c72919b60a34585867301a228b450d8a6b10262fc2068cb0b166220043558775145e287418b8fa513960d9c050860302a1032604f800b05961aac0b980c914e217040688a770dc6052c1058b51098a37a44fc860303c630b40bb86a10a8e205c40c864520da111422c420b94ee29c40b982cb09d603a63ee86e30b821aac4138439062a03a40bb89f905c6283c17f8371064a225a0bbc5c103c630b4322816082970324538800b01a229dc511819702e503a63ed85c1138e15040bb879f0c8a129c30f814b0bc103460648a71013e002c16584df034a283c0fc874f041a1cdc3e88253182624dc0f189f88193002c0b9809f05961db427586ab1daa0aac4008569112a243c06880c901d229ac62a8b0b0ac20fbc106835506ba036c07889f10726180c0698243201d03a619d88011daa0aac29989230ad22bfc2c084eb0d56088442985c104161b8c0748ce484171704339890f09a2082a110ced510020aac2b4890f0b0223741ca84eb0d561f6426885c1047e088402b86450c3e18740a58529094e178211fc5c10ce6082e0ee889d11463c9c37e806713e503260648a1b1f3e29aa064cc4f10023b541558533124615a457f80c910aa0ff492286e319ca1704074c17701d2209a064ced510020aac2b4890f0b021f6442884d1143a0c3c21c81dd1c8a2f541a780c9113a037411f40d18016027c06881470fa23274227414789be376c10540d1813e03445b48a1b0ce60ff412240d1813e002c0d284df059605cc4008ed5055614cc491858111760e5427586ab028e) (q (ReplayFast.packedGroup 6 0x103420781630cfe06942c088ef044a17046f983190f3d08960058443105a03344518333054e0f520b1c00b07b613a40b1811e80770074355803b104a02646c886730b821dd42c881bd0ac502662e08224807700743558099197a372450f8a31061a06f476a803a81331d2c1ca82251daa1a840be81a5143e1d2c00e8099061a2f6c122c8270b0214cc2b4889d078a24e4451422580160f6c43984e90b8a140408f81dd0eea1e542af8a4f16123a44657403b9b2219cc35582371e5a15a401d84071ba62a8457f831701b61f444a3865280771d2c50f913f00761f5411242378e9628c450887d50f2e2f5c5ed8224846701941d68014844313a41174213801636fc8018a35141e0e1406041e1946a032c70b882712fe0b620efcd2b154d0676274800b10e64824536885507de06740b0c88302c1067600583db033907765d991fd0ce618ca0ebc00b1b920e240b08a0b0182325c1c38cae837f1d2c0058823062205f451883db012e21346ec8a0a82fb1e5c0be41318262002a0decf2d1f4a101c4e5419d82c621320cac00b07b6107c42683ab025e2a9a098c52300a214f45b78131154d063e373877682c72ecc6b8867307de08b45c68d7882c3019490a8a2d027732a40fb40ed86360d8c1738581119e0d0c10981fc81931bbc053c79f001901b620989ac804b19e409d86bc801b22cc2c080e31975002e41480250016029c006815d032a08dc0df400d804a01540058261105a03242e081a5001a28ec0eb8a3d147e36dc56285db0dc61cf44df85e7094e36fc545822101490036005802500aa0324053806d04c206945308a6b0ae618e456285c10bb62a040d180ed0dda1bbc3cf800d138e242477f89ab096103b61308e0b13e218e42e0833b109e209c6df81ad145a36d42188cd720de2ada036c02500aa032400582611502170421981a500da3dcc11988268193029c038800a814f009402a800b04c220b405380c90bee11bc42d81ab061e17042fd8a61104e1b8c53184df0c0e17c2064c05504c203b42e080c9147a29848f68a1b14d618e42b981a316c62b142b4812795c213b441340c9834a170454086a1019228ec0eb8a13147e00cc2ed830f0dc626fc13b8dbf014903262e080c881db09842e087f304c2213c02a81a50e3203b451d81d7142628f4705803306c231a456285db061e1a847b9874b146e129c22088390d5a052415189a313fd03b60d2876d019229848f68a1b0c7215cc4138ac50bb6068c09380ed053a4612076c48b1dfe266c4d580ed103a133c2a681df03c20fe416b41279a862522064cf7300da209c1878a190c7210cc239406d90461a840368f730dce20e40048334814f00940058261014e06ac18781dc814f002c13080250b8201540d28099104e111c2e080a714c229b450d86390066382c2b98df30632068c56287770f3e15a44598ef91975029e2e088270dd21b9c6e586a100da20e40194099a3da0c3c3b7810f143d0096005802504ce02640c78311014e44f42ea4025804a17dc005886d0d26141a012c025001614c4130816102c632f47ca83ef15d2049c51e8a1b14d628b456584dd0896032460f41278dd21b9c3718a3f143a28bc1da83f1024e330a0b1c86d210a2d5c34c90a918cd05860058025227a09842e081a5006f209c54091ed061e0c5489f8161143900960058037048a063c65e816312c214c443682610b821a4c2fc802516ba10ec4a3819d0c1e209c22383b508960ccc0de8fc904ee1292122c86d0b12058a0f1c675097907762e085fb1b9629820edc639071e0972053c2c302c61ff40534127862e0fcc4ce839d024e1e1a0dfc5fb14c228141508a628363014429e853b00dd06ae2fd8a1883531b8c39e838d0872209c4528580832322ec094c5c10251043e08787a30dca10e44508827062a26d42ef8327226504a62ee81291e99060e4b89252821f1e840ee409f9ba6028406d80fb12dd0146293809a801720a4028800b021e027c51d8a3d1ca628fc085c8530163096c67286e3015f19f433d885504e20cf416883111385027e0288a810016043c02a809f015e02c453588530cfa19ec2fd817510aa1b14089810a82eb0a0c03041138c9616a47f6410ba31e266c15283c718c902c6005810f00a2015416a809e815f002c087805100aa027c2fd87d9055a29aa04fca8114c6370c530880108721b8c8918b0b0776214c21f840107fa0934148809f01aa0dc2028c8290016043c0ba88530016043c0588051147a05d46428113015e0154339867b021628940ac80c30fee1fd48ba896e82171d2c796810a82eb02bc19d80b10016014451e874b0bf6044c08787d10fbe1f8402a810b144a056431c8ce7162d042e69f8f050622391c21c8707111e07ec3f340af8162002c0288113021e042c6428cdd144a05643fb87f5002a06bc09e8175067e149c3c18789211a02ba085c051142602c40058a3d0bf6044c08787d103060154085418398da28940ac8639034a382c19686bc82b3259c190853b07be04dc29e8153a30206ba085c30f0fc21f7c3e8874b0ce619f44288367010610e462c88d7114a036c3298b8512dd014605881130016043c028815918fa28b4642810b02a606bc14787f70ccd054e061815313e1042e5ba8a1a80a302c42fd81130e321db4005810f0fa2014419d805505aa042c5b58a2d0306) (ReplayFast.packedGroup 6 0x264476a8853072a06244e1835905822d3204cc00921b617dc01d808f001621cc26f808d018217c41a885131539023e004808b8bee023c2e8808f00160e14439808b0dae199423c89dd0849023e00583ad0059022e00583850b6616d421284788077023c00485f7001600ec04580990c06170402b81c702c204c6005887302621a4423a836f0db50266005803b011e022c00485f710e6180c2e08057038e0e2c04c91df0ce62e542f686df154e09040f885852475026600581c707b604c4194835902d9015e4f989f10316279201dc08f150200242fb800b10e644f4287803b00ae071c1f28853029a19cc61486da80af44f430189f313c614ac4f2403b811e44f400485f70016007401d805707660f6c65e823e8077002401d860313ce27d470f89e4811f00242fb808f0132089c0b1c13102c3019400b4099811e081c0048099011b01940464099803a17dc0058873072a0f6c0358ed50c06170404c81c7029a29b450f8a0b08720c3c1868bdb03f2209c2b488a3031d05363ea8bb31ae219cc1f786df08fa16646d7409993ea05f44f8408f801217dc00e808f044e026409880170c0617fc2e0811f0a2205344f2814782922852098c00b10e610746a9900b1586058a047c009003a17dc01d8cbd00d6023430185ff0b82047c0478511029a287a08fc9f10292292a047c08f104d02365168a3109761d2c2e5817c80d7002c43984e90b8a14040a886d70ab2126201dc5f700160e541ed86030076170402b89f10e9605f44fa40578016035c194403b801617140a8811f0abe1262004c8290011004e2b485810eee0c6c3208ac48013002c439803b02c20024538801314ee015c0b4818313f2034c331816b02e6213451a80cb0f2a391c0bc8db280af0024538801314ee1b8c01d808b0a5a288a009c009001600ec02b81690caa051c0094057801200ec04c8161003a069453886a114460c3c2e08f73104e05dc02b806b01e6331c3518761158a0784507406b83ee177a02bc009007602640058161003a069453886a114460c3c439882d072a0f6c0ca884d0f2a015c50781f911460d941988e5500b9015e04c85c10016028c0e080f3219d002601d800b00d6002453587d910aa015c0b4813113e217040d28f5501a630b403386630aa605cc51683110b76221a02bca6b186e1f640b08855031200748f68a1b01163b545708bdb1c22340c0d2858111de08943cf400980d600ec04681310b8204c43508f7302ee05cc00b83111b7e25d4371805701a600241bd8c3482e7002c43983db08360304805884d070a01ec0ef4131801613a40b98131044208cc00b4163832a3382046c161001621cc00e808b0b821a8476a8439034a05dc0df86e3143a2f6c18685811bee22740fd88a28117002c43984e90b8a1404110853d0902121474880ff046901ae01d800b10e6026403585c1011a05a432a814713e21dac03280d306a628b4331808a811b002c04c8719003a47b450d8ed5104e2f6c186856915fe067451683db011a0ea46a9828f158600b43ba8162833b25d41118c4282c7002c43983db032a02344268aa70f7e07140eb406b807602640b0800b10e601ac32a81470ed60d4c2e086a102c6139c32f835f087201940bb801701170f6c045884c82c71ccc4af866080d7026438c8161001621cc00e85c10d4210e40d28177037e208c373806b002e3cb40328975033a084c0b18a14842712b472c81f7878a03344bf419d988606743c3406b801621cc1ed8195109a278455387bf038a01ac3ba8e99005a0b6c941406b801621cc1ed884d154e07143df81950132170400e806b0c1e075c0468a151c9227920ebc9e100160f6c67d8bbb0f4a35b45da41bf8016209c65e831507b621343ca87030bce1c020cecdd301ba05320b0c2cb2309026600584e90b8a140411084810eea16e4560845a8077002c439803b013229c453d86e502c225ac10985c10c2e255a0c1c29706f6060c4fc4161813229c453d86e50076002c43982130b824544280877501e5026601d833b0d56002c2218099241229b40b08a81227a29ac3908c370afa2ad46b882d10312270c5ec824c82c300ec0b0820721ca46120b0c09914da482401d800b0d5635c45d9819d07de19fc0d28161176635c40c4833b08860e5404b90531386281c4f88b1d05a216dc1c18248813300ec3a58099227a06fc2e086f5132213a428083ef03120774793825d14e627d400b843f0fde0eec1bd8bb9052106fe287874b001607dc5398dbf20fe28c4106841b20a62e5c65789f5141617741588c40813306fc2e0809909d214040ee8f270eea28c44fa8a4f06f617620dfc00b10e607dc11b86a104be293c7b981d702ee06fa12fc4ad1cb212e406281c7070e03c43838972846f14047938775195e396452741f78faa07dc5f291fd1ae22ecc5718dc903aa0b3414d8399123d060e0e38eb107e900ee01d8a7114f6288c3cb818314ee0c3c57b85c10c4d060e01d8a7114f6454480180f3141e058e3068761120500ee01d8a81227a143c0b18a1b14d629b457a8c6f0e422ad40c4857d0305058e01d86ab003a058c41286f513220fbc0c4825d0b8208dc27481bd03ba287a12ec00b07b617042e2811f07520acc6bc4163807644f48f4803b227a2a041ca817d183a287a01dc01d0076286c8f6920914da0c7455088551766))) (q (q (ReplayFast.packedGroup 6 0xe5400880090016110c02c8099017e02140458a1d01831f6408540bf8012002c2218677162e0be40d5863919cd02660048011003e01641ca808d8e963fa45ed8d410a6616042fd88ed00ed022e55383a70015021600583db033101de1878439114a01844138225113901ae1ca803080b31d2c1ca80fb0016110c4168a19140a0c3c0fc80590fbe2cec40b87ab014901665ed874b0016110c416830f061a07e464b853312b2055c47683d5054616bc02c8257103e38b427a89a2803f00740048069001600441c5824307b603ec00f8a190f1e2c5c1028146803f00240348395003e00c62fd803080d3002c1ed8098806319dc034401f80220024186830f0e96007c42d85ff0292298c371897d104e409c1dd848f0bc9007e004874b001610e41868bdb07b620b400f88530ce600c4045808d24ba0212018c30d061e2f6c3a5867f0d4206942e08244803f090c3a580fb0fbe370c1b38533029223d44528891149204440208c1123d60f143208658802300c40088009003d01a631c8d4103220cda00fcd9d197a39ac5158a2d142227f44f38ca9203a125c7f48bdb0a66007c2c0403d8b8218e480c4031802200c401e8a1b2492287a01ec0110012081c01892c3072a367423780c10cfa19ec01e920914da27c4503885501a616dc2068e9d051900f610380d71416200c4fa40318012004401e8031143627944fd80d3192e015e259882300970ac47dc403180620024008803d0cee36741ca800b088620b402591ed13e2281c0358eef186a29ac153803500ed012e01880090022081c01e86771b3a012c4f181f900d61d5402b404b97b6200c0188009002200f433e86771b3a0c3c0d4806b141100c60048011040e00f40188d9d143627944fd80d303f20d2464b8027092e3f744118a8b136900c600480110062002c1ed8069009502c653587d9206101de22e8baa80d30e44833885310ae30dc3e883ef00d23a645048a6b03f20d944f94069a0520b6c95b81ce809700f430a80690c6e309c52589eb1006280201eca61143227bc4018a04806300241ca804a803f227400f40199c22310c6e98317080e01da008c019001200c405f8d9100220c743398677007a364433b800b0886143c89e8129154202c412c8a1c817f0024237801d00620e5405f80c10ce60064275804b007a2a04287913d0162035c8f680ff84e229aa06bc7970f4606d2058c00b088629b40588a72807b0074237876109be25bc06d80ff067e148487e803d01ae47f477989f081af27d46578102818300740058443105a2ecc50f89f5061e21647fe8c3506920a9c22e81a6817f29845328c570e961e8c1294031801211bc00e80bf197a006401880d70eda0304339867d0cf604240948f2d026213247238121117e14f48b1812a8263002400e8cbd01ae04a4540867b0cfa002c2218f2d0106238c0988c0301622a8450e413190a21f6434e83a114d60ef421c827c8253002c2218a2d145e1f640584109988e358405180ff1aa2121419f40c1817e030400c4031806219dc060403188de170401840c1a3be214c3e88bc8817f0024005839507b6012c04cc08b011a4974048c1af010b09bc0ad404b88de170401886390cee0f34094885311760d9a018c01d14c228644f78ad5061e3f1c61a40198012012c8af8615003a00646c8831d0ce619f42c880310a1e2a842b140318bda027c26282b480330024018804b22be18541ca80bf003218dc04280c10211006604880990ce6006205fc00922be185405f86370a4e0214084867312de17b407f8499067d0426410801910a6167c90440bfa2be026400c867302ca14f200cc0191766309c53682b113e9026604c81dd0faa000c525409994da293c6578b08811f0444136404b8012012c018808f197a11bc00e9185013218dc29d852700de0a6405f801701ae0f34730809f14363cb421c8e47111d02fe0048031013218dc025808f0c2a02fc060c6730181035e50c81bd145503062f685ef03e203fc19f40bf887a19c44f34099801200c4025808f08de007404c8017007634fc04f8a1b13ca28540698e591c8e070a04fcc6d1542101c339809e81331854048867315ca10f411d8a2d04b6289a048c22d0a7a07c48d8408f80160f6c045808d109a0e9c047845f08c610742368b58811f1d9400583db19f6354c8058209202611c405f408d8116002c41d8aa719aa065434584b5002901a600583db00d601a4553925d035e17b40f8822c80d3002c1ed8069026e054c0d8408b801614ec2938aa700de0a2423b406b801601ac29d8527108a01bc10f846480d7002c1d3883b032a27840ac403b88de29844f78a4902222b542f182b1161100c601889ef05be27aa018c5c11c1604440334011861628aa004c82900760024005860313f205a401d80090016180c4fc85ff14a6071c53885f710e6288c008806b06b20bbc0188c2915862114182915308f900c6005835905de02440e3813110e6156c36d8ac116de140455380310b8230743718a7709be2e144f08d95021205140f3406b807600242fb860313f217fc5298011141e29c48018a7a8023002c235801101ad00ee414803b0012002c035808b02d2436c1ac816280d700ec0058873011e01ac0e383871e2e03c4026895b084a2a1c75b90f880d7002486d85f70076023c035833b0016110c04c850f011a) (ReplayFast.packedGroup 6 0x9c53d87972006283c0188c312432052405e4031800629c40138a7b0e9600243cb894b03e6400c00e8a2314d227e43048bd7248e043c0308bed114a25a2013c00314e21d2c0048a23061e0074416808501f630c40138a0f1cd607e464b891d0662228c3aa80d50061009e004800314e20214618805d14460c3c00e8a69001601a451a8e470142294c0238a351c8e0e2c1878a7114d218440a48a77017a41e40cd87ab0b5e0c6c01380c51ab6046c05781a101b618dc62c86bd10921b0a013cb19004e18a2057c047071603ec221811b0986036c6478c590a7a1014339839e81431d2c0e188271b6e084a02ec0fb00060024511830f003a29a441680a1141e39ac0fc8c970662055c61883610d42228c02e40a180060024511830f003a29a461883610b8200cc31c8a53019a00940d180fb029200342fe8a76810b000c5388a2313f202144018a0e810b0214004800314d227e43048a7114460c3c00e8069146a2ee40468099011e02f204cc0d305623efa047c1090ec2137c2928a92811b29c40798a530386019a042c00313f200247058a6880ef373c3618ce711020c3c131405780ca28aa025d053145500ee025831100760dec7fe8991077a0efc1cb840b081230d47f4888f110e0764138854b14e500ee4fa803b13e5012e5188a2f0e821bac0258b2280771bac13840199fd627ba008c6370f99001e23284b50a85000e41480110012002c003803b00ae000c9048a6d20a628b47358707150229ac07885e9190a06bc91885f48007015c01d80070022002400580031cd61c1c28780f10bd232140d78076800700ec00380110016000c829813b2429000e02b803b0022001c383850f003228c43cb8003144e01ae784885280af00ec0038011001229845328e5d18ae1b947dc8a050e0e31e4308808e8077002c00880070012110c01d8a61003228b473589750e0e2a0453587d9186e19cc07888550bde04743088e568033001c00c80108077001c00880090076015c0358e6a80a303c4028816f0bd22f1a035c70700ee19cc035407781e237d42fa8611098a0212035c51b10ad015e0048011000e00ec00c800b0886015c0358a2f025230da035c0f100d61f443fa89e1190a109429290b921f101ae744876b1a160ad202bc707018228ba028c6111511012e3ec80af10a500ee00380110012002c00c8a2b1cd61c1c5318dc319ca215410683ef21f10066829800a800f004419d80090016110c237801914c227c40698033000e28b400f920914da2ecc6b88fe90cfa270c58e82d10076081c5038429103a16dc74e83830d5e2b145d5898b0b86133a01dc01f00ad001e1bd80d312ea3cb469f8bb906223fa42c085330ad23ff461a88cb112222d41de81fd231e227c00385e301ca12a4807401f8016106c4c48d5320160a3c04e80508033002400f8019007639ac3a583790016110c41680d7195e282c64b8c1703f2208c2598a8b08b900ee004801f00320044005803b1592015c7f4899100960c0c44588dd025a01661bd89f480970024237801f0016004400c803b00ae1bd4025812880af002c1c283db08362624677900b115e263469a8294807711bc3a580971fd200ec7968d3f0b0214cc46e804b06f627d4105812c80971d2c69f8fe91e5a391c046803d821e27d201dc30301ae28c200cc46f0e9629944f7805906f6006200fc0090022002c00f8e6b0076012c1ed841b1312354c805828f013a00f4028c13d026e0054553806f0f161654028404b86f232a44fe89e7186a034c02b403b8e960de44f78a0501a607e464b87551046012c616401f801600240088385007601ac03b84eb0caa007c181837b062227cc3718270803f0024008800b070a00ec2378fe900d6195400f867d02523cb418881a913e602361888e4701a63ff41de888c803f11bc3a58fe90caa215c61b801f111627cc18880d3087222945d585df198e209a03bc3850076195404284c50c2a33dc32a8c3700ee0dec4f9408592fa0dda03bc65510ae30dc00f89f3149a034c25f8b0880d7002c1ed803d00d100ee121874b067627bc1bd8439007600ac5318dc30dc62c2c8918c3707760b440c48b7a803f3fa419d84430caa28bc6728c3705a219f44e140118022286c00f8a2d080e0024530801d161629ac636867d013d0066723810e8023002400880fb003e007465e874b00d600645088e471e5a34fc7f48439111e0ef40fd8cb08033002400880fb003e007465e874b00d620b400c8e6b195227f408689590eaa228c6db80610063209c109805c8033002400f801d002203ec65e806b0062090c3a58fe917b63e9429985810ad223b445d8aff0032043403b40318cee31b4018406b943228ac7d2840701422a8200fc01f00d629b450d800914c2482400880fb003a47b40428207140e214c5ed867d0cf616042b485b7116a17ec44f8ac501c62f9c1078286810b29b40048a61241203ec0058443048621545d980850eae022e2d5811c810b047c89e80fe80d71d2c00f8395003a01ac06b8a1e80d700241ca808d00b31d2c5328e5d18ae1e8c571894b03aa084200fc01f143601ac503836d040e00245308395002203ec8f68059010a022c53580b10bf61f645568d03042e2084376840d081e08a403080a70a6623b4112405980120162035c01f14360024034805980d6298200fc01d003e)) (q (ReplayFast.packedGroup 6 0x18fc03483bf034607bc19980ad014d06b6201884b035a18ec2cd8582835b100c49f831b073e1b244c3419f86f2039c084830f042e0d1c06d8741001e05ac5864133a0a604a2028c00d01f6110c0238da900a2213c130813314c64b5450c8a0520ba02f454c830f233a0f0c69d8ae106c6016c1a388fd122a061413984150e4e02046918dd7099a05be279881c8007104c2108cfb135a21ac8598c67037603bc56c8c99033e369c0f885bd16c2000c097854300dd04ce0068047088603ec028810d84c218f441a83c107a620c43d88799017a17ec019c1a3006501466d48e6b001e01446e18a6325aa2864502905d10a62c2c1878a990312103469d87270452237c05e824c80a336a402880c9943a28241878bdb1a762a646a08fe9016b3c446fb40518e821f6458588530cfa19ec6a4901f1c66014402e888480a319ec33e87d90c0a1acc363811d0ad2270c10b890f0ac1011e57c9053001e003490e8eab16150036028801d008e003408d81030bf60424130830f15c203ec2e08639158a209c0d1802501910036023826100a20074005800d14c6286405e830f1a76407c1a580b50183190c5628060816b0c3c69d8261017a407c02d890906961bdc2ff864308f60334030400d801a0e5402382610c7a17ec4b28ce9151a20d469281a30f5e00ce02d8419124222fc2e08033035a176c67f804f891214a2006c04700a203ec5fe8cbd04c2007431e85fb02660f0c4b28a8d1a4a2844517802503461ebc570805b063624842c0800d0a523d842e480b50c41011e02882430886003c023816b020604240bc811b0e822c2c187840f081a214c33d8581023a340c35786b3158a09c4376879e808f110c07d8051021a047c007801d0716090c0238dc314c64b5450c8b0b061e10341f78d3b203e02cc2a2804f0b0d02ce18d89a70181011e028800f0bf6090c07d8443008e4b046a4901f1fd205bc50e8bdb1a8222040598df682df1f645858c371c66022c15d8a14808f17ec6a4800b01f6110c3b180470c2205bc3268835079a0f44132888513a60b0436180150b322c1a086c00f021a04ac0e5cb0b021104365fe8cbd001e007408681b3078628bc3a087d9161634ec719901f057504361e1810c80a30144213838b1bc90146028905317990146121844302f20144079417982121d04081800f02c2058c08e8178838b135c26d84250045070e0858e0b0205070626b8d5682673454099413981ee336409c41bf81ee10bc1ab41bda10e27e20dcce1701cd06d61868bdb139506c641887790c6e18ca0d5c4c1000e13c20d4c8c31085069e849806f05022e9a0cec3850836063c6c784b703d5066e19f84b50cd106466a48190833345ac4db8a4083231e9c14f819105b1065e33b863d0af22c5a074caf518de03a45fb4145970e2e2c5898cc5028901ee20d905321a20ea4677807b08f906564188ce90c6e02420c8cd4104aa214c42a867b0cad063e59f83ad22e9000e00184168317000c34441838006163a0bec00305c105e6001929c82ef000c8c3417380064a92024c0030091006e001801a82db000c191400f8006003a0b5c0030a1505a6001851882cb000c6464163800606e20b0c00306d1056e001918a82b3000c28441578006164a0a9c0030e1d0536001835a828f000c5924145800639ea09dc00322b104c6001917c825b000c917412b800646a2094c00322fd049e001892c8243000c53c411f800621d208dc003144104460018a42821f000c43d410b800627da084c00314e9040e0018a6681ff000c53e40f380062942073c003141903960018a3280bb0d2c58e82d1121e017206bd05313f1028e0018761014610d431240cb8006032a06ac0030e2a4744106823106461cfc51040cb904e36fc187866c813308c404c903b13c21a12052c0031b9e110c8298a21061e3e944ac8b190b02055c18d80a51e1d0306135881c817f28c404b8a1e817b1ebc32340b18cb602be10f82c8814328ec50c83fd1305026609e80f70a4a10bc5cd819e811b0ff4073408580c60242034c95902ae2c62030c5c1024d01763958560809721540c485ff01022c74168881d04ea1c9c24886430d0500f60408b1d049100de02589ee806303c42f483f480570dec2ff9071184230b40338827093e0c4c18a80790d5a0d2c1e882f0804f3b3442b401f8a021dd2005c003105500262e08c2d0c8a19041b29247054e173a001c8290006002c00f8fbb0056002c001801f0012098413d820706f211bc96185c10c7230b40d2803d004d00ae005800305e6007a013ca61219627c2004c00b0006007c7dd800b18d621bc21388650b2a0024013870b100a08f41838eb10396253a013c2f30015007e00f8003004e00ac89e800b04c23da421089d0805730bc0054027804e17ec0018027005644f413085c100c200da015c00b10de2e1c57e89ad0855009e001826114c228640cb8a62803f000c004c27f0015000e4148003001629c4013801f001229ec8a8900301e6014450740098006002400f8027001600ac82991708057000c538800914d2002c013801f0056002c12d865514ed00ae0288a52803f009c0018a71001229a44fc8609003e29ec90c8797200602f48728a0e803f00240018a6913f2382c1bd8609004e29c4005801f146a45c40658bb9070a0264046802b0179009e0018a710012) (ReplayFast.packedGroup 6 0xc5e68cf3003600441ca86ab08861d0405e901f12ca011c04a8a0f0b4a288c10b831b061e0d0c47b890d030a105413980811a46375c393816f0ac102564b2901f017a1f6476a88530d0202541a285c6812b27ec18d805791ee02d2023c965203e02f4679800b0dee090c0238a2306960c3c570805713f2003452985ff0181015e187831b0e8202dc02b404b83fa2c62023c24312ca407c3a080bd072a1bdc35584430fb22c2c76a88530d02011c4e1831b007a24c40254047a03e011a00dc011179a000c35582610036287453b809514121d6454c8bdb1a7a0c344e583ef018e09940648df706ce09ac2b7909d0f2a48ec2409093075202741d540c784c229dc53986f503161da204ac01100362874187826114ee000c3558443048602544f98ef70c06034c1e983d1036a103c20682650192224c4618367108602cc0838757008902561218011003628741308a77179a002c00184430002143c539800d031641c404a8a4c8037000c2808bcd04c200441ca86ab08861d0480f801b01ea283c51185a5042e0c3c8ce8d3d01b606141398c2b1d5e1c9c37684c504ca03242f982d9118617dc30786ad036e031c4fc40f5872a1aac221807996161d043ec88530312407c132907101be103412684a3008d006e80f8741000614045e682610022002c37b82430036288c1878d3d00f200044fc836504ca03241b180b7099501e6130896b22e629ec37581b08037090c80f83950d56110c3ec8b0b10a60994838804701bd00465e6800b0006414c03c89f3210e414c4f9801b14ee1aac221860301a6004483880c91412230c42186010202293406d860d029501e65e690530006002c00d833b072a1bdc3558443203e01e407a8965017a06f4086c7410fb22c2c7aa88530d02270c10d82d104ea1bb416c88d1016a015c4f140f580062f3403c901f20a6002c00d850101ea283c4fc80d304ca41c474e82d9114230b431b822d0a4204148b98bff14f50416280853d026e024404d822f034d03d619d83950d56110c3ec8b0b10a6037e05d80c9a03e0994838831a8177062447b893107c6104203cd01f0e82414c20d800b00462e5c1d6818f0906083401684e1156a099483885ed0bee0d2c03c80c1002209a465740b58e821f6458588530d0210443638215007a375c2798726808f1d043ec8bdb016500ce1ca82c11776270c5bf4011870a106c0f5818f0a6e060427080110935006e43b801a80030e2c0e383e90f7a312c27883d9000100361c581c70ec602ec1204003800600cc081810902160dec006811b061e011c073821717ce037c06e80b5007603fa05acc37071a00d44bd40478066003408d800302e6042c0818443048600ec023406d82d2341c010806c80af0d8c1a588cf01e9011e084837b0e82040c007816b02c605e461b840f081a0e3408e85690d6e22544878045016a1582006c0330006042c081803b001a0cec019810900161d040818443001e047c0b581291cd630dc1c68c8501d219cc03d81212126008424082ed074a0cfa006c0330006042c081800d0077382c130400d848600cc001800b0212040c221800f02d6058c0bc8c8507de03cc011800d0382121401d40338006110c02391e30066015c53192d51432281482e89ef061e0f0c54c919d1a760d1c06f80dd04e630ac68186ed0eee0d2c3d788310a9e427202bc4430006011c019810d23c6003c73580c900ba1d043ec8c3716160c3c33e867b081a34ec2c0901f1c660c6a019c003008e478c00586f70486015c130803314c64b5450c89ef017a0c3c5708d3b203e0d8c1a5831b119e02dc07ac1fd092e1dda05bc21d1a060d1c06f89c6806717ec02b82610c7a02f441888350f621e641e983c1006502d61a0810480af003c1218003008e478c22180571b86298c96a8a1910a62c2c1878189081a34ec80f80b30f5e02f43b44057801e090c023844300ae0e546a4901f1fd2014450e8bdb1a8202d2028c7410fb22c2c0288e33081a02ca056c5450ca2424c41887950aa20afc35d806f0ce604dc0cd4057801e090c0d983c3145e1d043ec83451a92407c71980b2808f000c0238261084e02b402b80198c86006202bc2610c7a20c441a87950766015c0248cfb058e258c2288c66815b011c05683c314560e140e68049084e063c4d690b2815b011c21382610c7a20d41d980570092063c5db80b72165015e130863d106a0f0400b4047808e39ac001811f001e0cec22180ad1b86015c53192d5140a27bc42982c5161619cc0c48a65203e01ec1d99093106a18dc04d8ed512ca270c58e82d1070600f2056c0471cd6047c007833b0886017407a80699f6e01ea02ec7410fb22c2c429867d0cf6407c6a48e3300ba270a028cfe90e821f6461b8e330cfa022c18d89c3121a0b442b04047801e002c1c2811f0006011c53182c5161629941f783c3004628ac006819d037e229c0a1404780160cec0018443008e27cc30483c3032e003451740478016090c2218741058a1f645858c8510a60fbc1e1800d0116008c3438a27090a0702006c41b031e008c246853709c20704563400380a2011c08d830f001a0de4084819f04c22b8400580e7228604840108217068e46740c28741020603ec2218069072a000c13983b31a060ccc05681411df101a6130818502360c3c00586f701f603946f185fb035a)))) (q (q (q (ReplayFast.packedGroup 6 0x3a7416c8a4f241a22843cc8bb3007a019c3648028802b407c002833b088627e44f3841b000e2a5c4fa9071019221544298799173e23dc054400590fe3a245de4003800a000c08180150076042a00ac00504c2000c00a811b061e000400e800b0206110c07d8ba501e618140b087570c720e3c0d281a30d86009428f4005801e000c00a811b061e000400e800b02061c64221800502e6042c7f48bdb1a8215a4299890f11ca008c07981610eae3c4c12780e701021f44880820d17ce0d0c07e808b0699008e085800f003a002c08d830f0eba0b3c26f802f0fa2238439a80e702523bbc42a81e91a3500160078001002a0074001811b02061c6407d800501e618140b087571fd22f6c6a08569112a243c1278041020635047f48bdb0ad222d42c080fb0886027c0118ac500ee038c62c402381ca3fa444f864b03ea029200ac00100e2000c08180150216003c7f4800106f6002c0b9871910fe039c3ac801901e6058401f86c71e262454282867d004d00661678d050045005600080710006000438381328007000c00a8261003200d400a8001000601646bf82611c1600da02cc01d00160984819875d059e137c66787ff0e6a26b41068b1f234100560008035002a03ec001826110b60f0c4b2901f006e286418780bd05b236842e08ae90c8622e467f837d106214840398a64806f407c130896507860004221863d19d234943d7831b006e0b0403e89ad13a61b0c2d58ddd02be289a01bc63d034616040f186bd174226e40bd8c59142900d60008071000500560008005974a002a001c0150006003c22180050aba00dc01a8a19149227bc5028d3d019206a43004035806a2f6c1868032806b3fa480f89e513f600d450a4037802a00dc00c80031cd628ac08f800100f60ecc41a8d31106618dc5328795010900de00a800500061574735811f001e01a47f4901f13ce27f451380358b56373c019867d1151001600a80010016000c08f800f0eba0b3c26f87d10e6a215442982e907de19cc0118391000a0abc4b7818d01f1008e26f875d181233b42fa4015800639ac00780fb0002002c2218015174a157480f802317b60c3469e80331456281400880c906ce09ac429909d0ce61e543cc83e114c9008e50c89fb142a16ac0bf82931b9e0624019401581f600042219053006e27f43ac8e89144e46bc2d581151b9e19f401940038002000c00e80970e0e0f0c1814003801e000c000800b0886008c1878bdb061a00bc0198a490eae0052019d01f1a9200c200acbdb04860052018cfe90b023c4418d402f95f60b3c10687d1068e214c06d86308047407c1e1800110fe110c50c8a1113ca35247f48609032e008c50a87570b56090c22186c7115219f404585811ae20c6c05680be804721fc0478e428007003c0008149001621fc3af84430786407c0018757149228545138fe9032235246a08bdb0b02293c18d925b0f5e0652001c14901f6090c001830d17b6005669e800c80233b5405e85c6801b407c064826506ce02ca001ca19142a16ac0bf811d05250006001802319e6004400680e702120004085874102d603fc4298855031200bc00a811a805f0dec1878217006a08a42978be6802b004407f81090002042c1bd816b10aa1d04429818900460e5400680e700161bdc00186ab08860cec00a8f5513862c7455882d104a2161c154810d0c06069200ac0ff02d621541f7818902121d04003802f0029008e008800d01ca04a41888030802b03fc1ca81090e82110c19d801501d20482006c02304860044084800102161d0400186ab088633cc0b580ff10a621543398189001a046c5ed8d030236215408588530312002c37b815b248e0024153824d03fa2cec46688e90101003667980ff10aa0fbc1ca874108860cec1c2818f06ae2e5c2b780db041a270c30181670e4e003436384f301e5008e00880e50622008c018c261002204240018c2f16020482011c0110002042c1bd810901ca2ee400586f7000605ac07f885310aa2a843f7812b10aa062433982430e821aac221800d01e6182c01185330106230447288d710860204234907a80472cec364857d0b4613dc1528555127d003630681c50bd90006001800d19e60034008800106f2039c0848741000605ac07f88530ce6183c829811b042e349c5f3400d802200040738109000604a415b811b228630bc09040018006008c679801101fe05ac005802301f604243a080030062007408d8b0b10a60c3c0c4840d1a06003407985ff00022b8476a81a5014e19ac00940018d560004126802f8afa0532011c01101ca000c0e380110212183c018811b1c2203fc4388b7d071600ba008c0230006004400e837906f600c44f9402380220074001837b012a008c67980d68047004404a803306f20b14008801d0836000c829818f0046016434884e10a7217b424d85c10c8617dc63f40958022007400183790062060a040c2a506022072019c01106f60de400e800304c200cc04080d113f10206008801d00660dec00182c50836098482989f5000e0592023c5011e4d00ce008801d000614047938182802b0fbc1ca8443067600cc4e18ab10f2a0052003c10509e213042b58006802b09a491d8015090204f46c7401b8fb202ec42940118006006c0238011143a2f346798a77061e02f476a8d3b203e2f6c1868df6808f) (ReplayFast.packedGroup 6 0x1bdc003810902d6214c585867307de1d043558015021603c4307835d1e1617ca00ac001022205f458583ff03121d0430180d30036007400a82fd078e08641548338803b180c0c4858d0b0e205c22285551331006e72281a510460b7200ac18900b60c6c46f89410b0231143db86c8800f000429880050002005480f8007147e28244c183cb13aa099406482ff0eb2263c1b38b3b1039001e80f87d90e822c2c00383cb001f2e8c54f8557131e422459d83bb1f06003a003c001203e019419d86ab13fe001c83880c900ae011a00ac24300161bdc00280010786407c00a8a3f145e0f2c132908901a23bdc1a589f3062623340fe805e802b407c121833b0d561f643a08b0b10a619cc793800707962e8c54f8557131e42241dd800f92a63df2003cb0b00020f0c4f480c9210e006a002c00f000a001c009c00102ae072a003c00f00020154002901f189e02846a4867d00622f6c4008a12800b001c0008055001e11bc00980050222040c0ac816b203620047c1907502ea1be4425400584860004002839518a21d24000839300aa0cec896901f0fb22c2c61b87af07de0d5410682750e4e208c69d88df1002017451d401388de000402a800f00260444081810902b205ac085901b10020e340b18cfd0e8205d42998113112226ac0224013800200141ca8c5100020154896901f0e821ebc0098a3b13de24a44c988230775004e5858c370312407c6a48051100200ca003c01501f6000402a800f00260444081810902d6039c3a08b0b10a617ec08983ff080219ec2c0853302ea38d4003401381e200940008055003a44b43d787b1002628ec6e18a491f0616844c9401380024b04009812310aa214c1f7867306ba3c2c2fa4025803a000402a912d203e1ebc0128a3b1b863e0c42985751325009603580138002004a00ec00113fe318450240158002003c83783ef10aa05ac6e1801398c2394a002c001000a04b4084400580020f0c9638a2a80071404278809b0509000600280030d6a0002002c0150009001e4d182fb06350016003801d01ce03fc002811b061e0c345ed80251daa1704013810b02b6180c03381f503de06942448012804f001c00e80e701fe001408d8bdb061a1d640128ed50b02170403281290002002c00181c70c1e2e94079804d0bfe0e3c0d2831b05f607d40528b19012609442cc80c509ea083408b8c890a262c12012c007003a039c07f800502362f6c186875900ca04a400080030886007c01280f321b6042c0ad803f248e07d401d8bed11de0f52002c001000e007407380ff0252002c00180050836042c00c80f30c1600fc30081670342036c66c835d047223e401684e502722f8a00ec0070002000c07f800b10fe046c187877f01e61d5c1868bdb0bfe007476a81a515d20e3c2c0853306362244013810b02b60a9c7fe40278efe03cc3af824301f6183c02c80890cde010401a925b098a13ec0558121093e1bcc053401d800e0004001800b0efe03cc2ff80ff10fe046c3ab8bdb061a0c3c3af86ab13960fbc09580250216056c7fe81ed076600bc3e88853049a2cec364857d010e13da003c007002b00741bc800110fe002a003c027002a001c0de803700a70c3c69d901f00d100de84389e4804f0004001800b002a007c86d80070a021bdc35584430786407c01389f914a6288c51a80d3248e0d941878d3d019209941d988c3069606dc01488cd020207f406d81d103a617d41a184e507de03641d54027a1b60f0c000800b00061aac22180370aba009c1868bdb1a7a032400688c306ce1604421885304d61b2440e87950f32014c039802913ea06ac058407393d6328c5f5836480a7279c0148a2680770d9c2c08f2510a5009e0648026806f436c80f80030d56110c12180370eae28544f58ca3061e033c06482651186014c4218106806f090c22180c920e2009c1868bdb0019009e83888c3108624c41e189e501a6040401380df030e2cc434140158002002c5d28037000e00545298a23061e02f469d83c3203e016c20c8921117e170432185ff0bb62e7c2ee848919fe210403f40158002000c0058ba50076019405e8ed5203e259400a806997b60c34008401592ca407c20c88bf00b6248450a85ff0b82190c74f85dd0bb62e7c00a403b807a00ea02cc60f00ea0c22027c0c920662f6c186880b1e9e160201eced501922f6c1868580807705241c5860f142a170432185ff0bba2e7c41880c5143e1e5408c89e1040100de0018001000e00dc1e18a35004a288a01bc0070006000400f800b0c1e0544272814b0392139c17780350aba071c16080ef01b6019401b803b004a0c345f38a2713fa03241b3858110a609ac7928247103900ee0a884e7003e2844926832b0e2602bc8d04037803e3ec401285ff142900d61c5875f060e08aa017c75f07da325493e8cb3193235b2012c60f02a2052c27284e701de0724177841d0516493417a83a8800f0004001800b000a001c84389f907863b542e08643017a20d441883d307a21e6400c805b0832436c49088bf1b42176c00accff064a013a003c0010006002c002887f06761aac221801f0786005486d802501a641c406488c3005227f4507841b004e001c05d8d71141500a606984ef0c01009e461884310a6215c080818506cd009680f855d0d56294c5138a010836034c8388265000e)) (q (ReplayFast.packedGroup 5 0x290409f84130fe605b4738857b1625000e0008015142614c406488c3078628940018d3b001600141308a4517b60c34006836700661604121826b147615bc27c909d146e1e543cc802903320fac4f4401580020f0c512801502a6421c74f85c110622e7c4f483b30f2a29040028063000201c4522901907ea28ea00ac00104c2291429883c3144a03244618265000634ec0058005000e28dc00789e90fce004c4ff8889026a00a2009c261000a0264316400f818618bc21681ae800f001400c800a8007000418883150626209480f826520e20d2c20c8777117e000c0a98e9f01720c9424385e080070c541898001062228941878a1320e2407c132834b0eee120c4128003064a001c61685dd13d2011c0ae400780020c445128823061e284c18a831320e2407c132834b0eee120c0018825000a20bc896801f008e28dc01589e88007000400588351a6218dc3268a41000628ea002c0050002001c541800b001e04243a082610b82006c00a80210dee046c1878af715c2209c00e83b501ca104c0098025071e19040798c2d0c1a042c07582ee804b003c002801b0002001c541800b0dee042408d830f04c2170457b8ae1104e00741da80e5078e1bbc7228741127e20e41a58b19119a07f48ce8c1307de01b200ec6ef061e1d044ac83cf066603343cf8565138e092a007c01b001e001200dc001000e2a0c00586f7000a09840888a3f14260c3c05e8d3b203e0d2c4838153018201842ff80cd08f5004e000810f0289001e002801302121d0400382610b820054000800b00422edc087869300360ecc1da80e5086241341d58f7b2166319c097819305121e2411a85ef0bea01bc24a86d50d9e15b200dc0050002004c084874104c2170400a8bb7021e1a4c005801b01ca10c4826806d18ce114407b820d04ea1c9c41184c51ffa17c4307810a80370004002801302121d0400382610b8200545db810f0eda14c400586f7062236fc225812515c23ff4199810b019a0b8c0dc8564802b04240028169029a051c38e80ca80270014003800fa0460982003c005000204441e18a25009210c41308bb7021e1a4c84390b303ca0c244f440058002001c541800b0dee001407f8a77148a288c3a083cb061e0f3c41a89591a76407c54f8b630f5e00541a5831b1a0623342c081fd042e05c47c14005800e00143558013003a001c009801b0796000454187d90e8232040078b0a803b000451f8a13078600f403c401b933e2872003c0050002001c07f8a4500160f2c41a83c30c6e2a7c51a879522e6190c13483e7090a000e2808003012219744ae82031b2d00560ff890102aa0c6a003c0050016) (ReplayFast.packedGroup 4 0x363ac875701ce439407940078676000c00081110a62002c00287191002003400980e705fe001c76a82ab0b8214cc2c0856911222bfc6ef800f034a005c1e3831b071e19046168042802f000429880070006044415588011daa14cc448833b000a002c006801301ce0bfc38c856915fe377c00781a51182115400c80f305be489a007c5ff0c06010a003c00100060444002800b001a004c07382ff000e03cc007810b0726034c79c8b73070500562cb844a802301c407f400d8002044400280e502622b4c63e40038022003400183cb106a2a7c00a864304c100563ca8637000a005c8b986430109004600a800d00060f2c000853100161bdc0028719106a004431b8a9f18c202343ca91a10162028200bca23029e28d200ac00d0002213c39480030a62260a009c913150a334c01c400d801a408c001401180060f2c0008531106a192480f89d510020042006c261000a000c1e5800100160f0c54f879521ce005c009800f072606fc0578a7b195e27d4003929510c2293c411802a8007000400280030eb21d5c4ff8a37002a284c0068153078628940278a45173e028c520400d800209845228015142600140018757146e1d644ff8149003e023c51d81911481000e00080050a62002c1e18a25002a284c001815300a620c45cf8a450f2a))) (q (q (ReplayFast.packedGroup 3 0x1400085310016000c00680ff01ce0af4130800901e60e3c2ff8111000e046c1878e450b82209c4ac8ee512a6042c02c81030c72068c0ed400f8006046c1878001022214c400586f7000a1c640728177024e0ed400a4009800214c40018111000e046c1878e45001a03fc13085c1104e001400586f70eba137c5d28ccf0e6a042c0ad8121041a30b40ec86f117ce190400480dd13750036003800300160014427800d0eb21d5c07380f302921dfc011400d8006001c08d800102220ff418780050a62002c72284dd061a21541a787d106ce0834167831b0e6e03cc25485a7098a17fc27b40078006001400680070021) (ReplayFast.packedGroup 2 0x2c6400987d70b423e0a009c2d901da038447d40118636251412180010222001438c893f1fc604ec65585770fe1003e001800d01fe0984000800901e60e3c2988111000e046c1878e450b82209c00586f701ce003c00883c706962334009812106320df40254013800a0af400087f301aa0f5c5678d6c8023)) (q (ReplayFast.packedGroup 1 0x39c07981490efe070a000c003001a03fc13085c1000e046c1878001022214c400586f7104e391400480f3071e003c2df82d900221bc418c837d0d5a) (ReplayFast.packedGroup 0 0x6002c002800d01fe098400087590eae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2311546 : (runProg 6 (evenMask 217) (s2311546,get4 s2311546 0) p2311546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h26 h42 h56 h58 h59 h60 h61 h64 h107 h122 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2311546 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2853 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z875,Z4036,Z875,Z875⟩,Z1544,(R u42 Z2238 42)⟩,⟨⟨(R u7 Z297 7),Z3319,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1032,Z1639,Z2398⟩,⟨⟨(R Z550 u140 140),Z3613,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1184,Z1827,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z700 7),Z3946,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u60 Z1394 60),(R u7 Z1978 7),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2926 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z4075,Z919,Z919⟩,Z1564,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3378,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1069 6),Z1696,Z2422⟩,⟨⟨Z580,Z3670,Z580,Z580⟩,(R u26 Z1270 26),Z1852,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z739,Z3968,Z739,Z739⟩,(R (R Z1454 u61 61) u157 157),(R u56 Z2017 56),Z2759⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3198,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z950,Z4097,Z950,Z950⟩,Z1586,(R u42 Z2334 42)⟩,⟨⟨(R u65 Z405 65),Z3469,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,(R Z1744 u106 106),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3817,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1339,(R Z1901 u69 69),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨Z777,Z3990,Z777,Z777⟩,(R u26 Z1488 26),(R u57 (R u42 Z2070 42) 57),Z2788⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3257,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z4140,Z990,Z990⟩,Z1621,Z2363⟩,⟨⟨Z486,Z3522,Z486,Z486⟩,(R u71 Z1148 71),(R u107 Z1783 107),Z2487⟩,⟨⟨(R u70 Z664 70),Z3914,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1376 26),(R u70 Z1944 70),Z2683⟩,⟨⟨(R u1 Z811 1),Z4014,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1522,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u56 Z2815 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2857 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z896 u90 90),Z4042,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1549,(R u60 Z2242 60)⟩,⟨⟨(R u71 Z303 71),Z3323,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1039,(R u1 Z1649 1),(R u107 Z2409 107)⟩,⟨⟨Z556,Z3641,Z556,Z556⟩,Z1200,Z1832,(R u122 Z2578 122)⟩,⟨⟨(R u7 Z706 7),Z3952,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,(R u71 Z1994 71),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 (R u121 Z2977 121) 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,Z4081,Z926,Z926⟩,Z1569,Z2311⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3385,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1076 6),(R u42 Z1704 42),Z2432⟩,⟨⟨(R Z601 u5 5),Z3743,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1280 26),(R Z1875 u5 5),Z2627⟩,⟨⟨Z749,Z3976,Z749,Z749⟩,(R (R Z1476 u89 89) u125 125),(R u56 Z2025 56),(R u56 Z2764 56)⟩⟩,⟨⟨⟨Z188,(R u122 Z3203 122),Z188,Z188⟩,⟨Z958,Z4105,Z958,Z958⟩,Z1595,Z2339⟩,⟨⟨(R u42 Z425 42),Z3488,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1120 7),Z1752,Z2467⟩,⟨⟨(R u6 Z635 6),Z3825,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1914 6),(R u60 Z2656 60)⟩,⟨⟨Z786,Z3998,Z786,Z786⟩,(R u26 Z1493 26),(R u57 Z2083 57),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3261 u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4146,Z998,Z998⟩,Z1626,(R Z2376 u106 106)⟩,⟨⟨Z503,Z3547,Z503,Z503⟩,(R u71 Z1155 71),Z1795,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z673 70),Z3926,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1380,(R u70 Z1950 70),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u65 Z830 65),Z4019,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1530 u90 90),(R u107 Z2205 107),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z2869 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z4063,Z902,Z902⟩,Z1555,(R u107 Z2258 107)⟩,⟨⟨(R u71 Z311 71),Z3351,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1048,(R u1 Z1656 1),(R u107 Z2413 107)⟩,⟨⟨Z563,Z3647,Z563,Z563⟩,(R u57 (R u26 Z1223 26) 57),Z1839,Z2583⟩,⟨⟨(R u71 Z721 71),Z3956,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1425 u90 90) u124 124),(R u71 Z2002 71),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,Z4085,Z933,Z933⟩,Z1573,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z376 1),Z3422,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1091 70),(R Z1716 u2 2),Z2439⟩,⟨⟨Z610,Z3752,Z610,Z610⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1883,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z758,Z3980,Z758,Z758⟩,(R (R Z1480 u89 89) u125 125),Z2039,(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3231,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z973 u148 148),Z4111,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1611 u64 64) u160 160),Z2343⟩,⟨⟨(R u42 Z434 42),Z3498,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u7 Z1127 7),(R Z1771 u43 43),Z2474⟩,⟨⟨(R u6 Z644 6),Z3897,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1356,(R u6 Z1921 6),(R u60 Z2661 60)⟩,⟨⟨Z792,Z4002,Z792,Z792⟩,(R u26 Z1499 26),(R u42 Z2124 42),Z2806⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3300,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z4152,Z1002,Z1002⟩,Z1631,(R Z2381 u106 106)⟩,⟨⟨(R u107 Z510 107),Z3602,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u56 Z1167 56),Z1804,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z679 70),Z3938,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1386 26),(R u7 Z1962 7),Z2706⟩,⟨⟨Z849,Z4025,Z849,Z849⟩,Z1535,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,Z4069,Z909,Z909⟩,Z1560,Z2278⟩,⟨⟨Z315,Z3372,Z315,Z315⟩,Z1057,(R u65 Z1679 65),Z2418⟩,⟨⟨Z576,Z3663,Z576,Z576⟩,(R u57 Z1231 57),Z1848,Z2594⟩,⟨⟨(R u71 Z729 71),Z3964,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1439,Z2011,(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z4093,Z942,Z942⟩,Z1579,(R u42 Z2330 42)⟩,⟨⟨(R u1 Z385 1),Z3441,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1099 70),Z1731,Z2450⟩,⟨⟨Z618,Z3767,Z618,Z618⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1890,Z2647⟩,⟨⟨Z768,Z3986,Z768,Z768⟩,Z1484,(R Z2060 u120 120),Z2784⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z980,Z4134,Z980,Z980⟩,Z1615,Z2353⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3506,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u71 Z1139 71),Z1775,Z2483⟩,⟨⟨(R u6 Z651 6),Z3904,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1935 70),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u1 Z802 1),Z4006,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1510,(R u42 Z2135 42),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z3315 u120 120) u124 124),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1022,Z4160,Z1022,Z1022⟩,Z1635,Z2386⟩,⟨⟨Z521,Z3609,Z521,Z521⟩,Z1174,(R Z1821 u164 164),Z2547⟩,⟨⟨(R u7 Z691 7),Z3942,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u60 (R u26 Z1390 26) 60),(R u7 Z1973 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u26 Z860 26),Z4031,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1539,(R u42 Z2234 42),Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2854 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z878,Z4039,Z878,Z878⟩,Z1545,(R u60 (R u42 Z2239 42) 60)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3320,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1034,Z1640,(R Z2404 u43 43)⟩,⟨⟨(R Z551 u140 140),Z3632,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1190,Z1828,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z701 7),Z3949,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u60 Z1395 60),(R u71 Z1988 71),Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,Z4076,Z921,Z921⟩,Z1565,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3380,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1071 6),(R u42 Z1698 42),Z2424⟩,⟨⟨Z583,Z3689,Z583,Z583⟩,(R u26 Z1274 26),Z1860,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z743,Z3969,Z743,Z743⟩,Z1457,(R u56 Z2019 56),Z2760⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3200,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z951,Z4100,Z951,Z951⟩,Z1587,(R u42 Z2335 42)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3470,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1113 7),(R Z1745 u106 106),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),Z3818,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R Z1902 u69 69),(R u56 Z2653 56)⟩,⟨⟨Z778,Z3991,Z778,Z778⟩,Z1490,(R u57 (R u42 Z2072 42) 57),Z2796⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3258 u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z992,Z4141,Z992,Z992⟩,Z1622,Z2365⟩,⟨⟨(R Z496 u43 43),Z3524,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u71 Z1150 71),Z1784,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z667 70),Z3916,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1377 26),(R u70 Z1946 70),Z2689⟩,⟨⟨(R Z814 u145 145),Z4015,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1523,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u56 Z2860 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z897 u90 90),Z4043,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1550,(R u60 Z2243 60)⟩,⟨⟨(R u71 Z308 71),Z3325,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1041,(R u1 Z1650 1),Z2410⟩,⟨⟨Z559,Z3642,Z559,Z559⟩,(R Z1212 u120 120),Z1833,Z2579⟩,⟨⟨(R u71 Z714 71),Z3953,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1418,(R u71 Z1997 71),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z88,(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124),Z88,Z88⟩,⟨Z928,Z4082,Z928,Z928⟩,Z1570,Z2317⟩,⟨⟨Z368,Z3386,Z368,Z368⟩,(R u6 Z1077 6),Z1705,Z2435⟩,⟨⟨(R Z602 u5 5),Z3746,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1281 26),Z1879,Z2630⟩,⟨⟨Z751,Z3977,Z751,Z751⟩,(R (R Z1477 u89 89) u125 125),(R u56 Z2028 56),(R u56 Z2765 56)⟩⟩,⟨⟨⟨Z189,Z3204,Z189,Z189⟩,⟨Z963,Z4106,Z963,Z963⟩,Z1601,(R u42 Z2340 42)⟩,⟨⟨(R u42 Z428 42),Z3489,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u7 Z1122 7),Z1758,Z2469⟩,⟨⟨(R u6 Z638 6),Z3854,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1915 6),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z787,Z3999,Z787,Z787⟩,(R u26 Z1494 26),(R u42 Z2119 42),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3263 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4147,Z999,Z999⟩,Z1627,(R Z2377 u106 106)⟩,⟨⟨(R u107 Z504 107),Z3550,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u71 Z1156 71),Z1799,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z674 70),Z3928,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1382 60),(R u70 Z1951 70),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4020,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1532 u90 90),(R u107 Z2214 107),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z2871 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z4064,Z903,Z903⟩,Z1557,Z2267⟩,⟨⟨(R u71 Z312 71),Z3352,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1051 u69 69),(R Z1661 u161 161),(R u107 Z2414 107)⟩,⟨⟨Z569,Z3649,Z569,Z569⟩,(R u57 (R u26 Z1225 26) 57),Z1845,(R u122 Z2585 122)⟩,⟨⟨(R u71 Z723 71),Z3961,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1427 u90 90) u124 124),(R u71 Z2003 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z4088,Z935,Z935⟩,Z1575,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3424,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1093 70),Z1720,Z2440⟩,⟨⟨Z612,Z3754,Z612,Z612⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1884,(R Z2643 u113 113)⟩,⟨⟨Z760,Z3981,Z760,Z760⟩,Z1481,Z2042,Z2770⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u148 148),Z4112,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2345⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3500,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u7 Z1129 7),(R Z1772 u43 43),Z2476⟩,⟨⟨(R u6 Z647 6),Z3898,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1365,(R u6 Z1923 6),(R u60 Z2662 60)⟩,⟨⟨(R u1 Z795 1),Z4003,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1500 26),(R u42 Z2126 42),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3306,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4153,Z1003,Z1003⟩,Z1632,Z2382⟩,⟨⟨(R u107 Z513 107),Z3603,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1168,Z1806,(R u57 Z2506 57)⟩,⟨⟨Z682,Z3939,Z682,Z682⟩,(R u26 Z1387 26),(R u7 Z1965 7),Z2707⟩,⟨⟨(R u26 Z854 26),Z4026,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1536,(R (R u107 Z2221 107) u123 123),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z4070,Z911,Z911⟩,Z1561,Z2280⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3373,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1063 6),(R (R Z1687 u105 105) u113 113),(R u107 Z2419 107)⟩,⟨⟨Z577,Z3665,Z577,Z577⟩,(R u57 Z1232 57),Z1849,Z2607⟩,⟨⟨(R u71 Z730 71),Z3965,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1450 u61 61) u157 157),Z2013,(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 Z3195 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z4094,Z945,Z945⟩,Z1581,Z2331⟩,⟨⟨(R Z391 u137 137),Z3443,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1100 70),(R Z1741 u106 106),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z619,Z3773,Z619,Z619⟩,Z1322,Z1892,(R u56 Z2648 56)⟩,⟨⟨Z771,Z3987,Z771,Z771⟩,Z1485,(R Z2061 u120 120),Z2785⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3245,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨Z981,Z4135,Z981,Z981⟩,Z1616,Z2357⟩,⟨⟨Z474,Z3517,Z474,Z474⟩,(R u71 Z1142 71),(R u107 Z1777 107),Z2484⟩,⟨⟨(R u6 Z653 6),Z3906,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1373 u123 123),(R u70 Z1938 70),(R u60 Z2667 60)⟩,⟨⟨(R u1 Z804 1),Z4011,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1511,(R (R (R u42 Z2138 42) u58 58) u170 170),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3316 u120 120) u124 124),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1025 u5 5),Z4161,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,Z2390⟩,⟨⟨Z527,Z3610,Z527,Z527⟩,(R u56 Z1176 56),(R Z1823 u164 164),Z2548⟩,⟨⟨(R u7 Z694 7),Z3943,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u60 (R u26 Z1391 26) 60),(R u7 Z1974 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u26 Z863 26),Z4033,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1540,(R u60 (R u42 Z2235 42) 60),Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z2855 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,Z4040,Z884,Z884⟩,Z1546,(R u60 Z2240 60)⟩,⟨⟨(R u71 Z301 71),Z3321,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1035,(R u1 Z1644 1),(R Z2407 u43 43)⟩,⟨⟨(R Z552 u140 140),Z3633,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1191,Z1830,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z703 7),Z3950,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1406,(R u71 Z1991 71),Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z924,Z4077,Z924,Z924⟩,Z1566,Z2304⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3382,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1073 6),Z1699,(R u107 Z2425 107)⟩,⟨⟨Z596,Z3690,Z596,Z596⟩,(R u26 Z1275 26),Z1869,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z745,Z3970,Z745,Z745⟩,Z1462,Z2022,Z2761⟩⟩,⟨⟨⟨(R Z164 u2 2),(R u122 Z3201 122),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z952,Z4101,Z952,Z952⟩,Z1589,(R u42 Z2336 42)⟩,⟨⟨Z421,Z3471,Z421,Z421⟩,(R u7 Z1116 7),Z1746,Z2462⟩,⟨⟨(R Z632 u69 69),Z3820,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1345 u59 59) u155 155),Z1905,(R u56 Z2654 56)⟩,⟨⟨Z781,Z3992,Z781,Z781⟩,Z1491,(R u57 (R u42 Z2074 42) 57),Z2797⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3259 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z993,Z4142,Z993,Z993⟩,Z1623,Z2369⟩,⟨⟨(R Z500 u43 43),Z3545,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u71 Z1152 71),(R u107 Z1786 107),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z668 70),Z3922,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1378 26),(R u70 Z1947 70),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u65 Z821 65),Z4017,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1528 u90 90),(R u107 Z2201 107),Z2818⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u56 Z2862 56),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z898,Z4046,Z898,Z898⟩,Z1552,(R u107 Z2254 107)⟩,⟨⟨(R u71 Z309 71),Z3327,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1043,(R u1 Z1653 1),Z2411⟩,⟨⟨Z560,Z3644,Z560,Z560⟩,(R Z1213 u120 120),Z1835,(R u122 Z2581 122)⟩,⟨⟨(R u71 Z717 71),Z3954,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1423 u90 90) u124 124),(R u71 Z1999 71),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z4083,Z929,Z929⟩,Z1571,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3388,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1086 70),(R u42 Z1707 42),Z2436⟩,⟨⟨(R Z606 u5 5),Z3749,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u26 Z1283 26),Z1880,Z2639⟩,⟨⟨Z752,Z3978,Z752,Z752⟩,(R Z1478 u125 125),Z2033,(R u56 Z2766 56)⟩⟩,⟨⟨⟨Z190,(R Z3208 u125 125),Z190,Z190⟩,⟨Z964,Z4107,Z964,Z964⟩,(R (R Z1609 u64 64) u160 160),(R u42 Z2341 42)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3491,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u7 Z1124 7),(R Z1768 u43 43),Z2470⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1353,(R u6 Z1918 6),(R u56 Z2659 56)⟩,⟨⟨Z789,Z4000,Z789,Z789⟩,Z1496,(R u42 Z2121 42),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3293,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4148,Z1000,Z1000⟩,Z1628,(R Z2378 u106 106)⟩,⟨⟨Z506,Z3598,Z506,Z506⟩,Z1158,Z1800,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z676 70),Z3930,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1384 60),Z1952,Z2700⟩,⟨⟨Z845,Z4023,Z845,Z845⟩,(R Z1533 u90 90),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z2875 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z4065,Z905,Z905⟩,Z1558,(R (R Z2275 u106 106) u124 124)⟩,⟨⟨(R u71 Z313 71),Z3353,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1053 u69 69),(R u65 Z1670 65),(R u107 Z2415 107)⟩,⟨⟨Z574,Z3651,Z574,Z574⟩,(R u57 (R u26 Z1226 26) 57),Z1846,(R u122 Z2587 122)⟩,⟨⟨(R u71 Z726 71),Z3962,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,(R u71 Z2004 71),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4089,Z937,Z937⟩,Z1576,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3425,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1095 70),Z1722,Z2442⟩,⟨⟨Z613,Z3756,Z613,Z613⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1886,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z761,Z3982,Z761,Z761⟩,(R u26 Z1482 26),Z2048,Z2771⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u148 148),Z4132,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1613 u64 64) u160 160),(R u42 Z2346 42)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3501,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u7 Z1130 7),Z1773,Z2478⟩,⟨⟨(R u6 Z648 6),Z3901,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1924 6),Z2663⟩,⟨⟨(R u1 Z798 1),Z4004,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1505,(R u42 Z2130 42),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3311 u120 120) u124 124),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4156,Z1004,Z1004⟩,Z1633,Z2384⟩,⟨⟨(R u107 Z516 107),Z3606,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u56 Z1170 56),Z1812,Z2511⟩,⟨⟨Z686,Z3940,Z686,Z686⟩,(R u60 (R u26 Z1388 26) 60),(R u7 Z1967 7),Z2712⟩,⟨⟨(R u26 Z856 26),Z4027,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1537,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z4071,Z913,Z913⟩,Z1562,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3375,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1065 6),Z1693,(R u107 Z2420 107)⟩,⟨⟨Z578,Z3666,Z578,Z578⟩,(R u57 Z1234 57),Z1850,Z2610⟩,⟨⟨(R u71 Z732 71),Z3966,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1451 u61 61) u157 157),(R u56 Z2014 56),(R u56 Z2757 56)⟩⟩,⟨⟨⟨Z141,(R u122 Z3196 122),Z141,Z141⟩,⟨Z947,Z4095,Z947,Z947⟩,Z1584,Z2332⟩,⟨⟨(R u65 Z396 65),Z3445,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),Z1742,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z622,Z3811,Z622,Z622⟩,Z1333,Z1895,(R u60 Z2649 60)⟩,⟨⟨Z772,Z3988,Z772,Z772⟩,(R u26 Z1486 26),(R Z2062 u120 120),Z2786⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3246,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,Z4138,Z984,Z984⟩,Z1617,Z2358⟩,⟨⟨Z477,Z3519,Z477,Z477⟩,(R u71 Z1144 71),Z1778,Z2485⟩,⟨⟨(R Z656 u142 142),Z3910,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1940 70),Z2676⟩,⟨⟨(R u1 Z806 1),Z4012,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,(R (R (R u42 Z2140 42) u58 58) u170 170),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3317,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z4167,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2392⟩,⟨⟨Z532,Z3611,Z532,Z532⟩,(R u56 Z1178 56),(R Z1824 u164 164),Z2551⟩,⟨⟨(R u7 Z695 7),Z3944,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1392,(R u7 Z1976 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z868 u2 2),Z4034,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1541,(R u42 Z2236 42),Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2856 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z892 u90 90),Z4041,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1547,Z2241⟩,⟨⟨(R u71 Z302 71),Z3322,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1037,(R u1 Z1647 1),(R Z2408 u43 43)⟩,⟨⟨(R Z553 u140 140),Z3635,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1194,Z1831,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z704 7),Z3951,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1407,(R u71 Z1993 71),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z4078,Z925,Z925⟩,Z1567,Z2306⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3384,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1074 6),(R u42 Z1701 42),(R u107 Z2427 107)⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,(R u26 Z1277 26),(R Z1874 u5 5),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z746,Z3975,Z746,Z746⟩,Z1468,(R u56 Z2023 56),Z2762⟩⟩,⟨⟨⟨Z187,(R u122 Z3202 122),Z187,Z187⟩,⟨Z957,Z4104,Z957,Z957⟩,Z1590,Z2337⟩,⟨⟨(R u26 Z424 26),Z3472,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1118 7),Z1749,Z2464⟩,⟨⟨Z633,Z3823,Z633,Z633⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1912 6),(R u60 Z2655 60)⟩,⟨⟨Z784,Z3997,Z784,Z784⟩,(R u26 Z1492 26),(R u57 Z2081 57),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3260 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z995,Z4145,Z995,Z995⟩,Z1624,Z2371⟩,⟨⟨Z501,Z3546,Z501,Z501⟩,(R u71 Z1153 71),(R u107 Z1789 107),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z670 70),Z3924,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u60 (R u26 Z1379 26) 60),(R u70 Z1949 70),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u65 Z824 65),Z4018,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1529 u90 90),(R u107 Z2203 107),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z2863 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z4047,Z900,Z900⟩,Z1553,(R u107 Z2256 107)⟩,⟨⟨(R u71 Z310 71),Z3328,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1045,(R u1 Z1655 1),Z2412⟩,⟨⟨Z562,Z3645,Z562,Z562⟩,(R u57 (R u26 Z1220 26) 57),Z1837,(R u122 Z2582 122)⟩,⟨⟨(R u71 Z720 71),Z3955,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1424 u90 90) u124 124),(R u71 Z2000 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3178,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4084,Z931,Z931⟩,Z1572,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3390,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1089 70),(R u42 Z1710 42),Z2437⟩,⟨⟨Z609,Z3750,Z609,Z609⟩,(R u26 Z1286 26),Z1881,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z755,Z3979,Z755,Z755⟩,(R (R Z1479 u89 89) u125 125),Z2038,(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3211,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z972 u148 148),Z4108,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R u42 Z2342 42)⟩,⟨⟨(R u26 Z433 26),Z3495,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u7 Z1126 7),Z1769,Z2473⟩,⟨⟨(R u6 Z642 6),Z3868,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1354,(R u6 Z1920 6),(R u56 Z2660 56)⟩,⟨⟨Z790,Z4001,Z790,Z790⟩,Z1497,(R u42 Z2122 42),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3294,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4151,Z1001,Z1001⟩,Z1629,(R Z2380 u106 106)⟩,⟨⟨(R u107 Z507 107),Z3599,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1163,Z1803,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z677 70),Z3936,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u60 Z1385 60),Z1958,Z2704⟩,⟨⟨(R u26 Z847 26),Z4024,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1534,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z4068,Z907,Z907⟩,Z1559,Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3355,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1054 u69 69),(R u65 Z1673 65),Z2416⟩,⟨⟨Z575,Z3661,Z575,Z575⟩,(R u57 Z1229 57),Z1847,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z727 71),Z3963,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,Z2005,(R u56 Z2754 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,Z4090,Z939,Z939⟩,Z1578,Z2329⟩,⟨⟨(R u1 Z383 1),Z3427,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1097 70),Z1725,Z2444⟩,⟨⟨Z616,Z3757,Z616,Z616⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1889,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z763,Z3985,Z763,Z763⟩,Z1483,Z2059,Z2778⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u148 148),Z4133,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1614,(R u42 Z2348 42)⟩,⟨⟨Z448,Z3505,Z448,Z448⟩,(R Z1132 u151 151),(R u107 Z1774 107),Z2482⟩,⟨⟨(R u6 Z650 6),Z3902,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1925 6),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u1 Z800 1),Z4005,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1509,(R u42 Z2132 42),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3312 u120 120) u124 124),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1013,Z4157,Z1013,Z1013⟩,Z1634,Z2385⟩,⟨⟨(R u107 Z519 107),Z3608,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u56 Z1172 56),(R Z1820 u164 164),Z2541⟩,⟨⟨(R u7 Z688 7),Z3941,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1389 26),(R u7 Z1968 7),Z2713⟩,⟨⟨Z858,Z4030,Z858,Z858⟩,Z1538,Z2223,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z4072,Z916,Z916⟩,Z1563,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3376,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1067 6),(R u42 Z1695 42),(R u107 Z2421 107)⟩,⟨⟨Z579,Z3668,Z579,Z579⟩,(R u57 Z1235 57),Z1851,Z2613⟩,⟨⟨Z735,Z3967,Z735,Z735⟩,(R (R Z1453 u61 61) u157 157),Z2016,Z2758⟩⟩,⟨⟨⟨Z161,(R u122 Z3197 122),Z161,Z161⟩,⟨Z949,Z4096,Z949,Z949⟩,Z1585,Z2333⟩,⟨⟨(R u65 Z399 65),Z3446,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,(R Z1743 u106 106),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z625,Z3816,Z625,Z625⟩,Z1336,(R Z1900 u69 69),Z2651⟩,⟨⟨Z775,Z3989,Z775,Z775⟩,(R u26 Z1487 26),(R Z2063 u120 120),Z2787⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3247,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z4139,Z986,Z986⟩,Z1620,Z2359⟩,⟨⟨Z480,Z3521,Z480,Z480⟩,(R u71 Z1146 71),(R u107 Z1780 107),Z2486⟩,⟨⟨(R u70 Z661 70),Z3912,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u70 Z1941 70),Z2677⟩,⟨⟨(R u1 Z808 1),Z4013,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1517,(R (R (R u42 Z2141 42) u58 58) u170 170),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3318,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1028 u5 5),Z1638,Z2396⟩,⟨⟨Z534,Z3612,Z534,Z534⟩,(R u56 Z1181 56),(R Z1825 u164 164),Z2560⟩,⟨⟨(R u7 Z697 7),Z3945,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u60 Z1393 60),(R u7 Z1977 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z872,Z4035,Z872,Z872⟩,Z1543,(R u60 (R u42 Z2237 42) 60),Z2850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2311546 ok2311546)
