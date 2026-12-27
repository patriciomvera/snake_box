import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16107315312) (lf 286739) (lf 286739)) (lf 792726454291169416) (lf 6241755205) (lf 1974385)) (node (node (lf 1695903) (lf 126456722931776) (lf 1695903) (lf 1695903)) (lf 1387141674337476628) (lf 14967054551) (lf 3211529)) (node (lf 119307280490633) (lf 139100906021037) (lf 6510338079) (lf 3424599)) (node (lf 123705863954589) (lf 125907840311491) (lf 8121016393) (lf 2064389))) (node (node (node (lf 303109) (lf 131951596797976) (lf 303109) (lf 303109)) (lf 4094042157) (lf 7449862223) (lf 1153054011731607728)) (node (node (lf 84672462880915) (lf 14631469140) (lf 84672462880915) (lf 84672462880915)) (lf 3825639465) (lf 119311307448473) (lf 3227927)) (node (lf 102815008776339) (lf 4362592303) (lf 1585320401457250336) (lf 3457393)) (node (lf 11476967587) (lf 56630687883331) (lf 131407411765419) (lf 13422878792))) (node (node (node (lf 79790579942186610048679940) (lf 16912810024) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 101553901283135817486237712) (lf 139104127525053)) (node (node (lf 117110136348821) (lf 15302606948) (lf 117110136348821) (lf 117110136348821)) (lf 136902151184565) (lf 120960977551514) (lf 3375413)) (node (lf 14832345243) (lf 106115691389089) (lf 123709622460577) (lf 3441023)) (node (lf 125906229469349) (lf 8486466157489772093574) (lf 139104396091621) (lf 16107233392))) (node (node (node (lf 1679517) (lf 14228602964) (lf 1679517) (lf 1679517)) (lf 62126769446953) (lf 186922681532436) (lf 141303956250849)) (node (node (lf 963857191877664902) (lf 16913301604) (lf 963857191877664902) (lf 963857191877664902)) (lf 104466222637226) (lf 123709890928845) (lf 3547567)) (node (lf 14966595743) (lf 1597507) (lf 1892455) (lf 14227767301)) (node (lf 783718705347707014) (lf 113813212455107) (lf 7584210991) (lf 13422960712)))) (node (node (node (node (lf 1335429) (lf 2064529) (lf 1335429) (lf 1335429)) (lf 102816082665643) (lf 15906480331) (lf 141303419363565)) (node (node (lf 139273) (lf 16913006656) (lf 139273) (lf 139273)) (lf 103915996881045) (lf 123709622509781) (lf 3244301)) (node (lf 6789122479188201341064) (lf 139101174472885) (lf 123710025195727) (lf 3277149)) (node (lf 106113677893785) (lf 125908377215173) (lf 7584129097) (lf 1187975))) (node (node (node (lf 1351813) (lf 12483625000) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 16040730831) (lf 1892567)) (node (node (lf 46732801155093) (lf 15705210964) (lf 46732801155093) (lf 46732801155093)) (lf 4362543129) (lf 136904298930329) (lf 3490073)) (node (lf 837756402579759250) (lf 106115691405471) (lf 123710025179345) (lf 3408249)) (node (lf 29140078370853) (lf 113812943986883) (lf 129758144315562) (lf 14362402902))) (node (node (node (lf 7379382255801213173892) (lf 116560312827956) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702695) (lf 132506252353743) (lf 139104060407996)) (node (node (lf 7822230220957683957892) (lf 16644784248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288604825) (lf 53332555767837) (lf 3522869)) (node (lf 12684861589) (lf 141300197744801) (lf 8302034753247350751392) (lf 1089543)) (node (lf 8412526040113556504708) (lf 12101424440460528091144) (lf 139104396091565) (lf 2064519))) (node (node (node (lf 385041) (lf 15302344804) (lf 385041) (lf 385041)) (lf 106114751783081) (lf 121510330671253) (lf 1157563659344281824)) (node (node (lf 10330428900450345598996) (lf 16913317990) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104466155389082) (lf 139103322218653) (lf 3260743)) (node (lf 12819095703) (lf 13624729795) (lf 16040911047) (lf 1785989)) (node (lf 26940786663433) (lf 129206375243971) (lf 132507192090855) (lf 14362484822)))) (node (node (node (node (lf 1597575) (lf 105563317338136) (lf 1597575) (lf 1597575)) (lf 129205167038635) (lf 14832738501) (lf 141303419363505)) (node (node (lf 1187977) (lf 123158724870216) (lf 1187977) (lf 1187977)) (lf 103366241058964) (lf 123709622509769) (lf 3211535)) (node (lf 7969822190145161576584) (lf 139100905971869) (lf 1008928926708908190) (lf 3408225)) (node (lf 7084274890716363292816) (lf 8412670170696942895236) (lf 6778593321) (lf 11275395112))) (node (node (node (lf 188423) (lf 117659019165736) (lf 188423) (lf 188423)) (lf 15906250925) (lf 14966972615) (lf 17249018073)) (node (node (lf 99516071190675) (lf 14631485526) (lf 99516071190675) (lf 99516071190675)) (lf 35737953542169) (lf 9150593986187843141784) (lf 3277089)) (node (lf 2214830101) (lf 105015844126878) (lf 123710025113761) (lf 3506553)) (node (lf 95119098552483) (lf 127007486189767) (lf 139104396091627) (lf 15033491552))) (node (node (node (lf 630801) (lf 125356405981236) (lf 630801) (lf 630801)) (lf 12819226795) (lf 132506252353737) (lf 778303)) (node (node (lf 5838659603) (lf 15705309280) (lf 5838659603) (lf 5838659603)) (lf 864792845361676440) (lf 123709890977997) (lf 3506487)) (node (lf 1302559) (lf 141300197728417) (lf 9445746396616225063072) (lf 10201636888)) (node (lf 3154436131) (lf 119310502125705) (lf 9298240007368016167084) (lf 11275477032))) (node (node (node (lf 9961593105864873607174) (lf 16644522104) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 120960574849172) (lf 3195139)) (node (node (lf 88520954929301) (lf 136355548954736) (lf 88520954929301) (lf 88520954929301)) (lf 1423172670715166748) (lf 8265136760400524181660) (lf 3342673)) (node (lf 1318945) (lf 46734412161093) (lf 130857387475110) (lf 15435874309)) (node (lf 101716168335525) (lf 129207314800843) (lf 132507192058031) (lf 15033573472)))) (node (node (node (node (lf 873787397950718084) (lf 123155503644696) (lf 873787397950718084) (lf 873787397950718084)) (lf 837765199746654370) (lf 1695823) (lf 1153054011731837136)) (node (node (lf 1543675923) (lf 131954818023496) (lf 1543675923) (lf 1543675923)) (lf 170428060712982) (lf 123709622493385) (lf 3326223)) (node (lf 120407194837147) (lf 1564735) (lf 53332690051105) (lf 3457383)) (node (lf 8265006124671490523280) (lf 47833655337027) (lf 8120770601) (lf 1523847))) (node (node (node (lf 1237127) (lf 126455112319016) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 62128917192783) (lf 140754200232120)) (node (node (lf 117110136283283) (lf 15705227350) (lf 117110136283283) (lf 117110136283283)) (lf 66524816023577) (lf 122610245001371) (lf 3211559)) (node (lf 6241624093) (lf 11806208975238779568160) (lf 141302345474257) (lf 3416479)) (node (lf 125905692565667) (lf 127008023044291) (lf 130307900350669) (lf 15436144742))) (node (node (node (lf 1679505) (lf 136351522422836) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 8855446076609906933904) (lf 141304224751809)) (node (node (lf 118207768879251) (lf 126459138850916) (lf 118207768879251) (lf 118207768879251)) (lf 105016045559979) (lf 139103053766869) (lf 3408193)) (node (lf 6375858207) (lf 9445602264933595545760) (lf 15839568036) (lf 1523717)) (node (lf 96218610196643) (lf 936859236700815496) (lf 9298240007367613317292) (lf 1523857))) (node (node (node (lf 1302663) (lf 117660629778496) (lf 1302663) (lf 1302663)) (lf 8855234388183685070992) (lf 188022797295638) (lf 3416479)) (node (lf 101715094462601) (lf 139101174472891) (lf 53332690001999) (lf 3490133)) (node (lf 53330676293661) (lf 112713432342723) (lf 6913040425) (lf 16107044869)) (node (lf 101716168319113) (lf 1053962173398212802) (lf 1080995317913796782) (lf 15436226662))))) (node (node (node (node (node (lf 548883) (lf 16643981329) (lf 548883) (lf 548883)) (lf 828755251310133384) (lf 14027432139) (lf 62129856716849)) (node (node (lf 1695919) (lf 15705047104) (lf 1695919) (lf 1695919)) (lf 1387139475112755220) (lf 14564384919) (lf 3260681)) (node (lf 119309428007061) (lf 139100906021021) (lf 6376054863) (lf 3473751)) (node (lf 106113677910169) (lf 125908377182403) (lf 8121016361) (lf 2064517))) (node (node (node (lf 565253) (lf 136349643374616) (lf 565253) (lf 565253)) (lf 4094009381) (lf 14027448523) (lf 1153054011597390000)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 3825639449) (lf 136903762026649) (lf 3277079)) (node (lf 120407194820755) (lf 4362592287) (lf 1585320401323032608) (lf 3482023)) (node (lf 11476983971) (lf 56630687948871) (lf 130857723322570) (lf 14227767303))) (node (node (node (lf 79791760605864921497911300) (lf 12483723316) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 114912858317001) (lf 140754468831452)) (node (node (lf 6641530511650192507012) (lf 15436824678) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973658265) (lf 122060489179290) (lf 3391797)) (node (lf 10805813397) (lf 141300197744825) (lf 141302345441441) (lf 3473791)) (node (lf 125906229502117) (lf 8486466157489704943750) (lf 132507057823949) (lf 16643981319))) (node (node (node (lf 1679533) (lf 14362820694) (lf 1679533) (lf 1679533)) (lf 91882494582086001678942224) (lf 1531274456545656852) (lf 141303956250817)) (node (node (lf 963857191810515078) (lf 15705358438) (lf 963857191810515078) (lf 963857191810515078)) (lf 104466222637210) (lf 139103322218709) (lf 3178821)) (node (lf 10671579287) (lf 4765294659) (lf 6912794663) (lf 14228168788)) (node (lf 1035923583082487942) (lf 120410416455883) (lf 7449927759) (lf 14227767313)))) (node (node (node (node (lf 1597573) (lf 92369177608216) (lf 1597573) (lf 1597573)) (lf 129204361732267) (lf 14027432133) (lf 132507192107217)) (node (node (lf 270353) (lf 116561655005256) (lf 270353) (lf 270353)) (lf 103366442524836) (lf 119311441764553) (lf 3260685)) (node (lf 7969714099905612644488) (lf 139101174472877) (lf 123710025195679) (lf 3342685)) (node (lf 123705863938201) (lf 125908377247941) (lf 7584129065) (lf 10200743943))) (node (node (node (lf 1613957) (lf 105564391079976) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 13893198023) (lf 16644882646)) (node (node (lf 46732801187861) (lf 131955623329876) (lf 46732801187861) (lf 46732801187861)) (lf 8120705081) (lf 136903761928345) (lf 3522841)) (node (lf 981871590655615122) (lf 105565935583406) (lf 141302345490649) (lf 3424633)) (node (lf 55528894308389) (lf 118210990497987) (lf 130857655943338) (lf 1785863))) (node (node (node (lf 7379454313395251101828) (lf 117659824472116) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 123709085556937) (lf 1153060608667254972)) (node (node (lf 7822230220957885309060) (lf 2064602) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136902151184553) (lf 1567305453124812828) (lf 3359031)) (node (lf 14832345237) (lf 141300197728441) (lf 9445746397716005191840) (lf 1187845)) (node (lf 8412526040113757855876) (lf 114912455614661) (lf 139104127590605) (lf 10200743953))) (node (node (node (lf 647185) (lf 15436562534) (lf 647185) (lf 647185)) (lf 132503030849705) (lf 120960776315076) (lf 1157563659344150720)) (node (node (lf 10330428896601853558792) (lf 16108044400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1548349) (lf 139103053717709) (lf 3457353)) (node (lf 14966579351) (lf 111063963566275) (lf 16040911015) (lf 15033475168)) (node (lf 3288670247) (lf 129207314784459) (lf 132507192090831) (lf 1785873)))) (node (node (node (node (lf 1335443) (lf 116558433779736) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 15906480325) (lf 141303419347153)) (node (node (lf 1319057) (lf 125357748158536) (lf 1319057) (lf 1319057)) (lf 846777897163456660) (lf 123709622509721) (lf 3244303)) (node (lf 7969822190145161560200) (lf 7084401006900703232156) (lf 1008928926440472734) (lf 3440993)) (node (lf 8264866511433774596240) (lf 8412670172895966150788) (lf 8121098313) (lf 12080021511))) (node (node (node (lf 319495) (lf 14631108648) (lf 319495) (lf 319495)) (lf 12684992677) (lf 16040714439) (lf 17249018041)) (node (node (lf 117108257235091) (lf 123159664394326) (lf 117108257235091) (lf 117108257235091)) (lf 66524816023605) (lf 122610379350219) (lf 3293473)) (node (lf 6241394717) (lf 1581121) (lf 141302345490593) (lf 3539321)) (node (lf 99517145063587) (lf 127008023060679) (lf 132507057873101) (lf 15301640199))) (node (node (node (lf 9887797121271134814212) (lf 126455917625396) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 8265082710607389065360) (lf 210014103650366)) (node (node (lf 5838725143) (lf 131956428636256) (lf 5838725143) (lf 5838725143)) (lf 1116998273120764072) (lf 139103322218715) (lf 3522871)) (node (lf 2214846487) (lf 141300197630113) (lf 1876069) (lf 11275378728)) (node (lf 6912532515) (lf 119311039013061) (lf 8855504637150434525356) (lf 12080021521))) (node (node (node (lf 1302673) (lf 2064570) (lf 1302673) (lf 1302673)) (lf 132504104607917) (lf 990910679573102740) (lf 3219847)) (node (node (lf 84122774184073) (lf 16913399920) (lf 84122774184073) (lf 84122774184073)) (lf 106115557187765) (lf 9298167940976811344028) (lf 3375445)) (node (lf 53328528793625) (lf 55531042054213) (lf 7584145509) (lf 15436128358)) (node (lf 92919941079177) (lf 129207314768067) (lf 131407411994831) (lf 15301640209)))) (node (node (node (node (lf 1089541) (lf 125354526933016) (lf 1089541) (lf 1089541)) (lf 1053937981860438178) (lf 5436465223) (lf 1153054011731837104)) (node (node (lf 10134659219) (lf 136352864600136) (lf 10134659219) (lf 10134659219)) (lf 1396149973103722518) (lf 136904298930389) (lf 3178773)) (node (lf 102814874558611) (lf 4362592303) (lf 53332555735073) (lf 3211631)) (node (lf 1335331) (lf 47834058006599) (lf 131407546245323) (lf 12885426183))) (node (node (node (lf 1368199) (lf 15704850472) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 53331750395977) (lf 141304224653533)) (node (node (lf 99516339658901) (lf 131955757547606) (lf 99516339658901) (lf 99516339658901)) (lf 66524279021593) (lf 122060556427466) (lf 3227943)) (node (lf 10805813403) (lf 11806208975238511067168) (lf 123709890896033) (lf 3359103)) (node (lf 125906229436579) (lf 7896134315035445444742) (lf 130307900350637) (lf 1916935))) (node (node (node (lf 1286277) (lf 16912908340) (lf 1286277) (lf 1286277)) (lf 1450033) (lf 1744981) (lf 141304224686305)) (node (node (lf 118208171548823) (lf 15705342052) (lf 118208171548823) (lf 118208171548823)) (lf 105016045559963) (lf 121510733455517) (lf 3440961)) (node (lf 10805829787) (lf 9445602264933595480224) (lf 15369535652) (lf 1523845)) (node (lf 127004935774371) (lf 972888033719779464) (lf 1957999) (lf 12885426193))) (node (node (node (lf 1433735) (lf 14631305280) (lf 1433735) (lf 1433735)) (lf 8855301943827497320592) (lf 188022327394326) (lf 3449251)) (node (lf 119309428007063) (lf 103916399665325) (lf 6510338135) (lf 3539285)) (node (lf 53330676293657) (lf 117111478853827) (lf 8121098343) (lf 16107217008)) (node (lf 101716705222793) (lf 1679437) (lf 1080995317913600174) (lf 1916945))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644186232) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802173576) (lf 13758980293) (lf 7583965233)) (node (node (lf 927837191354318982) (lf 131954281152576) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363464596172608667668) (lf 14430036119) (lf 3178765)) (node (lf 101715631349897) (lf 106115557138605) (lf 6376054815) (lf 3490135)) (node (lf 123705863954585) (lf 117111747322053) (lf 6912811049) (lf 1187847))) (node (node (node (lf 1122437) (lf 16912678936) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 14027448519) (lf 2040039)) (node (node (lf 46732801122323) (lf 125358553464916) (lf 46732801122323) (lf 46732801122323)) (lf 8120639541) (lf 136904298930377) (lf 3375385)) (node (lf 120409073901723) (lf 516143) (lf 141302345490653) (lf 3252619)) (node (lf 93469629776035) (lf 98531217785703672605851654) (lf 130857723322538) (lf 14228185172))) (node (node (node (lf 110512261243017) (lf 105565196386356) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 123709085573321) (lf 140754468831420)) (node (node (lf 7822122132367603810436) (lf 1917146) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614280873) (lf 1810525) (lf 3424565)) (node (lf 12684894365) (lf 106115691323553) (lf 141302345375905) (lf 3506559)) (node (lf 6641602578041397330052) (lf 1646665) (lf 132507057823917) (lf 16644104312))) (node (node (node (lf 918828892453732484) (lf 1786042) (lf 918828892453732484) (lf 918828892453732484)) (lf 97318524526761) (lf 121510599237781) (lf 141303956119745)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 855787295844155546) (lf 123709890928797) (lf 3162439)) (node (lf 12819095707) (lf 13356277955) (lf 61029808136231) (lf 14362386518)) (node (lf 1035923583015338118) (lf 129206509478091) (lf 7449927727) (lf 14228267092)))) (node (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 14832771277) (lf 132507192107185)) (node (node (lf 401425) (lf 117661166649416) (lf 401425) (lf 401425)) (lf 103366442524820) (lf 136903762043093) (lf 3326221)) (node (lf 7969822190145161576596) (lf 139101174472861) (lf 122610245099727) (lf 3318163)) (node (lf 123708011454621) (lf 7822338331541218279556) (lf 8121000009) (lf 10201653272))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 14966972619) (lf 2039929)) (node (node (lf 83417800140907063963435012) (lf 136353669906516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120639529) (lf 9150593986187843240136) (lf 3178785)) (node (lf 981886983818403986) (lf 105565935583390) (lf 123710025179297) (lf 3449251)) (node (lf 55528894341157) (lf 127007083520195) (lf 1941613) (lf 1785991))) (node (node (node (lf 237585) (lf 14631206964) (lf 237585) (lf 237585)) (lf 16040468655) (lf 132505178579145) (lf 909407)) (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (lf 136902151184537) (lf 1567303803253391388) (lf 3408183)) (node (lf 14832607389) (lf 106115557105825) (lf 9445746397716005126304) (lf 1089553)) (node (lf 1368103) (lf 119310502125765) (lf 139104127590573) (lf 10201735192))) (node (node (node (lf 385055) (lf 1917114) (lf 385055) (lf 385055)) (lf 132504104607919) (lf 120960776315028) (lf 1157563658807279808)) (node (node (lf 10330428900450345598984) (lf 16644915320) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35738221977645) (lf 139103053717661) (lf 3178833)) (node (lf 14966841503) (lf 1613893) (lf 131407143297191) (lf 15301640197)) (node (lf 89462576903014139050622984) (lf 120410416439491) (lf 132507192090799) (lf 1786001)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 15906611405) (lf 132507057660081)) (node (node (lf 1450129) (lf 126457259802696) (lf 1450129) (lf 1450129)) (lf 170428463513638) (lf 119311441666201) (lf 3260687)) (node (lf 87421711769747) (lf 9298023808194401632412) (lf 1004422578034032798) (lf 3490145)) (node (lf 8265006124671624773776) (lf 8412670172896167501956) (lf 8121098281) (lf 12080701492))) (node (node (node (lf 581639) (lf 123156577386536) (lf 581639) (lf 581639)) (lf 15906218149) (lf 16040845519) (lf 16711884985)) (node (node (lf 99516339626131) (lf 125358687682646) (lf 99516339626131) (lf 99516339626131)) (lf 66524279119897) (lf 122610379350171) (lf 3227941)) (node (lf 4093878293) (lf 35738221944865) (lf 123709890961617) (lf 3187075)) (node (lf 125905424130211) (lf 118211393151171) (lf 132507057873069) (lf 15301927012))) (node (node (node (lf 1286289) (lf 15704948788) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 8855378520966094717072) (lf 141304224751857)) (node (node (lf 84023517438318590189256710) (lf 136354475212896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1116998273120764056) (lf 123709890977949) (lf 3277117)) (node (lf 4228128799) (lf 7121298999747529801888) (lf 130307497435301) (lf 12080021509)) (node (lf 6912598055) (lf 972891882211819716) (lf 9298240007368015970476) (lf 12080783412))) (node (node (node (lf 1433745) (lf 109964048269376) (lf 1433745) (lf 1433745)) (lf 132504104607913) (lf 1761367) (lf 3227907)) (node (node (lf 119307280507029) (lf 16913465464) (lf 119307280507029) (lf 119307280507029)) (lf 106115557187757) (lf 9298167940976408625308) (lf 3391829)) (node (lf 53330676293663) (lf 55531042086981) (lf 8121016421) (lf 1916933)) (node (lf 101716705222823) (lf 981897982156300482) (lf 131407411994799) (lf 15302008932)))) (node (node (node (node (lf 73733) (lf 126454038577176) (lf 73733) (lf 73733)) (lf 1417261) (lf 6375989319) (lf 1085498367919390896)) (node (node (lf 10403094675) (lf 16913072200) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 123709622493337) (lf 3227925)) (node (lf 120407060603027) (lf 4362592287) (lf 1585320401457348688) (lf 3285391)) (node (lf 2617548835) (lf 56630687899719) (lf 131407546245291) (lf 12886007872))) (node (node (node (lf 1630343) (lf 131952670539816) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 62128917192781) (lf 141304224653501)) (node (node (lf 117108525703317) (lf 16913186902) (lf 117108525703317) (lf 117108525703317)) (lf 106115288703145) (lf 122060556427418) (lf 3424553)) (node (lf 10537361557) (lf 11806208974138999439392) (lf 141302345474209) (lf 3383707)) (node (lf 99517413531813) (lf 8486430125394151096454) (lf 139104127639757) (lf 1917063))) (node (node (node (lf 1417349) (lf 12886425664) (lf 1417349) (lf 1417349)) (lf 62126769446959) (lf 186923151433796) (lf 141304224686273)) (node (node (lf 711652314142883974) (lf 131956697071716) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916399583387) (lf 139103053766861) (lf 3506497)) (node (lf 10805829783) (lf 9445602264933327044768) (lf 129757741613220) (lf 12885991488)) (node (lf 127005338443943) (lf 972891882211819656) (lf 7584211047) (lf 12886089792))) (node (node (node (lf 1695879) (lf 123158187999296) (lf 1695879) (lf 1695879)) (lf 1482805) (lf 1540282755446259734) (lf 3547567)) (node (lf 101715631349909) (lf 103916399665309) (lf 53332690001951) (lf 3359063)) (node (lf 87045020344130017658339344) (lf 125907571876035) (lf 7584145481) (lf 16643981317)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 1080995317645164718) (lf 1917073))))) (node (node (node (node (node (lf 1204357) (lf 2064401) (lf 1204357) (lf 1204357)) (lf 828759099802157192) (lf 14832738507) (lf 13577312605488510795824)) (node (node (lf 1187857) (lf 136352327729216) (lf 1187857) (lf 1187857)) (lf 103916265447573) (lf 999917878962077846) (lf 3195149)) (node (lf 119309428072601) (lf 106115557138589) (lf 123710025195735) (lf 3539287)) (node (lf 123708011454623) (lf 125907840344261) (lf 8121098341) (lf 1105937))) (node (node (node (lf 1220741) (lf 98967321215016) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 14966989007) (lf 2040023)) (node (node (lf 46731190542357) (lf 126458065109076) (lf 46731190542357) (lf 46731190542357)) (lf 4362543145) (lf 123709622395033) (lf 3408153)) (node (lf 120409073868947) (lf 106115691405487) (lf 123710025212065) (lf 3375481)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 1071986469458493610) (lf 14362001415))) (node (node (node (lf 6198790635083801870468) (lf 109963242962996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702699) (lf 132505178595529) (lf 140754468700348)) (node (node (lf 7822230218758660702340) (lf 16107913328) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136901614280857) (lf 53332555767885) (lf 3506485)) (node (lf 14832378013) (lf 141300197744817) (lf 9445746397716005191888) (lf 3539327)) (node (lf 8412490009117514285188) (lf 40136939708425) (lf 139104396091597) (lf 2064391))) (node (node (node (lf 253969) (lf 15033909344) (lf 253969) (lf 253969)) (lf 106114751783085) (lf 119311307415701) (lf 141303419248833)) (node (node (lf 18143619768341) (lf 136354877866086) (lf 18143619768341) (lf 18143619768341)) (lf 103366643761306) (lf 139103322218701) (lf 3227975)) (node (lf 14966579355) (lf 13624713411) (lf 1612349146650951718) (lf 1785861)) (node (lf 1384489) (lf 120410282221763) (lf 13503521126143398363182) (lf 14362001425)))) (node (node (node (node (lf 1335431) (lf 12483493912) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 15906513101) (lf 141303419363537)) (node (node (lf 663569) (lf 14631370824) (lf 663569) (lf 663569)) (lf 101167217803412) (lf 119311441764505) (lf 3162383)) (node (lf 7969822186296669536392) (lf 139100905971885) (lf 122610245099679) (lf 3375457)) (node (lf 123708011454617) (lf 8412634141899923931268) (lf 8120999977) (lf 11274616839))) (node (node (node (lf 73735) (lf 116559507521576) (lf 73735) (lf 73735)) (lf 12685025453) (lf 16040714443) (lf 25233924152)) (node (node (lf 86321931657363) (lf 16913170516) (lf 86321931657363) (lf 86321931657363)) (lf 8120639513) (lf 9150593986187843240088) (lf 3244321)) (node (lf 1286173) (lf 105565935485086) (lf 141302345490641) (lf 3473785)) (node (lf 88255274378863047984037892) (lf 118211393167559) (lf 132507057873125) (lf 15033171975))) (node (node (node (lf 368657) (lf 123157382692916) (lf 368657) (lf 368657)) (lf 11745452199) (lf 132506252353741) (lf 909375)) (node (node (lf 5838675991) (lf 126458870415456) (lf 5838675991) (lf 5838675991)) (lf 136901614182553) (lf 123709890978005) (lf 3424567)) (node (lf 8117414157133615939732) (lf 141300197728433) (lf 9445746397715736690848) (lf 1187973)) (node (lf 6912548903) (lf 119311039013063) (lf 9298240007368016167116) (lf 11274616849))) (node (node (node (lf 647199) (lf 16107651184) (lf 647199) (lf 647199)) (lf 106114751766697) (lf 118761551593620) (lf 1157561459784024256)) (node (node (lf 10330428900450345582600) (lf 2064618) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35738221977629) (lf 9298167940976811344076) (lf 3211601)) (node (lf 8191210140627843104918) (lf 46734412128323) (lf 15503777959) (lf 15301910628)) (node (lf 97318121824421) (lf 129206509461699) (lf 132507192058063) (lf 15033171985)))) (node (node (node (node (lf 1597603) (lf 14630977560) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 8707854109071898132676) (lf 141303419117745)) (node (node (lf 1712273) (lf 15705112648) (lf 1712273) (lf 1712273)) (lf 170428463513622) (lf 136903762043033) (lf 3293455)) (node (lf 102815008792731) (lf 9298023808193998979228) (lf 1843297) (lf 3514795)) (node (lf 8265006124671624741008) (lf 1630279) (lf 7583899689) (lf 1523719))) (node (node (node (lf 1122439) (lf 125355600674856) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 8781650092566125297862) (lf 141303956054201)) (node (node (lf 117108525670547) (lf 126458199326806) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023593) (lf 121510733373595) (lf 3309861)) (node (lf 6241361941) (lf 11806208975238779568176) (lf 141302345474265) (lf 3219847)) (node (lf 99517413499043) (lf 127007486173379) (lf 139104127639781) (lf 15435874311))) (node (node (node (lf 1417361) (lf 131953475846196) (lf 1417361) (lf 1417361)) (lf 16040452263) (lf 8855446076609906966672) (lf 141304224751841)) (node (node (lf 87421443301523) (lf 16913268832) (lf 87421443301523) (lf 87421443301523)) (lf 1116998273120665752) (lf 121510733455565) (lf 3350935)) (node (lf 6375612447) (lf 9445602264933595545776) (lf 15839568068) (lf 12080685108)) (node (lf 88859811084653856798556166) (lf 7969930299079227113608) (lf 9298226494919463764140) (lf 1523729))) (node (node (node (lf 1695889) (lf 116561118134336) (lf 1695889) (lf 1695889)) (lf 7084346957107568115856) (lf 188022797295686) (lf 3350935)) (node (lf 119307817394327) (lf 106115557187741) (lf 1826911) (lf 3424597)) (node (lf 53328528777241) (lf 97926681079912863791333380) (lf 6913040457) (lf 1917061)) (node (lf 101716705222821) (lf 1053955576194228418) (lf 1080995317913796814) (lf 15435874321)))) (node (node (node (node (lf 172037) (lf 15704719384) (lf 172037) (lf 172037)) (lf 3288703013) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 10403111059) (lf 117661971955796) (lf 10403111059) (lf 10403111059)) (lf 4362543157) (lf 136903762026697) (lf 3211543)) (node (lf 120409073885339) (lf 532543) (lf 1585320401457348640) (lf 3342703)) (node (lf 11208532131) (lf 47834057990211) (lf 130307900137643) (lf 13422362631))) (node (node (node (lf 40134926082057) (lf 136350717116456) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 62128917192777) (lf 141304224522429)) (node (node (lf 117110136316053) (lf 15034171488) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703129) (lf 999920078253801626) (lf 3309873)) (node (lf 12684861595) (lf 106115691421873) (lf 141302345441489) (lf 3408255)) (node (lf 125905692598437) (lf 8486466154191170060422) (lf 139104127639725) (lf 16107044871))) (node (node (node (lf 1417373) (lf 13423296584) (lf 1417373) (lf 1417373)) (lf 62126769446957) (lf 186923151433748) (lf 141304224555201)) (node (node (lf 963853893275631750) (lf 136354743648356) (lf 963853893275631750) (lf 963853893275631750)) (lf 105015911211163) (lf 139103053766813) (lf 3522881)) (node (lf 12819112095) (lf 9445602263833815416992) (lf 129757741613220) (lf 13422862408)) (node (lf 127005338427555) (lf 972891882211803272) (lf 7584211023) (lf 13422362641))) (node (node (node (lf 1433759) (lf 125357211287616) (lf 1433759) (lf 1433759)) (lf 1387141674337476644) (lf 122610110881991) (lf 3383707)) (node (lf 101715094446217) (lf 139100906021045) (lf 6510338127) (lf 3408215)) (node (lf 87046200935750735069642768) (lf 117111747289283) (lf 7584145449) (lf 16644087928)) (node (lf 828759099802173604) (lf 6241787981) (lf 1076488969238724782) (lf 16107044881))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16dc3fe4a29819e0aa450c831f14520a5a52ec09501260b044a946938d2601c2517c5db145e187a52dc5e90ff92966389872d0e02286252bc593100126864d0851e92ef0ad431746fd8dfa0aac4bb4a5594aa200238ac7170e2929562c387f4941b00540938a0c94a7033414b4a518706155a527c0e7050129364de870e9497164c3f04a498bfa168a33fc67f1011288605c82908cff13dc51088010cfe1ff2505c0950126194c18c8a0a8cff16c404b8095012228f42ed85e90c461fe432a865d100a1f74522873b0cfe1c9c31785750b060a7415987f50fa21f54523c1c1040d291618f8652947b025c04a86210c761872510ca3d1441290e2b987f494830ecc3fc4a3f8c5215ec3fc4a3d947a18a43fc4a1f858e0b0450f87cc947b15ec51c4a3b81520a0a21fc43f0a3928e63138804946f1cb43674a35854a18ba519c5b10bfd28c64b5845e945f16c43fe4a2d857218ba515c397125128a638287170da119e633c86f492570e741b9847712561172513c1110f9928962ba87f494470abc317467b857205ec317851f0cf61caa510c07700e6144c28a84d31011287e3ee817b0a3d287631287f8943726f43934a19819e11e250bc67f0dfa11e250ac281137a1b02509c2eb0c9128460b98520941f134c3234a0d87ee130a36fc0950122163c10387d08cfb19f436f4a0b86b60be43ec4a0981da281e365873d0d491cde14e8298878f11ec1e380ea8ce31cdc33846878d0e01c2502c175063a0cea501c2c5040d280605484608d0b1a1402949ff89ee15324fec4ab0f9a27ee054845e93f30e7423b49f78b0e20024fac3d90fc127ce1b38405072525fe32e89f112d2171c4bf49f18c8e191427689a2934b113c4d24969861a25a24f7c40f0816155a4f6c9ed09ce172c32149ed9302190c32284e912d127ae4a183f493d310441c649e788220e4a4ecc9d913ce20b42c5889293cf165c2c4883693b3276446e49df93b6172c2e689de93cb00a4015875f0b22278e2ad876e93c3276c2e485c713bf249403289dd861a191a4edc6430c8a0c2c49249d99132164441e49d793ae22542c8883893af15dc2bc882c924b137c49249d58592063c08849d3894e153a4e8c309051926760a384151339273e13a8356939b0acc31747118c46093430c46798cf21c4428f49cb83b2080a375c7230dd508fe11f833a9393258c39449c7846601924e2c4dd0c91270e4b184628c0f11442f486188b5b16b430349c192aa11da4dfc72d0e0126f639e86fc937713ac324496f8042007c4b749b98b5e15624bdc2bd12f51a66179828a8cef01c433b8698936f194c19d86038c0614824dac6f50e721c424d9c2ff0c9126c609382e8935f170c03249ad8612191a4d5c5af0c391af639686bc935313fc32949a78712155a4d2c5c30c45268e2e3899c9343257c387499f84aa021233dc67b0e251b6636c86c38e721b0a4cec5c900c9266e07787310d531c5c35449998712156a4cbc38508d5265633d872a93270bac19c499182da0cba4c7c2ff05c52636144855c9317008c00f8460931307042ac4987871601924c2c50d07e2130a4c1c37f08d526062e6806492ff13ac321497d92ee1b2a4bdc27506bd25e64b6827e92ef19fc4bac7270c5d25ce1f984c28d9319f4364497184ea08124b5c96b0de925be141896d8d8625ae33c87290c5d25a6185806492c3258431749678df2259638b86c692c71ce437a49618e4e257e39e873a92bb0704145495b86fa006235dc7250d7525661c483de92af16dc32249558e021cb43a046e78e4a1b9a4a0c9410d85254e184835e9287101c4a149518ab6156420985c500c9253e2ad855908260e324a5c4331295253610b85aa929709640424949823e049c092894900320834109806507c602124a4c11f024a0f9c1f68065041202124a3c40904560192348c69111a1251620484c09287102432149418e721ca238cc7230e31249e0d3855c923711741b685568d23235c493891b042a085c10887f10f621dac34888bf07e60fc41f58019010a019409384df127f0b8c49ec16d097924ee09384bc9273033c14b493786e6117249ac1cf0529206640c8933819e02a423c845f125724ac37e49279236085410887f10f621dac49388d7117e049408f8085122a01942d184dd086a12ea498c4150b45249e48d8211117e1fc43b584c111ae249c26f8064925f19e43618280925b029422f492b8cfe1bca494c67f0dfa11da493c4dd0981249626e806492470c0c48a491b92361fc43b588d712460b9c348c8d706061a42491c5a9122a0c0c173491b8fe21dac48d813f0d22235c48a85a8924316942d582370812019248dc91b024e22fa48ec8d30b0e233248dc76b0f621fc41708165123616942d58409123a006445f811f07e201940428235123f09540d2491d87e622fa48dc1650fe21ec43b58259010a10bc2d488d7117e047c48a46918fe21dac46b88bf06020fac03246878d2219ce02986730d0d24661f985a8922f1cf436549158b7e16f4032491385e60b8a488c3a9121f0fb41b5490d83a60754485c00500e219c439b869092131a44038490786ce168a482c62f0af6240e155888492030aac31748ff8382156a47ec8530af6215a47dc8a70af622aa47cc2a50556211247bc8f711be239c2b988f091ef23dc46c857b11b923de2ba858711c9) (q (ReplayFast.packedGroup 6 0xb8431288ad0b0e22940fa821b03b606d42b8855b07620e1c08bc085022e01921f2c7e511f622b41658a950c72129454c41f982361f943b1835706b60b2c16488ad047a29dc0c688ab0b0e22942a18065070e27bc2ab855b081210540fc852d0976228208dc3e504ea22ac4ad811b1116164c55d4a17870e175208dca17115a0f9413a88ab0b0e22944ad87630f4a0d3c13782690fca0b8c1708a690cbe2b1410d811b036a0e1c2ad4a698f4a1f943b18669158622a250bc62512b70f9413a88fb158222b24a4c59f09811cae2ab855906fa06d4534801887cb2b0445683e51116164c56446c5853a0a9455043e5950e0f9229ec72d0d890fe6396872b0c5d0f965638ac1115a0f941648813053a2b444558587114a1d8c3d287e505c60b841fc865f0a7a150c314889f019e046c3178a1700c20e1c27b8557114210544a384ba823701942ea811b0aae256c2ac454385c208ac559453d85c20b8c10b821504222a9c2b881f1157a156c032837d023600621fcc8ab157222a21f2cac1115a22ac2c388a506aa2b443b187a50fca0b8c170813b1506197c29985430a7a15141f283f9045617541c383d5156a0eb41098019024e22821fcc2e105c62acc0328387082e0f542158949075a0fe2559c1bf0ab10f961708217042a08445538ab307ca10da541c2e10fca2ae45418acb008a07740ed8207037e086a568cac1115a2b1c47d4acf8abe2b360d389789583196445741f58e6a085c1378269154e0b8c56085710b7207d4032813b06b12b2e102804515052b264558ac78cba22ba562cac10b72019417182e10236085c2cf8019154e0df41b54ac38b6e2b061708559042e07bc2b88aa787620eb45534abf870e157a55ec5b90b4610142ab4abb8c4a22b255cc6010fca1d8c31288ad0cd2161c45285b70c920b842d184070422019455bc14105c52ad61d88ab3810a056c1714ab182ce0b8a4cec645133a191a557c5b30b6a0192556c9150c892aae10882e08d1f1a3c0384aa98456086a122c5650529090e122824305292a9e04282e302420062552c5410c452a8e30d840f0c412a8653f8848953f05841ae4a7d831a0d6a338c671000908f653e835a847708f411d8294953b0bac1704a9b947a191a54cca7d06b12a5e17c8644952b12ac31c4a93813a04f40644a9183420722547c04502112a360d182e095170114255811092ab255450c4a898bd222a2543c2f9115d29f653e82e2950b085c1704a8385c629f41aa4a8186fa155a53fc1c10d3129d6228818d14e929f60ad813b032529ee0c3812502dd256e0da895a94f30fbc1b54a778cce11443104a758ba2188a50bca170e4d0f961f283ef00ca006417b8a6982360b8a4d7c3870aad1cd617482e1027e24822e8c5c5135d173e2e780630ba11b9639a86e494b7018402f85d294a71364323832d897a12ec11b813f12860192195c32d00fe0caa526c3bb084a10cc30e4a4384a6086a51fc4ed09d6019251ec4e709d201920fcc1f907bd13e627c8521083611da519c06100c60c4a512c28f05160524062494f929e00ac2ad4a1f881e114a4fec1b50ab1267e01d899e935700ec12a81e08f0b009c015846e8e7b08bc189473b827e1302347c7350d1d1c3e1b383f68e03009c0a489a28def009c01584708d9720241cec0e7100a1fd41ce87f90b0e28f4400439d81ce289440240e79466200431287f91486039c51980870fda202426987f10c4a1fe423a809701221e2403b84c513561f841ce86cb09f62932073c4c5010e189440487ed09a61fc426c87e514661ff440080750e9e01dc02c85fd09f627f431d86590fba28fc3a0873b0f0a1cb439e836d120e0e3437b87010e1e118c25584790a3e039c3e64a0b89f629124fec6250ff228cc40085dd0fda202426987f1010e13ec26284d90fca287c3ee8a5d141627f43ea4a1f810e20243f684d90fca131426987f11466287c3ea8a3f13fb1d0439d872d0e7a1bdc38789fd0d961f8251fc0870c4a1fe440487ed09a61fc451984fb100228e62ee8a44943f021c31287f910121fb426c87e51466134c3f884fb100217742628a45012602443a0873b0e5a1cf437b87010e1e117c23c851f143e028c07380cd02121f32519c8090caa29a24fac5af0ff926ae1ef83dd06fa0f0a4a9c6250ff215f44004785812e02443a0873b0e5a1cf4380870f08ee10fc1cb89f48e97025c04a85e913551ce624f87228deb1cb437b46cb900213ec21f40878fd228e4043880886c30c6452940878fd228fc40087ed00ea01cc26984d90fe21f9431487f912a618bc394872b0e4e1ce4396873d0dea1d043658a5b0fba0cbc18f87fd0b6228cc31f82970fda131404385db0b4612dc17187d8810f1e14043874f0f121d2c329850109fe117c14a87d901320b8c170890d024e085c1b0801894b719745194953812a024c14e82ab054a1f743ea865d12a51b4e37086d2947b296c51e4a73838207f2538c0a908c529be2488a4a94db0b241aa4a27853a0abc51349598b2625643f04a6b8c521fa2534c6251467025c04a807500ee28f45198622945f025c04a8a2e948318945204a678c4e1fa2520c5730ff1256604b80910af629041ee4723812e02444ac47218e461c82532c3670aad298e31285fc94c3044c3e64a4d949a11da4b2c5c1012e025432a86228df31be44b2828094bf) (ReplayFast.packedGroup 6 0x191c18689148d3b1a743494ac18cea1ac255dc625116d0dd6263837508b92ae62c78832956b0ab41528826954f22fc27d88b0884f109c21883dc9543085c39a4a9b887a10e43434a9988f2033c40f4a9787a61872549c0c1060e0a32548c2af055a202a545c5d100ca0e2c2ae4a8984a6095c0d24a87842e2abc2d24a83955e168a53fc431085a0daa53bc16b01c129360b3812893db01dc039851293c310d42fe87c980fe144a3e2c029004e0a3a3e0c07d00f2144a3dec58b0b2a237a024c09100911ee6237814b08d51ec633f84d70f611ed62d187a10bb11e760d0879c8f6312cc26d87a100c91eb6147828d0466071a3d4c3f307d612cc1c7846a8f4b0fcc1b547a18b4608ac2d5479d844e07123ccc90707160fd42d147958cbe27b200cc77b00311e463b287a08f1b1d8c3ce47898eba1e623c1c7830f291e1e3b587908ed31dfc3c6474f8eee1e22396c75f0f0d1c963ab87248e3b1d4438e47178ee61c5a386c76f0e191c163a987048dd31d6c37446e18ed21b8236bc74f0dad1ad63a686b4806f009401b402d8e9200b2042c02914ed012e123872c809300940254047804a011a021c02500910076044801c805f0224021401d805e0072021c02f008500460088084801f003c042400d801a021200cc7c100311e863d480188f3b1e9400c47998f3a00623cac7c900311e463d880188f1b1f1400c47898f7a00623c3c7a100311c963ca80188e3b1e3400c47178f720062386c7b500311c163c880188dd31e6400c46e18f5a006236bc78900311ad63c3801880f701ec00c407980f2006201ec03d003100ee01d8018806f00dc00c402d805a006203ec07d003100e601c801880a71b5c02940718e1a01c2359c70d0d651a2e38e868a8ceb1c7433a46ab8e3a1ba2341c71d0d05001639280048d431c9435a469d8e4a1a8234bc7250d391a5637086aa8d1b1c5c38240718d2e01c2345c69500e1014e34680528d131a2402946758d16014a002c67500092436019890c92df00f452644418cba27821d3c2cf15290e961678a8a84c70a944b740d5806203520d7c08d04c505f6045817c82ff022c0bf4021804206ba0ebc03303ad0dde01a83a6808300d41d2402380460dda00ec01d008102b6047844080870074021401f803e02b253bc227152129d632c8a9694d30b0434c472d812a1cb252ec2bd14fd287e32c8a5c942f025c50f49e9805627a24f3c02b13cd116604b8458878700f41e143bb807a0eea1dfc03d077d0f0601e83c0877b00f41de439180560e42025c0370095114e04b845288af025c22b4455812e1152061c0270185031e01380c6818b009c06240c9804e032213cc09504f109de04a82768323024c0c841978126065a023c037008d06660498198809300dc02441938126064a4a5c03d1295037601c80dc81c300e407040df8072037a0f1c03b03c5078601d81e081c700e4071438d80560e32065c027019509ee04a827a839700a40e54195812606520f2c03b03c90e4e0158392871f00ac1c7439580560e520e4c0290391071e01481c6838b00a40e249f3804e2a4a387c4050e1d267601589f2913f06cc0de821a8e5b089413d472b82f60ac419c41f5829a13d40318316822f045c3f2876303ea1cac1a188af13c22282395c1f504ea1f943b188af0cba1caa367c045022107d60fa88ad022e1e943f283270652021445788fb0fca1d8c45485f3133a22820fac7e50ec60b2c0fa82750cc61cac45741f583ea228c33288af11420be450741f591562b0408b83190c4a229c2ee8627113e13ec32987410e5a1b3c1658573114a29fc0fa8638933b0fc42d185ab122a0b7c26f84c092b716c4322472b85f226741af46c583120d7a2a1c435084e188211ec61b0852188a0fcc587114907d642481f50afa222a0fac6270956227c409811b854624e208bc117111607d4453811b0c4a22b42c986c483eb1f943b1857d0b0215dc45588ad114a09d4165866306ae0bdc17a80650ba227bc3114117950e150c0fc811b0f4a1f943b18625115a1cac11e827504d209bc0fb88ab0b0e22940fa8a9b022d07d63b187e50f4a046c0fc85430e5608f431288ad04ea22ac2c388a503ee09bc13481f5022e0b8c2e5864713be0504278423d8fca07e42a18625115a046c3b1835b151222ac2c3823d114a06344f688ae847b150c3f2823c8e571f940fc854302361e941ab835904d21cac0c380850be622a2395c1f90a860d641ab8625115a09d44558587114a22bc3f287630c8a191c4ef85cb028e13c22a1ca870a851b1654488aa8a8707e408d8a890a86197c457411783ea1b142dd859d0b7217cc08b82e48d8b07d450b855a8a87150c45688ab0b0e22943d287e50ec619a40fa85b71151150e31281f887cb011408941f9950e07e445387e50ec60f9445688fb0aea09d4452835b14ea08f61ab82c904790f96165835704ea0f920fcc8a702361f943b18ac1115a23ec2ba8609114a1b140fc82eb05e60bdc17a884900ca0e1c567452d8e6618ba0fcc8a7158222b42ba88a5023623ec30487a50fca1d8c0fac5570ab21cac1c381bf00c9046e08d81f5111607e44538625115a164c2c688ab114a09d430d85c1115d07e63f287630afa16042bb88ab115a229413a861b0596174417b835683eb2a1c08d87a50fca1d8c0fc827504d209bc45583e505c6))) (q (ReplayFast.packedGroup 6 0x2bac3ae829f004a00a435282950676073437cc25b04011bde23a800b0012001c071816302d21b0617186e8878f07a43a8849d0f0905760138025000e043c089815d01c507a6003800b00121e0c003800b00122bac3ae829f078e1da40f4876b0d82131437b82eb0c8e196c5dd46f78016002400389410ded1b06003800900162bac3ae829f078e1da43608763015228c2360c1e90ed6002c00480070056009c37084cf08e107a60058009000e0f1c3b4827d15d6039416a875d053e0094014817b12ee1c9c3988733122e1aa433e87830d4a0a5419d81cd04b607f438281e901de02a436046a595d60c7c3ae43c7800e00240058783001600240038bbf078e1dac0058009000e1a94360c78d0d4f2f0437046a5819e2bac3ae817b053e1d3400d80a901d21a9c35289630d86245c4de89fb05020a5c120847908f6131c26482ed16cd0f1e575875d053e002c00480070c4e1d9406786c10cae2d4c05489a9142a1be414083c709ee1314363872d0d52129407481710a9526a636089a9140d1b060058009000e1e0a1e3c0a916fe0a0436086c7137a1aa41e346f981521be44fd4a078016002400382eb0f06195c32340eb81d6281c14c4aeb969a2baa5cbc6630c712d365cb877f15d215cc3bd85790ea60b2c5cf4a1b8e0a163c57547778c5e286c23d476f8ede1ddc5a64b978eb6002c00480070f060be45db877b0cba2e5a5e0c02b004e2e9a5cec2f10cea1b524e7c65d139d242e0158025173a27921ccc39912152efe313879096a7002c00480070f1a126c5a94bbd8682152a5ddcbb700312ee60698478976f00ac014858713c52ed638b802b005215d44f14bb385f20b825d8c2b5128126a60058009000e134c37043ff8bbe26a209cc65f141d04d61fe83ff08b904ce09a8339026604c422f4135827204d422f4baf84021d4a5d6c5db0ca52eae0d682ed04fd2ea610a85a48def1bdc3c64ba789b211c25d2c31f05292e8e2c78704974318bc3b447778b5e1dda5cfc02500522e625cec45107bd2e6e0b6816705c92e6613a8206972f19142d88776877b02041de4b958b161c125c8c7170afa006250ac0a9142a286233cc5b10b4510961ed842507bd041e0bd867913f503ee07d810717212e4e21684c09723009c012800b0012001c085810909560b3c4f28704971f16ec2dc8064971b02fc1464b8b80c2017c2eb4b8985d60a425c3c3a10746242a5c2c30f062201924e3c6450c8615640a689c697070c041818a3f00ca104c3214b818e761364323864306020c0c209806496ff02a437c846096fb11441ee4b7b86ca0f0a5bcc4510aa12dde0a082e6925f24bc3664b7585c60ba4114831696e70b8c11482e896e30b8c173825115511ea635b84cf164a12f43d484c096df05840c84b6d8d22219a5b5c7f1001e00343c34b67806a19cc5b349678502259c22f4b69857e1a625b3c41d02b22422120c29704820a624c3c46d08de05344c34b65808a0f6a5b1c00f002200e25b0c38b0aad2d7e32d8646928302a44bb894105012d762c3883696b711e450d862e96b31a543834b57846e0c4a35bc4cf08d91ace1b4842b077505fe010817f0d661ada5a7cac309d22d3a5aac36d014611824c0c5cb13011e563ca88c50eee277a3cac7950b6e2d36014802b0ab919fe33f8b4c96a7009c015876309c611ca33fc093012e19fc2a84b5189c611b25a7cac3155a0c2c51e4b4d8126025c2a74b4b8ae6229a5a4c4e30c8d1e564ab830d0f292d1e2cc88988e3f1c7c2f34b4586ce2d0e202838e968312f459fcb2508e12cf60dc85589677069c577413782f204dc28f4b3987122cde245846a966b026406a4b3389b211b2598c48b08d92a6e0478a9a884b109422b4b29965212ea597c5af0aad2cb63ce85a896571324055845e82a7054c14b4ac18a3e14740a9817d087a2b02594c16709811ac60be868b0d612c9e29083ff0a3d2c9609e809d01852c7e58f862e96472a9c590c62911852c7e3988715159d2c762db864896372b844844b198b6e157258bc2bb0c5d2c562508b068fab269c42347258faa0034008800f0e492c4e3138aa6962325b41404b0f801e1c12586c00f0ed12c2e31787c296130e242af4b07871211aa582c38308d52c0e0be84f89603107c23b4aff8c8e19142e6892495fb13ec23c4afb95c227ea57cc1a304312bde0d38af58b6e1562579c62f0e52258c347869312121a14570836f000a2bc60528a3086df0dbc22e469d852e090c34e80d495df0db42ae4aed8ede16dc3bb4aeb805200ac4f14ae98c4a1dca573c75d122a220a572c20f0b492b8e055828095930044006803a865b191c196864294a72b0c26e84df15911cee26c86470c8608dc37b8a530e7616dc2e58065027e05242608471149b10b4387473b89b2191c32182370dee294c39d814900ca250c260809d14991cee11b84d90dee11b4238849f08260e3c03283670e752b8626484c70ce52b6e2638ada95bf1fdc3db868695bb16644494adb8876147256cc55b0aae08d40e24ad793de114a0d4c1a904fd27ae2db89eb147e190a4f5c5cd0c8a08cc114855d0b4a16a41c1842f13d524a6494872695ab16dc32186450aae10440a684f095a70b3431c4ad18b821562567c08f01161482565cac309da13ac564c91512d21912563c7ed0022003400786e0958b163c41c4ac38c86) (q (ReplayFast.packedGroup 6 0xcdc130817b0ef6242c3b5401d80160024003801d0db62654010876900361d5c013800b0012001c014828f00561d441618a1a80572bac516875c80430a5414b801b0eae009c0058009000e00a414782c5058e1c1438e81cf019e1dcc3148790803b0a5400d875715d61d74013802905220bac010401b95d61d7418f80fb00b6006c3a3867d0475006e07d81e90ea20094013801d0eca2bac3ae829f063e016c14b80cd021605c418e815d00561dac27d874d0e92002c004801b000e194c121823b0f061b8436d86dd178214f44df89950e2a1d8c4e6877f09f2147c16789090e0a06a4570405b81f6017400e876500561dac27d8aeb0eba0c7c0f4875100b6009c01286d1146e1a3436d8479019a054408540fb803a1d94015876b09f62bac3ae831f03d21d4414f874d0e92009c012801b01f607ac4e6877f094612ac3b1875f06de1b343688a3712c61b0c34687150db61d04099847907362b6c10f8653019a034c3398109121205c411f436f805607a43a88aeb0eba03ec02e831f053e016c0138025052e03340848171032a056c1b787470cfa0dca1b7caeb0056016c07d802703d21d44012801d0eca1d7414f831f052e0334084819502b605c40688295063a1dac0f589cd0efe12ac3af805d09f61d343a4800b0012006c00386530dd2090c171837305d61b6c29e89bf04fe0e6c23b819d073107ae02e8aeb0eba0c7c01581e90ea20a7c02d8027004a1c9c39989170cfa0a5c066810902a305c40f5819481f700743b2802b0ed613ec575875d063e0a7c0058009000e05441b881e901f61d420a8caeb0eba0c7c14f81cd052a1b4c39989cd0c6a1dfa02ecaeb0eba0c7c0f48751053e009c012800b0012001c1b7807f02d2057c084805d039a078414a82cf0da614b43b4405d86de057c0f48751004a009c0b4810900fe2bac3ae802b003a1d9418f876b09f60a7c02e800b0012001c0a88277059e0dc63b4862f0e4e257c48b89bd0ca60a5423b85db0aca0e5c2b8877282a30dbc0af81e90ea20094013816902160544084436f95d600ac00e81e90ea2016c0138025000e0654071832f02160424125825502a30dbc0a8875e86df2bac0f4875104fa009401484ab06e1054600e802b03d21d441e2836f0ea60b3c0a884ac86df0f144f2423b805607a43a88aeb0eba0a7c02d8027004a0a5c066823b021506a617681a8843f0bb413f821f066d08ee0b8819502be07ae0ad837282a3002c00480070d4e1e0a010c1eb066d00763ad800b0012001c010801d024a1b8200ecaeb0eba0a7c0f487510056008406d836f0ec6002c00480070476125c3b4876b0c5e1ca436185030e6619f439887150e4e245c39786eb12c612543af815108ea09f4013802506ee0c640b6815f052e0a5408482d303ce1b8425e84c515e21a4c176801c86ef2bac3ae82e305d60c7c57581e90ea21d7414f800b0012001c11d84970ed218bc399867d0e4e245c1b9829702e21a4a1b9caeb0eba0a7c0058009000e0ce417586c0847707a43a8802101b62bac01280270216056c0af81710eba0a7c0058009000e189c3b4831f0c5e1ba439982e30cfa264a052c48f08dd00860f4875100160024003802106de1e32010c627014a2bac3ae831f00561dac02d819508ea07a43a8829f04fa009c012800b0012001c3b48af1146218bc05587290e5e1c9c398873312c61bac48b87150cfa0a5c14a8693019a0bb408581090042125416983350ebe079c28f850100390296003800b00122bac3ae831f0056016c0ca81e90ea20a7c013802506e6001c004800b15d61d7418f802b0ed6016c0ca81e90ea20a7c13e874d0e92009c012801b092e1da431787270e66257c48b867d052e033408482d3014a194c280851909fe0ce419d82ed04762c6a052caeb0eba0c7c14f8727122e0a540e687330cfa00ac3b58475004a00a41bb80a502ea0f1a1bbc5e30c521dca052caeb0eba0a7c393891704861ca4361831f00561dac0f4874d0e92006c34e8909014a2b84176828086e7042c06686bb052d0dc610082d286df123c3c240218c5a11d4015876b03d21d44575875d053e09f43a68027004a006c31787290e5e1c9c398873312c61b0c37589170e2a19f414b8295067603340ba810b02121254169875f03ce007400080a515e2118414184c706e61a243508020803b1d343a4801b01aa1a7c3518ae10ce61a0c355843b15b60dc41b7801d0ce20f240e9841d06ed1aee36987330c4e2e82349caeb0eba0a7c19b81e90ea2009c012800b0012001c066810b092e1da43178727122e07ac14a402b800e002c004802b0f22189c3148bb50ed1090612c832e8057002c00480070f06002c00480070dc200ac575875d063e002c004800703d21d4423a84a902ba0b3c382829f04820a540e78ae88483195c2698643140e1b34361827f03562bb2015c1e90ea2002c00480070ed20904253802a863b0a7c18e80d3052d140e1778ae280571d7c01580290b1a278a0f5c25b039a009401481eb175d0e6e281839b08ed0f1e37c833a848309f457581e90ea211d40ae82d300160024003876903ce0f1c3b1847503d21d44575875d053e1d343a48027004a006c003862f0e521c9c39986c3122e26f433e89410216033407186f704820a6423c847b02a20bac20e828104fe1a4c052819d0d762e1c0eb494182e2) (ReplayFast.packedGroup 6 0x1d402b86d7024e0862335c087012e0254310861d0b6219aa4fac7ed100226dc40282ab12c20c7c03a80730aa601dc329880909ee1ff43ec8ac7073a16c425d84bd07e6049c36b82170b4a17a451e49b78fda200407387fd101219544acc5b10c851fb62c38a41100919fe18f8707137e19f43898741136d124e2ca87d08227024c04880550226044404d80c885370aac14d442193ea1fd215cc6330519097e2108b00810f021c4044157963a1ff2043c1570cae201432d808714a905fe1f984ba82af097c0bf88050fea055c2c387fd0b62200212fca5f02ad05fe33f84a50fc2055c52f87f50ffa16c42c4880082af124c32140878126124c04b808709ee152432f87dd02ae1f9424e84890f9a28b439389170f9a0ae43f4831f1271055e043865f10021ff424987dd0a2e2c7417582ab063e18bc39487270e661b0c48b867d066e0ce412f826102ae0aac175855300ea01cc03b87d905fe2e943928009176225e4281817e810f197c3ee831f010d124e26987ec810f27dc3fa8801010e1f3424987e908ea129c525449389262562043c097012601d40398077149e1fa40438a6f0a92141c5634a4f8cbe1f7415c807500e601dc23a8537145a1ca439387330d8626f433e87fd163a11e43ec82eb05fe0ce4527872494e719744d64a6189b21fb2529c12705cd032e08180ca947f07940fe4a3d8aea1fe2377c6ef015927fe27b89fe944f0bac1424a25824e1302503c59510011d2e2628a308e470c942f0865288eb11d43f08a070ff216342c987f510021b2e3a587fc88eb1c8c3658a2708ea025c04883dd072e2894494c9290c5d289e04b809309ee13ec2a487f0944b024c0488073053a0abc3e68a1b8222044c04d80e28e47025c04980910e460f741ef87e5072e0db450d86ff0d1a258c39884610c5e028c14e82af14c1286e04b8093012211dc23d84f709f603343f88549098a11744b18729144e18ba503c4750ac2025c04880770b0227943f049ff89762b1a4f8c0bf08d927ae0ed820093cb0f745bd83de93c716e41c085a308660daa4efc30d092d276e17f82e0939b241c5a149c7842e16a24c9c28f051605244c949b5851626a617d82fd00c9268e147828b0ab2156c0a48413132708dc032491f8b3608d448f86c0930f085417082590b49260617182e9029a08a4032497f858a0b1c023496985ee047c0a7448d891a11aa4a8c415029a01924a3c92509d21b4c352894186021912492c6470c860c0c3524923892e0c44323492188e21554148491588a2199c2a8490b8172030409547c5972612f2055c0ab0f8a26d422f471d8f9a003c008800d0e3910f614f8294835310f426381a88f8b05e4264851e8f83052406147b186c611da003c00717011e160038b828eff001c5c2477b800e2d8a3b9c00713011dbe0038b8e8ed7001c5564765800e2b2a3b1c007138d1d7e0038986865b001c196475d800e2bfa3adc00714a51d5e00389da8ea7001c5644751800e2a2a3a6c00715851d2600389ea8e6b001c543472f800e2a8203dc00700f51be600387c08def001c54146eb800e1ec203cc00700f100e6003803880fb001c03e403b800e00ea01ec00700791b760038a3e8ba3001c2e846d3800e28f2360c0070e691aee0038aae8d57001c51246a7800e27c2352c00713451a86003897e8d27001c4ef4683800e25a2220c00708811a0600389248ce3001c4a34635800e2542032c00700c914b60038920892f001c48a402f800e248a013c0a902f6009c0778afb0d0200ba20ec7170e1a15dc396438f88260e3a1fcc4a102150f2620283f4873708bc13d439987f21b6a1b8c74105560fe20f4c007073219641cd830900f610741b883c908761d3c00386490ed2006403e85a9080e07a41fa443b844e08621e4c30907920a2a20ec3c9073219643b483090d32107414641e9800e1b5c49281c303d1107605183710c92001c26286d70dc2249426c81bd0f1a1c141568a3087930e6432c87690736006415e85950e090f1e0a1835a873719741ccc30906e219121bbc14102550dce15e8a7286e308ec3a7436f83d2006211dc23b0ed216dc38685b10b0e006212dc14b047f0a3414882c5038d08ee003803b0dae245418885b1003216fc2db807b006e08ec13d823f051608140e3423f80321c341628b9484770c440f487690582196432381eb82960a320f4c5870e19016e003805a835313ec28e4151800e00ec01e857502a105760c8854c82a31c5c2f4857081f711e407d80e880b7197c5a7402b8bea2ea2014c60b0a99009e17681ad050900962698642804315cc00c401d82f603a200dc4bb001710d42d14009833a09fa003c02b0ef61dbc0058009000e05443b486a50042006c3ab8aeb0eba0094014862f0e4e1ccc48b867d004e0cdc19c825b02ba1cb400e876503d206a410381cd0586016a0f4c00b0012001c0a88ba30ed1007600e8aeb0eba002c0048007092a124438e817b0ed506a601280290401009e00d8757004e00a45c4415d800e002400581510b1a1da2015c00b0012001c0158151803a006c3ab8027005218d414740fb82e227fa02ec2ff0521016e38e80cf053500ae5db8768803b1a9400e802180361d5c14e87c4803b006c3ab8aeb0eba009c0058009000e00a400e8a370da61b6c399862f0efe0a3c14882c5058e0bac382871d0672)))) (q (q (ReplayFast.packedGroup 6 0x28a24e4c055124625ac4f185b70b62190424b85bf0282052c4e482e7042e08fc46088c91407161c46349ed8b52168c129821893c7191417f89c9924625ac432499f8ae621a24b5c05509ba137c3bf876a92470154491864292cb015432c875a92a70b2c4a9863892c301541c48b070aae156c3dc8415046a01924a9c65910b524be1658b96906301541f5806509aa046425e4809836a2a22402c11f05cd20062b988508ffb05b42a647f982d202823fac9e500aa07ec02347f1859e0f923f6c0d700f11fa60ed82028fcb08cc17047e180aa0fcc1f5811f024e019448f807a8fbb015422884a5172e151c16682cb008e0f7c1ee836513cd1f6620383f68fa321bc434857310d506ae43481ab10511f3602f84f48f3315dc2b988988ef70154006877a8f13108c20184568ea7267426184bb0282104427a401d81520ac400e4197832a065c0a18045021d1b460a4831681f7033c05482a312721b3436889630d521a3422f84c501f51ce649789388e2f01540078011001a1e0a36bc3c30d8f0f6c1ee840b07251ac62bc88308bf3011410345f7808a0812279c25700b3015402c44ef8b1620e221dc055027a0192210c5f7010617e21f0c4ef00c213ca1cecacf15810d8601a8b8682af0f844f1411385462852074c08b0d61039e3b88ade812f170c5b0409589122d42048c24f15f1021e0d0843a80ef0154007800d00221c5a03ac055001e0034008878880e701544cf4059801e1d4a02bcafd11790156404809100ee01d4039839d0e4a015c3fa829f00aa2014317872912c61b0c3fe87e514d60db422e84c5150601dc03a8073073a1c9402b87f5034e155402c405580ae1fd402a81a71505015604387f10122015c3fa880900ee01d4039839d0e4a01543f087390fca0a7c04a87cd015205ec51d86c70d5203a40678a66812b015c3fa80550fc21ce41ce84ab02260b3c3e88a1d00ae1fd44b2857f100102464048091100a1f7407386590fb2024e17c86468123254c03b807500e60e7439282a50fba015c3fa80970fa2202403b807500e60e7439280950122024c262862f0e52258c3618157034e081c2ad82c906da28043e6415780ee01d4039839d0e4a015c3fa827f05d6055a049c0570fea01dc03a8073073a1c9404a80910c5e1ca43938963122e024c0d382070ab60b241b68a710f99024e361807700ea01cc1ce872500aa1f8404a809308420a0c13f87cd01460bac1648a8f06c20d52257cb3b08c5025e04b880888431b0c03b807500e60e7451d8724812f1f745038097012a10845394475871211c21cec475100a0e74527839d053a015c3fa80950122291a23ac4af14061f44153839d88ea0e74257c7dd143e202223ac805073a1f7402a87e100ae1fd404387ed0fd211d4535838906fa1f943fc84af0dae0afc31781bb13921e623fcc8050fd20e743ee80870fe2024c04884750c5e12bc39382bf016226f452581088fdb015c3fa86290ff229544c485830fa119fe4b5845c8927028c146439d8fda201431387ed100a189402b87f500aa1f8407384930e8226fc04387f1012e02443f4839d07ba202425589650f9a19fc40047ed92c2124e40487ed100a015c3fa84930fca18bc394896314d60db422e84c51506015c3fa85550c920bfc3ec44938fda201402b87f500aa1f841c485570ab610840e084931001254e3fe87e48fdb189c3f480870fe2189440487f909f60c7c3f686528cff033c0bd84fb0cfe2bf23fec0570fea01543f0838914bd1e6602b87f50ab62d5414746cb802606ec355405580aa2022256c29f04fd0166509827e80ab015c3fa805512ca1b2c402405580b2295402a80871012298432189530cdd01663fe807500ee29ac52a8059078a0e3448385fd010e189431488050fd212b423a405594aa295c04b809500aa198c31140558ffa29ac52b8a6300b20f141c6807700ea2a1c2fe80e700ae1fd404380770c4e16943cc89ed00a92a1e3128a5694c729545358a5700ea01dc543866314c52a1e52b8a6b00ea01dc5438a638ffa298c4834a87812e02543114a8394aa1562539c65d0c45295e4028a57100a015c3fa86cb8b021b2c3fc4a6f8f3a0b82535c0570fea297e2ab8a558ffa015c3fa85b71011030e00980c28843015c2104a4f855a1f42525c0cd15f9290605482a3050128f61518a3a9407015c3fa80950122070450149ff83820af414541e1833e07824fac66315a526de0d081c68e6f128423646df842e1692335c2c3094202fc1f2439d872e01d403980770fd20f0c23b836913fd015602a84bc80af154c04a809100ea01cc03b89b7100a0e74392866b0e521c9c36189170b1e15d402b87d10ff21f3415786df04fe0bac4fa829705320c640e687d90402021417046df80ae1f344db88050aea1fe42c787d10cd61c9c48b80950122069c36f8201039a1cdc4fac0cf14d519ae03b807500e60e7439289b7100a25dc3e68057873a26dc402866b0fba154c02b858f0fa20b244fa86de873b0e7440449f789f628621cec9b7100a19ac3ee8553073a29cc4fb4a2f802a030a0d7c221035d27d651e81c88fdb17744008655145d19ae04b80950fda20044fa85db0cd620143108655101128f604a8091040e067c1024a2d840e08140cf81c88cd727d42ed87ed10020ccc316866b0ff901560398055145a004c10b8128945b) (q (ReplayFast.packedGroup 6 0x18c3e64c6185c60b9c128821a98bf08cc18b4c5d8022049426142d380920b4a62dc9a918513126224843697bb2f741138c4898b32ff425b8b7298af00f401c848698ab09cc545823898a708a42d44c5195160b923abc6590ead313e21a85fa989b1424285801098970bcc16082e1048e0d5a539c8db112e164441d437f8c920dfc5394c4993520b82611c2f50412308a623c2ab055a20aa622cb29003630540084c4389820b742d44c41897612f4202811f00c930fe180864883bf2f1c0ef800e987b08340d24c3b863e220261cc21705d130de18f8882986b0a44081828a9867049428584be978f2f1c0074c31938e01f4617c5a3182a17f23e4c0830f9130b603d807d00f20082094c0810251292660a801b149130ae2bc882e98530a4414582c70189309e1528854984b02f4236401b87e2006a611c2670471002e1f8800a9843219c27d8862983f278425d4c1d87e2142425d4a99953222e2169c2d302110f1e0a483c698372b3c3f74c1983aa305e06883608137026c01c47ad85ae1eb25a5cb4b114930562d182530b51304e0d881fc8043003403b800f00413046457885b14022092091c12300f1303e0de828a981b15cc4424b4b969622aa605c50b0a12003a604c31f10b9301e25d8c030981301645e88e913f22272601c1670251279e26c89e69803133c4f34beb85820a3221bc509086d0b7e1b385a9178a241c16f84c302da2faa5ffc2a510a12ff610885a897f70cbc5efc16d17bd0ef65fd83bd065d2fee197816902da121a5fccbc5042216942d483f10bf92fde03e85fc97eb05a43bd4bf38d020c043ae4bf18966168c21a85fc8d2719643494bef89aa01925f6c14b029a0a421a0c3410686153a5f5c43500212fa647488f50b0621025f3cadf0519187e12c861e97cb23445f1c4fb11712f86008847f801e11fa5efc08102ca1c3c2614bdd93520a425edc2af10352f66006842d14492f5e47185dd11d52ef61a18bbc97ab10141b3838c97a702d40504bd18356210a5e7c2c305192efe4de8897177e238a5e6c00d00311d3e47c829f110d11fe006874e8253027409443bb88fe0eea5e5c16d02ca12f25e4c255178f084c0d24bc584b209442d24129827a04a25e1c10f0222050c0644bc18d0619225dfc9f911712eee15f8b8c955f0b145574bb7858a0a2a5dac8e111d215e44204baf917a13ec46b4b9f973e22d25d1c8bb09f6234a5d0c6490c860be43374b9f89f623325cac28b05220b0c0624b93860601925c7c11f02920b9a486c90d05290086010870c971301941f586f6970f16942d986bb100b26a44024b8584aa0cba04fc163013e038a5c1c1c1057a0a4a5c0c30f0b9219125bfc7c50e1e13025b7c47101462c425b3c4d90eba190c2db8773027e05245b1c7c509821c3c23849cd8dee1aec4e6440386f20f64201836a95c7019456f8ae296c306cc3f449d388a2274a5aac49912c1253e0da894e96a706f414943b3876615c25a7c99d07b12d362458960968714ac292846a967709a40fe43b9877200f2373c6e70d11187e125861e963710d40b68259001d2c3e3108619046209da586c00d00792c06008800d001e1e4257fc41500c92bee0a580c495f30814101822d04f52bc6032838b08d52bb624e84e108d920c61d78486835b142c41841139266033c51d81130992131c00e81ad17392bae124827895cf105432c8ae706b6051c0328ae984560b82573c41504622adc0324ae381760a3256fc307060a019256dc0bd00c92b2e25e84bb023e0fac0324ac98f42024236cc3370db209fa555c30115552b1e15782ab10212b162a88b6f0a8d2b0e322864309d61dfa560c309051619144d68235082a174a558c6590ec92abe0d9828a8b8f191c32185c70efd2ab63b9864895430b9c0b2812a95170bdc17a8064950f1924541c30314e70c040324a718c8e190c1818772928f196c4a34999836a2662535c12b00ca0594180820d05c1299e53388370b062362533c5751589277e470858f1081015602a89de923f015448f495180aa25424bfc05512fd260602a8980936b01544da494780aa251a492c0551249268e02a89a280b7015402d400780aa001a3c2c0550f091dfe02a877e8ee701543b9479580aa1e523b7c0550edd1dae02a876a8ecb01543b2476380aa1d8a3afc0550ebd0cb602a832c8ebb01543ae4a6380aa2b9a39dc0550e751d6e02a875a8eaf01543ab475180aa1d423a6c0550e991d2602a87488e6b015439a472f80aa1cba37bc0550ded003e02a800e801b0154006401180aa004236ec0550db9174602a85d08da7015436946c180aa1b0235dc0550d751c0602a87008d4f015435346a580aa1a92350c0550d411a4e02a86928d070154341444180aa1102340c0550d0119c602a86708c6b015431a404780aa011a021c0550085252e02a894a80cb0154032452d80aa14b224bc055092d00be02a802e86ef0b9c170816506ed298602a8059001a0044007803d0ae1297e02a84db09ae019252bc2330391295602a877f0c8a08d41484a4f80aa00445864a4b80aa1b742ea499380aa07044c4855b0826264a523c31f110926a602a89a8943f02ec15f828c943b015424b85a4805318240144a1580aa004458740dd81360372509c16d15610e4e00a80130726018c0e444e180aa13842728064940f135c26049e389f6) (ReplayFast.packedGroup 6 0x21bc2be879911251bee44a858911b11b262db85571a821562215c86d01f221cc364896b133a1bec163842b0d0218fc31d828d051602c411381b71232169403d8bf68df721cc436896501f221bc435886710c6217440785dd09f6255452246c990e621b407c8a3f0d92099443788290afe21aa364c5b70aae15640d3836d12ca2184433886310ba203c42184fb01520ac450081070df613143648a27163928fe439886d01f228fc1328d2510d128fe439886d12ca35724cec5b7191a1562132c2650b6e155c2ac8387037e1a046854265859e12ac02283a712ca10ac26e84df0d0218fc31d8265197a339c51f83df133a16a2215c4ab09761e242154d6583822eda6b0c84f13ee20326afc8bb10422e8c50c4d598812174a4f3c1c30ab103e6439865510da35642d886550c8a256434082291232134c6b08627045e08f41e1861b0bda08cc4f38d5f074e12ac0f1863907b603e407f85a9034a12dc05080369abf19544ac84d30c4e357a6b1c6551ab1358626e84df0d021a94322822f0c4608f42294d5f88823576433886310ba278c4074d5b8ae6206a6acccdb0b821d8a6abcd570b0a15f441e4d57913215fc4164d5593460704103820304d207926a9c57f1081268e0dd89a29aa310442ab4c1198221004029473981520a8c39c47f189561fc21e9c663125e09d41e9862293eb12ac4fa4d4d895235326a7c4a9058e18e209dc54d027612fa596c5af0aae15645ea8b2c9a9b0b3c31c4d4b897a130c5f78bd50b8a155a6a4c661094a114431c854f0a8e1fd40c58bef0c6a174411686229a8f0b144c94d4597aa155a6a1c57d10e935065ea8d3f982a021c2d44d3d8afe20a24e9c661094a18e44e987f49a7715e441e4ad38cca12a456943658a720d92600c4bb097a267404f84a5008a0e942a283de885726741ea836908560f0a4e9c66108a2274c2a3810506cb0f7c1ee836518011fd633084510a9e151c0a38bef0322020403f87f51a73188c31085b50bfd2a9613a8205040e067c52b81c906be08d4552454184ea0814103819f03ca095c12a86210a820d72698cd31114d34de4708d3711d1200640088568e17233438588ce9a6f15cc4794d35813a04f40624d338aee2272698c8a50aee222a696cd2d1a6213d2696c4151a5934c60a6814706bd34be35d84f51a5b103431141eb860e07aa695c585106d34a65d78c049a4f1d7466d877e9a4b20a42bc886a992f325c6514ac19a4619641608ac0906b15e441a4d238caa2e0434085c69a4315dc42f4d1f8bba23ca68ec5dd11b928fe042820b009628fa4fdc9fb1049346e20a85d89a33133c68bc49b08d52f360078bcc9a2b15dc44c4cf5801a33d24cfc99f10dd344e0cf803a99b7172c66d4d1185422162687c42f07ed26364c686489a1b0aac4414d0b963a12f4119813f00c934261f585a29a0f165441d4d05886610bc1b5807c9a072fbc0d684ba9a030fc43d04cff87e21ed218ac52d04520c52088c15f02d204425f3c2bd17cd24c61f5893099fb09bc1aa49fb915e27ec42d4cfb96de215267cc6810b92250267bc6bb18d133d600780110e19319625a8c6499e721ac43189f910bd33c6164835c988b0fcc6224c7180be31c2677c0bb179d036606c8038873b0e7423c4ced892e137c675c02f0c8d33a6337864299cf1e2422b84290b450ad642182b5101d33961088a5299c71374541864499c3093c0d181e499bf12842354cdd86422a6a66dc4dd0c85336605e86b699af125c32442658b7e012c1328a1d0b5210bc2fe4949823e2524402496b92d6248a59dc1bd00c91c2e2b988d28997076459d405380a61c2c2654cd5810a07f2669c2a5052d3346268844b0a8d333e2b988ba999b1974325835f03121a92665c4a113e133262d98cb4998f071c0d08cb0998b09441714b6384120b82380c4d90d4e256432186a50e0204fc5b1447f989a11fa5b5c01116d5330e545832706b5270e4e187289983023c0458522997f2a2c64f4ca98b6a32a265ec1b1041e08e265dc2c9031e0d7a65cc3f30f4132de5f78aca996b0fac4e34cb387d6052c03247f998da1fe40064cb1900a0fac2d44caf87e631a45d48c5c995b07ac0324cab823e130a402c80500c932a617d8271042206f411c4a11938e2a141f58a8a8de3014c33986f1121202b45084ca794be2b2a652c08b011a0cea50ac00d14292e4e64f8aab1725328e3bf8648994326a464fc2e305c2047c64d4c9d9556326264dc21100c932663408aca992f0fac20b49b7844e26da64ac65b0c95324e0ad813b82760642648c3ab0079323e05c8470991b32340e186811639323611985b703761dfc1f589ec9917070c644c6810c91321e157880c990b142c25e4c8381760a4a640c2a5108d31c60608c7098ff0c7c4444c7d854a216a51cc8f311d228e44444ae985ea2ba263dca5f09792f665ec893a98f328dc21e4c77801e086a62cc23317f2316458e4bf397e6190a5f2c9b303861a025dfcbe5177d31d61f9836b0b4610cc6174c73938e085c0d283f10b4a095c2fe4c7194be11c2637c4bd0976047c1f3806498db049c49d8b7305c6130c52f8bef029a101c27a4911922201f2635c2f5151a30f2571c2bf15c5293e0068a4e975317b45d44bef89a22fba3f2c7e5038931a61f885eb0b45319e2358471017e12c2632cb7314bd318e1f680108f9b))) (q (q (ReplayFast.packedGroup 6 0x245f9863f0d0208445fe8bf9096e0b92004c5b7163a31141908a82800b000c00e816110a622043168a81000a23a42ed8d6317ae16dc2d185a507d608442b14005919e23a46b188e509f602ac3fb87b70ee2282c18f829f0e821d0c3a287470dea14f451b89bf0e421c5433e831d087a0a5c23b81a9043e0344344800903a20974002819706c61172004c7f70ee21a2423b87b701ce2a6c1cf84f90a3a00140cb83350011065e262833706760bac28d85ad0c9105863168a810006065c30988890c5a2a0400181970c26176c68f8baf11de2af459785af0df62ea42ac89070b4a1c5c1c6879d03ea058451488248c27176c6b18bd70b6e184c6a285a2832f000c3168a81032e22246b188851106350c309c5b715ea155c1c38c590ac72a0c6444197832e18b43488a80874b2dcc10d433d9746291c3294197832e1d045054323975e29120cbc0030c5a2a044df8323032e20ac2bf88851ac622220cbc87d032e13ec4fc419790fa21d419e84ab059e058427d8afd08ee03341cb88830ac60e9437d8d6303ea065a19ec87d13ee2042191c9bf00060c8c300833d109e13ec57e89f908ee033442383970afe209c2b18d60867b18b4540833d0d21158e167804509560e945b283dd032e0e1c0408456867b0a7c4df8a3709f62e942b184768647000c19188571ac6216a191c01d000626fc51b86f513160cf44df8a370645181608f82e8867b358c3ff8ba312590c8e4038baf125909963098556803b000c453801d0bba0992158c19f03c90996001801d10ee22bc45188a70afe20bc50587470cfa1d1438a857d111613ec30088490f461d84158826510250ac6158817b0a42181419e833b05da0bbc1918cdc84cb099445446f18eba13be66d8a82803b22ac6b188ae8007000c2f28003003a236443f8b9f1a3a13bc3a08a4489df22d43f9876d19c6236200ec003003a30344404177899205dc28f401d800600741b0cccf116d0c861f58cb5144a1e4200ecc1900060d8419086f1003a13ba395c1750a4100762c488cf09f622544718265003a2072378c57306410076067801d16b211e2190c00311ca34ec0018c1911a62e8c05588e519f21b6c389874111d61e640018ba311ca0c843df877911a60d841e28a470ca6178c132882102f61cac59382ed0de109960b0826499f31ffc3bc8ce3946e26fc496c477074624b260cc003169524b61d08801863e0a7c48647cd91d615cc47146f999c6190a2f2c80110a50d860018d3683370fcc62e41358f9a346a001c62d1502000c32a8cf91249000e42d81350c5a2a0447488af11c223bc1f88003098a130408f8cf680072ebc40387c70f02222446b88bd0c02000a09ac85b0c5a2a0409a851302ce05ac0b684f70c0222f446b88e9115e22243c087c7100e238447780031872131459483f30df2284c5b986d1014104d642d862d150222f446b88e9115e22244708baf11de201c3e387810c020c7c00184c5127605fc3c1819b026a1d0432985db0e6a017c5654135853e28dc4df831d087a0a5c60c847680070a7c18f892b06c21c4c3a0851d0bca0c8432985e30d1e1bb405681350de6245c6b5800312190d8637a8a37137e24b418e843d08ee07541b04cab87e232ac67b41f580fe049425e84c3080e07d43e684f505ce052c3fc8d6d07ee005c10d4d6d87e6085c03c4d21999e22d24cfc4a50c710cb6421832d1ada21ca196c32d0a1221ac434899f1a7a34826b6c6571a4d34f633084a508a218e44bf89e499e7303443f4a81950221c2560c2bd13250926103820304920792540cd6d15822a0240dca1910352b0642188730d2625945604a8190d635b4421886310ba0cb427b8a8110de177418f86530e8226fc50c8cf3101e058469e4a819a4621ca382c0b101761c143b98a80952b0b1c54a4d6d81f221c26b5c917137a0c7421e847706c3074c1b04d6989a6195c2db86428e230b2c31c41f7894a198431c84510e22188c2ac800f045a07dc0e242d185a218e26b3c9f9112d2de62528b789abb1294228892f19b3011c4f24a6b859629ac49747118cc211443884c1784d6186a54fc663059609d42a1851302da2a7a50bc621142e186a07cc86b01f221cc4b2886c954b00340088cd881f32a9427b80f910c621bc42e85dd0fae1d6418f829f148a1d0451b89bf063a0a5414b847703aa074c60b416189560114213851302d605841d24d418ae621fa692c00d0022003c3964cd9801e1e3262acd3311c1312e2bc883a9703103c22b4b6784de06fc2fc4ae7870e0192567c4d50edd2a961968870825b004c09646418c8229d250fc307143d1d265b387488b8f196c5c086d30b8d243614b80d301a22432013c2b1004d1bc656786f082270a8c0894a6b8cce2a924a4c94900c91fe609387f88a6f017c65b412d94d604b21b2c53706c9008600880208c83190457347e18b3e1f823eec6630fb929560318a54923f085c48f40ab899202aa5fbc32718952f760318c5495ab018c5ee494f802e253a525c74915a928fe24e8cd8944f105452547958cbe1e52500c4d908d51d3e13e874e877710c41dd43c986ce0f224a8c23712a117e616485f88bcb13f40ba851e86430c842f286528df716bc634442b932a23e4317432d90e60cb4313842a865b195c269832c885721cc43680f908561b2443786fb01f221cc436842b0d92) (ReplayFast.packedGroup 6 0x1562396cb910e591dc61f9817f17de25445fe43c19876291c18f8d40872b30b41f9817f09a20e543da87a51a0a0f023b6ccf311011d8617a85588ebb167c2ab47578006064409284bd09862fbc5ea87430dfd1d4e5fc821112a20b9a3a1c55b046a155a390c12519091c1e09284bc8df3066c0928c6d187201e20cdc07f0102066a0c8c65709a6283c37c809306062a0c20789430a9a151c61984a903211bfe474879911c1032e093800d014209dc0a480ca8d0f1dd43dd87fb0d0d1bce3b687b30fe61a1a358cc6309851a5642d8a3d104919060f28204859b196416646139852165e08f8277998a0b9a126c6230c32093413b40ef815203ba2b1c3dd07b6102c22b40038c4e000a28dcd5711ca20e42cb889488a7130c3ec84bc87a7236c62588e287030a7c14b4361986e0c8a190c4df0d021dcc55942f5846e0c5a16fc4130729064e119898682c333b437c411394920a1c2604003822622e4089800305be22dc0b088b50c5a2a040c986b085bf044c0b0825d86c222d20d8c3810aad044e001825d088223a40898003058218b454082f3051a09743318bf714d2058422081b105be0b9c69a89f518a90b7e44f89b68363110462a82c105e60a3453489f51a6a0b9c0c989b6822706c447181b10006097422081611152044c46841b18006097422081b111d1064e220866304ea0b2c54f8d2d19562b2c25e806300be16d417a81251752188c1af805908a617dc0c941b182c2000c3168a810362045c3b841b184ba0584001862d15020b7c46688350882198c13a82cb153e34b449d817f0f0e2b2c10b81b10b6a2f7216fc25d02c2000c220811390b623843c08baf022627d46994113900e044c41242cd8c82024a12ec2df06422344001862d1502196404987570d0208c4190865901260f4c3208319059a13ec12e851a87a7196404984c505f20d5c1af831902e213ec4d0851a8643000c4b282df82c234da089ca190dfe1c1c361869502250586001862d15021a4c0b08a6905e60b040dd81c307a6198c5fb82df18c20c8409385c313de155c30c838100fa17fa16fc1c303761bec59785af05be1e0c2b1871687a7000c349862d1502058453481c305820bcc14688ef05e6082464f806508760ca4193814b0e2e0e7e1f884c082c3000c0b086930c5a2a0447786930df62cbc2d78ba90ab20e7c596879d066e0df45458a530e2e1e0c1948a10873f198c13a83d315ae188a0b0c0030d2623bc001869302c223a217bc209197d0a1e08f876e82c3000c3498d1f11e615fc42080030d262ebc3168a8102c21dbc2dc82f7023e327c17383190b3e194c2608741098a052c0a386f5137e27ec3f88d2882c315640df82091516019464f8987023e0ca438b83f10016130a001c16111720584001862d15020a1c45e42df87020b7c65042879a4600141cf80051a46184a0b0c00302c2348c14388ee82c30a1c0b0855f8f9a236a28dc4fb06472f5c32942878c5a2a04001855f050e085c3a18b870bd6003c09282e7199226a2143c0030abe348c0b0862d15021d0c3798721024e1d8428d80810ea61d7405a83230c660a1c67282e304ee34bc5e543238e861d8404081270ea61d7405a80a3136a018c1f58b89144a176c2628323114e1dc661588a48de718b454080030abe1d0c69182c519521c84093876101021d4c2b1875d176e26d405181490b660fac5c48c430bb61314457832388be1bcc4af83228ec3049c197800d17b20b8c4a88c688ac7049c04087530eba0a245298a130ac51d7609380a114ee1fe23a9c0b101ae0282390c62d1502000c2af87431a461c843c147438bda08545c3472187e6000c2af8d230c5a2a0439080811652317427b8a13135224c420885db0f4a0e5c23b89bf0e820c8e19188888e4300441978cf700c23282344ca13065d0a1e09389a9050e0fac0508a770985146e4db81c70466294a1b1c2ff06c63394555807b0a35157e0b0862d1502000c2af8d370c27085c00982ff13b62abc173811f092e30a45fc8cc68abf18b45408003073e184c344828b05220b1c69a82e705c6084410a832f0abe020403c8bcb0bfa02d449880648d1326a417d83eb0abe30b409385ad0986002c61746138c5a2a0430981c7136e08d41198bf905c1184e3168a81058a06f42af8c2d024e16b465885630016144c6178a1307d626a22d6c5d91a3625122b1c127159631b426182d907d632b22afc3f30abe176468d841302fe2ca453f85128abf0fcc5248c75182a2fc43a9439f85fe25ac1cf853d8c660a2a28dc079065d0e7e1cf81c7046a2fe4555439f837a0d8e34089b30b7a252219bc5c3135d0cd6030805f0ba90c864d48065023e31820e8c5c3157d05860e8862d1502000c0b088ee84bb1d044df8a9883a318b4540800302c2074437d8b2f0b5e2ea42ac81bb0386097465089a900ca0b7c1978a1300f202d43fc425d87d60e042088a250f050746001862d150205840e842098b720fac60a8c2f14922fc40ab84c3024e30c20fac9a9136a0a340e180bb00c9074633688e91112347c5d783230e8226fc50c8d29152a20920cbc5b91009058669382ff000a007431d84df0d022f94614812714a6263c1048bfb0abd007617f89b30ee6172c2e6811f100a263c5b88213001324f419740058b6e2f942ac4003800a22f400280030c5a2a046b188b90b6e)) (q (ReplayFast.packedGroup 6 0x60206ec0490e2e142406e40498a161be201fc00301d600a401f804901be020c07d80c7002a049c13b8b7305d20c5c0308bef07ee0762063c15d04260b8417480c7023e1d8207dc083042a14ec12b80fb1362057207dc0fb1509057656c837d00f503ee0638bc681bf03ac02481e30e2e142463680df019503ae26984ee81bf35a41048717193e14241f88c1d0ee225446368c3081bb0fc414384d50fb22fba065c0df01ba03ac1be83870aaa032c03e40eb94de156a06fc0df0ab6155c19a8c5e81bf0df41c3807d018e1564065cc3d0ba9031e3ce860518bd0126092872116e62fba01fc003094a01146a682cf0cae00fc03f8a1b0a6631b40718bc2807f2be40f281b5151a0e6c1034029800618b407c8003065a01240148a6905e60b04146803f15a6010c69a82e70a8226da01fc2f314d22b4c0dd81c31a6a2fbc63084c117aa2cba014c049065a000c33080c706320ca4193802901962b4c0ae8d31089200fc2f580de807f215445c80fb103d00a6001866115a6010c2a0803f0a12037c217838d047a17142e88bef031a00a201fc03f1549037e22485090c4209cc1a28bef0a9900fe38e8b011a4a01dc3928a15019e02a4151803f039e03aa063c32d0006012406f80c70196275c22741d985ba1302063c26d0006198406389a504a62a2c17040df865a000c4a380df00920efc06583c703b205742f58a72889f164444943bf8006198456980430a822cb42ff8509085e0e344d2823d151629f42e8438d84e62fbc25d40df865a012400180c70196251c3308ad3078e31b41c680df14f6057422486210c3209cc5f785d718de0f8c1df438d878e1be40ae8449071a18621e3c5090a160572065c66114d6353402140c78006198456980430a82031c2278a8b0196037653785588197113c54585c50ba218545f7818d023e0f1c0a740c78c42186413985c30ba22fbc545818d023e053c2a6855106b2321406380dd0a12032a2a0c66105961504497461385c60b8408f8127136e30a22c8cd2b11b114ee10a86c08a6f2e2c3094535823e0bd2294c23518b50efe1df8c48871b14dc35d426b98aa23a20aeca1519ea1644692404982ba0cb4001894700922ed20ecc0810df217fa0aec32d0006251c3308d4d00860574284850b0e2e09ac0ec82c50c72081429482570c4107661968003128e19846a6815d0a12142c38b826b008601240ec831904822e141288c171546080411a8065023e14ea0ecc9470cc209ac1c68c17154614d45ba82e9042a2e2a0aec003065a19846a68043128e057403f826b0c360b141028207170a07640de8c6d00f62fbc637461b865a0574135807f000619846a680430092251c30d8241170a305c5518201046a2fbc56585d68c370cb40ae80030cc23534021894704d60e3460b8aa3083a14d608f806505ea2d8a20ec98109790e3603f808304a613cc17482e10402047c62f415d80060cb43308d4d128e01240ae82c50c720e341978c6d0d5606f40d98bef18de10721c6c081024a12f45f7853504e234e20aec003065a19846a68947071a0cbc38b844902ba13545f78271047a08ac309c2f505c10e36196800301020e342ff8125128e198439084d517de09c430d822b05ea0b9a1c6c003065a0e3418c81250cc235344a38d03042214ee17382eb072b22f4457885b0e7220921c6c1250cc235344a3818198da037c0b7818116e904ee125862080930cb400189470092142c284871711de16bc5d44049865a000c33083950276020c224832f071a01240ae84d517de174411e8225045e0b821c6c4490cc235340ae84d517de1744138823c82bb153464984bc8277000c19683950276251c1c680490a761bfc0ae84d109aa2fbc506877882bb198449d815d0c2606ec0e18c6f00f505764d482fd089e057237fcd2500ee161450a453b8092251c330871705a2352c08f85d10c6a155c62f879d17aa0b8425d85350c3d012602489470cc212a46a78d4b023e027c4f985d10c6a042c2ab8c5f0f3a2f5417084bb04820cbc125853b0c410e3600186611a9a010c38b826b134a0e3426a8527823e12f21c6c26b0ba2019460b81bf09e6080209dc661165e16bc5ea8caf13d20e342278547095204ea1cac003024a352a196c0030c5a0e5407cc0f906590e5600183950a12142c3d286650dfe149c2688bef04ce008403b872d0f0d099e1338cc28dff000c3d2866501261bfc3ae879088ff142c284847e8ebb1e941ca82091516044c5ea84b90eba0b9a3d2c0030f9a134c3d247d984221dbc2d447cd872a13dc3e6882704ba1f641b048278f9a000c40986fe8fb31d044df87d89027195c0b047d99ace238a3e6c00309de1e961ca84f714721d044df8c0489df195c27786468f471d0c2ab8799881201921cac3950f23238c3c3c8eb0afa225a1cac00303220e5437f4757903a11566ad8820872b000c1ca866504121cb40bf838d050e0fc422a854d031a1d0c032428782fe24ec6188287097d1cb610484d517de1dbc1088bf917fa12dc6284395800606443ab872d0abe0e542688bef04221e1c120832f17f21d4c3f087b48f0f327c4c08951096e16a21cac93b097630745658395001e247c4c3823318e51cb600181910eae1cb447747798386316a396c0030e5a0cbc5e285bb196d1cb6104800318da327c65087710e5a30e408f876f18be) (ReplayFast.packedGroup 6 0x5d43018a0485530aa4411461b80222f3230ac59310bd184e2c1883a8c0b203c52088428bf7060c67845c597da30a2229c12508a5118e2e2861c83f307e4455428786da118a139c273050d1796442858710fd13d649884f48baf0ac42fc45d5854a215a2e1c227043511ee01a803108f61e9a2dac5930b2a20b22cbc27311d514d62cb88f10a6a23722cbc7bd16ba20fa2c8c27311e20a1e46e858d113109ce1438273113516262ba8868850f161c14343c7878e229a2a6c57b11d5151631a81bf00c913f627e8bb88a831e245a7453b8b0e21a21e3c57511490e561ca83c686af0d5c46f853995ba20da1abc25111d90986130884085ef191c17b864281fb0d6c07e835687f301141fc4537808a080229ac58f107914ce16a81fe8a631d3c47c88588a5f0a946434529854a1072277c2c90d9d11fe66f8b4088af23b4227c8eb0893161c46d417382e62a6a1fec40107fa1472210c3ad06d5107642b858710a10f4e1a5835114350f1e44a858d11b10f0626c85bf187d0efe1df83c10af622621e0c581077f22542c988e4874b09c40de8206872b15d41ca439b8ee6019432482330ab10e562c08892871b238c2ba88da86cb15d403b434584e2081c11a861c86830b0c4c9432d8af6238a17bca5b16ad0b763c2864685b72b1c31742cd9a1a18ba143c593112509ce2c488de84cf23cc2c388e0847309bc1aa81f10471094e0c18a6c84a316342c7882c847b164c44b4213875a0f52104c1dd0ae105e60bc833883ef07dc50d41fb96f6158a0fbc1950286051c23641e390d615f442f41d9800e28020c8c40d08ad063603f8181874a0ba20b0c625007d057e10885b50b4904ee2b6861c8227020c040832e81f7083417340f984ee1fe2075c2590bf5032e27d89c11415031e2ab83871505021616785f6809319846a6403f8c4e0086001862d004203e2014c665010900860018029094a00fc0108b9713ea11441608d5d0a121f741a080488043000c01f866500520084042c2c1133d0086001803f0cca00a4252808506520c9c06380210a1211141a08638818f0c9c1948665094a1a4c4cf80c70a121c5a063c32706520d045de84450e5a2f82042c003007e199401480c7010a142428580210196037633284a50e222b4c66c40cb889614c454582670b2e0192042c03f0006199401484a5059a031c06585cf084231b46688a8b083a0b84092811f010a01946358c23185a03ec01040cb800600a401f8665094a1c445698047197e13442258c1d13c9031e001803f0cca00a4252871115a6011c17b80490a12142c4f2844b0a622a2c1ad82e1048e089463b4049894a19943888cd115161074170811f0f3a01945748558807f000c01484a5007e19842288639018e012469e8d4f0a121fd2063c0cb0a16057c2a740498092000c01484a5007e198431c894708a2031c4e985090a16279406e81fb0e2e188431182530a6d031e3308d490a12142c0fb85c50ba22fbc08f8b79028a0b8a024c003005200fc33084510092031c4e9850b0197090409d832e818f352428580c68093000c01484a5007e198431c894708a2012406389d30a12279406580dd85a204145bc84d1096a2602065c1fb0e2e17b431040c78df616bc0fb403f807e031c06e80cb07a6000c01f80dd019603ac47740cb8006204c08980cb02c226a42ec805f19ca14a20b0c4d107d630cc120832f04a216aa089c209019616ec5f78805042a167c619832e81bb031c01f80dd0c260bfc5da40dd807e000c07588ef04123282063c03f000600a425282c50c72351c32b80c701ba23ba06fcd350519037606580dd04b2092c12a825103fe16ac0de83eb0bb10376197850b024a1c1c3a98d0281972f145fc832f17de142c56540c7807e000c01484a5058a18e432b88ef094a0b1431c8657117a3284024806309a22b2c60e84f701be28e44aa8824807f00a4001803f0226031c0658bb50cae134c323864315060b6c4a240c7807e0c6401480030a2e031c06e4113800603ac08988e91aa623ca089c00301d600a401f83190a2e032c06ec8bd0f02201c444885b104a044c08d82ef05da1b344b18c1113f5032e2528045059e0444197808301bd00fe001802901ba031c47780dd0196085401f8a9d04ba2d2c3ab83c10e72179206ec0cb00fe020c01f8029000603745da80df894a01146a682cf13ca151450d40dd807e000c014865702c20e9c1e940cb800600a406580c7007e129406e842101be0084284844518da03ec616818105c60b84649820d17de15220c0c2eb0227222418f839481f711141d48c63086d037e06380de81bb000c01480cb018e00fc02480210a120fc463680dd185a2a1461c8535138d0376001850902fe1dc42688c9e819700fc014800301962ed400180451a9a0b3c1b28af91802302c0f240cb8cae06440b0847e818f129432b84d30c8e0c0c541844b158900fe0018029094a03ac01f8113008e0b44065808313ca14e4297893b018d032e089803f000603ac01480dd03c603ec38b850918da032a06ec00301d60372089c00301d600a40c088ef042a063408989b100f5044e1f9837d18ea2b3c089418d90121cba0c0c029000600fc07580dd01f61c5c2848c6d02ba06340da83350302156c5468387187a01920c6c9fd02b9060619a82f482bb24441be807c81f703ac06fc50b024a))))) (q (q (q (ReplayFast.packedGroup 6 0x21425084a7007502161ee8111075a2c3201dc0db008a0b240ee80390076035c02c8183010a09bc2fc823306bd021601c803b008a0b240ee80d700b20ca410c80850ade15ac2a085ab10d9035e102820304de072201dcb67008a0b240ee803b14c20ca407e403b96ce011407b80db010a0b240ee80eb021e0f641c380650076081419f80fd12ae0ca438b403b80b2035c01d410f859201142b6894b040a0ca413780fd808a03dc16481dd0662060c0b4810900f202bc03283870aae1dbc43640db810a011416481dd00720d1c1a482050bf2016408881690956129c25081090cd2036c0e480f501ae344c07bc3ad06fa0f6207ac0650ee626ba06dc05f037e03241c9856f07b1021602282c903ba00e413a89710bf201640c1808500be08d41138233037e08e41af811102d21974250810901920e4c06d856d079e0d1206dc3d90c1e16944774085808a00e413a82c912e217e40ed8085030601940e480d71a260eb41be83d904ca17ec1af81690292042206bc2c9015e1a4a042c06100c611340e483870ba204ec1ec40398592011406b80f5021e07745b080f700ca00e413a89710bf2021402c8183021202c406d83ad1a25021622684570bde104c30e4039810a02c401c408581ea03dc032810f059201145b08085095607a447f8163075a03f20f4c38706f203f20b1c10f059201145b08085095623fc07e8085008a043c25084a711fe1504210410f810a1254255862a81fb0dbc3b440f581ae0b2405d8189151d038e16480450bae081206dc2c9008a0e9403282c9008a09d422685f707b20de401d408581ae0b24022810f13aa038c27780b10306036c07a80fd02c602140f4808501ea035c2778183008a0b2408780bf0682077400886c683d327941ed856308160e94032408581ae13bc02282c9021e02c4071808501b603d40c180fd02c600f41d68369002209a44f28249040a06f4279824f00ca103c2d388ee82c7121c1d58c5681eb036c06b883101ea038c02283b107ba110c0b140f58106035c27781830592011407a83a707a60d4c557864081eb035c02282c9021e02c407a8d5511ed03d6164804504ea111c10285f907ba067c1d4803a81b7011421380d709de060c02282c9021e02c44ea851301fa324402282c901ae13bc0c189d50a26038c06d80f481fb06cc265800e81eb011416480d7021e02fc3148d550d8d036e28980170c5209242018b3a810b011416480d7021e02c405f80e301b607a418484ef030603d41d4801104d202142fb8255139d021606b80450592043c05880bf01c6036c0f484ef03060ea40088269075a03f40398373010a23da07ec0d709de0114164810f016202fc07180db03d2060c1d4801104d20eac1d6830901fa196431540f5808a0b2406b810f016202fc07180db03d203d40b1c06501ef06f413785f881eb0de41ed40f1882a13c2071c2c9017606241f240db83660c245ca40d781ae03d4164804501c6020406d81831aaa19ac07880170dad03c607a82c901c6060c1f280bb01b6035c022808113ca058c0b4809b01ee09241ed81bd05120da4032840d081e0b8c69f864911dd038e01c80d701ea0b2402280bf016202ec0788257013603dc1ed83ab01c5095e00b81b31346272c00780e3075e1b1a07bc09b06f22b7c032826f04ad035e07a82c9008a077406b877b076203dc058862901c5035e164804516c203d406b8169030601e41f283ad01760f741ed840b15be33f403241dd83ba09a410244578762110c1ec43c391c223cc2c388f486a323a4470857511e903d607a803884af19040f7c08300fe09a4102807306a903de164804507ca0f741ed818908162b7c5a980648073011416480f7040a1aac164828d008a03dc102834d02120d3c1d3826904ea0a3c0d98be713a2264c0f7877b01ae199401c41ef876215c42f9826711d903de164828f03660a341798be713a201140f780f70fe20f94253848303ba15ac2b784030d4e1a4c198805906ba110c33483d908262a5a07bc2c9051e07bc0d9828d17ce01140c7818306a20e9c07b810f092a18ac1648be7051e07bc1468351060e264c1d3830505e602442b5852d1546115a07bc04501ee095c0ee856f00b2110c1ee425783ca020c12b8aa30ac612141e1801501c5120e16480450fe204241f284830c551aae164828d132609d41a783a711ed1a9e16480450072344c547834d04091a4e06b8183151d19961d684028c4310a421a854e8c130e243dc400798e2030403080070efe18dc1464525893e2582215c6570c8a190c273877e86430a344da80c1046a0192104c6a70c1219220aec1490ee50556233813d164a125c64b40f381e6121a00ec8ed11d6115c00e81550f2a23ba0aac8ef003a115c2ca857b02ba0c24104815513fe20e20aac309064218bc3938917137a0554436432186120a7415789a31326202c382828c84130c242da88ff14ba2e0c5268321180d05762bd859311c6225c42a82a50c5e1c9c48b89bd10da0be40aac4f70c521f2445c8c4f08ee0e5c2b881cd14260a542898319151a0b8c093815c82a705540a9401d91da007427b820911ca0d843a089951209082600e84f70af622041b88360803b23ac477886d08ae1bc433785250a0e1424285801d11da13dc47c859508561d0444188b917c220ec522862f0bb61c9c51582088c07) (q (ReplayFast.packedGroup 6 0x27b20b1c0bf018b12745a8407594be332a025c03100660a6201ec10f0ee613a41818646806f16dc321855708221d8a016c64709d21daa008c41308d5001e008803d000e00b42b080c50caa195c01b80748027012c3294011805a15840628011002a004c01e86550cb2195c01b82ff1aca058c0238627040209dc17181fd163a16dc318832f0aae02040fd89e8840300f417f8011013a0ae20fec2ff05ce318402f81fc805b189c01641fd80c608ac27889b2805b00b455d4163802200f417f80b914420a340e186370dba11b2016c03d0cae031401b802d000d03160088015002600f432c8161013224ec5128c8f06c62932016c8bf13c6205a008c03d0caa195c01b8011005a001c0b0862500eb189c03a8d2100ea22fc4f1845480eb207445b89e3119d012e2ee88c6805b00b403a89b30b9a16dc17f8011007a00dc69a8c610c661b2a016c2ff057200f2008c075136600f417f80110ee6172c060832100ba18dc2aa84728023031403a89b3007a195417f8163009600b400880650ba6030410b823e802300dc209840f140200441a9402d807a26cc32a802d0ba6104c500801113b100b60168496809700f432a8659009600dc17f8637093e0a2c1908043034226dc2de821b049e08120b1c03d00ea26cc32c865705fe276c17381650c660a34190890b0812104c25d848d0f920cba06bc46b08da104c21d40c580ea26cc01e82ff00c618cc1904075807a00dc17f863b01320ddc03a86dd044e14f203ac5c50342089c03a814b057101d606280651aa208fa01ec2ff0c8e01d401e809989b2058203ac2ff0c8a191c20a800f002601d43b5806516e2027452a407580be096a01ec2ff0c8a191c20a800f06ee08ac36e80650b8a052c0d0823e806f0bfc1638b8d05160a340b080bb016200641138065006e191420a8646806f0bfc163828d01620a2c5c68161017600640d0803d044e019432b86590c4e2a9c03a807f0436125c1f485a30bb600dc1248652806f1d0437a82ff058e0a3405d8b8d02c202c400c828b0342089c32c807500fe086c24b89b3098a028c01b4075825609dc19782e2807b01f403d80790751006617f8018806f117c45040078cb2001c43d402d818211b200ccaa113b5004617f82c5155e303c1468321017203042de8b71025601fc0b2821b13b5001e32c801109b226cc00c800714c5006626c89b30cb22ccc0608a628023058443d400f85fe191432389570ee617340a08bed03763182006c71717c200340168a150752293c008800f006e01d437482f906e6165400c4037801e0044006833317c200f467a85b70132176c2d2832f0dc22bd401b8b93010d02661d48a4f005a285415b81630e4e257c199809901ad058e1d4862f149d05461fe845c80ef08c413d405982c6043a01bc5bd1a1100b601681510e2e176c008800f001a00dc02c86e114c20cbc03b85dd17c2186c2d885a30b4a0fac5c98219010e08941004151805a02641d48a4f00ea0dc406bca4500e90266008800f001a13dc370832f0f061ba464e8be0805b0044007800d005a1ba452e870d007b0ea40a88a4e805b0ea45278725054a0044007800d0dd200b417c8716805b0044006800f005a1ba4370803d17c20ea4527862f0e4e257c39486c30022003c00680d70ca61e0c27b8c9904de0f0404c40d78022003c00683190f062e4c2de89c481330ebc3c6403d8022003400786e10c9e0ea4527862f0e4e245c008800f001a24e4580878308820b3c00c402d8e4a0ea4527862f001a003c00887290d8600dc3bd80590e3a00b416482eb04fe0a040d380a303fa0d34084402d801e004400687830e3a0b2439286e1006e016401686e905c20f3c340821b163a035a016c00d001e00441b78b6b0752293c31787310e2a1c9c48b895f063200b428081530ca6147c2ed8be1098a2c741b2870c805b0cc418c800d001e0044370836f16d60ea4527862f0e4e257c5f0802d0ca613dc27d8b01193218a41bc84410bf900b61d48a4f0c5e1c9c48b82950e3a0b24006800f002226f439486c3007a1ad401b802d00b2176c32683d3013211dc2b2857100ed0f4e008800f001a00dc02c85df12e2186a04cc2970d3a026414181a704050f3e137822703f90dbe008800f001a0dba1d7c011001e003401b8059040a080414e82bd0592069c3928a3b0e39058e017816287530ea45b58011001e00343c186e117c2204c37441118b6e044436443a98c4e145c28986250022003c00687830dc22f84374803f09b20f0456543a5894a2df21c9c4e312b10da624c84e3160d0d961b4862906c90de602f821114390dce32e895a86df1e0c02d8be086d300340078011007a016431683678ae218aa0a8c58702a10b3e2ee862900ed05465f0800f002200340a8861a83ef128c02283a7059e07dc040807f13ca185c2fb82b18562081a12bc25711790d4e02383de868b189c31284a508a2198469e899f01060b044bf8b0f08660f7219fc951029a10441b38c5300c909a6209868284cb126c35b4257904a278c444425585ce0b840b2824084930c7c43d4115822a2f4a11ccb730da20b8a0cac509088a151a0adc14502b606520f4ca8305c50726607806482c7191c2df86d28277248c32483090cdd044632b810f8c8a190c18086d281fb254456140db82d6144a042cb6715cd00ee02282c903ba) (ReplayFast.packedGroup 6 0x14243b7811f0b762fbc00684c107e608542cd86c100e616e413b8a8b05d62e3c28381970b6e16bc27b88f310b623d4444874f02fe028403c8bc7034e06d413083da82ff22f40668b5a82eb30e458d894c82cb03e43b7811f0b7605920a9c1970b6e16bc07c876f023e16ec47988d711ea054c457816594be13043e2859f05d20b9c5c7816d0ebe12042894153900e1f1c42d878109ee04bc0ba82a50c5e1ca439387310e661b0c4af89170e2a19f43918153098a131c0b2831f05da29141ff8ae10c0624220b2c8070f0204bc444816504462e720b2c85b054a1a5414180a302c9054e28f851d02a610e454d82ed044628f4074417589ee201c3e38781025e0a940ba8bb10c5e222441287290e4e1cc4361895f122e1c54140872301460594262851f0a3a054c21c80e882eb0acc31787330cfa1c9c48b895f0e521b0c18f84ad0e4610f41ff8339043e06740ba8af281f31dbc08f80f904f6053425e40f98ede047c4b985bb0b6e05fc207807912a2052c07c41978ede047c2dd81970b3e130c2dd81970b3a1dbc08f85b9135209dc509800d130a106c1cf843114ba07ac5f681e105820d9a0cbc1971961106e00585b902263282207c17f07e2130c0a0812700ca055c03c421386fa084a192c05b11d500660a586dd09b202e4113801882fb0c941218652808311dc22e851f0a3a1ec40be841b0d5a1b94020407b80f626220b2c18912d101be312840f11e6128c463843f087601bc31283fd09b2125c0b2443f817a136c236443b894611ac3dc843b0e862bfc2ab443b8c4a239446e806f1a29109e03f810680df23cc312806f081f00fc463402f881a0c0401786dd0c85103632384ed0ed501be25588c7140210341c28a8310dd01b6036806f0bcd103625183fd09b22ccc05e8cd688170b2c497866304ea127c11f8083142d095e12b88d688070524119828906250ff646288ef000605841fe849f0c4a1e421fec8c511de21b404c8161000611ac5bf811f07fa18942af43fd87161dcc54343e994b214821f0ca710dba17344a043db863e1b621eac4e70d050ee6040807f0bfd000e00185b10caa0ee4492886c87a7028403c43d18c0a21821e7c577111d0ee600185c90d020b3a126c2e710d9000e32a86430c8a000c03184e709ba13ac206824d000e195432184dd10c9093632a824d14ea2192126c14d049a004c18940038caa190c3228a830006134c432400390ca189432a870100050ede17f805d05ce027409e8018875f063c333835e875318741a78618856310544a882b086ef063c253855086df138c64a42c38586320a0b9c51f02e61472078c64701e219121b2c16d0a250d8e32286470b9a1b4a1acc5cd13cd09e621a851284970d641af824b04f10d4e1e4842f0b490d362f585ed001906b60d68b288663195c32142c78b4a10bc2d441918b4a16ac20483f482cb2924202839b1689004e313816107c2001c009884c820f0b9c1708165065d02ae0c889e4802705844508161098a0b1c08383e10caa22fc55387670fd621ec46388b1053e02ac18f833112c61b0c22e80130e821d143a38a37137e1c5433e84770f6210fc0d4851d043e106c40086e70081004e18f801286631cfc009c01305731894461410782c20f8400384c50662189c1b1810711660d341d386251122233c4958352820f0d8c16383310c4e0d94262816107c2001c1b782b91096041c40a42b982c20f8400382b913c6203215cc161098a0ae21b7c879108a24cc408436586c6058426283e10662189c1d38625111e22c4461892b118200dc462436382c222821a9c8cd006e23421a6c84f103222ca198c16116250b3e2d888c4858f05841f08007098a045c16582f914ea196420a862509e2051c1af82751186213458988c70afa223c31383a711620ae6499881685630b8c574814100c908ee24d823b08da2c14147c0b700f105fe0bf893b00f109ee10b82e684e70eb41bd83d48477138457841ff8ab2155c0e1838b00c9072606084e508d9061e50188c0822b0ca417040b58652003203dc07b022a02d412d8496822b0c2415e82750cba1a944bd8147199902d603d80390c4a0c2405a8b830b2d02d603d80390c4a02ec3b9859680f70c2415e8115016a0c2415e828d022a01ec57d89ac816b274414580b5046a019420a89ac822b18ec32f865d0c4a0c2403d82bd0c520a34560828b1a6a08d40d98187098212f42048d590f9210b453b806507e6003408a823a830f232455381870e4e26f46af8587103622d20c3ca0317b618ba03dc2bd00fa104c204840f082a323c03d830905162e340d9807908420dac02183b70772077400681870c4a319a0c3c65f030e1ff41ac407b80fa104c20a8c8f11fe102415e807b05e609cc0ed81b3051e06940ff85cf0b3a18942358c070392080c1e8857083ff09d40ff427380f60bcc03e841311fe105420482bd00f2108413d80bf0512010c3128b99180e072613988c880f70af4146828b017206cc0e4807980f201ea0e4c07d08260af45c68409084210541b5804303ba0edc0068b29119501f615e8a9315be072203dc07d00f6003213dc2bd051a2f9c4a8841308e1096e030877f19dd046608c84c0843301fc10c8a8b06520d6a127c18f094e13ba11fc4a300860ac4102421b8be217bc00642018a6e14ca0fec22504f107ee00b80630826))) (q (ReplayFast.packedGroup 6 0x11043f542b186320ebc3ed87eb0b261ffc2208806821f0ac40f6839907d21c4c3fd8807021e2aac60d84f719321faa1f4c99505410e661cc87da875f07b41ccc39919490ac6158873105410ac638a806b00d2019c028808b009a023c027831f0fb60ac43f78521198213dc27d84c50fce1fac31484bd023e12ec07383af15d21e621d7c4bb097a047c01487cf0aea1fcc2ac87a3037e3102161c4ab0d0d0ac618f87db100e043e32f82f9021e0ac432342bb89f60ade0f68b1e854318bc0f6c1ed05561f6a0f6c2b705421ffc01487cf055e07b43e542a185420ade15287d285430a8415787ca854300a43e780390fbe0adc56f858d05421fcc0e082c2856f00a43e780390fbe0184150c0290f9e16343f985d1131107b601c81cf8b261f7a076c5f30d0d02361378c12805300a4401806700d2013c035804d00a203b42c180e68053019c034804f00d6013402880ed01ce00a42bf87fe805302343ed806700d2013c035804d00a203b407380290fa607b40338069009e01ac026805101da039c044808b13ea189c3e582a10fce033c0e784808053019c034804f00d6013402880ed01ce02343ed802903db16143ef40298116023c01489f50c4e1fbc3e587e709f60fa2046c2a703ce019c034804f00d6013402880ed01ce023404486db0d7a15e43f982b7034e073c0f642b780ce01a4027806b009a01441d740ed80d601a40338051009a013c076868683970dec23540ed89ca0adc0e58089011616542c785990ffe1fcc3ef85af066e18a44f38ae30fce1f2c15d8b170e621aa406780ec856f1f6c3128803056e18bc399867d03cf0c7c65241cb89d2072c0f389b90fe5079e31284da8397079c035806900ce0144026804f0f3a139c37981cb046a162c20d87fe89cf079c3ce84f109ce2cbc3ff44f18aaa106c274c7ff09cf1654272c6251005138631487e6800b2bd400283590b6e155c69f8087080a2f5436e8ca2800b001464644db8b1e200a016c6570059048e0918c84899706842ac44ab87e22ea400644a5816e16b4251c21105cd12561f98c4517fa2fba246c0b7134d121e03284e1132d121608f840e833b155c2ac838b036a06fc0ce8064890700bc39d43af93721a1a1aec5af0d0d09b632f876481c709b4333818f075e0d744a8861e81570114071808301551206504829888e7032417344578efe0a2c148829d0146270c317445587e6108463a4447864e3054221c3eb197d0d161a28558887b2ca428984ba887703043b9443999d6190a08cc14d029204641f983d28867133c39043f5802e08921a9c233029201921a2c1b5037e019408e8c7a85ef155c1a985a8810f2bd42db8d3f0aae0f241c3837d0106021c11242d1930e17f212ac52d04f508962d285a9085e0fd20ecca890bf904ae0ec803e820b173c2ec805f046a08ac11b829102760b8412a810705ce2f243d0807f013a1f8409540ff81fe000c312803f119503fe16884a50cc218e4228810508de03fc1ef41058cc2189c31282d1094a18e4228837b070a0bdc1d280ff020a0994576854f044a020c03f8514844b2c3c31083f51a7217fc30682250b510bde5bd808308662c3a168c661094a0d1416840f989c6195c07c8d1705ba0bda215c4e30cae345c5a4842b08261dfa20dc5e90b49103e2078277097a1304216800c881f049449f440d95520b921ffc3ff07b71b7418783da87ff0ffc3b980c1062224821ffc40d07fe2632206c47107ff0e2c65143db8dba070c14886dd038613b43b984690ab90a164b68284872709645fa43678cc2126c31c434b8cce09d4228862286630ca409282e280e7086c0398570856b143c286800c84d3196c1c941ff8ab207fc0e181bb0339067e0cf81c483c71404395413b8c4a04ec01f8864827704ec134852503c621ba07ec40d01fa248a134c7d10277000c43940f98cae138c24d846b0c8e09a4321402590e621b402d80f910ca134c01286490276210c15a899d10d10ad643284d301f20cc415a413b84fa28cc09d402581f2009443240f98b6e21a407c82b5856a21c207cc4970cae00b40a480f910c90bb60a48496856b161c2ba858d10de21ac42f865b0b62181a09dc87310ca134c19888711946210c436865f10ba0acc09d88690cb6161c437413b89a62bd458e81a705d625e2093c86f10da219443984d90276219c02d83670c92190c093853b15ea0e2c68584030a562d42093c4d9174e28045a1849d0a7e049c25e413b90ca21cc26c886f10da18b428b82ed02762e9c60383eb06ce098626c826082771364437886d0c5a0d9c09d86490c860d2c42182b505d619bc4bc8683069e069c1c2838b0086081c5e84367816e14ea176c51710ca21cc26c886f10da18b417687370c290d2e3248643069619ba176c4d9017a301c24b83eb04c32f04674423b937a13f20fbc1bf0da507ae31a83070585078605183d2835b1dbc0ff415593ea07da093c4d902a90486090818c817325941fe4079817201e2090c12100f102be0578078816702cc03c40b1816201e2064c12700f1027604e8078802b0054064412b802a04aa0cec4e50475065e2db80b7119505fe2bd886a82cb2fbc0d6411d823a01e20b0c86f02a7165441440f984ca058205bc0a10b6e21ca050c5bb0ede047c0cb80a102c2297c0b28a3f04ca08ec05b87c104f5028607c81530a16) (q (ReplayFast.packedGroup 6 0x189413540e58c4e189401080e500c60fac5038acb149210f44f0843108262534238890f013903963138625197e0c9c194800d19fe0fc460f40e38c4e1894010800307fa1364241863114022d1452484c10b7e035a04cc30301321212068c3c100c902ee205892f059609d42f6849f047d02b61a281bf036a036c25c8065051e0f4a03ac6270c4a08942d2808f069a048c59e816480971894025834c80af01244fa80fe809712a43308627000602041dc81850096015c2a7854b0c16023c03a89b90aae1e741e485a8811f133c0104075800609aa02bc50b1195012e3308d4e806b094429c403382ce09e2011c58910d500760118adf0072007401a8337003a00e401180350c52023c2ca858311c9008e15f828b0066018c00e8039057e18b402581c70c520e1c01183ab06d60cdc2048068809706ec00e8039006900ce00e8039057e18a41458ae30386299a011c0b10519007e12381fc803b00cc00e8075060a2eea00ec033003a012c15f80e50176007c1798872803f22bc0188029078a0ccc31787310e2a1c9c4de891712be1ca44b1827d01c622f45b68873175e015c26384c9047605f406880ed003e11843d880ef0d1e03a437186ed0a42008c2c380ac81df0cc420c84f9001a05c409540ed806200a434d86970d1e1abc58140e3892628c205dc04b003a00cc07283330612110431787270e6226f438a80bb0eb6038c262863b0d0208740768b6d0eb2218c43084fb1462147c098839d10dd03b65b48211036e246423940e38612287c66b40bb8066110418482bf11d621b45b489d1017603bc22440dd93922312019c04b00660c145dd80dc8067012c01980dd857e232c18489d1014602ec07184c501b9038e66b88c481bb28c44504033894202fc0198ae2803b007432f80dc803b232c253818f003a03b456f813910e6063c00e84a701c600e40768adf0272065400684450a922fbc15f81f5039e074425b8a67076210dc2f988ee83a303ec35880b0839f0a4c08689b7013e0b9a0cacadf066221ca071c4a7031e00740768adf02720afc0c784a701da2b7c0958872803b0afc31685090a160034071801d00b621cc1798327042a0b82095c32705c2091c1aa40e3894e063c22880e3122903761848039057e063c06e404b855a012a077c773191503b622584d10a9103762e3864506be08c4125404b8072012c4208039106e161c41e84411065012e01c804b057e0a2c14681bb038602c45718337107a15ec41c89ef01ee0404109404b8096023e56f8039060e26bc3b7883a809700e456f883b106e161c533883d0bd211342d983a8806b18a45334033870a11ba018c0330f8600d43c58031144500d601a803180621edc0258726806b00cc3e180350f7e18bc2c387b3011e03b43cd4035806a1e3c01987c301ba1e7c317858d0f6603bc155879a81df00cc3e182a50f2607040f540ed806a1e3c01987c3054a1e5c52e879281bb00d43c780330f8618bc047879b00720a943c9408f8066037201ac0330f8600d44ba80310f6e012e4de862908f500d601982ad0f8500ce01886250f6d00c6018804b0f2600d43e1857b0b02160c2ba87bf0f3e1e3c3d981c1057a25740e88ade806300d43e1879b006600c4076808f0e4e245c18f829a81db1e6c06ec2ab0f85012e01a87c3054a023c39389170095023e01a8b0a811314b410b8314806b00d431387a6807f2c240df86dc806b1eac01f87c301121ebc01a803109f611f434687310aea1ecc3dd80b70b061e3c4c48a350f25022601f87c3006200d404487bf0b021e7c3bb85830aea1e3c3d987bb016e0d2c4c4879b05661e4a044c03f0af61f0a01fc561007e022424d84cf011e03743df40e7807e126c32b812a81bb15cc2be87b3160e1e7a045c661007e133c132849b08a22de40ca814301ba2b12044c0890e061c6404587bf011f000c3e3408b806600d42ee856681131ebc27d8031006a11f2035c11d07a501a62ab88f680cf18042208051918e000c464404f83061fb4277404d869e081410381db14ad00a6403808b0052200c00187ff00ce01a4027806b009a014404480e70ae615f43f985250fbd022e0148803011200fc3f5408989ca00a604487ef009e0144033806900d6013401486f30aea1fdc15d84e08113201c027805100ce01a4035804d00521bcc2c387ff128e1f5a014c06b00d2019c028804d009e023c3ff80290af6039a014c08f0ffe073c01487cf01de26243e981ed0112022c4d387e301da1f2c4bb80a9133503b601487cf01de26243e980ed039a07b431487e705760a843f78727122e0a64066824f03ce1f6a077c7fb0b6e201a047c06b00d2019c028804d009e0d7404787db00521f3c0f389890fa5023e04780ef0fc600a43e7866704ea269440385c10d060dba077c1ed01de18ba0f3c0ed039a079c18f8c790db503be04780290f9e07b4044808b0e621aa415b87db04ea199c4d287d714ba2a2c3e98cbb01de1f2a15bc7330cfa079a047c7ef03da01ac034806700a2022c026808f009e18bc15b873109ee1c543f58523098a1f5c25e8527024a12ec2e882c28563122c3044245848a194a0f3c1ed03cd043e1ed847107161dfc14840ed8fae01ac034806700a20134027810f06320ebc3ed83270652003415887df07321ffc2bd87f7076203b42b84399821e0c641d787db100e) (ReplayFast.packedGroup 6 0xcd423887a3084201e2068c9610942011c1c487430ab6269c0cf8ad90f3a005c0868a27066a0342086cb550712269c246810d0ae20ec40c8410d8be62e042b483d8821706d43f4410588d611b41c2828f00c903fe08784670ab903ee236846b017a0e2c1cd40f991ea288c41240f38b62169416c864481df075418d829481db2a0c58e81f715e9036616486c48177257447f838715bd02ae0a18198814b069c141408d95621a840278590809b1d94558848f00fe013405586dd09d6136431f808d10de1854438408d84222ff41bc822507de18a4168404d8eca123c03f826d156201345d082f90dba13ac26c80e50422023405980d905c20d241a1810c811b123c1bd83ab011a029467380bb01e60f5a055c76500fe09b45588ba1009902361da8a78809b2ac402785350b220b2401c84a10099013e1368ab10b6e2bd42ab838b07061a0c1308225163a089c36e404d808a09b43b28ab111ee077402680ab07be09cc1ee838507620034027818303b6023456d83e4815702ac1e583b1084a2e044dd40ab8f12158c21480ab159215c2074c04513d5039e27586dd09b22a0c09680fa81cb13ac36e84d9041e0fd2071c79d0fc90346061847081772e6c288403f96720ac43b9803e815b01e423640ab8be616aa03fc63b184a125a037c0d902150146201855c804301fc0928021002e01440c0816d097a136447740518042066c1f98b2914be08445fe8237173500b661388ec8043049403784bd09b200b463d8b730652014410884270466254401085a5015606942b5835081570144092806f18f6084425e8b730652109c01084d905f608bc119843302d201fc1e984650166095c31483bd03ca08045f4406f80a205b40b58c6500de2ca2028c0210102114c0b68c6516520fdc030812505d204840d081a3024a05b4028898f11dd01460928b7f08d611c401680c302061284080820306ad00b60928081005a01445b982e914be31ec594816b00de0fdc0908409099501be09282e316e60fac61c811900c9014602880a1123231141088a5e80a3005c0168125031900b6092816d18f600b43a1812502da31ec0b48bdf0706028459e83d2805b04940b684bd18f611a43a1402981921302009cab51a2220fa001c0210006232a003cb2f136d000e0018627004200b4553862507fa2db44328007118622c442688c700262ac40144013800600844638865000e213431388b10c4a230c0168b6d07fa2a9c01486590126292c00980bb118100a62ee876710f6092414f8a4501961d041d083a3146e00a2024c2ef02f100b601680ab00b60ff2016c0ad0042228407180490042189c31688b1049202ac32b805100de21342bf8833074e205c39c82eb005a0ff2037c0210156195c06e4049804218944618021009201bc2c2888e80df00844194049809200841e788c08093008443d80211196351c0378049004202b432b836302220bac454831f109a1ce440b406f8c4e02b44468577116a22f408888b88093008444780d101c601242be806e81c7008415c40d18c4a034428d40ad815a034600180aa817715e441940ad804202b446540b9930e041a056c0ad09362d4432b842b09c6190c32382ed01f102b624d80ab16a2195c271836302ba190a055c021119500c60188172805300a448640538052014a013c029004d0276018802915e5023e01480310d1d022e01880290ced01f601880290d1501c6018802900e101d6014867480af00a4339404b80521a12010c3fd00ae01f402586250c4e023c60e80210936346413280e700ea07240458c45149201e41f58065036e0764572408b8826019411b823505160b04082407580ae01f402586250c4e023c60e80211a320994073813b0866003410a8b8f00ea104c0328237094a327c3f082590f6901d63128627011e30740108433001a0854025826501ce31145248bc5130e111c2d283eb04720d4c0ec809c80af01f402586250c4e023c60e80211a32099405b838b033a15640ff879d06a616942fe89870275012e31386250042126c68c808f009602dc582838b137206740ff879d00e9012e31386250042126c025804906ce022c16287a88097189c312802109363464055843f00ae012c4e640ab8c4e18940108d19011e30745bd849b008e0e943d48b4503922ca404cc34d0ded01f63138625004202b424f80e907fa149403e800301321f4203ec0ab00fa189c3128021015a149405c870b0cda1db412e83a713c61d5a05cc6250c4e0084056807d0156055412b40ab8c4e189401080ad093e03a41fe8525176a04ec04cc6270c4a008404c80d080fb189c3128021015a02e42928bb500fa189c3128021015a127c07483fd0a4a02ec4a9825d0e1613ec0718a5f04de02ac3ab813b15160cc464f8319064e046c0068a371a021d045d640e3817218943138021015a14941fe80bb01ca04ea03ec6270c4a0084056849f01d201f407140e989ae265a071c0ad07fa04ec31386250042127c1608b97017214941798a6901ca2fac4db8a5f08d20b9c11a81b708aa0322056c3fd01c6189c3128021016e15640748a5f188a006c21e83eb00ca02b406081bb00d6047406d8c7a815b189c312802101c602dc0748a5f003610f41f58c450ab202b403281c50276329c08f8365187103a607180b70ab2089c0dc8233123211cc09d40e381c6)))) (q (q (ReplayFast.packedGroup 6 0x235c33d882501c20f4c06686fd08f1038605980f6819721cc00682150a5a09da005c87307e6002c08f8099824a026400188730016021c1e1400b81c222f41f9801710e600544b98889001605b428588d705c6254419f85a306d6176c1cb80ca801725cc00b887301f232e43758bef0016144a07cc27917de313424a8211046e096417240e187e6005c43980e1002a25cc28782b5042a30542d5895104820b92070c3f310e6047c092808701320202043c125023e0fcc05087d9182a01940ab800c8103000c1e1401590e6005401c839f098202d422140398006033443988f5010202d419483f1130a00e407084c3117a23cc27b8b5b054a164c42d801d113902060018873019a23d448982e9197e216c10a8407098613dc15a88bd054a2d6a00ac8730102021c07c84c5002903e61e988730102002c05a897301f20ba410a82b481f3000c04088bd10e623d41e983f312e613dc00580b505c6244c19f836b072e03ac494400b92e600e4284800b016e04d200ac873029603dc4b98015122602d408e850909e903de00188af11ea028c22f89630e5228c407580b101f103ae0018c7d11e90206001887311ea13041f583f307a6103c05182eb151626a4444885b05662c4201cc003119623bc47a85eb0df6277c00188ef119623d4439808301d60fc4261808109ee22f437d88e1073e33dc49886eb029a327c07b8991019a03845ad82a510b6163401c889c81ef000c45788cb11de0e7c67b814702960534634808307e2130c26288730df623d464f83d3132229fc13a836d05be150c33f8343055e2a3c41240eb856a32aa06ec00311d9029e1ed8646811f06842e14011882a0042043c4d714be2a2c2514059829a0c5a025c9a90641010609d887080331b740824007918a010443d80031192001c42680191182232c07587290d860acc02582eb15ee09fa025c8c5000e213443280191182012c10888cb0b6e03ac3948963163a131436e891b1141012e46588c50b6e0bda00cc0031192154c0c380031192010443d8007109a232c07587290d86017400c888f118a258c02c88bf10ca16c402583fb06ea2a0c45086490dba084446588c50b62106c04388c280bb0acc5d5404b803201041248059117e010443d80031192001c42682b301d61ca436187310e2a1ccc33e80490ece012c300805d014e03c40f1808e814f001c42680eb0e4e26f44af8059117e13fc329825f0bc62c84458405d800e21340758727122e257c00188c9008221ec159805902fa03bc591404985de01241408651026d0066001858d1191001e07b80031192016445f80191142232c020887b0ece219446280dd05fe0174337828d0c0216c414e89b30c5e131439487310e6628c44b187150cfa11741b68249000e2f3c0e08817118205ec053867b126e0dd42918339067613fc11080f0800f010446588c50b62219400188c91066160c461802b000e041a07bc0031192016400c88a11196010443d80a310ca231406e866f0b6226cc26280f682130bfc3bf85bd10d903de1558a308033042446580f70dba2194462801904220eda084c8cb01ee1b741ed88c100062324432805d037a2ae207bc8cb01ee26cc43240f782320b3c46540f388e2043c1c58555194503c602b86ee81d7000c08d88c8817719241758b6e810f000c464857502550106465808711862194020865d01d60ca410d80f31189010600188c9118e01040c380871186000c464801f0211010607b8003119202ec4268087054a18bc39388c50e621c5407888b100b222fc11d89bd0e52258c43282f90666228450c8b2b0b0e230458e84c50b260102075c05910ca1a8407540f780b22a9c078c087164103ae32e82f901e22adc04940879196021c07b82f906e62312043c003119203ac4658111111e021c462412b934e230205dc8cb118a04ac05d88c682570c241b940e789da039a08cc0031192046446340e58b6e03940dd8ca307162c62091c2110da504160e58104815b072c05641218c02022e045871e80b32194465812100b22312090c8cb0cb6231443288c7000623242ca8593030e20cc076888f0b6e26ba08dc11b0c5d03de07b88c6823b09640b684350019046e00182a51191046607b88c30b26061c00f888e816b0c9c05a41118006160446440bb8c02000c4648187000623242ca85931066223c15e80ba821b260c05641098b26223a07bc0030af62322075c57511810346069829702b22d6a023c2c9015e042200fc9a7003e16dc24688ca803f007c4cc83890e86269c0688a2708ea011c14780f511dd011e436896109420e2400f88ff134e1d0c0688a2708ea2c944cc8421145e03dc0238a43085e03ac17240f7803e0e242ad83ad01ee07cc2b840d1934e170447740478292254423a401f92c212841c4855b134e007c04b85d10b5e011c0dd81a110da0344238895116ed0346592835305cd01e627b8aa714be11fa023c9a7003e16bc2e885c107122b64060847112a205045b88872803f25844d3801f0ee60e243a186dd08e216dc2e584a10ab603043ce8353164a093200fc9610942011c07b849f16aa2d341c487430ab6269c06881bb00f206b42dc8669018211c44a8814702820a341e98111021a007c16b821901c104464d58aeb06b60b5a07bcb550712269c07b842108462e0203cc3890ab606ec3a189a7144e) (q (ReplayFast.packedGroup 6 0x2d14338846b08e2123c0088b2513b6049a026c18d19ae2c7409e8b4508e1011e0c6819b008e335c025c11f024d011e45c8b390c5200a201dc18d0c92066c093811f0ee6335c2274033899a01d4384402d804206340938111016a10b40428773023500860c680db0c8e190c1758109024e04b416e843919f50046093818d022202d419380930686008404c846d0022012c592819b085a001a010c18d02d204dc0cd8165032a047c02581750ee6030c0104013823e005439a80c88007011c0968013000500560ae85a28027019c00a4003808e005402a812d009a1a0c324812d002601340c9806504de03ac341808100aa00b40198045008e0a740018cbd0076010404480f5858e05b201dc04503ba021c673800d0076094a075c12d009a1a0c0238013010200b45b3806503262c7406e408999c23352026c06300c200b407a812d009a06140318013010201540168045053a28b41a78648809b0614096874d000500ce32f810b07aa0ddc2258682805b011c075802d038203e2016c0eb008e0154040812d0a2e00b404481550c921a0c06e804d02b2168c0038033026d05560758047005a0634044402d805a03ac0aa8003025a011c0c9818500ca0154043804102db08445fe80b5032231420aac02d01d60154009812d0006116c28b8111010e116432486830616056420b89ed02aa253c1c8415f8992131c17880750da900b6023802c829730540068181026d050e0b5819d02d9021e2f98086827313dc09b40af815e168a085c65f1976192c13786d281b3168c0af80af82b20192023c2a501b2175442d8593028602040098045054a0154096829d0272052c0cb862916ce042c0dd81890aae0df402380af013e064c0a741978baa0a940408013025a164c0a5814316ce03d206cc055025a036400441418b02214a06cc65d034901560408013025a0a740cb814100aa09d40e480d90b1a050a06cc12d0026020402a801504ea1a9432e80d8839301145168235040d01662bb805880ab04b40e5800901ba010424b80550312064c0e441cb832e14a20e4c11f04f6053c057815d000d065e0cb800281b30c3406c416d82da05ac0bc8136838b056409b41c1825a016c00141bb861a03d2043c16b0b45021608f8006808f01141be8047010902062978087054602020dcc1b9003e238a0dcc54d01b906d60b9813682eb03240cd416d82da05d403241b182e626ca023c189008d063e0c780c90c9206c4541413193fa04c408f80c914ca155c2a28411026d04c60cd81310326061453283f71a1e0194211827108c506b65388645030a2a0a0c1c1930305023e69a808e83070614032408f85ce09dc0474169830605a400641a58c8a190c0c28682834704dc6018006825329343878129033506862508996833f16d45a3883c820b0aac1538104833b017c3ec40078982001a0cdc4bd000d03260648006833312cc003419587da001a0c9c4df000d064625b8006831f12d4003411f823e001a092c125000d063626c8006830f0f9c003418589ba001a0c1c50f000d0606285800682f31424003417589aa001a0b9c4d3000d05b6268800682d70fc400341698a1a001a0b2c3e3000d05761f9800682b30fac00341578932121a079c3db01e5045608a842682ab10140fd40b7920602da0a6c1f90111052e20e8086828f343406e4143990202820a0cbff007103de13180f6827723ec044413991fa021a084c109001104de25d8006826b12fc00341318986001a016c0b700b215f40504003800600b2096c0030a61004e00180128257000c29a411d80061eb2034c00300d1046e00185908233000c169411180062e82087c00305ad0416001883e81f3000c46a40f780061df2070c003110d036e001866e8197000c16a40b7800623c2050c0031135026600184b08113000c456408780062162040c003104501ae001862a80b3000c47340398006237a014c00311ed0086236847109160e3a00dc5751101002e0018ac70552221a004c8ef119621cc00481250016032410b801b0b561b0436f87e107e202d4197401b801221cc00580c9024a047c03580210142006a010c00910e604941a68080803732d400d8065001a064c5444015800623d2005c00310e60024043811f11ea01ac62286bb04cd002600588730042002417182e704f60844207803902da05a42618cb307a5002600188f5002a22241558003002a23d40108873001226a417e83eb140e022401488af098a130c01c8a3102d6078200ac02110e62a2c1f5894d00290026001888910b623d4175802110e631fc02c809901120534566887318722f240044099800623d41e980cd12fa0e0202cc14904720bd416c85a48043000c439809907d60fc42d0859b05d20b9c5e280b50726047417589a9001a008429884bd098a053402c8c5f016e0f4c051885b12ce22ba05bc873187a000c0e6853111ea22244be8ba48133130c4398099086a05d401484c517de297c08e82e9042a0ad406d80f707a5026610882e7046e16a2005c3f300161302035c873023e12dc0358099019101ae00184b710e6049447a8217129a16a41a680b704cd00e600588730072032425b894c807321cc00580cb00c205340a58277193e09ec035803902260032065c8730196085c12a40cb8006002c26288f5002a222406583f1130a130c45e84f70a12) (ReplayFast.packedGroup 6 0x9ea019c5b7028605cc016814b02b22a0a017c0d10486022a016c1730c91008608f8aac803f011c06e4019807606c2008c0110082006401780dd0023004401685c1134e007c010886b0b02217a010c021002200b42e0804d025a06343248a83071602ea010c011005a01342e0801f02821f5200fc011005a008400885c114a22b4404b801f009a2a0c32486dd01ce2acc11682270c52038c08a896f022601ca010c5c114a22b4404b801f031a19241cd8233008604fc010841b0bd2066c1dd80910ae100b600c801101b61d241f0886c802300b40088040805b00b400888690aea18a4435402d809a0064096862f0e6619f439887150e4e26f439486c3002200b422d818d10da30844218759024e2db42d8886310ba21a432484790092017417580cd006625e4140817102f606ac05183f9101d004600c802f01ba00b400c804d031a00bc02f801109162cdc035846c80230064016802f006a0164008803880bf12840d0846d150602f40334011809a0064096862f0e4e26f448b895f110622e461b8477063a05f43298011048a107c0904059803200bc0268854805f0634017806901b500e600c8b6c806b063402684f70336047c033830115060e1403c402d805a00d401c80a10c52016201ac061005900ce28f8b27006500b603a818d006a046c00c804d0b621924175802d06261cf4114823300be11c423580a301320404081820717a20104421812d050901d64368035831a046c01a80698b621924541800782b2001c009c013024a0d3201ac0dd009a0064096862f0e4e046c02a86a500ce00d4236847101322d1404a837f026e056c09280c9077609e404f8069023100d600c805500ce2a0c180811b0d4a2494026806300ea2d1404a837f026e049405987c9001a09e4218812d0c5e1c9c034803480eb018c2358103020204b43178727006a28b430b8611082e1acc0c380b300d32efc0ed857080c70264592809508d5015608f809508e211ac05e80988077047c3b9402d829204fc2388b45000d00662718019093a00ec016865b08a215440c586a50c8500b6031802d0076006424e84e300aa0102031c0dd005b00ec00c849d09c60da40168055093a138c02680c5034211ac05e806506f6335c11980b30e7a00a4074812a80ab00bc0d0807f150d00b600c849d09c60154026803b0032127400184e3018a06842358a83005a0dec3248235045602cc3178115020e1c9c041895f03be1c3c09c83608077018c01d405f968a16a201dc019093a138c07d811a8033138c01d84990032196c2288ac50aa205145af40198076013402f849909c603745a880190081017e01d807500be007c1c485b700d1017e026807500761264271805f0a7621ba02fc46d00332c9402f81490602030c00c405f99ae09ec02f801880eb00ec24c804d09c611ac5a8806b964a025201dc03b00c709a44a3886c807700ec02684e301ba046c58e8063008100ee02684e3007601ac03a8b1c80d70134035807580c6049a035c03b09c6191c66b8127010a047c5a28b43033500ee026803b00c621b2021c149027e0254238403b8236013402180cb09c6191c324803b0b9a01ac59280d708e214ac1c18555026e0fdc0418077040e067a035c19b012a2d0a031c4e3150600ec4a18785167e001a028c855103e033c61b8cd2809b01343bf805100c603f406d85bd09d6056409b800702ce0d342d14063809a0bfc43640618c520e5202ac08108d9014602680930b8e01343bf84eb00a2046a026c18d00aa335c06086490b6203f4026808901b501560c680551996013202ac04d00aa0224030806300ea1b72031c055009a2cc4026805500c608242368471079a0a44146810f03e215c403540638112018a04ac007149a066a044c4e3093211b2033c08900c7036c323405580c60b6c02a818d0e4e257c060806300ce219c604801101131a94324406780ce26ca02ac04d09c6126402a8081834604a4235405589c626cc02a8947009a126405680c102ae06dc1068115020e020c0ef802880eb0a440db8074809b06340264075852206f408e404d809a2c7432485b10235013602686490b8e046c02ac43b01e5013602a80610c92191c06d86a5018201342e4807480ab015403180810c520e32040c09501822ab202ac0610c8e192406d80550d4a2d14042886c80c3029c03080da80ab11c423580c109120152028c77f05fe172c1c5805108e1018e040816301ba02042718063093202b40448093861e0c440ab408999ae0304148828d0366043a031c0dd01fa020427180630112030466b82ff0efe05640d1408989c62d44238852b168a04da040c08101ba036c07e408181ba16c40c689b3008101d605f89f108e20e3c00b825b038e30d2031c3db01ba2c742db80f301ca0bfc3bf840301fe0432030c5c107b6328c079864900c2018c144875080cf191c02ac6a501b5013604c846c8097041462380e0807700ec5928007033610145a1403b88da11c42958405026d00b62e9802180ca1b7423681490c910046010801105f2049a008c021002200ec093802d00960c8c475801f0891012e0c6864919ae16f408f8085085a02d40f4402d824e00ec0c68649005a011c66b85bd023e07a2023c8970b2623aa008c18d0c9213dc27d81370336011c02688b90022012c3b94011831a066c09b802114b6))) (q (q (ReplayFast.packedGroup 6 0x12006c023004a0034548862f0e521b0c393895f122e1cc438a802f005613dc00f886d00320084262863b11522154548862f0e521b0c4b1881f015212bc51e4023804600be00680250002007c2db8a910c5e1ca4361802f030606140a9803182da05ac0ce402f963a004417583d0805b2c740d384c5050e2c62012c01f07fe007c01281b9005a00940038099031a018c236402d801a007c0c68b39033d009600f8017809e0002006c01f000200340038025005a00bc4688be3002d00be016801f037208f2016c01f004e16dc0008ab30026060c364802983762c72013c5b70002269c0464025803e009401386290052005c27b817f004200b40df8182805b0064010863b0ab1008600082f90042066a00bc0030c5e1cc438a8727122e257c39486c3000221b400b81168057005c4544029803e009401f823c804f008c012c003003e18a4013862f0e521b0c012857b02762bd440e80a90149009e000803f0119009600988428047001c468401f803e21bc2c38869003f007c00988ea803f004c224401b80020be44e4801103260614032821115560b9c1a180de802f00cc00180010666207c42a817d176228ec0bb822302be00c200ac00106121a6404789d0802700440008193030a125c032821101e9004600082f90c92335c042816b0b3e02d45d9400d861227fa003c0010f2a001a005c07b0001001e000805b08920c94000c0070082007c0008007000a002c0968c09003e005c30080110eb2217443088671086240439487270e621ccc4b186c312be245c4de87150cfa087c2818ba5052e00bc431862910d6160c07781d3001a194c36485e3078a00a404e80f103c5003648087330cfa009a000c0010082001e00b801f0b62001c00f80170b62004c00a800d178a2642006ca8305ca08440068648802b16c40098a8309460052003c185000d0056012819b001b064c03240018056008c015801b063e002c348801f002e16c4009802b001a04b4300802d0002007c00b85b1002618bc399867d0e4e26f448b895f0c0200bc49a829701de033401386530bb6005436f83d3014628c42628175000e2a0c17182770d11009e27f850100fa01c435186bf009205ec28c8b351461000631787330cfa1c9c4de891712be1ca43618963006623644298375005e0a5414b8b2b043e015c34f86b90e36163c01380350ca605f4036800103ad00d627b850103362cd43a5402d805600441e3402b80160034096862f0e4e26f448b895f002e00ac604860116da00bc31488628057007c00b85b10bd2168c0ac8015002600ac36f80d915060b8c4c8819302e9006e00d887e801b005c00f802d001a008a016c5b100260bfc4d982e70326061464d400d802e007c2d8800b0bd2021c33c80150b4a05643bf8ca3032606640c8803901b2083c113820b06560a4400680b1013602ac0b7401f803e0372014c4c702a1007e436800b002e18044688c37028e220c480872712be245c4de802f11721ca4361801f0c52238c0148855005a184a014c011005222a2017c4fb0076194c494825f04860914045400180020352016c0190b8204c44fe8169031e09dc175863f095a02544934029802e007c2e089b3098a064c0c2806503862bbc22b401f803e0372013c7310d521ca436189630b1a009a00fc38d1106236c00f890100521c9c4af8917028e30dc32985db174a16340e683b3112d00a62b080170c020b34393895f122e26f445c8147186e11dc329841f005d007e1c6862917c6007a012c1850389005e0058025002e036c0168040804b005c00580db006e0094014402d8872064c0c28a830ed5009600b800b01b600dc2f283710c520094016800b0b0e2e7c5224025920218a4012403381ee1d52012c02d001617842ef80250086005c06d87290e4e1cc439989630d861c5433e8587116a0c7c155823b035204cc4e486f3043e2142016c371001600b4314833c805b18a42b0800b174622ec05b890112521c9c20f8917005d009600b800b01b600dc005891c802f005c06e401f8016234200bc86d0016036c2278a71002e19146a88a82802f002c06d844f002e29c200cca71035a005e0c98772801700944a3800b006a011c06e400b803205840198019003e00d400580170c5216dc248801113fa00b457a80370aae0bac519863f08060df41cd8145007a012c2bd88a710a62ec440e404b9156215c5d88820807b01140374033806a006400280168033006400bc8eb002e0cb2016c64903ee156200bc629001700d400b800300160d040254017802e010400c80dc802f009400b8019806a16dc019801f0aae2bd41c38a8301da1e7405c4017910621b401a801f007a145c0088173002e00643b9863d025e047c42a8775115222e461b862f0e521c9c39989630d86245c33e821f00a2062c0a780a308be118420080528033031c016401782e60bfc1ac80190362263c63082770b962644089801707ee04d2024c33b035e0ce201ac0350049010e008814c806b010c01a80288087113c06e403385fe26cc09180b8803f007c08d801100661b2201ac173006a010c0c0817906f200e40068303023e09da021c5f50be6010c0c0800c808f00cc012403582e6010c1bc8034808717d42f9800d024a04d40ac859b150d00ee28280d316b500e624b80ae806b05cc0da815902ba2a0c0328175023e) (ReplayFast.packedGroup 3 0x400f800f16ce060c02282c9001a000c00382f9003204443b9862f0312047c39481ef029e1b0c05188550506069c1038203068e2a34206400f847a003600f801110de007c008800f000a00340a940118b6e00040088183030a00c2006c001002a2d9c006401580261b22007c005003e063458a801f004e001c002886d031a044407d8773091e0152006c1830051001600288eb001a001441082af0c5e1ca436189631156007c0078857003621ba007c0a9148228f4175802c801b001400f801711d5001600f8007004a0034002886d00020c24007801506860b8c69a811f15aa1dcc0c18110800b0034012801f0036)) (q (ReplayFast.packedGroup 1 0x102000c0010cba06942e486a503062772001c0050006000400e819f000a0004001801d003e002c1df4003801a23ac001800d1a0d000e006886d000a) (ReplayFast.packedGroup 0 0x90002000c06e80030026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h63 h64 h91 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4008,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1000 u116 116),(R u6 Z1923 6),Z2859⟩,⟨⟨(R u71 Z312 71),Z4096,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1292 u25 25) u58 58),(R u123 Z2202 123),Z3352⟩,⟨Z568,Z1516,(R u63 Z2392 63),Z3719⟩,⟨Z769,Z1725,(R u52 Z2655 52),(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4028,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1071 6),(R u7 Z1978 7),(R Z2910 u116 116)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4114 u45 45),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u27 Z1377 27),Z2264,Z3425⟩,⟨Z618,(R u63 Z1543 63),(R (R Z2460 u44 44) u64 64),Z3829⟩,⟨(R u65 Z824 65),Z1760,Z2742,Z3956⟩⟩,⟨⟨⟨Z162,(R Z4046 u62 62),Z162,Z162⟩,(R u7 Z1127 7),Z2034,Z3204⟩,⟨⟨Z466,(R Z4133 u45 45),Z466,Z466⟩,Z1414,(R (R Z2327 u105 105) u125 125),Z3563⟩,⟨(R u70 Z668 70),Z1619,Z2479,Z3883⟩,⟨Z886,Z1797,Z2790,Z3972⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4079 u29 29),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1181,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3307⟩,⟨⟨(R Z525 u91 91),(R Z4151 u62 62),(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1476 u89 89) u125 125),Z2366,Z3620⟩,⟨(R u71 Z721 71),Z1640,Z2594,Z3917⟩,⟨(R Z945 u91 91),Z1879,(R u63 Z2815 63),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1032,(R u70 Z1941 70),Z2887⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4100 u62 62),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1312,Z2250,Z3375⟩,⟨Z574,Z1520,Z2410,Z3746⟩,⟨Z777,Z1733,(R u52 Z2659 52),Z3942⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4034 u29 29),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),(R u71 Z1994 71),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z437,(R Z4118 u53 53),Z437,Z437⟩,(R u27 Z1381 27),Z2268,Z3437⟩,⟨(R Z627 u69 69),Z1563,Z2466,Z3859⟩,⟨Z856,Z1773,(R (R Z2751 u113 113) u125 125),Z3960⟩⟩,⟨⟨⟨Z189,Z4052,Z189,Z189⟩,(R u71 Z1142 71),Z2045,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z472,(R Z4137 u45 45),Z472,Z472⟩,Z1418,Z2342,Z3570⟩,⟨(R u70 Z676 70),Z1623,Z2483,Z3897⟩,⟨Z896,(R Z1821 u44 44),Z2794,(R Z3976 u62 62)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4083 u29 29),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1194,Z2161,(R Z3311 u127 127)⟩,⟨⟨(R Z550 u44 44),(R Z4156 u62 62),(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1480 u89 89) u125 125),Z2371,Z3647⟩,⟨(R u71 Z729 71),(R u65 Z1679 65),(R u123 Z2637 123),(R Z3922 u45 45)⟩,⟨Z957,Z1884,Z2833,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4019,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u70 Z1949 70),Z2894⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4105,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1320 u89 89) u122 122),Z2254,Z3384⟩,⟨Z578,Z1526,(R Z2432 u127 127),Z3759⟩,⟨Z786,Z1743,(R u52 Z2663 52),Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4038,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),(R u71 Z2002 71),(R u123 Z3084 123)⟩,⟨⟨Z450,(R Z4123 u45 45),Z450,Z450⟩,Z1387,Z2274,Z3472⟩,⟨(R u6 Z644 6),(R (R Z1586 u91 91) u127 127),Z2470,Z3863⟩,⟨Z872,Z1778,Z2781,Z3964⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4056,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1150 71),Z2054,(R u63 (R u61 Z3227 61) 63)⟩,⟨⟨(R u27 Z490 27),(R Z4142 u53 53),(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1422 u91 91),Z2357,Z3578⟩,⟨Z686,Z1629,Z2487,Z3904⟩,⟨(R u27 Z909 27),Z1834,Z2801,Z3982⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4087 u29 29),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1202,(R (R Z2168 u105 105) u122 122),Z3319⟩,⟨⟨Z554,Z4162,Z554,Z554⟩,(R (R Z1505 u29 29) u62 62),Z2377,Z3696⟩,⟨Z739,Z1704,(R (R Z2643 u113 113) u116 116),Z3927⟩,⟨Z979,Z1892,Z2839,Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1051 u69 69),Z1958,(R Z2906 u116 116)⟩,⟨⟨(R u1 Z370 1),Z4109,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2260,Z3390⟩,⟨Z610,Z1534,Z2439,Z3789⟩,⟨Z791,Z1748,(R u52 Z2667 52),(R Z3952 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4042,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,Z2019,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z457,(R Z4127 u53 53),Z457,Z457⟩,Z1394,Z2317,Z3500⟩,⟨(R u6 Z653 6),(R Z1610 u64 64),Z2475,Z3875⟩,⟨Z878,Z1786,Z2785,Z3968⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4060,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),Z2062,Z3303⟩,⟨⟨Z504,Z4147,Z504,Z504⟩,Z1456,Z2361,Z3615⟩,⟨(R u7 Z706 7),Z1636,(R (R (R Z2589 u113 113) u116 116) u122 122),(R Z3911 u29 29)⟩,⟨Z925,(R Z1848 u116 116),Z2805,(R Z3988 u29 29)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4092,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1212,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3331⟩,⟨Z561,Z1511,Z2387,Z3713⟩,⟨Z755,Z1720,(R u52 Z2651 52),Z3931⟩,⟨Z991,(R Z1904 u69 69),(R Z2854 u127 127),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4009,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1001 u116 116),(R u70 Z1935 70),Z2869⟩,⟨⟨(R u71 Z313 71),(R Z4097 u53 53),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1293 u25 25) u58 58),(R u123 Z2206 123),Z3355⟩,⟨Z569,Z1517,(R u63 Z2399 63),Z3721⟩,⟨Z771,Z1727,(R u52 Z2656 52),(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4029,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1074 6),(R u71 Z1988 71),(R Z2911 u116 116)⟩,⟨⟨Z421,Z4115,Z421,Z421⟩,(R u27 Z1378 27),Z2265,Z3427⟩,⟨Z619,(R u63 Z1544 63),(R (R Z2461 u44 44) u64 64),Z3830⟩,⟨(R u65 Z830 65),Z1763,(R (R Z2747 u113 113) u125 125),Z3957⟩⟩,⟨⟨⟨Z164,(R Z4049 u29 29),Z164,Z164⟩,(R u7 Z1129 7),Z2038,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z468,(R Z4134 u45 45),Z468,Z468⟩,Z1415,(R (R Z2328 u105 105) u125 125),Z3564⟩,⟨(R u70 Z670 70),Z1620,Z2480,Z3884⟩,⟨Z889,Z1798,Z2791,Z3973⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4080 u29 29),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1186,(R (R Z2143 u44 44) u58 58),Z3308⟩,⟨⟨(R Z526 u91 91),(R Z4153 u53 53),(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1477 u89 89) u125 125),Z2367,Z3632⟩,⟨(R u71 Z723 71),(R u1 Z1644 1),(R u52 Z2604 52),Z3918⟩,⟨(R Z949 u91 91),Z1880,(R u63 Z2823 63),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4015,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1034,(R u70 Z1944 70),Z2888⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4102,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1317 u89 89) u122 122),Z2251,Z3376⟩,⟨Z575,Z1522,Z2412,Z3749⟩,⟨Z778,Z1736,(R u52 Z2660 52),Z3943⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4035,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),(R u71 Z1997 71),(R (R u123 (R Z3050 u91 91) 123) u127 127)⟩,⟨⟨Z440,Z4119,Z440,Z440⟩,(R u27 Z1382 27),Z2269,Z3439⟩,⟨(R Z628 u69 69),(R (R Z1582 u91 91) u127 127),Z2467,Z3860⟩,⟨Z860,Z1774,(R (R Z2752 u113 113) u125 125),(R Z3961 u45 45)⟩⟩,⟨⟨⟨Z190,Z4053,Z190,Z190⟩,(R u71 Z1144 71),Z2048,(R Z3210 u122 122)⟩,⟨⟨Z473,(R (R Z4138 u45 45) u62 62),Z473,Z473⟩,Z1419,(R (R Z2353 u45 45) u62 62),Z3572⟩,⟨(R u70 Z677 70),Z1626,Z2484,Z3900⟩,⟨Z897,Z1826,Z2796,Z3979⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4084 u29 29),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1196,(R (R Z2164 u105 105) u122 122),(R Z3313 u127 127)⟩,⟨⟨(R Z551 u44 44),(R Z4158 u53 53),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1481,Z2372,Z3656⟩,⟨(R u71 Z730 71),(R (R Z1687 u105 105) u113 113),(R u123 Z2638 123),Z3924⟩,⟨(R u52 Z958 52),Z1886,Z2835,(R Z3997 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1041,(R u70 Z1950 70),Z2899⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4106,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1321 u122 122),Z2256,Z3385⟩,⟨Z579,Z1528,(R Z2433 u127 127),Z3760⟩,⟨Z787,Z1744,(R u52 Z2664 52),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4039 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),(R u71 Z2003 71),(R u123 Z3085 123)⟩,⟨⟨Z451,Z4124,Z451,Z451⟩,Z1388,Z2304,Z3473⟩,⟨(R u6 Z648 6),Z1587,Z2471,Z3864⟩,⟨Z873,Z1780,Z2782,Z3965⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4057,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),Z2059,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u27 Z493 27),Z4143,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1423 u91 91),Z2358,Z3579⟩,⟨(R u7 Z691 7),Z1633,Z2541,Z3906⟩,⟨(R u27 Z913 27),Z1836,Z2802,Z3983⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z4088 u29 29) u62 62),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1204,(R Z2169 u122 122),Z3320⟩,⟨⟨Z555,(R Z4163 u62 62),Z555,Z555⟩,Z1508,Z2378,Z3707⟩,⟨Z746,Z1707,(R u52 Z2648 52),Z3928⟩,⟨Z980,Z1895,Z2844,Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4025,Z35,Z35⟩,(R Z1053 u69 69),(R u7 Z1965 7),(R Z2907 u116 116)⟩,⟨⟨(R u65 Z396 65),Z4110,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u27 Z1347 27) u59 59),Z2261,Z3412⟩,⟨Z612,(R u27 Z1539 27),Z2450,Z3820⟩,⟨Z792,Z1751,Z2729,Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4043 u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),Z2022,Z3198⟩,⟨⟨Z459,Z4128,Z459,Z459⟩,Z1395,(R (R Z2323 u105 105) u125 125),Z3501⟩,⟨(R u70 Z661 70),(R Z1612 u64 64),Z2476,Z3880⟩,⟨Z880,Z1794,Z2786,(R Z3969 u53 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4061 u62 62),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1163,Z2117,Z3304⟩,⟨⟨Z507,(R Z4148 u53 53),Z507,Z507⟩,Z1457,Z2362,Z3616⟩,⟨(R u71 Z714 71),Z1637,(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z3912 u29 29)⟩,⟨Z928,(R Z1849 u116 116),Z2806,Z3989⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4093 u45 45),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1213,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3333⟩,⟨Z563,Z1512,(R u63 Z2388 63),Z3715⟩,⟨Z758,Z1721,(R u52 Z2652 52),Z3932⟩,⟨Z994,Z1905,(R Z2856 u127 127),(R Z4005 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4010,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1002 u116 116),(R u70 Z1938 70),(R u52 Z2878 52)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4098,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1295 u58 58),(R u123 Z2216 123),Z3372⟩,⟨Z570,Z1518,(R u63 Z2401 63),Z3722⟩,⟨Z772,Z1730,(R u52 Z2657 52),Z3940⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4030 u62 62),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R u71 Z1991 71),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z431,Z4116,Z431,Z431⟩,(R u27 Z1379 27),Z2266,Z3432⟩,⟨Z622,(R u63 (R u27 Z1552 27) 63),Z2464,Z3854⟩,⟨(R (R Z840 u89 89) u113 113),Z1769,(R (R Z2748 u113 113) u125 125),Z3958⟩⟩,⟨⟨⟨Z187,Z4050,Z187,Z187⟩,(R u7 Z1130 7),Z2042,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z469,(R (R Z4135 u45 45) u53 53),Z469,Z469⟩,Z1416,Z2329,Z3566⟩,⟨(R u70 Z673 70),Z1621,Z2481,Z3885⟩,⟨Z892,Z1799,Z2792,Z3974⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z4081 u29 29) u45 45),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1190,Z2156,Z3309⟩,⟨⟨Z527,Z4154,Z527,Z527⟩,(R Z1478 u125 125),Z2368,Z3642⟩,⟨(R u71 Z726 71),(R u65 Z1670 65),Z2613,Z3920⟩,⟨(R Z950 u91 91),Z1881,(R u63 Z2824 63),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1035,(R u70 Z1946 70),Z2889⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4103,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1318 u89 89) u122 122),Z2252,Z3380⟩,⟨Z576,Z1523,Z2419,Z3756⟩,⟨Z781,Z1741,(R u52 Z2661 52),Z3944⟩⟩,⟨⟨⟨Z88,Z4036,Z88,Z88⟩,(R u70 Z1095 70),(R u71 Z1999 71),Z3052⟩,⟨⟨Z442,Z4120,Z442,Z442⟩,(R u27 Z1384 27),Z2270,Z3469⟩,⟨(R Z631 u69 69),(R (R Z1583 u91 91) u127 127),Z2468,Z3861⟩,⟨Z863,Z1775,Z2753,(R Z3962 u45 45)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4054 u45 45),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1146 71),Z2049,(R u63 (R u61 Z3225 61) 63)⟩,⟨⟨Z474,Z4140,Z474,Z474⟩,Z1420,(R (R Z2354 u45 45) u62 62),Z3574⟩,⟨(R u70 Z679 70),Z1627,Z2485,Z3901⟩,⟨Z898,Z1827,Z2797,Z3980⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4085 u29 29) u53 53),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1198,(R (R Z2166 u105 105) u122 122),(R Z3314 u127 127)⟩,⟨⟨(R Z552 u44 44),(R Z4159 u53 53),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1492,Z2374,Z3689⟩,⟨(R u71 Z732 71),Z1693,Z2639,Z3925⟩,⟨Z972,Z1889,Z2836,(R Z3998 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4022,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1045,(R u70 Z1951 70),Z2901⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4107,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2258,Z3386⟩,⟨Z607,Z1531,(R Z2434 u127 127),Z3762⟩,⟨Z789,Z1745,(R u52 Z2665 52),Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4040,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),(R u71 Z2004 71),(R u123 Z3088 123)⟩,⟨⟨Z453,Z4125,Z453,Z453⟩,Z1391,Z2306,Z3491⟩,⟨(R u6 Z650 6),Z1601,Z2472,Z3866⟩,⟨Z875,Z1783,Z2783,Z3966⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4058 u53 53),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),Z2060,Z3301⟩,⟨⟨Z496,Z4144,Z496,Z496⟩,(R Z1424 u91 91),Z2359,Z3602⟩,⟨(R u7 Z694 7),Z1634,Z2586,Z3907⟩,⟨(R u27 Z916 27),(R Z1846 u116 116),Z2803,Z3984⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4090,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1207,Z2170,Z3321⟩,⟨⟨Z557,(R Z4165 u62 62),Z557,Z557⟩,Z1509,Z2381,Z3708⟩,⟨Z749,Z1710,(R u52 Z2649 52),(R Z3929 u53 53)⟩,⟨Z982,(R Z1900 u69 69),Z2845,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4026,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1057,(R u7 Z1976 7),(R Z2908 u116 116)⟩,⟨⟨(R u65 Z399 65),(R Z4111 u62 62),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1375,Z2262,Z3415⟩,⟨Z613,(R u27 Z1540 27),(R (R Z2456 u44 44) u64 64),Z3823⟩,⟨(R u1 Z795 1),Z1754,Z2730,Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4044,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1118 7),Z2025,Z3199⟩,⟨⟨Z460,(R Z4130 u62 62),Z460,Z460⟩,Z1412,(R (R Z2325 u105 105) u125 125),Z3510⟩,⟨(R u70 Z664 70),(R Z1613 u64 64),Z2477,Z3881⟩,⟨Z882,Z1795,Z2787,(R Z3970 u53 53)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4077 u29 29),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1172,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3305⟩,⟨⟨(R Z521 u91 91),Z4149,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1462,Z2363,Z3618⟩,⟨(R u71 Z717 71),Z1638,(R (R Z2592 u113 113) u122 122),Z3914⟩,⟨Z931,(R Z1850 u116 116),(R u63 Z2811 63),Z3990⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4094,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1269,(R (R Z2195 u44 44) u59 59),Z3339⟩,⟨Z565,Z1513,Z2389,Z3716⟩,⟨Z760,Z1722,(R u52 Z2653 52),Z3933⟩,⟨Z998,(R u6 Z1918 6),(R Z2857 u127 127),(R Z4006 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4011 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1003 u116 116),(R u70 Z1940 70),(R Z2883 u64 64)⟩,⟨⟨Z315,Z4099,Z315,Z315⟩,Z1307,(R Z2218 u105 105),Z3373⟩,⟨Z572,Z1519,Z2409,Z3724⟩,⟨Z775,Z1731,(R u52 Z2658 52),Z3941⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4032,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R u71 Z1993 71),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z434,Z4117,Z434,Z434⟩,(R u27 Z1380 27),Z2267,Z3433⟩,⟨Z625,Z1562,Z2465,Z3858⟩,⟨Z845,Z1772,(R Z2750 u125 125),Z3959⟩⟩,⟨⟨⟨Z188,Z4051,Z188,Z188⟩,(R u71 Z1139 71),Z2043,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z471,(R Z4136 u45 45),Z471,Z471⟩,Z1417,Z2340,Z3569⟩,⟨(R u70 Z674 70),Z1622,Z2482,Z3886⟩,⟨Z894,Z1803,Z2793,(R Z3975 u62 62)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4082 u29 29),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1191,Z2158,Z3310⟩,⟨⟨Z528,Z4155,Z528,Z528⟩,(R (R Z1479 u89 89) u125 125),Z2369,Z3645⟩,⟨(R u71 Z727 71),(R u65 Z1673 65),(R (R Z2620 u49 49) u59 59),(R Z3921 u45 45)⟩,⟨Z951,Z1883,(R Z2829 u53 53),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1037,(R u70 Z1947 70),Z2893⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4104 u45 45),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1319 u89 89) u122 122),Z2253,Z3382⟩,⟨Z577,Z1525,Z2421,Z3758⟩,⟨Z784,Z1742,(R u52 Z2662 52),Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4037,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),(R u71 Z2000 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z448,(R Z4121 u62 62),Z448,Z448⟩,(R u27 Z1385 27),Z2272,Z3471⟩,⟨Z633,(R (R Z1585 u91 91) u127 127),Z2469,Z3862⟩,⟨Z868,Z1777,Z2780,Z3963⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4055,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1148 71),Z2051,(R u63 (R u61 Z3226 61) 63)⟩,⟨⟨(R u27 Z484 27),Z4141,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1421,Z2356,Z3575⟩,⟨Z682,Z1628,Z2486,Z3902⟩,⟨(R u27 Z907 27),Z1830,Z2800,Z3981⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4086 u29 29),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1200,(R (R Z2167 u105 105) u122 122),(R Z3315 u127 127)⟩,⟨⟨(R Z553 u44 44),(R (R Z4160 u53 53) u62 62),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1493,Z2376,Z3690⟩,⟨Z735,Z1698,(R u123 Z2640 123),Z3926⟩,⟨Z978,Z1890,Z2838,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4023 u45 45),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1048,Z1952,Z2905⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4108 u53 53),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2259,Z3388⟩,⟨Z609,Z1533,Z2435,Z3763⟩,⟨Z790,Z1746,(R u52 Z2666 52),(R Z3951 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4041,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1103 70),Z2005,Z3097⟩,⟨⟨Z454,Z4126,Z454,Z454⟩,Z1393,Z2311,Z3495⟩,⟨(R u6 Z651 6),(R Z1609 u64 64),Z2473,Z3868⟩,⟨Z876,Z1784,Z2784,Z3967⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4059,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1155 71),Z2061,Z3302⟩,⟨⟨Z501,(R Z4145 u62 62),Z501,Z501⟩,(R Z1426 u91 91),Z2360,Z3613⟩,⟨(R u7 Z695 7),Z1635,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3908⟩,⟨Z921,Z1847,Z2804,(R Z3987 u29 29)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4091,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1210,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3328⟩,⟨Z560,Z1510,Z2382,Z3710⟩,⟨Z752,Z1716,(R u52 Z2650 52),(R Z3930 u53 53)⟩,⟨Z988,(R Z1901 u69 69),(R Z2853 u127 127),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4027 u53 53),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1069 6),(R u7 Z1977 7),Z2909⟩,⟨⟨(R u65 Z405 65),Z4113,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u27 Z1376 27),Z2263,Z3424⟩,⟨Z616,(R u63 (R u27 Z1541 27) 63),(R (R Z2458 u44 44) u64 64),Z3825⟩,⟨(R u65 Z821 65),Z1757,Z2736,Z3955⟩⟩,⟨⟨⟨Z161,Z4045,Z161,Z161⟩,(R u7 Z1120 7),Z2028,Z3200⟩,⟨⟨Z463,(R Z4132 u45 45),Z463,Z463⟩,Z1413,(R Z2326 u125 125),Z3550⟩,⟨(R u70 Z667 70),Z1615,Z2478,Z3882⟩,⟨Z884,Z1796,Z2788,Z3971⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4078 u29 29),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1178,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3306⟩,⟨⟨(R Z524 u91 91),Z4150,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1468,Z2365,Z3619⟩,⟨(R u71 Z720 71),Z1639,(R (R Z2593 u116 116) u122 122),Z3916⟩,⟨Z937,(R Z1851 u116 116),(R u63 Z2814 63),Z3991⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4095,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1291 u25 25) u58 58),Z2201,Z3341⟩,⟨Z567,Z1514,(R u63 Z2390 63),Z3718⟩,⟨Z761,Z1724,(R u52 Z2654 52),Z3934⟩,⟨(R Z999 u116 116),(R u6 Z1920 6),(R Z2858 u127 127),Z4007⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
