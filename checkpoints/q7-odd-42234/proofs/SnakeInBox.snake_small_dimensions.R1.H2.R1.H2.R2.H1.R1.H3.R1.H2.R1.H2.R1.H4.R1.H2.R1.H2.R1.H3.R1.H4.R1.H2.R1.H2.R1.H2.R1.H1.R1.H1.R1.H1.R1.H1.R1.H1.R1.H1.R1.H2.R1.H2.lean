import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 109963242962996) (lf 548899) (lf 548899)) (lf 33538661834789) (lf 6375989323) (lf 139104127639725)) (node (node (lf 4093878299) (lf 138552693194836) (lf 4093878299) (lf 4093878299)) (lf 35738221977645) (lf 680007) (lf 141303419363561)) (node (lf 125905692598437) (lf 106115691389089) (lf 1144037465621479630) (lf 141304358969537)) (node (lf 7315365933) (lf 126457260597442) (lf 128108608659657) (lf 3178801))) (node (node (node (lf 1679517) (lf 1835104) (lf 1679517) (lf 1679517)) (lf 846777897163456660) (lf 1712209) (lf 69826572574827)) (node (node (lf 12819112095) (lf 139653010145376) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 423388948615282714) (lf 9445818463007429755056)) (node (lf 95668787273890) (lf 5033730115) (lf 141302345490641) (lf 9482770506747171569856)) (node (lf 7449485359) (lf 128107668906181) (lf 136904835670185) (lf 3227973))) (node (node (node (lf 99516339626131) (lf 131953878499386) (lf 99516339626131) (lf 99516339626131)) (lf 105565532881064) (lf 123709085556937) (lf 110621361578709332567638062)) (node (node (lf 123156108132508) (lf 136355548954736) (lf 123156108132508) (lf 123156108132508)) (lf 1564735) (lf 68725718605901) (lf 8389492796)) (node (lf 8560118009301034123428) (lf 55531042021443) (lf 1892547) (lf 3195149)) (node (lf 16040583343) (lf 12175328513094859710530) (lf 15906726091) (lf 3162463))) (node (node (node (lf 155035032059931) (lf 119860189937736) (lf 155035032059931) (lf 155035032059931)) (lf 105015911211163) (lf 51132995624981) (lf 140203773452463)) (node (lf 29139809902627) (lf 1144019871287689374) (lf 69825498701915) (lf 69826371108926)) (node (lf 102816082649251) (lf 1026932878649893058) (lf 15369543845) (lf 3277089)) (node (lf 106114751783081) (lf 6241787981) (lf 68726792478765) (lf 102265856147496)))) (node (node (node (node (lf 1597603) (lf 125356405981236) (lf 1597603) (lf 1597603)) (lf 270246767524986900) (lf 7449862223) (lf 139104396091597)) (node (node (lf 6241394717) (lf 126458467762266) (lf 6241394717) (lf 6241394717)) (lf 68723839311901) (lf 136904298930389) (lf 141303419347177)) (node (lf 1026915284316102818) (lf 106115557171361) (lf 1144036915530023070) (lf 141304224751857)) (node (lf 12684992683) (lf 44535120437257) (lf 136904835915977) (lf 3162419))) (node (node (node (lf 1433759) (lf 1966192) (lf 1433759) (lf 1433759)) (lf 66524816023605) (lf 53331750395977) (lf 62129856897103)) (node (node (lf 14966841503) (lf 136354743648356) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 14899962058) (lf 141303956185305)) (node (lf 26940786663461) (lf 369335856072785987) (lf 141302345441441) (lf 3162371)) (node (lf 4228243495) (lf 128107668906121) (lf 9150634525732254580904) (lf 3227975))) (node (node (node (lf 98966516703378) (lf 109964048269376) (lf 98966516703378) (lf 98966516703378)) (lf 1531963) (lf 1008921229322191048) (lf 140203907735787)) (node (node (lf 2617548835) (lf 139654620758136) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 53332555767837) (lf 141304224653501)) (node (lf 8560118009301034107016) (lf 55531042086981) (lf 1053968771944300706) (lf 3326221)) (node (lf 62126769446959) (lf 129207314784459) (lf 131407411765419) (lf 3195245))) (node (node (node (lf 102814874558611) (lf 128656283091016) (lf 102814874558611) (lf 102814874558611)) (lf 103366643761306) (lf 50583239802900) (lf 1974385)) (node (lf 29140078370853) (lf 1581121) (lf 6376087631) (lf 140203773386943)) (node (lf 1053937981860438178) (lf 1630279) (lf 130307497435301) (lf 3309861)) (node (lf 132503030833321) (lf 7315628109) (lf 68727060930637) (lf 119858042454056)))) (node (node (node (node (lf 145140367032329) (lf 136351522422836) (lf 145140367032329) (lf 145140367032329)) (lf 103916265447589) (lf 16040730831) (lf 9298240007368016167116)) (node (node (lf 10805813403) (lf 138553095848026) (lf 10805813403) (lf 10805813403)) (lf 95509714830349899919622172) (lf 136354476007636) (lf 141303419314385)) (node (lf 56627600613411) (lf 7121298999747529801888) (lf 53332622934096) (lf 141304224686273)) (node (lf 15906250925) (lf 43985364615176) (lf 132506789388489) (lf 3277117))) (node (node (node (lf 10403094675) (lf 105565599039546) (lf 10403094675) (lf 10403094675)) (lf 4362543145) (lf 12396644407632502292552) (lf 69826438324327)) (node (node (lf 6509830173) (lf 131956831289446) (lf 6509830173) (lf 6509830173)) (lf 139100905971885) (lf 122060489179290) (lf 140754200363224)) (node (lf 252227970163589128) (lf 13624729795) (lf 1153045214564843680) (lf 3227907)) (node (lf 11879702695) (lf 8560262138234951729288) (lf 61030211084331) (lf 3342667))) (node (node (node (lf 270357) (lf 125357211287616) (lf 270357) (lf 270357)) (lf 34638576115755) (lf 696403) (lf 132507192058063)) (node (lf 3422871587) (lf 106115691405471) (lf 68725718556701) (lf 140754468831420)) (node (lf 58827831861283) (lf 125907571876035) (lf 7248584740) (lf 3260687)) (node (lf 62126769446953) (lf 981897982156300482) (lf 62129722712165) (lf 3285391))) (node (node (node (lf 120407194820755) (lf 139651399532616) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026797) (lf 119311307415701) (lf 62129789829200)) (node (lf 10773132750418941878306) (lf 35738221944865) (lf 12913288357932669026382) (lf 1153061708313116862)) (node (lf 3020251173) (lf 56630151028807) (lf 7382818854) (lf 3227943)) (node (lf 1080961229026328744) (lf 14027432133) (lf 110016382146554406048989228) (lf 128654135607336)))) (node (node (node (node (lf 630813) (lf 1572928) (lf 630813) (lf 630813)) (lf 103366442524836) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 12684894365) (lf 128657893703776) (lf 12684894365) (lf 12684894365)) (lf 106115557187741) (lf 52233044189259) (lf 9445818464107210014896)) (node (lf 1324114368627269666) (lf 9445602264933327044768) (lf 53332488618016) (lf 141303956119745)) (node (lf 8707709976289488486564) (lf 119311039013063) (lf 128108474212521) (lf 3309887))) (node (node (node (lf 5704491029) (lf 123157785346106) (lf 5704491029) (lf 5704491029)) (lf 106115288703145) (lf 132505178595533) (lf 69826438324271)) (node (node (lf 106113677910173) (lf 131957099724906) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808194401697948) (lf 53332555816989) (lf 1153058409375531192)) (node (lf 101716168335497) (lf 46734143692867) (lf 1925349) (lf 3211529)) (node (lf 12819226795) (lf 58829979623499) (lf 495455339819909162) (lf 3178845))) (node (node (node (lf 2214764553) (lf 136352327729216) (lf 2214764553) (lf 2214764553)) (lf 270248416591036442) (lf 680003) (lf 140203773485287)) (node (lf 11476983971) (lf 140200551866543) (lf 105181121517887267174711324) (lf 8523726942)) (node (lf 129204361732267) (lf 125907840344261) (lf 15638241477) (lf 3162395)) (node (lf 11216124835161333661736) (lf 5167996997) (lf 68726792478821) (lf 3187075))) (node (node (node (lf 981871590655615122) (lf 126458065109076) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 118761551593620) (lf 62129655382064)) (node (lf 99517145063587) (lf 292766964886405152) (lf 140202833862863) (lf 141304359002337)) (node (lf 4094042157) (lf 12027736546106405347394) (lf 16040927463) (lf 3195179)) (node (lf 3557187619) (lf 1695823) (lf 132507057873101) (lf 139649252048936))))) (node (node (node (node (node (lf 17314627618) (lf 116560312827956) (lf 17314627618) (lf 17314627618)) (lf 33538661834773) (lf 7449731147) (lf 139104396091621)) (node (node (lf 6241361947) (lf 139652204838996) (lf 6241361947) (lf 6241361947)) (lf 35738221977629) (lf 778311) (lf 132507192074449)) (node (lf 125906229469349) (lf 141300197744825) (lf 1008928926708908190) (lf 141304358904033)) (node (lf 3984766962290204688420) (lf 126457663250626) (lf 136905372803303) (lf 3211569))) (node (node (node (lf 1679533) (lf 1867876) (lf 1679533) (lf 1679533)) (lf 1515577) (lf 53331750412361) (lf 62129856929871)) (node (node (lf 14966595743) (lf 126459138850916) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 414381199000682522) (lf 679987)) (node (lf 126455112851618) (lf 5570601027) (lf 123710025113761) (lf 9482770506746634698944)) (node (lf 3154468903) (lf 119310502109321) (lf 9150666052579048063176) (lf 3293509))) (node (node (node (lf 117108525670547) (lf 136351925076026) (lf 117108525670547) (lf 117108525670547)) (lf 136352328261812) (lf 132505178579145) (lf 110621361578709332299202606)) (node (node (lf 123158188531870) (lf 138554572243056) (lf 123158188531870) (lf 123158188531870)) (lf 35738356244527) (lf 68725718605853) (lf 8389361724)) (node (lf 8560081976655523119240) (lf 46734412161093) (lf 1892515) (lf 3244301)) (node (lf 8781505959783715651750) (lf 12175328519692063703115) (lf 15906726059) (lf 3318163))) (node (node (node (lf 155037179543579) (lf 123158724870216) (lf 155037179543579) (lf 155037179543579)) (lf 104466222637226) (lf 46734814781461) (lf 8855513644349823500462)) (node (lf 55528088969251) (lf 9371810785588751483038) (lf 6510338127) (lf 141304358887647)) (node (lf 129205167055019) (lf 1026937276696404162) (lf 130307766132933) (lf 3178789)) (node (lf 132503030849705) (lf 7315529805) (lf 68727060930661) (lf 105564391079976)))) (node (node (node (node (lf 13020446866) (lf 126455917625396) (lf 13020446866) (lf 13020446866)) (lf 252230719546621972) (lf 14027448523) (lf 139104396091565)) (node (node (lf 4093878293) (lf 128657491050586) (lf 4093878293) (lf 4093878293)) (lf 68723570810925) (lf 136903762026697) (lf 132507057856721)) (node (lf 1026919682362613922) (lf 141300197728441) (lf 1843297) (lf 141304224751841)) (node (lf 15906218155) (lf 43985364631620) (lf 136904835915945) (lf 3195187))) (node (node (node (lf 1695903) (lf 2031736) (lf 1695903) (lf 1695903)) (lf 3825639465) (lf 62127843418185) (lf 62129856897071)) (node (node (lf 999903581619609754) (lf 138553766936676) (lf 999903581619609754) (lf 999903581619609754)) (lf 139101174472885) (lf 14899962010) (lf 141303956185273)) (node (lf 26940786647049) (lf 13356277955) (lf 1153045214564909264) (lf 3187075)) (node (lf 7449468967) (lf 8560262142083443769540) (lf 9150666052579047833768) (lf 3162443))) (node (node (node (lf 116558702747794) (lf 116561118134336) (lf 116558702747794) (lf 116558702747794)) (lf 34638710399019) (lf 1080978823360118984) (lf 132507192090831)) (node (node (lf 2885984291) (lf 139654889193596) (lf 2885984291) (lf 2885984291)) (lf 1432179870104240174) (lf 68725987057741) (lf 17181941996)) (node (lf 1400875) (lf 11953868503918762827842) (lf 1876069) (lf 3162383)) (node (lf 35737416605737) (lf 120410416439491) (lf 15772246187) (lf 3309933))) (node (node (node (lf 120407060603027) (lf 131954818023496) (lf 120407060603027) (lf 120407060603027)) (lf 104466155389082) (lf 46734747664404) (lf 62129856946257)) (node (lf 55528357437477) (lf 35738356260913) (lf 8523604059) (lf 140754603065566)) (node (lf 1053944578930204834) (lf 4899528771) (lf 1062977070777794724) (lf 3326245)) (node (lf 132504104607917) (lf 14027432139) (lf 68727060930605) (lf 123156577386536)))) (node (node (node (node (lf 1376393) (lf 138550545711156) (lf 1376393) (lf 1376393)) (lf 103916265447573) (lf 13893198023) (lf 9298240007368016167084)) (node (node (lf 10537361557) (lf 139652607492186) (lf 10537361557) (lf 10537361557)) (lf 95509714816837451367415836) (lf 136354006204616) (lf 141303419314353)) (node (lf 56628003282983) (lf 9445602264933595545776) (lf 53332622934048) (lf 141304224555201)) (node (lf 12684992677) (lf 119310502125765) (lf 132506789388457) (lf 3162431))) (node (node (node (lf 10335977619) (lf 109963645616186) (lf 10335977619) (lf 10335977619)) (lf 66524816023593) (lf 12396716465226540220488) (lf 61030076833871)) (node (node (lf 53330676293661) (lf 136354877866086) (lf 53330676293661) (lf 53330676293661)) (lf 139100905971869) (lf 53332555817045) (lf 140754200363192)) (node (lf 252227970163572744) (lf 1630403) (lf 9445746397715736690848) (lf 3260675)) (node (lf 12819243183) (lf 8560262142083443769480) (lf 60480388161610) (lf 3178833))) (node (node (node (lf 172041) (lf 126456722931776) (lf 172041) (lf 172041)) (lf 279256166205636650) (lf 6107603027) (lf 132507192058031)) (node (lf 11208532131) (lf 140200686117051) (lf 105180088500219139439820828) (lf 16980476092)) (node (lf 10994520702001000833058) (lf 117111747289283) (lf 6778552356) (lf 3293455)) (node (lf 11215908654132681343016) (lf 1053955576194228418) (lf 68727060930667) (lf 3309935))) (node (node (node (lf 120409073901723) (lf 119860995244116) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 14497259716) (lf 62129789829168)) (node (lf 10773348923201055662114) (lf 292768064666533936) (lf 123710025195727) (lf 140203706269886)) (node (lf 4094009387) (lf 6912811079) (lf 6912786470) (lf 3309863)) (node (lf 1080969475564880044) (lf 15906513101) (lf 110016824881924623630434348) (lf 131952670539816)))) (node (node (node (node (lf 630829) (lf 1638472) (lf 630829) (lf 630829)) (lf 103366442524820) (lf 16040714439) (lf 9298240007367613317292)) (node (node (lf 12684861589) (lf 131956428636256) (lf 12684861589) (lf 12684861589)) (lf 139101174472891) (lf 51133398278219) (lf 8892402629997261095088)) (node (lf 96218610196643) (lf 9445602263833815416992) (lf 123710025179345) (lf 141303419248833)) (node (lf 1433647) (lf 119310502125705) (lf 136905372803273) (lf 3350935))) (node (node (node (lf 5704687637) (lf 125356808634426) (lf 5704687637) (lf 5704687637)) (lf 136902151184565) (lf 123709085573321) (lf 69826438291535)) (node (node (lf 123708011454623) (lf 136355146301546) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401632412) (lf 51133398294605) (lf 2072701)) (node (lf 128105521160359) (lf 55530236715075) (lf 1876163) (lf 3293449)) (node (lf 16040452267) (lf 58829979639883) (lf 59380809154602) (lf 3195229))) (node (node (node (lf 30788473225224) (lf 138551351017536) (lf 30788473225224) (lf 30788473225224)) (lf 279255615845777434) (lf 6107586627) (lf 140203773485263)) (node (lf 1368227) (lf 140200551866527) (lf 105181121531399715324264476) (lf 8523726910)) (node (lf 102815948431523) (lf 125908377215173) (lf 15638241445) (lf 3195163)) (node (lf 97318524526761) (lf 6241755211) (lf 59930565189709) (lf 3219847))) (node (node (node (lf 1286173) (lf 128657088397396) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 14295793812) (lf 132507192107241)) (node (lf 99517413499043) (lf 106115691421857) (lf 140202833862815) (lf 141304359002305)) (node (lf 7315267629) (lf 127007083520195) (lf 15638257831) (lf 3244331)) (node (lf 3959840803) (lf 5436465223) (lf 132507057873069) (lf 1474612))))) (node (node (node (node (node (lf 1335443) (lf 119858847760436) (lf 1335443) (lf 1335443)) (lf 29140480991253) (lf 6375989319) (lf 132507057823949)) (node (node (lf 2214830101) (lf 123159932829786) (lf 2214830101) (lf 2214830101)) (lf 68723839311925) (lf 6308905030) (lf 132507192074417)) (node (lf 125906229502117) (lf 106115691323553) (lf 1144037465621479582) (lf 141304358904001)) (node (lf 11879686315) (lf 1646665) (lf 132506789404873) (lf 3244337))) (node (node (node (lf 13691617436) (lf 1884262) (lf 13691617436) (lf 13691617436)) (lf 35737953542185) (lf 62127843434569) (lf 62129856929839)) (node (node (lf 12819095707) (lf 128658162139236) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 423388398255423514) (lf 671794)) (node (lf 126455515504802) (lf 5033746499) (lf 141302345490593) (lf 9482770504547611443392)) (node (lf 4228243499) (lf 128106595131529) (lf 9150666052579048063144) (lf 3342661))) (node (node (node (lf 117110136283283) (lf 138550948364346) (lf 117110136283283) (lf 117110136283283)) (lf 136351858458792) (lf 132506252353741) (lf 110621361574202983892762670)) (node (node (lf 123158188531868) (lf 139654083887216) (lf 123158188531868) (lf 123158188531868)) (lf 69823350956091) (lf 53332555767885) (lf 68726725247036)) (node (lf 8560118005452542083208) (lf 55530505183301) (lf 1925315) (lf 3260685)) (node (lf 1450033) (lf 120410416455883) (lf 130307900137643) (lf 3342687))) (node (node (node (lf 102815008792731) (lf 125357748158536) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637210) (lf 51132995510293) (lf 9372026984762097385646)) (node (lf 29140078338083) (lf 1144019871287591070) (lf 8523620447) (lf 141304358887615)) (node (lf 129205167022243) (lf 1026937276964839618) (lf 130307766132901) (lf 3195173)) (node (lf 132504104607919) (lf 6241755205) (lf 62129722662989) (lf 109962437656616)))) (node (node (node (node (lf 1122313) (lf 128654940913716) (lf 1122313) (lf 1122313)) (lf 270245118056103956) (lf 14027448519) (lf 139104127590605)) (node (node (lf 6241361941) (lf 131956025983066) (lf 6241361941) (lf 6241361941)) (lf 68723570810909) (lf 136904298930377) (lf 132507057856689)) (node (lf 1026919682631049378) (lf 141300197728433) (lf 53332690051153) (lf 141304224751809)) (node (lf 11879686309) (lf 40136872591368) (lf 128108608430249) (lf 3277107))) (node (node (node (lf 1695919) (lf 2064508) (lf 1695919) (lf 1695919)) (lf 66524279119913) (lf 62128917192781) (lf 69826572574799)) (node (node (lf 1318945) (lf 139653278580836) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 122060489179290) (lf 141303956054201)) (node (lf 252227970163589156) (lf 13624713411) (lf 1013431976446263456) (lf 3195139)) (node (lf 7449600047) (lf 7969930299079227113608) (lf 9150666052578913616040) (lf 3195211))) (node (node (node (lf 116560313360530) (lf 119859653066816) (lf 116560313360530) (lf 116560313360530)) (lf 33539064487979) (lf 1080987069898670284) (lf 132507192090799)) (node (lf 3422855203) (lf 1432213954964701230) (lf 68725987057693) (lf 140754468831420)) (node (lf 58827831877675) (lf 11953940561512800755778) (lf 59930162274341) (lf 3211535)) (node (lf 62125695672361) (lf 129207314800843) (lf 1071986469458493610) (lf 3342701))) (node (node (node (lf 120409073885339) (lf 136352864600136) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 414377900465750036) (lf 62129856946225)) (node (lf 55528894308389) (lf 35738356260897) (lf 69825364451407) (lf 140754603065534)) (node (lf 1417261) (lf 56629748359235) (lf 1892455) (lf 3162407)) (node (lf 132504104607913) (lf 13758980293) (lf 68726792429645) (lf 125355600674856)))) (node (node (node (node (lf 1638537) (lf 139650057355316) (lf 1638537) (lf 1638537)) (lf 101716973625493) (lf 14966972619) (lf 8855504637150434525356)) (node (node (lf 12684861595) (lf 125359358771296) (lf 12684861595) (lf 12684861595)) (lf 106115557187765) (lf 136354476007624) (lf 132506789224625)) (node (lf 56628003266595) (lf 9445602264933595545760) (lf 436900847076114464) (lf 141303956250849)) (node (lf 15906218149) (lf 128106595147973) (lf 136904835899593) (lf 3211583))) (node (node (node (lf 1220629) (lf 116560715481146) (lf 1220629) (lf 1220629)) (lf 8120705081) (lf 12396716473473078771788) (lf 61030076833839)) (node (node (lf 6510092321) (lf 138553901154406) (lf 6510092321) (lf 6510092321)) (lf 7084401006900703232156) (lf 53332555817037) (lf 140754200232120)) (node (lf 101716168335525) (lf 1663171) (lf 1153045214162190496) (lf 3326211)) (node (lf 16040468655) (lf 8560262142083443753096) (lf 60480388161578) (lf 3211601))) (node (node (node (lf 466965) (lf 128655746220096) (lf 466965) (lf 466965)) (lf 279256166205636634) (lf 5704933443) (lf 140203907735759)) (node (lf 11476967587) (lf 140200686117039) (lf 105181121531399715726983196) (lf 2089087)) (node (lf 10994736874783114616866) (lf 125908377182403) (lf 59380406452260) (lf 3326223)) (node (lf 11216124826914795126824) (lf 1053962173398212802) (lf 62129722712141) (lf 3342703))) (node (node (node (lf 120409073868947) (lf 123159530176596) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311931) (lf 118761551593620) (lf 508967238280806448)) (node (lf 10773348927599370608674) (lf 292768064666533920) (lf 140202833862875) (lf 141304359002361)) (node (lf 7315234859) (lf 6912794691) (lf 60480052314150) (lf 3326247)) (node (lf 1080969475564880040) (lf 15906480325) (lf 132507057873125) (lf 136350717116456)))) (node (node (node (node (lf 147339658756124) (lf 1736788) (lf 147339658756124) (lf 147339658756124)) (lf 101167217803412) (lf 16040845519) (lf 1957999)) (node (node (lf 846764701413228692) (lf 136354475212896) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399665325) (lf 51133398278171) (lf 9445818464107209818288)) (node (lf 127004935774371) (lf 1597507) (lf 141302345490649) (lf 9482770506747171700960)) (node (lf 3288719399) (lf 119311039013061) (lf 136905372803241) (lf 3178821))) (node (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 136901614280873) (lf 132505178595529) (lf 69826438291503)) (node (node (lf 123708011454621) (lf 138554169589866) (lf 123708011454621) (lf 123708011454621)) (lf 9298010295745849426076) (lf 68725718605909) (lf 68726792364093)) (node (lf 128105521225897) (lf 46734412128323) (lf 1876131) (lf 3326217)) (node (lf 12819226791) (lf 58829979607107) (lf 60480320782378) (lf 3277149))) (node (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (lf 105016045559963) (lf 1744981) (lf 140203773485231)) (node (lf 1400995) (lf 864796144299262110) (lf 1826911) (lf 8523595838)) (node (lf 129204227498147) (lf 125908377247941) (lf 15906676933) (lf 3277083)) (node (lf 106114751783085) (lf 7315497035) (lf 59930565189677) (lf 98967321215016))) (node (node (node (lf 2214830107) (lf 131955623329876) (lf 2214830107) (lf 2214830107)) (lf 68723570860077) (lf 118761551593620) (lf 141303419363565)) (node (lf 125906229436579) (lf 141300197744829) (lf 140202699612367) (lf 141304358969585)) (node (lf 4094009381) (lf 127007486189767) (lf 1071984270166769830) (lf 3309867)) (node (lf 1378133375302656034) (lf 6376005711) (lf 139104127639781) (lf 102266661453876))))) (node (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 270246767524986916) (lf 7449731143) (lf 132507057823917)) (node (node (lf 4093911069) (lf 125358956118106) (lf 4093911069) (lf 4093911069)) (lf 68723839311917) (lf 123709622493385) (lf 132507191877809)) (node (lf 810742502202319010) (lf 141300197744801) (lf 1144037465621381278) (lf 141304358772929)) (node (lf 11611234469) (lf 44535120453701) (lf 132506789404841) (lf 3309873))) (node (node (node (lf 18120032302) (lf 1917034) (lf 18120032302) (lf 18120032302)) (lf 4362543157) (lf 62128917192783) (lf 69826572574823)) (node (node (lf 14966579355) (lf 131956697071716) (lf 14966579355) (lf 14966579355)) (lf 106115557138605) (lf 122610245001371) (lf 2039929)) (node (lf 1384489) (lf 5570617411) (lf 123709622460577) (lf 9482761497348356702400)) (node (lf 7449468971) (lf 128107668971721) (lf 8855486620552901755048) (lf 3162439))) (node (node (node (lf 117110136348821) (lf 139650460008506) (lf 117110136348821) (lf 117110136348821)) (lf 136352328261800) (lf 132506252353737) (lf 132507192090855)) (node (node (lf 1335331) (lf 138555109113976) (lf 1335331) (lf 1335331)) (lf 69823350956079) (lf 68725987057749) (lf 68726725247036)) (node (lf 8560118009301034123400) (lf 55531042054213) (lf 1925283) (lf 3293453)) (node (lf 35737416622121) (lf 120410282221763) (lf 16040943819) (lf 3178861))) (node (node (node (lf 120407194837147) (lf 126457259802696) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844155546) (lf 50583239802948) (lf 9372022478413690945710)) (node (lf 55528894275619) (lf 1144019321196232862) (lf 69825498701903) (lf 141304358756543)) (node (lf 837765199746654370) (lf 1026937276964864197) (lf 128108474179749) (lf 3227941)) (node (lf 106114751766697) (lf 7315497029) (lf 62129722662957) (lf 116559507521576)))) (node (node (node (node (lf 4899282953) (lf 131953475846196) (lf 4899282953) (lf 4899282953)) (lf 270246767524872212) (lf 14966989007) (lf 139104127590573)) (node (node (lf 6241624093) (lf 136354072559706) (lf 6241624093) (lf 6241624093)) (lf 95507501207548606221221916) (lf 123159866671304) (lf 132507057660081)) (node (lf 1368103) (lf 106115288670369) (lf 53332555735073) (lf 141304224686305)) (node (lf 12685025453) (lf 43985364631560) (lf 136905372803301) (lf 3309875))) (node (node (node (lf 13825851550) (lf 2080894) (lf 13825851550) (lf 13825851550)) (lf 8120639541) (lf 62128917192777) (lf 69826572574767)) (node (node (lf 4362346525) (lf 128658296356966) (lf 4362346525) (lf 4362346525)) (lf 139101174472861) (lf 14698496154) (lf 136904835801273)) (node (lf 252224121671548936) (lf 1614019) (lf 1153045214564909216) (lf 3219847)) (node (lf 11879702699) (lf 8560226109437932765320) (lf 1925227) (lf 3244363))) (node (node (node (lf 116560313417877) (lf 123158187999296) (lf 116560313417877) (lf 116560313417877)) (lf 33539064487963) (lf 1080987069898670280) (lf 140203907735783)) (node (lf 2886000675) (lf 106115691405487) (lf 68725718556749) (lf 17181941948)) (node (lf 58827831894059) (lf 117111478853827) (lf 7248584772) (lf 3244303)) (node (lf 62126769446957) (lf 129207314768067) (lf 1941613) (lf 3162479))) (node (node (node (lf 102815008776339) (lf 138551887888456) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026805) (lf 50583239688212) (lf 62129722499121)) (node (lf 55528894341157) (lf 35738356162593) (lf 8523604047) (lf 140754602934462)) (node (lf 3288703019) (lf 5302198343) (lf 7382818886) (lf 3211559)) (node (lf 864788446912544936) (lf 15906480331) (lf 68726792429613) (lf 126455112319016)))) (node (node (node (node (lf 368669) (lf 1523770) (lf 368669) (lf 368669)) (lf 103915996881045) (lf 16040714443) (lf 9298240007368015970476)) (node (node (lf 10805813397) (lf 126458870415456) (lf 10805813397) (lf 10805813397)) (lf 106115557187757) (lf 1794139) (lf 9445818464107210014928)) (node (lf 1324083581899038754) (lf 9445602264933595480224) (lf 53332622835744) (lf 141303956250817)) (node (lf 15906349229) (lf 110514274869385) (lf 136904835899561) (lf 3277119))) (node (node (node (lf 3557007381) (lf 119859250413626) (lf 3557007381) (lf 3557007381)) (lf 8120639529) (lf 114912858317001) (lf 69826438324303)) (node (node (lf 1297089473536073756) (lf 139653412798566) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 9298023808194401697964) (lf 68725987057755) (lf 136904768684216)) (node (lf 128104447402149) (lf 1613893) (lf 1892581) (lf 3350935)) (node (lf 11745452199) (lf 1663051) (lf 495455339819909162) (lf 3342673))) (node (node (node (lf 270345) (lf 131954281152576) (lf 270345) (lf 270345)) (lf 279256166205571098) (lf 745555) (lf 140203907735727)) (node (lf 1351843) (lf 140200686117023) (lf 105181121531399715726917660) (lf 69826438225983)) (node (lf 102816082665643) (lf 117111747322053) (lf 15906709733) (lf 3277077)) (node (lf 11216124835161333678124) (lf 1679437) (lf 62129722712109) (lf 3252619))) (node (node (node (lf 837756402579759250) (lf 125358553464916) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504365) (lf 14497259668) (lf 62129789599792)) (node (lf 95119098552483) (lf 292768064398032928) (lf 123710025195679) (lf 141304359002353)) (node (lf 3288703013) (lf 6912860231) (lf 60480052314150) (lf 3162411)) (node (lf 3959857203) (lf 1062963875027697860) (lf 139104396091627) (lf 138549740404776)))) (node (node (node (node (lf 1417373) (lf 1785946) (lf 1417373) (lf 1417373)) (lf 103366241058964) (lf 8781650092566125297862) (lf 62129856929895)) (node (node (lf 10805829787) (lf 138553498501216) (lf 10805829787) (lf 10805829787)) (lf 103916399665309) (lf 423388948615282762) (lf 9445818464106941382832)) (node (lf 127005338443943) (lf 4765294659) (lf 123710025179297) (lf 9482770506747171700928)) (node (lf 4228259887) (lf 128107132035269) (lf 132506789159081) (lf 3195205))) (node (node (node (lf 1243039680132513813) (lf 128655343566906) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 136902151184553) (lf 132506252353743) (lf 110620845065368920025317422)) (node (node (lf 105563922088092) (lf 139653681234026) (lf 105563922088092) (lf 105563922088092)) (lf 9298023808193998979228) (lf 51133398294557) (lf 8389492828)) (node (lf 6789194545579406164104) (lf 55530505150531) (lf 1925351) (lf 3178765)) (node (lf 16040452263) (lf 12175256455500821782594) (lf 131407546245323) (lf 3342685))) (node (node (node (lf 50031738724379) (lf 116561655005256) (lf 50031738724379) (lf 50031738724379)) (lf 103916399583387) (lf 51132995625029) (lf 140203773452495)) (node (lf 1351717) (lf 1144019871287689390) (lf 6510338139) (lf 69826371108926)) (node (lf 129205167038635) (lf 954875284611965122) (lf 15906676901) (lf 3211553)) (node (lf 132503030849709) (lf 5436448837) (lf 68726792478797) (lf 1376296))) (node (node (node (lf 1946378261) (lf 136353669906516) (lf 1946378261) (lf 1946378261)) (lf 68723570860061) (lf 6376022087) (lf 132507192107217)) (node (lf 99517413531813) (lf 106115691389105) (lf 140202699612319) (lf 141304358969569)) (node (lf 7315234853) (lf 113263121064130) (lf 136904835916005) (lf 3326251)) (node (lf 1482805) (lf 7449747535) (lf 139104127639757) (lf 105565196386356))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b760b2826295b7040c4e14ad9813e02440604ad7817601cc0554ad588420eb2569c5970d652b4622b8872936b1c6c223869e8c27181c4da46118c22008c3094acf83a61d2e013874b0f011e9e3ec87a6959b1b6c565c2c510312b26010801f0c292b1e3678ac5895612a40cb8ac3812a249c01242e189be201216fc2e100520b7a560c4cd0d86021c2894abf837605a255ec4e1148d2aee271851715730fec2424ab78042008c15a4ab5885e187c2e986709567087410c809b00952ac641f827510a92abe1f9844894f30aac53c4aad8b3a28da555c65715530b643764aa783c6195c34f4aa588a6245a551c58f0ad52a860fb8816953f0254257474b8fb21d2a54ec32d07a52a6e04d899895331bcc37582d30e4d1f3e3ec87ce952f07dc1034a9581be1542549c0510a252a46289805114652a3e37a86ea951b1bf43584a8b83a219e2544c00f071d2a1e32c86ea8907120c1c74a858e021ad2541c5cb09612a06022821a94ff172c1354a7d8bc6279253dc6f70c9e1baa53cc2a105b929de05a82f494eb02d417b4a7388ae27b2538c42f071529be27086d894db0b1436d4a6b8c4e1b623a7c74f004d29a62f1854e94cf09b43614a6584f61b0a531c5e30d7d298630f856e94bf0b043764a5d858219cc30e86ec94b7011410f42ed85da144a52cc0ed0aa1295e2e7854e92a7254c0134a558076082a529c42f0a2129460768206949f00140038548949b11444f64a4b81da083a524c0ed0aa5291e05a8512948b07443394a438c3a1a6a520c45108cd28fe31086d8947b0da41d74a3b8ba2154251cc26d0da528de11e86b28e571cac3a580268e7f00741df87ab0e7d28d605a89be946711442344a318dee1b2a517c6310add28b622884c708d128ae31089fa945310bc33c4a278c6215c2512c3450a9d288e19d836b0719288622c88fc943f13742544a1d8e1e1b2a50dc33708f528662e786d2942f17643604a158992284e22a88f49423176c507c3490a9d28362c187090d65282e38486ca94131bd4365472f8ba2153a396c72f06821cb2483c0b30eff241c01347378efe0efc39b87b0940f05f40bb82f8940b10bc3384a038b7a16d41ee83be940300dc1044981807626023b7c1170ede27fe397872c93fb08a40fb826f040d27ee27286d893f300ec10749f78e7e00724fac223122127ce22889f1807611a2394c72b01ce1ca24f7c2c104da0c5a4f6c373090927ae2ec86be93d30a1436149e78ba61afa4f2c3470a9d278e013863f0ea61f0c3e949e1829a0544250849f00be277e1de83b911e91b7e16286de8f571f643d542b9865a0fb41b242b78572007c15b460b8e22182a4d8c44513610ab615782ac93b7276c4eec60d0d95276e4bd86ca93b3194c34f49d78d96183430789d68c171b2c305860913af00944eac2af0d9d274e11589d1801e016a4e7c41708161a7a4e6c655087a1a7a4e5c4df0a2527261ad847c938f192449749c5804e0b2c3cbc7510fa21e5a4cec3fd133925b611c896c8f831f643e049c3852a08624e0c23903da0c423aac0270e6e1d524dfc42f0a2d26f622b84df094126ee351846a937318ec36c49b780ea09aa4dac605004926ce15586ce9363181435049998c1226624d7c6270add26b61b985729357189c2b849a989ca1b724d3c65f0dd526960de802e9347160c35849a186d215ba4cfc4e70a2e26761ff86d8933708ec35a49998c1600924cbc59b0d6115de3188576932b0d5c23947598fb21d624c9c5a112cd264605482e4931f1b7420486da931b009c031874d0eb71f6c3ad498b8bc615424c4c485080e1b624c3c62d0db1261615082649307195421f869c93031144235497f84ea1b0a4bec3cd09610d4e1a9847292f7183c01249798b1608fc35949778c9e1bb24bac7190d6125ce11d86b292e30b4c470496f89c21b724b6c1ed063525ae15286d2855b0ab401249698e1a1ad24b3c23d0d6d259631386da92c712dc361437186e215ba3b8c7d70ee1258637d86ca92bf16441ad83b492bb15fc358495b8bfa1b324acc48b0d61255e1bb8485081215ba4aac23b0e2e1aca4a9c74f0f531f5c3d4495188ae13a44a7c3770909253638a86b092970ddc319856e929307dc13d8206928f0d1c2a9494586ba11c44a1c21f12830aa449fc2a7004924f619083d9077e0d3449dc7ab0fb21e7249cc41b126124de2e885b4926b17642d949338bb22372498c1c1005d24be37e86ea925b0fbc0c58024925714ec49249298c3e225a493c3ef0d95249629e800a924701cc017492185b6247e16c802e91b7236c001491d815212aa48dc075095524661b4841e922f0d1c23348f381ce23ca48ac4ff122713f4017472d8e5a000a488c03b041123ce00180ef11e5243e15288e6921b0a94151802492170f2401249098cb600ba483c74d120b0074481c72f0e8124060df802e91ff187c2b848fd8e561ca6394800291f7151447cc547001523de01e88f5800623ce00e87290fb21cfa478c0030f661f6439448ef804e10c4475c8eb0e9523b637a86ec91d71f643d948e986e615ba473c6010bfe0092472c3cd11c713f425448e1852a099246fc5e311bb0a1436048db804e1cb43ed874c91b31d3401348d7806a00ca468c8d1119d2356114881891a3234408188d3903208cc3ef48d184460864467c81904521fea466c0930049) (ReplayFast.packedGroup 6 0x300e0d3825a98031b44255826d00ba09525ffc72b0e9e23644fb8bd30e620cf622a833d08cd2fe64ce8510931b09544c6825296ff2dfc11589fb16fe2fe4367826d152d2fee1a3855497f303b45fc80ed09ca2fea5fec62710a52fee36e82c510a21b2c2fe860310aa28fc42b4bf98d9627544eb860b11ce2fde453862111492fd642a862110ad2dfe2728b7e97e7132401e8a3297e307dc13c8bdd807a0822563c80517ba2b1c4164bef8b6a0f742de4bed8eb61de40aa8be380c609625edc77911b12db60078390958f092456387f91106232411686cf0d962b14136819717d222b44eb85fd17b60ad2563cac716d92f262f2842d0ce12e260768a590c7a2f225c1c63917112b1e5f18ac7045a089442c8b8313ae182c45488c117d703b451d4ac78d962f9c26e8ac697cf2f8c367826d04921b741628be717d2275c5b4860b114a28fc4534be981da2a5a5f3c6cf0d96065c2e782b5158a025404d84af08f6105419b8a9d0bfa21445f2c0ed0aa92f5e15782ad124e0fd42578bd708f52f8e56284dd16fd2f764028bdd10592f8600e87bf09b12f761248bdd153e220a5eecbdd16db1f9c2728b6c931b069c4c64ac58d9e2b143654b6d96da21dc4eb8bdf9796212a5b6c0ed0fae212c305887d14762db25eec249153f1b3c3658197158e2a7c2fe860d004a2f6e04a809b095e11ec5ecc41515392a7e36786cb032e2b1c54f809b004a249c2578bd780622cc254fc19708ee11ec24583f506c200941968a9e97ab18e436d4bd3899213144824bd1845a2ede0fb8bb688c7082c2318552942703840748a12979f115447e4bcd898a2ef25e5c2c50db92f262a988d907ce24125e3c5f3003a1f325e2c42f0c4219c21c3c3870a212f0e22d86a497831cac3ce4bbf896a2ef62148510977702b418b4bb983a20bca5dbc277176b03a41034bb3826604c406481188f4f1e9c3ce47c983a21f225d8c1d10ced2ebe45c842f10d12eb63d589f6975710842884ba990f628fc43e49e193c2094a5d3c45109092e962fe86ca9747074411282f29743187436c4b9f8c061b2a5cec60b10a52016402889110262e4e22b8b6e900b2e4c40a8807100a2e745be87fe973b2da4406860b101e18845374b9b86b621c25ccc5d713ed2e5e2eb8904972b115c3524b9383ee2e463528b8f88ae207a5c6c2c5171709bc58c4b898aa223642ed8904970f09e45c2c2c90efd2e0e5b488ba9703160c359418381d609c40e5814d03052dfe36e82c50fc62da43f8860b147e1fca5bec2c513512dee36e882e96f316243584b77855a1b325bac1130222236a5b9c34d16e3000c3d24b6f83ee1a925b6cb6910f52d7e5af806080fb01f403041838bba060a5b5c5dd0f592da636586cf055e239a5b3c26d0d9d2d9625989f296c713141a4846696c31cc43d74b5f8eb623625aec8d90f160f025adcb5b046608a43ee4b5b8fc608b43ff47d784de1f5a5accb5909ca13ac4424b599142137c4494b5782b217325aac89d1182144c28880b116a710b4213877e96a30e741d0869a969f011c154821a969b08dc3ef4b4b904e17644114b49846e003c0994b47914212dc4494b45814603025a1c47708f60d3c24a4b41881e113a59fc41907052cf640b8b3b95961b72597cb2f167322fc2ec88ac966f20a451f8826966b22fc46288b71667187c2d94b31814e01da597c54f11592c962ec854e95132c9445c85d9114d19962178a888a0b107433280290a0d1406282802b0a012cb61ab83ac96570d3c1d6492992522262594c0d704312c9e11887de964b174c2f188a49647208c52887fa8f771eec35f86c104f6201c25b880493b700144ed4b2194ca1afc2f188089637008403b47c381aa1f0a528c0ed1291276e02287db843a086c0c981088fb30f3c1e4836108e51eee3dd86be8faf07dc1128a508fa3165435b47c9816a08c417c47c3830e041a3ddc839096e20da3d6c0eb0aa11e6e38989da8f2706bc58d401d8f360072001c79b00051dae3cd876a8eeb1e6c3ba473d8f361cf2013c7c3004d1cee3e1873a8e8b1f443a247358fa21cd2399c7d10e651cc63eb87308ecf1f5c3b347538fb61d4a3c7c7db0f911e363ed87ba8f171f6c3d647798fb61de23b2c7db0ec91d463ec87508f131f643c947778fb21dda3b6c7d90ed907f63c681fc8ea71e2c0fe47518f1207f23a4c78f03f9009e3a980268e8b1d44013401d8e9200723a1c74300391cd63a2801c80071cd400147338e66000a398c73100052c7e30f88e895d3061c57449c38476270a56dc23915b52a761f68a9c963b165c35b4b1b830a07ca58cc0b5044e0bd258bc023057d2c561e684a896270a6c3674b11892614aa587c41d081e1a7a586c69908221a8257fc3cd083d1d362e284ae8e832c0c31b80270e9a1f6c3a08aff0bc2177c00e4b0b814e0992584c5f90bf60092583c15f04c52c160c5816896071334580c28d0d852bfe36086bf051a0a2c265801c95fb00dc146820895f702341044747803a1f0c3a34af989d62bde22b848495eb174c3604af3896e21ca578c5270d412bbe34c83f30d3d1e5e3cb80268f471f0c3d1490383a60074481878295db00741a587430f431f5c3d0479f8fb61e7a575c5d110f52ba606a810c95cf03641314ae58a7214f40b4826295c712dc35f4ae18cb21bca56fc6310db123ae21988eb004d)) (q (ReplayFast.packedGroup 6 0x201438b8c3b0db21b744148a3f0c5a08ac4a480e1176e09ec0fb82c916062fb46314c8385922c0c13d8a650d821cac26585eb13ed32061b48ba698ff2b2c4d44c59845628045db8904987730ec4164c43885e2db261dcc3b1885311e59884ae988720143dd870d1716206261dc8050f7620b43868aca96ab122c61c499f96aa12a23ddc99f0f761fd4115889d0fea30ec62a888e986727fc63147bb933e30cc3f5822d0f76310c6148874988711741168497188d30ce117899f1866316424b8c43135130ce619899e987730ec4d44c7d9426117c216851098f711bc23584c5142531e62178a530112145a4cfc99f104131de21585d50ce131d61ad8494943308b45f48be504da2862639c4a107b612924cfc99f105531c6007838c933f267c4164c6f814e00ca630cc67095d267e4cf87de96ab029c257499f96aa13944cf88049687145c1f08512933f2d0c4cf4c2d801e31825fcc3e50a21267e11686dd058a1b640fb8bf90c6e267c0288209041609b407686d3185a1c442fb8854985b22e463588a697f30b141168a0117a2318c4828bf9185a12542148473066e2db25fccc63045a28045e882c5059207dc5fc835b08f600d46374b43845a2f4436c86dd0cd228fc31687251402318c0fb8c6f006a2d0a637c20b01c231b64ff84590d492d0e631890507ae11ec5a1833705922d4c6318511120a0fa45b68c6d06b62f944114c6d86c221a41568c6a97f3009c3e98bf9114e03b45c48b830c7d2fe6116871117f22144369826d17d1319e0498031009130b6424871110d5301e2398477095612a401a8093006201dc19683ed041200ac13683d31807239c3694afb83ee2bea5fcc7110c0617dc428885501da2e0a5aac1f7100a2d5444f87eb113a21d41168bf90dba1b64162884f0e22226c51f862d1132318c5e88bf1120a0f5c156803b041603b4635889497f31fac116887503ee201401d8c6517a20824105826d04de03b442788950e22226c5198c6b0da622642e786210db619c41fe8ba8931b07dc4c64ba998c6319c1f0890496ab20145d48bf916aa1fa45b287e696ab1b7416282c90db208ac5aa888110fe21cc425871117a221f43168a0118c624145a984b50a212d566038b5497f313843f488731806223a5d4c805092e2fe427286dd0db20b241628ba90fee1fd43f387e30e221fcc31688d90eb62f4c117827703ee2a5c616817104b12ea636e82c505921b641158c07110221fc4258bd10e2221f45d4862d1402236448283d707d20f941568c6b17ca21da635c5fd0da5301e26484c5007608ac0fb8c0704152bee13c8afa98cf1b5c631867118470fa44824c0389ce319c1648c0297f307dc40284e50dba0b241628bf90fee1fd43f387e3045e00ec38887f317e20824288827716a52fe636e82c5059208ac5aa888110fe212c5e8871110fa28046114b5584561b7416282c917f2231c42c8711176e2d52634c0e104152fe65fc8c66940307dc13c8a00980700ec11581f71806082a633c03b045607dc5e8820b01c23052632c22d17e1318e16488d898c32674203838e98bf17bc3d64805900a1fea62ec0430139316e36e82c90d861afc2888bf904fa0f8c3bf4c4580c6095a620c3eb089120164178c41100a316c1158c4495e7131c5794c45988220146228c5b8fd6316662a87e8988b31144104c57897a29923ddc27b03ee221412487bb14ca0fa42618bc3186d31164028c3398662c0c62286dc986730cc62ac4b714c93106620882e98a7067c0984c5189c62362193ca651606132c13d888317d222b40fb8209006a11ec19b835b10e230dc007838d064e1a92620cc411041313e0fb827b14ca1b041f48bb71896020c12a4c4d83ee09ec53286c107d22edc57e8c4b89a6312639a87bc988f09ec0fb8a650d822bec0bac3e903ee09ec26987b90f7e1d640ba801c988331044d44c4589ce29942658bb7120a236436d81f704f6069c1294c4198821f7a5dec4cb1779310e16481f704f6299458186c1152e132c0bf84e5120a1cd44fb87470db223643ae87770f961d0431680630be209640738154988320141158c3a987f033c12c417582ea2f8a61ec35b0ad530ee24b8c3394ca132c58182c903ee09ec54b8bb718660384482874704b223643be84e702aa1d0436c4c3986b611ca61bca97176e30d607088f498672edc39a8c318eba018a617c98f0e56299426784d1176e27da616cbf100c526262778988985713bc4dc4c29845a07dc13d8a650412309e23086a4984b131c5324bf989ce2fe219ec72b067a2362402c8050ff52f5e36586cf17ae2b12611cb530a2130864fb834111f9307e4078627101530764068621101d1cb646c8bd316fe1cb42334c158e5623645e98c1516fe11a260ac039067b27dc19e89fe97cf101c2424ac780a2267a402c80504922b1c450889f0fd6305443a8a9f158a227426e822d17cd30563f581f7182a213c60dc26f044a244260cc6311131305e1f2846a982b275c44a80ed0d96173c2a84c139136188444c4ac7958e20b2608cbd313e22dfe22a89fe958f2b1c5bf87f904561fe40fb803b1822217413782089823275c4568c0f81da082a606c34708d5302e02e84aa981306840d5812c98071b7427386db17e203840fb8c02980f284c3524c03980611543524c038e661cc43ae874f00c6300a602c9d71151) (q (ReplayFast.packedGroup 6 0x102c2254caf89d627544264ca983ee215c1378ca7091230ec43e4ca78e161374124852f0d961b3c04c8c05832e0ad226ac82d10521354602848d0e3213bc1158cb30c422e1c5f5886511b231dc62c4c0788a200ec6064c058e32137436586cf0a560fcc156495b92b620a440c89d5844a330a4adc481064e20b459b871916d11e6e36c8a3f0c4e22ba26ac719090727543cd44818fbe135424184d5180e20a42408ca9118d120619382490902256c26e84eb111e30145eb8b1108422da445d8621182f17443384b878592295631786da92f718344bd495b845a2f4412484ef09d6275c52a8ca70c421b6c63b8b8717ae256c60b8cab868e1cba5c3c22d110e2e1c5f44ca7845a275c275824914aa329c5b488a5195621ea60bcbf109de305a4adc95b0db532ae5f4834704da2f942e786d0994f2f5c5b4888a94ab13ac11681f7049221844328bd701da295442f448189020c9a4e4c3430715120624086d90c5a1b74655882292b732ac43b44818db218b436e82c9147e256c240886889ab0c9c26a8ba91392230c661885a939327245d48cc1198632bc36c44d5980e07dc1248cb5194e135446384eb111e2f5c602887f197703b41158a5489ab0c9c26a832703ee13746628cba997f188436d4cbb845a275c65f8cbb10ed32fe243852b088232fa097c133025e06740eb4cb5980e329c65a882c999310c4663c01d0f6d256e4ad82af0f3532d665a8326997f0ab43674cb584561b6451f8627197e07dc65a4cab845628045db8caa982f21dc01d89f308a2305c5c24cb5996a331622886a4997f121c61c8cb3996632ee5b38be899672da44524ca7918607dc12486a508a2115c43e8bd71119301e1938c07197e120e6538cc517522edc5008cbb1966120c4244cbb858a21240078cbd197533165d481f71182215c162826f13fa082412a8253131e1b6c070807f034e1d1446c89ff0eba2f0c0314ca7994e3302661c2c51965329e5e58ca7109133065e58856997f1c4c46388c3195321bc654822d090532f64ce8405071d120e500800f176e13bc65d86db0c5e236462c842b090532ee36b8b85085619c465cc3e716d932a643788c3194f1b7436c82c90c5a120646c81f7001e3164215838f09021a92603c3271952329c4e4871e975308b41128858939327245d484dd0db6188431384eb180d32ce1378bb8980f08ac0fb8249196632e46038cbb187600ec137820b01da214265dc84b0fae21da65cc84d0fae221a659c22b03ee09246598c07196a30ec136826f18d6215265ac87b0a7e21e2659c88b0a7e22225d4c22b058a21645e88a01058a13740fb824909de13ac5d4884d13e6212c603c487180d2726460822d10ae09bc5f488a703ee082461d803510fa121c4e44ca78e26231c46184d5996a263c36d862f045a280428584eb0eaa23643df8c59194e22ac65983e51302135265bc03b08d532d65e8822d140213bc5d48b85194e22ac659c9f3110232c62438c3899531b7416286d91952215c657ca3f0c4e2154656c53f10a532ae6538b8499531c4c4164ca781da17942a84ca5899a328e13f86c298f331e45de877e99431e843a14c9f95822ef44fb4c9d84fa326e2f586c099330cec4ff4131834206ac0984c9784fa1b0264ac2c90eaa2e143ea827d0c7e324e2f086c09923015c0984c7b846229d2621c5e70ce530de0888570983711cc51cc32d07da0d8250cc7ad12090c9e19387fa900b319c23d4327900a1eec3fc8a1904561fe41938a5111590c9e3fc827b03ee306c51c87f911420c9c42e84e3186e132c5324c3798b223641618b8a864f0c9c46488a10e2e23140fb827b041200d46214a398ff20c9c464827b03ee082401a8a3910e2228457e8a6509960dac61b4c43988611ea51cc48b13910c9e450822d184a0c9a50cc7bb100a232c50c8a391141306e61d888297370dcc1c54a398e1a217413787f90e121f244624a198f761fe40fb88c9045a28644418a39115a03b452a4a398f76232c3fc8a19110607dc4028a390e22306c42e4a398f76232c50c8b9b1142232451c888298cb10b41f386709473232c3fc8c6517a208b40fb8c7b007628e41044c7b8ff207dc2e785fd007622fc462820b18f632442348a1307b214dc59a4c918a1a2f4c338840918fb189446c4b9b8f76201445087f911922e6c4414c7580ba09625cdcc65045a07dc01d8c3b041609bc63d885d0e22231463e86a494331eec3fc88c9045a232c4028a190e2221741378be9115a2e6c42e826f03ee1fe4464822d041200d412484dd16b231d46034b9b8f7622843fc88c91196201450c8711173621721b5c36b17d93226059808d0a252e6e116826f17d222b40fb8a47016a2f441048a010a2e0bd401a83e105862e6c61b8c5908b62aec46c4a198f761fe4464822d119607dc64488ad01da082c01a8a1899131eec45088c90ff208b446281f718863224647c26d191b0824645c03508f532263dd88c5172622843fc8c431196224c23d8c6b0da6319c30684ab095e1054641c53b07a5310e19b835b188621c250cca1b143131d663a847a97c3319c2554b9b88ba2f841f283e108f62db45cd4c7f84f607dc61d47bb90421eec3ef4c3b845624423ddc7bb18fd2fb622c84848f77139461d87bb100a2fb438b8c870dba1b643168c82990f31544464c858e8e1df25f6c4970f76) (ReplayFast.packedGroup 6 0x37463868b689b9f0fb41e84dcd812a01da6e5c35d08f5372604b83169b8f0ff446c4c7b83a231ea6e2c21b043e08f40844dc38b42123a6e0c4e50a2136fe37c86ca9b7b0a1436348f386920d044794d4f8352353a6ddc0bf0a6136e66d98db11b6e36e26d8c5510f5a36c26dccb7511b204b40bd89049b6f044c60485709b6b1c4c5b44db381d636c607188f49b5f114423580ed1b5a0d041078d2b0aa21cc40c087429b5b039c0fc820a9b57166c6cf4da9891a2de26d3c59d0d7136962ce894c9b471bdc3764da189d628fa33fc67f0a61367e24686b09b3b0a04077820e9b370dcc3cbc45709be1212166c797059936661b9834718e1365e1468037041d365605d83188e3b0c5418886930e39364e07689469b2318c436d4d8f8676154a6c6c43f0d2d362e0e48b529b13131c4f44d8789121bfc35a4d8589d61b726c1c6f70ddd36062638a409aff1c343594d7d8cb613f43794d7b8de61a043774d79807635a26bbc45911b535d61ba8b748edf1dbc6b8c1a91ae135ce06880c9040d35c60ce82f29adf0ce447a466f8cde0be26b6c2a1043d35ae25e86c29ad3114c25e84689acf1c544d14bb585022ed26b2c2d904c5358e14082071ac305dc1794d5f8dea0afa6aec76701e5356e0e082e49ab3058c16c826a986b0a1417940e981d230d25eec28317b9355e277836f090935561b989ed07161374210852a9aa7162c35b4d5186821cc26a7c9ff12bd353614289109a9716741204d498e2e166c35c4d478c6e1caa6a2c5ed17ca350e1f286be9a830a2c64d429185221e4639a87909a7f133c35f4d3d880634ee19083be9a730c04297428f8e6a1e441474d3789fe12a269ac29504c534ce0da81f09a6308bc4884d2f8c5a13bc3704d2d87be0f8452040859a560bd40448085146534ae047808b146534a60738b7e9a4f13bc4c34d2589ea1bba691c7130d9d348613d86c09a3f03bc14082069a3b10cc05885189a372b043bf4d198152029c1334d178e32266a68acbcf0ec603c2689c6270ce5344616987010ddd343e5ba85729a1b13743774d0b8b421ada684c0ef01ce341e01e8c2186923082682c415095d340e05282dc9a03031405f851f01421bba67fc4e5167933f62f782870d8d33ee077855099f3008400f861899ef0dd41bb88da99eb0ac4159802499e70fd43654cf1953e1b3c677c6cb05460a941fa802499db01b42574ceb888e0eca195c32b070533a6223853499cb187434c4ce384ca06241354ce1813e14b20d1c1a3019e054a668c26504d206e45824cc399c6153a50cc43114321ed265ec289015e0be264ac6c10d7e0a2414383e119911f6623b8c670fb212ba184c6cb0d9e065c64a802507e614ac29a83091967028c05f4c95813611da63fc3d9069531b614585ef0d8131360fc86a4976f189c5db856e985b0f94047817d18512ede31386d9080a0dcc36d8bb70bc619c439587b30a9e10141ef84e5086130a6482895e976f06a44d54ba98a822c8e2a1800a92bf101446c493f969e24fa2b2c5650ace0fda0bacce118b20c9c0ba895f164619a45d488a9045629425d4cc29176d2c8e12486bb056e1c6c415827b0d82173c0fb8bd1045a142c4888ba9088e164434b861d19661b624afcb2319c209ec0fb8c3b12be20aa276c4ed1371257e193824919c21aec0ba82b70a162ea4009827b18b20c9c36085cf19d105d60ba8c7f19c105d66708c590cd20c9c4af8175176d2fa61168be8976f09ec0fb850b045633ac2438c4c82eb09ec0fb850b04562edc43f8bd1196629943608a0112921b640ba80e118d92ede2858487175208ac5008a6504f61b045db83e90a6e2e1461588b2975308ac13d82c917a229943608a0107d214dc5d4800f185a1b6465e827b14ca1b041f48bd1170930b6616877e9753219c5c28cc31371257e67082c518b20c9c64a8ba910b20b1413d8be910a2212c285801312be21245e88ce4992b3344591cb2319c131365288bb7041222a44328c4d19663252675cbe910ed2c8e1158b2299d31c6c2238591076614d43508697083602ec673c1e5005d33461938c59002608ac670827b03ee142c5db8209006a334423b8ce6989b08ac6264ce7845621fc42f8ce599661b645328c4d185a32ba668c71b0582111c2c883b319a214dc350869703ca106c29c866699c33164670882c99c70cdc2394ce18c162b2a66fc70f173d337627686d899b7111429a4cd18e36184c05e8cd099b307ac18b4cd788a6128266ac26d0da1334e0f5869c92bf111c4af4c6d88ae1214636840718c5334618b868f0a69333e0eb812c99971c3c3674c5989021f7a627c17104a530be4c788d882e3032c0b8815480ab0154106448189020c9c62c8829199608ac617850b189d332e63f822b18b2332c4144ccd89d6207a665c27b0a1629943608c9d0bd22bec661cc4b09da2e12627c4eb189d316636e8c591051330601a8476985f2e1c6174cb58bc619c2215c42b0ce132ce532827b0d820fa41168afb170a13b4614817498b3261c631827b18b217a43604caf8982130c5c24ca98eb2018a653c4c10efd325622b8a65090a1b6404684c106e60dbc64a448189021f7a4eac1c905e5256e113891089ab11443f3448189020c9c4ad84d5194e230c4ea885a994f1374124870b1952329c2468caf0d961b3c55b8197056a025404c84ad0a62)))) (q (q (ReplayFast.packedGroup 6 0x3027a9c147028a06340f94f51804a0d742394f4f90ca21bc50b8868881b10341bf4f4d8c9a3d2e0f1869a9e93173406e81669a8f18e46a349c99a5a27227a3c2d70dd90bb627284c70d860bb44d441f5805a00ac0128079079a30d40fa8611033130d634986890331242e25584a900da242a611c285186a0bd446e89e902f6379c0448c2294ef08d453b4f4585462c1a7a1c23510313d0611a8854996714d4659852a9e7f122c2cd8a8c9e7b08ec6c3425784b6095c0fd827f04fa23d279dc5891afd3ce636786cb1e6f182467a4e53849a16d2657cb871ca632bc79ac62d19b932be64e8caf0e56380a729cb87193a263c39588d91ca6380a799c4c30efd3cc632a802e9e5f004c1d64f2d8cc21bb2795c6910a5d3ca613480a500f13c9e14c829700493c9648686d29e471b3c36582a512f53c8637b8df69e3f091c10c4f1d8e1e37da71cc1811c7135860be8d609e37056c1314f198dda1bbc0dd841d005d3c5e325864d005d3c560c0828e9e2703bc2a88181040d3c462c2865106fa15f2787cb3b105d3c360c9810c9e1715040054f09832a087a783c4ff005d2ed64ff890503f22ed2782c5d913c93c0e1fa847a998f131c4f84c898a2232246634f018b1237ea33fc67d0cfd3bfe081821c961702a45854efd88ee11ec24383609887073c6214ef99df2173277dc6490b9a1bb477cc5471def06e40b34df59bea1b2a77ac19500493bce2728a6a9b4f08fc38b8da687a3104c19883d09de319843794eef812e02fa776c4bd0d7d3bae1a3838a9dd3285c2ec89eb0c721544512808f02fa1dfa773c0910a613b9603682689dc718c44064ee181523b7e05284aa9dbb1c6c7094edb84ea35aa3b6c0f1022e1db43b14c85990a068a1d5c49107553b6603084a29daf19543754ed58b3e1a82769c2d71d493b462e784210d2d2eae5d5869e9d9f02ec0174ecd889614aa765cbb7101d3b2629180bd16121a72763c09f017d3b1603880329d87131c4f54ec181e223f43b14ebf93ee1ddc0a944038dba1b6424f81ad0806278a75ec447091a14aa75dc19d19ed3ae622888029d6f131c5314eb5907603b43f04ddb844a1f7a579c8410bc620ea538c34714e123de4078ddb101522165798875097a221222ac45501ce23da759c4a91d63102c1f5844c9d5f0ae42544ead81360afa755c65b0dd53aa632e86ec9d4f07043314ea585aa00ba751c1b3028d35366a688189d432bcc35f4789850a1e220bac1ff02e91206093848098b31b5462c47bb83fe1eea74fc5dd19f51e26146878882eb049c0ba44818daa120270fc5e30ce531660ff8c588f771b543dd4d4d844e35325dac225176931fe1908c7e8abb157470f4e9d844a294274dc4c70d853a661ba856e9d2f0d6c23d4c7186e631c274ac78f11b13a4e38686ca9d2310bc30f86709d1f131c4f94e8d800a01224c3c4e7130d3a2e2c789549d13139c4dc4e8784720862742c0d502111e4615086d285271e4414949a193420eb2741c2f505f2067c0ea4e818c921c1473fc2d30dd92b3e3148acf0cf139f637d89b296e32dc41a54e7b89220eb2559c00501a62aca3eac0c90aa119163ea86449cf317443394b898c762e2273bc799059539d631e86db035215c2739c4270c5a19c23d1c7a30f0d39c64cd80489cdf001c0244e6d898e1afa735c0b5168539a60bd818105f1399e1f483e30a3139962ec8a171cc7154413680df0431398606981089cbf179c4fb4e5d8c42291272dc5f70d95396604482f49caf115c72ac4eb13d9394e26184c11209394600280769c9f187416086da9c9b0a24725c4d10d850d0e267834308cd30460e48c109c9317ac0e786729c8f15fc35947c58eaa1f142784c9b850e326a5f3c40917cd391607e821e9c87018419084a29c8309d43604e3f8096087a71ec3fd081219c271dc3cf0951297652e82f29377074417c466f8cde145a488c22f122200ec4dd433386660e0a71cc17b05e538de37c86ce9c6b173c33686d304da0bca719c383075d28762fb8a1c88f3125423c4e3180ea09a2717c5d90aa138b659f83ae9c5712542394cc7998e10ca714c26d041d389e26389e69c4b0cbc1b24e2380ea12ba710c32f06c1387e1978dd69c3b08bc54b4c6983f231a20fec73303f9386e31e877e9c330ecc19583b49c2f009c3b981169c2b09d440b4e1383da1a62708c2a104c5383e2e885b29c1b001c0254e07843a086404d8e069c170864704c29d053e0092703c19700491f563aa87d49c0b139436c8485080e0de252ac19f14a9259e2c589669c071afc36185e904fe27da700c56f090a18ec22c8d0e9bff08f40094dfd891e37ee00983ae9bf308ec4f987fa96bf14e429f8823176e209222dc45b0e611296252849f01062d7a6fbc6cf0d960a944cc4df591ce0acc3674df3888e121c2954a258bda28926f8c7171be20c5405c80249be31c5c0f583128f1309ec14582cb0f1227da211cbbd0a22144c21180870efd37be16b86ee9bdb1bec6f5c66105aa1bb26f4c70112f1379e36d898f034223626f2c4470e3614d26f1c01d0f9a17c26f0c045008e01e2682cd050955370621684c51b81377e05984c90a25377604d80489bb7187c4064c11839e1dfa5f6c31f17d91ce601d80b51b5a367402d8c110e7200426ecc04908f534266848a329baf0fd41b04dd589d61b626e9c3ef07a5) (q (ReplayFast.packedGroup 6 0x2e8a820c80f1002201c51a87fea07f11dc1d08494a07b2a24690502d873e0fc4224501385f63e04052903109520fb41969012a01b1a4c2cf870502160adc0cc42fb85f60ae4806902ca07712bc81ac075001540b681a902d05720b0419b8b1b095140d617d82b905820b6425784a904ba1b4c81a503781ce23d246ac8d5105540d619b8b1aa04f137481a42fb85f6409a816c2b92002311a813c2b920020b9c15c8c4791c600ba58dc4dd20350bee62382b9005a00a425784a916360e84813902d206e141c38986d105f614d281cc7110d3940de15c84a9204e40b416f50358dba40ce45688bf0e5e2312816c6e70d95409e15c84a9204e40b47f45031806229d2817c091017d40b627a83371f6540ae7368894a04f00a40d981c1005a311c34e86e7204e40a68018506a04f1b9c16f502595121b02811c029204300b4283501f9026407642d87d70fed2c6e1b18367000e2c6a623c39f07e20d9a15dc02100460aea0fac53d0a8e311c7c0825d0da607d454e84a909ba3b8401782d905820cdc80dc6dd165d311e0fa8ee1005e14f4623501983a2214280bc0bd00494046544901111554056360883b04f62022623c5470052311c00480051f0201dc53a802120273fec1b04c478a7a311a807c2db005d311e62381f50572403c2545011917a1744461500f815200bc16c8fe8a01b1b4c12e84aea017154c4114c47801200142ac83650572008462384a8a0133b7c01750078dba1b6c7e486271f95401619388169c3f1fe446588ad116e22fc42e88c503a2387a801c71b0d393f7e7ef88c8a00302a405284ac9fff3ff41938847107620f45db884094eb024c03b41f5805607d40168a7505cd3ff619388449ff322dc4d6887094eb29d40fa802b000a13f42548d05078a01dc0498ff91ff70e8423b4ff9801214f41b04ff7963e20fa53ac53d14e93fd62e986729fe7114440e4ff188a221f27f7c87d1302203a7f6c2ad0da53fae228883494eb07d4016802b001200141b282b9004201dc53a82e69f633ec443b4a7589fa12b20fac53d03ea002453a859b06c20fb447184a91fd313745bdc2c116f53f9e016802b05c93f9645288a310ca3f661b98a2e9fab154c592880d01da1fc253acfd51a0a09743698a750a8e0cdc0fa8fd9165e137416086dc9fc70c0c17f869c94eb07d47ea8d0504ba3f6403682610056002425483c5079a105c2058361074216142cf8a750a5614b438d80be9fc3176452c4a75804a0cdc36982c114ea07ac06b819894eb1c8434e81c5031a2cbc53a8fdf16b63f8445e8d9111693f8636d8fdd164a2154611880c94eb382c1118a749fbf22ec6c888b294eb29d46c88fcb0db929d642a8a7511312cbe59788ca9fbb229431888a29fb33414036800911c60f141b083a10b3e3f627edc7030a553f6601282d308ee091c63380fb1c153f5629e81f500120d9415c83630042167c7ea4a499492205259ccb3911953f562a384af0952097426e84fd1fa93f5e2a988aa94931fe452488ac9fab001416086d31faa035c71f4fd5905a1b7459c4fd383de1c8434e4b398ff222b459c8a5910293f46414879b105d3f0e7d68fc31f693f3e11e82189f6b231445888b91f6a28ba7e6c8cb09ca227a7e5c4e5112d3f2646284e511353f1e7da84849f8321c44418a4d116d3efe43789ed11693ed6458837310d53e5e2a7882283eb14f40fa43079142360444141f583ea00246828fc1078a129c205836107423ed4295852d060e3e5a7dac1f51f6a341412e8fc100120f141b083a1079a1b4c16083370a863e647df8a891f862cbc6618fb69f7f231444d84e51f7d3f163f988a714b2203a7e0cd0504ba1b4c0fa83370a8e12a47e08f989f871e6c5974fc189ba0b047ce4fbf8dba23127dec8a5145622527dac33705723ed214dc6d30d960a6c3924fbb898e20827dcc8c3117a28ec4554fb789ca22527dac547095212bc279825d0da63ece7cc8faf1512153c5208fb1898e22527d7c87710f61cbc43e4f9d8dba2cba0fac53d09fa3ebc7ce82d3000a3414130825d00da12a41e2841701ae388437585a103e93ebe7d783c51e493ebe256825d0da53e7629e8f9c9f5b230c43788b5163e22f27d5c8571092214c58f88549f53202c7d3c80f101a2c7c4004fa5900e204c407880d1c4e200a7cecf9d1f4713f425484170dd53e8646e86bf10963e7e263884e9f3b13f4169802b00121c9c25483c508160ae41b08d05090e01b47cdc0bf0a593e6646188bd0e5e22aa70fc61f1c3d3e5e1e280050956098412e806d0da61c7c2ca85a101ae07d27cac2a500493e4e1f08c4a9f2301b404d82689ddf37cc24384470e3611dc777852c9f1f173c35f4ee59c123b927c6c1bd05c93e2e010802305793e260898f878c6a15c2667c111199d336e38d8cda9f0b0d1c5088455928e11bc22a84669f07030418b4f819a0a3dfe54e84ae9efb00d41044f7b8d9e1b2c2fe897b012a026c7bccd05095e2a7423d4f7783a228a27bac57d0a6e16b27b9c05f11e92ee61198bb89ee30ae41d74f6f8dee3ce27b6c75900c1368e32b8da29ed709ec57a4f6981820c627b3c7871d053d9628e84729ec703745824f61968a0c5a7afc1b30d393d763658f37199524c620e80a912613d6e34f8697032207ba7acc7670e853d5e32787050de13d5604c80be84e709cc5a942a98552) (ReplayFast.packedGroup 6 0x43d22e3c5c7201a15ec80990a70b3e07b4010802307da0d8c86884af21ce2cc423b80051e2e4104814c5cd2042059a80bc27b04b1404e2bd8f170af641341cf83a10b8e40348098357200211dc87383cd0a0e1c6c6f28cd3202d404e1b282b9004612a42e6854702ce00b40f290288b8f40342bd85c7214e167c010802307da0d8c86884af21ce267c59880051e2e17340b38477005a078c8209012a1db01c447c45c78af643b487c85c7133d43e6876857b209a0e7c1d0900d21f243d687a8476a1f300a41b282b9004612a427b8fd2a1db15ec78b857b209a161480683a103ea43e41ab847721ce0f342a385cb21da00bc091802503be070a87cc2b90952137486d50f790ba27ec42750f5866e430c27b90f1064e43d441d50eba1d60092878c04511f1439e25490cb095d413629f85a8a01b15ec32481f511ca41341cf900d0e0a1bc434e84ff19cd430e255803111f140360fa857b1af613fc32486ed209a167c1d0882d0a8e43b487890c306ae11dc0129031201a172c25750c3866e0ae42e684af0296017487190c321ce43d675a8552a1e343c4879d04908ed43c61b282b900460aec257810921df40c410f50ed80420d9423b90eb8086002a874c0c30139413651c836321a212bc69b84f52099439e12c90831059439647e8c9ea1c72a843fd50e191323a6c4d450df952e208c07687dea1bb3e0423b90cb814e40c22bdd0d9219613742bd860b21b72cf441748d591aa1fea86cc33721a9435e1d0839f0a55434e8698822a1ab208c41690d39696153a863c83b058a2142777c4a9218e3bba868ca390951433e42282c510b543363188a6c9d3720fc16288548d0b03b4409457b946215ec1d0839f1fb607d474d87050d0a245432b904583ca1a72342c7050b3e3abc37883570cae19543428a9d09624114017809f048a0c62822c94115b20c5a7edc4f51fb53a6e86584ff208a20b419b8e9aa1973abc864c4a92002431e0158a9ca18b152406e802f01b6195c37686930385430e41d880903ee420c12c4e9b9d362c94860c8771f62290274dcab110f63a6c44c457b83ea15ec51c8361004212bc69b8a4f00ed42fe43789ad116915ee2c2864f14720d8437686f30042008c257869309fe13f403b8005005e05ac2bd81c2a17b41fc36189eb156142e685c86270c4222ba85dc8b111d221aa85cc8b10c6222e285bc4f3083d42d62a788a5114e2ccc45150b38b1e166c1b050b1837206cc0cc4faf94823eba857c72f10f542b642889e9101142ae20f802ea15322b44628a691195429e2c9859f06c142962728898a147091c10d4aff89fa196c57f50a1904e174c414509f93ce215a84ec61f1489426e0ad800aa133279c413509785ae00ba4ebc70d13ad424e3fc8c3b1029414684990510d7d42562288880a127299440789e71019424601d846ea11f29044405073805641ca846c1c10dd5422e4318b9b112d422641a8feb08cd0c0618083030a65421e41a888318b2200a842c6fb13ad420e13d82750ffd4206019800aa0ff20ec4bf8850a0fb250410d4f5f83823d7a83cc71719a541de361889f14ee216a839c02d05cd41ae520887683eb15640fa4e25a0f6418400542e39c12087a0fad0791dc23894835907320c20b8c0fa9077069e002a83bca3920ed41ce83584dd20f23b8471282e303ea0b0419b802d03820b3c16c81b920e641d403a83c9147209a41d0839f1c1211dc02180250a0e0a8c659907d0b3620b44178b5f105141f638f859f0dba292283dc91b001541ae0fa82e31c4a246c83550799c4a0b8c15c84a920ef24c483ac5cd04c212ba839c32f001541c639585e913ed38962ac8e24a0df3b7c836cb15005d41ae71d800a9c4b389477082e705c63b84712906991ca00ba800c4a9095628e48188ffa9c4b07d41718e251dc20cdc834832f14720f2400583a108ee40c425584dd20022dea82bc6dd2017211c40a81f7041140060d981b905aa1b9c36590571df3037c8054e2585724004834802f0952107471280231df141a60e08b571df1419e81a8f80a0cb246c17d84a8a0c740f41725061805e10547114f6b908622ec7b588c6a0bf22fc43888c5163e22da638c8690fe231c4457505d905e1fec62c8816a0b709ec0fb8d30983b307440a4d39860634e27b5c8c11ed6204282cc83d0c4e210282bc04500860adc0cc8024a0ab21144658c591025414e0208032a0a320fc2e98840a09f22fc2e988c4a08f212442a885310ae2ad442742e38ab20b8a81ec02b153a4002813c1f704de0952623c327108d2c6e42a8d9110a50bf601682dc85c70b8c0fa8f8100ea0bec254825d0da63b84160833705fa2c6a5d1c7210d3a168a17ec2d9188d0bee196800a85c70bec7708ba30da63e04365903105fa11dc1d08a3909521b9c28e902105c52e8e77082c11746411c173903d066e409a75aceb50ff9411e5d182fb1dc2413c17381c10366411c81e4ee39dc6202a827cba31dc20b9c016850720794136818904b892a11da824c0450015411e82090459f02410e8188476a083146c28e869ca07b00b4816ca9d0951407645e86311169404e816869d0d521c825d1c2fb03ea3e04052901309ba13f437486e709ea40b401780a520620b040d982d50d3a0cbc005903f08ee293c1d086af0b161f6c82088291746211480e88aa974740f43f08831050a))) (q (ReplayFast.packedGroup 6 0x267c2828b310a0e001457f8a4ea0bb059c2e64fffa1ce11da7ebcf830ab215e41ca85a11ffe266c1d084771d5e266c1d08e9c9f070e544cd848908ee15647c1859b1fad3e0e1ca899b091211dc2ac8f831faf28e48734f83872a15e42d0905d072a266c2448477008a23e4757499b93360e542ac83630b42166c7c1499b872a15641b185890b360d9401082b90af2266c25484af1fae293c5985191a022407e360882c93370e542ac83630b420d9401182b9203e0aec4cd90f781ae042280fc3a11a2d3e2e40b90b915993e0e2bc905c9d5f439c7c08a9d1a6700ac8184a698fde29144294a09905e42e487b499ba1ce087a2bcc39503ea28244cd857f0b1228e41b190e708ee15e47574a0994120e524cdc1f5072a266c2ac8f83074229a43808d329643205c59088a70fe629444074f8394720d848688021095e13fc27e90e7166200bc23b8a4f0cba3abe35486ec94d315640fa839513363e0c75785a114d2407c4224a69872a07d44cd855914d13ad645187ef10a61f5c4054a698b423e0c757833714d220ec75a898b108129a653488a70fe6215c3eb880e94d329a44114f838dfa35ec37684ff09fa195c0174eaf9d5e28e41b085a7057608f4873821a9eb3035c3ed4eaf8742408474ed0f108ed34ce37686ef09fa13fc23b90e71eb23aba4cdc1f5072a349419b855906ca0d8c15c802100460e842cd85a11d3a1c044cd86ef0dda3e2c27f8d331f053a7674e8a4110ee2204534887c9d3b34948ae91911d3a21dc440887d0fce200c8c9c5e314b13a7674e84c7203f407c4554e9d913e22543f588071d3a213a8c8c2bb0046439c10f80d71b89463e8548878a31b20b48c5cfbb1039462646184c7113542a685488b49a4b1bfc692518789fe13f4330802ea30b29044254f318cae3cc28c1c6c32253420c89487fca3031b0c35f8ab10ba621044bf8856a2ff18848bd517d907e20cc7ec883ca2f72b3440b51798c4e29b28bbcbcb17fa1b628bac1f70412014c1c64d0f91d20dac1b9863b1a1d45ce53687fea2e328bc1b9881aa19b225c41c90cd109d45be41982c5109145b604482f8a2d722f444c8d8110f545a636e8e9b0c62456a8b3c83111ba1ff28b2c83f18b220328b1c82f1596205a8b0c6d9104a457e3188826a2bb211441c84c71069456e41e82c510a545668098b36a2af211c465885d209e39028aac599224d454e26e8b36a2a31144441514f8a460c5a87bd0f714da27ec41c514d89ee452e87684aaa2931a0c298514798b21fea8a2ca6d102d07760ac81dd0331450e88986d8a2830b1489fc4e5107144f640a822910b92ff65fe8856a277137489d9113105d44ee36c882ea273377423b5137879a13cc254513580d600ca533c4c714cd0e562ac8394a26712ac25784fd153944c600a8243027d447688e8828a25f19dc0bd8670a25b1f9c3e4884a82ab096412a81a502a944ae1b98574a2530a144185127903620a4892c82522472c7c41351218c921bc288ec81b104210bc88e4bb5976a236288fc81b13da209288ec81b1736209282bc52d0e0e40ba80cc87913da217a6e4c09b1b913d6632e802e9d5f2a742e384fd0de133867ac80f097c311ac04684668af740643f64395872a15ec757802b133e2a741e48a390da60ab41d0839f0d962f8439284f719c212aa5f0c3951d5e267c15c8a39074211dc0158a9d07921b4c67a84ff17c13abe1ca857b223a448475791230da61b2c8008db504da147426e8477006a439c1e48cf5223e415c4218b3b1191415e7a1912520ae402c5659058a24b1b648055123a23a44847578395057212a426e8db521b5448688e83950af60cdc88f85a322461b4c1ab900104da3fb426e9120a2470cdc15c84a909ba3f5c369896104da44864158f431052208441188190a9e19be05a866ea23f14fc88e50afa15e21da88ec57b222f0cdc41188270e5e20a2854c4c7112d40a611c821c872b0e5481484f721a212ac1d0839f19c140a62bd83951d5e42a488b84dd066e40a2864c8772192220288bc53f21b142a6254900105713abe27a90d1095212ac1d0839f057214b404f9000872b43642bd83370a7e3abc26e8395205340a48549113904a189c41450298db242a27ebc3650572008401184af133e2cc4002850520512bfe2e6802d02cd0e562bd90d9222614fc2d183a1072a0e7c57f8eaf03ea3f5c4148823105a178c6614fd789fe0cdc15c84af21ce0174017865d0b9a052c78c87271fae438c88b911b910226044095117a22e3ec42a78af30d7a09627ebc2390436087413680df0aa63f5c7d886c2a2331b0c4165117a22a2c84531883aa22b2104532880ea187178c6904eafa1b214fc2bd85a30742430c7575113a1b215ec29f85a4a187430c23b5015a0223e642a79014a22340443608f98a21f1bcc2e384a8a21b03fc10c510b8e3e3b1c2985109904a441e41691059046440e5db8828a2032edc42b50ffa1a63e6287ec1e1062543ee6908806a1f340cc86ed0b90db1432643e8bb710f1408686e90c88b8f105c54e457b8af6171c51890f9214e167c01183ed06c64344873899f08ee396c78b851d204143e62bd904d0b8e28c472d86d30d021c3c87c835719ea401287cc3650572008c254899f204340847a450f58db2404e2728820a01b02ec6f245c78af6171c4cf8a3907420f2485382b9201a) (q (ReplayFast.packedGroup 6 0x290443c51bd948221ea85bc43f216d42ae1c090aaa3770b8c0c38fd0a373139456f4bc590ca2f1444a51b79e4e099a8dac833106a293441e51b38312070a8d8c2470441036e19780daa35f01dc8188dcd003e37128d4c4891e55469e27991a6a34721a43f8880d1b2621ea8d0c1e5062d45a6638802e9ce33724738515f89ba3f7a89ccdcd21dd3cae795852ca26720b4888d18b13cd439659b882ea1b345a436c50af900603b43f350a7942e20b2833c88108a23efa81dcb2506c53f4670482629e37454c4174b3991461dbe4328559949a21da1b1c86910f6293445741f582ae46640cc40dd881e107434e40db86c6036c06e81f5123612a42ac90d11e360ae20facb390ede0d8c26e8bd91c4607d436586f50e12002c2a18fd083eb0d8c06e8b3917b2267c3b781f509fa00bc2ac8c7104da464278dc3a1227131c637e8aaa83eb0d8c59c91a90a86137419b81f50ab2437459741f596721dbc06e826d09ba0cdc2c7859b0b3a160c597882d0d821b647ee85d918e1037659c836303ea03748328f1b235903768d480dd04c53f7e412882f1f67457c36c4b3986c629241b18547207607d453f83628edf1dbc1b181f51672151c81d8a7f894e29fa7cdc4ff00ea35648304b398ede0d8c524c91b11f11dbe7d98669234642bc83380c70ab20d8c06d81f5066e3e6c26e8bd9095e267c59c86bb1492049c2cf90a707ae1b4c3058cef04da097c78e86810d263fe401783f90ede436445d885911663f7c1638e17144d436636e8fe50aa6153c0bf86d921673b8c0d6901b0c623a5674a85f2a037225c42982290e561dfc3c080b31d051dbe464885d227a1dba7fcc11b03851dbe43884dd1ff20dac3b74a499f36468c857855901b6137419b8a490db242cc771855301da3fbe3f786310fe12ce61b18f9b17b2267c26e8fb3234642bc83380c70ab207d419b8b390b3e43641318161005e13cc597901b232a3fbc7f286d90a9e2c940d685ef0d7a21a42118898a1b33ecc59c90a707e2008c2ac859f215e036c1b18f9b17b212bc03684dd2346419c063833704da0afc0f68b2f21b246547f7c6c11fca17642f7886911320dac8724b39a15e156406d8f9b23462ce426e83371fdd43665d090029f373ecc857836320ce15640fa90d1095212ac8d683a1073e171c039806d02b6098c151818f052e1a747cd87209fdf42cc7ea86850aa53ece8d185590b460d8c83380db03ea43645ec84af133e01b47d986d306c607d406d91a30ab2419c86c8bd9095e01b42d1899f1f660a8c012835704da0cdc7f74fb3866e3e64812826d04c6056c0b08025005e0d5c2798fb2a1b312a425582b900da168c1d08005009211da857d0af0ab228c486c50458cae1c1482250af86c644cc036807320ce15648d180db03ea0cdc2d191a109fa00bc0b0826304da4444151802506ae3fbe3fd882b1fde24448575111a26601cc8d084fd005e0584131826d066e44428d0c337234246b625484ab07da46ae0368024a0cf419c1b151a997b240ea8d1c53f2345469e27b802ea34b154c2a785d90d09468e1b18f8100ea2c8a8d0c15b04c609b41519110a33f20a45f587dea33709b43605199826e070a342c6850fed465e45587f714b2204a860c8e91035426e8c4887c9f87214c45889bb850a2bd22b3c87910fa2c7c42f42fb917221544dd87f0827b059413540db85f60d8c06d8559027a0e8423886af1472087471180d7001504f617d8477008a2c8c17d8477008a002c06d833706c60bec3c8855903ea11dc8d090d109ba28e409e85471f8616744118c71164a20b209ec99f08ee011427e800b0f22151c86290111986208a06dc13d0742125417d813d07420d8c23885671472388c59181f505f60d8c09e83a108e2159c51c8e2321a213cc26e899f0f220cdc2d185a92182002c2a3802f01b6037459781e31742070a2b3c567209b0d74171413d86c61e4417d81f5066e11dc0238045027a15648cd909b0b0e413486a509b85f611dc1b187910ab2011419b800b0a8e43fa09ec2fb08ee0114005836305f607d43c88477008e01148cc855921360fb425484af15b20d5c00a85a9133e0fc48cb80f9234a151c471841d233e270410c813d1745467e8ca919d84da2d2c3605197a32e46728ccc1f506c60bec8cc8477008a2c8a8ccc477233201148cf91a3147216a400a90d1133e13cc00591a581f200bc0b0811b03c6098c109813ea34711dc8d0c045008e466a8cfd199008a011c8cec5a323370d5c84d5199808a011c8cbc35d21373824012909b04c5465646588b5117a3f6443750c189ea12a282ec821098e21ea17dc55906c607d417d905ca1673f7436c505d8f220cdc711800b0a8e43527ebd0c111553e0e73a877e9eb333dc5174aff80e613dc256499ba2a612a22bcc62110510e56036804a85f70fb415c8e090ace098c13282e300ea23340ad82fa86c70e542bc855913361b2c369870b0e1a0d8c55b83610b4240121b1c39513361b2c35486d319ea0fb47ff899b0ab20e543698cf507da1b2c35583630b42439c7ac821c933715642bc839513363e0c57f858b200a162451c858b1ffe11c435785430fb52f165e288a495ff3e0c1ca85590af22bfc2cd90b31472008401184a9095e267c5988507000a293c016864b20b92bfe7c185590af23f5c51c83610042008c282c4a9095e) (ReplayFast.packedGroup 6 0x350c2a7524798be49144c78eef1cea48ca922ceef1cea1b5c2b784052465490e1c78822a48328747db5237804a41ae1e483f69c9721dc91984cf20d632861f386be88eb0a347254175871e16a40ba8475114a1fc465092372482182c79c88550d122f2c3c8883ea48322f445786d90c7a26e462f8a57247a2264560877f247f132c2f686bea47b121c2394a57866e295c06d4515920a10cc26680b30a2948de3f888af114a48dc3058855179620fc36e82a1058238444c2923b80da01d471f9239830e3a1291bc87b117a26e436e86d90c7a317c7778e77246b331422884850f33009c67b879903f60b2a852ce6d098e2b0462d8f150d8539de726877e994311d4457838f114a05d42d48ca1185a4292650c8bd09ba1fc473b90a5090e328273bc87b1dde39d462f8e77131e48ce46c8f5d120939de43d8c5f1cee3d762688d2b0d853bbe1a485ed0a9d39de43d86d70ade30a41a484cf237911d623a88249c5327dc6a386d8985b1c3c7ae4737880234ea23ac1750c6211d439b86d9185a182c3f18d758c6215c45178d91080a0b1c0138773022e11fc06886a4985b1fdc7178b2513d6285c5178e7518591cde31881ff0ae21b645178d910222044c318895f1aea29b423f87369aeb101408980270f320b2c23f86a504a22dd419285bc88eb0e3c23a87ec99433bbc23944758c6232820bac38f0cd211d435d8175114a22bc40687f114b203b411685cf01b635d443d8b8381da08b42a9834114b20f9c6db8b830c7608b439587c70be6005c6dc4b8381da154c1a0856f0ae21b642028b7482eb0e3c23a81750fde202c4518a5901da08b42e785dd01b635d443c860b10161fbc11688a301da3ad45c1883c9aeb11ec36980351c512e0e4298d750c6e2e0c01e8283041d35d636c8f1d1f9505d623a860b02e932865178f8914a330dc67b4753945e10145138e9f142236440d48c29004e2fc473b41758c6211d41c786d909ba05d456284ab0d12036c4024175944e36440d486310db228bc5ad84971aea05d43ee87ff1006257c61b82c516fe1cde3a986a482eb06a42028e9f02ea1f9c3958027142227dc3b9803d1b5a045a0bace9f035210140ba8a5901da48ca23ac73705d211d445a88bd0fee407491c881288eb1cdc174838f0b520e1491a845d19422294457880d0fe22964076822d0b9e17bc2f680db1faa29446db883f246e187491d847511322c0c830c01d17da1e941a544758e36111c243900d1bca400c6f98475017a07948308048a477137427288990e3637ca91bc6d90ade257c18f879f0695328691b845d070a18c491d8fd51c5e27ac50b893507ca05f40478ca118fd48ee31887ed101248e636c8a2f1f1236442028175138948d691a88a5101a1fc443d822d14b203b42f785ed1faa0d0466281f91b2e23d26bac7ed10ee11444c48a271aea28ba91ad235246f1fbc4058fe1114548d631886d909ba48c4411523392be154c2ed87790f160c7c0d183bf0b7948c68fa89349e5712ac2438f2b1637027c8174737871e125c39b4acb9016214c49988a28e6f2c6c41191611596209c412882d1faa39d471786d70bb2289c51789eb142e0c7c1f2817d019224d42da84050e6e054a917c83d0c6220fa900c04508f50e3e4178539071d45ce67b856e9f1729b44254cdf8b6622e444c8baf0ce12fbe8b987fc871f0e3c66f920117de48bc4bd82b30d9e3e2c3899158a45f42e436982ab22f548b641487df177220621c7ccdf2402455485c838f102d47c627b84aa99bf14e466f50cd89ca433266fcbef2402337c305859122fa43647e590e10c6229b48f890d897df2fbc417521f89a2133c4fb4befa402487c29c882d102e42e486e9219104e20a48508af51c7a2fba915d0a1105948a640d92278c4e23a27fbc833107a3fdc420521f8a72487a829c00b00d6414a912c04708f50e363aa87b70719488e13d81f704a5314e0898c52871f1b6c3ef81750ff50e361c6838f07be10d290fc82f0b22487a5f7c27d04fe092c5f78b849fb31fc47ec87e4a443075c5a4521f904a45c68b88826a43b158c06d52039c121d3413451b7921612bc2e283cd236e3464901521b89ba450a885d10b0959486685c86daa42f1afc416521580da12aa88ccd7b0b2214f429d84f509ba002c03a826504da38ac88c9213a41a48448c7520da41a21ba908cff313d9483e1e98e22a41b217c263886291c7418448d43cb8796238a905caab005d3b5e27e8ed6a4130dcc43752078caa1a72798c0731e621bc2900c539240220ba902c2d124070b3c0175201a3b647fe26e9160a3fb42c40174c85811e0f6c64251fb80ea477c10b8032a3f3002c8fbc4ab095201b41e38024a3eb0edc25451f38a620e9c29751f189ca213a8f7c02f23db01cc25551a1859e4682649c28b192547ae36c863106c547a614586c2a3cf178447a47418db218e43a051e5914220548a88cc6a3c728bc41343cb8796002a8f0c3cb005d2c6e5ad8b1aa3bf099413481b902d147766698024a3b7246c49551d993121dfa58dcb1b0db63b8c8ec8d91184622d28eccc231179475e0c982bea3ab01d447051d3887e00ba8e8c9410331473e0178073096147362728874a3972b2c4174cd999b20092844d08f211225fc8c251c990ea10bc42f51c7879e002a8e2c04b05c5470e40689e910a947061228312a37f))))) (q (q (q (ReplayFast.packedGroup 6 0x461494083471095077638d896c826f292426e838f02ea04dc4558fb7107605b42d78669174621dc0ee880914ca348423a84cf1bc504de1c784dd149204dc5d180db02ea45362cf8e2a9dfb20e453288069747008c2558e3b229a40c477e41379492137409b8ba323a3438c7f986a4a26f462c3614ba39c7605d40f48023071e167c07f88f9095612a403883cd1e2e41b4224815923a22e8a09bca4909ba05d409b816d0b5e167c334886f110221144a3927b03ba424440983e903ee039c2f986a5179e1f1a0eece3b25064a3209bca4902ea4a3c0f4816d09ba167c9489295095644dc02e8071005e3c5c0ac813721c61a947f581dd04da09544129245103907760ee80df0aa6117c40e4137856e066409b928aa52b1374949ce3b11f105760ae800aa52338ec0f491830d8609b40ae800b095644dc038802f03ba438c06f86a51fd6299440089471005057607b815d03314a3e26e928f250703fc011894125060774836528f89ba38ec946c8f901fe07a42559137006201c40178f1702b2087409d928b85be070a848c86f1102204c1a39090a51321bc4409287868e2902942c83d12fe214a941c71b017625b2940c83312fe212293fc5fb121549f6455927b90de27944405279813214c293bc2c104d53b967728024a49311149245275853a07a40af80ff033146de67a86ce9c37144448283fb11b1346e58189b91c361b625c4cc230e430b1c73b451597da0d2a0bac1751055071e718800a82eb490c1c785a902ea071c92d85150bee396c06d86d3246a11ec387809b004a0a8c8024515871e16a40ba81c724b619a43908b890b9e17ec344868b1612346c7fd83270a2a22d4405883d11ba46dc4294515871e16a47fd83270b9e49848db8514a4c31ff452c87e0a36f01b414c91b69ff748940238ffa9a37121c29a809708ed2e26412838f0cd216a40ba81c724b61c8406d8b890a2a346c3fb87eb24ea0c9c3f086dd0582498293acac11a8639d44dc877f02da48940124d1b838e1c845c48d1aa4c3496c929cf2724c1346e92b882d1042317c6a189b91a35145628a87f70fd649c43f14515870a494c5ad86d90c7618f428a884f0ffe216c5818d4524e731b43bf451591b21cac3d9882d1a86317c48285150512201c36180ed011a083a929c9b90dba0b04929925f1a86317c939884f24ce20c2939cbcb107249c652386d9099a132c31d863d248e1dfa92fce0924c12e2606d838f247a16a2390c38f0b5205d40e3925b09ba1c845c48fcaa4b717e41e4917388860d5c1fb4b8982ea071c26e8b890bf612ac4668a5708f52e261c785a9038e13743908b8924b53ff66a192471cea49625c4c0db071e16a40ba81c709ba1c8492b8a4922e61b6c92f83271ffa1ff441c8c5f1711497e26e8a75895638ec900847b21da29d2795ce0905824982524c4dd12d738ec52447219be61c6c79541c7904a071c1c781750b521c844b58822970724342fb86d292d717dc06d925f070a19a450e8b8312d61f9a937c54f11e615424b5c7eb0db226e431e8f95098a132491a877f064e05b43f0896b00492e0e2fb80db170549b61f38bc6a4c70fec2b74b839706207292fc5f724d149363888b769f2b144439587b308660d241f1854e970717dc35d85af0cd22e0c93492350ff53d169308f451f2948d667a86d28e430e3c41181c70e421fdc3f392350fce1b6431d863d248e30ba390c72124be071c1c781750b52498c440924d109549ae4dc8b850db9493652b924d0bf249a61e4844307ed493643a86d90c76350c62f86dd24ce20d4160924d10062e265818b88a4cf32945c252638e42071c91ac6d90c7618f491a525d84fe2e12390d25f038e0e3c0ba85a9070a19a492b8721110221d49238d431372236439587b30a293f4e1fd88ea8e430ba439086690db2497430e80230bf20f242218fd30d3a06bc2e6525f82ea0e3c2d484471922071c92b925f0db226e4931861d1102212c6a18c5f0e36499403d877ea4cb2c248ee524d92824934470525f8cd2207492ec2e90b5e1b7492f8c5f24b9498e92b89b9246b48d436e526184ca4936131806d2499497e17492570b5e26e436e8c2f24bb494c5c18812985f350c73b41c782ea30bc0e3525b89ca1faa927c0b51cce14641ef854e985f287480941c7a4860e3c0ba85a9185e1fbc45a81c71f95334e60486db033e06a409641c789ba334c4298233038d334e2238c910e36334c325864d239b00bc68ec0bb0a6132462fc80db2491071e923887909de347491981c7058e0bdc36d81ab1921347643c8349099e46fa617d243071e05d42d483850cd247343f387f7185e1fac27384c71a8639b473a85ef11b21cac48287b31a3930be3f3844709ba295c9248c2f0fc61c6c669924f0c3a05b492286da985f39d46a18e4d185e491e2f79237850e1b028e6d23724863f3492391cca4b3139c46c8905099a0a243614c2f920a49146175237871e16a4921817514ae48dc41652578226495631e8570a4a70b048678e0904c62b74132815f0212233410f508f91020d24847925187d2153a91bd247246d334e223871b249e17ec669524f804a02f48f9524d82be0092925c545001549262fc906aa46f350c73a8c5f22e608dc36d861d131e111c46c890500f62c2472c884b0e36334c91b4e598512396436151738dae30dc8b94d438bda) (q (ReplayFast.packedGroup 6 0x202214c83903ee201a1c8c4e510c5020604090c082bb027c017408189ba12a41e483cd089217dc91a84ab00ba38ec40d80810b5e1aec334861d0dae102431e90ed072210a44a389e502fe1d5446c8bd30f9a0572214c4ab00ba20d440181f7204e3004388884a880f251c4f2817f17a605721c8c839100e00bc81381e32072213a0aec34713ca11bc2f984291cce01641c840818bee151448582a303d20572029c05301020e3c0ba859f232a3f942038867115e28940aa89eb142e023c714440784b60dcc8f143c381123a0a12dcadf10d105562f7855102fa1b02029c82b071e208c12d81750b3e014c52b8e2a80a7014c040825b02ea20944168c910db218742d789b914ae0bb43fd8155102d0ca63fe8bcb0ffd0bb6239847b008e2c240128a7503d24102029c05304b60e3c0ba859f080e4532130c72b193d014e1e1825b01020e3c0ba8c9104c20bb445a88130a1619a436c89b90c7a0dcc117838d0e9e0dac0298dad0e610bb62cf84071922142c22e81270cd2125c36c86dd0c3a0b040d6847306521dbc405885318da08bc4f488dd07d2312c1768afd0d4626223b7c6d90dba06b44dc8d430ff631b4285845d024e19a424b822f05da2062203c0db147233b458442619dd209821e1c1750b3e206a194c1ed0e363c9c18b8527017a4992176c2851ecd098692f8ee5004a0984912920301b5096e2d78081071e05d42cf849704b622cc454886d118e21fc4dc82ed10220d1c4a38eef18da11d407389f70e861eac5e783c30e620db419442ed918e21fc176887f108626e4777902b0dba2f2c160926710b23a5444e42ed918e167c43689b9068e251c777854f02fe1b6436e863d058239dc47d91d510b1096e2d78081071e05d42cf866905da101c3b7825b115621dc82d883a84b716bc20387cb10de220493d88451026251c0bf825a8f9716bc3e589b917be20d4401815583ee09ec6a18a6520561b746318b850ef20234041820d01ce05525efc9b9068e251c6a189e50dba17bc795928f0ff91f2e419885f1002350c815847524d5101e43388a310f222d44058c6d08ea1b6436e81ad144a27dc3e7863f080e0ffc775476f8b3e1dbc2d7859f0cd22f7c437888124f6204c1a3894701de039c84883e90be61f1c3e58bcf25052f7e2cf866917be350c73a89b91f2a30bc43a8803158249ca617c9b91a860d1c4a389e502fe30bc79590a5100d3e567ca885e97bf167c6488e7513721b6436e8bdf0c3a456c40e4f6793d2312c01380891ecd456e1608d43068e251c4f2817f0b9e30bc79587ff03da3c9c38d900304c60c5c21f81631d9d3cae23a80e713ee2f3c352820508d52f7e42f88011a8631b423a877e85db16bc040838f02ea167c33482ed17be22d4455886f110249ec42289b9128e05fc36e82c1219e318c74a878f113e2f342f94bdf85da02041c781750b3e3cac5ef886710f220f481586d90dba0b040d6915b1d2a42a444b84230d853cae0ff859f10ca21dc41d86dd17960b048638e95112a2f348524e95992246fa5efc2ed03fe020479589b917be350c73a86dd1d2a21d441a9249a056499a74ac6dd1a8627942f78c2f214a4a3c41c4bdf9e560bb4040817519223a54012807b13721b6436e863d058246fc9248bdf106949266a189e50bde2e149244e9582da26e436c86dd0c7a0b0474a92491796212c6a1928f970a328e2688ca2a49320d461788309d2b07a474a4f2b85da07fc04081750b3e20cc7958c9117961b7442482c1237f07b411c871b12820c4a648c44519213cae42f920d10c625fc77790a49d2b08e4153871b06250bb61c781750b3e0bb44378881115649ec45a894702fe16bc040866913721b64795863d113e2f3474a42ed82ea02041c7859f05da4a3c4338879068e1b74160925f0bf2036c92490a9237d0bb60ff88770dba0b0492f83d70bf2036c924889505da4292947c08102ea4a3c948881c9e57295c36e92491e554a464dc81ff128e037c6a18a5713ca39d436e85ef058230bc92f90a52492213c743c2951d0d4a3e0ba80810b3e217c3348a571cea26e436e82c124be49247cad20d1f2a218a93ac06302a911561a384549dd317ec93a415d82be38c40ae4081871e05d42cf80811fca02040ba859f024e125c77488b5117a21bc80e928d944e28bc6c881a9080a257c1b6874f0f161dc450180cf022d3ba60408ee902e94a2e0368048a30b0a74886502b8bde325a774c59f104e137491886310c6e3ba44334a4983f6094a09bc5d90d7a21a443d83471221020626e81750b3e0e3c09b85cf0d121a2c5848081230a22ac43b8b112055020609b85f9161217ec34586890b9e292426e838f02ea167c0938081230b12ac2548d1581260d9e51c847a810301ec26e83671622020493d86bf1a424572040c081230a1b0435f827d241a34544f288749a2b139c26384cb1f0621e209bc4dd026e151468a84aaa0b7416c4044d1589520f240128c3180d623e212dc1f701ce42443528bcf07d21f1c2f94081910221bc45a894724f605fc1a388450b5e19a424b928b113e139c0408b6317c22f1a040c6a31a2a032406585710dae18f412d82530e8a0204618528b910221bc4a3817f0b5e19a49249289004a0fa403d8bc6a5072f843a35185906620d48ae89e50d8617b44198835107220f41a38ffd08de022c78a4ba392fe) (ReplayFast.packedGroup 6 0x2fbc010802307923ff4282c29b0a092fbe1c780530b461694093871d1d2a036c7f68bef1ffa302a5f7cbef18171c943654befa47a1b4c136890d1816189c4d58bef1f163fac6158e769f1707dc7c54c0b9816203a7c5cd311f1542ce00590a582be38c2848c1b701b2049250fce0f147e0edc50f505b8326063c09f4c0b90ae09b47fe890d10820b140fb917704aa137460549a18c4e19c4210862714ae2682820c8530452202a81cc2ab20713a5638e8e9505560e3c02985a5207308e436985cf0aa2037c1558218a03701048e390e68e9b01b43a68ee49d2b1c741c780530b4a049c74a87251bea35d436782a121c243343cd4e95871e014c2d18e950e3a0e3c029901b217240e4150917aa07342e436985cf1592154406f917b1c7e001403a8cd0a0370e3c02985a30e3a406c01092350b9e3d167a28a9521b6137471d82b3043e010447c4f458042007c7a28ee5121606e48d35027878a0f1c1c1501b91ce036c3698df519ea1b247fec44120d535d685c88b110ae22e46ba86d89ff335d456f4f95846a217238ec71d105d3e4636086bf02fa023c1f2879918953d9e3608e4d0d4a0a1c3a180cd19db1d9c07847998d821afc0be84d1051e33b44fb471d80a60e3c3cc8f670f32014c7ca871d105a2edc2f1889710163f2c36c89870d7e2c0c636862f1c97132c3bf471d871e014c2d28e4b04721e647ca882d176e178c44b8f910dba261c35f86c10582132c13692490e3a20f456c82649f2b230c458889b1f92350c560815518563e0a7c8c8b5112e178c2738a630a1a132c26686790ce21b040d081790efd3de65db889a8f33490c412879910591efe00e87bf09ad39de36d86a50352034470b479980a60e3c2d18e951c96014c73b82e91cea1b744dc8bb71fe212143cc86a49cef014c7758d431cea39dc36d8155248939de31d81552465392e029838f1c9639dc7b3c8a71146189c7db86d89e93132c35f4e779cee22c445a8853112e3f2c2f192470d7e1b644c384cb099a18bc3bf4e779cee2edc42b889b1ffa49c273bcfcd2285392e029871f071e168c7258f4909ba3d9c73b8e9514d6229a7b3c48708ee11cc023839f19653d2686b923c9c97014c90d8053071e3d247258e779162228c45a880b11be214a725c053071e392c7a480531dd630ac2288e771186216c4098627135e313436d86d906ea27fc163895e9cef2edc6a18e7502aa39dc42b4f498a16014c1c785a3070a3d2445888a3116a21e44298a63099e178c43c84511312491c64a86710c5e48ca7a4c053071e392c7a480531dd63d9c5db8d431cea210442b902b14da18ec9194f679186216c8bc88449e93014c1c78f491c97229c45588510c4e21dc22889891c921b6c1638e4a9e930e3c02985a50b463d241368e09053e110488583b70792404485c90250b6622f27a4c91b1e92404490c85510582037c132806d1c7d3d2648d8e3b001603e40b28e3f1f22087a795c4410a553bae43e8bb7110111564a380ef08a93b9e5e0834a9d8f039c93a4c418d3a31042e64e9594ae48f2576cd9715d938a652380b50996133428b89050f6a10cc1ff92629b77039c5104d2982fa13441474ced8682117c64cc6a503f623f2631c6cf0d121b4a617c7910d1237da029c053105d30060fd8bdf81962f8a5e6c63501963afa5cec68b24f226625c1d20504c929d60dc8264943b3b9c2554a1581b60fda20fc3c5083e0fda33dc1e50c9a3b2220fc67b083d25ae0ab826290db1b3c72d86cb13322a6c04a8f7890873b1c8f947cb9e4e0b3c18b446388c61a9212fc005009505d611c80ff027d014e029882a81031ddc0d14053871e020402981750b3e097c7f284dd0f96182c86c47cb89ba1aec2cf81270cd2210c3058df71e3a1a2406d87910da611ec136890d006a0f5c3e5886d115e202c4298e9f0dba1b641638637203521b656f8855101a08a46d68d9d0dba1b644dc82c72166236464c854e9087209426e91ea8f97096c433425f80a6020412f87cb0c162b143878fcb21b111560fb80e708aa285435247cb82ea049c3e58843092e18c49468ade9087020412f80530c162b1438790e08f9702040ba859f00a621a456f83910e1e2b1212fc05302ea246c25584a9158a01cc34486810d261b4c151890d04be09748fb83c500163fe4017446f888a36ea0c4c1a314050206040805302ea0e3c23781890f9620ec3058bcb10a11f2e5c184078792388c47d4189831225ac43641898bee036c0c4860b0da61b2c23d8691013641ac01282a3167906262cf896b0bee036c50e88430bee062441a8bcb249a212a0c4c5f7246a1b6430e85af2046101c1e68f490b9a062436944078db218f430e89b90dba1aec334844911b21e3c3e5840722de07b481c496b8bee036c36e82c11e8a210e1e483f70d221b2a237c08100a605d42cf838f08de2ce4421896b10db20f45e58b9c9087167c2378a1d12d638ec2fb85af095612a41e483cd246a43b440e84490dba1b6431e861d13721aec334884318c61e3c3e5840710351f2e431880708520d1c3e54843906600bc4f2894703c605fc81c8839106a20c45e68ddf0efd1f2e3528d290aa502061c7805302ea0204920476f80ba409a388c26f04520bca040c4dd010211be2fb80db095612a43698e3b08f60f2446690ed054640c2040c081143a3f2a040ca1d0b3e))) (q (ReplayFast.packedGroup 6 0x9260ac2d709fe1bc2567c053159e2fe63248705166b3b5c3828f471d4a1bb2567cacf0a8a151c8294acf959e036c0298b35004a0f2483586911df52cd60298a010536192459a88e50b3e03fc0f48bf91af613fc017815903860664087826d226e42fa5fcc2c117f200bc858826d182a21d453b884a982b41dc7dd882c966b16a400980530c9205b4500829b159e036c2a28c1505822d3459a881c982b014c6bd86ed167e1a4473d4bf989fe3b7a5b0c4ff09552cd64168fbb211241fc59a88191dde0d042a6897f010a36c43f04b3588a24a1483f881912ae3bbc4bf80850efe36dc3f04acf80a619245678021003e01b492f8ee51ab20b6c83a816511c6471a567c053143e3ba414e90a50096428a50fc0db0c9200941e4906b20ea1a443764a018dee37d2488d28110dd232676b802e8e3b0f2477d43a5909e25fc41c438f98be255c644429b80a6192427a87030dd509de3458b09162247cc04884aa80a7014c1d288c5071e22b445b85a5024e287c1748277117e28044418b3505362b24397833708f6319c0248d05095e001c6e9429b874a2cd440a871d071e014c2d28127116e244450f82e904ee280444188c901b61b4c14d847b04da00d4117900a9403231445f861f115a174451d8753206619cc47f834102ee074c06488fd0f0109de50f82e9074a2444450838f115a22dc02988c50e3a16940938b35102a09dc2e788e700f61544077875316a62b3c33847538c5615c40ce867284ef287c488871d00a6036c3a983a5166a20544888053118a0e3c45688c90e3a220c01d822f0536211c80581f7140209dc93785e513ee36b41058bcf0a9a11aa59aca1f074a0e3c456871d00a640e42d24a1f874a2444450838f115a22dc02988c511921c742d183850b4a049c42e8725143e22fc2e8861f166a205439785510ce2039c077842d084e19cc53081c9063e1cb47734b35918a22fc30f88ad0ba207fc5f78883147640cc33988ff0682073c0648ec0943f21744568df5102a44f452b86cb0b9e239c47885510a9e01ec423826f201600d4479847b110524461c783a5115a22dc02988c511921c742d189110e2626cc40a822f14ae48f4441803b1b5a287c45f85d10c3e298447f8ebb0ce5287e50f85cf11ce01ec9374911871e0e9402985a3122222fc46288ad166a48f419b872e966b125c44188ad118a22fc2e888b722a240cc1a4834114761a9459a80cd12ae2d841df4911874a0e3c456805311921c742d189110b9e239c03d8bf9102a295c91e926f11052fe638e838f00a6168c1d288c91222239c2e78f451159244642e80db247a3ff44419235102a44f4488803b108e09bc8054bef8d9e1b2c1508cf507ea0fbc5bbd0e708f50e961c783a51045287e38980db1ffa2dda488c0db1ffa3c92487c6a317b90e961d2882a91e3243c367475388f60a6c7f683c921cd14162288b6e874b014c24b85050b9e0e944588753217222bc2a786710ce6383c51f83df133a295469d878b1b8d1d4e74a83a500a60e3c2d1871d0a0a1d4c4788fcb0db123c638e83a500a614141c785a31d2a22c43a985cf11ce01ec317880b112e39cc2a8854f01de3f2c5a98bf90efd1d4e473807b1016173c9378879090e330a1d2c38f00a616942d183851d2a14142e78127092e0e9485c8a1f0ea6353c488845d11e12e3623b89a108e523c65f788f10032153c4d7822f016200dc18f805b0696004439e87a4922342e45f788f10ce22444264850d15be21ea3a9c053071e168c38e8e950b4a0e1428283a52172287c2e781270a161d4c478cb8d003215442a78671135e039c1fd8431063e23c23a9cd750ea61c4c2438477247a2c4c75749a198ce3e021d2c38f00a616942d183850e3a3a5428285cf024e239c03d83a513422fbe3138b8d0aa219cc33889ab01de06745a949a197de014c1c785a30b4a049c38e8e950a0a173c473807b074a15440738a570a9e268423d8c6701363f242558d05095e2fb461585070b8a34644208c33200d26862e7855111ce01ec4d04bef80a60e3c2d185a5024e1c7474a85050b9e239c03d83a5070a142c5f78b8d8c4e15442a78671135e03bc1ef8b8c97df295c2a8854f247a2686479887c874b203c60f83a5100e15443398bc9135605dc3ea8ce0874b0e142858bef1006121c91e83a513412fbe2a8854f0ce619c44d7834902ee2e361fd8cc89223049c4888753171a2072488d0b9101e201c40688030a9e28447078673135e43744c38d3b14aa1e2c4af45059d2a1c741c780530b4a049c2d1849701b6141485c89111162202c45785d10e5e19c42a886d907be0ff40738e0f1a760c845b04911a1722fbc50f8d4f122211ec63384ab09ba1e6a488c911217230542e88e0f0ce20edc21083f71fd930564d5889910f608bc5c6803b1b5a42e43cd9219130e14340d4912f182924463928cd51221353e85c8fc90db12fbe85c923d143e1b4c13689110e261b2a488c753135e26ac1178d7317de24441a0879b1a9e48623a9d0b91aea21f41748752943f203c50f880c971b2e344d74753917208bc3a986d897df212c7fc887a971b27c423f879a8a0b036c74a871d071e014c2d18bef101639dc5c6802100460f242824b8d9fda2e3273bcffd247a21e42288f2518172dbc41e4b8d912e214c3928b8d0da2243441e4bef81b61c741c780530b46) (q (ReplayFast.packedGroup 6 0x20d47f58a010fc2377c50889570bba3e243bf4c498ff607dc6248cc510ed31260fb8cc50fce1f5c425434580a601dc0c1886d0216125c61a84dd06c646d466a8d09068a15662ac88a2868b46d46848c490689342642f85051001312635d8a310b9e26642a789e500f60f9440184d91d3e312266aca311e6e318a1a2d1b5068a217c4248801148234244fe434586d628c42e789990aa2153c4f2807b068a200c74f9036986b01dc5628182986721e4474885e930700ac016865505ba1bc2346d1e107a5060e03b805303061a34421c4f523e612ac04888428d1b014c03b81830d1a13d4375868309263f6a346c053030613d403b84ab1be612a451c847b2062029404f91490de1060e085868d030620b2396c1f7045209bc3528d731aed060e619859f070a060c26e810b0cd242f44c18a570e5a11ec1db90e6986738ac06d8a570b9e2e8e4288e411075060e02980770216208c25483b70956295c23d9031014a1bc430e8935104d01de08580530dee1c0c03b84dd174604ec45a88ab10b6211444f88bd110211448478ddf08aa1a94242859f03f60dd43fb873103061d0a5d1c0530dee20b4029807709ba042c34480db0e0619a485e8e2b08f60e142cf90e7076e1cb44c1c8a310a220ec44a88a51c821784714472d93061cb42ec8b251c5e285c49a8e410b760f940be827f10a6053c319877e8e5b22bc42a88990e5a1fc24c1c83d106220e43f0872d98be38a203bc10b00a61bdc38180770d1b04ec45a88ab10b6211444f88bd11021144352895703f611542cf87f71f12060c3964455916a2204228895711562844437927d06e623a41a385dd0ae606ac5f0877e827742f48ae8fb120ba1764720884b1d86213a03bc13b00a61a2406d92250956480403b80a51af50a6e123882d104e3994411413b80a61bdc34480db0e06042c09d829b1156216c4228813113e22f444087d7142211543fb859f10dd0a6e85e915d1f6223542ec880d1132309443d413b8276216c422881304ef09bc11481f7191904ee5a5897c8217014c324829b02161a2434685f7161204ec13b471d817a14c209dc053182a173c38e84fd005e0b5409d85c584da407a09dc313062e4704048813b095e17140e1490b9b9240fc23d471d982a1bc416a906884ef014c0858277161201b46ac85fb121509de085868900a61c744c184f504ed260e38e810b0bee0a6c66a471d82162c2403d85f70b9e0a6c38e84dd1306167c541ca0111aa20b2500d2611075260e4be88ab10b6211443788131f7e15442a7822903ee3c4c22c80e7068a23d24bed16711ab420c360471d8956019c1d3d00105d9042e0858a0100a619240858705182a1c7406d898311ca0bb427a88d5005e41141d3847291ab014c38286490b522a0c0f6869c85db2354255410b8e3a25f443682ed00a60a6c38e897d174613fc27a84fd1306192461a859f005e151c08582b70a8a002c6a78bf91865353e15b864921621bb261ac5a908921a740f1802e9747014c59a897d8e3a036c14d80530c921bdc381869105da0adc61a85a912fa13f427f86e70a8e1514835802f00162e8c012804308f12e8e3498ba302b2466261ac0530dee0a6c17682b70e061c742cf897d09fa13fc2a3810b0a8a00bc92d800b174600945fcc06b008643a25d1c159186925f638e82ed01b638ec25590ed11ab40c423d471d80a619244be859f05da1c7438281ed0d3a260c46a8a83966a13f422449838042008c61948d58c921c1427a89831da61bc238ec0530c922354176897d0b3e2a0c59a84fd09fe00bc0f1869d188211240ac871c966b19243754a8380a6192446a84f50dd52356176897d0b3e0a6c02986f70e06346446a8d7b09ba0dac50f918322ba3ec484186c10bde3eec401884b10ea08a44a48729193d287e45a8a4d110123562a380530dce0a6c4be859f05da1bdc38186931c761a4406d906b1a320adc59a800b037212ac46a806b004a066406f8a1f22ba2a0c455894711012a0e4a487fa943f208c4168ba3102d0bb602982ed1506287c036826b02c6242e48a890a95070b6416d85470a8a389250ec075150638c24bec05317f225f2500ce8100a525f60298a31053628044be85a901b6014c934802519aa13d4381844714393356416918b230620b24bec29b1402014c3248a1f00da25f427e8cd500a625f427f84fd0dce09ac0b1802e99ab2484376497d80a635ec4be89209403014c5188053140219242a3810b056e335476b86eb0dda13fc8fe4cd580a6280415b8547021630d40ac8915166b41bc6bd4a0180a60bb6324815f0b9a0f344908a7f1af50a6e029829b05da2c2402392251ff611dc51c84a909ea1252176c29b01b62804912859f01b6014c17680230792287c5bb42ed8c92009477482ed1c55280614d85a924b62804567cffb0049280614d85a901b6496c500847b2402439c1e788f89403382485288fa8537014c56786890536192459a43659dae3a9214dc05314020a6c3248acf0d1217e458485cf06ca167c66a927d0d8209b42a3901b0dd613fc061809d00d6492a68cc86f241a4a0266ac06d24be356416d88c886cb014c14d8acf0bf217ec584868b0b5233546a7800906ca004c2488d189a9f042400984911a9e0f3c87384af012a46c26a7c3651a330eb4472838299ab17e42fd8ee51d0a091c7034c338e3a) (ReplayFast.packedGroup 6 0x2bb448c861d1622230c45a88ab117a3e6447f89370ea6423c7078d3b019e045c3ba87b0962301dc5008b1100a61c1c5e6491980a601dc2d18b1108761c1c5009011176a230c45a88ab117a187c7078a61076e24625e6d011176b12a41db8b390d82214c13a883c96731b0455885b30c3e2c964208e4110ad2c46576807714024044416918b0d7d2bb603b8a010c22036c52bc02b05d92806472805293931bdc43641a78cae0b54378407780ee014c0d389c909fa13fc500920b00a52806029890b243a1b9c88c49c980ee476c0d3c07700a6242c02981a709ea01dc2c884ff09fa137490e8a011392419c52b8ea5005e484c0f286c30d7e09b42e78317208a112401080c09403014c0d384f500ee164426e8705105a280452bcd192422287e43c90a92509280603b8053243a16440d389c989ea38aa4b5cc8d0ff5069e03b8053034e242e3018a30834f014c0d38d7a8d1b12ac0ae85308d032014255438f813e40c20d3c82d00a601dc3408539071e16440d3890b05ae0b5458884a9088a10fc346490b8a1614e42c886d5092e206c25580a505ba066c412882711d2484431987c486cb25fc40b41a7871e014c3408077034e0b5c1b24843878a00920d3c5911a32462c94281a711d11a4e72c877e8d0320b41c7805300ee1c0c38285910a7234648c592850d861afc0c08ab10bbe1a0447446898ab643bc25546818c6a18cc40e8d2b0efd0e3e03b921d03eb12ac23d80a5206104de7cd88fa821717dc51840779056208c03b860b00a601dc09b810b104e1c1441684f509520edc49a81a78c3a1baa09bc0770c1601dc029813705a6042c24b88270d2220b209bc0770c1604dc08581f510f622f444c8d0922d620fc77784510d7e0d0465286a50bde07ec47a41379046069c02980770e0a0e3c27a84ab1be612a451c813705370b4c798413780a61c14436829b116a21bc09b88e8871f01dc0298681034e1c14436882d00a60b4c3828a1704da0e3c918861d0de11a0602980770e0a21b4416805300ee1c1452b81a7142e0a6c136838f89fa13fc01780530e0a0b540f2890b1ec10a6e91881378c3a020660a82ec80ef208c029838f010201dc42185a880ef069c1c7850b00ee04dc617829b03fe092424b81270b3e312434488810d0221ba344ca170bb238bc592855987ca05f4047828f1896117c7b3438f834e0a6c02980771e42208c0facd751059069e0858826826f014c03b810b053604dc26e84f5034e167c1c78f2103e90e3e5ad88a5115e203442a889910f61fc40768ddf08a2154c6db895716c60d045da41a780a60a6c09b84f509ba01dc0858f21030504de0298081026e210c03b81370b3e0e3c14d80530216069c0fac55903ea22aa1c7cf2100a507d65ad8559234a22d444088130fee423c1a084511b5e255c01e8db8834f3c840fa41378536014c03b810b092e069c28581371e42208c1c7886f109224cc400438f98920e3c4408681a4fa423c1a384510bba11565f087be871f28945928a171c5e0d1c047834582fa312a09bc8a5115e203443d8869128e0d1c228837301de46f45f089e5139204dc3df41a780a601dc790829b0216209c22a829b00ee069c1a2429b80a6020403b829b09fe13f4905429b810221b40858827105a01dc41181a793d62c941f281a6810301dc085866900a6125c37b87030536137437380810d021a241c2859f071e1a4c45a88ab10b6220444f908f0fee377c2288f8912ae2dac3bf46938d22228c3f6887710a222547eb8fb11f12114472685110d861afc4ab83df03021dfa348c9eb164a285c2ec8e2f07ca09b4047817d04c627dc0a587ab0b6a34f42dd438f914a22bc45e8855113221ec3f88d091dde11441c78a328d130d8c6a78b388d03014c37384ff09fa1a2406d86910e06431419a802f1c560fdc5678e0912d50206029829b09ba1bdc381810b0cd202040c183850b3e2d6c0fa8559116a22ac42d8881113e204c84787f7234a11446d78e9f12ae11946444559979a0d167d8834483eb22f440688551a1227a20c1c363140248342ac8a1f207617641a38fa110050206029829b0dce13fc27e84dd0dee1a2434986810d221c0c03b810b08ba02041c2859f104607d40c1882d1faa285c1f2808f142e38bc0be90611fa907d65ad88a5117a203442a87f11faa317c46e80ed17da17b45764081904e208c41680db049202041db83f7095e46ac2d48a1704da07d40174acb800e0f4a14dc053021630d414d8aca9aeb462c4f541a793d6285c717817d011e1764124923109520edc2dd80cb034e3afa14dc59f0dee0a6a565c053021601dc37b8c350b3e2b2a5e6c5d91c5e3e848578ec3100d2b2e41382491046060c41684a9076e3f545658a170bb238bc91883e5011e16ec0be8bcc8307060c1a24c3580a61bdc34480db0e06042c7158c351046353e624918b08a9342682e88bc8103060c684880b1002204c3ff8807144a285c2ec84cd06e60a1c2dd89f7010215ca684c183105a3a7c5658b25142e176449a8e2f07ca0a342dd863501ce3afa66ac0b51d0531264f59288986b229443d8869068e45aa500c3451402470c45e4a0193d62204437927d102617747c24345a15a22aa0c1c9eb105901de029807703060d1427a8ac4868b014c03b818302160d142cf8c3509ba21b466a8c49107620f441f88311072)))) (q (q (ReplayFast.packedGroup 6 0xe3c12d80f71fae168441485e30ff629643ef4fd7905a208c7fe80f71ff63f5c12d88170bc6235438086ef05ae0e9a7fec38f10513f5e1c78fd7071e3cc44114ffb84b647427fcc5e311a93fb6461862711953f6e453862711593f5e461886f244e232a597c82d176e208a12dc25b165e48747c5c53d240214ec005425b965e03dc7c585a104b643447eac47303ea1aa4377425b81ee3e2c2d08b2f071e3f5430880db1e8a3f5c85c88e904b53f5e46288711f3223a27eac0f70b4243447e4c5451f7b480447c4fbb8dde1bac17e8ea69f6b08ec5424f8b965e03dc1c785a709163e2c3088fad81b611ca7ccd0b90c3e22fa7c5c38f0b4e3e2c06d8357069e186c0cb81951f23296c47c4f8b871e03dc2d38f47891611ca7a2c48908e5337e43d8cdf10bd3cbe30f85d31e5e1f9452288489e5f174c55a8f2e99bf2ad443a4b2f99be03dc5978595071e3d1440d43eb88160fac2254f45a24620a266fc539165d063e1a38870831b06340c7821e965f20b466f838f1e8a3d1c59788229e8f03dc69286ff0dd6387e1858ea6965f3d141c780f71c3e16845978bb71f692cbe4418871068e2cba70fc38f1e8a337c07b85a71e8e440c70f4f47891a345a7a2c82319be03dc7a385a11e8a1bfc7c2c6eb1ecf18748604f6190522edc4418a7d10e13d1e66f838f01ee169c2468f451a4a1bfc68b86eb0cba0b7405091f29e8b0e3c798d103105d337e66f882c9d83279440d4cdf9046337c7604f2f8fd6213c4948a449df721f4516889a9d8320744108ebf9d86209a66fc81710460e3c66f80f7105e2b3c752c7010dde1bac16a82d71211337e1c79104927f3ef4453438f904a03dc66f89c7105e03dc752838f127e205c40c8b7d104124fe40b80f70e2e337c752838f138e16742c78327047612ac1d384a915b202941e4893f06293a9607b8ea51d77163c4114ea581ee16742cd881b103a36666cc87de9d2b086406f89469d0b20d44198e8110710e4605a805a84b70e4412d4e8189ca293273dc3471fa9337e66f80f70b3639ec412438f895612248d4838f08ed39ee8b8882e9cf33b8c40a4e2990d218c44384d3d90f618c44414cdf81ee1bf4375861d0b36305686088249773156c60a476b83f633da344ce3b19bd16ae3b580f081ef03dc4154251948a1ffa07bc0f700a601dc2d58d3d210a48745dc861d0ab60bb47148e7909520edc40b8689103a209c2de8251198939e603b85ab1772156c69e921d05da474273bc41707a52ee607b805300ee34f47148bb9210a1bcc1608ee10d131a24136922c977312ac90e88050956017484286f305822ee2739c02107a52ee62ab86d304da39cc6bb825503ee1f745dc87fe9ce721043f08bb9106138a603b85ab22aa34f26e9d0e30d4935ee6b8872c9aef3fc45b7880e9a7b01dc2d584a9076e209c41488251a7a208a6bacac90da5353e40488f71cf2203a69ec61f1c1d34de0c98095004916ae29c85aa986b02542554c2f8df22b125e6c81d167327c43fd4b118df62da252bc3e524a116ae07b8a570b56474252bc4a90792170491a45ab89560e9c71d90ec81ef20b403b80f7179a187441484a9076e209c2e985b28b33205c41488270ba6280207bc05301ee166438386ea8b3301dc5e6882909520edc41288270ba62ce22adc02b0052198a17ec02b05f912463838dee81ef2f3403b80f7162220b207bca5700ee2f3469e80770ab616ac52b80f7243a00ac208841b1a6e12422adcbcd01ee01dc2cc855b1f5a30d48c086c30d7e09b461788270472174c88a455b94ae01dc5e6855b1a7b198c01480f71a6f4874176455b81ee16645e68a5700ee105c69b8fad186a46042ad892b096200c481490509a6f295c20b802b01ee166490e84b1206211e2248c4911e5d337e0058c4980e212aa52bc82d00ee2f3452b8b11a3162c4261ad09b241a463c58f8d08985f156c4138c2f0432279c88a4c2fa136463c68484a90ba6187c1db8cde979b14e407b4a5780a601dc07b921d14ae1c9c5dac1f50de1295e52b80531da61bca52bc0f7243a295a588d0a10d7d1e660e0909681ef014c07b86ef0dd60704804830b882e12a207bc82d00a60c2c38380f700ee1e642d24aed907609d442849198bc639023ccc50b024e208c24b83a9123220a42f1898b0a9e390469083e50f32212a48cc3a9108220c446f8918959f20a42f18a019c82206248cc84115e6262c36085590a9d1dd683f83a98d7e1b0c57985e304ea215a185c82d00ee168c07b830b0c3a1c9c1748497075224643ba909b1f6232742f1898b0d8234842a787530ce23e440478b528eeb0e143ba86c29233457457986be8eeb09fc13e86bf0b92229c7eb85e90e861e841a6831f0add17262f188288a5b08e483e430b80ee1dd418543a99162228c8c78a62873f022c147430b8616014a07bc0770b4603dc30880db247a01dc07b8775073e198c01483a6873f01dc3938053074e0b5c379430b92321bca07bc0770b4603dc24384ab074e027c296839f247903de416805300ee16942d187750e4e246407b88b1114620f42f186c11a4212ac254826d10160f2411c8acf15b2079c18840f78de6187432e802f1c7612ac69b807100ce0f242df85c90016009406d80f703ce066418583a9021e15c21d4d05b075211ca48cced30e4d1dd603b85a5024e125c1fc8a012022) (q (ReplayFast.packedGroup 6 0x3e7c2e78698a1071bf4841882d210e192437682dd036606e462085cf1d81421e4138f051035420e37e859b2106192437682dd03661a642e7882d1f3f39047cf86bea10720b42a5813aa0ff383c50883bea0fb1c2c5d24c3b98761fca83bc23f0b421ae283ac06b013941be137895aa0d7438c6625061891a111c6d380131c312bc611f8af11b4d40de0f19036955f1a7c55786989d530b54754505b805e415616a90538dfa195c376503f949a206a81dd039102d273e40d89cf104540e6282881ca06f167434c502f807a1324234502996c633ec4828bd3204300f42344cfb8bce33ea701cc9d1c0539762e88e5c86131c2c1844f998cd23e62241c71309051ce61138738931b10244c64ec9a04211ca578c71b15e11d363a680248613122418445258a4a3b2275ec7171d7912060ff84808cf7149433d501f804646ea248c4fb092105d60f381749f3315b47cc4f9b9f36246a80bc1f7202d31a61168c68834f1c140d3473789ea30ba1ecc3d90e6d373e20c837e9a770f6469d432d865a373a80dc90513ee236480388fc9af708a4137887910f6298447f83771af5401e31581150ae13f5e3158d710ae1366631488d88b7f0b1c31e86e084b7205c2df8d9904b63f5c385870d2396401c417500b87de18527edc513016a20627ebcac504b53eee3848b9e88931a8458684489b33096c3848ac499ff33fc40b45bf8b7e096a67fc8190ff62e2c410425b81ee096c8e88cff0e3225ca67fcd9919fe1e626ccc0f704b6474411d8ce5105d33fe12d8cff23a1339638086b28f33208488989fa84b720b440b881904b63cc47eb8d990f3220bc412917910512c9e85c8a6c8f33366407b87150f32205c40c801519ca2c9c4174ce5820608f429e8149028a078c0924b27964e0b1413a82f31c821b6c0e285cf19c9366669286ff0dd607047dd8d9905b93f5e40c8fdb1fae3cc47dd825aa01314c481784ac9f771bfc29c8fba9faf3cc47eb88191fb7205c4178a1f0ff53f5e692892f0cae3e1676f82dc9e633cc44164f7984de07dc4ad4a8d891e2a327b0c829156b20844138ab510353cc640b8f2b903a3bae41084c71da325fc40c441b87660ed4195841b05fa1bca75acedf0de53a1604e80a10185366637e8edf0ddd096e12d882c8f33123475a425b904620946cc879904b63a1437f8f609d0b36643cc8829176e3e144174d99904a096c24687991b321bfc7984d9981ee1ac23ccc8251046096c3cc8e85103a366475ac715088e14aa742c25b0f3220742468d99998a438c11e8d9910352bc60f681470292034c786810d063606545784b2183da051c0a480d3024a06fc0de869f0a4e0c6250fc2c5143d1e6612d80f707510af615e84aa87531c54359425b905a0ea43cc825b044608ec11f918b1641096e12d83a90e0203dc35943a9905a208c4108799103a131c1d44d37898e460a3ccc25b0dfa24bc3778ed70f3220b412d89c70275096e12d8d371d03227c44a88971ef2228269bc825105a096c41791031fb627ea5cdceeb10ed287e1138c2284b7096c410438f943e22d215ec04b0436087415d8d3684b730cc67f82bd047e208412d882d098e0e3a15ec2bd1041273e1a388e91736153c30e8ed0857b03dc38b8cff095612a415e8ad91d0220b215ec717071e07b456c89cf06360c6404a80a5057a26940c981409d03131c441825b03da0c6416089a899ff03dc4aa404b8062024c0254c3399fe20ba504c82f1d02206a1c7c25b064e3fac4f887fc84b70c9c41a40f781ee096c1c78a9f0d5211dc25584730126036c4738eae8b7f1bd4562438f84b60e3c617825b01ee0e3c54786f50dde0704504859d0b7e03dc504838f0b42096c37a823f1739282612d80f7071e2a3c37a86ef0382282461985bf9f760b7405286f5151e1b2c2df84ac9c3f1abc1d64c3590121744406425184a21f72619ca09071e096c07b86f50dde2a3c5b48e1e9413282412d80f7071e1bd42cd860b04822e7624786b49413096c07b838f0dea3f546fa8ffb1f750e3e07b825b071e282438586cf0d9630d44bd4a0984b603dc1c789d70b1e14e450449dd8d9e277467a438f81ee096c795838f0e161b3c3658b9d032e30cc55b82b50c2a025404c84ad0a620f348f9844a98671b3c156892709510e3e795825b01ee0e3c2d0859d104a438c7428c3320153a16662887c871f3cac12d80f71d0a166c75a901b203e0e3c6e88fd69d6b40244584e859e56096c2d38e850c163ad441e4c338cd21c345b48fa91f3230cc47485051065407e193883ca03719a441d880918b222b21c7c38f102a1fe45f588be871f19a41c7832722ca2fac3f050099e5603dc742859b1aef35dc4204e8584b603dc2d387091d0a332c5ce86ca9d0b3cac62383271d093cae12d80f720123cac2d088251ff6402a795cf2b1049402607b900904b5402e4178627159a23a44194acd8c4e2b32804cfd510513cae07b825b1faa169c4148ffb1fae1c2c24686cf1e5633d27fdc70d13653f5e40b8821103220bc31384e50dbd3f563848f389e6f3cdc367425b904a03dc7eb825b243a3f547fd500183ea1bba7fec4c712fd0e3e19387fc84b703dc7eb8597243a096c1c78f4520090e3e07b8fd70b2e096c1c7905504b603dc7eb8597071e438c80088171ffa421a800c7fd228e20527fec27b18b2424a7ebc82d1046) (ReplayFast.packedGroup 6 0x17644134aad8dfa2ab24a7c3bf07b2253a53fc81d1052238c35382a9034629fc7838821105a2e7484c4fcf914621443f6909d11493bee77d88c2945b225451688aa9e0f0a8437a86ce94ff238c2648fcf105e132453f81a30d4e0aa4150882111c600143c88ac91c7e035470882c11e0d29fe47184c914fe3f3e8088e81173639b44164b9d898e20b253fc8e309921a9c15481a30542293c53f8b9c9e0f13947834a7f91c61a9c1548a7f03452e765ce806d1c7e04240ca87909e0f42e43704b9da3be09a4011801f2472471253fc2a1047a3f3c10d80ff2201238e35382a9173a151c4718d590dfa3c1c4e348e383461a9c154924b143a408c35382a90346492c4718a1d015229fc7114a1d80ea287466f84b0973b1a9c15490c1173941ee864802e973b132435382a9034615142a3874d1d021c8c0058b9b00ea2e744168dfd098e41ec8418a1d04ca408c58582e4a10701d4881507b843a00d45194dfda47204240c98e30973b08f48418b9c8e9b0a84859874c97372e6c43c4cdf879238223a6c7910bfe1d32264c6a7055243bc2648c710dfa3b5c29d853d005e13fc83d44c9a1de1a9c15481a3099214e429d853d224637f42ca8cdf125644dc10e80352456444a6fec53d0a761a9c15481a3125644bc6fe9137a216008c711891b082a0f4a6fec53b0d4e0aa470586b7091e246c1ac8b3f0ad60fcc6fe512f80ea08f4569891b09fa13fc373802f04d606bc0db8140a24714f40d185391256041435391fb055144660109118a22720848898a2d118621bc74888bca233007c30b4cdf90f221f466f8880a22b3a444245113945a22d2877c6a70552068c29c90e921de14f449580752216338c3038105053a3b8485888e2a21701d48ef9103842600ca877c1a30a7243a42c786a7055214f4881853b0d6e123c87783590886040c6fe8b3f20f5440e7048e0b04360414880c04b23bd43be705860506b22a8a874c539213f4564417503f90ea21f4515887a923b139459b44c9899240fc48e5063a0c615aa48ec2a10f2225ec306860f00da3b944c28cd102c22474172503f8bfa1e420d1c1a310492ede05a8aba8347208435382a903462edc84f90e9207e14e442b861f10a943a642e86310a722152628c90518a13c1e76b8f06a13f207484f8d890ff5427e35382a903462edc4168fbb0992427c46285392171427e26485391f312ede40e81a30d4e0aa45db884f21d2216c26389fb10ba14e442a903f213d04f66ac813ca1d3213c26489fb10b92ede5db8820a1c3338c0b44a8d8b1e2a325dbc7fb0346207435382a9176e27ec41750d7885e304433b4bb789922eda844c3e516e5310e272882e8ccb0dcc3324bb79b1220b2544ced70d8f00bc2dbc4ff05b61bba286cc11145104f66be813d005d132637a8f228347208c0d18818816302c4289442d885a145a0d1c1a3104910b637082ef0ced068e0d1882085f7080c519422586e629c20d1c81d044a068c41784e50c4e377c6214225a11220a20d1c7fb0d8e1a9c15486f50d9623c42e79089092e2064410881d049220a441286f5151216dc4f98bb7084e10b4228850f0a1a1324367826d044a187c3398485039e068a112c7f1044a0bea5dbca8b0ce2187c3f845b78dea27cc26284c90d9e09b45db85b69b7b07243394a89951229322dbc4c9098a1144434861f0ce619c40e784270a1a16da5dbc5a10d66088c52e81cf039202d44828c511b7a145a544c4dd11d2187454746c7a1121a9c15486c71016200c40388091026203c5db881521823b0c40646c7a1122a2436390c5916a441c4654a89a1121a9c1548a89113e22d4440885b1186430445e90110c3e19cc33881cf039236f22dbc48503471d1c00e83750efa1ec41df85b7034615c26dec451205e2d4a544d0890d4e0aa486288511f6243045448dbca19b00bc6acc8fb00ea3562862d089103a1a9c15490c50bc63e82864c02909fe428c83d50c591363b0c45c90c191ca42fe490813d005e42b60b189b711f504f601484ff00e6246c09e800b21470f3c8e75093827a002a747c56f1b820ddc5e04dc191d215bc5e483750695310e228848506ee37042df872b188627da363ce810d8e3a3c86446c79d02220c42e88ad118a131c14285e30d8d422635382a92112423e3848df6a1131fec416881d210f20846c48818a07f31c437e8ed71e0e1bf4638900fa01e1bba795c48d0b2a1ae2597c25b09ea3cac4128ffb165d2e6e5cd88829e57209440e825b09e63cac26e903e9e6f2c248014ebb9d76205a795c59b1e55277638589dc9e571c5424684470d7237fc70c47d1891a1f42787d10110a12cbe4148b2f105d3aee12d84f509ba3c3a644c1030a7a2b360a4814503620492498cf3714610aa641589312076209456682a919121e663cc882e9913207415489550b36282441042a984b613f427f8701047600bc16a86ed036a0c641548312959b41ac40143fb87f63222498c825102e40ec40e89311d7620a4566882e9d7724c412d8ebb09ba1bd47955083847a16843594f2b8ff637d44ee8f2b103220a441388230fbe174484e4f2b847a1acc2d0903e9d773bac416493184b613744988ebb1faa0ca619488149d773cac416493192623f543fd493184b613fc27e908312623aec546493184b6166c41684fd09fe1bf44989053005d24c649882dd0366))) (q (ReplayFast.packedGroup 6 0x48c12e804d0346448c0829119057e382430b9109031638c215fc1a3009a013c091825d020a20bc1f7899a820b165429e892b0fa201d4885829d020a29d4831425d834644bc29c825d080e382430d801f214a3f1a12ec5470a8a002c03a8a1d09e613dc0178d5b0372337c53a41238246013c12e82bf0542428a12ec04f009a14e40d187d11256001403a8ce32215048e02781a3009a12344c940fd878e0fda027c04f009a068c851848d0e161b3c152890d088232ca027c0fd125601d402740ff90163f0c45740fd834644dc01784f323b501360d1879b009a40ec75d87fb1d162cba026c1a30f3603fc02689c3052a08ec10d80fd002a012c13492390b3a048a07ec295138603f4082804b0a72477a026c0ff0f36068c78e8715009a0b44167868b038e20b401791a7103a0974325927f070212b2345c1a30e2a163c01784f3061612b621f84f30d3e046e1828530809b1e6c07f811b009a068c0e38f1d103a42cc856825c865f052c0e1425d903639ec411404d83ca068c38a858f009a26c40dd841e8237068c12e91a702360c2c017429fa346229212ec79b03463c7407f804d04ba0cbc8d38ad7005e0e0467c8b05053e107e7938262853f008c14f4381887e1c5483c80db23ee14c41c080bd083e0092197cc9124a509760d1804d1e3a1c548d3825d15ae00bc21f869f0d2e07ac30c829fa3ee0f144e7425da34e424c017843f24fe1a5a0e3c59d002a2bc2026c1a30e2a163c00a8123009a1114793825d038e1f0c131425d888a3c9c309868f017a01b46e4809c838f0cbc551404d8d2e18143098f27017a01b404e853123e20134279910082471c5411f8b211b4d03fe3cd81a31e3a1c5414f8f8d024603fc32681bb0382098c704844506be137457340ff83461e6c38a829f01fe048c7c68f1d16f606cc0dc8c15038e11143458e091dca42c406f88231036251c40e41c78f36068c78e8f8d02460a7c07f871516f606e40d98c15038e3d7c8af825d14ea2c6c298425d9c1209741f784ac838f151c64885451c12071a60acaef0d3238247728e31003e3f1a5bdc1a3057e38242228fc109ba42b4573d06722c21a564418871115a3c1445f42bf84ca48ec13141238246187460a4123824613745bd812309ba3e348568fde824703fc3cd81a31e3a048c1609037105d048e15f8f8d01fe1e6c0d18f1d053e246c7e0869511f620b423781c30246467457342bf9f1a03fc3cd81a31e3a20bc15f82c1206f20643fd8ddb22790afe0d18fc1088a3c7438a846f095601b401281df0d32070c15f8ae702453f1e0ca91c49f1b1e6c89d81a323a6068c8d38fc0960b2c144968009005e273e1c090b6823700ac849866681ff1e6c0d187150b3a005407f84f309ee00bc0f1811b047a1ae40a3851b037e1a7a08dc79b03463c742ce80ff09e613dc01781e3002a3e340f1859d1e3a1c54358851b22921a7a07fc79b0b3a00547e381e3139e08f40a38149023603fc48d91f89f1b0b047c69147028d273e3cd8fc703461c542ce829f1e3a12ac03690371612273c499503783461c542ce90370c9a4534499c84b10f6220443b89331005453638a89cf939e20928a4c029005a06ec480826b04c6050c03691d69f8f068c3cd871522763f1c0175147844620bc89ec82d1032308c3fd513b834644de03991f0a19306cc34f429f853e14e48af429f8f36068c38a829f1f8f10fc1af4fc18e2a0d7e2988b1b09550a7e0d1879b23da0d7c7e0802f0e2a246c14f90c901fa04148fc446f923605840ab91f8853f382414f846e9f83163c38a82410d650d7e0d1858f0e2a005401781e3136248540f1858f0c26009481b81011202050a197c32f06bd1e6e0d18aff20763aec3fd8b2f04b6137440e85391f8211443cd8fc6a1fb08fc87e512f8e16132257fd13b15fd448e3858f22a22700540a45109820a471257fc1a315fe476c8514f0f9e1e214a851d109105d17162e785c4a127428c039891b2125428e014802b21452bfe38586cf0d962c4c152890d07e6249c2988aff017d3f3e7e788a6a20b0b4c3775103918a178c4564ecb901620544098ecb101134f669e8878a20301d4017804f8066013c53a50ef847e1c5c2ce86b2a19338fc0368a7594ea09a2862c6a10d2e06d40f74cdf99be1732859c881102622ac3fb8d9310dd113636186c11a1217647d843b187660ec41f8844ca13b10bc410506f907221d4427906f100d41562cb823d19113a0653f88549bf3225444d8863195622625cdc335095d29fe44c88b9146a21a2504c7fb233e209a478cc35101d1a9e41188270ba220a2027c09b009d16de0da8146857f065c15f44c991e21b2a0d1c1a309921c5c35382a914fe209440e88210992068c305882d0e2e28242cd8df90d6513260d186a7055213242db870105a61bbc5dc86ed09fa198c0da88e3103a20845cd882d1bf3131c6fc4b9b8e020b4c189831905320302471c701162516de2db84c920aa40447408b9b1cda238a82ac1a30d4e0aa43868b129afb23946ac86c6951320bc882882491c743142dbc1a30d4e0aa42db871711c629fe82a8a8891c714e44108825104e46e441745b7903a20840d189d7099220b441384c713ce20a2264c1a30d4e0aa43cc870105a635642db8d7d005d068e40e84c9034629fc7ea88e3210720b4783c8211d7f3afc4114b9d8d7e) (q (ReplayFast.packedGroup 6 0x1bd441680ff16aa106c07f853d0b92240441240ff81fe106c860848b08e604f619b90d281ff106c06b86fd0dfe078407f90470a8e04f43738921079a12c42a2903481ff106c86080fe8b933564472907a81ff172406b86fd03c2240445788a301fe08f4732490181ae1bf437f8f608b93035c37e86ff105216de410881b10461f7c21785e31515106e06b86f5105a035c37e81e10b6e2d5420d85c910a206d442b8ff9106117262db8b550b91106e2458b9b01ee035c37e86ff03c2004c759841a8b6f078440c8015173603dc06b86fd03c217244808bf70de616dc29c855a8b6f2e6c0f080d701ee00542e4890117ee1bcc00a830b01ee31042db4bf79dbe2fdc620c6ad208612aa480c0d70dfe1bf40f085391052209479788268b93035c37e85c88b6f00bc48085b697ef0bf416e89a51d452e6e0f0881901ae1bfc41080d70dfa20a40f086f509ba2ca45aa8ad2965320642e4882c95a702d44df881a836b122c4c940d7836a35f406b41b581ae14e454f882d03c220640da85c98b9223ea516c551104521b651c855d0b9906e6900800a836b035c4e384ff1dae45a406b89c709ea3cfc32486ed1dae21b40f081b5037206cc62085cf103220b447dce41102d035e7d180d6857708f48c240d781ae1b1c06b802f09fe1bbc81e81f4836b24bc37684ff05b9035e0f081b501ae3cfc555865720a606cc15d8aae889f173c7af42bb90da163c527844f11f611cc23d90e70d5e0cd400583d305762ca247dca4f11c711ec8738049066a39ca227c55d01b506d67a284f52059035e01481b50dd61bb44d282d90366113c54f892b01ae122c76486b081af24ac80881e109ba035c47188291252209c30f8a2d146a219a227ca9f03c2293c47d882d102e113c4718a699052209c50ac61f1049113e00a859715a641540a182231f52037c4a443339bba099a0dac61d038206ec5348bef03c20ccc5b080290c3a070448081b5037629a45f7892b0c2207843778333002a113c06b826304d6129c5cd8a37142a38225cdc1b5038245246ee80db08f5035e4958015202200a45fb823d027e035c00591af17352fde40b882d03c22352199c333002624ac30888e309163eb41d84bef97de1b3c6788ddd08f529a64db8a6896c3122c2d086b094d32a7c52788fb002a29a482a8817105a3ea455ad0a11a4129a652788fb03c22a7c471c82d11c620a2516c853222a213a471c8270ba62ad453441e18e020784471895989fa269a471c70103c237ac3f2ca2d005d07863808fa303c2238c69c8b61145a1c0401782d51d521bb4527861d0fca23ee2ca89588fcb20b4414881b2142427433841e18e023e8c47d88e31a722d845168701005e0b540f086ed002606d41998bf7001614f43f2848b076239c46f747e58b4e1f925fbc701145a2d8447d802f05aa1bb40da8d3903c2238c29d8bf719221f964b987e491c71c044718bd69a73122427a8d251a72361a6f7c47b243a344630880da83c308fc38082d521fa0784377831901322d123f2c8291046404468887eb0fde1fc474887e49a23344452c8fa69a2322bc5f5880a9923169c90e847b08e637243578f6897ef0d3c7a34b61945a1c0476b905a945b1c0427f8dee92271c2c35848c9906a20cc4f2883a84b7041412d82bf80e62d8212dc10504b61bf463888c884b7096c082804d0e020b4c6888f2d1225096e082804d17ee096c26e84fd057e162c2bf85890a8632440038075005e37f453a82d91ab23cb413686f50d562c8410e80351df638a45168e31142e3a02718c85b10de28d444f4e2990ea212c51a885e98271f940768800857f041412d84fd17ee01342a18c91000e01d40178a750cc20b646ac8f2d04da26dc37a81af036e2c842be853706fe0afc6098075006600d45168e25a14e209a15fc23d057d337e16c8f2c99233c2c0264c1585b23bc2609c875225a21f25fbc1051a4a013427a86ff165f269c4904105809a096c2a1853f020a01cc0548b2e820b013460985830a86096c0828bf70e2e43bc35885072046123c0908f1097ef04145fb804c964328249074105809a304c2c1825b0e2a041459091a6820b013412d8c130b06148438a84f3020a305401789b7035e276260acba90099304e609804d0a86150412d90231c492fde5d480750a7e150c12d902317ed304e12d84f3009a2ea403a802f14ea013429b853f04da4644385890d17f7249c7114bf785ca2c125bdc1b7136d2cbe0148b049643194c0f289d915de148c3e54b179fe21212582d0e104d5148628d85210d61096e12d804c95ff203c43e88a70fe6364c43545338a6621f2578c0ed0fc92b9e4f988828c3738bc30d4ad797ee22b22e4c5c9104528762f188229413008458b49cf905e270e80986dc9337056c13447d18c42383a3e1c37d1e011e6e38689788d1f218c4358a2b10d11a2e57a882c8c972824411461b97f621a230bc02d0056478425445338c4221ea203cc1311410e065158826857f1adc1cd814684b7246c5d441a3924210ec295404d8346013427a825b1a4a0b6c68886ff0dd6248420b84112011013e7148866809b068c026804f20763aec3fd871904763cac597404f834601340278aff0b3641842798ebc84bb0284299404f83460134246804f0b362532082cd5b21920b92027c1a3009e0414851870b02470a843674105809e) (ReplayFast.packedGroup 6 0x235663f893b1a751e767048dee866711ec63383328e7b1afc8cb468d9b762dba09bc0670d1a04dc9008045066e0d5c7c0806b004a43fc1c8d23519ea3c2209bc1370722404434684ff0e7a3abc7c08dcd043e037c516473d8722404409b847b21ce0edc5d48829104a2ccc4134391826e13fc0338391069e3e040058543185d0e4606b8067026e2f5c23d90e71d620edc01a84dd070a1174411882717521a9c1c881270b4a0cc61988b3e872320942a78b3317da226c1c8872987ca0f7c288468d826e1a3488b8067000e13f41c2847b21ce0f4c1eb83ef0d8e11748719011202a1a94191834b0f3a1e843949051204a357c266874304fa0a2c3fe47299f7222ac39488128d8f2f5c55b86d28d1b04dc27f868d066e3e045988dcd15921b4c80a468d89fa04dc47145a58b4a37ea287c02106ae376209bc4ff09fa00bc09b82d9092e0f8641688230d22209a0b0c7270dd904de09b82d900ce035c4b087910da6243415182a506ae37640028a4f136e04343c981b70486209c4118157233e1fea0abc58d028104de16c8067070a035c22e85cf0c222b2409b8e7d1c220a844c2815702c201d4012800b07ae0c747818035104615441c880df024e3c7a1c8cf430a9e0d2c3d2873d00230044188c8210722206209bc4ff09fa019c09b831107a624347118e0e86230d5c1f78b9a826f001c1a78dd880cf04dc29c8066826f019c09b8e3b095643b4188435f935a21ba188c1370622019c47290cc866b38ec8a54311a1a20bb20aec071096104de09b80d709ea0c4427f84fd02ba01dc739413781ae019c27a815d0c920c4403b8137122a38ac19b83350a8a14e414dca3906c217341f8829a866b173c2fa854f115104de27a80d700ce04dc19a85470016011482543358a8a019a153c5cf1f2d04de46a833700ce13f427a815d0622035c03b89c909fe137422e8137054e0cd401785af092e066c1af884910c62004419897d158224444fe84cb02fe1d1c39a877d0eba05c4031901686bf192424b881912fa0d7c2e78373071610848c1869b1e9a1af428781c516b60be21afc839100e3bf484589fd04520f8457d817f18950cd6437885b108a204c1b9822904de45d2153c49710a6219c44b880b116a20f462082a7158227f41b58bbd02fe27dc3ac8c0111f90a9e4be88b4853706bc34d415d89ea035c7158311066e4472033c6c7066a1c1c49284a909560c4406b8d8700ee069c14d835f0caa171c0ae868d05da1114343806705ae009418b82a70d010d7e38384a9176a1bc42568a9c85371c1c14d4335924a1b1c2548311224e0d7c222843f066a0f4a1afc70306bd3a8e06b882a94871084521472da30622d443788bd10b6204c422837311d215cc31a872c9afb22bc4f588a28d8f1b1c06b8d7c8d8f249425486c7147214f48324d7d9afa1b1a745c6fb158939ce739802e9d0322d443788bd108a204c42d8e7b86e615bc3968572924b249406b84f51afa38aa396c6330e5939ce32b870503ca2aba492c8d517b2388c7398355124939ce19b8d871ce3272486a4e0f801637be01781611242098a6c3c311224d3106405827b116930165648c04985f293c6e68d7516612f5e37d8bd6862314fc29b8d87188237bc61784a9076e28e40fa86ef0de61c0c3838e0e83cf079c1888135033138c63308ef11c531bac16a87269c1f18745d1d0111c1e409455889351745383e46188bd1c1e22aa6fec1f50de537be6c384a914721b1a6e7c7051bd52e06330811f170215f26c3c0d709ea310446a8d7d9d5e412a6afd0fb107134e646e8d211061310629f8c409a234a2c23d4cf190ae213c51488489923201c4078a2910013106620853721a231045ec8c908797246c1e54c4191aa3054255891b00e600bc1e5c5430795235627a86c781ae38aa2dbc865112a3ddc3f643b19132294c43441e1900e29643f540d781ae14fc0f083b109163d1c757847687630ec406b854303c2122c78580751f0211ca0f0c0d70a7e07821d8c53f01ad078606b853701ae078446a8c410b6e43441d885b719e2235451c80d703c213f427f8fff0d5a00bc33086c699e31aac06d8cf10c21235606b88d50b6d32467118ba898831bf42c1864f0d8d16de2db84729203047c2be45b78b6e0ec406b81e10d5a1abc4ac86c70cc200bc27f90008d8f1bac37684ff05ba06f436345b78b6e24042394aa9808a2ea2480c0d7182a0ec4356841a8b6f0ec423984ff09fa035c3569187155200ba1d8c0d70a6e0ec406b89db1b0e078451c899f188212a427e85b70d662a7c68845b793b6240426e86f5105238c42db881898830ec406b88d58a8628e47118f0a8763035c29b80d713b623541d884a903ea0edc379861d1052208c7078826970315041bf49db8dfa2e0246ac0d709fa13fc48085430762361c46a89db0016150406b4bf78a2614440598b5291ab13740f08bf7153e23525fbc1e10dea235640c8829202238c453f88d513761ff21d8c0d70a6e0ec406b84fd09fe24042a18bf713b63c2a5fbc4ff09fa035c0f08bf700ea00bc0198a750cc20b6402186ed19c6357a5fbcba901ad2e6e630847a9203162c35986e3005e047c363c57d0a82373a2e4c64f125d0ec600a83b101ae0cac340441b92b21b1a1d8c0d7182a07842c586b30dfa3d4c08e891b1e150cae4ed8ba881ff0cac1d840d781ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x496c32485471f920d3c005804508ee44d4061cb09004a077c5a8409381262452060cb09004a077c34c409389fe019c008808101820d3c06189c901260adc09b815901f623e20acc0670022020406089c901260adc1ad833724b62c2401281591df2066209bd25b03be151c0128bf9001503ee0358c5c8183024c06b8276812713fc27e90cd010300444e4806701ae0e8c04980fb01020d6c1ab81368103024c00880fb0e0a019c060922501ae0e8c25484ab15b207a404081f50c9e0ccc4a08cd88667110c1f790270d420ebc0f6801283d3019c0088705034e0b4c14a807313823d5c378831723c2004c32a86871c6503ee04984a906662a74015802d01f60b7488740fb81ae0304033809309520ccc54e8011087a27241ad85c706ae0edc0ff83a3049241948d68e090796031c07d816d1e3e049c0f483a10d350cce0608093095600444e492010722195c32a892312560cca1c8c0931bfa0304900892b012603041248067244a480425483b703fe035c00883a313920e4421e8617078a0f2c209800b075e009470480c701f6056c009816d03d2066409383a18b9e20b44138823104a48c42dd863502a638bc676877a872312ac039891f0de504de25487050b8e2a7421e89cd0d2e07ac30c40c180ce04dc060408180221c1404040c18d02024e033801109fa13fc049802f0cae0e445ec80c106ae3e047118fff00d600940ef83a716a103061c88bd900ce0d5c00884fd09fe024c017865701ae0e8c7c080c100d600940ef83a10e0a1a7c1ce8ffe8747161403b43a1802213f427f8093005e019c1c883571f0201ac01281df018227241ad8bd90cae3ffc1ce83a116a21a7c2e7818b0dce070c527811f15050e46049920101260e4427e84ff005e004403385910cae001c00280c108f6010c873861307a615ac01184431e96041a1c8c0932402004427e84ff012600bc32b800701ae03041c88dcf0e0a079403b8aef07a62dda1c8c4fd012613fc01780c10022272419940c1800e00444e4806700ea388c16c826507a6110c1f790451411024e27f84fd005e030404984fd09fe019c1ab834f00161e747578bd906b600444e480d71f022cc46e68fff227233e410d839d01f2411412340c1922a24ac049922509fe0304008847b07221c140f282d50632084c18b43918022272424b83310667208c413882d102e1764500433185b20f82049c09300ce04de008835b066e39c2049c9150022035c6ec847b1bba024c53a82770e0a079416a8dc8802304dc27a80670956121c008803108ed0046008813709ea4a4a09bc011066616941988045026e3b14836413780ce04dc1ab8333066200442d2839101ae0e8a1c8c0050d120e422d2c33300ce04dc1ab801109fa13fc1988045005e197401984a700d600945ab83a7832e065452d4391808a2c4491a8cf5018641d4473433386660e44008906d07223124198433381ae0ccc1c88011074719740f3433387220cc40028067026e0d6c19b801101ae12ac74586891f360e9c018853f08ee0e8c1994391826e0cdc033835b072216922e0c7f70bc61fca2d2c8291f2e208c2f1882c8723004427e833109fe00bc6ac84dd000a04dc03380d7162214fc41590e306b60cdc4678f970b9e1b4c06d826d06660e441d1850f998208221c8c80f100e19bc3ff4333848620ac4678f970b9e1b4c1368f0d159a1fec86f88168663019c0088137069e23e2153c56f1169079e71486f2826f04dc0088e3b1f7a1a0409bc2a7002204dc900847b21ce0f3c47c8010826f245400885390022197419982a708f6439c1988eb107920f3c03380d70b4a23e40218b45004a05642e0882b03b6438c09b82d50386079c136896b045e1fea199c53f00210a9e27f84fd219a004213bc82b026f205c3fd827710310046033801109ea121c25584a9026e2a74015843b20ae14aa09bc011247a019a008c067054e0d6c09b80110666143c1ab8391066e404425483b72169143e06b806706b60d5c1c88e311d5e12a488785c7207a0b7437589410606086a1c8ceaf07210a9e1998011026e12ac176850f054d0cce033833306b6445a237c10102810cce09b8680854f156c05286f2802304dc8ed8ea3026e0044153806706ae0d3c06b891109510a9e1998011066e0a9c3c840118022035c09b8333095212ac039873b00460a7423791e1122339dc54c446f88de359239dc4ab00e612a423d920101ae23341e291f9124237bc14a86c78e4e1bba008c0d7026e0ccc03381ff070a12ac74582a10f2211ec25480731e86173c805818b032a00d40b682631e3e0b6409391e1104606e42a880c701e21da439d80108a1f150c2a081b8866704dc199806706b612ac48d8d10866704dc255806d0952246c06b8dd90b8e2a64033891b095601b46ec83370a1e243415386d2826f3a8c09b833300ce1a2e1ad8f8a866704dc033835b08f6319c25783b7066614dc363868b101a22f441f81f704f608bc646468b8d16244449288c3101e09ec42049259666174c4164911988220f2363c13700ce0d6c23d8c67122a0ccc53a826d0d17209c3458828866704dc033835b08f6319c25784fd0666320c30686c6866720a44138067026e3dec373835b0666052c23d8c67095e14dc1db8a150b790c460068310866726dc1994391a46a0e4430a48e387ee382209bc1371d45) (ReplayFast.packedGroup 6 0x39346c086c30e520a1c3bf41dba15235f20c1c87b11021a4443b415782ae24aa070c01109ba019c334810d1e420384060838503362e9c4108183098e360428887291fa5060e0338f21105903f650880fc81c321d443d884b10f2200c440828504521b042f085df15821d1c4fb878701c21a9424281f9028b0dd447e40e18d46288410380e119a9030624b801109ba043403381451ede03040c184511a3227b41c7418390ea21ec4258879106a217c440827506e615bc56086c1203216c42f086a304b232a464f40c182c20514124801100ce3dbc0ff810d0cd21374228836301822e9c7df84c71b022b0436186bf0a2228cc39483870bc20fec78a4145821a00440cd81450552060c0ed8e810e5a131c22881e188521a920edc14500ce043403b865709fa1bdc55781e3173e07d20c1c87b109621e441a885f1cf6200a0a2c4fd00ce05140ed892a828b00440338f21021a13740c1410d8a6e0044033810d1ede05141d185431e1604ec0abc65705b201d44db8265035e3824221869b07de388a0a2c067021a3dbc008813b1046004403382d91b4620742288ba900ea00cc132803504da11ac1a38f4e821b019c27e8011028a0e8c2a18f0b03b607842a181e3023e04341218156821b195c574810d03860654373869883b7001c16c80751b462c8453a41458022019c27e814503b607d600881e1a0d6212c41a887710061f5c3f341db85b2368c499829f2166208c2ec81e1098e1cf20a2c5871701019e03381db028a20a20edc011033314dc0264145904e019c008804d04b605840cc81db028a206441087df03ea3cb437a813b827620b20fac2c118f505160338011009a16243308993047a28dc08f816b0736051437a80df202228b20edc8231956206a0ccc199102d07165f588508333206487188210ff606646a686f51059066679682c11715019e0cc816109ba2e9c0e28067033620940ef881705b2076a0f4ce271059077e22881e883b713fc4958075136e26143938f18838b209c0cc801109ba019c0ff81c5174e11440cd81df113622c44538ec31186076c42081e98ed61a920edc8a70f22173c2a880df03b5077e41181990022019c0ff81c508a2125c50885d114761cbc06f834103be205c35281fb000620943d8894f1665077e0cc8067092e0b64348882d03b70b6400889851ada293c1ca41c590ea21ec425887d10f221dc2e88a3b0e5e187c47f8dc1148a19cc3ea87a5039e16aa0ccc827105220640b084dd0a6e043a0acc36f0a19043e5d383690cc220846ef8a35103605ac41180d794761cbc50883411b661f7a033c82b1052019c06b801120d6212c4018d7b1069019e3fd88270022035c26e806701f6208440c816117e613745d382d9045226ec0cc861f11fe0dd4087882d1e461b8c0e281f902b223f42ea8b98838b24ac03a8a75006609b47be419989ba0e142288bb7174e11440cd853d12a60de418e8bed001611ac03a88d682c3004440e41598ce616d40e2832e81f7066c07d887d11363fc445c880f114e22c45f98b6312ae03f674f877e81f703ec401880d100e23dc3ff880b1012353c5e4856f1bbe0ddc60840fb81f621ec44c88a5115e2fcc2288ba719f60ddc5b1877e81f703ec4118a3b0e5e20845f988f281f721d443b88790e5e187c74740d781ae019c00885371aee1374835819b10ea21ec425880310ee03f474f8bf681af14dc41580110cc2019c0cd84dd01ae21f444d8ff11172215c40788a7162e2d8c81782291d3e0da470d815902d61fca06bc01109ba198403380d701fa04dc26280fb10aa20344528451090a0da40b087f102d716344804161845205660768daf08ca154a07dc01109ba03f416c866101f6150c78589b7036e32042be40fb8b1a03ec0ac8c350ffe2a2c3ee4159a33e208a09bc06b08a2163408f848506d215f207ec38510f6200c43b872f14ae28ec0738bed16e1035e00884dd05b2198407e85431e1626dc711814b036e0edc2be8369174e21d443d80d70a2103f603384dd0b1a01ac288882701f70b645d489b71c46052c1db80d78b7619ac2de406b913222544038beb0fd5019e00884dd00ce01ac1548ff71f563ea41b1826f03ee34c42b340c390d60e1c58b409390d62794453406b80ce004403585371f4a438c80888c91a423314440406b80ce024c03586e70a6e1b3c60286ca812714dc27e8b8100222bfc14f88230ba2024a035c53709fa150c3308067002216b4061811f175215043698ab707a612bc03582b503b646ca061c5ad023e19842e780c30386062c0b540c3838a20ac87188cf19e2208c40b8c910a9e09bc40e820908ca27ca033c0670cc2449a033d12700ce0b6427e8ba9000e26dc1bf81b70af9024e40e88190b6e32ac6098a3a80cf0b640b080670a8614f42d1406785b22d0427e806701b63c9401183f701fa129c1bf826b0f2606dc04991268183225c43a8a4d10c5024e29b8f75021a44c2040cdf910e9019e16c86ed0d92019c03a826480cf019c2ab8ac880cf25ec5d485a28023019c008808109ea1c0c6f940818102024c19a906900ce030400880930956020471d86491ab200a4818925b08ee30c406140c18102356401482ed0127020427e84ff0126004406b8067074600bc008870500ce496c32481e505aa030434f8dc908f60e7423b4093922a024c03380810022)) (q (ReplayFast.packedGroup 6 0x11440ff82490d761b54412861f12ae0a7c04282931fae07d413b4293810a0a4a154c22501fa206433481ff104a187c47f86a7104615443a98a450ce61f540e7876c844b206407e88cf00ce058412480e10daa47bc1fc8225053e02141fc88251d3209dc2ea85d720350a7e41288ff03520b32149c8d904ee17545cb42778ce619c46968c10844b285407ec0e100ce03f437d86ef134e425a07ec53700ce29ec41480fd1055067e2718ba681fb004407e881d104e20647a1819f03fe125c112861d1046174451d872f182e20843398a45084e05dc0e4874f0eaa1d9c3d880f11a76032c2dc422580ce1bcc41182c1104228ec6b08a1108a2021413b8905040718945f388d8833f004487188cf103a080c30e87fb104e0a4c5ee819f1ac60892149c50510610896112882304ef174460b8d8b0ce508962828838833f208441188270ba2305c74f8673033e2d4a101c0e100ce1bcc75a82dc83eb17542eb82928277037c01a8d6c81fb038403380fd09560b6c03a802f0c2e2c8a07ec0670de6197c03391ef01c30044070804d0a7e0044070804d0cc2019c778825b0a6e2a3c16a813a81f70ae475883aa81c30044070806701fa207407d81a7018620b20f3c4c71da2205a07dc1f50a72004403380e101f603f440e88250336079c30e820310521144112889922d620fc65281db18ca327462842259c4e174c3528af51ca620e2101c8bd1186060c42241f580ce03f400880e103ea069c79841f582c2038441681df9042055e4118eb7105103f603382d901fa195c37941379a5627dc0c0817d0aa103f60708161026e03f46ac882681fb114412480fd1186462435286c314661afc69582030bbe3c5209bc0e100ce0b6417486c681f7004407080671de2305416a85370a7e04ea070c06702ae20a40708161026e019c0ab80fb03be2c4440c413780ce055c07d881905b21bec37741299476174450880c90ce604a40bb81d312061e0c5f9876501e103ee09b8539105203840b080fb03bf066c4128817104e060e0ef8a60826f20a4070816101f6019c07b8137104220940168823044a206c00884a91d620ae41e78383075504de414882702c2114407080fb092e20944ab819b0c3e23fc01387550ee61ec409b883b0ba21f54522811681f703ec16c8067030606ec4db892a83d331dc86b418385b21bca07dc16105b2356417480e10022066c0f481bb1c2203ec228818312ae2084414845111b2208c81487fa830722bc4518a11030507a616c81e180ce1bca0c1c8af112e228c40584e31d3e2fcc3bf41578dee2b1209bc61f14c23a64501815119ed043e7588f7081c337b440c80671de230540b08a7b1042038441584e30a6e11441608ded033620a440b882311b22d8c7a18085021b3044482827105e503860b0806714f614dc414853f021e209a033c0671229030e7758816818314fc026406782c2019c0608b1109ba20840ed882c818300440338d591e62019c08580c102c22064061801109ba066c0338d590552205c4108ddf104a0ddc4148f4311b2291c05a84c517a6304413882f8818713745d340c18a7e019e0088067018201343808dea8183030403382d509ba030c30586570e0a079403b86990d3e173c210882d10421b0428b826d1775030e060801100ce066c26e80c301c2043444d909b1521043689988991a122a4207ec1e91041038603380c109ba066c0618ba708a2019c06080d70336205c35281fb19ee209206bc6fb1625030e1748011092e21d443d887d10f2187c2b7837706ea030c84288810ba62b044f38af50b663fd426581790e7d030e30f88770ba228ec397867311fe37040bb81290f46074a060c0c10186019c6f686611b9e13740088ba706d205ac29b9011105a409435f8d2b2312342406b8fb0818703040338ded1b9e004426e80c28183019c6f680e10022373c0cd84dd10ea21ec43e8835110203041c2801109ba2b0464e89e709961d0c29b87a110ee145439740c18ba621d442f91c9193a030433840e182c200440338ded0cc2373c16a84dd174e0da42a180c301c23c2c5bd857c81c313745d3836902d6114412482e90b02404407e8fc5232e03844068cc7026d038673680e081fb238403a8ba881c3226c44f88950fd6279c57a8a3b17d6284469440c3818622e468483b08187038441684c71b02279c06140e19136444444f40c18c4631e2033c4fd0022019c32b80c1009a414c37e8583037a06cc4d1857d155e0e644ec40c1821a004406084dd092e038407e8ba7071e055c44c8855107e3ff445e415786ea114435281570306076e2638a908307066c3b5884482af213c41c889f074a3e7c0fd8e4d099e479a07ec87510f6212c43c8835110209d45608e410bc2177c4fb80fd0d4a12140fd814481fb1d643518a2102a22f8a070c82700221374033810d01820aa437b8f6f01c211440ab81e103062e7c07e418390622dbc3ff40fd974e0ddc228819b0ff6377c5b780fd1075055e605880a81c319a443a887b109620d440180e1173e21da070c22904de27f43eb8e9f0d1a1e0466a40c181820434033807700223c8407088bb113a216443f88c71b1220440ab8ec31151038600880671e420304086807709ba125c070815705b2060c0cd8ba7105a076c1bb81f5113221544528d091bbe3bbc67e8e1a83eb1a4442888951f62) (q (ReplayFast.packedGroup 6 0xcc4104211935220ba019c541006506f68a88003073906c640c8e15105900ce2a185830a6e1c5451b89550d6212340de80330362193c3598215042248e429f84890212008c0c681951cee1a84616852109520e741d1841b103a119441d8833108a0d1c23384bd106d0e8e1348263014a356a1bfc2c104c6458a0d8c57d0a86048473081b1032a1a620dec37f081a00b41d140338b061c543588489091a28dc29b89550a7e150c616843704b60e7425381bd0ca20ec40058033006a20741f083fb07950ec60258b1b076219fc0538508837b15f409081b1037a06dc5778fd0894f160c3278c71024215f221bcc2d0b061c5429f86b10912123429b8955083610dc232c81904ea20b221bc83b106620d44228f05107d106e29b853f1c4a208a209cb4b10590fee44388910bb2222a1f0cd6908d621bc1a388aa8797221c43989e510c10ec610f82e3053a111486243ab903a0e9e7608822874b333436c43a38ca23d6a1d0c04708ed0e762288ad08737207425e882c8733216c25e884a86cb20641b2882c872b412410d439199c63ab4132438f904e20a440c88170c421b7a1c3d10d00490dde630847686c7179472f433581be083a198c4bd15cd0afe38b8996816312e405842a9910a224444f84b311010a7e28180030a0d05d60ba802480a7000c029429386fa10dc1d7424d9c5e039c74f89eb142e295c100828d0d4a1d0c22d8c4a84671b2c1f9853483c31c2c365418f8436382c0238ef4825323cc23540f78d9e19f436940e182a616ea03bc003105d0046441818f1159000e0708077000613d437f8011009a256411987e481c300440018077009a096c27a86ff1a4a08cc094407780ee239403b80f701c2000c27a8b351051038603b80f701c1058602580aa81c3000c85f81e101c23aa415f40f780ee2394001870300ee20a400187070df242fc070c82d1032205c72085e3018f14e44114077904e01dc00184f50552031c4ac80f701c2058432a84ad0de1058615480c712b20a4c03b882502c2114440b88292142187c12686a481c301dc00184f50552031c14986bb13060382063c29f0006031c40c82bf892200ba14fc0770552031c00184f50dde0ba4094cd03053d01de41380c705260aa4094841b057e00bc414800309ea01dc21f86550d2e1a7c0c88531095212ac04888428617177c2f087428253000c27a82bf005e04a440c82d306161bc2094c0030a160afc20d802f07f204a2154c2a9104d09362da824d15e90aa615480030e0e2062154c2a900061c0c41442a985260aa400885d30d82326c1448275106a3fac15c89f70662188c199ce3d157219c2198cc110e560cbe3128ff485530aa441342b98bd234fa154c29305720aa41fc80030e0e1c0c008850b092e0cbc198885710a6174c30f856f06ea279c57a8b330b6a134426783bf02e62eb2198c0030e0620a4001850b05260aa41fc82b90253174c0948824865f21e443e884b0ba604a630f8b1f02510ae641382a900061c0c414829300061c1c40c816100060fe4124850b092e0ae4176c53710450ae64dd89e715ea174c51d8cab0a9e156464a8a8a8553031c15f802e853f000c27a84aa818f000c27a80c705260a7c11980f705520ae40d3882885731aec07086570de206cc34c85cf00cd0aa641380c7000613d41198293104a174c00184f523ea2cca14fc0c7000613d416c86ee8527078441642338cc21baa0f0c7370005031e00186f90e0e1c0c06380e18b3220b2063c0030df213d448d849712560cc2033c8fb1031000e008800304b60384033804d018e2b8432c86eb0e023e12063c011018e46340088003009a031c03385c92456031c90b41838b1628da063c00300ce1bd43778edf0022000c02680670dea269c0c140039056000c47280c6826f327490f8e02818f000c29c8011018e0a4c0708f31212e0044063806700060a4c79880fb02c220840ab813682bb298c4144137818e20b207dc7052241036606c8120818f000c06380671629031e001853900062c4400180670216078432c80e10526058407b861d103220844128829102e00bc411819f11d215c440d856f06d2031c16187531e86179c2288b631d32067c042901a818f019c00184511c7620844118b63105223643a7872b0ee204dc0638233053d031e008811701f6031c0ae800a853f074452282f90bce02cc48241e183c2000c58880e105263b8416e42938006239414982db03050a4e00188e500ce000c849818381c200ba001c1830526000c14f849702c220b41548826856f034c09242a988a20ba44108d81098e28cc35f86c30bbe17840458905003a1ec441286a5033e2a8469d88d91e2a053c31a85bc853f00440018f310527000c033816123b6420a0c1c003104e058429b8821105a3b0c4114129992a19c207ec7530efd000e0c180030c1620a2001c01101c203f40c190850df619a45dc80d7005e0fe417484970006209c334861f11fe208440e86a710461d4c094400390f220f4457845111461a9439781fb0682000c39887b120fe18943a74187830e05a20c1c82b0306058414988291ede41aa149c18303eb3c8441441838306209a0cfc377033d060e07e8011092e07d440e8451104a187c74c8957102e1a940fd87310f5e280c0a78182844b073c2eb867283eb089407e82a910320a844688011103a) (ReplayFast.packedGroup 6 0x2a7c38684dd055e000c1c7882e84cf012454f870d055e000c42e870b109e2154515885680eb215c42a885d1456213a024c82700920abc414404992c21c2c2e482af000601d423d868118ce408c68285071dc225ac0248ddd12fa007c133853d02d125ae002896a92fb01246ee8d7480eb265c245897d055e3e040368075130628e425484dd175243724cbc5c9171925f62e48b8d00062584385848b10e22c7c45b854312f9260e1ae897b1e4925f6785896b800601d448d8d052046141c7708b0492c3096c367890d17f62fba4adcb2f0ddd2566787885a929f104429548c7918e24ee050852e926717ac68948c78a5e231c05f49318d62352c35a492f912a22642e8889a91af203c46b88089257138456f492590b6212c69b884e922b0bf414f430989120c2435a42af9faa423c48a82af0b3a1f7c40b87fb0fae182c40c491f88ba1c2248acfbb10451c2641187fb0fbe20746c9881a805700ac01486668a4318e446d42af8a421c2479c86b31416266436782af048119fe6378ba88a43282c4cc87090d9e0abc6fb86b11e7209b4290848921c6247c40e45219416266438486cf055e37dc29091631e7233fa290c7091e7237dc50589990d9e026454d82af0c123eec29089151e7e388423d45218a4219fc49745218f3a148455349239b461e746c149158daa06f400189151039247e30c87fa922b438c8378bcd0966207a488c6ed01521baa480c02f053e195c49748fb85ae0c5a47cc84703ee205247bc7fb10461f7c65d881c91cb1c0473f48d7900232ac4014401880223465ed8152918f008476648c18d861284136805d04cd227611787dc910b1a94068857284e721ac434916f197d09c6161827104e50d661ac80148d9b0acc36642e185c21394001881490c3137c526484384763cea41bc53d020d204671b82b312f636fa3f9c04b1ad90106020800a8f3b13e43ce47e58dea1ebe37786ed0ab61e8e20e829e86371bfc3584315862a0c6c0d981f08f3b13ec017403f807e016a3c9cd9d1b5a083c1418c208c5318a49318670867f27fc19f89048edb29643fd42e5850a27e2052c26904c6029417246cd95921b321a1c4531ad2119c1a180391add1dae0b28268859318f416486da8e3b1c6c38e474d8a5637d436583f30c291cfe16882628e7b207c39bc4b31041011611c838707ea480402282ab0e6e086239dc621118117162c381ed028101162e2823904360864022873781f23c2a1c3c239169e25041c3472d897a220a2fcc5f9088a1a5a393cae902850ade79382d1062d051e2ce8015056e051a373c87f097a223a371c6530ca200ba36fc5310a5e111c2494121830a07c2069c0d302411b1e42e800310991aae4ff8b7f063e11aa348c6d9035a1b72346c5830b163162344c4910dfe3aa4343c02f09f23aaa33ecdd5105d19be11d87190d7119b633682f88c6b36d438586cf04da1324550861992b6206230bcc59105d0bf617e86ed083a1bba2e1c23b12d10aee1a78472806300c415d80050542185c63585c28c2f0aec034897b0f21170e150826923be062c3c8403182461bd42e480310582170a2e4c2bb000e001409186f5020a246c71192010e9a2f62018c2bb000a0a844c28031203e3712253c1d1046204b215dc1230dea0a8415d84a70436012c13282c104b6170e4178d85103d129e2e182bb0f220a8411e85c91c7e008400f84a68b93065487b45c38b861e4430785fd05420aec025853d23bd170e3c8855f1ad90aee3c8812305420aec4bd860d008e063c6b686ad0ad211f215dc2bb0f22170c2e481230f221c241d086150bff0fd423943a18742239a2e4c1230e121c343c982a10d5a1aa42458219031e005406a92390bfe05a40db81468b87048c15d87910dea1c3438582a11c2209a405285c30436063c6f083ef0952408c17245c79142231445f88b71d2221c22e1c2690d5a16e6239847707ea233215dc79102461c2437a870d0e160a84011801f0316183c15d818f1c2209a42dc80130d561ab4039847305ca38840168ba901fd16e61508f291c2116de4138cab104516c62f18ae28b5b13845e545ab90ca174443445a595d621da2d1c4cf0523177c35f420b8416081c04581810521166639484668b1b003c1c641f383f21cc45ba92550e9d06460c881f28b03115c27584a5090a0c941e045598452308a2abc0af1d0514560f6859f136914362758a6a8a0b026c367450389160afa27fc48d0b3633aa27ece37032e36fa27ac4411659138e22383ac831b08f40c642b7856e0522256c883098e232a253ce0905c623341348a750b863d8a232c3bb0c6616ca21bc719091a41da20dc4010781103627284df07f720bc1f0c003103d0f2e412882f0c4e29ba1d8d21d1e890e8e2448476873b14fc413418d806620844ed8c430b0625540c68fda84272d1c465418d831a08f450680330a6e160c4aa8821103220b48c584b7036a207c10988171c8214fc20942139752480451c8e22831b0e740c681b9955211da0c6c39d031a06e452d8ba883730e7424585370a82150c084802306c206e20c6c39d0a6e0634356832a831b0e7424580330a6e160c4aa86b304260ec42ae83a30046063422443b188f60e721d1d0c507e238821cec033042a000c37e8931055108561ce825b211e00cc154858312aa2d647ed8214873b160c4aa8c33042b)))) (q (q (ReplayFast.packedGroup 6 0x1bfc001867510362e3c29f88250dd60dcc26e84848fd3206c0018a908b6f1bfc3448675055e25f46fa85b68ceb1bfc16c83430d12345c18d86b5047a36ac2c488230eda1fa426e8dff0006209441487df103220b45c781d103c237d42e788270c3e12141b4854f066e2b5433a47e9951e20b23b6cacf102d1d3648c88288d131a240018b908cc713fc1a1831b0b36208c00187fb172a198c3f446898dfe438c16cc6ed0dd60b643ce4663911a2fac445465380621bfc1a18d1705fa0784157879d0dd6231c3a689a10c02198a2dbc81d10361a9c4f28822868716dc32988170daa12240de848d0dfe000c40e881b103e0d0c413868910323b6c5d2882c8687000c40f86a50686438c408882c8b6f208c244848d000616dc157881b103a207c541882c8b6f123424486d5037a194c41486ff103a206c3528a7d0b6e438c6fa882c8ca7289416d82d9005e1bfc3ce86eb0caa194c41445678ace21ea329c76d0ca6449453549738daa06f44b94a9984561fea548d287097a207a541c4bd250d29ae246881a944b28944adc6ff12b50d0e25e86a503f60d0c13e85e10d8928964128489091a1bfc36a81bd0ada25ce686911e92b73cb4326476d8dfe256c66f879c89ff12342d0831a828f2d2c411882714d6051c3b684ff105d1db62448da70fbe3cf43b644ff828e12246d38013132e13fc41241478e2e051c2c1897912e62a0c3ef4147904a28943ef8da7028e122c7b34a259522289440d4a918916352411d8a839fc21fea535c823169629ac3ef8a83144a206c2458cc2944b20842a78a250d7e0cec2668db09507122466144ff8c6228bc474836909fe206a535ca6b10322d2c11e8a8191ba1fea535cb4b1046206446e87fb1cca209a0d5c573035615ba530c63d0d59296e01084451965293e06d8f44861b10dc0e3424f89be12dc361818108ae0c3435284a113ee093c7b64a2d8e3607b45164a358bc22b7c6148a2e945b111c76a4a0d89862c024fcc43f13f1282e3818aab14131e743754a01811202344e949f98e0a481a4f5c699161a199a4edc71b0dc63634371802f03ca1a622e2c0f90b89275e3ce86f0939f1c143278e7e91f702ec47d49cd8a22144c1f189069393130435f49b78d4a262c4d6c2010d81269e1428d6a934728cc683846693431c2c6d449978912359a4bac48912e9263638c8da8929b163c4a649838a7641224bec6ff0611098692384e504c125ae2728d1a92c31c2c184467f89c219fa231c0e708c6313248ec59f154d102620481a10e55246e229806109411f962678ca114811f0e72685a313ee1c846a386da8e4f350c7c147098efe1b2631786ad858e1b6a231c6a308c519363ce86ee867f15442a780e7067d0b965f8898c85370abc3f241398c9a0a6a029c13900a5089e11382e480f341f402140699ba2010a005c069001501be037800a800f001c03c4005800a01e2343c45709be447a33fc6d922ee4162329c6ff0ca60b6c16c86868ca71bfc37786ed0cba1e722e4c4eb2285171e25e881c88bf12b4410444b88a2262219ac6d30ad609b419a44138d7e117c2a7430d810e023c28942df8a5e14d427c844a827304e42d34217912e306445041478b3a08fc6d3871703da122c0a3802d155d063605985168273010c00190a300e3041402180030b1601c42458489002a04e40c68a37047a404439182df0292037c15a826d042e11ec19b830d0aaa0e5e44a8ad713f50c3645f88ad142e232a16fc30d056b2a045d44139820a01c40018139008643bc244882f056a22f44618fcd147d0ad6001882f09120ad415ecc1d13f6201a15ac48908ba247444c824d1129070e371857c82d71fec11388188273010c41684130ff6237440c411f881a2082038c1050b16010c00189671aa61ac411f811f00e20ad439140718ca61944038411f820a354c11f80430b161ac400182bd023e01c41be857d02720ecc21d843d0e4501c6038802e823f0af4082858b0d62354c11f89670086000c016811f02d62ea42e387232046078c48d82df08e6070c1cb87268b8f0e8c7a28c671efd0af60828ba908e628e47118ffe80e32ea42a18071189202a433f8b051d5e11ca15ac3a313423d12082c2b521de0af4001810500861fec4168b4b1a710ad615e8003020a010c15a9011105a34e43ff8c1d102a29b43fe42b58b8e1c6415a45c792f2013215ec23d009a259c2c58a370006041402185c70a3a1c6415e45c7808620b48c68507904e27ac4114267910622fc28388c48087010c2e3870b04cd0e3e417882109ca0e3a2e3c2af00063c6c562450790e232ac45640438086013400189d71d261c3436789b3158a0ab449383f507e6267c4bc850712f21c22283c7c31b52141a1f7c021159248d215ac003213d099e0018043020a01268b189ce80870abc0018049153e1c2c133847308f6122c2e486d30b9e0ad44bd804700861a0426e8ba921ba171a15ac04904ce11ec87385c90da60fbc15786ad18ce0ad44be46ad855e099c2398049153e1724369847b21ce0fbc30a81950d5a381a2e4c26708e6122c024847b21ce2a7c354870d055e000c36481930ad617249009235078e002c2a1882f104a48a441445c9a1ce319c4be8ab7056b341456541938136064c10b82b484cf099c02482af0b92000c29b882f164e205a2e4c0491d5e11dc2458a390952) (q (ReplayFast.packedGroup 6 0x4e44174077903e09ec09c8077042602fc186ca65055312dc41042138d76224c10984890662220a115cc87113501de09c827b0d7607dc03b86b10d6e088c69086c3041200d429b853908ee013436682a90ba602fc38a88c480ef08ac09c827b0d7607dc2cb882f00ee1b0c05f830d0412376c326884e861b1b0c35d8cc1055108ae13d81f7027220bc5428223041200d405f80030d761b0c23b82a882cf08fc58e413984f607dc11581390912143c09c81670e3208ac24482230d69059e0b38a1f04f6215c6908af50bc6215429c885082cf04e4115816704f607dc24481ff02d6143a0b3c1390456122413d81f71b4e059c10480350745059e0ff8a990fbd04e6410830d0456287c13d86bb03ee2c0c69086c30b9e0fa409c854b02ce037c0bf8aa30a721d1c3b487bb024e253c079864d019631d47c04167861a04e413d8d210b9e08ac0fb8a97041a00d45aa81ff08f60d740b5858f0e2e11240f687ba8273208c13d8963103e34845a5827b0b9e0c3411581f7049215142c1820d006a11ec23b80db09160d8451c813921a2008401187a7095e267c20e8e5102ce21b22c1cd2104f61b0c63685af07d22c0c4b181f701ce1d1c39a877d0eba49d2186c30d218620a2186c8230a722ad2115c76d009a08ac40e830d184a14dc44a430d8456152c3b6804d04f61aec29f844c84571db40268583045614dc43b422b8b061ae40ff854b218621f4186895b04561f9a2c1c6b90eda01344ae90c3124a1c640fb827b0d66160c2c58c3a92bb1ae43b6804d124a1c647238822924b09ec0fb89f48d731db40268a1f04f61aec0fb81ff04922494425895d2186215c2c1871512e627d435c4973891a301c424495d809a14dc428495b84f607dc104894903fe00ec857494f9b4e167411f81ed0916444a191c3230d4924ee26186c291db151482448c78f9600ba448c2370ff11e9e4cf829f09510de61bc87a7069522360fd86a49113109c3118c168fd31cd43a1875d1c861cc2109c2130d86232a043c0870116016a3cfc5df14691d365ce893e8d131b1c41786890a7e0c52374ca1d1dd91a26344882f074a1bfc417468980f21a2438c898d1366428a363c07921451a2603c8ffb214619be29f909e80f320bc2ca86e90a7201e40cc86890cde2d6486e466f891a19ba344c6e9033214e4363882e80f31ba434480788d8f2634363407980f214e4417874d0ff61db640e8d79103d1a26026825b102e0c9c3448da88e9b22444618da111791ba64178539062a1ba437fc25b22f51ba64178ccd0a724392366c88b097a21ea363cb59166d01e641780790a720c543638b590db11b1e2ca870b1b3d01e6363807904b64012363cffb13ba00c429c838e8d5302ec15b46898e320c9a325cd6b103915fe11e8b1c80a70c5402980bf105d0d363cf834c80a7014c2bf861d0c9620b42bf8003103e20a441084b72131192e54788ed0dea0b04054829f05fa00c441087fb10322d9c58c42318462003c05a842f00b62db401a8a1a80a729a40298de90aff0c54417405394d214dc18a80530afe20bc2bc87fa8aff07fc32545798476339218ac8290c42209a029c8270af229a44148053105e187447686f512222a3c2c5857f017e0a7c18a882710461f7c341cbeb0ff50c5601686f514f21b3a029c68300ee15e4029857f0d06000c30888b9117a22fc317862d062a2264527853304b6205c2c4c72b026d0c5645c8683000622fc316862f00a615fc45e858b0b1221a430880db2022142c5d786bf20ba11cc27286af0d5229fc5fa86c104da145c63c80ad02da0c52341c827105a1a0c414881f0ca602fc41046838af220ba33ac4891a2d198e2618ca68c9b213425b885a80a742e441485b70006014a2dbcf99116d014e0298589105216dc85c864d116e22bc44480bf1252194e25b89e68c9b165c7cc80bf1252187c3f886650ca5014e2c4882900a640442db90b90c9a22dc44480bf15c624a2326c61f1f3202fc32689288ca7219c30f88688c9b22942d8888a8b1320a441385891429181e5e08c7e8b6f22d4461861f1179169e7f688b489ff1c1c6f5864c89f71cac6a38cdc890b319c1c8444189be1394363443b92f6011c159847b0ad2087a1a1c53d13050c6e26f8a92860312dc8f4425d8f3a403a005c56b0a7a14ec30986070532002c8ef423389861d0a05fc0bf0a721bfc1a180bf12ba209405f83430636165440d8827017e0d0c4a68b1f1051068e3158d98817f12141a186ff017e198432f895b0f3a24ec01740bf890a0d0c37f831b03461bbc0e080bf0caa1a0c12e802e817f1bfc1a186b5063602fc24285a7047e253c46341a3890a1e74374865d0cae1bfc05f89730686208c4be9011198502fe27f87fb08761bfc1a18301090a068c3ce865d0cae13ec411876d105a1b3405f86cf046633d221dc6ff06860c0424281a30f3a06ec37484fb0876098c7048f55088214d227fc1ff08771bfc1a186b509fe0904180c48503461e7433083431a2e19740dd86e909f6000c18090e30cc50c06131826b0532001c0028548834712141a186ff03463a9435a8dab16f21bbc180843b1d4d068e24285b703820d0c37f86b509fe068c329824083470d0c37f85b703461bfc6d58b288b6f1bfc37744858cea1a2437f83431a2e0b6440b8823103216dc41687e9103a12140a3874c890b) (ReplayFast.packedGroup 6 0x20bc40f83a508ba085441284530a1d0e96410882f08ba131c87483a503322af440f43a5a1de2062184ce6f1bad031604b80c483c320b438583ab03c20c243fd80bf0e1637d41578053105e0ba41d241e187560784416870b0612205c31a80bf0086207c443882e8c6b18d440e41e1905a1e9c0f043ab905a1e9c48981e183c2173c89189610755244e41688191226120c411491380d2207c6da82af00a6205c41388290ba2244a46bc8d71019244e2d985b507760ef40a848f58d4a16cc2da81fb077a0ee40a688f48f4f20b415788290f4e36d4413848d122616843d387df091a244c2ca8823091a170c34147a78e16123435a89130b42165415782411bea014c4148827104617443d3406f80de0992492c34909762902475c69111b11bbe6a389f68763267447542bf8916342a0dbc3b112e901e615f816700f103660db80d884a70b0412946558dde1bac16d86550e7523962a787530e523b9a44ec62f1389224e0d489c48bff026c0cb85ff0049223e0fc8b710aa5222e1168c0e910f0b146c243b386fa10f41d9447d850a083c01a8553066e11f2303c607166521fe1438e690d811c060af8dc4814f1c0405f8971220a029c47248739a4e16265c385888d53400c21f84450d5200ba426c62d11b11eee0168029053d1e9e3ef8a4510311dee2e88850853702fc14d86f5055e1cec753891083d302cc0f4476d8ea61caa3b4c821103220a408f8ad285570aac691473b853e00bc84686ee8c1318248b9460586ba181237fc48912991b9e2c88c3c8d9b304417c43db846a02d460882f704e20be20a8c14f02a2236a0cec19d0c4e38f436c419d833a23643138b330b6a1b0435f808f02e60f6c482419d8c4e19cc0ce8a268caf014c32b46058c0a15aa35cc0f91d0d1ace7048a748d63023c62546599c5e209a32bc73b117518ae3158dbc8c9b17842ef89f680f32d5403c43a1874248d2220c441109d163e40f8b8f1ca9143628688288a1f208c61584eb15be1a443aa87b1174e13ac25e83751dde0f0424f4361852a1cfa0f7c69d1ebe07ba135c04d1e8a122452d8360835f1bb413580a7814e1e8a090c1af02410d66519888084f708e413d82390b26040c0f68149128218141ac856a836716144ec81b312ed0b86170880689ff00a4052449d8b62208a1d2c6ff0749118636089ef0db50cc621f8b0f0a550b5e23d835d19ea087a153c59f088e2a9c3ce85150caa473212ec70314162aac32a825c84f7040c10c42338b2626c2106c03b13a5074e52a81d282e3232c80e82a6826f211c02a88148237046c26184c10e8d046e36186bf051217b43a340fb932a009202ac0fb00aa20ba031c4871bc901560b8811b026e09ec36187bb024e34841f4805502fe07dc1178afd0e6a1d0c031875d0ece285c5ef80f280c7348413d86c307d201540bf806303ee08bc57e87350e8e378c3ae877d1d8d05c603b882b04f61b0c1178afb03ee015413d86c31a420fa4352817f0a1608242308c4b026f0154690817f04f61b0c1f482d7046501560fb827b00a9018e13d81f700c6015602a8a9680c7018c13d8af51a821b0c69083e909861d1c3be8171093a2dba031c06308ba09ec07d86c31a420fa46a081ff026e0834093822d064e2bec2858c4a841b04dc27f8d210bc609ec3618d4115ea143a09bc24903fe1aec03b86691a42178c7b585391151018e03b813710fe11d4198827b0d8607dc0318c27041904de19880fb0cd234842f18d4104f62bd436184ff026e220c240850f80c6020c80b8171019635743bd40639a4209ec36183e91a822bd439a87470eba1df4031413789fe09ec57a8475026e1d643bb806380c605c227fc27b1c390cc613d80770d8634841f48d41092e130c37387431c3a0b5e13d83310d8505c613d81f704aa405c0d2817084571c1c27f832d0cbe3b4a09cc7070cb20cb207dc077105603ec11788290006207c13d8d410d862bec0fb8d2107d21d0c09c8948842721f42f1887681f7084c001827b03ee348436185cf045603ec2d78b4b02360b5c4a4820915f60c2c28781f70662309c439450f842634842e7822b01f616bc5a5811b0a1e0b5e38181ff044608b444e81ed0b2627e434c8657005e0b5c6ca450f9a4211742f0827b0d860fa4285894915f6312c185833183ee04e2115cb6f000608ac22b884c845709ec3618d2107d2084c285800300ee07dc19886e7045227f41048afb02fe1184625822b0e850cc622e82130a16000c03b833104f61b0c69083e9045227f457d817f08ae312a198c457111d0cb628786ec823701dc41540fb800601dc13d81f7023603ec5a5888b114a0cc436289490982130c0778743027308ac35240fb84261c0c00186d504f607dc32481390a1e03ec4eb84f9208a0cb428d84730839160e25e88768a1f0b545044331845e22ea08dc2130e060cc416b82d5005e1e744fc843f02350cc610987030dde14dc10987030daa09ec0fb84f90f3a195c82281e5088e146c29183190446082401a833108fa10760de86a48663084c001827b03ee0cdc1968139111622bc43484571aa90c362c98e128457127422d80cb202d084e18683e0827317340a58a5f04a501de09c80771a422d2c10980bf0b9e0cc411585e3112a31544434331817e1bf44e386490dda0b040549223053e052c20a85cc80ef01dc109c0030273))) (q (ReplayFast.packedGroup 6 0x2d842d081b509162d5411187fb01fe20b40ef807681ff142c41282af0dea20bc07f82618a1a207a07fc2af0916010c1bb847708e60f3401a831101fd08f6285811f103202d440d823d055e26fc414423d904a206c00a850b023e206410e882d096e132c40f8003105e3bcc414859d053a08f4644826110450a76412882d000620bc40c80b50ff605ac4b58e6911b909864d482c71372098210ec50b02ae087411f90ef057e20a440d811f14a50a464f6881a8463055c11f82bf223d0876285811f1fb5055e40e804d0066207c0f084530e7a2ce440e804d103e00cc0f0873d043a055c410882d055e28dc01886f50cfe20ba0abc5970b42055a10ec81d00660784416823f12d2370c6bf42158a961aec33482152146000c1d542159036178c334850b103200cc40e86bb0b62207c001872304621f7c0c18a8083bf02fc4108003103e00cc40e81df104507be232860683cf000c40f80bf104200cc40e81df9e7e16c441441c79582144435f86c318b60f8c78a41af8c9e244448a8a7a819339242b88743019235720bac43f088a1c6c8df894112da028405e89a502e90666144916c832b11ec01a8334830b1fbc56f87f082c302cc28940778066207403c882f00ee205c0ff86bb08ee121416089c282bb132c14840c38d22271203cc81902ba01e424481ff0185057605f8a890a7201e437f88291376209a082c4ed0e55029e6c781f280f300cc40e406589d6380492b8c2b093e0dd45ae4033814e208c032815d020a207c22e825b102e14fc05380bf105e00cc5a580791c8221cc42b410582ba14fc053810482bf073c49940c1862a375203cc0c100f208ec019902504da3a5440d415d88ba013440f803300ca02fc2e4882e81bb458c6c240338182117403280bf105e00cc026881f01ba14e42759160821f058c93b410596963bb206ec45d01820194019804d103e12f403c881b250e208a060c06501821c6405380bf0d76041406e8979214503760828065014e117405f882f021e316440b825b01b9043e407880908ba019405f882f14c612f440f825b10e6205a082c0a7018201e403281c7123d030622e8105021e030440f4105814e117403280bf105e043c40f804d04b6041440b87fb0482316434683a881871c5449840a7814e207c229807900ca02fc417853709d6447a053c45d033101e622e80a703be1aec032848d017e029c03c894d08ba030c087c7fb134e2062053c065014e1aec22e8065017e123406187fb0d76117403280bf091a030c0ae810f2252205c0af8065017e20bc50f88510bc61b020afc065017e20bc50f8856821f1aec22e8065017e1234061815d0e3210dc0878617102d0576032845d04b6029c06e410f817e36a476540dd903e1ba441440c393261a22053c7151b5501960328821014e079a032c30f00ca3ed42bc88210006207c061882908ba123c2ca849c814f085441280650006207c410886110360c3c032811f0006207c2298821098e029c783859508d2119c01a833701ba131c0c240dd802637fc77f40a7814e030c18780650006207c2298821098e11742a3853914ce11a42338035066e086c6e2821f1bfe008c0af81950b9a3ac41e88e1f021d029e06e853900ca037432e865b005e0b6c22e830f0a8e029c4108a671616098c38080c502c10376061830f00ca029c08f8003103e114c41084c708d200d406e823d043a040c28980b502b903760328003103e114c41084c7061e11a401a8467066e030c35d8215023e004c06e86e5203e3c1c29e8abf118106162888421147a2e9a06ec55b0f5e1cec49c8411082e0ebc1d685950d5e1844471821a81870c3c10a80650dfa2ab406e859b002615e406186551556061458580a91c120a7437681af08864314324816907ea002471640c3861e019406e859b0af2030a0c2c6fd155619542cd89010f4610f47ad40dd80ca117454680dd16960e9a06ec065061e1bf441084c7138e192437680a912023e3c4e3840f082a1bf432486ed155a173406e8547030a3bdc05381ee8a1f207c5b28820861f0194001881f1042117422984c71799085629b80650a7e2d2c001882108ba3a820aec8570b622142032c45d00ca05740efc199103d0576410882f09c20194363853700c9018603f806080cb019441084c702ba055c40f415d88ba01340ae821503bd0576187845d10462084263815d04b6438c87788f6861f0194410882f08ba0c3c40f825b22c626a2187c4c702af208c552881a80cb2084417845d0a1e013440f84e100ca2cec40b845d0a1e013440f8821105e35ac136870b098e141c03284e1210e1fec36e854705820dfc132815f00963712032c45d0a1e0134280882102ae18d42cd882f103e138426389550e2e0c9c40b86d90dba18741608bab03d6079435f8d6b0b9e09b434b8065088610f41878df1005d019635f85cf0d2e110c21e8025005e0194055470b9042143c22e882f009a207c27086c78a72458231ac45d0d761b1a287c537074a20821d5c5b1103d0e96263853f0a0d055e0ab90870a1e20bc1d283ab0a7e2084263874c8a1f0e9435d850f21460eae410882f08ba0eac12d881f09c2168426381ed0e2e2e845d5450fa10e055a1d5c817104230940abc3a508ba20841d5804d02ae08543fd43ab874a208440f83ab21de127441443ab8b421aec3fd8a370e46) (q (ReplayFast.packedGroup 6 0x2c437d88191e8602d452384b9096a2aec28b8c1107b60bdc17c826d0da6173c1668625034a16d2058c8290006207c3cb8385104e117435280b110461a9c444872f063e1ca4472837881633c8c34590e280e3000c5c78071105a02c435240719042000c40f811f171e01a625b849f077201a202fc0030daa206c063850b171e02bc334870300be1874038819b141101c65f380270fa6190c1b985730d4a03442c68e1680bf031c057870300062e3c40d8021104e207c06d814700e201ec47488250c9e097440b805f105a26646df405f80be130c13f84a309420ef41dd84dd0de20b0412a825703f6053c46d41478006207c1dc8147105a177c2d941479b7e173c2d940db84ba205c0a680db105a38dc058892304da094a06dc14d0bc216d2038c7350f7a02bc00180c7171e142c40d881f0042209c22e88e9104a097440b807114f6248c35d8e370162137416084db04da2782038c0af1036031c47488250c9e1c0c196882d0e06193c4bb825d00e21bac05482dd0d82146c22740af818e206c0108827105202bc893882d15ea000c40f89e70986130406d80710e0e147440c81b10de6326c60a82db120a00bc1fc8c11065e236206dc5d30c3a197c33086711fea00bc212849118222062057c81b0006031c5c78021104e36fc71b85cf04da1be405789b31626374a057c6f9006220ac40c8f43163e209452e81c901b619c463b8421084a304403d80af1a020bd429882c11e5a1e7206dc6f90c3a2f9c37586ed05b21374160881706d6054452488da81633dbc79090e280d3093c5714021804214fc412811f1042000c40f8031105614e4411879712a202c41ba8069162220647a180b51686036c3698a3104da1b3441440db8b9e17dc2a88829140e406a063c031092900860108078817f438c5ca4021890e206c1b9802100062e3c40f888512a200ca03bc0df1916083a019c5730356385a010c0c7024e000c40f8031006620a403b8b11103202fc24382471042047c3e480b518f602c4136851704e2300c40b86d30042173c0c78a450ff606b467d8b52817f00cc41480770006207c40d853f104a02fc2e78dbf1b36208205fcb11103207445148a5910421fec37c8df480ef00cc4148003103e20b453185e3096e2084243881b171e003c511807700f314fc412407786e625443a9888511b501c619682d9036100ce001881f0066121c034860b1ede1bdc26488190ff61f5c40b40699042014e416804d95c6010e2f6824e8067206c33480310006207c24a850b0e0600cc26e84e9150e20941b981ab0b1900ce0018b8f0a7e447a018c043105e000c40f80bf104200c4416807900a6209441181e71b36206a018c043105e1bd4019804d09161ad4157882900f2208c02980710fbe00c458885c30d06209a018c6f5048200c46fa82fd053501361578829008620bc05f882100a62094038804d0fbd010e0298147105a0abc41481e110421b5402183cb103d010e0a3882d00f2208c01980710fbe01a40218077091611cc1ab83a10ff6090452c86b70b9e036a03bc147105a0abc41481e100ed051e03c803300a6209435d9107028e055c38a8dab0306059c2a2826a8307055c029882500f21aec88387151b56206c0198489028e19d43ec858e82cf207c27580710fbe014c412807902ae1aec88387151b56343c40d415780f200cc02988250d76441c0a3807102ae206c245859b0a061adc12085451d39055e4108053104a01c43ef80ff86e6103470040798066014c41280710fbe055c4178b5510360dcc0c181670ff6014c01980ff02ae20bc41688250dfe01e40db826082cf01c4029803302ae2d5440d882506e61f7c417816710521bfc0c1c11f1c01059e029803302ae20bc4128ef310420d0c1d141578066059c05f88210006207c0298d9b104903fe0198053104a01c43ef86bb055e0784414882116aa0136332881a8067207401981e100a6013408f815701fe20620abc053103a00cc41681e1009a207c39e84531ff62f3207fc8210e7a291a03bc66910421da43868b690701014e03b881d00660784416805301fe1fec421848f0b8503fe03b881d00660784029882d00d2143a03bc05300ee20a40ab87fb030614dc41180ff104206d419b8f44836b01c43ef85e317c903fe03b805302ae060c29b853f01fd060e3fd882900e21f7c416870d16d2209c5f582ec82af14dc029823b00e20caa07fc8291046178c4138a2b15c60fea029c537103201dc29f882900e21f7c02986a7148901de157882d0066207429b853f028d01c603b81571042047c07f8829055e43bc4168819016a144c25b881f0a7e14dc03840ff80ee14fc07f882d036a206c0c18b610dea20bc0ab866922b1060e0ab882100ee03fc416879b1032077c3fd818300621bd440b8b7d105d077e40e807701fe20b43cd881902ae27cc39e825b1ef2205a0dac157104201dc07f882d0f36206405a811f137d03fe3348157104201dc07f8823036a08546f4882f13f62d7c02941b58066207435d8157057e2d8411f81df0e45059e5aa881a82af01dc2c581e1006620744ba848912ce1fec40c8997105203fc46f882281ff14dc03bc15700ee20840f080bf0912369435d90a302ce15fc03c87fa80ef2094285821d00ee43bc414811f01fe20b40348b8f046103fe25b8ef307f501de0ab823d057e) (ReplayFast.packedGroup 6 0x181e8b185ff9b0a20ba2efc0c1105d16ee2dd86d31806011c2aec55d08f516ee2dd86d305ae38dc2e788230a9e0cdc1d044079072101c53645d388ae231445f88ad20661744446816706760bf446d45c98b9221546d088568b9313ac6c28bcb1d36368442045bb8b761b4c616843b07de20bc59b84dd0182103c496837f0b8720a465f88268b771b4c36783531332011c2c545b79042458c4b742bf857e33d22d5cc03008e087c10d80f9048d16a62a28f908b431b3c4cc83528b3b215c51d88508b370f1c82443ed8b2e319c208840d07da3d922cbc47708f614741f6840e8b2b300c6358d148b1f1b2c3678197081e2b0c206458b818e11da1dfc3cd081d0c1605e83051e6d05062dd85b50c6e0efa09fc13f0282167c00a43958a8e15141ca457f8a8a151c1fd4579879a48122adc62f1099153629d853d095d14b636c8a430a2110be2178a050cf218bc53184cd0996240c28dc1790d81144e036840c8a1f0f341ed840e8a1b0a5c14c8f508a131d2c0e9450380aa205a0f7c1ef0a9d1406036841089ff115c6ea86911c0a2f9c4a944f988ba0e1431086db147e3edc2e8854f0fa224dc71e8c7f034a2f0227bce9911b513d61a986ce89e714dc34584f31d2e319c41790b921ba13746ea840c89e7008461c44d98ff608bc19a44b58b6e2312258c405145d078e2c981e30d3112be1fd840c89571a4427d441781761b8a186c71b087e105c38e91dc843b1c6c10e41bb83ca06ec34e42b78e360fe405d83a284c710fc1ed8530837f164c38d81ed017626c415b41438e36164c0f6830d002a27ac0df814283271b4c0c9847a822b164c4f58699038206ec13140cf944e30ac08a80ce89531b6426e840c8297052c69a44a3834a234224bc593092d12763908d90892f040c16a856a892b262405141c789c2071a1dbc3b7081d086610c821b0096124e1348a7501a9124601480d50771123e20790cb082112365ec8a9d1a661032245cb050f76103222dc45b0e85122642b877b10a9121638189d688f3169443e4465974e2202222c4b5088907a62eb85d5016607a44828c7c831b10bc0c683e1177e1b543cb836f02b2435c32281ad1c69113e6b88f8686e318cc1b8444d850e2412222c4b9182101a622b8068886f19cc1f1867683b3331442541d383a60762219c6a31db10586266816080bf161c02f41db89ca076a0cec5d30339109624b8508800b125c0024007892e001a1eac49707a9108624b8500882312bc40f440f8952207a206c4ab103d0fee81a881e80db01b440f407380e6207a1e3c3c7103d0fe627b881e87b713cc40f43cd879a207a1e2c3c5103d0f3e1e7881e87930f2440f43d1897a246a02fc23900bd002e29c800a87971aec22643bb84fa497207dc48701f508de11b89d087731cfc27f43b38b0a0eca153c705054d0eb638388fa865714dc19543ab890e13d21d4c003105d0aa682082a884833d0419641098962207a020c0250082250c2968108806300c412043a7806211e21d1c0310dbd0e860188e2a873700c478f42478062091a1bcc0310e3d0dde01887f486cb00c442c435380621c92196c0311175090e0188242848b00c412242a9806222ca110c0311151042e01885a881471a44395407986ea01e474c4097912e22d425b928480af3904571883880a70aa435f40038216015c29c8003103e014c411405780ae208203cc1ab0c81015e32480570e061bb202bc0790a721c0c19682c106a6248472d80570006207c1b28097090e0e6a04bc0310006207c22b84470e0614d42958cb301463d543ce8097123a3d7c12385cf1046374c54a822080af000c40f8057052300c47a1882a80af115c41188190362205c40d82f506e60a4402b8573111a13a40198a2316e90d4e324870309f21baa1a6c03109250cb6381864906590cd6018882a86232d2c18843338b6a0cbe3f888a514b2203218ac46708d200e461041878b5621aa06ac0d5030d07163f181c510a90c4657186c1100e0a14427430f89da23aa0f7c75303dd0b5e1a182d6845308a468f42fd8c4a36f217bc0ed14b2222c103808b06c50b5e23d82d706ba15a491a429b850a08a44f486c1099a132c2f08c23120a0b1c14d40cf822e033c0008a0285db10cc288818d09b10b6e5608b4313ed0b667338f4882df0b146f382f10eb624140b78c4485ab0d0c2b0904c857f0d747c542bb869a2362157c72906950a7664786d285371d0427388d884e30a5410f821b04720422135c5e1192d0986114801705062f7401e820f0d4607e42358469068e0ce404488fd05f21d8c0e880f284b72f8401e854d0f25095e6a8846a84ab0f8c65c42538d623e4c1f28b6c8483087c10d8103048d08fe0fc8e1681b70aec06d423d857643ca11dc57316ea35cc70b42339c6e36fc24385ff08ed08c63f98984843b07b41194215888e164434b41e79f1230ac4e28d9083c31c6c21f8445005e25040d382d503ca453a0c1c183016d077e0f68239062506de2f68904836b0d4c879419b98561c9a0c7c78103a9060e399876082cf2f9c199415793ae23ec484415193121f943bf414d910227a4425414789ba1a045ac40db88e611dc1ab90ea80bf07b4189896d1c26028437140218042017c2438071823e20844138071016320a40018b8f103e209c0588653105902c641480311056000c40f88270daa))))) (q (q (q (ReplayFast.packedGroup 6 0x180c29c84df0166090c4958d9b10e1090e53988688167137c45b88af10ce375431b8bbf01660dac348877f0e9e0a04369890d06ba3234119c1f90e61084606e81ef0132228444b8e5710c503760fa801f035e180c0118099119e0374369826d121a0d7423d8035041e037c373823283eb07d404c801f035e008c30186d304da20543fe82c514ee201a0fac099003e008c403881503de07d427085391cf21b620fac099004607bc405881501ba39e440688e91002090c1608d9083df14dc00f41af8132007c4178353174a3c8c0d782c50422101a0d7c839107e21043108a6f0db213742c740a38586275200fc0230146007c0c6c0bf07c1052637b81ae81630f8426f8148814b039c2a9401f9046028c052802303ea06341c280b10042007a058c0a307c23c8422e88270d4e07bc41240a58132028c052818d10423c8429f80b083eb07d405141e985060d8a0c6c335103202940118099119e028c4108f211052052640d80c587c202cc3cb8a73018902ce05984b9139503161f08bbf137e06341b781e902b1029604c811e814720bc0118099014602941c282b3029236146ea80c5054a2e4c41842a5835a1b5c5e5879708ae2f9c15242b3804602640518b3d015713741708441227e1034162876e814720bc051809901562082152c74f0f520a9470282b1989a33da152c325094902ae04c80231b0a37540d686d7049202941c287fb08ae2be46268989004e1f4c05585af09920d4c3348cf70c7d02ae7d9882708ae13fc1de84a48147026405280dd0156028c0c8424381ba008c121890d054a0d5c23d8c671d1a122a121c3b900da0992051c0a5070a1b6441386210c6e206422e86bb01461ecc3dc8e6b05d9037626483530bee037436941918132208206ec2a3121902ae01184dd081a01b41dc890d06ae051a052c82f014a02ac06e40c58566213a052c0a50156064404c80230bee1b4c55b8e21074102960558099018e0292055c1910132008c12185f70da6243415282a3084220bc1518d851baa0b0430e858b018e03146338e6f08e602ac51c83f110da14fc0b190aa85470f242bf841084870cd441780990b1600d404c80230486031c2398337119e36146ea86d7035a1fec41188191042209c6ce84ab10362efc31b854f13ee12e44e642438132162c04c80230467031c63385a108e5064604c80c706a6008c23b84730d96064428288e6829313ac194409d80da25ea04dcc4d11b5026604e8e371b7e1be404d8999013205242438ce88293027404d8dbf1c6e2a6c2ae409b813a08cc04e8dbf0b9e38dc0a488e70bfa026c4118a1b0a9d052604e8dbf1c6e1be40a4897b0c1a026401082de8293027437c8dbf09fa185456482be81b7306c207409d813a121c06d870f088e32cc29a80991995036e41780230486052404e848701ba007e23b8c67003e026c1518e8d01b5007e601876b003e036a121c149013a121c011847718ce104420683cd09ba0fe401790db06fe29d20a4c09d090e008c2ef847308ee319c2d0409d813a03ee3878f1d22c620bc36e84dd1b0a163a04ec2430292027441780dd121a361441480fb07ae09242d78dd5035a0ac42ad409d8046090c0a486bb18061b3c4178d8522c601ec285845d05ae20a423b8529013a017422b8dd509d612842ad8c730f1a136a16bcc671b0a0b0413242438bbe05220c8cac9061105260a48539004606441bf882f167a1374206840f18ce0d9a0c8c1490d9e300c0c8882f167a13742068595081d0646280806d14723d942064149804611140a44095813602542d0847a82930b5c011801504861b3c36983ed12f6183c2468c6700da16e423d91630a3a0d542b18569081e0f4c0168191029220bc4148cbf22c9123620685a11ec90b5e01182d7088b0dfc1c9d1630b8620ba1bfc90d07da249c677880508210b5e01186cf05ae1b4a1a7c4a3126d0b5e40d83ed0c2a062c2e7837f104e208c417854f0db6263c19d85510c72307407388da857f0fcc0108cb285672284162883885631e2c2c04135918a0b1442040fb9e6a21c407bc36f09d22bda057cd851189008e011826d052203dc1f08f6f015e20644108829016a0be408f8a4708ae2aec22240af81ee3dbc0118cf505661be46df83f301f602bc65940f7804633d415080f71bea04d41a982b10c12181c1e442b1826a008c150916304da0cd415f85b70562228215fc13501ee008c67a82a10792123c2c5413581ee008c15091630bfe33d415083c9091e04d207bc0230542458c136833501ee20844d482b194ee2172052c0a508ed03de01180fb185a03da07dc2b3056203ea07bc0230542458c07b921920bd03de0118cf5057e0a8407b8aa9026b11ec2cb8cf281ef1724438885d0ba6211a011c0f7004616ec2d58021047903de0118c03008e1b4c2fb8df50b7612341a94023804638dc03885ba804716ec01184f505ae03dc631847708f60d3c1c9821f0436091c07c81350afa152227ac48d09e916862088bd90819123624384768877115c6c284eb0582128402e826487730ee427a4049a1b236148a084408047008c023815b00910ee64cc86d282b716843c84023804616ec24380a5185a177a052c48f091a11ca011c79108763c742dd8487047a011c07d80090046056c4cd83b9014a001401683d30a8611cc207833709ba43e2308c457223d) (q (ReplayFast.packedGroup 6 0x1a9406882331356202a068c0d1022d008e03d801b0cfa008a072c72b05ee385c3ea81e91ae5025623f82b080f720a400d862700f6065404a853f11450256317862d0c4e14fc60f82a908a203e4395825b06c501ee4118829032a006c0118011070a142c3c885cf11ce01ec317862d0e56114c06283490976155409d846c80470a843c88c030c0201b40728a7516160f6c017401b80460044285801f003620bc04a83650cae451204ac09510a22b5c536883a812b0e146bb809510aa12240794095812a21ec406883f1d36233c13786dd09d602761728a6c812b35dc2e881c48037006c41740938cf22a2c0e780f08037008c00d8093003e11e4244844b0d921cac04a81c9114902562e883631d36090404240938036007c23c84890046142c35d88b9114e04d42ee85db1172229c42084510dba1a9427781fb14da024c04e401b80460044285801f012a07fc0e2885510f6229441f8e9b08a2112c4468b8711b209043b28085021a006c1a48d2d029215520e2c1c50393431c65f41c5870a03ce31086d90e5e19c41fe83df08621ecc3e885c90f560f6204ac023003e215c45c887d114e3fc442081350dba1a9427781fb0a9e29b4049c3410a4100f67e2803d06ca0cb41108e5d06ed00f65ad8093065e18841288673038a073c2bd84630129008e008850b003e008c0bb803d117e23142e888ac807b008c35d801f0a1600440bb833511e2233c23c8489070a07240ec88a515ae175c2ea844b0d921dfc46c872b1a562f7401e87650f66083c0fc8431176203ca0ecc4510bce179412d844b0e11072622888b9114e17742ed8c4d1346096c4fb87bf031713ac2554177849205dc19a4187989a3a7c04a4177905e02c40bb884b10aa21443ff84510d4a16740fc80ef012905de0588385104605dc04984510ce619c40e48d2d0421024e049887a82ef14cc60e88cf01f333ec228862f0c5a118c2ad874f04ae00f419f40b190ae21f44538fc5101e049c4678cc5130200ec1a087931b3a08cc10088f30f0a155a011c7910542007c56480f90b9e02c41248011003e008c42a885710a2214c0ec859d1a2603340bb809480470e1401190b91592173c285818705820b1c708818b004a0f5c40e84510ce208460b388ee830f42e4285881d0ce219cc6978d2d039223ba011cac90b9e0a8445380230aa102c63c8801f15920a8405880f9917e23144568a3b0047037c0118d6c8163007c05885c30582384491c8230818b1ecc0c340b195920a8400f80231ada124c07c80c1015715041fd4011905e004405588490a72007c42588570a161aec42880b1018a20c41088b87068e11446938a411baa23645f0872b0f1a135c1b1842a8423215c00f884b0dae156c0fac45106d622344ff40c590a202c4062824910ae18b444e40c591d232b2058c01f10960d1c42b84511a4e2f8436d862f016102ae0088539018a20a4163801f0156065400f881b10463fcc1a38d2717c207be39581af86c609da0cac01f1039064e1fc802e815718b4395881d1046206c7f9834717c202aa062c0110a7203120c8ccc90ced061e1b181658862304433c40c5803e20a4062881c82932a2c07840c59046031440d40e5881e0f241e7890d004a12bc036876a81bb059403740118022209a062c347131e1b242288be101631cac055c36313c90046417801122fe20a204ec87d0b923fc422a8fae8127169443b88030aa203bc0738094809321f404988a680230cd4417801f013a004406080491f523eac4678567217242ec86e84dd01621b4c48683d7015621a491388ae8157349c364874f11b20894055890510ce2f74059ce99046502ae31080aa8163144c4bd409d905e004402490b90542486416082651baa026604e8790809314dc008c2490a16007c35d8011066a235c13380b101320124229809381261a940c38947040a303204cc8d7119e0262058c33511ae099c42888a510ca229c43b8ad718ee112c055c6c904c208943bf4099812612240c38479128e0d1c0bf8faf08a20fa412d87be8127154407780e70126025443489e510f5025651f8cbf0c4238f41a74093812621f2024c87b1b4221f2011c25f00963342008c01f10460a8436985cf0a9e154400880df018235b48a983ef003e383412f84ae803f0cd440c801f0a72007c0248023121613ca011c0230092026404a80ab01621a1c1f040b187c210a45ca40ab8322008c02488cf0162012404a8099029220a204ac01f0a72012404a809900e100860108472812b012404a8f210046233c40d83e109be03144144095803e14e404c801f009214dc44b88631e42226c49488e880930264024884f10ba007c0f788530a7246e442a4049803e06bc30180b300920d6c0c986e6809302cc0fa801f035e19a40f780230132233c04a8049114221c44238c4711f222dc1378127178627f429c88bf089e0dc43a780270e621e1c05a80e503aa0be2024c099003e14e40244095816607d400f81af0c0607bc0118099119e152c369826d156e02ac4388847188e23e445b89fd024e0a7429c80950b4222fc012805d089e0dc40b682590e9e032c6ae40ab804602640f781f50166007c0d786030da609b446780ab179620f441985bf06e623a41b5863b047502ce0fa801f035e180c01188cf01660d6c2c88194816703740fa81af03de008c467801f0422) (ReplayFast.packedGroup 6 0x1afc26184c118da1d0c3d087470f0e1dcc46e80c4823317bc50685ed0e8e1e1c3a187a10ee603160768cd303ae04b408c800116920d2c2a9400d8012230c3a387870aa604bc19b800d018a003c43740c58b0a111c062418d811a023c107418b817a02b20c3ca630bc61b040478f35195e16c426081870e120a3a0c3c17d039a155433c8133071228620c1c18b02b505de047855114ae0d120b2c585090e403400986e30766339c4da415b88ae36146ea8d57035a278a058c335016220720acc6db035244aa058c7fb045e208c3fd80b101f5052e5178a271b2206a467b4149989a00744fb87b711fa10d419d836d071504ee6158c6d02461a8c393822f15f904d667b8032825331b45068726814b116400e89f70f4a23f41a580a4824739d46158c6d189a33dc393803301da08b46cb4117897a27c2086c45106e632dc19c81ab11b502c62318c6d08ea3bbc05889f681731c6c51681ed0a2a173c584861d1e2e02e423040ad853202b207dc009105903be41b856a81af139c31b86d8803f18dc4e24009803e182c00440ada40a0c5a00fc009003e39f405640c5890e0ed2056c01f0012035c0c6401f803e20ba04dc30308dd026665f86210582052c49b40938fd61fc451f86210fa21cbc2e8898709c2281446a4085877e1034039802e803f021400f9158810b007c08f853f2285007e0048483003e36d4004401f9052021400f882f1046209c7f986a70ff62dbc0c3408585560022030c183046d01462a788a6803f007c0048db50bbd013e3978822803f00243898b131b6a1b2c24186cf032e402c156848f1e05002602880090ff6007c1f08b650329007e41080090df2013c79180510d9e09b487187fb003e186440e404f803e013c40e801f00121b540de83e100c22082027c05100121b5400f804f010a438c20e40858df21322027c05100121fec1f086d5003e06f40278f1d1ba5013e40e804f10461a9c937407f848e0862030c4b300c1014640c800900a22044049807f0109024e00480511022208203fc00900a2204403f4061863611a2028c05100c220644108085823e291a03fc3e1003e1cdc40e4061832a0024028873707c1014600486f91bea208c40c800907c206546168051102e36fc2e7850b00c20214229891708d220a44468467124a335c1a0807f1ee623f40e780c50cf20ffc339408580120f840ca8453185a014440b8dbf0b9e142c0ff84bf097620a441388f50c4632ac39783410109018600483e1032a30b402888171b7e173c28581ff09ba0184229891708ce24941a088291c7a209c042c88d147632643b187b30862024a030c00907c206542298c2d0df2014440b8dbf03fe12fc25d91b70d9e0fcc1368531015a0a4444682f91052209c0e881cf19c228ea028c6f9024500f625984e108a6100c07c8467093e1a44276832116b90026417881900a2021401e85af0cd2002400f881d08a6208427084b3080616b4030408580a214e419a882f00a216bc07d810d010a458c40c917b131e209431e88d9102e1de404c87fa810b2064028810d003e002407d88cf1042207408b8825058e1fec744874f11b2208c04d846316fe2ffc35280ef010a08ca08bc6dd09ba15142a384ae821b14fc02840fb807a014407d8b3d0012404a07dc5f70f2103e6262859880c312cc270830f0eb6114c03040f3909e46e44294051905e0024028811f22c1014629b805081632f3c3528c2108d608142a9405180a220ba030c46900c2335a042c3410aa501d644c8adf112d014603a885110aa0024427801f1096021401e86690dba1b6431b869108a22e9c3528b6311b227140fd81f50d560ec4028851680eb208c0428075032a00f4334801f104e377c3488ff316c602c44f280c1816a0ec428b40858012047a01ec335007a00241a98ba50109026e487902e810b20640428075032a20a44118009105e026c27384270859026e08f86e11bbe0b1c0f7408590520654411882f0c5e18b403a80850bce1794335855b120e2f4c28c4085801220bc01e83531bea233c07c87fa80eb0024410403d807a0cd2024c0490e5d00f601e8009071d012669d87d0807b00241a98f23013600241a9882f003e01243c886d104da24fc4678075105e0af401e892f08a22fcc04240b189ca1774040c49513ed012604d8009105e007c2e78ac90182020201ec82f057a092401e812700920e1439c8176810309243fd8819104601240bb83810161012622880810d1e01245b18bf302b229c2060c0090542056a04dc009105e007c81f409983ee09bc62789fc810b00ec094820e809f114c25f9020804739e46ea40198c3a0854027400981f60022008c07307f21032004c0090a720042004c819072620bc008801f0032008c0608008804742e440e8825105245842288e9909de1b2404d87fa80130a8404c879104ca29d40048cd0803314dc00840098c1a26447f3800907a60422008c82f066a00648bd88231032006411a8829032a00441c2850b0c5e18b439587b322c6021471a8a0f02c9006e21b81908033092400d8019004614fc4298571185601ee44986da804714fc5fe4019803620a403d819500460064404853f11463a64228844b0d92026a078c2330d490066011819500f620a400d8011070a142c29f845108961b24013872b0e9e1dcc3d981af00322f8421883411762))) (q (ReplayFast.packedGroup 6 0x8c462409598da178c53189b713161b0452b80e7011e116c3584023804600de01b8afd0d46048a01bcc6d0335008e22e850b1162178c53186c102ee22c401b88b6803f012400f80b1004602544178669024e142c22e80b9018a1ffc02a824d10622154008857f081a13741ed86dd021e00ba062c155185639d40cd802705121e1c1e186c2817330ac73a8d4302aa038409487fe812b00344124023905e008c024813b0ff5024e045827f1275022e815819a8047008c00f81ed0e360124006880b00aa022c41e80110afe3c5c20684110a4a0f6c1e488c68117012400688b70046007c2d786690172056c433402380922d2c006850b0162117404586bf0aa2295c360817d0d62008c40a824d117d008e61581290045022e024800d0162117440588af0a160932024c009001a22d44658813003e049c0588e7518560124049885b0116230c4d5823f01c9022e004885b0b5e204c334808b185639d409a408b83f2039c6d68229040e15442a9808b24d9024e0048127116a232c73a80490126230c2d389af012a1b62049c0090b5e22d46158e75024e19a402c835f0eaa1d3c3e687711c2e034407387d50aa60f9c78985f280b3121c28a900d1e2d012600488b51196407445e81710db2257c3c58c2b0e9e1dc46ea80cf19ed007e3fd8059003e003428580b108ba31b406288b70ff203b46a2898b0092217414289e908fa081c0c684870d46312c43889510291012645b87f901da262c4628a590b9e015442385af08ba0124049801102160412024c0ed131636dc6a28c6d08ae283435289f700921f3c4a88640818b003400f80590ff6031409d88b123261fba062c00d016203144128c2b1cea19a4636811901da365c0cd411998da1f8c4f487270e56063c0cc41058e363c5c34b8699087e339a062c13b05d219a4636805508ba1fbc41e80ed1a8a334c062809310ce365c48287832441031608c80c481c304144fb80a7851224ea049c71b002237cc03183db0cf600ba035c3730b19016600f850b016211740358058810327dc4ef877701c101ae5a58a59049a1fc202ccb4b001a2054405880d0fba3b8c2b886d90666044c08887ad0d8224d436d824b080101264748e99111d007e004800d116a232c34287f7102602c48cb85531cea30ac024801f118612042d3856f12ca26ac18f81f301ca271200fc0090b5e22d43fb86850aa60f9c6158e75102619a400f885b0eaa1f342f981cb1cd2367402c8132803f002440987f70d0a154c1f385af0cd2007c174820b001222d461587f70aa601ac053886e80d70cdc22e8385090e223c009831d063e138c57c8383167e0efa00fc01f17a22f1a024c009116a232c73a901d14a205c2006c823001a1fec1f080b108ba012407d88df0b620934410806b02722062035c22b10a9012602480fb001a01ac414404981f60034058850b0ff6117402a824d009220a2035c3e100062d2c1888ae3139e357a024c00304ba20fa00fc27917d10036417800d0ff602c404080fb0342012400f889500aa3504049401f81621fec006808101f6007c53185e30d820a346a088df024e1174035923f0e8e24143c381d30ab619ca035c5e303890126334845d072e298c03584cb099a35044c3801d0f62012441341c59f2632d433c862f0c5a1422035c24d104d007e07d8081001a19a43fd8c591a820684035801f112a024e41d8b03130e024a0bdd0711c961afa049c8950a823edc34886dd0a8e0b041fd826504da392c361401f83421fec00680fb1a820204058845d11be178c53181c90d821ac4049801f232610ba049c0b108ba0e140bd406b801206843fd800d01f619a4058845d202201ac28384cb0126229427c8bc48127261c5818d41012603b4669877e834303ec040800d0ff6142c29f80091a8219a4058845d20224094283828d0d623e4c1f286710a9e2b5a01bc0551e6a237c01b4081801a03ec0cb87fb1a82283422b84eb0101065e2f489c8806f13ac0618d84801b20bc411800d032e1fec07d81a10a7e02c422e8b4b006d06863fd853f0a1602c422e8b4b0d820a140e240878012216c42290cf03ee29b45e58711034210243c08d6303a900de46e86bf109e132c0d6400d904600340cb87fb01f602c422e8037010e48fc0d64087904220a407d80b10322142c22e80870d7d003600480b1032e1fec00688ab114e1fb40e68037001222544558fb70d820a2c14686bf0d22132c8ec89f7144231a4563877e839b00243f688ab08ba142c0b28865006e1afc360828b051a094a00fcaf10aa1003600681970ff602c422e801f006e06b40e4d23f1a8a1faa0d6c6c10d7e31b40d686b082f71b0435f8c6d02f62f943f5923f035b26a44fd81ad0f1105ee04783e50d621d0c27287a117da0aba00fc009001a0c9c7e686d90d221b7400482e90a7e007c45e400d832e1fec00680090162142c3fd845d1186093429f88b8801b02c422e800d006e1afc285808782ee1b0201bc53f16950036004816505d21fdc342886f006e15445a4817b04aa003201bc0371496003c0434197904620bc07d81970ff507161268854832f31b450681c50d7e13040cb86ef1ba907162ec8196835f37546c286d7104206a657184b70b9e14b20cbc56d032b115c2758dd513121a444f141918b0e173c5a586471db904be0c189f6825b13ec6a386ac818b) (q (ReplayFast.packedGroup 6 0x202c3fe8eb910020b243f28373185623643aa88850f6e10d41c5833913fd021e29c80fe806f008c0058037010e0464091810f016204e4137809d1795021e89480871006202c3ff87fd1d720b1472c86c1059238e40a8408780aa44a4418883d106a1f9461586c1171201b60bf8226806f00dc08c81c516de02c201bc71b03b2164422385031006202c3fe8eb91eba0b240a8826b101a03e405d83f90a61008e19a802300160764658845d0a1600dc45b80e5102a217443882850d86015446e83e90a7222fc22783710bc2312c1668e58806f008c00581d9196200dc29c808700da202c4008ee311d1021e07680cf02e223a2036c539196201b422e850b0a9619a40438867115e1fbc4298c9313d223741f48a011895021e7ec8115022604447ac8086822b289c043c01710a901b629c80870c2601b48ff840c810f00442a6853d0a7613741ed83fb0db200bc246861d03c500de011800b03b232c422e850b0a9619a401b81190ffe1ff489491830d820b1417a83e91cb205bc1794037810e03fc2d78036810f03b409180cf016204e404381d705921c4461589fd02560e3201bc0551062005c41e402383b2002c658803701ca03b40eb8a2f004500de00581d91962142c3348115028e00dc40a880b0ffa20043ee82c900d730ac035403799620154423803701fd051e38d8011028e00bc0f2818b240a184c29e824506320c4c2868f270a4e147c1ae83f7078e12ba0a3c43f07b61c742078613078a0c3201bccb10a1619a401b8055107a20cc3f08c2b06e6003c2c6863d18a61b6a08ac00b03b232c429c80ad026e03fc3fd40ad83da087438d8f27022a184c05e8263015903fe02a917c81f317d408240ef9926039e0c180778c9a27244fb400b83b214dc005403d8a061fea005c00b007a039c07288a1036e20544f4885c807b00f400581d90a9619a417480e7116e220c07288a1036e20543fc8c4708ea1afc361818104da0bec03b88bf02ba1a947c4864d120a2f3c5098783199d039e41080fb001603060ed881c807b0cd4005803d1106479407240778cd216bc6f183e307ce144423384dd08a602a201ec8210cd20764005803d0a9601dc0ed80ed024629840c681c5149a03e406040779006043c425814d1f422c0c14d84cb1bc602d443f403d9042002c03b881d03da07642c980e70cd216bc2fa803d01f6131c361852d04da137405440e783b6051a054c57f02120f345c14077801601dc05490391006076c08c40a9906a076c0584077900e039c02a883880170cd40ec800b015203bc45b80e51142205442e87f9050a1b0c26688dd0b9e14e445f8f890c9a01dc43883710e5501de1ad859100ee30f2077c0a9001611740ec854b0cd203bc44b880701ce213c3f58a61002e18c45288a2e81df14e40798147039206bc07791b901fd03be334835b0b2203ba0e4c80b053622ba077ce8914c21cac3e391b90a9620348e188dd0996173c2f8816d01dd02a6054882e81ff03fc43441afa3721fc2054c1d90a72002c19382e9104a026e41381e70fbd002e0ec809b001607640d780e51142217402a89e9108e12dc2a6853d0a760fec2088415053e02a40e49080835f03ec00581d9104214e4079829b104d051e076818d15be04a2079c0f310a9002e0ec800b0137205440389fb0a723b8a005c1d900160394076818d15be008e29c8128801707b40ec85930a06002c011835d06aa14e4417809b03ea051c3094023801607640f685930a72008c417414780da168204dcf2703da164c29e8449035e0fec1348a7504ca424404d816880470e9c63388251042209c01186310951002e41781d90a06164c1ad85390a7a07b40fa853b00160fec2af81470dba1b64160861d04ca1a6c2218f2683eb008c10b8dd483df36444498a2680c7121c2238063201a37cc05e8013084a10645848b2b03dd07ce6c28c2b1cea27120f7c71b090e37cc2238063201a2cfc05e8f1700260eac8ee41e9896e26f20ecc01f066900260048464812f002404b414d801205320ebc009241107560048358839f002422f41cd801225620e5c009073107260048390838b002484a41b1801206c20dbc009095906b600485c0835300245d141a18012428a0c7c0091a1106360048fcc82e3002480e415b8012455a0a4c009215104ee004911a827300248674135801233e2099c00906f104a600488bc8247002442d41198012204a087c009110103b600488b481cf002444f40e58012232a067c00910dd02e600487f68163002442240958bde06da042c40f010a0f240b1841e803f007c411404d801222ac5718894802f27a446e83e900aa30ac53088d90f161e343c785f1002e160426940498db21afc24c85b2806f15fc01b8579082100de151857f1e4e0992011c4e10351007e004882d003e00dc01187fb0162117402480951135012602683e0806f02c422e801f00460f843fd800301f62d2c571824d1131008e07d8023009200dc41740a58d4a255c03c82328093007c40a802301f6201c0aa82e11582066a011c0fb003e0034058845d101622dc44b8fcb158248fc636869123b21a8c5608c6d247e27dc51080e7040e115c34880a5035a1af4211401f81f6007c01187fb07c2115c41485e3136d008e00f800301f62d2c3fd83e10aa226b45ca401f8012142c00680b108ba012400f8ecb012a) (ReplayFast.packedGroup 6 0x2438d81ed02ea347405940bd801a35ac1cf8d688173114c25e888d062902ce2e78b4b1e2e1a72058c1550d7e1b042a7827f0d620d044fb8413193100ae411902b104200ac41240a5a4b21cac16d4069801a22b444a8055896e071a006c1ff00131fec07d8009014a00344dd839c803f1b2402a400d866a03ec412800900d21fec0528285001a05ac00f854b07c2065c36184c31a8223743a180af01662f0c10380e901910296006881880d320bc0068819001203ec3fd80690a162094142862702be259405286d90d860b1c26784d1185215ba052c285001a05ac0af86c3014a17a446e40af8cda068c0448904814b1b2431380e1014a312c0e88198814b03846258afd03f215c46158e16813b0a5c583408589ba00da006c00d066901f6057845709d62624061406f88360f4201dcae30d7e12f443a400d89b200ec29b800c80db261c0bd40559e6a065c3bf403b81f61fec117803a807b17ac28d867280771fec41280091a8200ec0cb8a0d0e86015422b803c80ab00ec0048a0d032e350448281a2807b3a64078403b87c220bc02a8009007a007c01d89650c4e0674036806f0c4e01f2037cd410fce11d415c8e9900dd01f62b88c2b1d322dd202ac3e1001200f400f803b00aa20ba037c0b10e8501564b286270db206740938d410492142c174806d103a01543c1879503a60b2c27781591eba006a036c6270db2137416080851962489c43440559a820ae423a890480230044287802e807703ec41080690ff60f8425b800900aa2c0c6a0803b15c501a6417882100123bcc4124009801220a201dc5e913ee1d644de807d1395002626c8008805732940cd40238fbe00661b9806e8013006400483e104ba02fa00cc0fb0cd207642a5800907c2000c3fd8019002e208200cc899096e137c22b8ae315820c0424f83dd1bc5005e26f80688013076429b800880171afc2d9849915bd0026011800b0a1607642a586690032002407f80b9007600ac4f484bd00da005c441403b8cd200ec45b885d10e20a1422b83730d861b04261895103561d3c013872b0fa61934052403b8cd20274142803b10ce27a436084c3032a060c326403b813a117401d409d90a6395c42440098032008c00581d90a960e146588009102a046440587ff100612f427587e51b0a29045d382c7019d0026658800901ca21744d38882801332c404e80ed0246043c2758d851856002416383750e9e02c61198cc4813b32c4015809d134e21e204eccb10056269c01dc50b0a9619a400bcdd50c62005a015cd791095006601d80230016142c0ec8669003222dc40a809d037e1fe401580ad90e20dcc4a8806e813b22dc0158951116e21c41b9850b0cd202b43fc806f8b1a003c08981310ae900ae22b80e51962045c44140198076008c00581d900de04644058e57100200ac00c406f8076008c005806f017a02740ec81bf016102f6011806f013a00ec00581d9015a0764058c2e9049219a450685390162219c07788ae81633f640f384eb048502b638d821d0a7207b405880bd0f9602b2058c21d0c2600940808142815b07b42c9871b005e045421f8b0f0e3901be07d800b03b232c401d8023003201b4015c00b05a207640df80bb0b221c6c12480ad1ad63bb413685cf062e08540f5802b15ba01bc08383510ad502b6658871b05d2021c27585f517420852036cd7910f100662c880f919620e1438d881d1dda173c00c8dd4807700ec011800b00da046440587fd015a200c25e87e51b0a30ac1dd86c2815b202c0ec8cb1015901b6005802303b202c4094853900d904a665880550139045630985930a7227aa058c0b1022a35e441a411583b232c403d40ff813a0392067cc2b06ea0aea05cc815101602b672b8800813b03b472b80ce80f720f472b883280db01b4072884718ae220a036d039245e3752011c1d90a6e008a01dc13701c9008e0118334806f0edc2d94023806e008c005850b03b200ec45b888301ca2054036885d050a06f44f486c109a214e445f830b0c9a1a943e0823306ea2e9c4ab84f080db220c45b850b0a9614e445f80ad0ff206f435281f91f12255c03688710f8a2932036c0e51106142c1c28ae71302133c5b987c517d900ee3fd80370492008c00581d90076027403680ed115e214c43c82850fca1b042f0844b0e421562036c06d021e04a405c8cc480db152c33480ff00f611d446e89e907d201b4649810d95be12c424e407b90aa1f943188c2b198a07e423a8c9300f627dc0a2857681ff142c425887b050a23744f48c9307d2312c0468209017307e40a5406d80da378a05bc84910aa0dc40f7409d8a72076201dc0370046002c28581d90a960ba429c80ad007603b445787ef10f211443f2844b08ea324c48289f702a21d7c6a380b70db6069404e820d10cd02761c28981127a16f201dc1d9001600dc29c80ad004600ec12482e9010e3f640f3886908a20dcc2258885021900ee011803704920ba40ec800b0a7202b4043854b070a027405c81710076075409d8c691d32422204ec1d9001600dc29c80ad0026008c2c88447070a092417480870e36152c01d809d18d21f944c08337075e0da45b98ba71d32137400c871d0c25027604381851fde13543f884ef0db611ac4e2893d034a16f2043c7e703ce21ea01bc82f0046002c01b80fb0a16076433480871006)))) (q (q (ReplayFast.packedGroup 6 0x9ec0f680210e36005c111882f00c201dc223859f009d020e0048941237e077483981c11d9d01de004802104f6018400b882f03da1c6c111801502ea1b0413681dd03be02ec83982e7134a070409f830501be15447f24061801207b438d85cf145a00540ba80bf07f202ca027c6c104da1a7c727831280571afc77684c3106a21dc04588788043005c5a6800904f6205c015882e802f005c07d401b948a115c1014017802e14dc01080610182006c04b4021809e03040104061809e005c115804f07c203045a5805280a3434c3ef881b10460cec71780e300c1013e0608b4b0036014481286bf011e013c0ad8ab1012e2c941398621147e11740d4803d140a19c424c8f92809f014406080830036099c17480ef009d0146060801b00a201dc04bcb4b0d82232413a884910a227944254077812e014433480c11696006c00b856d0d7e130c3608ab100ee390413e884901ce217203bc847106204b41438076812f01440608b4b00361b042838aed00db11742a78177066e142c1d0405181060ba433480c11696006c00b856d0a0e013c360827f04fa1a5402884bd098204bc42f40518106006c060869505d2013c5a586c104fa09fc413806d0b46112c028408381060ba40608b4b0d7e130c260804f0d8209f44fb882f012e209a041c0c11696117417486c1009e20bc036c0c116961afc413882304fa023c0bb8a5701ae01464fb8d4701a1013e5a585070d82023c41d8a5701c9006e00b85370182006c02781b12049013e0278537002d013e00b801b009e0f841158829143a014a027c0830182005c29b8b4b003601b42438473066e014402788268107006c40b80ef105d01b64178829143a1afc360808f102e32745c3806d1041006e00b801b088e020c057864f0e0606cc3ce84851be60b7405083a2817300b40148424815f020c00b853701822d2c3608ab1217a020c05c80af105d030629f80168173005c00d80b18012121c0dc40af8d82023c0578e4104fa212c22881510c72053c2da40af906220d441d92470147112c3e140838036005c11580170a6e005c00d80330a7e0ba45a585070d82023c13680710026020c13e8089056e12f4260887b13ee220c04bcd470cf902262c286e313b626d409a81e503d6009401783f50525020e0068835107e1f8441d87e51c5e03ac14740718012145420b81dc80af171c35f4033801205940228a2c8037005c00d83e1000600cc01d8537169500ce00d800300e1008e41780c11041006e00b8537102e20bc4108823023e40ac87a923f194a1a443bf86370739005e07d801700660f8404180570046022401986d5037a005c02b801b07c2025c0cb884b10f220d442f8e41193625fc13a837312a202bc051888509ed006e00b8057010600cc1f0801b004712f429c91808037022400b805700660f8404b83850046142c4258879106a09d464d8e4112fe065c4a880af0986304400d40979082215c76d887c8113005c01983e100ae02244148197104a205c64e881b103225fc7208275015e23a2044c0831962008a041c03307c2005c02b8775098613040418097193a27dc04483e10162214413a895101461caa058c5e30c521db204bc83d107620c457986290c5605543bf4083802e00cc1f08841010607ec5ca408991462464429408387c21dd426184c10daa229c458884110ae055413a8a17023627dc3e989510161015e02b8017006620a440b882507c214e4033c8272142187c57a89e7166609fc24d88f480af2094019801710520ba402b8c9d07c2065c41185e314c618a43a98f3280af005c01983e1032e20ec5798a630d82130c072402381f6208401983e1002e2b8c41485e9049d005e07d80230066000c1f08017104a205c413881b10320dc44bf8275089e09ac33140178066000c011801700ce0f846588817103a12f4768401780660f8404b8083002e015c4bf8275096e130c44c864d089e022200bc855002e213a041c831107e20e402b815d049d008e412800900ce09ec01980030cd202e42858083104e206c1b880228107002401980b900ce09ec00183e11962115c40b88270d4a07ec4ab881d0fbe12f45198f8900721cac19e864d010502e60198003104200cc1f08017104d019e01980031696019c0198003169603c407c80ff07c2208c40b881d0fbe317c05c40ff8066002415381ed04720f84411855101be04fc07f81a709ba184207fc0091566049207cc0f10066000c5a5803b07c103c6019800300432d2c411854f066e0082072c00d107605541474033806603ea044c9510e5500ce417882501ca458c01980f1102e152c04440f19032039607d80e5105d03be40e844b0b1220a2076c829104a067441340e99f160022072c033102e039440e8ca3089614e422887e5104e0344135863902a10396004853b0a7a0d0c879847b0ac22512068c6db170a09ac41340cf87ee166c23d40c990ea34f44fd4055801a0152061c627007902c603c88fc811325944bf80891c82364471c83e91bc502261628e58806700cc07d408384fa1b12019c823105e209401981551856205c3938ca3103900ce41280330126205a019c8250186142c6a181551cea30ac40b80b11696151c06487270e9e09fc3b886c3011a020c044881b06e608dc2b9803301a230fa064c009090e08f2061c02b102d006600c8870817f) (q (ReplayFast.packedGroup 6 0x73c1838e4d033e493c1a08db88047005401780b902c202a4015802280c702843964043805e0184041402f8cd200542d78061005e234c02081250272010c2858063098201bc03e8a6101c2491c72b886480fb02b43fc406f890e151c098404380c2005403786bf0d8609b421d88ad00862282037c4b7098622543f588a118be066a020c2a30afe03bc020826880c7018412386c304da04ea020d23901e100be030801502c202e42a2807d1e2e00bc02086bf0b9e151c087813f01ca04ac91c809d0b9a102c7f14041802a151403e8f1700de12dc410871b00c6042c08285470bf217ec020407d8172046416880dc80df00542a2857f0a8e04bc84040558ff201543f5406180c201f403783e1024e022e5a5850702a2160a037c07d07c216bc045801d88a612f400a824902be1b0c2338289050e1afc1f3801d0e6a1ec43ae8ed9064201ba045c06100fa000c1f0887d042621dc43c819714c6130c3a981550c521dfa03ec061024e05ac0b78b4b011619a40a2807d02e2409435f855105120a1c2678107019a104c352408b82de2d2c0b58061024e1b04283814b011e058c25e84cf050e00743d88099011603142a783410aa209040a080cb020d02660de8099115903160b5816f1696018436081270296058c28384cf0116031405140998aa20264352416f82de06820b8c1cd10b905be0b580610b5e049c00a8669029605bc00bc011002d05be00a8249024a115c25e8d6b0272393414384670d7e0f9c3f4801d0e6a000444286a50f621d741e8840502dd052e425888310ee052c43c416f878210ca0b5c06105d220740b581639696005412486c10a0e1344267816282d7018440e82e902ca057e25e815f0d7d059600a80b90afe02a47f480c282c7040c0aa8173115a22947ee85b482c30b3c0b1812282bf114c25e801504921b0c233818107ce02f20adc1270d7e0544411415987c21afc0a8c4c3098215440aa8107019a2e52030c061024e117435f86c1011e208c52b81550aa2041c06686a5029e142c22b8176829f1afc41084cb1046053635f86c1011e11740aa854f0aa2330c3a18107018e1e840008385069501c6038882281ff1544026407d914e228c456819d1149012645688a51fba0122030ca1d16960184001882880c3049c00a824900c203fc45888a7220601f40a5c235018903fe030814b01fe08d4092414b80c22d2c2d7812701fe04e4092882f018a208a09cc195116d049600a824910ba07cc42940ff9696005407f8125027204aa067cad9019d01865a58127002a051c45888a72206052c03080c510ad052e05c80af0275051e00a801101fe0a8c2bf80ef00ee009413280471d09051643c8883033a21ea04cc0cd020d0036006818680130264004407f80fe00220a1c497001104fe2d4800882770e5400440418082002209cc8ed001104de16a8008826308f4004412fa1e20022095c2710011017e02f8008806300c4004412983c20022092c6b90011048e69a8008823f3914004411d801a07f208cc3610011045e1958008822b25c4004410fa0920022084c2b5001100fe006803e808b01140044107801a3382081c00d051d0406732800881ff3ba400440f9a03e002207ac2e3001103c61cd800881df382400440eb801a1d22073c00d0ea103963ed800881a32b6c00440cf93820022023c0470011030e47080088183003407a40bf843e002205dc21b001102e614a80088167040c00440af84720022051c879115e11444c487c30bc248da050c4bd039613043f3887710f2317c92b80e0812f028c4134093802a024c00885068127003400a82490022208c5a5881d14ae1b040aa84d1051e209408688268117214445188a5050e0432036c06d1045020e01080171e0d008642587e710ee21d443c925718be48fc010819a80cf05dc43b4011801215fc208801107921aca00bc0150afe005c1348a7504ca26442e58108804349640b04017801200541368e0905460f2a00ac0170522008400480830a6e14e413d80fb1052205c412801500ce0f82041c08301f620a441185e3002e03ec11180708107005400b8223000603ec03dc823169601c60048e630d81005600a8291002d01867ca82350399005600a8021969a005a00ac2e9002a049c010850b00c201c441780fb103a205c4148537104601ec2f18a63070a1b0426884cf04fa2e1c48189050ce619e43da862d086101ee414881d01f6208c2f18ec080e300240308015002e088c29b80fb104620a42f186c104da0ad2030c12705d2005403080fb105e209440e9143102e328c16488290c4e030c15c89051206371c33b4061804200544178825034232c429c90b9245242ea010c021002a19ba010c799002b005c1488017169a0024010858703da018438d80fb00e200540ba869f0d421b8c041804501760d3466d40718a6e06448cd807080c3008429b80170446013c03080fb1042031c03d83a5103901ee00481b500ef0e1c0044061804214dc00b822301f62084030853f104203ec75f881c80c300240278537008a14fc5a583870012110c1ab8ae3019d016632884390d35013e004811d0b89008600b829101f6005c0108b4c80570f6c0c940218012008413d804f105e20944118061145a01642e7802a80c3024c03d405983da1c6c22385150b3e121c02c83310a5602e4333404f8012) (ReplayFast.packedGroup 6 0x18c426e8c2b0222257c01b87790f1617841ba8153140500ae0358868804703cc01188af112e3f2c06b800902ba02d4560887f0efd008e00a824914c2008c03a8899042e30ac26e8a271d3200dc01387550bc21df43d881888047298474480b510fe008a010c015049202dc429401f8166164c0a186050c26011c07a400b94c21e7c005401d896e2af200dc82f05d2000400a80d10022209400a82490135005e09b80e8802314e4000400d89de1b62004c2c717a9000607d800107c200240108b4b00ad0026008800d0012049c1238116801300041f08011001214fc5a5800d0d7e1304812808f002e2294453885108ae059c14382fd0efd005e00880010a7e2d2c0ac400d8002004429f8b4b07c208ac029400980020f840088015000609744e78b4b0d7e12dc02688990202091c0938150800300240108017204a09b40008015001a01fa000c009024e00840458009002e00848128507001a2d2c09380010a16019c41780451031003600b80110012005412482e9103a14fc8128507011e133c081817902fa19644528ad71fea229a004c017002a09240108b4b0012007400d82e9001a1afc81288ad098613040aa81028037007400480211696005c008856d002a092435f9025098613040178287120a27dc00f87f9117e006c462401f803e010200ec00900422d2c0ad4009804200740218021002e40945a586bf002200ac004882e805702c40364009927e00544138009105100760088021002e0054093801d026620bc59b84dd0066103c2068b1b0a6214bc24383ea803b02e40578108801b005c4148823169a00343ef40178056005c5a580390d82141c047801d0982072c25e8287110621ec09689f6803b005c5a580390a0e1b04024850b00ce133c0478015049200ac00e802f050e27dc02288ad117e06f43528e2f019a039a024c017169600e43608507011e063c0e78fb1000238bc2a78b6b01c6295c4fb87ab1442351c4c48d3b0b65007600b80390a0e2d2c36081270002142c03384cf011e00741438099008b2d2c3608287012d00060478b4b031e073c7d88e2f02fa295c4fb81070f5600040658140805f1f8c428802f10a900e600b802b0072010e123807a8073005c5a5802b0cd200442b680390d82141c26184c110320a1c4fb882f008304b40ca40398022005c5a5803901621b0403686be8073049c00b80339696053a00ec02b1031005e01985af0056005c00e881c802f005c00a4033805600cc00885af0cd215b40ca83a8806700540a380408057005412482e9005600cc5a585070d82023c01c804302be130443b887b005e1f9a021c02b006600e4009801116961b04283808f05d2005412480430a160adc03384cf020605e40be80890c361fb45a48864808700ac019918b0a0d00e60088b4b0d82141c047801501720ba412480af103a013c0af84cf020605b405591de806716bc015881d003a0592015c01501720ba4008824900422d2c01580390a1600cc3608507011e01b4260810302da010c01a80bf017604ac91c871b0172124c24881230dc6001416782ff026a1aa2021cb4b0d82141c0478051104d00e6008802100562d2c174801504921b04283808f00720084008802b0026005405c8043058248141678045018e0e8406d833709ba3e72022c5851e220ecc21e837d01a60ebc23880be80870054008802b0186048c06c8043027a0e82021c0730b0a070c2a1837b07f500e657184c100aa01a444c802f96d6040a015c0150172161c03b81ed008a016402f92050e36033c13240218a7e0046030802b00222d2c812826d004203c406f85511f9d008601c8011805600441f085af004200bc02186bf0d82130426184bd039621f443c82870c5203f2021c01d042500be00a80b9022a0b4c025809d15ba04aa010c061005e0084030802f11a600ac00883e100861fb44518851114e15ec64d819712a232f43bf8743200e044c3b380c1094d010e0308011005e234c2d7802b002a0f8436a82490bc606b42f788b110ae046c3e9845712a21a9403c811d186e038c6048640805f0184015801500220f8412482e901720454169816115ba027409581f1119a011c08783d7000e0eb44148a1d0d7e1b0407f84c302fa040a015c01100062d2c030802f05d200861238070802300840088b4b00c200541248043009200ac35f86c10aa21304261828713ee018c3fc88b7117e038c7c4808080c7066c09688ae804300445a5806100c6019401586bf0d820a1c047802111061fe445b88bf037a133c7c489570efd00860328063012600445a586bf031e3ec40108a11019100860308b4b0d8200ac14386bf031e0084086814880cb0184008806305d2058c00a82491106021c43c4063802a00445a5824908ba010c35f86c1011e00ac14380630a9e154452b8177066e1d0c3a3850b07421e840a6838501c60d2c075832280c72d2c45188ad114a3f740428ade805700ac4284043802200e6174802f904600ae5a5801504921afc360815514ae023c081401180220682011c2d9014900462d78061005e004422b802b003a008c43b88790fce0ba46a1806300c900ae03088830ff222b445b8891097a29045198349068200e46d985511b6e254404a88d880470054124801d110607cc43c4011802a0044011806111a600bc02188830ff222b445b88a110ba))) (q (ReplayFast.packedGroup 4 0x2c0cb8015049200ec2f580bd10390016000801501a2002416981230006048408a80b907c2003438383ad062e02440028007021e03e46e58024801b0054004811500ba0f840f488208007005400482d30246045405c800100061c14006804b023e02fc07c8abf01aa1bc401681e523421eec291818b0c264112006c0090e0a000c00a82d3024604541f08001001a024404f8ad90c2600140038129037605a408780f8801b02e418b91a103d62b92004c0fb00120004148801501a22d32005c15f10f90026004853700010026004801101da00440048015049222dc82788bf118a12d435f86c111fe16d4599803d1909002600d800b002220bc22e88190146209c0048e4d18561cac46c864d0d7e1b04267844c8017207400a8001003e004400d86690032003400e850b19620084053800b0fde22bc433800901ee003c013400b94c23f640158631001500760798dd5003a085a00cc0150002007c008801b0cd222dc3fc88bf10ba252c01188a119620062011c94b1f12005412480b502ba21fc1668692801b0054000801f0022006c33480230a1632c4010802f0fde22bc4338009001e009c31b800c804f009c3a2872b0ee61d5c5d980331cb200fc32682f10d8100ce17582ef0d86016c046803e805f00541248a611fb200ac56f8a27145e) (q (ReplayFast.packedGroup 2 0x9b432540058002005c00a4003802a00241f080010172045416980d10246004c0018121000a012c08f80bf01f2002c06a8abf005a00a400687070316115c18b86f1000e009426e85230a3e0f542b28e19223d002e0008005002a034400482d30246000c09080b902c2002c3838156801700241f082e90006) (ReplayFast.packedGroup 1 0x335000214dc07d8005000600241f08001000e00c401a8d691039001e004800507c2)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h11 h12 h43 h44 h52 h58 h59 h61 h64 h91 h105 h110 h113 h122 h125 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4051,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1274,(R u7 Z1973 7),Z2788⟩,⟨⟨(R u6 Z641 6),Z4121,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1492,(R u43 (R u11 Z2185 11) 43),Z2890⟩,⟨Z884,Z1619,(R Z2429 u107 107),Z3297⟩,⟨(R u6 Z1077 6),(R (R Z1796 u67 67) u107 107),Z2676,Z3545⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4069 u27 27) u91 91),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1321 u122 122),Z2011,Z2808⟩,⟨⟨(R u71 Z720 71),Z4146,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,(R (R Z2299 u61 61) u173 173),Z2911⟩,⟨(R (R Z945 u67 67) u91 91),(R u1 Z1647 1),Z2469,Z3313⟩,⟨(R u7 Z1120 7),Z1839,Z2693,Z3635⟩⟩,⟨⟨⟨Z453,Z4086,Z453,Z453⟩,(R (R Z1422 u76 76) u91 91),Z2048,Z2830⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4162,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1534,Z2337,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z999,Z1701,(R u121 (R u113 Z2528 113) 121),Z3373⟩,⟨(R u71 Z1156 71),(R Z1875 u5 5),(R u113 Z2732 113),Z3750⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z4104,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1468,Z2124,Z2850⟩,⟨Z847,(R Z1583 u91 91),Z2385,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z1041,(R Z1742 u66 66),(R u113 Z2577 113),Z3472⟩,⟨Z1194,(R u6 Z1920 6),Z2762,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4056,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1978 7),Z2793⟩,⟨⟨(R u6 Z648 6),Z4134,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1497,Z2261,Z2896⟩,⟨(R Z894 u66 66),Z1625,(R Z2434 u107 107),Z3301⟩,⟨(R u70 Z1091 70),Z1812,Z2681,Z3553⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4073 u27 27) u91 91),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1388,Z2022,Z2812⟩,⟨⟨(R u71 Z732 71),Z4150,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1519,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3095⟩,⟨Z952,(R (R Z1661 u49 49) u161 161),Z2480,Z3317⟩,⟨(R u7 Z1127 7),Z1845,Z2697,Z3645⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z4090,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1428,(R Z2059 u72 72),Z2834⟩,⟨⟨(R u1 Z795 1),Z4166,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,Z2342,Z3199⟩,⟨Z1003,Z1710,(R u113 Z2537 113),Z3380⟩,⟨Z1172,Z1886,Z2742,Z3811⟩⟩,⟨⟨⟨Z612,Z4108,Z612,Z612⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2859⟩,⟨Z856,Z1587,(R u43 Z2393 43),Z3257⟩,⟨(R Z1053 u69 69),Z1746,Z2586,Z3495⟩,⟨Z1202,(R u6 Z1925 6),Z2767,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4060,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1306,(R u71 Z1994 71),Z2800⟩,⟨⟨(R u70 Z661 70),Z4138,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1505,(R (R Z2272 u76 76) u107 107),Z2902⟩,⟨Z902,Z1634,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3305⟩,⟨(R u70 Z1099 70),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2685,Z3602⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4077,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u12 Z1392 12),(R Z2033 u8 8),Z2817⟩,⟨⟨(R u12 Z752 12),Z4154,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1525,(R (R Z2328 u105 105) u125 125),(R (R Z3099 u122 122) u123 123)⟩,⟨(R (R Z976 u52 52) u148 148),(R u65 Z1679 65),(R Z2485 u110 110),Z3321⟩,⟨(R u71 Z1142 71),Z1849,Z2704,Z3670⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z4095,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1439,(R u57 (R u43 Z2067 43) 57),Z2838⟩,⟨(R u1 Z806 1),Z1563,Z2348,(R (R Z3208 u110 110) u125 125)⟩,⟨Z1022,Z1722,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3386⟩,⟨Z1181,(R Z1900 u69 69),Z2754,Z3823⟩⟩,⟨⟨⟨Z619,Z4112,Z619,Z619⟩,Z1483,Z2158,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z866 u2 2),Z1601,(R Z2406 u15 15),(R Z3261 u125 125)⟩,⟨(R u6 Z1063 6),Z1752,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3501⟩,⟨(R Z1212 u72 72),(R u70 Z1944 70),Z2776,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R Z4064 u27 27) u91 91),(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2002 71),Z2804⟩,⟨⟨(R u70 Z673 70),Z4142,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1510,Z2278,Z2907⟩,⟨(R (R Z924 u3 3) u27 27),Z1638,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3309⟩,⟨Z1105,Z1830,Z2689,Z3611⟩⟩,⟨⟨⟨(R u12 Z434 12),Z4082,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1412,Z2040,Z2821⟩,⟨⟨Z768,Z4158,Z768,Z768⟩,Z1530,Z2333,(R Z3104 u122 122)⟩,⟨Z985,Z1695,(R u121 (R u113 Z2519 113) 121),Z3352⟩,⟨(R u71 Z1150 71),Z1860,(R (R Z2724 u61 61) u181 181),Z3742⟩⟩,⟨⟨⟨(R u12 Z538 12),Z4099,(R u12 Z538 12),(R u12 Z538 12)⟩,(R (R Z1453 u61 61) u157 157),(R u57 (R u43 Z2078 43) 57),Z2843⟩,⟨(R u65 Z830 65),Z1575,Z2354,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z1034,Z1731,(R u113 Z2570 113),Z3441⟩,⟨(R Z1189 u8 8),(R u6 Z1912 6),Z2758,Z3866⟩⟩,⟨⟨⟨(R Z628 u69 69),Z4117,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1487,(R (R Z2167 u105 105) u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z873,(R (R Z1613 u64 64) u160 160),Z2416,Z3293⟩,⟨(R u6 Z1071 6),(R Z1769 u3 3),(R u113 Z2621 113),Z3519⟩,⟨(R u57 Z1225 57),Z1958,Z2782,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z4052,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,Z1275,(R u7 Z1974 7),Z2790⟩,⟨⟨(R u6 Z642 6),Z4122,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1493,(R u43 (R u11 Z2188 11) 43),Z2891⟩,⟨Z886,Z1620,(R Z2430 u107 107),Z3298⟩,⟨(R Z1079 u150 150),(R (R Z1798 u67 67) u107 107),Z2678,Z3546⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4070 u27 27) u91 91),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1375,Z2016,Z2809⟩,⟨⟨(R u71 Z721 71),Z4147,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,(R (R Z2301 u61 61) u173 173),(R u57 Z2928 57)⟩,⟨(R (R Z948 u67 67) u91 91),(R u1 Z1649 1),Z2470,Z3314⟩,⟨(R u7 Z1122 7),Z1840,Z2694,Z3639⟩⟩,⟨⟨⟨Z454,Z4087,Z454,Z454⟩,(R (R Z1424 u76 76) u91 91),Z2049,Z2831⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z4163,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1536,Z2339,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1000,Z1704,(R u121 (R u113 Z2529 113) 121),Z3375⟩,⟨Z1158,(R Z1876 u5 5),(R u113 Z2733 113),Z3756⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z4105,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,(R (R Z1476 u89 89) u125 125),Z2126,Z2855⟩,⟨Z849,Z1584,(R u43 Z2387 43),Z3245⟩,⟨Z1045,(R Z1743 u66 66),Z2579,Z3488⟩,⟨Z1196,(R u6 Z1921 6),Z2764,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4057,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1988 71),Z2794⟩,⟨⟨(R u6 Z650 6),Z4135,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1499,Z2263,Z2897⟩,⟨(R Z895 u66 66),Z1626,Z2435,Z3302⟩,⟨(R u70 Z1093 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2682,Z3555⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4074 u27 27) u91 91),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u12 Z1389 12),Z2023,Z2813⟩,⟨⟨(R Z735 u75 75),Z4151,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1520,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3096⟩,⟨Z963,(R u65 Z1670 65),(R Z2482 u110 110),Z3318⟩,⟨(R u7 Z1129 7),Z1846,Z2698,Z3661⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z4091,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1430,(R Z2060 u72 72),Z2835⟩,⟨⟨(R u1 Z798 1),Z4167,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1555 u15 15) u27 27),Z2343,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z1004,(R Z1715 u2 2),Z2541,Z3382⟩,⟨Z1174,Z1889,(R u113 Z2745 113),Z3816⟩⟩,⟨⟨⟨Z613,Z4109,Z613,Z613⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2862⟩,⟨Z858,Z1589,(R u43 Z2394 43),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z1055 u69 69),(R u43 Z1748 43),(R Z2593 u122 122),Z3496⟩,⟨Z1204,(R u70 Z1935 70),Z2768,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z4061,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,Z1307,(R u71 Z1997 71),Z2801⟩,⟨⟨(R u70 Z664 70),Z4139,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1506,(R (R Z2273 u76 76) u107 107),Z2903⟩,⟨Z905,Z1635,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3306⟩,⟨(R u70 Z1100 70),Z1827,Z2686,Z3606⟩⟩,⟨⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z4078,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,Z1393,(R Z2034 u8 8),Z2818⟩,⟨⟨Z755,Z4155,Z755,Z755⟩,Z1526,Z2330,(R (R Z3100 u122 122) u123 123)⟩,⟨(R (R Z977 u52 52) u148 148),(R u113 (R u65 Z1682 65) 113),Z2486,Z3323⟩,⟨(R u71 Z1144 71),Z1850,(R (R (R Z2721 u49 49) u61 61) u181 181),Z3689⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z4096,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2070 57),Z2839⟩,⟨(R u65 Z821 65),Z1564,Z2351,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R Z1025 u5 5),Z1724,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3388⟩,⟨(R Z1184 u8 8),(R Z1901 u69 69),Z2755,Z3824⟩⟩,⟨⟨⟨Z622,Z4114,Z622,Z622⟩,Z1484,(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z868 u2 2),(R (R Z1609 u64 64) u160 160),Z2410,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u6 Z1065 6),(R u43 Z1754 43),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3505⟩,⟨(R Z1213 u72 72),(R u70 Z1947 70),Z2777,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R Z4065 u27 27) u91 91),(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2003 71),Z2805⟩,⟨⟨(R u70 Z676 70),Z4143,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1511,Z2281,Z2908⟩,⟨Z925,Z1639,Z2466,Z3310⟩,⟨Z1110,Z1834,Z2690,Z3613⟩⟩,⟨⟨⟨(R u12 Z437 12),Z4083,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1414,Z2042,Z2823⟩,⟨⟨Z775,Z4159,Z775,Z775⟩,Z1531,Z2334,Z3158⟩,⟨Z986,Z1696,(R u121 (R u113 Z2522 113) 121),Z3357⟩,⟨(R u71 Z1152 71),Z1866,(R (R (R Z2725 u49 49) u61 61) u181 181),Z3743⟩⟩,⟨⟨⟨(R (R (R u12 Z553 12) u44 44) u140 140),Z4100,(R (R (R u12 Z553 12) u44 44) u140 140),(R (R (R u12 Z553 12) u44 44) u140 140)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2081 57),Z2846⟩,⟨(R u113 (R u65 Z834 65) 113),Z1576,Z2355,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z1035,Z1733,(R u113 Z2571 113),Z3443⟩,⟨Z1190,(R u6 Z1914 6),Z2759,Z3868⟩⟩,⟨⟨⟨Z633,Z4118,Z633,Z633⟩,Z1488,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2886⟩,⟨Z876,Z1616,Z2418,Z3294⟩,⟨(R u6 Z1073 6),Z1775,(R u113 Z2624 113),Z3521⟩,⟨(R u57 Z1234 57),(R u7 Z1965 7),Z2783,(R (R Z4048 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1277,(R u7 Z1976 7),Z2791⟩,⟨⟨(R u6 Z644 6),Z4132,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1494,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z2892⟩,⟨Z889,Z1621,(R Z2431 u107 107),Z3299⟩,⟨(R u70 Z1086 70),Z1799,Z2679,Z3547⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4071 u27 27) u91 91),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1386,Z2017,Z2810⟩,⟨⟨(R u71 Z726 71),Z4148,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,(R (R Z2302 u61 61) u173 173),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R (R Z950 u67 67) u91 91),(R u1 Z1653 1),Z2471,Z3315⟩,⟨(R u7 Z1124 7),Z1841,Z2695,Z3641⟩⟩,⟨⟨⟨Z457,Z4088,Z457,Z457⟩,(R (R Z1425 u76 76) u91 91),Z2051,Z2832⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z4164,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1538,Z2340,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z1001,Z1705,(R u121 (R u113 Z2531 113) 121),Z3376⟩,⟨Z1163,Z1880,Z2736,Z3757⟩⟩,⟨⟨⟨Z609,Z4106,Z609,Z609⟩,(R (R Z1477 u89 89) u125 125),Z2135,Z2857⟩,⟨Z850,(R Z1585 u91 91),(R u43 Z2388 43),Z3246⟩,⟨Z1048,(R Z1744 u66 66),Z2580,Z3489⟩,⟨Z1198,(R u6 Z1923 6),Z2765,Z4036⟩⟩⟩,⟨⟨⟨⟨Z141,Z4058,Z141,Z141⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1991 71),Z2796⟩,⟨⟨(R u6 Z651 6),Z4136,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1500,Z2266,Z2898⟩,⟨(R Z896 u66 66),Z1628,Z2437,Z3303⟩,⟨(R u70 Z1095 70),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2683,Z3559⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4075 u27 27) u91 91),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1390,Z2025,Z2814⟩,⟨⟨Z739,Z4152,Z739,Z739⟩,Z1522,(R (R Z2326 u110 110) u125 125),Z3097⟩,⟨(R (R Z973 u52 52) u148 148),(R u65 Z1673 65),(R Z2483 u110 110),Z3319⟩,⟨(R u7 Z1130 7),Z1847,Z2699,Z3663⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z4093,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,Z1433,(R Z2061 u72 72),Z2836⟩,⟨(R u1 Z800 1),(R (R Z1560 u15 15) u27 27),Z2345,(R (R Z3206 u122 122) u125 125)⟩,⟨Z1013,(R Z1716 u2 2),Z2560,Z3384⟩,⟨Z1176,Z1892,(R Z2750 u125 125),Z3817⟩⟩,⟨⟨⟨Z616,Z4110,Z616,Z616⟩,Z1481,(R (R Z2142 u58 58) u170 170),Z2863⟩,⟨Z860,Z1590,Z2396,(R (R Z3259 u123 123) u125 125)⟩,⟨Z1057,Z1749,Z2594,Z3498⟩,⟨Z1207,(R u70 Z1938 70),Z2770,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z4062,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,Z1309,(R u71 Z1999 71),Z2802⟩,⟨⟨(R u70 Z667 70),Z4140,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1508,(R (R Z2274 u76 76) u107 107),Z2904⟩,⟨Z911,Z1636,(R (R Z2459 u64 64) u176 176),Z3307⟩,⟨(R u70 Z1102 70),Z1828,Z2687,Z3608⟩⟩,⟨⟨⟨Z421,Z4079,Z421,Z421⟩,(R u12 Z1394 12),(R Z2035 u8 8),Z2819⟩,⟨⟨(R u12 Z758 12),Z4156,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1528,Z2331,(R (R Z3101 u122 122) u123 123)⟩,⟨Z979,(R u113 (R u65 Z1685 65) 113),(R Z2487 u110 110),Z3327⟩,⟨(R u71 Z1146 71),Z1851,(R (R (R Z2722 u49 49) u61 61) u181 181),Z3690⟩⟩,⟨⟨⟨(R u12 (R u11 Z530 11) 12),Z4097,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2072 57),Z2840⟩,⟨(R u65 Z824 65),Z1569,Z2352,Z3211⟩,⟨(R Z1027 u5 5),Z1727,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3390⟩,⟨(R Z1186 u8 8),(R Z1904 u69 69),Z2756,Z3825⟩⟩,⟨⟨⟨Z625,Z4115,Z625,Z625⟩,Z1485,(R (R Z2165 u105 105) u110 110),(R (R Z2882 u52 52) u184 184)⟩,⟨(R Z870 u2 2),(R (R Z1610 u64 64) u160 160),Z2411,Z3291⟩,⟨(R u6 Z1067 6),(R u43 Z1760 43),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3506⟩,⟨(R Z1214 u72 72),(R u70 Z1950 70),Z2780,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4066 u27 27) u91 91),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2004 71),Z2806⟩,⟨⟨(R Z682 u110 110),Z4144,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1512,Z2283,Z2909⟩,⟨Z928,Z1640,Z2467,Z3311⟩,⟨(R u7 Z1116 7),Z1836,Z2691,Z3632⟩⟩,⟨⟨⟨Z440,Z4084,Z440,Z440⟩,Z1416,Z2043,Z2824⟩,⟨⟨Z781,Z4160,Z781,Z781⟩,Z1532,Z2335,Z3178⟩,⟨Z995,Z1698,(R u121 (R u113 Z2523 113) 121),Z3359⟩,⟨(R u71 Z1153 71),Z1869,(R (R (R Z2726 u49 49) u61 61) u181 181),Z3746⟩⟩,⟨⟨⟨Z580,Z4101,Z580,Z580⟩,Z1457,Z2117,Z2847⟩,⟨(R u113 (R u65 Z837 65) 113),(R Z1581 u91 91),Z2382,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z1037,Z1736,(R u113 Z2573 113),Z3446⟩,⟨Z1191,(R u6 Z1915 6),Z2760,Z4032⟩⟩,⟨⟨⟨(R u6 Z635 6),Z4119,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1490,(R (R Z2169 u110 110) u122 122),Z2887⟩,⟨Z880,Z1617,Z2422,Z3295⟩,⟨(R u6 Z1074 6),Z1778,(R Z2645 u123 123),Z3524⟩,⟨(R (R Z1237 u9 9) u27 27),(R u7 Z1967 7),Z2784,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1977 7),Z2792⟩,⟨⟨(R u6 Z647 6),Z4133,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1496,Z2260,Z2895⟩,⟨(R Z892 u66 66),Z1623,(R Z2433 u107 107),Z3300⟩,⟨(R u70 Z1089 70),Z1800,Z2680,Z3550⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R Z4072 u27 27) u91 91),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,(R u12 Z1387 12),Z2019,Z2811⟩,⟨⟨(R u71 Z727 71),Z4149,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1518,Z2317,Z3052⟩,⟨Z951,(R u1 Z1655 1),Z2479,Z3316⟩,⟨(R u7 Z1126 7),Z1842,Z2696,Z3642⟩⟩,⟨⟨⟨Z466,Z4089,Z466,Z466⟩,(R (R Z1426 u76 76) u91 91),Z2054,Z2833⟩,⟨⟨Z792,Z4165,Z792,Z792⟩,Z1543,Z2341,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z1002,Z1707,(R u121 (R u113 Z2532 113) 121),Z3378⟩,⟨Z1168,Z1883,(R u113 Z2738 113),Z3810⟩⟩,⟨⟨⟨Z610,Z4107,Z610,Z610⟩,(R Z1478 u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2858⟩,⟨Z854,(R Z1586 u91 91),Z2390,Z3247⟩,⟨(R Z1051 u69 69),(R Z1745 u66 66),Z2583,Z3491⟩,⟨Z1200,(R u6 Z1924 6),Z2766,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z4059,(R u12 Z161 12),(R u12 Z161 12)⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1993 71),Z2797⟩,⟨⟨(R u6 Z653 6),Z4137,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1502,(R (R Z2271 u76 76) u107 107),Z2901⟩,⟨Z898,Z1630,Z2450,Z3304⟩,⟨(R u70 Z1097 70),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2684,Z3560⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4076 u27 27) u91 91),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u12 Z1391 12),Z2028,Z2815⟩,⟨⟨(R u12 Z751 12),Z4153,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1523,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3098⟩,⟨(R (R Z975 u52 52) u148 148),(R u113 (R u65 Z1676 65) 113),(R Z2484 u110 110),Z3320⟩,⟨(R u71 Z1139 71),Z1848,Z2700,Z3665⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z4094,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1434,(R Z2062 u72 72),Z2837⟩,⟨(R u1 Z804 1),Z1562,Z2346,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z1019,Z1721,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3385⟩,⟨Z1178,Z1895,Z2753,Z3818⟩⟩,⟨⟨⟨Z618,Z4111,Z618,Z618⟩,Z1482,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2875⟩,⟨Z863,Z1595,(R u43 Z2399 43),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u6 Z1060 6),(R u43 Z1751 43),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3500⟩,⟨(R Z1210 u72 72),(R u70 Z1941 70),Z2771,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z4063 u27 27) u91 91),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1312,(R u71 Z2000 71),Z2803⟩,⟨⟨(R u70 Z670 70),Z4141,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1509,Z2276,Z2906⟩,⟨(R (R Z919 u3 3) u27 27),Z1637,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3308⟩,⟨(R u70 Z1103 70),Z1829,Z2688,Z3610⟩⟩,⟨⟨⟨(R u12 Z433 12),Z4081,(R u12 Z433 12),(R u12 Z433 12)⟩,(R u12 Z1395 12),Z2038,Z2820⟩,⟨⟨(R (R Z763 u8 8) u15 15),Z4157,(R (R Z763 u8 8) u15 15),(R (R Z763 u8 8) u15 15)⟩,Z1529,Z2332,(R (R Z3102 u122 122) u123 123)⟩,⟨Z981,Z1693,(R u121 (R u113 Z2516 113) 121),Z3328⟩,⟨(R u71 Z1148 71),Z1852,(R (R Z2723 u49 49) u181 181),Z3696⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z4098,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R (R Z1452 u61 61) u157 157),(R u57 (R u43 Z2076 43) 57),Z2841⟩,⟨(R u113 (R u65 Z828 65) 113),Z1570,Z2353,Z3231⟩,⟨Z1032,Z1730,(R u113 Z2568 113),Z3417⟩,⟨(R Z1187 u8 8),Z1905,Z2757,Z3854⟩⟩,⟨⟨⟨(R Z627 u69 69),Z4116,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1486,(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z872,(R (R Z1612 u64 64) u160 160),Z2412,Z3292⟩,⟨(R u6 Z1069 6),(R u43 Z1763 43),(R (R (R Z2620 u49 49) u59 59) u179 179),Z3517⟩,⟨(R u57 Z1223 57),(R Z1952 u110 110),Z2781,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4068 u27 27) u91 91),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1320 u89 89) u122 122),Z2005,Z2807⟩,⟨⟨(R u71 Z714 71),Z4145,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1513,(R (R Z2297 u61 61) u173 173),Z2910⟩,⟨Z931,(R u1 Z1644 1),Z2468,Z3312⟩,⟨(R u7 Z1118 7),Z1837,Z2692,Z3633⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z4085,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1419,Z2045,Z2829⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z4161,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1533,Z2336,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z998,Z1699,(R u121 (R u113 Z2525 113) 121),Z3372⟩,⟨(R u71 Z1155 71),(R Z1874 u5 5),Z2729,Z3749⟩⟩,⟨⟨⟨Z590,Z4102,Z590,Z590⟩,Z1462,Z2122,Z2849⟩,⟨Z845,(R Z1582 u91 91),(R u43 Z2383 43),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨Z1039,(R Z1741 u66 66),(R u113 Z2574 113),Z3470⟩,⟨Z1193,(R u6 Z1918 6),Z2761,(R (R Z4033 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u6 Z638 6),Z4120,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1491,(R u43 Z2181 43),Z2888⟩,⟨Z882,Z1618,Z2424,Z3296⟩,⟨(R u6 Z1076 6),(R (R Z1794 u67 67) u107 107),Z2675,Z3525⟩,⟨Z1269,(R u7 Z1968 7),Z2787,Z4050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
