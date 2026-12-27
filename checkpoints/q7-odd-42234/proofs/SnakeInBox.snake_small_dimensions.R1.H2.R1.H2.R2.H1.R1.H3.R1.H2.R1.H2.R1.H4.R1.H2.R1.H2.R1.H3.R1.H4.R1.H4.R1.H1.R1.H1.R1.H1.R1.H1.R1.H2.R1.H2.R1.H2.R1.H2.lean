import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2312865 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131957302050988) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 16107233392) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 1777813)) (node (node (lf 253969) (lf 68726725247036) (lf 253969) (lf 253969)) (node (lf 3837174995301750325256) (lf 11275272232) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197728433) (lf 122060556427466)) (node (node (lf 84023517438318590189256710) (lf 3309867) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468971) (lf 14362312790) (lf 7449468971) (lf 7449468971)) (lf 40136939708425) (lf 141302345490653)) (node (node (lf 981871590655615122) (lf 1187973) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307680295) (lf 13758980293) (lf 62129454243913))) (node (node (node (lf 1597587) (lf 132507192090855) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 12886089792) (lf 11476983971) (lf 11476983971)) (lf 95509714830349899919622172) (lf 423386199232135190)) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 15101305051)) (node (node (lf 1253401) (lf 3309887) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 16107044964) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035271) (lf 6913040483)) (node (node (lf 10805813397) (lf 14362386518) (lf 10805813397) (lf 10805813397)) (lf 104465886920854) (lf 6375989319) (lf 132506789404841))) (node (node (node (lf 581639) (lf 508967238281003088) (lf 581639) (lf 581639)) (node (lf 94569275629700) (lf 16107315312) (lf 94569275629700) (lf 94569275629700)) (lf 4228341791) (lf 66526426882073)) (node (node (lf 3422724115) (lf 3244303) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 12483067962) (lf 837765199746654370) (lf 837765199746654370)) (lf 13490495683) (lf 6510338079)) (node (node (lf 84122774184073) (lf 3342673) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607919) (lf 50032947060803) (lf 59930162274341)) (node (node (lf 6375596055) (lf 1089660) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 53331750412361) (lf 495455339819909162))) (node (node (node (lf 630801) (lf 141303419314353) (lf 630801) (lf 630801)) (node (lf 100617059377319) (lf 128653061865496) (lf 100617059377319) (lf 100617059377319)) (lf 35738356260897) (lf 1794139)) (node (node (lf 10182836931262867980292) (lf 3178785) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12684992683) (lf 117661166649416) (lf 12684992683) (lf 12684992683)) (lf 118210990497987) (lf 1008928926708973726)) (node (node (lf 50031738740763) (lf 3342701) (lf 50031738740763) (lf 50031738740763)) (lf 92484965266054652776169490) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 53330676293663) (lf 12886007872) (lf 53330676293663) (lf 53330676293663)) (lf 33539064487963) (lf 132505178579145) (lf 59930565189709)))) (node (node (node (node (lf 286727) (lf 62129856929895) (lf 286727) (lf 286727)) (node (lf 8265006124671624741008) (lf 1106044) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 33539064504349) (lf 1613973)) (node (node (lf 385031) (lf 770110) (lf 385031) (lf 385031)) (node (lf 97318121824393) (lf 12885426228) (lf 97318121824393) (lf 97318121824393)) (lf 141300197630113) (lf 122060489179290)) (node (node (lf 118207768879251) (lf 3309873) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 128657491050586) (lf 11879702699) (lf 11879702699)) (lf 44535120437257) (lf 123710025179297)) (node (node (lf 4093878299) (lf 11275378728) (lf 4093878299) (lf 4093878299)) (lf 279253966913945638) (lf 14832771277) (lf 57731273269289))) (node (node (node (lf 73733) (lf 132507192058031) (lf 73733) (lf 73733)) (node (lf 55528088969251) (lf 14362484822) (lf 55528088969251) (lf 55528088969251)) (lf 105565801365660) (lf 122609976533143)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 123157516910646) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644392003) (lf 14832853149)) (node (node (lf 18143619768329) (lf 3227973) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695672361) (lf 131956831289446) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035269) (lf 7181492323)) (node (node (lf 14832345237) (lf 15033475168) (lf 14832345237) (lf 14832345237)) (lf 31339772813337) (lf 14027448519) (lf 131957033582760))) (node (node (node (lf 1630343) (lf 508966138500743216) (lf 1630343) (lf 1630343)) (node (lf 30239724216359) (lf 1187964) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 66526426767385)) (node (node (lf 5570224147) (lf 3178773) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 12483231802) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 6376087583)) (node (node (lf 88520954912905) (lf 3342675) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607913) (lf 58829979607107) (lf 486444291670442020)) (node (node (lf 12819112095) (lf 1187975) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 62127843418185) (lf 130307900137643))) (node (node (node (lf 630829) (lf 9445818464107209818288) (lf 630829) (lf 630829)) (node (lf 127005338427555) (lf 11274715176) (lf 127005338427555) (lf 127005338427555)) (lf 292768064666533920) (lf 51133398278219)) (node (node (lf 10537312403) (lf 3293473) (lf 10537312403) (lf 10537312403)) (node (lf 15906250925) (lf 126457259802696) (lf 15906250925) (lf 15906250925)) (lf 127008023060679) (lf 1843297)) (node (node (lf 10404369013426501156891) (lf 3309935) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 29140480991253) (lf 1053962173263995074) (lf 130857454854342)) (node (node (lf 53330676293657) (lf 14362402902) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205571098) (lf 8855378520966094717072) (lf 68727060930661)))) (node (node (node (node (lf 9518817198302440767492) (lf 7584210991) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422855203) (lf 11275477032) (lf 3422855203) (lf 3422855203)) (lf 35738221977645) (lf 52232641470535)) (node (node (lf 647215) (lf 17248944320) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 15033172020) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595480224) (lf 53332555816989)) (node (node (lf 100615985488019) (lf 3178813) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 15033204832) (lf 11745452199) (lf 11745452199)) (lf 3246987285079943315464) (lf 123709890896033)) (node (node (lf 6241394717) (lf 12214902838) (lf 6241394717) (lf 6241394717)) (lf 105015777091751) (lf 15906611405) (lf 66527500738633))) (node (node (node (lf 1122437) (lf 1080995317645164718) (lf 1122437) (lf 1122437)) (node (lf 55528894308389) (lf 15033573472) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244535) (lf 999917878962077846)) (node (node (lf 663569) (lf 3178765) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 131953610063926) (lf 129204361732267) (lf 129204361732267)) (lf 13624729795) (lf 1826911)) (node (node (lf 18143619751945) (lf 3227975) (lf 18143619751945) (lf 18143619751945)) (node (lf 91882494582086001678942224) (lf 15704457322) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107132035209) (lf 7181459491)) (node (node (lf 2214846491) (lf 15436128358) (lf 2214846491) (lf 2214846491)) (lf 66524816023607) (lf 14966972619) (lf 61030211084363))) (node (node (node (lf 79791760533807327459983364) (lf 132507192074449) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 102264782405656) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372703) (lf 123709622509769)) (node (node (lf 10134659219) (lf 3162391) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 119859653066816) (lf 3288703013) (lf 3288703013)) (lf 56630151028807) (lf 123710025195735)) (node (node (lf 6789122479188201341064) (lf 3277149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691421747) (lf 113813212455107) (lf 61029808365639)) (node (node (lf 14966579355) (lf 11275395112) (lf 14966579355) (lf 14966579355)) (lf 101717107875993) (lf 101553901283135817486237712) (lf 1071986469458493610))) (node (node (node (lf 1679505) (lf 811059) (lf 1679505) (lf 1679505)) (node (lf 8486285992611741450374) (lf 109962437656616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744825) (lf 423388948615282762)) (node (node (lf 30238247673875) (lf 3309861) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709976289488486564) (lf 13422788680) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023109831) (lf 53332690018385)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524986916) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 88521357631641) (lf 15033491552) (lf 88521357631641) (lf 88521357631641)) (lf 105016045559963) (lf 5839151171) (lf 68727060930605)))) (node (node (node (node (lf 1204359) (lf 7449960495) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 12215001142) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 423386749323591750)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 16107044916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 68725987057693)) (node (node (lf 6715326495144419672198) (lf 3162431) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 15033368672) (lf 16040452263) (lf 16040452263)) (lf 3837319128084159954952) (lf 9445746397716005191840)) (node (node (lf 10805813403) (lf 12885991488) (lf 10805813403) (lf 10805813403)) (lf 104465954168998) (lf 6376005711) (lf 66528037642281))) (node (node (node (lf 1105927) (lf 62129856946257) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 15436226662) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4362592303) (lf 66526963769431)) (node (node (lf 1712273) (lf 3293453) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 109963645616186) (lf 102816082649251) (lf 102816082649251)) (lf 55530505150531) (lf 53332690001999)) (node (node (lf 3246879172297385738248) (lf 3293515) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 106114751783085) (lf 1015928) (lf 106114751783085) (lf 106114751783085)) (lf 8560262138234951729288) (lf 59930162520133)) (node (node (lf 2080595991) (lf 16107217008) (lf 2080595991) (lf 2080595991)) (lf 35737953542169) (lf 16040845519) (lf 61030076801099))) (node (node (node (lf 7379382255801213173892) (lf 132507057856721) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811120685952352403462) (lf 119856968712216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 864796144030826654) (lf 15101272217)) (node (node (lf 1220629) (lf 3162395) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 128655746220096) (lf 7315234853) (lf 7315234853)) (lf 98530627489893313900199942) (lf 123710025162911)) (node (node (lf 7969822190145161576584) (lf 3342687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959873587) (lf 129206375243971) (lf 495453140528414758)) (node (node (lf 8191210140627843104918) (lf 12214919222) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565532782744) (lf 123709085573321) (lf 62129722712165))) (node (node (node (lf 1417373) (lf 68726792364093) (lf 1417373) (lf 1417373)) (node (lf 26940786647049) (lf 11275108392) (lf 26940786647049) (lf 26940786647049)) (lf 106115557171377) (lf 423388398255423514)) (node (node (lf 47832447000599) (lf 3309863) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228259887) (lf 126458199326806) (lf 4228259887) (lf 4228259887)) (lf 8486466157489704943750) (lf 436900847076180000)) (node (node (lf 120407194820755) (lf 1106053) (lf 120407194820755) (lf 120407194820755)) (lf 270246767524872212) (lf 6241755205) (lf 66527500755045)) (node (node (lf 123708011454623) (lf 15436144742) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637210) (lf 12470404365078690807826) (lf 110016824881924623630434348))))) (node (node (node (node (node (lf 286725) (lf 130307833036972) (lf 286725) (lf 286725)) (node (lf 7084274890716363292816) (lf 983047) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026805) (lf 1810629)) (node (node (lf 385041) (lf 7449862207) (lf 385041) (lf 385041)) (node (lf 3837174995301750308872) (lf 11275305000) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197728417) (lf 999920078253801626)) (node (node (lf 84023517546408279781031942) (lf 3178801) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243495) (lf 123159932829786) (lf 4228243495) (lf 4228243495)) (lf 57729796874311) (lf 123710025212065)) (node (node (lf 1286173) (lf 10200743941) (lf 1286173) (lf 1286173)) (lf 34638307680279) (lf 14832738507) (lf 62129454243881))) (node (node (node (lf 1597603) (lf 132507192090831) (lf 1597603) (lf 1597603)) (node (lf 93469629776035) (lf 13422362641) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187757) (lf 122610110881991)) (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 109963377180726) (lf 58827831877675) (lf 58827831877675)) (lf 5570617411) (lf 123709890977997)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 983140) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614601) (lf 7181475939)) (node (node (lf 12684894365) (lf 14630469637) (lf 12684894365) (lf 12684894365)) (lf 1515577) (lf 7449731143) (lf 128108608430249))) (node (node (node (lf 1122439) (lf 508967238281003056) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 983057) (lf 1368103) (lf 1368103)) (lf 4228309039) (lf 66526963769417)) (node (node (lf 5570207763) (lf 3260687) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 126456320278586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13758931139) (lf 6376087639)) (node (node (lf 101715094462613) (lf 3162451) (lf 101715094462613) (lf 101715094462613)) (lf 106114751766697) (lf 58829979623499) (lf 486445941139456068)) (node (node (lf 6375858207) (lf 139271) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 62127843434569) (lf 486447590205374506))) (node (node (node (lf 237573) (lf 9445818464107210014928) (lf 237573) (lf 237573)) (node (lf 127005338443943) (lf 131951596797976) (lf 127005338443943) (lf 127005338443943)) (lf 35738356228129) (lf 52233044189267)) (node (node (lf 10182836931263069331460) (lf 3211553) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 15906218155) (lf 119860189937736) (lf 15906218155) (lf 15906218155)) (lf 127007083520195) (lf 1008928926708908190)) (node (node (lf 50031738707987) (lf 3162479) (lf 50031738707987) (lf 50031738707987)) (lf 33538930286643) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 35736342732825) (lf 13422362631) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115755) (lf 132506252353741) (lf 59930565189677)))) (node (node (node (node (lf 286739) (lf 7584211051) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 10200743953) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 120960776175764)) (node (node (lf 647175) (lf 7382745150) (lf 647175) (lf 647175)) (node (lf 128104984289447) (lf 13422362676) (lf 128104984289447) (lf 128104984289447)) (lf 7121298999747529801888) (lf 1810525)) (node (node (lf 100615985504407) (lf 3309875) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 131956025983066) (lf 11879702695) (lf 11879702695)) (lf 57730333745221) (lf 123710025113761)) (node (node (lf 6241361947) (lf 425989) (lf 6241361947) (lf 6241361947)) (lf 279253966913945622) (lf 15906513101) (lf 66528037642341))) (node (node (node (lf 172037) (lf 131407411994831) (lf 172037) (lf 172037)) (node (lf 55528894275619) (lf 14630469649) (lf 55528894275619) (lf 55528894275619)) (lf 103916332482716) (lf 122060287959238)) (node (node (lf 139273) (lf 3178761) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 12214632502) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 3615931174303144902723) (lf 15101305037)) (node (node (lf 31337759301641) (lf 3342661) (lf 31337759301641) (lf 31337759301641)) (node (lf 62126769446957) (lf 15436021862) (lf 62126769446957) (lf 62126769446957)) (lf 128107668906181) (lf 6913024067)) (node (node (lf 14832607389) (lf 819205) (lf 14832607389) (lf 14832607389)) (lf 66524279136309) (lf 14966989007) (lf 128108541313192))) (node (node (node (lf 1122313) (lf 141303419363565) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 92369177608216) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 15101272279)) (node (node (lf 3422773267) (lf 3195157) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 12483264570) (lf 3020251173) (lf 3020251173)) (lf 47833655337027) (lf 6376054863)) (node (node (lf 101715631349909) (lf 3178845) (lf 101715631349909) (lf 101715631349909)) (lf 7084346957107568115856) (lf 12175256455500821782594) (lf 486445941139210276)) (node (node (lf 14966595743) (lf 10200743943) (lf 14966595743) (lf 14966595743)) (lf 94300641436780481776779288) (lf 62128917192781) (lf 131407411765419))) (node (node (node (lf 9887797121271134814212) (lf 9445818464106941382832) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875298467) (lf 100066832859176) (lf 127005875298467) (lf 127005875298467)) (lf 292768064398032928) (lf 51133398278171)) (node (node (lf 10537345173) (lf 3178789) (lf 10537345173) (lf 10537345173)) (node (lf 12684992677) (lf 128656283091016) (lf 12684992677) (lf 12684992677)) (lf 118211393151171) (lf 53332690051161)) (node (node (lf 87421711769747) (lf 3342703) (lf 87421711769747) (lf 87421711769747)) (lf 33538930286629) (lf 1679437) (lf 130857454854310)) (node (node (lf 87045020344130017658339344) (lf 14630469639) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 270248416591036442) (lf 8855446076609906966672) (lf 62129722662989)))) (node (node (node (node (lf 1204357) (lf 7449960551) (lf 1204357) (lf 1204357)) (node (lf 6644080675) (lf 426001) (lf 6644080675) (lf 6644080675)) (lf 35738221977629) (lf 52232641470487)) (node (node (lf 9961593105864873607174) (lf 17248813248) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289417) (lf 819252) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933327044768) (lf 68725718605901)) (node (node (lf 118208171532435) (lf 3195197) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 126458870415456) (lf 12819226795) (lf 12819226795)) (lf 3837283095438648967176) (lf 123709622460577)) (node (node (lf 4093878293) (lf 12482723845) (lf 4093878293) (lf 4093878293)) (lf 105015777091735) (lf 8707854109071898132676) (lf 66527500738601))) (node (node (node (lf 1220741) (lf 1076488969238724782) (lf 1220741) (lf 1220741)) (node (lf 55528894341157) (lf 819217) (lf 55528894341157) (lf 55528894341157)) (lf 4362592315) (lf 122060220711062)) (node (node (lf 1187977) (lf 3195149) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 12214796342) (lf 102815948431523) (lf 102815948431523)) (lf 111063963566275) (lf 53332690034775)) (node (node (lf 48932092846101) (lf 3342663) (lf 48932092846101) (lf 48932092846101)) (node (lf 91882494649641645491191824) (lf 15704490090) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443769540) (lf 106993846205060452603936802)) (node (node (lf 2214846487) (lf 15704342533) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 16040714443) (lf 61030211084331))) (node (node (node (lf 79791760605864921497911300) (lf 141303419363537) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540203047) (lf 105563317338136) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309487) (lf 123709622509721)) (node (node (lf 10403094675) (lf 3211543) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 123158187999296) (lf 4094042157) (lf 4094042157)) (lf 56630687899719) (lf 123710025195727)) (node (node (lf 7969714099905612644488) (lf 3342685) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959857203) (lf 120410416455883) (lf 56631493189671)) (node (node (lf 12819095703) (lf 425991) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 101553901350691461298487312) (lf 129758144315562))) (node (node (node (lf 1286277) (lf 679987) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 117659019165736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691323553) (lf 423388948615282714)) (node (node (lf 47830433718291) (lf 3162407) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 119861129461846) (lf 1433647) (lf 1433647)) (lf 7896134315035445444742) (lf 53332555800657)) (node (node (lf 120407060603027) (lf 57349) (lf 120407060603027) (lf 120407060603027)) (lf 270246767524986900) (lf 5436448837) (lf 130857387475110)) (node (node (lf 106113677910173) (lf 819207) (lf 106113677910173) (lf 106113677910173)) (lf 103916399583387) (lf 5839151123) (lf 68726792429645)))) (node (node (node (node (lf 1335431) (lf 7449927759) (lf 1335431) (lf 1335431)) (node (lf 3615787041520735256611) (lf 12482723857) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570810925) (lf 423386749323591702)) (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 983092) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 12839366271999406604316)) (node (node (lf 7895918115861830975622) (lf 3211583) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040583343) (lf 15033401440) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 9445746397716005126304)) (node (node (lf 10537361557) (lf 13422362629) (lf 10537361557) (lf 10537361557)) (lf 104465954168982) (lf 7449747535) (lf 62129453998121))) (node (node (node (lf 73735) (lf 62129856946225) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 15704342545) (lf 95119098552483) (lf 95119098552483)) (lf 4362592287) (lf 53332287348761)) (node (node (lf 1204243) (lf 3326221) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 117660227125306) (lf 129204361715875) (lf 129204361715875)) (lf 55530505183301) (lf 6510338135)) (node (node (lf 3246879176145877778440) (lf 3342667) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 132503030849709) (lf 8560262142083443769480) (lf 59930162520101)) (node (node (lf 4228112411) (lf 983045) (lf 4228112411) (lf 4228112411)) (lf 66524816023605) (lf 8781650092566125297862) (lf 61030076801067))) (node (node (node (lf 7379454313395251101828) (lf 141303419347153) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 123155503644696) (lf 96218610196643) (lf 96218610196643)) (lf 860289795624386718) (lf 14564270233)) (node (node (lf 29138736029715) (lf 3195163) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 131954281152576) (lf 7315365933) (lf 7315365933)) (lf 98531217785703672605851654) (lf 122610245099727)) (node (node (lf 7969822190145161560200) (lf 3228003) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405347) (lf 129207314784459) (lf 468430992672604198)) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 132505178595529) (lf 68727060930667))) (node (node (node (lf 1679517) (lf 8389492828) (lf 1679517) (lf 1679517)) (node (lf 2066251531580122365960) (lf 126455112319016) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115557171361) (lf 122610379350171)) (node (node (lf 47832446984211) (lf 3162411) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449485359) (lf 128657222615126) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 436900847076114464)) (node (node (lf 120409073901723) (lf 139269) (lf 120409073901723) (lf 120409073901723)) (lf 1499191) (lf 7315497029) (lf 57731273498697)) (node (node (lf 106113677893785) (lf 15704342535) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 1810649) (lf 132507057873101))))) (node (node (node (node (node (lf 548869) (lf 131957301805228) (lf 548869) (lf 548869)) (node (lf 8264866511433774596240) (lf 1106040) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311931) (lf 14832672917)) (node (node (lf 647185) (lf 901214) (lf 647185) (lf 647185)) (node (lf 101716168335525) (lf 12214255668) (lf 101716168335525) (lf 101716168335525)) (lf 141300197695665) (lf 122060556427418)) (node (node (lf 87421443301523) (lf 3211569) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 14630551642) (lf 7449468967) (lf 7449468967)) (lf 44535120453641) (lf 123710025179345)) (node (node (lf 2214830107) (lf 10201636888) (lf 2214830107) (lf 2214830107)) (lf 30239992635415) (lf 15906480331) (lf 66527500755017))) (node (node (node (lf 873787397950718084) (lf 132507192090799) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 13422960712) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 122610110881943)) (node (node (lf 1695919) (lf 3293443) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 117659958689846) (lf 58827831894059) (lf 58827831894059)) (lf 6644359235) (lf 123709890977949)) (node (node (lf 13745439023113) (lf 3178821) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446959) (lf 1015908) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906183) (lf 6778806339)) (node (node (lf 14832378013) (lf 14630821978) (lf 14832378013) (lf 14832378013)) (lf 35737953558581) (lf 7449862223) (lf 132506789159081))) (node (node (node (lf 1237127) (lf 508967238280806448) (lf 1237127) (lf 1237127)) (node (lf 30239321546787) (lf 1187960) (lf 30239321546787) (lf 30239321546787)) (lf 4228309023) (lf 53332287234073)) (node (node (lf 1812127763) (lf 3293455) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 128655343566906) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13758963909) (lf 52232909938719)) (node (node (lf 101715631349911) (lf 3227987) (lf 101715631349911) (lf 101715631349911)) (lf 132503030833321) (lf 50033081278531) (lf 486445941139456036)) (node (node (lf 10805829787) (lf 1187847) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 62128917192783) (lf 495454789460115498))) (node (node (node (lf 368669) (lf 9445818464107210014896) (lf 368669) (lf 368669)) (node (lf 127005875314855) (lf 10201530392) (lf 127005875314855) (lf 127005875314855)) (lf 35738356162593) (lf 52233044189259)) (node (node (lf 86321931657363) (lf 3244321) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 123158724870216) (lf 11879686309) (lf 11879686309)) (lf 118211393167559) (lf 1008928926440472734)) (node (node (lf 10404224882845128286226) (lf 3211631) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638579237) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 53328528777241) (lf 13422878792) (lf 53328528777241) (lf 53328528777241)) (lf 279256166205636650) (lf 132506252353737) (lf 68726792478797)))) (node (node (node (node (lf 548883) (lf 7584211047) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 10201735192) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 1761367)) (node (node (lf 385055) (lf 141303419248833) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 14362001460) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545776) (lf 53332555817037)) (node (node (lf 118208171548823) (lf 3211577) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 14630715482) (lf 12819243183) (lf 12819243183)) (lf 48933166948361) (lf 141302345490593)) (node (node (lf 2214830101) (lf 1089588) (lf 2214830101) (lf 2214830101)) (lf 252231819058266134) (lf 14832738501) (lf 62129454227529))) (node (node (node (lf 303109) (lf 131407411994799) (lf 303109) (lf 303109)) (node (lf 29140078370853) (lf 14630920282) (lf 29140078370853) (lf 29140078370853)) (lf 105565801250972) (lf 122060287959190)) (node (node (lf 270353) (lf 3211529) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 126456051843126) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13356277955) (lf 15101304989)) (node (node (lf 48929945346057) (lf 3162439) (lf 48929945346057) (lf 48929945346057)) (node (lf 62126769446953) (lf 15436054630) (lf 62126769446953) (lf 62126769446953)) (lf 128106595131529) (lf 6913024035)) (node (node (lf 8117414157133615939732) (lf 1089636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558569) (lf 16040730831) (lf 131957033337000))) (node (node (node (lf 40134926082057) (lf 132507192107217) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540153895) (lf 10200973336) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 14564384969)) (node (node (lf 5570256915) (lf 3227925) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 109964048269376) (lf 4094009387) (lf 4094009387)) (lf 56629748359235) (lf 6376054815)) (node (node (lf 101715094446217) (lf 3195229) (lf 101715094446217) (lf 101715094446217)) (lf 8855234388183685070992) (lf 12175328513094859710530) (lf 1892455)) (node (node (lf 10671579287) (lf 10201653272) (lf 10671579287) (lf 10671579287)) (lf 106115288719529) (lf 62128917192777) (lf 130857723322570))) (node (node (node (lf 1286289) (lf 9445818463007429755056) (lf 1286289) (lf 1286289)) (node (lf 127005875364007) (lf 102265856147496) (lf 127005875364007) (lf 127005875364007)) (lf 292766964886405152) (lf 52232909905995)) (node (node (lf 702645114753925252) (lf 3195173) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15906218149) (lf 131954818023496) (lf 15906218149) (lf 15906218149)) (lf 127007486173379) (lf 53332690051153)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 33538930286613) (lf 5167996997) (lf 1071984270166769830)) (node (node (lf 87046200935750735069642768) (lf 14630838362) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279255615845777434) (lf 8855446076609772716176) (lf 62129722662957)))) (node (node (node (node (lf 1335429) (lf 61030076833839) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 1187892) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 47834326425623)) (node (node (lf 1302673) (lf 141303352131776) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 15435874356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602263833815416992) (lf 68725718605853)) (node (node (lf 118209782145171) (lf 3277117) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452267) (lf 128657893703776) (lf 16040452267) (lf 16040452267)) (lf 3837319124235667931144) (lf 9445746397716005191888)) (node (node (lf 6241361941) (lf 12483338298) (lf 6241361941) (lf 6241361941)) (lf 101717107859607) (lf 1695823) (lf 57731139051561))) (node (node (node (lf 1351813) (lf 1974385) (lf 1351813) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 1187940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211743) (lf 1777753)) (node (node (lf 1319057) (lf 3244301) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 12214829110) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 53332690034767)) (node (node (lf 31338296188937) (lf 3162443) (lf 31338296188937) (lf 31338296188937)) (node (lf 91882494649641645356941328) (lf 16107110512) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7969930299079227113608) (lf 59930430972003)) (node (node (lf 4228128799) (lf 15704563818) (lf 4228128799) (lf 4228128799)) (lf 66524279136281) (lf 14966972615) (lf 59930565173323))) (node (node (node (lf 110512261243017) (lf 132507191877809) (lf 110512261243017) (lf 110512261243017)) (node (lf 88858040197222780681601030) (lf 109961363914776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309471) (lf 119311441666201)) (node (node (lf 10403111059) (lf 3227927) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 12885721152) (lf 7315267629) (lf 7315267629)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 7969822190145161576596) (lf 3277151) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557187619) (lf 129206509478091) (lf 61029808136231)) (node (node (lf 14966579351) (lf 1105972) (lf 14966579351) (lf 14966579351)) (lf 105565532897432) (lf 114912858317001) (lf 130857655943338))) (node (node (node (lf 1417349) (lf 6577340466) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 119858042454056) (lf 1384489) (lf 1384489)) (lf 141300197744817) (lf 423388948615217178)) (node (node (lf 30238650343447) (lf 3211559) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719403) (lf 123159664394326) (lf 3288719403) (lf 3288719403)) (lf 8486430125394151096454) (lf 53332555735073)) (node (node (lf 120409073885339) (lf 1105925) (lf 120409073885339) (lf 120409073885339)) (lf 252230719546621972) (lf 6241787981) (lf 1908841)) (node (node (lf 106113677910169) (lf 1106020) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 6107586627) (lf 68726792429613)))) (node (node (node (node (lf 1597575) (lf 7449927727) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 12483436602) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 396364601467912214)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 1015860) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570601027) (lf 12839492372788972978204)) (node (node (lf 7896026202252887867526) (lf 3244351) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8781505959783715651750) (lf 15435874404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 9445746397715736690848)) (node (node (lf 12684861595) (lf 13422862408) (lf 12684861595) (lf 12684861595)) (lf 101167352037526) (lf 6375989323) (lf 66527500509225))) (node (node (node (lf 188423) (lf 62129856913489) (lf 188423) (lf 188423)) (node (lf 92370051022980) (lf 15704662122) (lf 92370051022980) (lf 92370051022980)) (lf 4228341815) (lf 66526426882121)) (node (node (lf 1543675923) (lf 3162383) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 119859250413626) (lf 129205167055019) (lf 129205167055019)) (lf 11953832472922519257092) (lf 53332690001951)) (node (node (lf 3246879176145877762056) (lf 3178833) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 106114751783081) (lf 8560262142083443753096) (lf 55531981545509)) (node (node (lf 6375596059) (lf 1089656) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 1712209) (lf 495455339820105802))) (node (node (node (lf 237585) (lf 141303419347121) (lf 237585) (lf 237585)) (node (lf 100616656707747) (lf 10201366552) (lf 100616656707747) (lf 100616656707747)) (lf 1581121) (lf 123709622395033)) (node (node (lf 29139004497941) (lf 3244315) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 12885884992) (lf 11879686315) (lf 11879686315)) (lf 98531217821735768159698950) (lf 122610245099679)) (node (node (lf 1269787) (lf 3195245) (lf 1269787) (lf 1269787)) (lf 3691405331) (lf 120410416439491) (lf 495453140528185382)) (node (node (lf 35736342749209) (lf 12483354682) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399019) (lf 132506252353743) (lf 62129722712141))) (node (node (node (lf 1679533) (lf 8389492796) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325284) (lf 128654135607336) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197728441) (lf 121510733373595)) (node (node (lf 47832447049751) (lf 3195179) (lf 47832447049751) (lf 47832447049751)) (node (lf 3154468903) (lf 131955757547606) (lf 3154468903) (lf 3154468903)) (lf 44535120453701) (lf 436900846807679008)) (node (node (lf 120409073868947) (lf 1187845) (lf 120409073868947) (lf 120409073868947)) (lf 34638441930791) (lf 7315628109) (lf 57731273498665)) (node (node (lf 123705863938201) (lf 15704580202) (lf 123705863938201) (lf 123705863938201)) (lf 103366643761306) (lf 14832836757) (lf 132507057873069))))) (node (node (node (node (node (lf 155655) (lf 1957999) (lf 155655) (lf 155655)) (node (lf 8265006124671624773776) (lf 1015815) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504365) (lf 1810581)) (node (node (lf 253959) (lf 901182) (lf 253959) (lf 253959)) (node (lf 128104447402149) (lf 12482723892) (lf 128104447402149) (lf 128104447402149)) (lf 141300197695649) (lf 120960977551514)) (node (node (lf 100615582834835) (lf 3244337) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 126458467762266) (lf 7449600047) (lf 7449600047)) (lf 57729796874309) (lf 141302345490649)) (node (node (lf 1946378261) (lf 11274616837) (lf 1946378261) (lf 1946378261)) (lf 34638307581975) (lf 14027432133) (lf 66527500754985))) (node (node (node (lf 1089541) (lf 132507192058063) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 14362001425) (lf 29139809902627) (lf 29139809902627)) (lf 105565801365676) (lf 119311441649815)) (node (node (lf 927837191354318982) (lf 3326211) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 119858981978166) (lf 58827831861283) (lf 58827831861283)) (lf 5570650179) (lf 14832853197)) (node (node (lf 31337759301653) (lf 3195205) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737416605737) (lf 128658296356966) (lf 35737416605737) (lf 35737416605737)) (lf 128106595147913) (lf 6778806307)) (node (node (lf 12684861589) (lf 15033171973) (lf 12684861589) (lf 12684861589)) (lf 31339772813353) (lf 14027448523) (lf 131957033582792))) (node (node (node (lf 1368199) (lf 508967238012370992) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 1015825) (lf 56627600613411) (lf 56627600613411)) (lf 96111964126363120197550110) (lf 66526963769369)) (node (node (lf 3422740499) (lf 3326223) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064422562) (lf 131953878499386) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 918844288368394372) (lf 6376087631)) (node (node (lf 119307817394327) (lf 3277139) (lf 119307817394327) (lf 119307817394327)) (lf 132504104607917) (lf 58829979639883) (lf 468429893160960036)) (node (node (lf 10805829783) (lf 1105937) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 53331750395977) (lf 131407546245323))) (node (node (node (lf 630813) (lf 8892402629997261095088) (lf 630813) (lf 630813)) (node (lf 100617059360931) (lf 10201563160) (lf 100617059360931) (lf 100617059360931)) (lf 292768064666533936) (lf 52233044189211)) (node (node (lf 10268876947) (lf 3277089) (lf 10268876947) (lf 10268876947)) (node (lf 12685025453) (lf 13422592072) (lf 12685025453) (lf 12685025453)) (lf 127007486189767) (lf 1004422578034032798)) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661834789) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 53330676293661) (lf 14362001415) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636634) (lf 8265082710607389065360) (lf 68726792478765)))) (node (node (node (node (lf 548899) (lf 7584211023) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 11274616849) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 48934106488855)) (node (node (lf 647199) (lf 17248944352) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 14630469684) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545760) (lf 68725987057755)) (node (node (lf 118209782161559) (lf 3277113) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 14630748250) (lf 16040468655) (lf 16040468655)) (lf 3837319128084159971396) (lf 123709890961617)) (node (node (lf 4093911069) (lf 12214255621) (lf 4093911069) (lf 4093911069)) (lf 279253966913847318) (lf 15906480325) (lf 62129454227497))) (node (node (node (lf 565253) (lf 1080995317913600174) (lf 565253) (lf 565253)) (node (lf 55528357437477) (lf 15033171985) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 118761685827734)) (node (node (lf 401425) (lf 3227913) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 128655075131446) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 1008927827197264028)) (node (node (lf 48932092846103) (lf 3211591) (lf 48932092846103) (lf 48932092846103)) (node (lf 91880723694654925561987088) (lf 131957099724906) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107668971721) (lf 7181459523)) (node (node (lf 1302559) (lf 15435874309) (lf 1302559) (lf 1302559)) (lf 35737953558553) (lf 13893198023) (lf 1925227))) (node (node (node (lf 79790579942186610048679940) (lf 141303419363561) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003266595) (lf 100065759117336) (lf 56628003266595) (lf 56628003266595)) (lf 106115691372719) (lf 14564384921)) (node (node (lf 3025491222364862709779) (lf 3277077) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315234859) (lf 117660629778496) (lf 7315234859) (lf 7315234859)) (lf 47834058006599) (lf 105784551419033653416149022)) (node (node (lf 119309428007061) (lf 3244381) (lf 119309428007061) (lf 119309428007061)) (lf 8855301943827497320592) (lf 12175328519692063703115) (lf 57731273482279)) (node (node (lf 12819095707) (lf 11274616839) (lf 12819095707) (lf 12819095707)) (lf 106115288719513) (lf 101553310987325458780586000) (lf 130857723322538))) (node (node (node (lf 1417361) (lf 811091) (lf 1417361) (lf 1417361)) (node (lf 6715398561535624495238) (lf 105564391079976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691389089) (lf 52232909905947)) (node (node (lf 1237015) (lf 3227941) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 13422755912) (lf 15906349229) (lf 15906349229)) (lf 127008023044291) (lf 53332690051105)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 33538661720085) (lf 6241755211) (lf 127558852591782)) (node (node (lf 87046201075363972919820304) (lf 15033171975) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105016045559979) (lf 6107619411) (lf 68727060930637)))) (node (node (node (node (lf 1597573) (lf 7449960527) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 12214255633) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 52232641372183)) (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 15704342580) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 68725987057741)) (node (node (lf 118209782210711) (lf 3309885) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226791) (lf 131956428636256) (lf 12819226791) (lf 12819226791)) (lf 3837319128084159971336) (lf 8302034753247350751392)) (node (node (lf 6241624093) (lf 12885426181) (lf 6241624093) (lf 6241624093)) (lf 105015642742935) (lf 5436465223) (lf 66528037642313))) (node (node (node (lf 1613957) (lf 62129856946281) (lf 1613957) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 15435874321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4362592311) (lf 53332287348809)) (node (node (lf 1450129) (lf 3260685) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 105565599039546) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 6510338139)) (node (node (lf 3246879176145877778452) (lf 3195211) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 97318524526761) (lf 16107143280) (lf 97318524526761) (lf 97318524526761)) (lf 8560226109437932765320) (lf 57731139264549)) (node (node (lf 6375612447) (lf 16107044869) (lf 6375612447) (lf 6375612447)) (lf 35737953542185) (lf 16040714439) (lf 59930565173291))) (node (node (node (lf 6198790635083801870468) (lf 141303419347177) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 117657945423896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 864796144299262110) (lf 15101272265)) (node (node (lf 84672462880915) (lf 3277079) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 126456722931776) (lf 4094009381) (lf 4094009381)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557187603) (lf 120410282221763) (lf 495453140528414790)) (node (node (lf 14966841503) (lf 12214255623) (lf 14966841503) (lf 14966841503)) (lf 101717040758936) (lf 123709085573325) (lf 1941613))) (node (node (node (lf 1679493) (lf 66527500640313) (lf 1679493) (lf 1679493)) (node (lf 22542605918217) (lf 123156577386536) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744801) (lf 414381199000682522)) (node (node (lf 47830836387863) (lf 3227943) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 14362116182) (lf 3288719399) (lf 3288719399)) (lf 8486466157489772093574) (lf 436900847076180048)) (node (node (lf 102815008776339) (lf 1089543) (lf 102815008776339) (lf 102815008776339)) (lf 270245118056103956) (lf 7315529805) (lf 62129454243941)) (node (node (lf 123705863954585) (lf 15435874311) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637226) (lf 6107586579) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1335443) (lf 110620845065368920025317422) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 12885426193) (lf 11476967587) (lf 11476967587)) (lf 95507501207548606221221916) (lf 423386749323493398)) (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 102266795671606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 12839492374438441746460)) (node (node (lf 7896026205551422750854) (lf 3277119) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450033) (lf 15704342628) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 9445746396616225063072)) (node (node (lf 14832345243) (lf 14362001413) (lf 14832345243) (lf 14832345243)) (lf 855785096552431766) (lf 7449731147) (lf 132506789404873))) (node (node (node (lf 319495) (lf 62129856716849) (lf 319495) (lf 319495)) (node (lf 94569074278532) (lf 16107044881) (lf 94569074278532) (lf 94569074278532)) (lf 4228341807) (lf 48934106505241)) (node (node (lf 1812111379) (lf 3211535) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 123157785346106) (lf 129205167022243) (lf 129205167022243)) (lf 11953940561512599404548) (lf 6510338127)) (node (node (lf 88520954929301) (lf 3211601) (lf 88520954929301) (lf 88520954929301)) (lf 132503030849705) (lf 1663051) (lf 59930430971941)) (node (node (lf 4228112407) (lf 1015813) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 53331750412365) (lf 495455339820105770))) (node (node (node (lf 368657) (lf 141303419314385) (lf 368657) (lf 368657)) (node (lf 127004935774371) (lf 126454038577176) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260913) (lf 1008925627905540248)) (node (node (lf 10182728842672787832836) (lf 3277083) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11611234469) (lf 12885917760) (lf 11611234469) (lf 11611234469)) (lf 113812943986883) (lf 1008928926708973774)) (node (node (lf 50031738724379) (lf 3309933) (lf 50031738724379) (lf 50031738724379)) (lf 3959840787) (lf 129206509461699) (lf 495452590436827174)) (node (node (lf 53328528793625) (lf 12885426183) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399003) (lf 123709085556937) (lf 68726792478821))) (node (node (node (lf 918828892453732484) (lf 8389361724) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174991453258285064) (lf 131952670539816) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115557105825) (lf 122610245001371)) (node (node (lf 84022336846697872777953286) (lf 3244331) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243499) (lf 14362280022) (lf 4228243499) (lf 4228243499)) (lf 48933166964805) (lf 436899747296051232)) (node (node (lf 837756402579759250) (lf 1089553) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638441930775) (lf 14027432139) (lf 66528037642343)) (node (node (lf 123708011454621) (lf 16107044871) (lf 123708011454621) (lf 123708011454621)) (lf 104466155389082) (lf 1777861) (lf 131957302051020))))))
set_option maxRecDepth 524288 in
private def p2312865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f7e4c58bfb131e00044c183d113762ee44cd8b53133e18f40778ba496a700044c1864f13760004077897d12ea2f7c4c58c57186e0eec1d58997131e18bc31685b50db22d4c0534c3798ae262c0778bfb1886263a5efc9bb1316269c5dc899b0c86315c077862f099230dc1d58bde986f26ec5dc899b0c86315c26489bb1772266c0778bfb17bf312c5ef4bb98002260c32d800113060154077898b186e0564016802b1772311c1008959132d2ee66208bb90f462f4a5dcc0ef131630dc000898300aa055c07389bb02b206845dc899718ba0eac4c78c510982316429c4c5192ea009c6284c59931630dc620800113060154077815902ae06845dc899703ea31645e94c5d81de3172620c001130603bc02a898b186e055c07389bb12ea009c3ba8c5f0756263c62085390982314662980249883262c4dd8001130601540778c3702b2055c0d08c511772265c0fa877518b231044d74c5f8002260c02a80ef131630dc0ac8157034231445dc899718bb2fec4c78c0d18b72ed44c94c518eea00044c180ef00aa262c61b8159137607dc62089af18a231664be897509ce029c131829d061e1daa5dcc9bb077611744be820717f6028c5dc898e986f00044c1802d00560e8c61b4c518a7617946284c57874600b44c5802b000230dc4c14c5589ca18ba629c25d073931464db878b1355313e35d86fc98971e146254bdf97be263a626c7750edd312e01780290a292e965d28bde98931b5c2728630988f0e8c4dd8001130603bc0ac8201132e0eec4c54b53889e2d4c1cf4c45904e1da2621c62f0c5a16d45dcc0ef177131063bc89aa987f0e8461ec42f111130ee274862e9873201c4424c3787a222844c74c358f42219a619c4c90ee530c621e8bec985f26cc3ef89aa974b00bc0148785174930b621b88869857090c1ce4c298d76309a5dccbb513262ee41cd4c27886e22225ebc32d05052f4e5e989ae800326ec00083c113152f4e5df89aa923f024c22388c312ce247a000c00101f2263c4dd80ef17a62f5a489c97112252f5e4cb898b176a264c6068449079a0e844c3824317ae1e4c4d54c2589a61d5a5e9c02d0056262c4acc379082a26fa000c0ef000226ec4cf898b184a263c5e9899707822ed44c98c0d08920f341d08987048625645eb4bd3878200b4015802906f204f42308bd2984b26ec1e08bfb805a00ac45049598f0e1e744ac4bb18b322fea4accbb1135d231e4ac88a9812622a44634c23911611ac41f86fc9843102c1f34c1f8b9a1bf260ec42f17d93026217839a97f312b427a48a186a20dd2097c4c90c650006604899f025e18d44dd86470c92269c4cd8c1d132e308460f897d12ea03bc4cf862d174216d436c80a705e613a44d786b1099206fc4cb800112e62fe44db85e51846040c46a898b114224745da844698470d041c38885100e21ac3ba875b0e4226aa610c0ef0c8e269c324899b0c6a22344db8bf997422fe4274880d135d30764dd899f0c92266c31a8c1d183f03bc31a8bd0983b267c077897b000225cc0df84370872040c46a88a1174218b446084e90d62024c4d78c1b9036221260cc6bf1115305e4068c158e421d5a609c4d318231c843ad4c0f8e4220343bb8758981b11241cd4c0b84ca1daa604c6411375301e2748768980b0e8c1cd4c03805600a409e4c01851612325ffc317014d2ff635f86fd17f7166c4424bf997c218b25fbc6d10c592fd6274863097e710041fc475f90261d7a46cc96f11b12fc644485a5110d236e4b888da97df1fa43bb8b9c97db1aec4444beb910a0c1c2234be9901e22125f3c34909252f96202887e97c71b6c2b0868897c31ac44424bdf935e2f76132839c97b71adc4444bd383d22f4c4d34bd98d6218b25ebc02d005209fa5eac6dd0c652f4e3258bd18c5a2f3e3588888979b192c3164bcb900e221a5e4c5630d112f1e3508684978b1ca44098756978720344434bbf8e422efa5e0c7a5136e1fa44d54bbf805e00b43a34bbd8d1e21fa5ddc4d10ead23de4b688f6977325f44ba845508a6029a5dbc6190b4622125dac353176700b401583749763266c5d7c4e917412eb626b86190b4a1d5a5d5c6d90e392ea6274876e974f2304498c96d12612e962698514974713243b74ba18c9a18ba2cbc02f005214542cb8518973f0d4c2058370973b1c843a24b9b926a25bc4924b8f8b6e2e3a5ccc2bf0fa92e5e39187d90f7d2e5641087d497271c8c3ef87bc97231f7c5b04b8f8636029a5c6c7230f892e2e2c282e300fd2e2625a84b2970f03f407d8b8584a2094c5accb5900212e0e0b683f8970305f43424b7f899216ea5bec0f907152dee126838896f31f3c3ea82ef0b0a01fa5bbc31704452dd6112822296e722fc5b8c06b113b22744594b6f912e00425b6c01100d6225c4b788b096d71e2c3a24b6796ce22f25b4c93516cf25bc49e4b65887a221a5b1c7e916c3105443e4b5f8b6a18a43724b5d89d218aa5adc55d09652d66049889b12e222fa5abc8bf01252d5625787cc96a7098405380b3016a28345a8c3d102b12d3e087862e969b13a45a5c2650edd2d2654a877f15312d1e1dd8aa0968b2d1457a864315c12d1631c863d15c92d0e551863d15492d0659f8aa107762a1259fc3ab07622a2259ecb3d16462cac3bb8b34967b2cf458e877f16412cf63bc878b16512cee0bf801300fd) (q (ReplayFast.packedGroup 6 0x100443d87d7192e31a43578d171a36224c67f8a391ace28546928a1d08920fe433e85fb146a1f7c3158721147a13246684cff8d1621fc200887b1a2a290467f8a1d1a4a285267fc7d70d5e11241fc8a350cfa1f7c6a28cff1479346e35086ae992f292468a8a41017202dc05a868b10f621fc3eb840110d2201c443842f092235aa634ca491a2a29043458a1918d202e405b80b510f621fc3eb840110d2201c64b8886994302e405b87d710d220846b78a3c98d328645248d1b1942345435786a114622904345887b10fe10046348d57143931a63a689c5015210f41ac8b6507120c146348d6f8fbe28d26abc7d70d5e345c51a87df1a8a28f442787cd0bf619f450a83f90c5a0d44696c42f1a59328650c8a491a2a290468b868b1472328421b8a21111a28c46b3887b10fe28d416d8401143210f450e84371442110c222842f138a02a44be87210fe6355c40d8883012622fc45e897112de22cc49e806b031e1bec37c86430ba1355e05b80b5091628643ac8757049a1324508863307a6355a650cca101de345c6b6c5fb0c5932866508a189ad728846358a149943346c650838a9ad3208444c4d678ef228d26b2ca0d021e28626b1cc73110d325e2178491192d358621e838a9abf008427781190c65334666887cc9abb090c62f4d5b900e1f3a6acc3d30915355e04a89c90232355606a83f89a5734ac1ba4d53899218aa6a8c23106e9353e05c80b31392026429d853d098213e26a6cd2d0c59352e390887499e718dc6794cef900e33ba6a4c88d144229146a3c3bb1429351605c80b70fae1f7c433882114791abe68b80b90bf602d403680710d5e1c745248a350d1628546898a41111a31ac5104d4384be1daa6a0c04d04fd33ae68d8ceb1431339e217843319cd34fe28482829a7b10cc4434d3b8fb234e639187449a6f0e1c3ae48c19182024a69ac4d30c3934ce21e888898ef0f2463b8a109a631f6c43d4d2f8a6a2892696c0ef071534ae1188a109a5303bc30f4d278bde335a692c40b10fd348e077861a9a431e7c51c87211469347e2178d1d8802122a68dc3ab142934663eb887a9a2f34545208a490d621a2c05c80b70132025450a8885111221fc43d8c6b100e10bc200840b0fae288450e8869111a0fe433d86e29a2b29243458a351a271fa443d4d1188922872687c7290ead34362e686430ded342e1a883709a1313246684d07816a02cc1d183b1078e2864506810f0c9e0562682c10f186d33863238ce09a0708c45ce4d0184621d1a67fc84f0f9933f667b886899f730e43e64cf9901a221267bc7d70e852e9e5d3809299eb09343ac4cf38b9a1bda678c10f079e0562675c0b501660e8c1e08cea99df202c676c7cd147933ae5068ce9821e0562673c3f91439339605a80b307460f1c671c159141933860f486f899bf100443f4cdd84620de266dc32d0501336604c80950dc9335e07c861a99ab0cb44214cd3900e219a668c8070ead333e4058884999b1aec37b4ccb83be1bf263bc0b701660e8c1da8c76999309ac3b94cc784d61dba662c43317b5330e05b80b30eea1e4c14f8a109983202c65fc6bb110932f621b8388997717344204cb98b9a212265bc4d30eb532d605b80b304ca0a52659c3cd052932c625d8742995f12dc2658514995b17c45b74cab8fbe2202654c2790279329e3ef887c994b201c3b44ca387460e34650c3511429327e39187d90f161d0a64ec1e301ba04da64dc42f0741226e4b8889a993317344058840992f10dc5104c9583ce2dce5b980929927132430e4c9185ae0b442364c8f81f20e32646c3510715322e3e287bf0ae2152a644c8131859321e06e8372990b204c3ac4c83877632061a9840306e131fe3d1876898fb09941d04c7b916201aa637c3d3142124d62178886913328f44be80b7016602a404b806f149231bc5188a45146a285439187df10f621f434786970d32100420d840b00d628744588899117a24d463d83f705420b0c3e187bf0442087c2cf854b09361d0c3ba87930532284263dc9c5015210bc44388891032205c360809298ef0a741328a1898df31bc3258a2898df31dc3ba8c6f148a1c1c2fd8a3d149202e405b807100de28d4401878b1482219c4038b93110a14fc3618681145931de63b8657144931de51e8a4918ee28d263cc42f07ed31de4e2897d01521c8c3ef87430e8a21ec43e84bb096e0b5c0cb806b1162285463ac89904560d9c44b88750be600425b7c89916dd31ce2178c7188021242637c5fb017202d438d86b1147a02dc038806f110a201c4058a41100621a2636c4d30c3131ae20a887e98d3221c44485a50d820a9e049881f118a255c4b442a385460a9c339867102be058c2a4854316d910a64b78934884f10a403c842698cf0f34632c2650539318e4148c6184d21daa62fc3cd073131162788c4498bb16444014c5989de31643b486331052209c08b80a698b3008c27787690ede20a41374c57905221aa628c3bd1897013409e451f8c5a147c3194c47838e074c2484b5387a608040ac495993762d4c4c38959077e262a621c65d0e393106273876892b3262c4ac89970002260c5fd898f079e317261bc64f0c5d25665a989871376262c1e2802d005625625efc6d70e292ee63cf876a974b090c13f4b5381de2f7c1d189bb13160eac4c78bb913362d4c4cf863d1749) (ReplayFast.packedGroup 6 0x25e601a8dae80b700c402d40578062015a02cc03100b101460558050809f02ac02740538156014a028c03b00a1013e01d804e80a700ec02940a792f2029a00ec01d014d006e00d80a6803300640534025940200924eac9e9004927464f08024939b276401249c9941200924e3c9f1004925d6502802492e327f4012496f93ca00924b6c9d50049259e4e6802492bb27e4012495b93ea00924abc9d1004925364ee8024929327b40124947939200924a2c9c70049027604e80248137026c012404980920092023c0470049010e0218024807300e4012492392ea009204fc09f00490116022802480d7248c035401192460042049c957012522964ab88a49273255c49c48e992ae23a245bc967116d229e4b388a69147259c451473392da1cca45dc96d1175227e4b6889e91df25b447748d592da2352466c96d119922be4b688ae928725c44ae493792e2253248cc971126d23f64b888fc91db25c447648cb92e2232a462c96f1189242e4b7891891f725bc47d48f392de23ca468c96f11a11cce4ad87328bf3251c2fc48c5928617e2461c9490bf122ee4a285f886c3242c1b04093918a024a45bc8c3012501ae45d806a916b22d403548a7916e01aa008c8a70021229645280109147228c008489f913e00423b8c3b50ee1364e31e8d9298b3007462c4b87807a2e1a5c2c03f170936260248d889abf00746af4897805a225a6c2c7211b0932761dc8c9c8ebf1ca43af4d878092361a6c1c3cf1b05340e3be8d0297f70eac5fd4101807a0402199c0af06650cc60578330866b02bc19a41eb815a07aa0f7c0ad03dd07b605681ec81bf00ac06f40e180560382197c0af065d08e60168238846b00b411a4237805a08da081c03d020503fe01e80fe84af00fc12b4255807e095212cc03f04b1136602084d889bb010426e44db8082136a25ec02f0979173e05885ce80a300a4028404f8052013a071c02b01c5174e05885d28ba302c42e840538052014a6d7c2df1ba535fe05c8d7e97f301245fc44f9809213e2279c04909e513de02484f689eb012427a405b8086016a2f6c0b90bd9179e05c85e68bd702e42f545e9817217a2076c03301d90d3605b834c869702dc1a54203816a080a104c0b50411015e021805680b3010c02c4205816a08125c7c049171d2d7e0ea8b5e8233011408c411b808a046a08ec045023909be023826e823f011408f434f816e0d3a120c0350481081e05a820684e7011c1394271808e09c2263c037098d08fe01a823e847b00d411e4d77816a36ba649c5811aed1dc632080f9071e0e2c121887319261dc244bc7210e561cb40088237112e25bc4754e3f8c82335a71ec87106b608d43a24e3b83d20ee42344e3980fa10b271bc05502b138d627887729c6715843e64e3183f61252717c5b90b5621aa716c8650b5a21b2715c243071138a62b086809c4f158441587cc9bcf15846f34e2580aa14ea711c5610b7538861d48b7c9c3f110c4434e1d80aa056a5d1c243174538260bd83f89bab16a43b448bf84863752459ce0d102e024c45f8971116638243f387e500d5386e0e883f89c33178c38d4e1781b604da70ac7fb0ffa01fa709c19510fd22f645e80929c2315543e64d0f89a6343a707c2d906e112fe28b8519093212fa706c6991c17107443f4e0990fa21ec20e841b0d2e01aa703c307060a0e22702c4451c071b044444e0181ba10741b94dff86a20eac6fec41d10fe37ee0ca8372917301ac4ab88b89bf31b0c6fbc5ef0c3137d63ed887c9be721942c5886a9b9b0d4407c8dcc9be31a5c43d4def8fd221026f6c1ff092137ae2648db5110937a62748c7e9137226c0084de78d161a026f2c32f113b01ac44e89049bc71c843ab8875094613626f0c697093a01ac25e88b5125325b44944ddf85f20bdc1c44ddd857a0fda6edc40107ed37664068cbe924f25c44934dd5900e220c6ea4dd78992187a6eac61f09921db26e9c21f047d374611083f69b9f13243b44dcd87520e326e5c6bb0d161be26e4c3ab0719371e386848a9b8b094439687589b87177c38b4dc18d6e36fe409888496cf2d9c0494dbd89922f843194dbb8d6e22126dcc2bf07ed36de18f8401091936d6358862a9b6712d43a34db184860a526d7c1c5033208126d6c1f902f607626d0cda10ead36ae200887c9b531fa443e4da78dae18aa6d2c68f10f5368e2af84b29b4321bc30e4b79911a1794435480187fe0fdc0ce8b788fff1ffc03e8800925b25bc4964d9f8e8a1d2c39284bc9b3b09941cc4d9b84ca317a66ac78f19a936661ac843d07cd365e2198aa09b2b09ac1d04d9389a6187a6c8c0f90c3d363e34c887f031e1be26c6c4451b171b344444d8989e616a42db88669b0f11545c74ce18d6e33826c2c7790eb5360e228810b07353606562840515b135fe2c585e697ff011c5ff4d7d86a60d4454f4d7b940a029a6bcc7210e462c9a45ec96f117935de25785669ae71abc6b98c969aeb1e7c6a24d739492291451a8c69015225f434586390d7621fc43d86f70df232fc5f6818f05b61fa43ef87f317620c1c458c06b103e22c44b1c96f12c535c604980ff1186259c46b4d6f86a60dc26b5c7df10f5359e121875a9aaf0cb44244d2f817202cc26484d31a5d34563bb874299ff185c28b4c69948a31a45144cd18c9a2d7264bc6a1146131a6524868b10fe))) (q (q (ReplayFast.packedGroup 6 0x1ac436086bf0d762c0479188831dfa2cb46688af11cc6299c774864f1a9a2ad2731c8070f263a2402682fb04fe2d5c1218b710ee612ec2e384c90a25270659c83bf164a08c41a9879306ea3c6c20384090802061456f8a49137e27045238a071d8222244428d33085e110421f8807156a3bfc5968ed90b2a2ec42d18f2d1cc62c0431c8f150c3e076c091848f079e299a731ccd11dd22bc45338e591cc53cb65af824304d609b413e831f1e523cae0e584909e53007400c804696bf0e845af87729db32d5c0498b7112d2207c3f585cb0e9621242bc831f1db21bea793c04d05013c963df85710f893c8e3c98b01137e291c503888716ca10fc55a8b57117a22a45b8890312663ba478e833314ce3a245788de319a22cb2790c24304f93c7e0268518830b0efc5238a070866221c44485a50d82061278ec7eb0b96210277ec2310e42340c40e8efc9d871c8c40c8ec2830b0d4c219840303093c6e1188d6e9e3308c43a54f17966e20345964f15937e291c37c86fd0aea01ac4a9869c830b0dcc1f384671c7611a405f81850642037c46688c09e2716c46494f118e561cb45ac4f0f9032221a786c4e90f3e3c2e41087689e132c4c4068b169e0f15cc37f4f05877e3b3e1a98ece9e071a345b84f01901a2d9277cc5cd0c8a1bda77bc10f02a91bd658d86f515393bbe2fb889e9d7b10cc44446f59d7a3bdc5418b39164a3be411883bf06a61e4c1b8840708120dd406c8bb513da2224442842f088210fc1ef8807161e281c5238b3315be1bd4777886f0ce619e4346859f16e53bbe3a287470fae12d43e6860b0a7e3bba77fc2310e42340c60d8efd8e8e2d5c2bd8b708deb291c50383bf06a60dc42008bb50c6a193c3268a6715e20134744831f0922076c5fe86fd0df22d5c45e85c70de93bee3fc806b12c13be635b8b0e89bb126426e4ef795062c3c59286b71dee1e4c59c4ef7937e291c5038b391d8308c439183bf0e8a3b046b74ef5946e27dc5b94ef386660a0a778c79d15cd3bbe34586749ddb0134775c1e902753ba63278ee7821e18b2772c72f1dc717d443a4ee183d61bfa76fc24b048e2d6276ec68d1db7171c37b4ed983b6124276bccd1175e301c2dc81d50dc53b5619684669da70f3c768c10f07353b3e2038eb3845a0dc237ac8cb0d221bd45b8813b045a3aca766c2830502083412c4ecb865a2792764c54d085231ea151c2a307c93b1e1908b729d5f16dc27947b9877e2ed44448433087e1104442886f0c72186430d8eab008212943a885a31d5e230411387b90e653b162d485e69d7b3af459243238646211a3dcc89f0f723ab275ece99161e2c6c54e8b39137e2c0454185ef0c7208c44f68ebc9d871d145ab87e116e13b064448885102e1f843f184091d7f110421f8b729d7b186430d8eaf11113aee39188749147037c45188ce913b22741994eb98fae340a75bc0ef0735058e0b18b6c9d6b233445a4eaf837e3aac020843f110a168c45b88bd119e239c75986730df2057c7574eb386a61a443468c7b080e0ddc6b780bd077a037a758c5cd0a2d3abe1ef81eb077a35ba756c0c50cf12e9e020843f110a168c5d384da9d5702c405686fc945b28b400e801900362522754c35310e93a7e74f81649d4f23544604ea583d6229c4734ea389b600444994ea191c207aa74fc8db16ad3a7674e83c5077629a274eca6f077e2a2274dce9b07660efc5424e9b94d20eac53549ed880627b274cce9716061b0c57a4e978d6e1aec5794e9586b20e22749cb190d1e2c32748c5ab0b6a14ea747c2bf100117162e585c516e53a3655787df15553a2e53b864314e13a261e4804d05053a1e18a831904453a1613487729d072c8c6538b309d030afc70a87ce9cff38543e64e7d8f3e1da273dc5b50b6212ca73cc049008a18ba73bca511a66293a73ac1e90df539ce2da84f8990b1ca46424e69962a1a3c5844d979b2e39a2738c433087a2a826cbc8891a66365a404c8090f7939be0e8817e9cdb35e4735c7df0e8539a655b8c27153d399e39187429ca3394459787df164139962e68e63809a145a730c5b910621b8605086e48dbf1b8405186de9cbf027c04d86e49cbb213c42b87cc9cb7075408d4e599cb2396c321864914b5396e572864714a9396658c8a650c8a2bba72bc4c50a69390e2608534982f390c60b4e558f1e1e645914e538166016a728c7db0fd22c7a727ca8115922a6c726c9f11645392e588864714b9391e52c80f9154d390e7218af50c82296a4f0c9e11c8e21ea724c1150735391e43e840b15221a3c5474e4585ba1f3a721c6390c8e295a720c9a50c72274271ec9490d1e26926e9c4af098627e26d7cd2510f61fa45494c1796322bfc31d8a64941300cc01b860a940b2a4454686391535280602480470ee527f630a838c93f31f344f4880493eb08841cc49f184622e7a4f0c9e110f527b61a983b704620dc24f4c7cd05c61f524f2c1e9078611b24f0cabf0d1e2af24eec22f173927661a88e3c93ab1ddc60b4025937200924e8c9a113a927364cc89d0939326444e649c7938227224d2c9a9138d25d64de897492e326d44b8496f933a25ba4b6c98d12d9259e4c2896692bb26c44ae495b935a256a4abc98912ad25364ca894c929326944a440a79302029a4a3c981128d25164bf8944808700c4021403992ee00e2491c0271245) (ReplayFast.packedGroup 6 0x36541604fbb8dba3e7c1368b5e9f7328544c6849106820d1c7cf8fb9151a187c0778d9505821f3c5ca8e150ac605bc04d80e903593ee636e81170d021a146ca856302f2026a7d4c889087e110443f887b0dee3c8c206857716e50fa653486611426274c4c586b10d821afc35d8a8d1f521a5c34c8fb7110e3ee45ab88db16e2103443e82cf07ca0fa41af81669f730f2440e8fb9152a1e746688a8a9f6f284c4e9898b087e3ece7db8b569f531aec54686bf0d821ac453483c91426274c4c5887f10f610342078fab1f66221c7d48fb985f620741828a95050233440268a8a9f671afc3608a1313a6262c21f8fa996ae2dc43f98a929eaf293454d8a1313a6262c5488fa90d2e1a647d98d3311122a142178441087e10cc54483cf1da228147ab8fb796e23ed6206887d0fea2a4a7d9c6b10d762a343278ee9150a3a6c1ac8d4d887a35327d8c0ef0c593ea65268a9b1426274c4c58a9110fe21ec5f2840d081e2a247d48d3311122a142178441087e3ebe1e78ee11f5b3b445024fab8f262a4a7d4ca4d1426274c4c58a690d621b0435d8a8d1dd22a1474d8359087a2d947d48643151633445bd8a949f53381c7704fa58afe179a7cfca150032007400d896c9dc33c8c45e8f6f11c215dc7704f4d9e9a1bd47d28f9f077e1bd47a68fa79d2634927cfcf4d0dea3e7c7d2ca771f473e6453a4f9f8dea3e7c7c34fa187ce199c4444f9f9e9a3e7437a4ea19d563c8c37c88bd031a3a827cecf991f37102c78d8b049f331a3c69241b9837203140b34f97837e06d409d4f9583861ae45ab4f8f8e421df43a34f6583763d927a6c6f51e9a3e3c53b4f9391b6059a7c8cd2510fa15f47678f8903160f9a7c7cf87077e2c627c6c3530816349443e857d1d9e38047c4c69b114e25427c3c40b1e362c427c2c57d0d36254c767806a9e9b1bd47a68f851f0e3e244444f8b8036255a7c4ca811efb3a6c1e08f7d14953e1e44486bf0d8238344e78987141e3cb62058d2510fa1a5c1a98d6f07ca221c16c8f2c9f0b1bac1d383bf077a3d7c4444f77817e037a6bdca451dd23b4436e86db089e35ea7b8c01b12e93d7e5598f7114c91bae37586611ebe3ddc601c9bb17f6263a375c6611ebe222469286b10d761bac3778f771806267c77489829d6b3ad406f4f7786a6102c6928e0d07ce222434b86c11ec93d3637a8f771e9a2a0276dc6971db53d3621e8a6b085e198470b83a30782292c7a6843d086610fc2208f838816349443e86971c1a29ac5258f7d139e261c5078f5716e21fd453c4f818b463dfe30f8619019203fa7bec6b10d763ba45394e17887a29ac4e78987141e10cc21f8441085e0d4c2058f7d0c8e3494706887d1ade0dcc34b82d901b6385c5b888a718f622e44428b5711be23ec4af88b3101e059c3fb83eb04560aaa7beca6f139e261c5078a4b079e3df47a6c6391e993df62058d251c1a21f46b7869705b23dba7bcc0bd0be6186a7b7cb711ede2d5a7bbc6f51c9a0ef41df83a31ef23dda7bdc81316553de621e8ab314ca3dc42198add1486280c4dd843f088210bc20583db1a4a383443e86970fae3b4457f863715de2c8c74187f50fd22dc459a8b57110a306c4038b2b0f3e21943b587cf06160d1c13582c09eef1bd47268f67877e0ef47b34f7591c62d5c0f58f738b821bf27b3c43d156629947b88a43140626ec219843f0882102c6c78f571a4a21f434b8f6716e13dc635886bb1dd22bfa7b7c6bf1e462ec434b8ea50df93cee0158029000204e270bc43f087a11041a986bf0d761bbc45b8b571806237c46b8b71059e0fac0b38f3b1c2d3db608781569ed72ec437d4e4d9c9a3d7e2058f1b146539361a98bb31c9a349434b840b10fa383421f84410cc20d4c7af803d001200ec50186471d9e3d9409d88b907d61bbc48088850f660aaa7afc6611ebd3d9e3fa8b229ebf349434b8e0d087e11041a9840b1ade3b3c7b2822716e222e41f58b5712021afc15588b3110939362058e4d1ebe3c6c52e4f63886610fc2208f669c9b0d4c35d8f63176639327b1c041007a280c31c861e9c9b349434b8e0d1ec618e47264f638d7610cc21f84411ec53da62f980c50c353d7e2058f5f1e362bda7b3cecf16e22d5c35f8f569ebf10cc21e842f1ece3d7c4ef8ed313ad3d9e4cb8ed3131d3d7e6928697081621f4706843f088219841a98f5f0dd622144598f6707d60b3c5b888b916ae257c40789f10fed3d9e220840b1ecb0d4c7678373114e02fc46f81669ebf10f42058f5f088210fc2198e0d1a4a1a5c7ad8f639eae3d867678b709ebf3c6c5554f5d8016003c2fc4f5791c63d5c5ab4f5b8d623ba27acc6bf1eaf2ec40f586fc9eab06d437c47bb8f760aaa7a9c6cb0c352ede3658bb69ea3168c30c4f4f8d96306a7a6ced114e53d2e15583ea9e471afc79146f58dea2a727a4c723152d3d1e54c880d15293d1654b880b15313d0e3cf8c069e8324645ab4f3f89d21dca79ec7270e4a226a37ac6f516353cee06281029e730c7c2494f3784420b025ecc0ef17b13cd60878c3b8caa30ea799c26b09e23ca2798c0ab015e0a0a797c2fb060a09f2796c30116e5127e24f88749d4f0e2c7038ea702013c8e5d886f69db32c844058b1e9d832b644058ada93830ad43e746f586a61bd43308a07148e26fc5418b39077e061459282310f263c6c20484071382)) (q (ReplayFast.packedGroup 6 0x29a444e86431b1e3b6c72686431b1e3b6c4428441174e3eda44eca691f56221421e8a85087e1104217845d1536284c4e9898b152222741d183c9149a3eb46c78fa90d2e39367da8f6e913b2a2c21e8a85087e1104217883508ba2a6c50989d31522227452683cf1c9a206c45e88c11156240c46a80511fda0a0413f82d106653fb65268a8504861d541cf810f140a3dfc5464e4d949a2a2c21e8a85087e110441a845d1426274c4c58a951c9a22f446088ab120623dc0288ecd066601940348ff09c9b1e7c4038a15131a16543b5826b1c99227650989d31316191c6c78fa90d2e227440d8fb51d7d22764c58a1313a6191c6c78fa90d2e201c21f8835152a1e7c7f88bfd0b463fb4603876b151a090c30f812904fe0b4444e4ff1887e11044548ebf12d6103440f8fef8fce21f27f6c647100e2ff42d18c070ed62a34121861f02520a027d5ca691f562a6a7f5c3c303d211aa7f4c18515393d5e0878f5709e218ca7abc3cf1da211447ab4fe7885e10f47698a849fcb1cb412387589fc712bc7f0c581098d3f7e4938b71045e367a7eec8af11693f6e0f480de9fb3132c7cc4fd783ce065437c4fd59ef2228a7e9c0bd02013e9e78a8b569f470be41404f9d8af23c627b2c8b91202102c1a98f649f371fbc4204f67865e21227b2cb9f1eca3d9a7ccc5f10c313e1e19487f110853e0e015802d06ed3e067748a269efb0a8440388110556240445c87cf1475171605885c49ecf0fac11382aa9ec721bc3a34f6188163494706887d0d2e1fd463d4f2d82ae05640d082069e2b0ef437a8f609e07077c5b94e178b5217aa6f1c5af0acd1bae7e98680830b378c0c28b190dd63e6458646eb830a1bac6924d7b84622c8a375cde3150206141f488930dd60e9c58c83bd1ebe22144038889156629941d1888f08161a5c34c8d7b15fe385c31b8aef1646290c5018a45137a26ec43e8e830fae1fd45b88fbd0b2a306c595879f0ed61f3c1108e4d84da360c7944e179bc6061454086eb074e0ef458c8f5f1ece2222375cb1915021bac7d34de3830a378c53b83bf1f0d378e6f183e9030a224c22e83bf1efa0f041d58e9b0746222421f8441085e292c7688a730c723e0a6f1c1851bc63e8c4e78987141e198470b888917e21b047068f2c9bc706146f186b71f361bae72686ea9bc722247268f9c9a9b13246824cf396621c8c5914ba58c6e173467981910df906160c28b1a8fbb17243ee884096bf0134628813b01b6040a3a8c6730ade19e20c2cb39030a34cc1f48a07148e26fc5418893156a1d4453383cf174a3ba458086391ec62d7a5d2ca671a662ad45418889085e3f545338d33156a2224217866116be3b445804b5f877e291c5038889086610fc22088851a6618e47828d4d1e2a07ac47088d11f0222f23a8ca83077e26fc5238a07030a222421f84411e0a1bd45af8ba5161e378c5788751160233445968eff964a398e3c38efe9bc7191c44288890f3a013476e8de2974b2a0c1df86470dea3c144df8a47140e222421f8441110a0d4c3308f15174a2c0459282310f263bfc1ba8b2d026233447318af0974b2a0c1df86470dea3c143308f15137e291c5038885100e222421f844106a62c9411887931dfe0dd45968131024609fc30f824318652d7e54183bf0c8e1bd478281851a662ad44df8a47140e22144038889087e11042178353174a2c3c5af8bfd0df23c0c7de4e639f72398a5d2ca83077e191c37a8f05030a34cc55a8885100e222421f8441085e0d4c3308f1516bf0efc4df8a47140e2c9411887931dfe0dd45968131174a2d7a7e3c8171f8d3f5676886de9fa707443434f63877e2224219843f088235347b1868d0df23c8c7e8c1eb116e239a7e7c6fd0aea1be25d3c79d009a3ee23dcc26d0ee51296079889b0be221d425286188ea3191c7558889088222141a985ef10ea18643dc87250ea22e9a750c19b01a603b26f1cfb91d7d35364448433087e11041a984091f8a3a841b94185830a2ce25dac64d0c59061635d86bf0d821ac41f48d4d07822ed437a8a07148e2a0c4478b011e0a20d40c288871bc62cb46688af1164a08c47314de39506291c50386bf0d821e1c77e8b24830b2a0c7828185148e281c35f86c1087e024c48483331bc61e747448fcd84622c926f1ca470d821afc503843f118224c444186bb16022a0c358835315e2334459687871bc62c9226ec04d0a2e137428c4eb1808200ec75889e29f97093474a4fc981be0dd27e2c3531f89353635d86b106a62a0c5338b01077e3ba43278d4d15693f1e11887931d853f0e7de8fc30aea2dc27e2c4091bf53f0e4418fbd10823f062be8b709f5f132428b4f4d85560fb2643c22706e92786155821504fd1bd61a98409190d0fa637a8f4d07d22a4454786b7111210cc21f8441085e34cc5428a9b0d1e284c4e9898b07b6278443f82db081e3ebc3238fa89f5f2a2450989d313162a447d78a4c9f7f103443e82cf07c90c8e40883229f7b110421f8b569f77170426785169f732ec42d185169f671fd44ee4d6186b235827abc44f1f3d0fa67a68a9b0dea0f6c50989d313162a447ab864707d234cc4448d8f150a110421f843315123ea434586971f6622144038889085e2a442ca8bfd1836168c40b880f03b62a5454b8a991f72100443e87d70f9e0b84215819d0d0a3eec37280a103aa) (ReplayFast.packedGroup 6 0x393c7b2502387ca407e10782cb05553df63c58a788427084c11b4f6594fe102c43e87e914f13d2e3f488489c9f1294727901f2042102c1a983bf0f32349443e889d1f060dc48098fc50fae1fbc3ed82271e960f947be88869e973f141a9840b1f06220c80a8c7b1eca23ec3338f4a8f670f943d988869f0b3494205887d0afa0efc7e28ebf0d8e3e12727c4a5203e222472783bf2043102c6d48b22a0371a843054e4f87b6406c7274ef784023bda80dc9f1110a28cc80d501f88162cd41df8f1b164140763458d24a037203c4068ecf06a62ecc21f843d08161e64692887d1f8a1fbc41d88b51d7e23dc01d8ecca0331a4c34a8ebe9def0f3c77b4ff18bde18f46928619110a065434984d3099e3fc27a6c2010e313c563c78f14918f231c3674f39896216bc2794f15846234ea67fc885199e203459344a5894a2a0a4f0c6d90dae3ca2252cf3913c2394c7a683530472117459b8b3915e212941df86b119fe299c78a82011602194c7d387190e3a2ad42c4843d071617a407785a90c61405e01d803f13e608c413f5015816202bc4235013887e40464088886a01f3cc41188a32a01b08041e7848ea0173cf443a4d17a01602d405c8d170e3d3e9e100865319e127864f08f399ffe2cdc7d38ade93c33ce459b8b390d62278411c500b816a02e438e50099016221a803c8ab00a140162b98ebea00701447fec2831fe709fc17b83329e7313ec7a68239166e281c5238b39077e1e644448d33110a10bc220843f156a203440788c116ae22bc47b8ff314ce014410083cf1e723b327f4c06b12813d3611c8fe91e9a22427fdc6531dcd3fde31e8f7e9f4f10cc7fe4f4d9ca60d4c22e8a07148e2ce459b8af1077e3b3c2528cff14ce080478a8b010ca633c455a843d07163a545b2824517e20704182880b01263a9c48080c51e993c5653382010d620efc59b87990d862c3c78a888710162ccc32c86a10d021c5c2b0855b0bd13c563618b0f14ce08043588353085e10f44418ab5079e1964350815b0e2e03642de8ffb06e533fe1df8ecf0f3226fc5238a070dd2013432486f519fe2c0478a8ff7110e20447d3500191ce07ba7d3c04d0d62192c315862d099203bc28b813b0b9206dc7d34f159762168428b4cff8dea013476786cd0d963fdc4438811116e2d5c4738f1503de172467f813a9fef220c75f85c9108215ec78f44a595e22cdc59c89bf148e281c22e8e530dd222246998885088210fc55a8807101a203c45b8b5711ae239c2528a6704020f3c7fb8b010ca633a27fbcb2d148e10fc5038441116e235c5788b390c7a3dfc5afc4c90f5a1da2252c799077e0d4c02686490dea3c540f785c902762d7c28b84a50c2a089c43a821904fd3fa611c8ff71fd222427ffc3bf076e2b727fec4031da93fb656b8cd1159d3fa63588b39166e27861df87991fd22fc44438807101620344088b2d1fda299c32e89e1160213a43b986310486043c74a8ab493c33c141df8a47140e1ac427d83530d9a1b0c4608b57161e22bc47e80510d421a14592815d046227841f64fed8d623fb46688b009fdb0efc3cc89bf148e281c1a986cd1fda2d5a7f4c6b1087a2ad47f48a670cba3ff47738b009ffb10f455a8a67079e19741008883085e1e641df86b10d862c3c3508717164a16f478d8ffb908e100418f848a9fd33c143cc83bf137e291c50383530dea3fec5968fe90b4227545924ffb877e1bd47828799137e291c50383531ff63fa67de8fe91d7d3fee35886cb16023fe63288b5c9fef22242198adf110a10fc21e8441085e13ec5038a4716722cdc55a83bf0f3220344078fbd118222bc47b8ff314ce014410083cf1d9a0c7c24584011feb3c6c5924ff38f320efc4df8a47140e0d4c7f6cf151fd32c9411887eb06ea1d1406d8f3c9fcf18dc26986458eae21bc30c44dd8c8a13727dac89d1f5631ec7d6c6970fde21ea7d5c6991e07103c43f4ef98b9a191477c8edb0dfa1a647814f57925222d2726c329109131666c78edb18f5227620683e98fe221f211ccfe9030a284c4e9898b152229a41f48a9b1126223c22e8835113a393435886c10d7e1aec5468c591516190c4438f57150a3a6c1ac838b1d2a381c7df80ef048a2d5c45e89031f5a18b431984c90472193c526423991da1e740268e8901e2145411c84b711353d5e35d8a8d0d7e1b04358845d1426274c7ab8813103a2d5c45e894312063eb47d58ee914993eae3ce86430792013474482810eaa145428b85730dda21fc43d840d0e821fda7abc37b08ba284c4e98a951f563d5c5264fab8f3a0f240268fab05f60c141404fab917a230448188f71f5a3b3262cca9b14d2221c62c8a851d363a541268faa98b3201c62c8a9510262a5c326862b0c5a13842728115022e25b47cf82670682113c15d831c9f57334454a4e4d9112227641a845d1536284c4e9898b152229a4220843d087e2a1444e86b10d7e1aec4418fbd117a230454688ed120623dc7268fe7149a0f243238fab151601347d68e891d9a0a047f28fb50e4208e42068fb785b221f27dac04d0eae132426686331dbe03bc1af8139018621d27d6c33305aa103443e4fab9c9a316454a864d0c5613243ab87211525316650a879f18b1393650a8a690eea1e743c38a8b152a31662748c59198e18cc08a896c913b10fc220845d1536284c4e9898b1522)))) (q (q (q (ReplayFast.packedGroup 6 0x25c4457908d10d221942de87a112ba1c8443a90cd06ea08ac3a090a10a1e144c324804ea14325fc4bb802709a213345b780c907163fd485050cd8e4223ec1a88977004e030c1b78747096e2dbc128821b07120bfc15650cb827a14242e850c98d6e2224339842f218f05741fc50c58842229c48a50b9802e005400990b9138d42f61e9907aa177005c00a8013138d42e64ca90b91322263437490bb2179430e31a90c1806e00cc85fc68b0c1542f6205843d06b225fc013887d1a4a3efc7d08fc50afa3e22813c0330062409a85dc3ab137942e64ca8991002e0054009896d0026005c00a843d1352102c1ac897f004e25d44d683ab194e3d8447d837107ca221c703901ea16f167c85ac49b0a9542ce2058da8a1630af4053446f88de1c627aac6bd1ea942be07e861aa15b229c48a841ea15705ec34487cb07fd42a600b801500261a2c3408e3c9c0711047014c19901e3062853c46b031e119a852c80f21471afc44250a1888a2d5a84fc263213b0cf418e509b881621f284cc261089e0e7a84bc7c907f54256119841106e1424e5b8909196ae423e2218e07110d42167918885111225fc4bb802711060c1c6c790850df142364bf8017002a009c00988071042221c442895d088640ec3bc8c14a11715840535089857a1f3a843c5d103ca1bfa842c1b516e5420e1008492a0f700c401a907aa103179429e507f8f2641f61188744a0f70d2414f50798e4a1c9c5b74f6d806600c47b65077804a40e44ae507582b6055c0e382069c2f14e470b853ca0e740e401250718eb603dc76f506f8fd20092836c5b10d0d41ae019803103ea042c0a850698396081a69cc2331a713a8e43a861d0c360d5c1aa84990b423a8a833c24d0e560e3407d889ea0cb01ec03c8802a0c7135426b8b58a0c310bc1fc505f82ea1a1a82ec5e50a75416e25684f8a0b318ec35c8d90a0af0fe417083fea0ab071438b42fd85fa085415450538f1e399a7efc5cf1fbe24fa828c41903c611b2827c745209b21c41b8504b8396080a824c56d09793b26518801b00322692254c8750ce619dc25487b50d8e15c476450478d0a1a240d5858300fd411620d90438fea21f2820c72706aa21d281cc7210eee203481c8756a07f249c25e503b808240fa81cc80d110a168481d8041110e40e40e187770e421fa480a8841117a22a449e89330e86168424c857309b21aec2e7503f96e240ca81ec64b0c5540ee40687770e421fa442084fd0e8540e61818c0ea06f21d41c583890e5603c481ac0f5170904660e68118a0671684818c1c316ad3fd61c5830307193e362f884cb0c393e1606d835706e53b3e02a853887bf1a2c358871480b70f7c20584a50472016c7c288351d9d3e0e00d801d0089016e252823907b60f7c7c68427111a102c21e842f1a2e3e0c78d805b15653e0e252823907b60f7c7c68427111a345c205843d085e2aac02dcff500b63e0a7fac3db07be3e3421384a51fea08e2813c20102b53fc63638c1a9f1b0f7c20584a5106a08e48138ecf1f0b19647c1ca6514ba3c6e1df8f1a9d9f102c1a986e9077a195c32589f11f063b3c1b98b2313e628cc5738af71f0a3fc47c6502f90421daa813c3df081610cc8138fff1e362b52813c3df081610cc21e842f094a08e444690271feb223468b840b06a61ba409083bd00ae40b44f88f831d9e2c8c4f98a331fea2b9a816c121111a345c20585e51a4a21f434587d70e2a1c7c50486b103fe07e4442880710d20d041a3807f098a395c30585b5003203b2813ceff1e360e8c1df848f040229925efc5dd17bd4096324863f15fd3fd63248f85110a34947c68ba720310f7e252883504720f7c59c8f05077e19647fa8a668a3302c405585191445403636388849feb1bd44df8a47140e18d4219843f087a110432b864b15e22c043ce804d1fea134c26788c1012623dc484900586663b327fac5170a2a2ec48024fcd8d862bda02dc201079e124c173842b0356069c38f815b0bca016a7b2c5e30e3d3cc610083cf02b53bfe56a8aab201a29721efc3df1671398e06880ec87bf129411c83df077e3fd435883bf086610f42178353080210242038a07137e2c94118879306ea3cc406c8adf1cc6223406d8eff1eca1b1c7de8ebf1e7a1d142bd87469dff1c5430585bd0bca12d45788ef78c923c7a1efca47094a08e41ef83bf1fe9398e55a8adf14ce22348064751868e21a21efca07137e398c44283df080e10241df83531dee3bfc7de8ebf11961d442fb85f501be321c44d4eff877e167c33c867510de1a2c592823106ea03648124ef79cc63bdc203843f088210244429027115225ac44288351dfe207a77bc885077e10cc21f843d06a6206c2d18fcd164a08c41ba80d9156a2b7c5808ef714cd40a65808fa714cd3f362038353077e3d9459282310f260dd406c902d205202f43104e63910a0f741ef8407081210fc220883506a6398c7e68fbd1d7e22a44b5875110de17dc2fa889b044e086c76f881f0a861f0c2be86749f9b22141ef859f0cf219d4437868b1f9a03641b790249cc7101c20483bf086610fc21e844106a63f3406c80db06de2c94731902d906a3d945928793205221d479e872711ea2414815c259066609f2814c86f1b66182a7e6c3bf06a63f341ba50279f8e2c92812c60b096a2c943c987469ecb1a8458744a5894a) (ReplayFast.packedGroup 6 0x329c4b88c1d073209b488d80a6a24b17bc359861aa1a305a40398147040e07241cd4dcb802a004c00b896d21be266235cc0150026005c4b6899921be26b43908779002a004c00b896d1332359c4bf8977006600c401386590cb6193c4d4899d1342134c6c2875704860c146e5815101de3e346c9861d0d7a1ae42f988c1113e271c20a91049b9705a40398147040e07241cf4d67802e0054009897512da359c1dd89989acf005c00a80131b96359c4ae4dcb8746005c00a801312ea25b41df898907822614868816920d636726b3c017002a004c4ba83a312da0f044c283bf131226b401880350ef21c846e5865b0c9e44944ce89a10692134c6b382949b97004c00b801512ea0e8c4b683bf13120f044c290d1135205a4019803102b63db450481db1b962682892c017002a004c4ba89ad0e421de43a68031006a196c327899d0f4e26842698d670535434632c90d0a0d705a4224899513520054009801712da41ac0c251238ac2208c3e65121981e0092835c16920d601cc00b8015002610bc224844f02fe029c4448bed110e1adc4e88949021e2f8c1ce89b504ca204c4ae511f821e194c317511d8cba409a88dc56110fe21f434587d722331a042dc87cc836f06d40db8888a22f0c341a75115879e444e0878c0ca223043c3298bf6a21f0f3c100848aa21b090c1d0510b84e20e82884c1f90e2d441e1818886a20b085c1068370a1c715f437b50b989a617424c8c67f0fa105a64c681691332264487189a9217230a44d051038b9a211a759c4111d654406208837121ff0b44233506980e600cc018864f02a641a431650b9a17226140b48999006e00cc00b80150026193c30590fda1b2271a87dcbf11d4d43e615e83fea1ef23bc11b50f58b421d5a879c3110f9d43c6329862ca1df23dc12b50ed857a1f52875c68b0e3143a620a8466a1cf1b2c2678618a1cb1c9444f5081806e00c43d29080a1c742e44c281691332005c00a801321c3196486fc9c7141243663458c6aa173005c00a801312ea42e44d490d90d1643744d08641132242e44d490d90d16004c00b801502d226641d2835112ea271c86e89a101f210547c283711c020e2c7fa838d086a083434590dd134225fc4bb80370066009c3058657135a267411987911f1a226c44f8b57116a133c86950dd806e00cc325860aa1b722245f888c6a1b3005c00a801302d2266463589c6a173005c00a80132172271a71fc6b31c7d42e64c881691332105421b8e3a82d326f40b4898c8953202c5cb4169932242e400b8015002605a44ab84a91359433e1fc868508024336345887ea187205c45e44a9895242ea6efc59f0cf112a6118879307560d441ed845d12fe009c822837506e210748498b7118f622d448288d91252430425480db02ca433c437907f0e8e1fa424e84bd1d12377c19950c1888a0e2c0e08888a1271fcc78c908d8af221ea254c3ab04620d441b8841d06ea0f6c46c90930952406e05f816489530eac822802706a20dc420e897f10f61fcc45a88cd1a2626e400b801500261f7c4b8908d0fae10041ba845d12ee00dc019901b1352037c06180bd09520e2c7fa8949085e3b843e683f90c6a19f4305501b930a25fc01b8033002e0054013801301be196406184a920362522849c985075608c41a8879306e210742008375208a11744bf8977006600c400b8015004e004c861887920fe3c6439187270e4a15e44b88b6f16e202f41c58ff5085e3dbc5ab83f707f226a42ca82bd0402196405381cd02a505a64c883ab21720f6c22e897f12ee00dc019802704ea42ec849868b219a267486089a90d2e1a6434786430c1626b43c890451c0a31ec46c816921b226147b7864f08862fb44d050d992fe26a434c80270d2e26b4822806b116a31ec5b8868b006e00cc305868f133a048432f860d219e4364005800f118543661a8897f12ee009c86d80c3113e1274251850f0a2a170409290d8a1b721bc47a868f06a225fc4bb837310f21d0c25b88c501e20e347fa813716ae095c3778c1aa19f0d444bb802710ea41043928b6f01e2036c06750c1a12642ec4c890c1219e26b286ccff516ad433e866899d0f220eac13a835108ba00c400b8015002600d432586591342259c07c90cf071a0e2c4dc824306920a643d0895d0e42134c6c988830ead0fa620d83e8a19f1e5c1a883ab21aa38044bf8977004e1fa482290cf101e381c5ab88bd16e2240c86bc5751ecd435622280f50715434e25d85750a1d433e3cb897f12ee009c44288871082070c22185c30b922dca866c68b002e005400990cd004a433c32b8a08a1a30f4c81350cf8d160eac1a880370066005c00a80131352182c4d686350cb6193481c8967134226c435d80f90f46221444488bf917e0e32866c68b07560d4401b80330062005c00a8013006a0d243d2907b05320f4c1218967071a03e44e890bd8c9a182a850c03700621794328853ca12742ec85c83db132200dc0188017002a004c01a90cd0692424c4d4888d214225bc3d285e505322de429b83190ece09ca849d0cd002e005400990930c86191c4b789850f4a42f2849c3ab06a225fc4bb802710fe21ec7068e051e46106c4d687f32125433600b80150026009468989aca14326b413a83ab06a225fc00b8015004e004c3c8887f10f6411420e87d70fe61f7c63d88b516e2)) (q (ReplayFast.packedGroup 6 0x1124390907f0fbe25c483589d1207226e41e78967046211746c48f8f0af6223423e89a907ee0fe415e817b014e165436d8561137a42a43609084a0d726b400b8015002600cc0b4897508ba25b41e78967079a255c11887211ace41fc7a7906b1f1e15ec4bf8027137a362407b81b71b26187c09b84d5097a03747ab506b802e0054009803302d2359c1e683cf12ce117436586cd137b26b400b8015002625d4390896d12ae41fc3bc816906f625fc4bb80351b1226f43ac88870496247a4dec80d137936264d68017002a004c8a349bd92fe25dc40e8b571286204c4d682311f1e15ec0138efd0ff2051e20e80dd06f100d600b8015002625d44d6877912ae25b44bf8977004e016c37a8f051dfa221a019c9ad2176051c0198017002a004c4de80350f4a1e8c83b49bd937a005c00a801312ae26b46c480250f1e42ec3f4814709f625fc0138d1310fa065c4b69045212641fc78c806b0e4a409e49584bc9b13005c00a801312ae42ec0a3803308ba359c4d68169106a36243cf897512ba1c844b689f120fe25343eb84490732090c138902706320c2c4d4888d0bca21a24c0c98104e1362641a90bb028e00cc22e8d6702d2005c00a801320d625d46c4894d08920e644b68243204e44744d4506b906a42ec0a3803308ba359c4d68169002e00540098d89129a11246068399048625d43c9896d0462409c13e89a9063e4284446811b03f2124a813c9ad0f2625fc013823121264114706827d1172242419982fb203b0be44434d89a17626b46b389f1131900d64d681690062005c00a8013006a362272dc17f0d09262616087ce93030c648794147828e005c00a8013006605a403989891cb6192c4d48981085e1124228817f11121ac435b89491f9317ec34249819cb6192c00b8013002a26540b4807307360e6408b8625040a271c00b801500263db4200887f0d1638f44c086849edb123c2458861111d396e00a8013002e25b40b48a090d16271c692894d089230341cc81170026005400b89c714121a2c4d6807310fe21ec20087d70fbe0fe41fb8971030219ec33e83110c561f342db80a6932b3db40b44989806605a44c48b3b132a03bc835839a932b262400b8015002626844b6899513392cee32c9026932b3e340908d67135a25fc4bb8017002a009c009911b1292271c8228995141219644d486bb1c1a186c62c8edb114e21cc2f98b6f119e08ac7e449958026005400b89c7135a1a2c350887b13521fcc35d908493032604039807500ee2cec0098015002e271c4d6840107e6329c43f887d12e21a2c3eb86810ac2029c18c87ce9313005c00a8013134200cc0b48967131241ec077811b1cb60e5c0e68995138e446c8678948932b0054009801712da265400b80150026446c4a48685203a271a88dc5ef223541ee00b8015002625b46b389ad006605a44bf8027181a0e6c4ca842f0dea43445f689c7208a102c43f912b213526260b4801307320e74228811a828f26f401989ad02d200c400b8015002600d40a389891b130a6c132907b048644844ae4147931a26740a38d67135a1e440198017002a004c1189137227e12ec6c487452282451e82289c69b1326b41188017002a004c3eb8d89136a45163ef89c6a287204c4434d898026005c00a89ad133a09d43c881691b1225748a1839904863614280827ea28705a4224844f08a226540538239104622348964d89933a05a400b88211e161dac121827d04fe0c7c0268d891eda26128a0c9ad02d225fc4bb8017002a009c009886f10e21c9c390872306e20dd44d8897103263c2c63d84c916de036c05e89850c3a27447b6c64f1ed944fe4d68231002e00540098f190e8e3e3c3eb8723136225c44108f0b0ed61324121850f04fa44f62de913b863e219a0a3c9ad002e00540098025028e44e63f489c6a26f12dc3928746a26b25dc013835722670d545b74147802e005400989ad0f22359c4b6823104ea00cc3a58b9d0e8a12dc25d89b110e21c9c1b88375138e064c20080150026005c4b68025135a05a44bf897700ea009c20590451a26253463d868b089230345b78a090732036c1368985069a051c245513182d2115422980a6985703bc615512f89923612896c5dd10c544a65d885d2981322ac0274033802a004c00b896d1332302401990fd21b900ce60486e9002e004c00a89750066259c4d6896d1332359c4bf80271342271c20a9129085e11a40f18c6b16c24344822912b8fe63e22894c017002a004c4d089670dd20054009801712da26b40b4897f004e31ac5b090450d161fcc5048657133a44a47c48eb7193944a64bf8977004e17bc868869521ce10e4893c43b16e5446e361861aa1a31b0c4444c09802e004c00a89750066259c4b68999135207a486889c71ace05a420a8c0908d143464d4801700260054019896712da2664868842f138e105471d50d182d2004c00b8015006626a435c89d1022e259c4e38dcb802a004c00b896d133201d4039842d1b9638f46354dcb882a26a44d68017002a004c6538e3b12e210cc4a683f7057a029c2b086db215231aa35cc0ef002a004c00b896d00ea01cc306811b1cb6074c0e691251292271c216868507f21a2c6928994806726b400a8013002e25b44cc8169006600c435c89b11b96196432789a9134243440a880ef021644944a489c7082a) (ReplayFast.packedGroup 6 0x6c00e801912cd3a3e1a88d4a9d030d441d283889cff0cac5b94e7989323e62009c013208d278600989e09cbf004c7c14e1580263cca6f0c0131e51372e0098e809b13004c747409d80260272670c0131cbd313e0098e7e8137004c04d40458026011204fc013013d011e00980469717004c73c404980260122500c0131401200600988009677004c70a4a0980262e2a03fc01300fd26f643a887b1c1a37824dcc58f098d26d63d1876e9363196c0a949ad8b0215924d4c19d02fd26864038772930b004c4c249998d8622124cac3ab1a1526362cc9030930b201c4068a0112b905a61f680a7842a095a03bc6cd0876222a03ac8210ed901ce07b86cd0c3500de1258f2f0eb100d640e8758806708bc1148b6c80630f342248d9c804f08ac1aa8374802f0f341cf4015822e0e6a009c98d0026005400b8027138e18d4504868b10f6009c01889a1006601cc4cc4033806a05a400b8015002625d43208985079e2cea018c013002e00540138635141200cc4b889c7135a1fa44dc87d7006a1a840b48037006201dc4ba8073139a3e9c4b3864912de428484085e50f3e14d481684e5129a44c42b289bd21621f4a039c013002e0054013863521bd00d60b48017002a004c4d489751c82191c4c28995021e0f3c8344033935a005c00a80132289009e4d68169002e00540098033004e26141e8897512da255c01a89b50e46451483f40358026005c00a89ad02d200cc013898512da0f444ab8231079e26644ba8c83129a00d44d88073072244c441587730b5e3622039c013002e00544d681690066009c4c2896d07a2255c11883cf133225d4641894d006a26c403a8073189e33843eb8e271ace029c0bd842d07f1359e416908899c3005c00a801319c1313e0098017002a26b40b48033004e26144b683d112ae08c41e7899912ea359c3c98c83129a00d44d8807300ee313c1fc81810146042c2b283a1048609f419689b9104236263e687d719c32d844e34c4f82d200cc0138985079e01d4039842c804f009c4c649778fea105c43e40279b12004c00b8015024225dc0134bad90421f324cec1cd023525de4bb89c692ff213438d497788ba00d44d8803316c226b40b48017002a004c3f487df137225c441083d904ff1e8460540278026005c00a89ad02d200d44d880331ace25fc4bb8027139a0f344ba89570f2608c44ce837906e2037443888730e8a1d1c2bd8c7b226a44dc4b790bb194e1fa44b889b910421e7c7a1876b1342090c751812504fd26766b38017002a004c0198169139a25d44d683cd12ae1e4c118897f004e26741ba80dd01b62eb443787450e8e15ec24e8b71116a241449484bd009a3a2413f82f722720cca5d6c017002a004c4e689c71ace005c00a8013006605a44ba89ad079a255c3c98231006a26c44bf8977004e27c44a68449175a1d14393872521262db25d6c013002e00544d689f1129a10043eb88790fd21f7c4dc897107f20fdc410815d057a1f3429f8677129205ec845499d8802005c00a8013006605a44e68975135a0f344ab8793046200d44d8897f004e21c443983530e8a1d1c4a6857b089242ec43c87e90fbe10744dc897107f20fdc63d882102ba0af489a9137093625bc33b8e7d1292139c0bd80a68d73104411983788a6f134c2f786b30c3100d60098017002a14dc4a4803302d241dc1e88967006a26645d689a912ea338400b801500261a3c4e34537975a26a400b8015002605a4019907712da0f444b380351332271c20a8e3b085e26746e589a10d72005c0098015006605a483b83d112ce00d44cc81e9135a25d401b80310742090c1468d85099214dc2de8c4e9b97266400a8013002e25b44d489c7082a38ec21781691b96193408b86dd0c59267601a8999002a004c00b8169006641dc4b68bad13520f444b389c7082a38ec217874d133a372c05181170dba41ee27a8632933b267401a8999002a004c00b8169006641dc4b68bad13520f444b389ad12ea271c20a8e3b085e268435c84d3221a36125d6c9ad002e00540098169006641dc4ba877912da0f444b38275006a26643908d6706f625fc4bb802720f6437450489a10cae26742698d850eae0c144e384151f0a441412a88f511f2226c2f88f8d175a31b40e08092a10b17bc3618c6ca0f7005c00a801321f941de0098017002a41dc4d48957006a26646b389ad12fe009c4e3907b024225b41188d03082a1fcc3fa837906e238341ab8eb4a0f70f640195077806a26640198017002a004c4b690e107b141ae193822f04f938f620c851f8d2a21fa01ac74d0066359c0b48073002e005400983cf079a259c83589d10a3e252401a894d089226f40c083f9138e100443f868b21ba38f24dec169002a028408b910a806b3fc400b80150026255c4b6805b006a264636488888a3f42ec0098017002a41ac4e88d67006605a44b683cd12ae26b44ba872120fe1f5c3a6903913e21f7c4dc894d12e211244de9077057a209428f899107fd41de0b48013002e0054019896d079a255c4d68d6713e22534224906b13a21d341389077022e0e8228fc16908920f3415e882506820c744328869072a147c3d5507782d2004c00b8015006625b41e68957135a25d4390907f0fbe25c481c89b90fae448c05349bd82d2004c00b8015006625b41e68957135a25d46b389f1129a))) (q (q (ReplayFast.packedGroup 6 0x32965b08a14990f0d44637c41506e530fe1aa8c868c2b110c408888a899732940778895016a02cc04b8095013228d46b98db11112132c439861506fe03e46138a0d144205640a983d301b234ac7cf4615994a132c30a85f10be621cc4378895147231bc3ba8a351ae636c461f8a251112221418381bf012e025404c8f9f19ce166c407850f148212d43d0860b142203646a74ce7938a02a44be8b571182226c46a822b1fee1d1c1e084b5004e336606c860a8997225451c8a351ae636c461f8a25194a22244428307100e06fc4e280a9012e02544be809921ce18645ab88c10992132c66c8a190ee63e7c13290411422227c1df8231017a0d5c1ba4cd9938a25f41c1c0fb0706402a637cc3f112a28e465280ef1a5e183405a80b3012e02540368099146a35cc6d88885100e1da426484f30962186401084ad10e617bc3058a2d01b203b43408f9f1492056466c837519ce08c46374d2f816a02cc6974ce382b60564068811e994b338c61f8a25017202dc652868b0d5e1a846e48a311492290435d8885100e21ec3eb8866994b338c44a8a391b62187c2648ca51109372634586af0d4228c435d8d0c99c71dd444a8a391ae636c444288070c3e186c264886f10e6338c5088097012a02643b98f9f048609946e48a1899c7225451a8d73012e025404c8ce30c1603647cf8d4f877e3542671ca35096a1d1c1188a14987f225451c89c5017202cc4be84fb146a35cc6d88d4f0eea1e8c3cf8a11148230fc30f861b110a132443785f30be2203c29a84db096a24bc3a38229113530fe44a8a391a9e1e8c50880b5016603bc61f83a30792338a61fc0ef14721e7c52087a314221dd46b98db1146a271405a80b30152025c04a897d01323974506815301b230fc50c80fd01f643cc73c88851022203c5ab8f9f004e226a879c0d9012e025404c90f31f3d30fe05980b502a603643d18a110eea02e404b8095013230fc29a8f9f096a43ce118912a9cbb03bc51c8d731b6228d405c80b301f203dc0798a19187e397429a4c3f8eca30fa72ec79f14821dd425a8885138a02a44be8811101e2d5c79e87430fd229226a7c8951ae636c451a8a390c1a271405c80b7016602a44be853b0a7a132425684b51a9e186430f886f10e617cc2f880ef110a2224403842f060e06fc72e8a0d1b2228641d0826514221e4c3a187470fae08a4433889b1482203c5ab4e5d816a02cc04b80950132054c0ac80d901ce3e7c7c18375143208c421b8a1107a628826d8c0b9016a1ac435d87171461353e05b80b50166025c04a8099074631dc506815902b6034408f894704d63e7c14e83bf142134be1d1815918ee283244acd2f146a2254879868b146244845244d2f8c7228c48798a3499fb1a8438b4b6d903a441c3ae4895946a43cc51886bb146a43cc51886390c1a026404a87790e421d3405a80b30152025c4be8e5d141a22545b680d91f3e33f407781590746009c89c84d509a6135c6978a25096a353c3a3823114220f448708b87143133f68798a310c721de439080b9016e187c4428d2f100e203425a8cfd14812db64e280b5016602a404b809512fa02640a9860b01de12d430d8f9f14921d0c3a385f30be2363c3fa87f304562db244ac72122621d1c50a822514621c843a6860d016e02cc1158231142244e42698a251a9e1e945208895181e0f4c6d85139938a02a44be86190c3e1d6c32285f30be20c1440d8bed113e44d60df88c0a26302d405980a912fa12d473c8d2f0c3e1d6c32280ef1036224c0ac8b87079e2862879d0f31a2d39760908a350c1a025c04a809914621b9472e9131096a34bc30c85ef1d421a1451651318ef21c844e280a912fa1d0c3a382d9149232fc81c8d8f0fe63d3c5f6881d00d62dc44a08b57037e06dc6c98fe18ba21bf272eca350ef21c8405c80b7012e025404c860b096a3e7c52487430e8e32fc81c87d70fbe08c44038a4110d2219c51e8a111cba1e947f051218d762714054897d1b1e21ec65f8f4f17da1fd43f9881d1eaa2dca87ec60d0132025405a80b90e2e1b9c33086b1224243f450a512b8e8e21c41ba51218c82283437480b7016a02a404b809512fa02644468f9f149229043f49045111221f443d842f080210742458f8907a6424c50850f3a1e6285282dc53b20b614f288ec4f9221b12c43e650f3a1e6183487eca4919cf288405c80b5012a01bc0368099082a2d846358ca7085a1f5c3458a3d0e2e1ac437388851112201c673867f0f9943ce4468a4920722902870cd8509a6289460787a51481437e1a48864a1bb1f643de49fd90e627f27f0cb551fc1433e15f87d2a1771aec44286190b46136a5bbc7c705da2ddc400501185f24042858c87b10fe1fbc2078c7aa0e3191430c861f103621bc2f885f320e142a631f8c6c8c471a1c34080d30c46182a850c591035601fa777c5f51ddd422e41386d70b753a7e33c86710376062c74f50898bca195c38a50818f4241de131876a99631fcc658506d8816106c223890b18f5170676d86f70df217040c78b72a0d3286400d8019003a2722823c87f20631bbc23442f5910e2fc40db82fb16ad06c643f8fbf10fa0f941f38bf108d2119c2be8b7105ea06c45ab502d8bca223438f4f99805e00b43a54f838ed61da4271826b00913cce03589610fed3ca639d904c9d4741b43424967941a) (ReplayFast.packedGroup 6 0x306413a89c5015220446118a290c9e28545128e05184e190c2e688bd0d6222ac315804f1f5d308e0388c2914612856403880d1bd228e20d8c4370d82078461140779022211a038ca4500ee289432b8d1b016a02e438b8099012a43cc3738a350d6231cc0d88a41111a288403884c90c5213a451c8d850486309c4448c9b143101c663981b1148201dc51286571a3602e404c90f3146a292405980710a6a390c29d84b50aca1dd46908857109e1d0c3ef8cec836301dc51286571a3602d405c87170132025487986e7146a292435880b300de01c441a9039100a28e42748e43110a1594677407780ee28740d88353142906c65248a4519ae351c03b8a1d080a2f9421981b119b7064423448b181b20dcc50a4077948a22c468d80b9016a01dc514864b17c21c5a03bcc7319ae11744488835149222c468d86e9138a02a404b80950132132c31e86590e0e28341e38885110e01dc36586c3085e10e48a888bd145a24dc48186811702336c68b887f0afa1a6c0329051032a064462583309a2f02a44be84010832105c1fb8b710fca359451e4cdb9a3631cc3838b810d022924443842f10fa10048988d6507ed22c64588a3d19ae292404b809501323e7c5c88a34916331cc68b8d491492335c66d8a491a2e2914403915d146a20d43d78cd708ba02e405b80a9012e02544be809910ce1f348b086350cb2192c5068a29229628e43d08f9f142241145d3823121263cbc6e488b0a2c3346c05c80b5012a01bc036809900e21c5c87986b10aca2224010842d085e06041fc515d8f2228d28a5cc73148a18f426587071a36025c04a8099210a28b43408b810ac6251c2698a450f0a292431e8cd70dd202a44be809900e20afc5cc87cf0aca1f5c8a5866110f6106420b8a3521a63e2268bccd708ba345a8a6c1951f11345e4488c7299af31cc68d8a49138a02e405a80b30152025c04a897d013228844468a451482335c31a86490c7a1c5c8798a0d14521ac45168fa7143222144448e1f101e453266bca4918e62884522888d1482346c4e280b9016a02a404b809512fa026466b8a290c961c5c87986b1145a2214444880f1022345c8a6c44516ae3e7c51a83e91a263f0e34a869316e1345e6398a21111a290452280b51a3602e466b8a290c961c5c3588885101a28e4444842f1022203c04a8097013243cc51680b314323e9c5068d171b3628441e4804d1f2d345e5248c731442223452089c5015225f445e914d22b9335e6398a21111a290452284fb1a3627140548097012a026430684cb0cb21c1c5068cd70d961b343618a2d1a2e221c403880b1022203451e8b5714721a042b184f31f8628643b9876904ca1eb27e1c9c512fa03e41da8f8d07160d6c1ae889a9a2f025404b809918e6288466b86c3145a1b343658a45099619645068707111a290452487971a361ba44e280a9085e220c7e18a1d0d021a1468b80f9076a387c7c68b57126e458451e8d310fb61f7443e81970d3545860be89c5012e02544be80990ac6251c10582bf11360fdc2008f851f3d457e2698da09a2f31cc5108a49111a29048ae90111a2e210a8aec9c50152247a7e1ca4914822714054897d087e227445e90b11f86065c43e8d178fd228d266bcc73144229142658659141a1c1c4468a41149227140548097012a25f404c888511122fa44088d17145a17bc0398cd7117a024c4908447229b227480c90b09a2f31cc4468a411a361a143408d17199e28f44428807012e0254037806d0f9e4534160801f02fd45360be914c9a2f31cc446806f00e22012639cd1b149202e405b80b50e361ac46398a411a2e28844428889100e10bc43484911aab1f5c6d54d1798e6290452480b9016a346c38d86b1016e2214403886919b71f5c6524c73817202d468d871b1a2e192c5228657144a196450686b1012a01bc0368797110a2224406842f147231cc51083c7184e10cc50c8a1d19b60e842168d55023531ce52480b9016a346c38d915d1a2e192c51486b10cb2283431a8889085e198432b8a250dd202dc054897d18e6124c24883a3080221f43f787f11f1206540c8813d026e013407c8a11079a28628aecd170c9602e405a8d1b0e36025404c86e699b7090c1328a11009a336a8adc88922b306fc30d51579c3e0fa45b94c73816e02d443f8c73111145561d8838e9cff0c9473f432b8fe20cac4215153885e2f2a70fc8111c3d3d462d28f50a2a32714054843908762d5a0d8c9c5015225f420284330361453e21c8bd7903a221a1e1c04d07862f5a8a6c885199e201c51e87cf1acb158c6b2514b8fae21f45245149880a21f28a3c41708cd45162cc85a51081450621b8b7ca27f158c34051398ee61da414687ac985b30b450c5131947a221c69e842f143a0fdc15087c1224314fc34050f3817202d438b86d121e5359615f894699cb0ec467283c71ac9441e0ef86f8a1fb0b5423350f3899628a2805c3a1051a0e6a64bc17d07f91abe3578c690c72325a7f4c7df0e8939763f9887a9c271a4c43d4db192fa02a445a89c51b62091c44f4dc9883a384c1bc4db1938a02a44be88b518f6227c47d83551ae70ab410d4d2f8ce21ec44424d2b9fd21742688c93f0ba1339e0be8686912b0d441a98d111431132e05a88951472132c31c863d1462289468b8a351ae643f43ba878b148240b45108a491a8a)) (q (ReplayFast.packedGroup 6 0x132c5068647078229248228e0d04ea01b451089c5015225f444a8c690fe601ac45c8b71128223e451e8a19079a11243578d9d080228e47948ca116ae077c36086fd11121744654cf970a1214143a3875b04560952650c81d110e0c0c6774a3d878227140548a3c98d301c45188e0d07822714054897d10fa21ec20086970d5e2dc450c8a3d86a243548484895948a026404b80951f3e01c451883c114924114706806d1442271405b80b5015225f441a87e91a26223c43e869708022dc435784911432225486a8e1f16ad22c611982d306e11abe05b80b5079a112424544cb8d5e026404b80951f3e29140388a31016e02cc03784cb0c9e196c5148a250d763f6465088b107460eac1df8a19142231a451e820b0e4e08fc65a82951472090c65b4c698be63de47b48c6d019e28e40778bdc947b01c451884cb0c9e28a435d86af0cb628947ec89c512fa2dbc5248099012e02547cf8071146202a44be904518b122c60388a310132025c04a8f9f0d5e132c3278a290d76196c5128fd91942048451e88b118d22862650c07114621aec4e280a912fa21cc1ab835517da22145db861b113e0c1c89a4c6980e228c435d8099012e02547cf806d144202dc05a8ca118d228440c28231143a0dc42248d1c9943026404b80951f3e2714037897d044a08fc1b883750416064c7ea4c69948a02dc0598cb5053e0a5451c824321c122c651e8099012e02547cf8a4500da288405b80b501660d4463482250462284414a824307120e3421780ef0916054420088b098d30d4405b80b5016626541ba840101b2122c6968150947b01c451884cb0c9e28a435d8a450d5e196c5128fd90242026404b80951f3e01b451089c5015225f41e983cf142228641188351132a0dd40c98f7901be23244658b6f048a0e2422184451ee9132e35781210132025c04a8f9f148a01c4518806d1442271405a80b3015225f42658a2918d233c46758a1906a232841e98a11046226541ba80d90326182c0a984b501de29243a58ff50716411443c84451dc11abe04c8097012a3e7c522806d144201c451880b5016618d431c86430d5e28a45128cf119d628641a88ca107a62844118837501b2182c25a8a490e963e3c3f487df147229047868a3c994302dc05a80b302b2056c07788b11a3e0e2a5a6ca4500da288403787750f2628441e98b4d19853246206904296cf0b4c77c432586a238820d8c02101d901b603681b100e228c45228ca11472203440983250c6a18e43238a29141a341c0878d48864b01c45188a45194228e422e806d100e20345208325103a206c0d8837b138a02a45b38a290d76132c6488ca90dfa3394090865f09f6174449e8d1b117933960388a3116ce28a435d8a45194228e40d8837b00da206c40e880d1482117440383250996324465486fd19ca346e21d8bec99cb271405488c1115223544a090b91efd32a63bc807114622714054897d03ce07a40f088c1117a235463d8f7f0eaa134c51287a514220f148354c9180e228c44e280a91f9e07a40f08a0d118223547bf84d30cb628925b3c071146229146508a390ef21c846728a0d03d23dcc3a18b670af23c1a5b3c071146229146508a390ef2339450683c703d23dcc5ce8c9100da207440d880d138a02a44be8b670d82220c04988bd08d611a44848c7b0662064c6544b6780e228c45228ca114721de46728a0d078e07a47b98b9d192201b440e881b138a02a44be8b671d8e31ea5b3cca114721c840388a31148a1de47b9874319ca28341e3806d103a206c40689c50152346c5b381e90dfa3f5c8654f7380e2328451c806d101a2904403845d017202dc3eb8c729d8f346c45e4d6985aa0b6c2364d658afa15dc37f4ce580da328451c8813101a29140d8810f0c9e33946a4c721016a02cc0548097012a25f404c815302b203641e88f9f0d722844118907f1f1e0de42bd8413082a3bea6a3c2d306613286038845d012e025404c8a4911263e7c5b08b6319422902690c6bf1ee5346e0388a311a2f1b0460cc43b1111251e3ba8947145229143c987790f16132c5088a39148235a46054947928e29125a6cc19047d251e3ba87930ef21e445088a39169a2892036c071146232fc44280711462221c2198a1d085e31a422e8097012a026435886b7145a1a14340853f00da0fdc1508b8d147a158c4a3406d80de01b42164cef8e421d62676c26b0482088a66bc68f1ad532963f68c7a985b1c843be8cf48363286421b807108ba02e405b8a49036230b43f48a41179631ce4498868985b329452441b1949228640d88a11075a10dc0388a31138a02a44be87d710f621f47028c2717e2065c34b86ef082e3b1c23541b18362291260cc0b701660a7c10e829c91d70a7c14e821d047d06c60388a31143206c45208c2d100e0ec421b845d138a02a44be88eb14721c843bc881b103a0c943d28a25149232c47028c27117a411c20b841918f5251e04a806d128e007c15f817e928f025c037894702fa0b0250ac6b7184d276625884f4864b01c405c80b7064923ae22e8071017202dc3d08325912621aa0d8c275143210dc0388a31138a02a44be8a4507621e2c60c8a150c8e07a40d8846908d60b4c19288bd11822d5c47588f7185a203441d89d9071632f407882571e7a308e1068744942b29143c58437110e28340388a31086e) (ReplayFast.packedGroup 6 0x2a348688a8f183a2a448a986a122a2221c0e78f9f14620c4c7ea87cf152e450c4058a9517722a627eac42f1e7e2a348688a8f183a2a443509151039e3e7c1798a9d17e2274c50988890d9a2d5c49b88fd0d621a040ae8a9322961f5c43e887b032e1a6c034857922ba1ebc7ea8a87080a2a242278a8506b20fb4155901f0e4e1d228aec5850ffe324c2b385e5211212c442b8532a2a305a4342514b9e7e2a3460e8657152145060ba83fca1e70adc3e74f3f8c9a3cfc7cf81d721e53cfe54d842f1426262c4e982f306360c5c1898f3f152a450c8a08a9715221f3c3eb8a930ef22e7454e887d10f62fc4444819705ae1a5c3608b72a2830c4c18d842f1536450c54b87cf15261de403687d7085e450c54b8a93153a1c843a1903910f612d44448a990d16182c35885e51676068438b51358ef22a52898c30d10cd43ce0e9862ca1cb439454c4c55821e31526d8c7a51b6143965498a9520722a72870c3b5150943760eb81cf0d09432e44690dea173172425d850ea133080438e501b8cee19c40de901aa12303a406b4de79b4a21ec6f38a8ea1031e9443641138226026a836c1d301ad3e962d38fa4820b041404d506383f21c62829c239150d41460ea81d70735412616e834aa08701b438581ff167621a2819c26118bd032e06581649fe709b43b54fdf8b6a28c27ebc813152d3f56036817d02ea05ec2b0855b0ac63e7c03f896d05763ecc3e7831b1d0e0bac1fb4fd18d9a22240df86209f77134c4098c149f6701b42b1855b02ea05f403f8b7701393ebe44488850ce20c1c2cf82a69eeb09a41114e6b8e4639aa7b9ca8706b22a127b4c5830acd3d86560823114d93cde56387e915813c1e06a817e9df301b400c8e5e8eef1c843bb4d158e4234523bbc7570efa1ddc53f4ef58b4e15fc2f54ee184c20e62104c2070412068402a81569dbf01b415e88009d8f0adc759c1a708593a26272862a9cdb01b400d801d0032271a727c7d70f9a3942710c1d3171d378602a829e9b63015414e4d75863228a26a4c1170c5928a60368a289a1710546854d458fd2340a69dc2751c9d34e63ec9052875f0ebc8a04d2d8f5e39b268fc7e31a713476036819b00fd346e0588fde9a171074836405b84ea016a019c02d0065341e3c38cf499d701048314ce5807e3b7a661c0ad1fa132de4d78ef4996b1c8c86e4ca3876e3aca64cc6371f7527763be89dc992b1e747444c778efa3eca634c82921012636058898c98cf01048194c41879a4262611c49b20912ffe1888f3693b316bc4ec411981aa04625a6c5390b5214f2524c06d0036006400e895c948b01b400d8019003a2732520cc411479267606a899c947b01b400c801d0036280251cca8104ca2caa51ac0e701ad28c60368bfe9453006c6f0406d80da28d2512c9350731288621e8e94943b105450cc3a51a1528460f08c94941b3eac75f49c5836e17024bec6b70d1e1bda4a3c35701bd01de80880769133324c3404895803e03b2357c79b1931132e5b8898c82d31ac461e40b98d7e306a05bc4371d0102d616b82d304f902ce15f87ce815309741cc409988d211b417c8330812f0d441c64095919e0382038c727184501be3c58d3a80db02dc0598097012a02645228f9f00da1dd43c987790f22251c5a68a111472289450c8a0d18ee0d440378371080201c41c5838d085e10f41218a1d053225e41fb407181de03e45d78a2880df01b45a68a0d128e2864522878b14821e44512877914721e4c5088775017202dc059822519860a641218ca301f228a460384e91042226429d406d8132025c04a8f9f148a01b4054897d099628341e0806f142208c4038886f10e641fc3a3837106ea0b6c2bd849d01ba01ac45c892b1212292425e87e9009a3fcc7444071816a28e404c8097012a3e7c0378a11046229140388a31138a02a44be8a491c1a41148499041116a05a4438835720fe227c3f49137148235d4512416992fa02a45228099012e02547cf80711462132c50683c114924114706806f1422424c45a9041046227141ba887501b6439205aca49016a026404b80951f3e01bc5088d03046229147c7857b0e42132c50680711462191c4e280a912fa38348229039208221d463d806b06ae2dbc4a08499226e1d5c40d8efd0ba2077c36086fc816b026404b80951f3e01bc5088d03046229147c7857b099628341e08721006e01c40c28873093a0dc41ba82db01ba036c6d887df149101be04c8097012a3e7c0388a3100da28844e280a912fa02d470186af00de29247b08ca1117901be0368a2100e228c452280b50d5e132c5068099012e02547cf83c10dea380c1a98275138a02a451c806f143210f46998b6507163a5435b8e0716ae230446d88f7037205a2037c06d144201c45188a45016a1abc7018099012e02547cf8353099628341e089c5016e02cc054806f12fa0f346338cb50f461e84112823f144a29041ba91370416404c06d8b588d5f01c451880b701661afc60d8d33110a28e450c880f18ce1e8452040b58132025c04a8f9f148a132c50680711462191c0368a21016e02d4054897d143a292470690450d5e023c04886bf17e22ff47918c1b110a10bc34b8a39100e168c40788b9148224843d084471a8a364443e8a290802301c245876b144a090c7dc812919451abe5228099012e02547cf80711462))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc2d384c70a56486c38a871708ee224290dcea307ea0fc491385af0cfe008c2a984c702ea01fc295862b0ac212d491287a324362cdc59c8b33164a2a7454187d92451488657f86bb1631486e21788891ca21dd46f3921b0d76488453b8231162148ae5978a7f16422cd454c92298e4641fa913c1690d0148963d4823b05e20a2c1115223a0722c4a910c74b243f1aec588521d8e461d1a90dcaff15ee2bf464f8afaa4332ce490bcb371666327c592521587460eac1ce9068a06f15d47c44f11a06e21d42218f10a4272e141c45073a0e6256a908c07f0ab6313a907c1d3039a0ffa906c1cd01aa047a905c07b00fa10aa84cc88d213148263bc8ceea40f077c37c9205838204ea40ac24b102a1d627b2c88d1ec9480e3f48744a403113c24951ff86921e8414e4205891a12441e78204a3fb3a8c6498686a3f7208c4128ef89887179462151f98bde1acc31c861882c7057c0b14ed5878a3b528d7c4e9235d47de18b826ea3eb041c1ec4e6594ce2cdc7328b1aa3e729dc3cc8b16a1170064136908aa3e323640b251ef821e0f3c1cf51ed881637d28f5c64d1d1147a64848098a3cf07a420a8b630131479613083a0a3c709841cf51e182160e7a8efc5630f99477620a8468a3b70f447298152a3b313c46c3845308aa28f28ebc11708a20e828e3c4f108a2113c8e351d589de1dca8e9c3cd17b9474622483f8a39f09941e687a1239b38846cd4e4399a219342d58e42a3970c3443451c98b72075c18d801aa1ff43fc1938282a38f006c8dd51c5905a20ac77c51c3904e20a477c51c190d6218c174834aa37f23bc45a51bd8ac6458a8ddc4ef09e2006402451b9803a006400d89d0869f0a7414d82e5069d46de03d81a10bd21c5a8dacae715e2329c57551b38792013409c4d41879235028d8c76b04da29028d7c7a30ed946b67298158a357209419f8866a3531a1c34081d10dc9469e185834ca187206486151a5879e30328d1c86110ae0bc2874c6850d0205d42ad807e9f831054874846916c231ac16a82f503223f02875c41508d231ac0ed90eaa0971c7c8258714a3431e64420519f8d5a2cea8cec32d1fd53abe3b58eaf0edd466e202843317ca452423484670d261a5487e8b7105e9466620583531f42349280cc88716ca10bc5528c5f14e6016c5464fc3a0263f0c80c90b1901e403280cc441113a406445e90b09f87404c44e888917e21b2445e8b571f8642c28cbc69516e50aee15d801aa32b217c38c5193884a108c03f519188920e628c7c88717e20a9a87ec2db21f943fe16b90fea31b0eb41ad82451979462e4118825003146268c48a790f0e2c728c4c7790f2629ea5bbcb250f262a0a036c06d16ed428603690a0802701b400949e180da278272fc06d1cbd38560368e149b9701b46e54d8980da3622627c06d189d006e036801a803301b400c401d80da00726c3c06d1b0d20060368800967701b459d4a0980da282202bc06d00ad01660368058971f01b45c7407f80da01fa8c3c2db2159461603683f707f20adc0ba807ea3071de41198b9d05b60dc28c0c79f104e139c3b6517f8e421de43a14ce987a233a28bec06d0d521a9c03f4d358c7a34d27f4c7231fd145ee175823ea2f30f44768517787723e127b8c06d003a3dc28bac89b16e20d546515173886e2b6a8b8d15d10e20e328b7caa9049a2c4a4bfc8cb11c5212e425897e9f1701b400e8f8a9c4301b41ce876f1c421daa8b6c19f1e0d386e0eb8e1aa2d71df43908d00a2d301b435586ad00fd459e31b8c6ca2cb1a9c34351638fa61f3418a82c0a2c301b400d8019003a25328aec24d0f121d6a8a8c5af096215928a5c0230abe0b0a5d4c7a31751422e08a83a09fab028405284f30042046a783c1cd1e0d216e38c885b0e2d3ece27885dd2115379e5dc842f153a22243588fb30fae21ec3458de7152e450c54a8fd509e216bc546868121a22a3a7eac42f153a221c6f38a9710162a648a18a95100e22245dc85951426262c4e98e7d0ed22a2c3ba8f3f1525379e54e8fb30fae21ec345842f11121ac45dc8de715223f547148a8e9fab2a747d987d710f61a2c21788890d622ee405190d1151a192c316862b1d1213ac2d489b90e2a1c5c3058477027e06841014fb3885e22243588887100e2ee47d98a970f9a15842d78a8f21a21adc546903d15213ece21788890d622ee48a18a951f662a3c86886b7151a2a447e4c4f120793ece2178a9d110e202c54c9143152a2224358880717721654509898b13a62a4c6b5868b0d0216bc73e876915161dd479f4f758fb62a5a5dccbb915162a6c2178a131316274c5498a9d0f22221c5f88889100e1ac479f8a971f923e7c18987cf0faa1f5c2c2887d10f63f545488f750cc243442b28a8d096240f27baca9b085e2fc444489d31316284c3c888871e7e2a5c18988070f9e1f543eb887d10f63f54345819705e61ac454786850ac63ecc0ae8a87081a3e2465884bb10e21c9439087270e960fb454a822505563dd4480896d017622927eac68b032e0bcc3588a131316274c35b86c10d2e2a3c5ab86851f662dc42068a869f9310bc44486b103a6073c7ea8a910d761adc5468a8f1f9218b27eac1cf03a610bc44486b1178e2a3c8688bcd15193cfe3918ca70fbe35ac40c87451962065c16b88a716e225445ab86c10d921a6a5dcc42f1e7e) (ReplayFast.packedGroup 6 0x10c616382c5175a14a43cf84310c124af4403884f17c21474295862b258e4b8295ec6eb0ab60284616868503aa1b5406b92bd18e530b60b78179257a01fa218c431100e20948c588231aea47ec00d8f8b1492256c1d08c2d20d110c63e687cf0ac2156c15d86091302109c8fa843125b2027418482b110d201fc44981730d0a1c340d651f587420e648fa8044a5c308e494e52df959e32fc5694bad9fc62eb43d552d980323e2c8b08f711f3e256c9488f1aa57b270404d4f7396022cb46368af09afb35f47b951e595f62c5495c8bec858f1dd416392bd23ca14ac294879f25b14b764fe875aa5b72c8c5988d2d16714b6635086b1098a4b64446902d03fe01fc61c8750a5b312d496952d7987221a2969c88925724b046969271a4e222128f2c2c7257a1a8416284b5098e01ec8f292d2a5ab295c31e8a54a5a71ac43ba92bea5a320a4967c34107e14afe44492bf259547963698c930daa4b3c3d586871e0e47947e552cf8d0e3c1c7e592c584da0e8272fc0191cbe28a41d052bd858e0b143ba92bd0f4a4a2a95ec6b1096a1dd47f184c700f615ac8b28f0703a24af43d092cf0db63f2c8f292c5257e2222967d2491af21464444888524661d1c3a1802d05b249cc69689fb158a2bec5938b151e9e363c75f52cd9572190c55f52cb959610f455a52bfa34610f495f42c7858e16343d292bd111a1a8496352c98c2621d2963c52b0a521c52962cacb165a2ccc55a881316c94afe95f8ac0a347468c55552bf9cd62b128d1caaf1d1a399a163d2bf0d421a04342858d192616042d3852b0f4a028c05290890e2e0664213807f02fe007c11e82c723454b0e3258bf6a5832b042198ad4a57f16343d292bd8eea4a2a2c6cfe3098e163434052bb959610cc56f52b9958a10cc56c52b784622a7295ac34110d13f2e00c817e88632b2c59c8a83156a2b7c1d984311f954ace5608ad5244e2a4a958ca83153a4abe118921c97cb2f9443f8d6b1b014ab6956880d10162c9a956cb2910262cba162c60305894aae36985baa5532aac1d58a92a54f28d402152a58f4a131a5e5cbcb0f9d49f600d927ca5472c0454e8ab5064a299a950c3f50d114a7e0e98ef8a53b2afc65f8abaa5372b246928a9aa5330ecc5bd52978d4a01fa94acabb01f22942949c22301394a46205840515113f2e5658ab5165a3f2c5414be595822f9456a51cb8636472a947c2650ee54a2e11c8ac515822b2c93f8fe888df2c6c31c8b00858b05a423782c521d20adc8a9d1530f9d4376714801888df4a2c16290dd0bfe379c0b4845b08ae1a042b08a3122c23be41ce83cd08de0612946cfe30d0e05fc03c9162a517491c16252639646498c59c5239970248e43405289803216c467351ed95922cc459c8b3523da2a6a943c82f147911be238846ea50b2b2454d835307cd49e656584a515393cee79d8982a44f0d4c20183e691332b648a18ad6858b226416291fd02fa48e49135245912621a43d35239992612bc04f4899a1ba0b1493c9239113205a49225281847249fe7b08a86a48b4a04922852b24fd49163408c930b4e4912941c64b24f54a0622790dd085e4a04928927b0a561e9a940c4b524de1a047f187a304713f5e7eb8a949f772c8c5988aef15fe3eec5955239885e2f3c93c9239111a422493fcfe30d01226644c845aa47310bc5e79238a4fb1b6c00e8019171548e6217927d1af248e46f38681249e1e947f1527d896a1dd43d08de704722b145608f61243949ee316862b1df204542758048a4ef147493b5261959649845925279a1ba115c44cc16911311c1e382870710d122660528898a4ef12b4279527581aa046a914c7df245149ce599927190262cb2937cac515822b2464f8ac6a4db14a42c385e6a4d708f41785269803200925a3c95b193e009259fcb3f15660e9456e4b3f967e2d1a926c0d32499499e3b987a8a4cb394443e5263965640e459a5261953a2b7c4f68a82a4bb161c43442c5858a437400d924724b9497e56a8415152549761628c93244d496e1968ad4a4b307fc03f52539ca2494c592525790fa2b042058a92a4ab0ae4111525396661f6459b4d3996462a0469c8b30a4a32224443922d101a48ba923c31b06261f3a8e4ca81159234ec54d43f1911a21a2162c3f1248e14ac28e8529058a15843e691c90d010b1605180a508b6115c00f842f1d4605fc926807903320b146f38ced1af2494c36d86d324a1494e6bc801f0c561c5c928d239249e09741e68e1d02360e72927c185159629b4560923d158933b63d18ceca49b066c0bf524b84722b2a924cb4515de2bfc31b8b18a48f028c1f88023003e131c03d817f1d4530861a98c20a48b1c5423b8716a4871ca43ac516fa2de29da920c52b0a3a18aa91fcb1f15ee2c74573923589a62f1290dc7471a5a2a5c1188a7c87e305a490d8ea307e205d41fa80230eea1a042a98561098e1e7c3d29234a47b1f7c83f523580fe10bc25a923d068e0bc41129234a47b10bc91dd2391d3a48ec5999143165948ee4439235246600b46968a3b13f62b647e08a96a4732cc491bd143165548d66bc88870e8e48ca7bdcf7b166148ce58f88131639340653d8d01163931ce1a58c72a4632c0435d8b1aa43f487c57b522f96261aec57c522d95fa1aec58b52259652134c5764d799af22c7c3948b1ca437008c75192270aa6)) (q (ReplayFast.packedGroup 6 0x4864915801b05720fdc2009264a45716d42dc87729a7347f40ba84b50f5a131403f82b307ee1004929922b25f634e25a3c4b5168d495692a826900354cee1598222a6730a1c18e52b7a56e2a0a99bc7e91e314cd64058b36a2e745cc558533395ae10dc5565331857e0ffa997cc730f594cb661c87d0a65722249948b25243a2cca994d1a310fa10dc993cad50fbe2b62735ce6b15062c045788ab5264e299a735d1a3265239ac52e8ae714f24c9c57b532995d62bec5308a7d264f03e48d94b4792e22d1c4ba5235965a2c04599923515e14c9612d9254a64748cc442532199422dca92ad25500354c7e574863d15f11abe3578b1e8dc30294370531d813a027c04d9072a63740e4560531984da0e6298bca6919ea2a1298acb1d14f62b5c4f68a94a6273d542e0531190fe4a445438c6b156d2ece9488bb3150d4c3e0858ef8a61b1b44340530b99ca1d6a96acd3d1511050e1cc81430741409696a90250c822b82984c19108d94c1e44492b910264bfa982cac321362a52981c7db10854c0656384a51531035606a80449eeb3dd454c52ff958610cc56b52f395521aec55252df886e2ada94ed2df1a7a4a72977c6d50d0a30b40e2884f10a21c6a7b6cd3315090a467b68291092144662b09118a5b30ce4178529386b20ecc96c52778576088a92dc045008e005a89ccabf0d762aea845c2e7085541562b086d30d0120c63e78d75252620c27e5c6d522113a161f281bb02cd398602c83d5052938ce42382d5108133b61f583e705fe0aaa600c16f00fd2ece20a8ab694032ecc4c5428b8516122a160c07902e60274160452d9d5628ba295c48d09220f4c6bb4487a37e08d2241d25b14f10b8651e8e85140103460688044858f0b8435082c70daa1634342852b0a524152163c2c718020b8416284830d621b4c24387a920e64bbc18892ff18be22249798ebd1c662b2a244c7cd062a1f4a243cc0105c2120c36886d324ee0b1c84584870032006c8b084a512d9121e41687cf06221dca241c2c718020b8435082c5096a1dd42c692c70d021a142958529112215842ad87170332121c241848900fe3c1c7e5839b05621f3c1788807105a0894296498987560f04527452d910e4b2c89c851d95822d9455542e198020b1c1628ced211614b428e80a301421b740ea81cb10624c044c49275111e1ac43e782e105ba1244730498981422622980c6b113821f3c5ff83a125fd398644492f31d7a38ce5438f3716c114761638c0119da422c296851d1cc238cc37252ef98721f3a28ec2c7180233b484587a70a3a14ac296862f0d624bbc08a92ff910a4bf44068ab11a662b1a97ecac31a662ab2977c2c7180233b4845852d0db641cc358809d1872458a959c23b052941ce00c8e6d1492006c83952878562027412d822297832ac454c889787560dca296c2c7180233b484587a70a3a14b429582c5096a1dd426292630c06182431586810d0a15845e0928700fe3c1c44b9019182d49d659b8dd996022cb46ec8b1aa3db08ec1114897858a397c44b8acb16022c6c6188ab4a03326c40ab83d3040d225e0bf801f058a0b1c60091ed066e057444787a70a5a12d43ba8897044a45ec147848d24e9225e8f682b10f9e0c6419b889705e20a541e98426978302844188c2c912f1dd4164815d0f4e09d43d78e5f23da05fc6be82f3066e0ac405d87cf05e2201c18c8401084e225c43e803f1e6e2f0480c83eb07ce0854155890111fe229447b825504ae0e1c26a8da0a50f0574447816f033a05cc0cc8e5f23da027415d916304b6088c1878225092249d459b8b2d25962f0a93ad13925824aca937c2b5044549665638d251531485e0bc809aa2731d1c3a587212271225e44b8cef242e2cb244bc9f315562c745498a5d132a1d641d58f85112d485e6778ac3165242cc54a51eda1ba39b47cf801b22c2256c8598024a2731fa4594508b8f46389c7f184c70b1a1f348b2807b105a07447e54ced858e12d43ba927904722b0493f8f370e95300616382c5096a1dd43018ced242e1ac460086d50da61b446498687257e397e92c8e5e980312d490b86030eea47f48f681d1111e12d4358921924a6131c3d3807b241639bc84588890dca49bc2da85b9086610f43b9913925de3004550508b8d621dd436d908b257d485e25a87750b1a47b63d18d7923da494c90b874324ad4966130839907420f4493a4ced858e1eb428e87a9058a12d43ba91fd25fa1ac40e892590da64afc943826d258a1dcc78380d5062a01e46768044a5fb1eb4294851d0a561ea425a868124b2324c97392c70e2e028c0528773112207fc2438f0702fe0e6c00f826ea5f7494c43e9216a5f31b4431552f798721dca97acaab20722ac2979cad725822b7c978d03915b54bbe6cd92eda52221f2975c33d09194ba684d8a90a4472c449118b16a5cf16cc6495259847249ba218cab7086e2a7a163c60308620b1c25a92590dd6156c7f192a50a561e7c94692e583f240b2946c23925c5496616382c524b22094427918b104635d48fd801b22c20e8494689c90f4a08e421e8bcf258d496621882c7096a1f342ad8fe3254a17fc294879f25c6496411c52e3958229b493f8f8f15854b8620583eaa4b32234816875124b14b6621e8b7aa2c70aec3e744318c060b1c21892a50f4a01ec03e85810b1a1a1c737801f22c5) (ReplayFast.packedGroup 6 0x1dd4418888f052120c635886d3003a0cf46e344ad896a0b1415c82af095e1bac2948687004226a473781991f7601e4256877524721e84945889310620294414926d25694a2e35886d3003a20a43dc92bea4731ac425a877525a53eee35892391f761e7c3d2928c9f771dd47dd87a1251548e644686d309220d0400e4fbb8eea1eac1a48dc789160f3495f4861a60e221228cca89086e2a1219dc0f9012d0abe15c84af0a521a1c375833b0a3212d490c92531b5605d4261807f09821eb416282af255e1ac4430826524550abe1a18fbb0da60074157828f1b8e12327ddc88f0a5533ee21182ae90c3222467d8ccf22e50abe15792d88a330cec15c84af0a521ac4958433b857212bc29486eb0d0e0b1419d8fbb0a32218442784c3095e1a1c1f984010dd61ac425a87752326224c369801d063a09b491c45199f761e843cf886102ea1dd428c4dd1956610dc56e4c8f95aa309c55545198e9a20d42618023047a1ac425a807f05920bc4157801d0b2a1b6c3698bcf1126492422e851915362ce45988b2315021f7c78c45198a3222141838c8f1ba226cc5998aeb162a48ee40f896318b1323e4428307135629e458f8b2515ce2bdc5888a93191e0efc76d8d8f18b206d40df8d8d16e223cc37e861f120a14148024fbb82ea3eec1f98775096a218442782c52476130c8c9523b8d62224c91d8e870da60074922c26106393eee430884f10be0b1496d87a51f76007495e82af26720bc27ddcd790d6212d43ba86db0da63eec5e79245249248d4989933b247e22143a3822b1fad4b6e26087aaa56b21a41858772a47322249948f1395be309c55a4831803a0d2c92e433b9e261e8415c84af0d0e1bac0ba82c5067620c400e8829247201f42c392b5085948e678982b9095e1bac3ba868702ea14a43d082c5067620c400e882907e6100435884b500fe464c173831d04da2224994932b256e2c92418d25d05ce4af219dc023047a4af491c833b10620bc291cd2db00393c4e15c84af0a521ac425a877524723c4a96dd25d25af0b741fb4f139e260ae425786870dd605d435887ab25b60074936833f25ad4b6e92e84c3068a01fa95ec4c300fd4abe00e92a5855e0fda92ec5ab0b7221a2789c2b9095e1bac29486b1096a1dd4369801d1e2648e63d2923a9e270ae425785290d0e05d416287ab067e20c41fb8f131d0e4abc2c391929e270cfc130933c9d0f22244429333102633ee56c8c27155d20c6157831524ba01fa294c6eb2232122400e447b9b7e29f2163c75b10de459a15cc2b908f60b1c16288310a523a1c67d4529858e0ae441886b119f614a495285810d0e1f2e1f9932c8a5333ec16282c7057220c4680847b0f5614a43e54d01a19e19fc99847cb896a3c4c2c08f130cfe0ffc15b82bd0f9601fc21281a71a024af49444cfb90620ae416382c50d6233ec2c091849d0f3c4c2c08f130cfe4cc435883ff056e0af403f81a724723a1c944523992ba33e40124f138d0e0fcc3e94ce199c21b94743c1d501ad20c615c847b058e0b14340868521d216042b082b71d0e4a941fb82b702f62e0417588309d0f0ae416390e9056e1a140bd86810ac211ec16284b507ee2e041758d011b123a1c00d4d0192da256c4ae916b12ad2eb64fb8b1315ae0eec21d88bd196e240c0f380988b1b2cc46df8b2a85730b1c2c68f130dd61ac491c847b175a082c16284b50eea34043d292db07ee0ae400d86db0da6492444492351f764cbc989cd790a3248fc44287430e8e34b418387f510f200b44fd8afb15d64c4c58a52dba4723404952858700fa1e94163858d1e261a1c0ba86eb0d6211ec5d6820b058a12d43ba840107e610b41a492db26761b6c00d825b267b30e418e533ba55e492491a932f90fa146491f87df0fea27ec59389b315f62bac58a8d931fb231b462c80c916dd4abe61c83f09a03163423d87750d6212d491d458da47211ec1638bad058a12d43ba858d255e1e9415983f705d6108c91d8d0104864cea91dcd792646486c95b87469a0335e491d88830eb2340454a523988f61e9c1638bad058a48e4789868702ea4cba99bc25d07320a3c111532f896a4864932840107ee0acc262807ea5634ab44425239a55e0acc1fb84230f521dd48f6824304ba48e2957c6810d0a16040ba807ea4734ab4443933324864876557843715b12eb623d82c724721ac47898ce712ba36fc4b84b47808a011c1d183ab073e272223dc2c7058a11ec7138d67175a2d1c15f801b02f60ffa5d6c79f0f422eb25a3c47b168e1e8c7f1858d0f9a34e63588c38968f11ec1638d67096a1dd45a386b11a7205f494481d50c12035a69cc025130a22125a3cb8112da00944ab895b266e271a23dc2c7168e1e7c2c68fe30dd61dd43d08ce7058a34e4263807d048249543698827014a1ac42c3932f08f622226e8d21d1cce1f7c95b4c8f903226ac4f98a93162222cc592447b8da61b6c2da85950d623f8c3758ce71ca612d49158cc9048637442ff8609023e10047358c8f02ae11ec0a94e6b96622c7c54b8a7d155e08c44ca4c8f991e2aac54292af14d5323e92484450886323c73592b11649323e57f8a9b150229941a883a7191d39ae735887d00561f7c3f3851913e62b9c58892fb917a316269cc4b512da256c4b892af12ad2d1e16382c5096a47f40bd817d168e34e43d1858d04be))) (q (q (ReplayFast.packedGroup 6 0x464c10188072782221a101d1930d62080c8748347056e27049354203a326080a81fc775273e1c849cb8bbf0f5622643588149207e2b7c5698a1f18ee423435f86c116ae2dc47068a88a07f1c843d588990d6205243ba903f278a220c91e929ca78b0f143909397177e4f0c11c924b1f822a1a9e1c0ad015e11aa81fc775272a40fa9e0c42f230940fe1e28775273e1c849cb8bbf0f562264358814909f64ee4441875709924efc63b908d207e4e8c7c7823115214efe358938124614ee644c86b1110e201c9dc913f170243a44e0896d277b3f044e353b9a1e645f2101d17d056e4ee43e841498cae1a845e39089095a415489f8857109e22340cc81c5055e052410191630c16039c0244f8b80323e2a9ddc72120fe0f141b88ca31f1e104c2bd8efaa77319f41fe53b790d21f3c18482e706954ed68468c771f56306c75f8888a76724f42e84ddda32637729d8cb3b265d4ebe41283410896410c24853ad83d2191c6b286ff0ae645fa9d5c80721e53cbe797888705f20c0c13e53a98ff60abc9cd5087927a421a9d3c5d10dfd4e96315862d09ca138408a916325794e8e35f86c116ae2dc49d0c699083221fa9cfc24b103a33ba9cec57d0e854e6e3fd855b0d46164a9ccc41919b621fa846c7f3211a45fa9cbc041007e1d6a9caca1327270efc8075147864e451a72ec6971cb94e460358b7112822d5c2e8938f836e1bf267bc775096a33dc157538d96e2174434c81e70df54e2e453891518f62214444881721863afc21d841ea713167485a53879fd234b46b58ca7178a32848a182d70af2065c81d4f259e4a128426c854b123224ba9c2c5a10c22128c26c5383911a310e1008c42a51307140cc8202a43717943288714971b0bf43e248998eea226422e8b8d140e291c5968b2516662a0c9398a9d110a4824125824d270a2f125c6c89908ba35e43d584fb0eea2e3451d89b3163e2c9c54b8a7d20fe08c41df87d70fea1fcc157921b13e200dc562938315f640fc403938725122c54706863900d639e48135289911a179432b86a125ca40b41f890890c1607fc1008341251203b29c3c6b10d762c5444686a1211140fe4428757110e319c24c903ea70708c41df803720fe1fcc3fa87d7136627ec51d845d09f620d491e880710364e0c58a8e0d1dfa22e403588b5036e1b044848941115e0ccc2e882830dfa191c028523d910a4e243ab4b8d9af248f45c6837b1af213ec3308813270e486c7f48bbf1ad6329c5c9857905ae065c6118925125610a4035808521694e2626486b127014e1e4098a3313e629e45498885178a20549c2d1430b42070c02d891ea70722342f286510da21d4494b87149dfb206c77e523d94f62a5491e8b1ca6ff11241fb4b8d971a29ec54a8b1d24e308c47f44b8d9af2204c44286b1224229e467a8aaa913335e43ba866111324dfc5238b2d164a2ccc95d8adf150649c49398a9d190a2f1495b83db0872347c83f85a118ce1d1c3f088fd1232126417e854b17194dfe3ba88991d3a35e43d5937f147627ec4d98b1f164e2b6454b8a7d25b6486c650843b208a424c20a82310d1612d41bc80d9032a182c5b8864d16ae3d3c57d537f8eea1eac9bf8813178a221426486b127021ac40a49121243d4e06326862aa24335ac8908b9282932f1c2f286570d4242242568857038a066415782030a6a0524305537f952a2b5c5c88b1ca6fb2b0c4098ac4a5ab4b54543537b8daa1a129bcc53f0f794dde35d8acea6eb041c02253738e561d5a9b8c6330a4a18b29b7c6d126dd457e19788469a6f18f42698d3722bd4dbe31a862b1dce18b44ec8e590d021a243528f06a6db2a2c1d58aa2a6cf22a44a09366a6d7102c1a983e4a0cf1cb48335205836e48129b4c3bf079229327d1c24b1f454d9e28a85170ae6174a9b2d19323a14d8e8c9868726c31f241fe535f88460b8c1fb535da2fa1a129add28917014d6657884d316014d5e27084b28aaf1a1434081750aae01fa890c68b224148e60be923917014d560bd8013a0ae004c1fc53538e3614bc38c4f7180323dc29a8c01b003a00648dc863d12dd4d3e94b90e8a69b0e844e4534ba48e377294bc6a3252d42663299098a693491c9a3c8251dbd41ee00e8ef920f54a2e345917d10fe1be4164928a9353112c4d44fef88363fba9a2c41b10fd27164448885060e1a2c8be887f0df20b244e25343903a22f29a0c8bd12060cca99fc81d0ead4cf61138355048e086a99dc55d00394ce6329820109594cbe3a8807ea65b2edc65b48999d3a22644438fd72656450c51b89f7135e3f04596532b947627ec4d98fc116654ca600e817b0d11357e31586531abd4c4e56e841515354c1e0c98c7aa5b72a5c6358ad8a5b31c8461252d395d6190c58a52bf8fbe2b5295ec049008a18c295ad193056e36e411e92af868e464c17846af94f22b9c3578b10a51b464c1fd528b836a1702936caad1c0a32da301cd6b152d0abe30182ae8cf719ec91cd05722f9465636d86dd00393eee36986d5003939be7378e67152d39be7338f1914f936061fb8309091926a61a08490857328ec7c442af857212bc157868090630d241e6848a895b465438b42c58afa21f2157c2b9095e1a1c15785290dd60b142568831096a1ac490c92530eea21f44448d811cce4b02418c0211cde06644d484b51062371e26087ac9063) (ReplayFast.packedGroup 6 0x88a86ec6b1029227b416487750d1621fc43d87f321ba1afc3608e611a4a103c54a8a131316274c9904e619326398286ecabf1a4a2a42730ca8713b6286c8368ac293db01e403e86a1178e44fc97789ed02fd05e60bc89eda31627b486e4e5b8136396a665c23b056a0bc24f6c2b10f9d22661e982010929052635881490ffa3bf20a4c6b1028231cc0a48b251dfa2a4c4f6868b17021a14340889912b527b603e82b718d621fc56a8401255e325c11d895a82931ac463981410f4a1dd40a48efd056e27b45968a9519961a2c5c086850d02257444cc17b0ac22262665c07d18d621fc56b8401255e325c11d895c93db1ac477e82b7199627044f691ec99971ac477e8345056e01f41648c73221605f491c8c970d12108c17585611126179c43491cb2316332c22a80e704e63982885c9a512da00e44918945138e1afc360908d20db383499041498d6231cc3d287750cc21ba43508bc720aa2e04874817b059222644ae8039124625b44b78945138e052471189cc82930d1415b82af0292223421192af051e454c2464e238e422d841dd8c6b0fe63e249cc8883038610e43ab8c250b42231a680c42f07fd332e91c906d003131ce2b1912326924ca24f6c8070486482244cd349003505262f1939a828305040a487d715022c8c5958d03153510160da86fa829305045918b39029216343588b311656204c890414982822a0459187ab153608c4202814911322b247118238913305243d5814115022c8c54d8231080a4e020a4c7ab02822a045918a9b04622ce456e931313da332c5648149113245043708c730dca075c0ea8d01221531ce44985611046176c92e87d105ba31ca8a0d1412472477c411882526aa3dc28efcd8923be25d28a0c45508a63dc42b0882325421f4244cc64d23f61b7436d889882931a840a490550daa22669a48f70880b48f459c82af0d62052411c92211592193420291fb256a464c44c8db922814ad654d9313199547ee9b8811723f64e928a0c52f12ea2f8e0be923917c60ffc36e82bd00313bce0db86fa9c472224711805b1591388e2f293a923264f044444ccb95ba2864559494780d62dc44a0894689af206c26b8756928f2d5c2e88cca9133112c2268f70880b208c2ed84e51c45080e22a84531ee105063d58899247a10140a087d70ffa2cec592917d15262d8484d8ad522822b020a0c40514f22c744f98a3311321ebc3d58835164a05045888a9304720efc5608e0d040622149c08c1b1112207456a843b16ae2d8420a8c6b1196250c34b87f7045a0c9c651837913ca251a101c4051132050411c8ac10f5648f43588ef30406201c443842f256a3bf68be90e89de7101453c8a93077e22640a0823915822c4459289f3146626ac56a93b916c231ac21c86ef0d2e35a49d1452f8ac64d5a202c7ab113248f441a84050a5e1f5c3fe885710b22cec8be8ef304723bf45968a9515862d848a08ad69dfb1eac11c917d0fae1dd439092e322823bf2971ca8720fe29b28a0c17526c53bce3eb86570e3e07fc0cc81a103461a1c30587c9096a4504971917f262914be20287ab113248f415781411de629ec5968239152a2b0c11883bf110a201c4449381085e2b5c449867f082a0de48c280d90c1614bc9db4ef38eea20d43d58899247a10140a08efd1de608e49c08a6ca71b11248c25381911210bc9c64ef38eea1eac44c840502823bca88ed115150d3bce11c8835247a3bf422e84fb272a22242179381271a49fc543924b077e4e7c3909397177e423463b911d1c1a048445c8ef311694e3691e92a6a7032afc953d19323094a063238a0aa23b31dc8468c1b276a29443238d8f27213bf677e8987139e283c5418a7714de3a744428a69103620747e0908d087625dc855ce0d16e53bf639084fb04723a74442881b103a2efc9ca93971dfa2b4c5448adf046238348499045272222e445a86471de7242445780511de53bf6444842f0e421ebc21d8b57117a232c4a1893d1dfa2c6c5658a9d256e41fc7c793bb0af60d5c8c287f90802019419386b913ca037a77ed08d18ee2dc49c68419152221fc6edc2311a7306541bc467f8d1645f443f82b71bb5050615787ab0bca195c350814920aa182c36886d51a7244748b187cd0a6a158c33f805702824a9a202c7ab113248f435881491dfa48bc32684050ffa45f49ae8d1d2482182a202c7ab113248f477e86b1029210148558239158542ae358923d0406201c4118825110e292421790aa880b1eac44c923d1dfa2cb43588149162629ec56b83c525022b0c97f8405208d4a063d58899247a3bf4596877514f62b5c4bb83c50d62052458989af13ee28dc9dc84392746424c54a523d8ff6156c2f084c50d4e164a77ec7ab11321ac40a48efd0fae1ff48be90e90eea4a045ce4efd8f56226435881490eea3bf45418a77247a1b0435f8a0f139e328404988c1124224c49c093c5847229b29c0c45d0e4213ec1ed8203100e33bc4438757088e4a769c2838110e948f650789cf130e29bc81fd08d12ee32849d14efd8e421eac44c86b1029213ec3ba8661177e4e5c9cf903f08ba48f477e88831fca1d5c67a84c9277e31dc846929d145e1aec9c08a26a53b16840e18093118224844988447270a283443a88c706be33aa77ec721272e2efc443823924964e545438abf18ee38343608efca47b)) (q (ReplayFast.packedGroup 6 0xc1c41a86610e422efc9cb8c1b211a2574822896d92da316445e843b037e364c567496d8eaa2b4a4aec42f12da2a340be8ce71b26415c2ad80ef212201fa312c885100e2224217867f1b122f8c312895d10bf158c89f90ed23291896444842f17c62214403867f0a5a362418388350eea1c845df9397183642344b69045139a1894295c349254e1fec2ad91650b261f441f9885f0a5527365f18d8913a201ec4278b8a8c4b10bc13a86610c9e342462c88bd088a10ec55089cd2016189489f4d0994b62b4c1e0862292db4e5c2968a9112da4a2c2b1905f109d26966c4864324922f8c4d285630faa27a415e91951df9325e4f6814902821e943508c7302f21dd464b8d091659067635086d10c960672684ca9d148e281c4df86a10dd220d444288891836201c40e842f13a218d432586590e262c045338adf09a6364c1e0843b0c324d9c06488c11fb20494013889e992f1e943508c7302f21ba413a88350cc222144448807085e0c1c4e886350c9619643898c97146e27dc4d78a9515f2297c56b9045078231ac5b0857d1f12188c7008873176d325e4428889060e201c0bc86e9106a1dd460d908d177e388c64b90451a11388e05880ab144e134c28b4d09885e05e43748661230a100443e887f0fae3e240c190f300fd325e3909397085e09d45098a8d149a134c6c98c111b2203bc0df8243150a024c9b38017121204ac0948a89230a25dc200809898e70abc7f1905f167527b60a481410f4a2bc44f68a8b15722ba451189e313361ebc60d885893db05043d28af115d2052441a8a8b13da2b9484690451c1a266c5118c7b15ca278c60d88851112207421788bd088a10ec5518acd079a4e445bad2491da239624f6c7a515162bc4574872102f2423467b904513d9283622492a693db1a843748a8b15e2288c4f1899b04ea20d43308c1b110a2224403881d085e274432c8a550782188c5668713869222348c984910e2607fc9d84623882a188a4e8c60b230a20048c98ec693830f341a487a502f22234249848d03fe07e4100807f2762016417585dd052a0984514485986a6102c8468d25192222247de8ebf11fa06540c58377045633b23aac4150776188e635843b1f120b06049819123d10a466488a0c82f3178c9d4414982821e943ba814916462ce40bc82c1166105e60a48b390d62050454d817915920a448be935d227e1a042ad807f02de05cc4ba85fd0fae426a148cb2b0d620b243fe89ed16322b245218a0313764a6c34b829082f32a6c59c8a43140626ec3588efd0ffa0d148a08c7302f2108c56e8dd1167e3f02148c6bf0d823eac5068c7b2686221a0bcc2b7192e332c4ba414982821e9413a87750cc205246bc8179146627cc58e923315ce2c7c5928c85178a450c18185a118ce13340e188c111fa246447b8c8b042a095421e82fd0fce0b3443e4179829235e40a087a504ea1dd43308179140e291c5968b3315e249cc6428bc522860c0c2d08c67099a070c46088fd123223dc645821504aa10f417e87e305961d120bcc149028235e435887a50eea33dc0bc87d710f61a2c14888030b0a1a02148c7d710fa0b041488557952e102c562417999ee1e943ba86610aae05e43ef93050fbe3e646538813270e450c3df83dd143505e63d28775147627ec4d98b2715d62b1454b8c9102f20d2456c903f1c4505e63ba8a3b13f626cc5938aeb158a2a5c8468ca102f234943458353081642344d989fb14761dd437487551c463e2442f8ad91f8a062c1d183c107ce298421790828aaf1ac433082c1147627ec4d98b2715d64234650862322fa4d745c086810aae05d40bd897100fe15fc2a9801b067e2a5c82281790eab26cc4fd8a3b0d621ba47118ad9111a0fc438a88070c96309457d462385220b0635887df22423e644098817146e27dc79f8ae885230b2451d89fb13662c9c5758a97211a3284148817982f21afc36090aa85232a5c4d989fb14760d1403c82c90d6209d433086e90d42388c5c08ad90846223444c80ed14c2182c1e0864b15f61b2c36692d909a6230445e8883182223dc63d8325083a441412a419da61a2764315417996262c544d38a2f270d05260a481790fae067492b8b24833b05e459d87fd10b2215c3eb81490d6205043ba917d26ba1a0489f819d02de05cc0cc85610f921c6c1488b2d138e39b45ce825b16e90a463ba887d10f60b0484d929117720a42160cabf150e1afc3608697208a39820bcc1490d6205e431182c122fa4d74340855b00fe05bc0b985fd12b50b060bc81490d6205043d287750c4645f49ae86810ab6158403f816f02e617f44ae896f013a0b04390907b0f9e27444038c248cfb411463d45fda24617f400d4623804646f22fec82522c505e60a487af0d6220d41648179135628cc5928ac113da2c447d58a931a4a426c34b8f3282f301e416482af02921ac40a087a50eea27b40bc8b2d15e22c6c91887210d761afc360884f153a27044e380bb0eaa0454316863313b213d441186230bfa19f406b475595960d4c3218a47140e26fc55a92cb16ca0eac1c48ea7103a1bd43aa8b8516ae12dc5b885c70a1d19f633e8c4e93830ad44e08807110e10bc99b92ca909f158c2598d09189d05e635881490282437434281790d0a44fc1a2807900fa05fc72d8c2d039e071411d82b51996213c2138493051a) (ReplayFast.packedGroup 6 0x2b6c58b8a99077640fc8468fc1183625dc7068ca1224d03b6023889124c61e9c3d480ed0d6226940a58cf91641052e37482750cc2052c0bfccf9166d052e81c8a3f136e27fc56d8a990776221440d881d211a3f044bb862281db195c3508775258e4d4c4ae87150c1616f429085d90a622f1c06c81a101a603b431581c51a3a05fc0a589a5066e26ac51989f316422c9456a8a9315ee20341dd8415110a0dcc3668fc110e20d541ab8757087233aa19bc9c1166e39b440683372412210412187d724a60a54175934a938340e456d8a99077610541b9835121d62ac42178e5e934b2ca458e8b2d152a2d8c56b4975877629324b6d13f250e41ca4aec6a30bbe1c52479cafd20722c0246bc0c301bd23462648c1090bf0c24434475583ae3caa389c31307f11c1e2119193252e386233fc341104a410a2c6c01d1d910bf68c9844b0921067647e891905fa322a0a4c3cd0152392492d414188060eec2334135816202b437f41258e8e15ec3fc4047829204942c6812502924c8c0a48125026a1dd441a81410f4a0524092819d008e35e433f8a3713ee26bc5748b2715861f7c6588179194e426c207938a8cff1dd441a81410f4a0524092819d008e35e460d8bbf272e2214409937d1476216454b419da46a48fc6bc819d146e27dc4d78ae9164e2be498f87df0e8a32c40bc8d6b194e3f640cb938b18ea31ea295c5f310e906766bc8275033a306c295863d09a6364c077803d211a19145df81791c4632845e28c1111123f645c38243085e06fc557839f002e024c5ab83a315b224245b88fd725b61054312c191013114ae6df8afa833b36fc5754047824a05240a087a526461dd40ce813507b635e43308047146e27dc4d78ae9164e2c4c3ef86430e8a363c6588d2d02f2329c442938b096e316440c8817045623ec21482a90a961f0a023c775033a04d46bc88851112306c4038813103a10bc51d89fb13662bac58a92d302f2316445e81af088a06dc21d8aaf0dfa2b641e68e490b7a317c054824304c2011c6088a29267646545bf41798fea1d1416b887c826b49cc4424125824a05e456481350282052459c8b2316321dd43d28aef16561c8460d8a43140626ec4448cb1052105e609a8125029205043d288851112201c217817902fa48e45f190570dc245f49ad8c7319ce07542ad8a350cbe27420bccd8923be25d43fe8b3b0ac645f482f4135828204940a48135159222144448ebd1a66201c2178add13822aca09ac1410f4a04945778b2b0d4205e43ba8149164631cc54d86a10e42306c5218a03110a2224403881d085e27443898add1ba210ec45b89510dd22ce43308cb118d62d8434d87d703064504383807e824b05240a087a5106a1dd43308135135628cc4f98b1d15ce2c940928b110c86363c4448c1b1db610bc2958ac1258234cc7de8ebf1556236c206887d05b20b3c3128af722ce364c549887303724b82312c3cd15823b4452e8a9307822e7a295c135164a05243ba81410f4a2b9c41a81251622190c444842f163a221440e880713e628cc4d589c51db6306c13a866118e62a4c3128af70a56459c56a896d10e610541dd8e0f16c118966c48be310be256a092cae7163a27cc51989ab0dd2067457b863d09a6364c3228889183631b47ec881d037e4d9c43788730be622dc460875b113e235c5c3820d1efe04940958375152504d631289ed0f5e05240a087a50eea221444483070cfe04d4924852d0eaa27dc4d78b2d15862be45898ebd1c063eac6488edb196e3dbc2d18c9917fa04a430f4755a49214b4444842f0eea23443aa92ba91a3306c3909397177e2224846895d05222a1c55d90451b2606fc7304755a5962c042698d93182203bc1218016826b19fc3128149110a2224183842f13da05043d288350eea2344296875508ba0d2447989f7135e2cb456192fd1626380c7d58c91079a3b6c65b8f6f17fa3ee40ed81350262122c2008a9506a60dca479c8350eaa14b4444842f0f5e1dd43908bbf272e306c4798a9d15962c6c9658353079a3b4453383c10dea460c75f84bb0b8e438c3a148f398361c849cb8bbf0a5a22144448307085e09d4846895d05222a1c8228c591cc223cc22281b7153e1bf41e68ed114a20f04654495d957e216454847558a5a22243d782750eea198497f92bb0e422efc9cb8c1b211a1d544278859208a2adc21d8e6091a3190c9668e591d7a34cc5698aa907a62dd233fc625029222242178885100e27b40a087a50d4219fc0ce895d11a24aec4e092ca92bb10bc97e89c125fd23463748889085e221440387af04ea20d43ba86610e422efc9cb8e2318361d544e088d110b22aec54f84d31b260e1c60848d19eda2a1a3aad08d183622144448307109e21648228755156d213e5438ebd15111c1e1a287068cff22242178885100e1e9431e86490cfe2aec75e8d33159e27045a1467fa6de1b4473b93391b2d189664b814902821dd43128b2d0e4233dc33f88851112201c2178d89138e05f491c8be320ae0fe4370917d26b614ac0ea9091085919fe2b1884f02ea1aa43434625992e27b40a481410f4a09d441a8775110a2224403842f060e2694296867f18e61894295895d135e2a5457c8b1326662b5c8228edb1b1e31641bd8415077610ec5b888d1175a24142d191e71fed25764428807111210bc33f852d1b12)))) (q (q (q (ReplayFast.packedGroup 6 0x28641b9822b114542d62c585eaa15719740fb87188b3316942cc88449c4b19742f28e2481a700b406948b3903222ca69bc7851a6d406602a9018a0bf3be482f50a18c9246ca6a0c79d1a8142463748184a1071dec96c5073871603f407d92129f533aac7d449479d56251a2e0ceab0b813b0e40b8ec2a0df0ee48f34d1b9f32346a836c63921752e9e3248ba6a033196c80c42f5815e0bd26cfcf991b3d417e514921497d31b2c5f44707911a1c1a821c0af2681357e2778d5e9b03112c6c0503f8d421a020d4c1a9236d1c363869042a01709348b8406d857e01b27e5c779194128d600e8a348cff1c3433f4fbb8efa4e7a721c4e51c85205639488149edb476c0aa4f3f8f16480a795c78d21713b26396933c9d8f0d4c9704e778c964be229bc6370a6d315632a8c54987f0efc61f4e1584da3852730c56d2711397e052914a935b15b485a44af895e26b272dc2ef214137861e98de09cb302b4057846c911710e440e888a9c331aec6df4dd9817e33b2684c5af0a7532b62f98cac99ff201c4234cf7a4462c6a677ca9314d233545444ce7862e09ca654c80d166d325e4068b2098eb16444024c73803649a24e0c01913812f8e98d8ac6874f0e9c54d4bbf8d0245b43444b7585422dd25d6c57927392e7e549872115292dfe0fe871696eb05741f648098e5220225a1c1c903a6056251ac019003641bc4ad49ed8686122a4e8cf9f081645824e6c3bf13e1271651b8e231445270600d801d12b526f63f189dc934b35ac6968ca70fbe3fa401785790802065c16b83f718f60a8421487bf216e1f0a1c2c75b070a21d24b6d205009a0cc24aec1ff0e351e9e1e984928a53158c294453182120112297c61111090e1e548864714990da654383c114a1088e188822104e5066e0ea86e482ff0bac173829481db2b5c1dd8a9481a721f41b389bc808f011c069817f16422c7440680ed243e2212076c0d302fe2c4407680470f4e1ea45498b2516422c7440689f3146626ac22e82750eea0fa47068885214a221c35886c1085e0da470f901115564c0c1e6819b04462c7a1b4c0930b8a24248af417f81a6011c93187a709f61dd40bf838706d1132e589863915f10e1e6ec90390fd228dc4d78b13152a48bc57c88851112429443d8e0d208a18e4408869718f632dc49681bf0c36187c2f884da86d328fc4db89ff166e2ca458b922d15fa1c8431c908d1b1e05e426b8ca1272105fe02380d3111e03b493187a70f5214bc0bf43379636191c533417f8eea183419b817f10b240e43f48b13152a221485284cb10f638348228811079a1a5c936417f89f605fc390880d20722c6c5338a9d0d7e1b041e08647241227545238a0704ea221c1818387118222bc498805309b24e1409c849910ea0da43a3452f808e1ea43d3926301da034c44783370a5e14c442cccf9165914c61e990390fd22a54265c4cb0db61b7443e88891492100421792ea8a5f195427d86b11dce14bc5038a47165a2c6c54e8ab50e42203435f86c106a2482412988c1126227549c288748a5f40e45898a95155a1afc3608d130d2e1a648228e1f196d0cde58b8a9916522cdc3ba853116521c8459b89ff136e28fc8468cf7208a383444292b11112306c75f88070a5e10bc19b8ac68a6327fc4db8a3f0d7e1b04846904520d905fe5968b130fd21afc3608d130dda1a5c34c8849108221f417d82d3196d034e02380d316422c74406888501a6011c3d487a701da2c9458e8b21101a27cc51989ab0eea1ac429886a10cae1a14750860b055e1f5c43d817f10f914c64068887085e0f4c32e80550402056c0ac86b10d4214c4075807f0686122c3429193039a49320cdce4901524c72069c0ed008e498c3d480d303362a545968b290fd226bc51b86e90cc221ec43e9045213633fc4448401032e2b0c2178f890c4715ac8c244cb965a2ca443d909b110a33fc444868b1586201c89f842f066d066e5968b290dd2117413a87750cc2066c57c86cd0d961fa44d789f7146e21ec43e819702fe204445e890312961a6c03490d6833718345968b290fd226bc4fb8a370dd21dd4330887b10fa4514345840102fe4ab44088883118e2a5498681c1213606842ad8ac3271a2ab20bfc1971086210444382d3202215d426540d3808e034c0cd817e870f10bc12180ef070e005c55a419b808e034c59b80ed0f4e1ea435885310cae1a843908cf713aa303c30584c904862f1c315819b1a3a3a841a183d30402015414a815912f20bac906937f1e0d034e076804724c61e9c3d480d30cae1a8481c89ff136e28fc3908cf7110a36fc95888891836201c82a842f1532216456389d11dbe177c2988fcb1f7641ca298c6570d4213142ef860b0e2e2f1c1008ea081a71ac432b86a1207226dc51f87210eea4e1c5978cf720aa44fc3058bc70d02066c0698ea10ab64c741e9820100aa01fc0ac823b039a25b219bcd8917c64c72195c88706fa33ba111d2410a5d06861d58c8c82970afc11140ed808e498c3d3877501da052c5908b1d15aa2034442880d16222c944f98a3313560cac44384391f5a4e8a0a5c77502962ca45968ad7162606843f4897710f6221485288890d2e1a64408843b196d06865898b2d135e27dc51b87e912ee21ec3768697108220449d1414b82962cdc40689d509924efc442414b8eea40e451f89b713fe) (ReplayFast.packedGroup 6 0x50747b84c4d803228a400d801d00923132a0ec7791381506e00d801d0032012402193511c8217943cf853aa833007400d801911122fb43589417a37a46e2a0acedb1b1e31647b78ba711794bee83484b50b1a3dc400c801b003a251449180390dca1ac44ad941512de4bec4e3541589f63dc400e801b0032256c390877920d212d44a2892300721ac43a1874705b239b4a0a86351715505681c908d1b1e3f2c60d8c271c0a251c7b752fb8e421de43218c1b0e8638147e587f525f550362378b3897eb19445fa4dc38d56370a8e0d0b9281a4702084c10d0212318c0224d7fa7fa0c3c4148d7ea82718a40ea9258a38718ac963925903aa18ba61dcc3b1e8604348e1541190e60f041b9503586a221d40d083890bee17d481a540f8f263fa22d5c5ab24d950362f3807d0695502e8c08ef8a80f2b7ca038ab4a8132bd4580868f15e5501e9188c269ce3309c55244319ce210c2a02cac11596500e6538ac49d1b3a3455a5401960a2c3c3ef8b08a7ff2a9c21b8ad0a7fb0c3c62b4eb3a0ae3acc1fc53fb984e2a129fcc0f90c764492652c7eb19494fde1328ba8a7eb13342688b58a24f1a4489353f3893213629f8cee7073a0e6c36c86d714614fbe5b7841318f54fb63988874a7d73b6428e53e995762a7c5438dcd14a14f9e14e829b068608fa142c05507a64f841a491ff1bc228a40fa93e705da0b7c17582850cb62d0a9f3c05506920f4c8ff8de104be08fa9dac3d300aa4ed414e53e583f638729f1c4df0a69465619e9194a7c3098c19e829ca7bf17dc43a53dd87820d5c9edc0db06e94f667f4822b1a3e1c8c6b58ca7175a0d9c20e8875116a3bbc7c453d78b5a16e438e53d58c5a043493e53d385da01fa9e8cabd21362a3a9e7ca9f21362a1271fc5ef1c7d4f36121876ca7970aa43e153c9966e1ac46678b329c8b1ff4722886498e7007463953c782ce33b29e0c7e50fce22d24b8c01d0032006c4b847a783ea1e9a9dfc3491bc14eee25884f2a4fb006493e53b982ce083c1f553b7844209ba9dacde1043a09ca9b9caa507562a327facab107562a627a9c8b518f6227c7a980fb1fe93d4e45e8b6f01f63d4a7bece55166a4dcc5904e559caa3df454053238f1a2cd4590879115d91e36991878d15dd4c8e3c59322a15f2c4c3bf8b168d7b1af485753b191da08d29d4c03d1ae14e96246849323260bbc0d1842a934b1de44d2539fa6722ba49cec79116394cf62018f1aa0e717cc43983b1267a41ca982c7a326094e6e58a8b1115223c5453b5395868e21929c8c13b14154e3602a89b09ed33da43444ecf8cb63b3a9c5c2632713015414c53878f3e011a9c0c3d100aa46ca9bfca13201e283a922c33f24894df602a905aa6e71e4c53f5371964a3e3c5414c0198024d729b7cb25182a2cb219dcb0114ce2a7455a83c106750f561ea829696832cfc5a08a9aa1c326248708a4c9ed316bc2588f689c6f0f4c71b4b9b98462e6c4d645738af215cc37b536396661c8c59245258a4a1daa9adc4e309654d5e54c878b15254d4e9488efc98272bc45808c1316494d2e55c8ac121062aea616d13f0d021a142ad816f167630b29a1ccad10e93ed645e8fb49e9b19647a653418efe1e14576533d886a2e12669c5bd19a54ce63bc878515cd4cde1a2829f05da219a845c48f2116124a999cb25153a41fc54153238f2e2b9a3c6c78d16450bc659b878b16490a161a1848b050a0bc2930cbe524c14ba69748abea6431f64420531d96b600726acc1f51ab14c6e5988b230fbe2ce298ac7910f2629c2986d19307ed2efe5df85671ed201ec783530584c61db297fc1e708d14bf60f48a5ca5f315cc28484bca5eb3f8c3ea5077905a41da978ce211b394bbe92b84b124b14bae41687d4a5c716242f552e184da1db296fc0a122a5318e631801aa5b71c2c17e52d9905a3622969cadf086e2ad2963c5b50b721da295fc87b10fe1fa492f5153a2a60ffa187c30f06161daa18ac311062a1daa95aca9315ee2aac1928a5ca55f08c453852a182f63da2948c2b70ffa1f3a71cc07b1c714a2e2d985af19914a1e27684b2971f49645188b8f0ed52d6e2768b5aa4fb007400d91bca4db0294051933b0d0149a65498351155549663b78d750ed1495e2d985af0ed149060bd81d3002543a687492a6a473464c24750e980fa1a8c8745235a3d2299a911c7290f7d487609f8716a42b3a3490e8437257d484e1a582dd05ce0fda901c2ed047d47ee5608ac3158e40e4565433986720bf2871d0e315f147a652f8a632072297286bd0d715ad479e0db8468a3c7437455650f3a1e605ec91c9331013543ce05080a321e536be6d79258a3bf01ec03c8804a3b726cc4fd8a3b16e5472e4d589f314662dca8dec049008a18ca8dbc44b268d46ce19f919584c20a72389c71307f9462e2299346a30b1f7c54b5171822e3be22c3c53b0a72161c2f5516d8716358496f4f698d123da434251658db61b7493e4ee188a63b821d6c3a5075a29a28afc62b13b21a02881c45308aa28a41ce4c53821e314a75bc4491d6d1e063c09102a2a7415c161514b89aa4dca8a0c0fb012d449e0f286f8a217010401e861ca1e7158c99450ed9112221421788071b1143ae21b83a51f81438e4798af6a1bb4bd455a50d7a5e22b5285dc3d123c542e64358d7f9afe21924b7c019003a006c4b750b7874a)) (q (ReplayFast.packedGroup 6 0x3d3c2f985f100861b34308930a80871d3400c801b003a2e2c8dc85ef1292011c2f885f31ee200947c58f4f1c8225c44378049128a010c4918cf9111231cc61b896f247a3e0c2c6895b1c0638144a68a0d1391256e00e801b0032010c024874d171646e42f78949008e3dc467c8c73124625140128f8b0f0e21bc7a785f30be2222461b896f1f06221440e845d0072024c4608ce51242227c4ad865b12ce0f2496e8239088d256e02480430a7212d44ad82291f1d3e0e32b905c986f1e1c2698d930eb606fc6724b8b9ee2255c0128f8b08ba006c00e80190092251449180391df22e2c5d08c37237a192c4b789670d62163402683c9110a222440e8f97282a31dc4e04e41804a3e2c7b887870e9a006c00e801900923be46df8bc50d6218448dc8ba120f534de12683b30f0e1d64438838d071206fc395875d1fca34dc07c80fb19d62dbc8038fa299ab19dc2b8887a804b0094522801d0036006477c8a290f9633526d0c5ef0d863a7c30c84a10a99335600e801b003200e449189451ee200945228e6d1f3e26161dd8fc08f9710bc21b934c85bf009416f438385ba0a6216fce41148a007400d80191df228a4613888919362722012cf71003a006c00c8f9f004a0eac66a89c8804b3e7c012858d003a006c00c8945124600e41c1894919aa41a41a882df21aa36844a689850846464c2008e6d0ad60dc443e8e0d0fae0b6463d87cb12e222cc443888508861afc45e47cba2fa156c77e86870d621f2a4c2cf9f05be2614012858d110a390635886bb1c7f49f48dc49858036007400c80491452201c4c289711026202c5248c730f421db24c2c0250b1a335483483511c0e007400c801b070636844a6894921aa01244a28043124600e45148e3f085e2614639834900ea29240238e6d10360a6470688bd044a0dc420d862318f5261600d801d0032261271fcb7d23722224358927c9b430d4486a801d003600644a2803916ca358421e86f51d2a201c7038bf116ae28f446d88fd149206e48a1825107da366416682aa85bf3e7c66a906906a2006400d801d00863be4514896705be0f4c200837106e6089406c829508fe054266ac0250b1a007400d801919aa496a16fc01b003a00644e380250b1a0b7c66ac42f28310b7e012858d1f3e007400d8019128a00e492d906906a2430416f894d13a236845b2843d18620dcc05f90fa85bf259c1e9801d003600640218a2907ee3354161834305be0a5266ac3f71f3e006c00e8019004a0e0c4a482b719aa3bf26d0c01d003600644a689d11b3133564b3801b003a00640248ef9186e1b921c1c0250b1a255c22e801d0036006401c86610d6e2f6c3718885085e0c1c92d906906a243041c189c70d6e1a3c7068a359e46330c37c43839ee2006c00e80191c7e505a012c0252372192c0128cd523710e062f287a50a7500967b88957003a006c00c8043145239044b7802514920e043c284d306920e0c14e83cd07a63e7c834896701f206846d088830c3d0e0e720896f004a29244ab8047210a28b2012ce4112de1ba400d801d0032012477c8a290ede474c3d09069004a2fa44e383831b1a28d2720c01b003a00640248043145239044da83809c8317943d286570a750e06524801d00360064012838112e2203400e801b003233e444386b10d8610bc4a4925b20d22d9472043819ee21dfc00e801b00321ca46678c85178a450c308842f10ea496c1c090689ecf0d243d28b789c8343a44a64a3588ba09d400e801b003228d443e8e41139200c44e84e419ee228d443e801d003600644ad80251a26065c3c889450072387c5ab88bd126e240c34d80690b923d9a03ac7a100e90e0e36185ef12ae006c00e8019128a248c01c8bb721a2221488d842f037e0c1c92d8b5720d20e0c4ad4935926a0e8266ac01d0032006c5c54c4d81d607f40a949b18bbe395a4abc01b0032007431a80491df218bc7b889570036006400e863500863be48dc93511c8219044b38f9f189a4bec1008f8b02b226c41e780d920d20d441ba8231138131366269069148a3dc48dc864112ce006c00e801912ae18d40218ef906a233540a981db1cda10dc8ee4cd581b231bc4e34c4d948a3dc48dc864112ce006c00e801926a245ac0128c4d0c6a012402192bd07a23e2c7cf832d12b608c466a85390a7612d42de8f8f108e29244038f8299ab3e2c00d8019003a00944ad9267100e335451a8e6ca4cf006c00c801d009228a493352bd9ee246e432089670036007400c89570c6a010c77c8a2902b20e7c0ed842f1f3e47744e3495792ae29141dd8f9e92af18d400d801d0032012477c92bd12ae18bc97dc635003a006c00c80431df246e4720864116a6259a95ec3a30c6a006c00e80190092010c77c83c912ce056431782011c8145ae7b886350036007400c80491df245ac317941aa2d74bec7b88635003a006c00c804722d6390437192bca2d718d400d801d00320124021916b28422e2c9a854218bca14d28b5c6350036007400c916b12ce19045c591b8a83f1f5c8bf516b949212d400e801b00323e7ca0f93510f4a256c8b58f8aa83f006c00e801900923be461b52fb9ee2006c00e801900923be497d896f26a21924a0ecc3712cd4bee7b886350036007400c8049008628a429c853b0bca16347208647257a1dbc4b38a491a0a4bea626cc4d1492) (ReplayFast.packedGroup 6 0x449627787689f9b435c56f4f4984be2ea2693c3130f724eec9754b5b814602844194b4795a210cc55e49a5a1a22a3206bc0d7013524e67a48a92822313249e64045822201122ddcfcd16090c2e18c830b10c916ae2dc8e6c8857286c4ed80928567167415489011272024c3648e60855f08044468494820f10ac9e2842b14ee3a6c74e8449074629a41e08a4b1da229cc31c810714ea46940779124820f10ac53483c114963a7474d83a3047229b42248d27085629dc74d8e9d14d208e4536844907460f045258ed114e61aec330810716b646b48e883f702ea05ec4d285bb14fa4a9c98c927d068e0acc00c8971168e4c7415785ab10cd4a9e6df8a7a934b1124507935f16762a0c53e8a790e4649f44d28a7aa4fb4c641cc826b058546b65ad842b1d363a74534823914da11241d183c114963b442009193150646b443e526d90ce120443151ada35a156c6e351ad8fae1a0434386eb0dca16e41f987d11b8f29f43ef8a7891d31aec5f68039036e111c49088e91b1e07aa5adc42b1d3a08e45368b5b0d4e464a5adc6a71d3a3a6c2158a69047229b422491d102ea041c3458a7707460f045258ed114e61aec31c807f068e122c0ed86f8833f164472d819e820f041c54145bb9b7214a45a34107885629dc1d18e9b1d3a29a41e08a4b0b7646b411c8a6d1da229cc35d8a7f19f229ec98c8d83234a0e6400c810704d62d1c5ad927d0d1649b46e392c6a4fb344c53c45bb8b76043c8d293c48b7729dc53a8a730d6618e453491ad0b762a0a693c107073516ee34786f910fe34940ed8401234e29b2215ca691d3a0e8c74d83c108562a0c4468a7f094a29b48d68a4b0402469c2008423232610946c191a50732041c2dd81811a4e37d453e4d27a52e41541cc80191aea3b7a2ddc3ff04420c441389153168e00648e284ed0aaa175c69385bb0b1e39ea8d3c48b25ae469c1cc442b94960804534842b235a124c24782e7234e0e648d6c449094a29b2215ca4b04024804215865922d20d1c24a84931cb6114400c85dd24ba1c72215c201240249f400c84510216123c24982e7235a19747298151034e469421551ad840240b48d6527d8402177432c871ea4030d0490052678e5a21d410b875aa4b7009c35c93ef06f1496635d8a8ca47b16d40ea8018a45716d437251ed84ca1e8497851e187a24782757c0231d5d46f6481809881c304ec09e80bd01c146e64118825003107260e481c70741465e390872704ad12e644d84b916e145f63e785b30fa538d64158e34a2d71f3c3ea85850ac944261e68c0ca1f3114c87c50fb865a1e3c13e50e98146029422b445995da2bc4573903915d10ff62178d9c839f0ff41fb81cf08b14316971905aa0f720344cc419f87f24d7c0cf807e81d303a404d5069a3260fe27dac6c11f69417689f8b819702026a812d08d10fa21fc7e587f5232d401e15f83fc9f47207421f888692bb22344ae4ee38e563b8a1c1c23b070647b27c8c4e31f171304299431d94c6190457e4269803209a415d882d06393dc636c91089dfb13bc75ac62b0dae39b631794130c5518fe8128aff14ca18fc5774e41838e1c5a71fc01904de48aa693d1c50f9a359c2aa801899d34b1c92c4a45948a2c1264dcf99135531ce415882d003130de226801897cf1b0c5804a4995fe446c5864a458f162c2a04fc80b166902763d08349052d026e04d809f013a006203ac24300e928f641087fb10ce15fc3e64a0d82de1a1a4e8c7fb0bc6218a4e4d193089a12424e3c2010cba38da4e0c2650f4240ba4b8c829104e00624b7ca8514d209346c2494d89ce39f24a4c79316ae22a45b8896b0fe6423440f887b128b15d46ab43d5a7120f521a6c2dd0699248e3208d268f6b2f646b043818cba01541c042e18456002c013837103263ad2104c0551dce043c67481cb041101263da8670808700f401f809713ad00e64428307111100961e98be6803b18e437c401b8fd2369200cc0191452006c00e8ef90072292401282e1008500967b88e6d004a3e2c7cf804912e248a44e046178fca21ea024c617110a1ac471f801b0032007430b8887148a012444286b1085e26644a492a700fa3bf2170c807147901260128f8b003a006c00c894d0092016c7cf4049803a006400d80391492012417088868f970dd41b8819305b6431230bc01b003a006401c8a4900920b8640382e080871f2c4434039803a006c00c8ef91452185c4e48c9b1ee200947c58043148a0f1400e801b003200e44a28923277a3e7a4b3c04d26cd185e7b880251f16010c52283c50f0e006c00e80190092251449180391df2093421b918d071e32f4438835d184e2e2c443875b0d62185c0e0881d23722d5c318889b099a19344b740438032007400d89c712ce010c1a88f9e80873dc40128f8b0f0e259c1268b8b0766010c00e801b00322514491803910ea4a64860872d0e56110c4e888c1141a227a5c5cc1b103616843ae4a0da37200947c58f71003a006400d824d07660e340248ef901e250724e8d0c120ce3d3c460403590e20d541ab889f19ca00d44604967803a006400d89c900863dc40128f8b128a248c77c8a291f3e0efc4b3887112b625344e8909100b646647c849679d5225344adc44907411636439886f0f0e33d44419298808721bc7b880251f161e1c00e801b003225144918b8b2372))) (q (q (ReplayFast.packedGroup 6 0x286c4ed941d14da49fc3c993d9212641145628f57111a4ff44108e4522d24b927abcac11326286c79b84db10fa367c0cb8f56a84b1ac438e5423837e22229fec5e5111a4ff44b88a40a83b09946cd83cd1c41506e32b821aa8331ac46684435886a0774235533b8f36355a97cc1ff1e0d4b160778620a5172a7c55b84311d0131664bb86bb18b2260445e524f953e4bc410d475390e21d4c1c64c2984020f3c2494b678c2a2b043c58639106a264c50d89db1596493c79b8d8f185221f48528c1f19722d9c661524f958218e441a89931436276c5658f371a26363c43e8697214a22f44928c7b05ae367a89fc5a5227d46f62e68cbb1092451489fc2fb1179448e3c88e66908b210c42287970b9d44865438ac1156e29b493f912117662b2a890c9810f26264c50d89db06e20de4826887301b241fc3a384b50af62b2c4c28c6b208a10e4345819518f6182c45e8635176d3eee3c38275150e286c4ed8ac124fe1c847dd8d030e8e22f42bd894b1326286c4ed8acb082a31ac8128379032a1a6a160c2c11efd41be0c891bc9eff42347e58b729b171fb42088233209a2daa4c0c43b1b15255e408892f8872221a474cacb150e2d8c56044db9e6e21ea10dcac915962afc54f89931436276c5438ac112ae1a2c34786970d322af410d8647078241145b88c7b116a22b44978929130223a455d86bb17da00e47bf808f03be03dc7cb80730dfa187c2f88cad0a0a4be411580531f1e136a7bfc91b0c8e2d5c2238d6d83d22ff24c0c9931436276c2178fc1110e222455b86b10d82113c2288681116645842b08ac491d3048456088e913024b14136862919a21a043428fe31d42182c3138773100e20b48908ac48c531ac431492f69303260436d86dd22c12606340868513024cec8b084f1251604543194981822e18cc6ca84ef242d23a650d899315822a1c55f8647208a2dc448283c113b62b0c81c8fcb11d21a044c08d6d22c206bc05c8b569adb286c4ed85950ac22d5c56286c11b7d26065608ac30e422a1c55f9045014a02844c08399074235b413a83cd20de2ada6b6c6851e0e01e49278241227e49dc08a498195822b0c3908a8704ce0984536924f20fe1f5c4c048e99436264c5b889db0d621b6c36e88891836251c00c8b5708763e5c55b804d206629b210dcacb157e255c3478abd15822a1c54f8a51043618d431c92cd1576043c79a8ee91a0a2b0c023916509921c845f1938114da493c83f8d850fae090c92383a084372a7c55f8acb12ae1a3c55e8a5128321a6434b8ac1150e264c50d89db0436105443e87f5130a2dc401c8885085e10ec4698b571836168c5618f7f1576043c774864f258a459210dca9f157e2b2c4ab8a5128321a6434b8ac1150e264c50d89db156e0f3c822888900722dc463d842f1ede24fc1cc81bf0486086c7688aba843723ec01c904511d21bf45fe861b10de21cc656822b04363cfc15685d10f223fa24abcac1150e2b2c55f8a9f1326286c4ed8d6d14a2255c6358d13156e2b1c8918ac3239e29b43c9887f083610748498b7111c647bc37c94198d621aec7748abaa3df06dc0f5512398d6423470690451f963dbc62ac6c1036e1be24abcabf0c722aec7748d050992255c6c1931092af4b3455f863915763cd45618be315821c8462a8a870dc6255c9c3938114da493c83f8d8510fe1f5c1218bb3248e47ba6b6cac1150e2b2c55f8993143621ec3f9887f1ada191c5ed86b7220e00e46854d6d95962afc543864710f62b046b58a1b208a1fcc4c98e0d16e23cdc3eb8ac5153e276c55e91231e46441c5ab82f31f9600e48b08ac30d621aec4108abb185a045c6b651078d82441a104c3d10caa0822a0bc8f904ad4c8679e87450e8608ac25c528595561e2c5584da7837a070c94247038ca23ad2380c1d5238905ae022816b01ad16a62f485a91b4d0ce635591690e021c0c19c52df9636173459b5035875640d2839c5f120e5419e4389066a4831e2c9904c1f8c86307a6d6c17725bd060636a8dac82e30754920409b82e2026a0b5c16b013505de0bb809a822b045404d40e581ca026a073c0e7013505f60be809a817702ec04d40218042060208ec0210239007e00f81808237007c08d411f803e047a9f8ca831a822bc21e1cb3715062b7c1e18af096a301545a853ef8346066480353e7804613e29e6cb1b15be07a453353c582da4cc29decca9110d457683b915ca71333e435f90131f69392672480a901354d460778e3682e705cc04d534d8c5a18cc32884f4a5d70aec975531d987a0ffa985c2010cba1c5a8aec019105629022c8c591091e12340d282e900fd2e1e7e78fe081fb0ecc69b900b22ba03f4437887120ce3d4470388c096bf2bb459a86e90c1a048451f89ff136e2d7c5949225170d2d7e55886bb079e2cd431c930b01de221430f880716bd4c2e6069300a5f730746cd4f59831e065c00e48e5807218e47bc88e5032a063400e48e581be232446688bd11ca3d626b8caed244a2cd459486e90c1a048451f89ff136e2e1e91687850c721ba43068c6d1fb2187c43785f318361d6c9288039170e06fc6b852f1821e4fc2971cfe31ba626e43e6416182c22dca96ec08d011e207a96bc35110e94b1e0eb8b8ea57b079c37e52ada55a32fa684cfe31926169c02a8d08a54f3abc9f3527d92e21db28d6c10b17b9) (ReplayFast.packedGroup 6 0x475c15d81148e732b241218bff1a820d1c52883cf055d10ae3d0834921be219c4468fa4856b2b245658a8706a20eac8608a1b158241144c9826710f61fcc43f841d18f6276c84788bd1762165445c890918d61fa419988d9116a23346b58ac509b620843eb87cd0a7e1f3c01b8ab90f2229b493f8c9506ea09f406f824301861dcc43a901b099212c439c8abd0176143c2ad82bb056a4b3436a8c0084cf2b2401b8ab915822a1c56589931436276c3458267157a411421586e90c86383434b821b18f60eac1a890c10b86423c45e87a90d7e29b4a0a88848f53276c50d899315922b2c54386e90436170c1a883ab21822b048228e0d18f600dc55c8643117a3dbc2ca86bf214a221456388070b46205c6348d91158a458455d86dd1859170e21b898488572b24565803715722b043c88a871326286c4ed8abf27b22b142e1845d07762d8c4c2842b158e270421845c38d16099c55e8abf15962b045648a87006e2ae43c88a1b1326276c9ec8ac520aa411455b85c308561ea454f8d7d11ca08944748f89083a37ea474cac915961a2c82a8ab70b8610ac3d48d7d153e43045608a87208a00dc55c87910ad615f42ba88e922c21bac36a8c010ac61a1490b825f24dd23a613a82f318d231c456348e5932a065c43c8f890af21d2a3d4c6671b3510ae5658ac1150e4114564803715721e444c98a1b14da49fc215909318f6107469c4667889e11448b045c3950e2b241d183bf06d20eac5368a9f1b3a360c227916084cf099c565868f159200dc55c8ac10f222a1c4c98a1b13b64f6456285c3077e0eac53689c1153d170e133882114362b2c34a89930d262b04543904518f622d43478abf159200dc55c879113b610ac3d089c1205e2a7c6be824304be0e342e1822b1dde21d483c80bb01f6449455d45c3932a0dd443c80bd20f21d12215c68b159200dc55c8ac10f222a1c565899313b629b493f9137085621e41bc8371018244ca215cac91326276c83f8f1910e241e425a837527ba036452886590c15099e565868f157e1a54349868b159200dc55c8ac10f222a1c4c98a1b13b62b1c79b826714da10ac1f48b6310fa08ac1b5836706de22d463d8ab71dde21d483c85c3153e474c6cd80ef085e222433380ce8b872a1c5608acb16c60fa4564803715721e444c98a1b13b6430470f8c710b86455a215cacb150e2b04564803715721e445638f3704ce29b44c98a1b13b644dc3a5874507d22d8c25a88710e4e22d455b889f27ba29441e986590c1603641ba83ab153e493c6cd8abb085e4342133cac91326286c4ed83bf046241fc43887270e4a3c641f48375096a22d406c889f0c164f7432c8a50806f13ec133803715861e8c3cf8b67159500de543803714da099c3d28be3159500de133874d008e2af456483bf08560dec10d86e91fe200dc7dd85ab8d92306201bcab715962b241338775077e16ac560872104ea49fc3a384b51a061f5c3a68047157a10ac1bd821b1fe200dc2f289931436276c63b9271158a195c3d48abb11ca294402b814728423dfc27281af22c246e496747a98bde266436190d110ea201c1ab87cd0a7e3a7a2d5c26704ea1d343d4442b84ce09d43a687a915920efc3ba8a9f1afa2dec1268097037e09d44ed8835158249fc3909183241236141b8803704fa168c22f904284cf2a1c56585ab15862b24560826717561ba45f188351576264c50d89db1e9e3f2c4748ab717660eec4c0887f204a10ac4548fbb1212254c846869b208a1892474cbab0cae16ac5618ac915821de43748be30bca264c50d89db111a4f644748ac5100e46e444281f92849301e390887517de0d9c43e4bab8b562eac56142678b562b0c1338bab958216865648abf0436264c50d89db159642347e58e0501722d5c2d08b711c1a2a1a2d0cacb208a2a1a133c65104ce0dec6e685a11b2e1ac431680ef1afa45b25aec201111a00922d0cacb0b562b0c5438ac915821de432886e91326286c4ed8be3111a17949ec88e9158a46e40fc8baa84cf2b2c2d58ac315922a7c56087790e42099c22e86e91326286c4ed8be31f962a1c9ec8ac511d2201c8dc8885110e1d5c0d785a1123d23a62f2888d1ece218c75c8a6c91cb0f3c978426791ca2b1c2d58ac3156e2b244c98a1b13b6099c35886d11836222455e843b15822b2c5d9902484cf19442d58ac315923a24315862d0992138408b811522c2099c4748779158123a65e28ac524ee46e411291630fae2e7456048e591d22ada2d5c8e51eae301c27485ab16b93d5e32688e48e0713a43814dcd95920eac54348e5a2424a2c22e8abb09f623946c68acb09b63cdc43e819715922b1c70f8ac10f16264c50d89db150e41145b3827518e215d45d88b7298e32104424880f065e10ac4844b6795822a1c8228ac9158e1e2c536927f21263d5a472c8e522424a2c44693fd0bca07e45658657205a1c74345916903ae21fc1a38c7091cb44849458abf15762b2422e8b67158e363435d837b1436276c65f8807150e35f43b5894d0756090c6e693e911ca0a1493f837496cf2aec55f86bb159236345b3528b956e0dec5658a8715822ecc5b18ac7194e2b1481782432515448655d8a9f0436506c5658a871582509c55b912116c62b1a890ca8715922adc1dd8acb17662b0489089c12805509e5658ac1150e1ba427d8ac91326)) (q (ReplayFast.packedGroup 6 0xe6a07fc79f198e03fc1d0826d1b5a006207fc39108aa49f2019cc19038e148c5dd8dc71ca21e7c3eb84c9006603fc2f2931b0c760f3c5bd852d1b2a0e8413687670032219c1a582dd05ce25640bb83fa92b34c9c20a89590fbe3c6c5624959a64e27cc4d58a3325823f02296ce510cba17943cf87d712b21154296495992e244c400c452d83ee075c296463b9ca2132407f865d0bca071c3cf839b073a2eac51892c703ee1154296c7170d164c4207fd02b17fe148c6e3812902420dec98d86391a722fb46c7861f0c3200f40648959037e03fc2f888d31196226c5bd80df187d00ce2648c1920562ffc2918bbb1b8e2d9c67e81290c764c6c79d8d391b1e187c30c903d0a5a00f4064886f0be21fd43f98793006601ac813874699fb2d9c67e931b0d6213240e3902b17fe19044448619085e17bc1d0940104da1b5400c4cfd9ca2179429181c720562ffc5dd879f0fae493c4318867111a0c7c993865719fa10bc1ec839a99fb4344235940103b633f2927c1c71cfb201c49ac7671269071e8158bff1ca21e7c73e84c909ce138c9278b67263603bc320861d0c3e1ac40e38d38a49f042c6319374838f39442f2879f0bde500432b86a10e2e071c63180d5178d39f681585231ca21e7c73e810b00ae1da44038bff1ca21e7c91dcf831a72221273ece5112e239f2815ce510f3e13a46638baf022e40aa8b6c47510cd148e29193f717fd148e72891ff100e1f5c8b681af0a460f34993931b16f60f445b3864118d615f44438885085e10e43658c7d1bf603bc64e51ff84fe39428b6c523079a09948c0879f003225c419f886710ca1794449452384ca46043cf8d9d17ba074c00c8971061a46cc982852310cd16ee27d8e51110e221421786b10b76487c8c292c122da22340fc8a79004a0f34132805923fd46160bd9057252e1a128b6cac122c3016c5bd515b8fbe1fcc4fd8a3b13660a445624fa3a2b61f7c4fd8a3b164e3e8c562515b93e628cc58e8ac11f473e8c4635157a80236ec3258128a2674ce49ce512d8dba1b6c00c512190ca38b441950f5963a1f7c59350558252023c81ecb1f0fca1f9c51989ab1ca220d46c7806b18f6250481e8bb10ba140f651989f3163e1bf40ef90c3197d40161a391688c4f189c5ff87d71ca23eec98d85e5183218f42f185bd111a2c7c3f28a331356437c4328dc71ca60d1c3ce807f03064f0449484bf0d5a01345b38659189a07547a64fbb911a25c48968fba8c4f39443eb888d207a13c47dd81f9200a2f34313871d0bc63d5c38c9169068e21944e488070a3940f63eb8e51200a40f2815c971224a0452802c88d0dae1b647ddc97100320d044324f5789de13c408b8c6302293d561ad93ec9e6f0f446594eb98c5e18ac0868ce89d1331a400c410989de13c40844e0f92e2219a659c10f17b932661dd8b7a8a0718f469c8129111200e47918edb1eaa363c6fd408f8c7a34e4094852d1b1e3b6c0478f230a0504a66598b10811f34e431e857d0a5a221434c8503011e2ec440b8bb717fa133c4d98b1f0be6187c3fa8791116a229c64c850f11aa239c094874123de03fc50e8b7a8a0718f444280391112394441a8dfb1c0606dc4c08445037e1bf4746861f1b2614142818e0f163e26ac56a8b1d15821f9c9e08b71006223dc48290051b8d383e3ef87f5136648ea6fdcdcd163e1fd48ed4dcd8fce1f7c8e54553911a177495586d30ea2154c6e64d398c1a1aec69c4dcd80fe4a5c4ae4d39a43e32ce3ef8b1498e319748164c2d8fbe1fd451d8f7f164d306e366915a97ff2bec3ef8af697772ffc6e38bbb16f5306657587df15cd2ffe5418a9d17770efc98d4bab889e114400c4b7ba30a2a4a5b3ca610fbe2972508c79f0bb6218a474c4f10c55239637b86f90aee284244bcf2f20551ea660d881b21e90b067e582c08e733fc481246679c420e62280c7a3008d136e20d8e0f10f9099e0db81ee84372a1c5648a9f1afa225a01bc03715722b244c98a1b13b62b2c5438ac10f22086c56182670dd22f8c9ec8ac509b6060c20e8b3b10fe1a2c34a8abd0a52446427a8e772696201c3e792110562458436a8c2c89b72b2401b8ab915821e4410d8ac30e422b2c15a8a87208a423413389931436276c45a8f7f036e0aec54f84db099213342698abb0c9634143178a5106d203bc32481370276036c280889f0b4308ac3a344db95922a1c56589db1436264c10d8ac31582411401b8ab90f221c8415a8f7f0576423445a88f71f9630442d084db06aa0d5c12a889f046212dc7c745a195922a1c56589db1436264c10d8ac31582411401b8ab90f221c8415a8f7f05762a7c846903904ce1ba40358941225222d445783a3077e0f041b4804f0cb24bc428b863d1575136e560821b15861c845648acb10ea00dc55c87911822090c54389db1436264c82282b51efe0aec54f8be304ce1ba49ec8ac5035e46e4846903900d6250489488b9121222d447b88cd1f96168406180df0c92143c28b84b7009a227c198910500e22ecc3eb84db12f21f3a2d0c375004e08c412a44db95722b241b780c301be048464a805914da0d2465942bb87560d4486042b590362eea133cac104361684561421b84ce2b045658037157221ec43f8d6b09b64c443eb8401158a20843e787cd085629b493f82b5153e086c39c87730b5e12c433384f30742) (ReplayFast.packedGroup 6 0x11344b88019085e22242a980331d1a1d3441a8a3b0b2e03fa2a9c0331d1a39443eb8d8d0d9238145ff9401025213c42a94597a11e0d445bd41c7885e39443d08dc7177602240198e8d0e9a20d426781c713f628ec2cb8e950492463a2cbc1af08b5071e74684cf097e0d64217845b035e1ecc5f8908f081e3732047cbf1111212fc72888350d8237ec02e8fab038e03fa044c2f31ca21e7c60c87a11b8e1dd422e80331d1a12fc3eb808917fe18dc35887052802165c09486c1011e1c3e0318dfa8b2f028405292d10bc6165c6af8bbf0ace18b438786808e0b18dc1798e510f4200cc25f87d70d8e1adc3648dfb02521a542cb887f081e00da31bce510f421dd4179879f1832371c22e80331d1a12fc3eb88891a66111401b85970252190c6c7808f1bf5165e1a0888d25a2178c17e919304020f5c6c044cf958a071e3ef8ac081ff27ec8c7408f8c86021404586bf0b2e2214a0a88170fea2c7a044ce510f422eec179879f1832371c0198e8d097e1f5c0478d8d25a2178c0318dfb0d96394444683411a6622145d3881716ce2b1410082fc80c737fc5bd40339ca21f5c01980ff038e2ffc031827f17764c6c31e808f011206bc3668889183606fc2f7861f280213242a987b9003102260448e51006603fc0e3806304fe2eec6e3845d17fe0dec25f863d0f3a023c5bd937f202e1c142678dfb083a18dc43f86b11f8a247c44444cf899e1b2c5f88ff700b6111c46a891c8e0b1e7431e84bf009a18ec6fd84cf1762145a31dc41d01ba21fc0c88c508113394401980ff038e018c13f8bbb1b8e2ffc98d863d0112023c01c86b116f618de728888d083a21fc3458191032a3d346288b6681130244044808308ba2ffc1bd84bf1ca21e74047888d16f600e435886c328023cbc01682d9046231ec58f90c3110e10bc75f82f906062b04140804d16ce3bfc100870680c7071c5ff8033264e077c6e38bbb2636018c5bd44bf8fe61f9458f40639302023c374879d0c7a31ac807857d0c6e10e431d806321ce165c4398c6f19464532031cc6b0afa1e748079017082a394441a88bd1bf6249449e80631b920644894823108da09e425f463b8afa17bc34a8bb71bf518de635857d27324cac5f88887103237ea2ddc5b50b5e1a02291c6371bed077e07f91fe838f077c27785230b76045c1d082651b8e1d946ca81c7099203fc01981170742090c1cd83a31ca21f5c98d863b16ce360c5bd9327082a016c6d694048c771e74324804d050244f428b45bb838e148c0ef84f1099200cc7288e1500320e841cc82f301de3d5c08783a30eea1e845b3931b1b8e192402690a10a2e04ec7cb8577176216ea0e3c52303be13c426480331ca2071c70a801907420e6417980ef1eae043c1d187750f422d9c98d8dc70c920134850851717e2222409d8577240a16ee0c68dfa838f077c27784f111121ac40e392a128021adc3828128838f4c6c2918117074209946e3803307360e8c44486b117e2090c0d781c71b062d9c5bd8d411ec22f3411c41c7a64e2f949cc88790afa071a291c1df09e2394421791c7264e16ec00c84550c761e846e38bbb0a460c845f2887908cd18ee0ef91c709e216ec00c81d701fe00cc27d8e510c760994382889323811c1608b8bcc8c7703fc3b545bb83be471c21780ff05e609b4229876b0a4739443d08bbb264e4e645f28bf110f215f48f38dfa83bf03fc0ef81290a4618cc3dc852d8dae1b6400c452381fe077c0948cc9022e1dcc3dc89e12505077e98d8e5101fe077c173c7a104ca1db20efc0330c86077c99380ff1b8e2eec17386330f721ac48968d8f00723b6c444940108761a3c7918dfa85cf03bc0878eed16cd077e07f8cc90066394417380ef022e043c08a8b67224a09fc3b987b90eea371c5dd8243072a0e5c00c931b009a16543248281027204ec18f81db031a124c245888d080204a443f81df0afa1bbc1c8c0391bf50b9e72887d70c6618bc1738129072210bc5d586db17b650021c8c7d71ca203fc319862f05ce04a431a86b10f7244b4a008523003206bc5bd803323a6360c8eb8dc716ce090c98d8d41110a08c46c78ba7163e00e41c845238fae394407f86330c5e0b9c09487b9225a50043478b7b0c6a1ac4019859523a60e6c1d08dc717760f3c121931b16ce01346a082311b1e2c7c01c920707233b746e642e78db21b5c38292d1003103fe728897101fe2ffc08b82e702521b643198e5112e203fc5ff81171cf90b9e728897101fe2ffc08b88071b76500449a8bd481ff39443068971100e00cc27d85bb0fbe32fc4438999110a04a421794010d62461456280ff25721e8413291e1079a016495340ffa2c2371a019ce51183200cc413894c806730640198e5109c61e7c3b4880720562ffc07f8b67197e04a4728879f0bca19747c840ff9ca2138c3cf876920562ffc40385230242015c91d40339ca230643cf803301fe25c4970801881ff148c07f805716ce39443cf8b7b05ce4c6c7c1902b0a462eec6e383910fbe27c4562439182522ffc32086bb20a90b9e728879f198e0b7622a8dac838f119c1908dfa81ff39440e380ff0f3e331c2918b7b05ba0e6c1d083cf04da006417385e50cba07dc29d814d24c21a2c38b81d101ad0b9e993812918d61a3ca0080e7242e035a16ed02b17fe10bc5d5852d17da04a207fc0ff2206)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x83460c85e50aa60d1c3a8886d100e011c44288870eb233d4a0087050496165c02e86951e06247a2a9ce51011e083460c888d0aa51c163eb81c30d92221ca008807008e218a31dc7e71b7e450c81d8bc48b2f00cc6bc8569272e30bc25f8dfb185a205458f4553a2d24222106c03323122eec6bc85690f524e5c6e3802516ce394444686e908ba30bc25f87d709f6192402687ab0aa60c7c1a38341192a0a04106824d0496165c4318807110a221c6128757038637ec02e93f5118e247c1af93de8b2f0b642de85e30bba3c7c03f80190e82060c0d791ca8aa700945b38649006635e42b487a91ca2223425f87d710ca448440382f3110a221c0e18dfb0c762dea047ce51111a15a43eb8349011e07e42a986372672165a31bc5e52101165e2178e51069222342b480331af230bc3eb9397110e22248a18807246628ec86f83f1008e1774a0080190d92112c2ab87388aa7023c0ff81f91ca20d24012888d0dd215a40198d79185e12fc2a985e30bca177403f8c1900b200641648b7b22660bcc9cb87a90b2e28ec58f8637080210742468c2d079a0aec7464637806635e42b487a9272e30bc7288705008e5004812863713211c161a487d706160a6414e8225079a265474646378ad230bc812844508823a342678627879a3b822cbc7df1b7e204c8a18bc5146630940e1903b118e160e34a8e0a8ad300cc87a45539ca20d244468033097e1f5c1f8886d100e011c44294010d8e2664364888717fe455c38a868b10fe100424683cd1d1a2dec221841d1bf5023e7288349111a023c248849308020e8c1e68b7b1d1a0ae4866871a857310041a886e9185e12fc72885e32326133c21e919910fe26541b987b305b2065415c408f885e39441a4802516ce22340198d79185e1f5c4438bf1100e48cc86f83f10fbe011c2ee8a3b164e50045d58e8d206a2dea012ce51111a08040128c4301123d341a3868b011e337c44c408f806639443eb87ab10fe2194890840106361242012c7d71ca200cc44682010d6219640128885100e023c38f851d8ea245a2047c659111a178c2f285dd0f56394c4328347068201fc00c81d518990096728888d04021ac461e8024811345a47a640638bde21d2019d31b00c64c9c0198e8d076248549cc8063006648549938e8d184e2fc41d884bf011237ec0e08c8d16f502260318033242a221c9938e8d060a3a045bd406380c604a40478807011200cc74681af097e221444386bf0886071e6fd8e0d16f5018e047808900c600cc74681f91ca2223440387d716ca221426786b101fe1c6c0c0d00510d903fe0fc888d10aa178c4e4408f811206bc03180331d1a1d3472888350fae023c094888d21be218c4328bbb0c4e178c1a387df00fe27ec51d8597231e10bc21e84cf23262e0a047c6e9011200cc72887d70a3a5004047868b0302133c07f8bff0dba33440e3842b0dd50606050845d02f61a145bd912d03022ffa047c51d28021ba4044855310fe023c200844d1c11154e04480a300c600cc7468e510fae2eec1da834916ce219c1428fa50bce1624375451d8a3a00cc74686b70d1e363c79183908113018c22e80331ca21f5c7dd808917fe06045bd40898112006472880631889022672889710fae018c7dd81290a3a0224a00834110ce16f44be451d9ca218e43218bff1e863062044c7d71ca2018c7dd80330112133c07f8bff038e3944281c9710ed213c4744408f80663a342678359087a04a43a6808e838f00cc74684cf06b210f4094874d1776023e847808e81ff04a46188e8c81131f5c72880631f7625c40198e8d0112112c00c8595188a2ffc07f8c190bb645b450840898fae39440318fbb12e211740198b7b03022ffc04483f9232649b42f08fa50b121a1a0c0ce8d075604a425f8d390c7232fc5fd8d8d1b1e00e40218eab1bf622cc2d18b1f1b221fd47b740ff9a7204a42818699072102264b8912502fa3114631406380663a3425f8e510f422eec04485970b06154c0318a3b0b061ac40198e8d1ca21e845dd85690b2e071c3a68835035e03fc21e9355099d018e2c186b100663a3472887a1177615a42cb81c7097e1f7c31b81af00c637ec35f86cb102e04a45ff851d111a07e40c08707091e04341eb46378b0600cc7468e510f422eec0448597097e154e4b880190b2a154c387458380663a3472887a11776165c25f8885111211142c187e70fbe205c03191ca8b0700cc7468e510f422eec0448889088a22142cb874d106a27ec51d85830032165415345838ad200cc7468e510f4234cc26781c702f62fcc73545698b0602242b48019035e500472887a11b8e2eec3cf8c1900663a343a684bf106a00e444286371bf602140458ba7102e26cc58f87f5116a2dec735835105c221e47778fae8c6f017434a887f031219d433984a70b3e1ec42a689fb1e81160e0448569003206bca008e510f422eec0198e8d097e1b1c2cb870e8ad350042b481290d6e15a40948e510f3e3064321859500663a346c78391897e38141c845699ca21654a0080331d1a12fc4468569007222242228dfb0d2a21fc0c486750ce614fc2f78fb317fd15a672885dd0146500401986b10d862ffc6af8fb30ad2160c3258714838f394404481c700663a3422680190b2a18dc4b8842f1112154c25f88871032018c6e646379ca21e845dd8089038e) (ReplayFast.packedGroup 6 0x371c2d58e3d0b2d031e0478c191ca20b0409485e5004a4c9c2b480331af21f5c0638dc7177646240ce87a90b2e10ec0db888708d6201c89d419d8066031c8c48bbb011e306472882c10252179401293270ad235e43eb841910fe1a2c34a81910cae5004236831f10ce201c44287570d62132434092e70a65031e0ce80c6858315a40129327229e12fc05c8d17274237ea063c569004a4c9c8a780331af230bc25f82c10ef22c7c51992330fce450c6df8d3d0876031c63d8dfb207623ec2ce8b8d0ebd031e0478c191ca2009499384bf185e15a41608779163e1f9c4f98a33229e36fc9d181290bca1ac420c887f0d161a5432b871728022f1c0639288858309d45bd8025264e00cc6bc85690f524e5c8a78c2f097e394441a841518d639644c2843b1bf622f4032906e83cb4dd40ab41e389c23e2a0e3c6d723d504d636c8d48818f023c60c8e510bca2c7c02a853d0982131409a83d1018e03ac073807f04ba0d146d84135804a2dec51989f3264e30bc8758e8c818f39440478c191c4a01542f280250ad200cc70e81fd228601fc90a9337270216dc419408fa63600949938c2f011e0204043843b130a2dea047c569004a4c9c98d914f09f600cc8998d79056a4e5c047860d097e37ec02e841910fe1a5434c94010252231c368864b1d0e3b9c0e381e316cd023e04784fb00664c6c8998025264e15a46bc8c2f097e2ffc31e84d3221621d47a78e2324ce4cfc91f8bc5130234d46fc8b57018e246444d854f096e12aa047c0331af215a498d84fb2266009499382c1272e30bc25f82b50616453c09a887f05b610646fd8081087618ec444808f0d624e8c5b38ffb025104d698d84fb006644cc16081e5058604d434c87df0fea193c0478b6685874c6c2b484fb006644cc6bc8025264e0b0415a82c3280221e48a7830b272e1834094911116ce0f1c0f18e59118e0e4621d91e6858313ec019931b2266009499385691af230bc728883517fe18f426985f10be6388c9cb8c250eb60c1491982b513021fd462c8ce51efe23049b38419115e21fc02783c7058107960f2830b804a4c9c98d84fb006644cc74683b110e615a46bc84bf242a0ad464490c1211e4e6487e91da83cb079443c860d038e0c2c2678025264e4c6c27d8033226639646bc8569272e30bc15a919b10c210cc82391e71f450c2e27d8033263644cc01281c703ca1a2c2b48d791ca21f5c15a82c32802011c8af86b10da245940f188930616114c5b3810f07410b0e0129327097e1a543318039111210ec6fd41e3a6361924012932710f213ec01991331cb235e42b49397185e394441a82b5110a204c91988890fea10ec04782c103c6065462541e5804a4c9c43f841516f5071e98d819d804a3264993408f8ad213ec019931b226635e40129327078e0ad49cb8649185e12fc728883514762c7c5b88f7f1f96241421d81dd111225b42354025a636067404785a50ad200940948033097e071c919408f833a00cc6bc8569011e4ce40128129183212fc3ab84d1026a071e7e586c1038d06762b4808f267230640198d79056a15a40479339004a04a460c86431b1e04d40198d79272e30bc616819d16ce15a40478025025230644448e05085e06fc7468d93079e3b445ff419d806635e42b4808f267200940948c190c864e5c6178e510fae06743ef83e103ca22146c78889100e30b41c8842f22b606dc8838e8d0dfa39a42de804724da218c43383f7068e0d0424289f5058507962b4808f267200940948c190c8606747e587df07c228ec0198d79272e11746178e510fae1adc3609401185a011c34c81e51f5621fc37f81930b7a0ed440388670692371c5dd8c4a876b4e5c3ab88870a0a247c1da813c87c315a40198d79056906762b4808f267200940948c19026b2c7c3f38a330ad200cc6bc8c2f097e0ad49198c85178a36fc8a18dbb0606133481d8c671f560672047c025025215a40198d7909f6023c09a8779163e27cc5199233017236fc8a186b70d820f845b38e4b0c6e0c0c17f875f1e4a1f1231bc4bf1ca220d46fd88bd0d32421a1f0c025025215a409a8779163e36fc36080b9006646243ba808f17fe12fc72881b316f64aa49348e8d1c1a423c6e642b981ce055a106c4e109823b3a0d9c65500aa4e0467881f51dce3a4400c413589f60094094845d0ad200cc6bc8c2f097e4e5c05c8135163e28cc3f38dbf190a450c5e286c1060640ec4548fab12664a7448f4135804a04a42b480b909f630bc25f8e51106a1f7c3fa8a3b036604d40db8f7f0d32063c43f41b3804a04a42b480b9011e2ffc0198c2f0c8e2d9c5bd8e0d185a380c70284cf222a3a3209acfcb017204d43608f7f117a1a6449e93a6826b363c09a408f89f600940948569006635e461784bf1ca220d431c8d39011e363c26b8039197e3aac6fd9233036e1fd409acd2b0df9023e0128d390ad21de46df8b1e803b1acc347887f05b618e42f7861b1eb2007409a88750ce606cc0638c7b07c247c2012c7d71ca2223410685e50aa6009402b808f0d62221440383f10ea20d048b486570e3e4b940ff801900fe16d472b420d9ca230641068349011e1ac460c8889085e2214403820d1ca222343eb83f10e1612442498b7b07460f3415c8e8c8aa722341a48636811f3944446845d0ad200cc6bc87d7011e371c8c493970f52)) (q (ReplayFast.packedGroup 6 0x21fc0ca909b0afa00ac6b7820b10ea228c1e080db14062c8c83c867c91470d4c43a909b011e1ebc205837710fe06542be891d005635bc478820b13662c8c4f98f33077e4aa4167810713820fac58e80bf0e5a1cac45149b3881621fc0ca909b0afa00ac1058353208a26ca48ec35308160ddc0158d6f11e2082c59a909b10fe0f042be8195011e24743d789b2938748b42a048f18416102c1a9909b10fe37d41f4857d0fd227d434a88f11ade0ddc01588a71172233c48083e107822c8a478c9f5081620d46fa83e910fe426c2be820b0d2a00b445c8901138619ac478835310ea34ec10949f5881621fc84d857d07d2082c81089f5005a27ec13a83bf04723f14506c6e91f1127ee81089f521361fa4205887f07d237d44fd818b1d8e270c10790f711fd27ee016909b0fd2102c43f857d07d237d41058353114e22e443088df11e2240443a8237138603341078e8493eb102c43f909b0afa0fa46fa820b06a635bc1bb83c1005606544d9c8a71172233c48083e092b3102c43f8695213615f4105835312b226ca4f0d01f26d5270e205835307ce3b1c17f901e9367218443a49358416102c84d887f0d2a24d49e0497ba1361ebc04749358afa082c2058353126a256443a49358e621f9c49a496d891a482c9d242a58e422bda0b0c65914b9057e4dd8a0304164dac61082a502be058249acee50f6e24d24acc66b1dde083c763493582c60faa48ed0450fe22c82430c2d9237e084a42acc6b086630840c58b610afa0d4c0c288750dd219ac34d451b846e084c3f489ff26862bf2105ca43015e02b4205820b143e0eec236420b80c20174041808500be02048e5835321361fa451f840b10fe1a2c01287d7139a283c1058a2f0d1e28ac88c851b05be46e492387cf05420c441f28c5f087a285a28dca2f015a02c420586eb0ab6146c51386bb0c721bf228dc0a107b644b4600868500f205747838d990b76285a105c68b13860214041808100c225ec02e805f07b61ba42a9888d14461e4442a8807237220840fc8cb70e4221d44308a2b0d3614a436a851b12962f1c5139217041632b2430cc250cd6289c6cc864b026a285a42ac08501060204030805d00be437c3e787670f420a845158cb707d61c843358874902b1e8486f42138e76084a3e9d0bf18d5127e24e849e8f8b0f444ce42fd85fa00623cdcd6700311d9e3d080468ecb386c0ec41a78356069c506856301ad1c3e08783a104da1c3c00c475fa6324c3c1cd47398d4205ec9bd470f8ca604d2385c18f032604f22d9c0230b650bae17581a700fd05ce0b9935c8b770f34620839b225a2eac2dd8632856320943e782b124211c1e81c8b0e8e0b0c543e746c583f227222d9c7cf0fa616cc2b240f787ee1154229801881e703dc0798b5883bb10ec0ee91dc8d6b1e6c19487f11971198e585880b161118de568868f15bd146e368864b0d421c5c31b86d1178e1a843258e772586457c08c8f070a3618ee075860a8c6f1b445e386a10c9604d4315915f249a188e28d860a8b8f029499245bf901632d22cbc41b1f6e41322a0c3cf0a822bf42b4cd051dd216d45d58ed08a8315042b48b1725f635c22b4c54115da2cd431e8a3f13fe0f3c37486590ad203bc5a9804b0b2e221401c88891f7210bc0df839f26ce09949124597966a4d045ee8b288ad32bb459a863d1b262ca46eb826525ed15065768b350c7a0f3c1bd8a7f1ca62d7c58b82010cb205640ad9301153203bc06c8449234e0efc30d840110e60dca268c65909522bf2267cbab003227b4130817e897f1e8c63244a9821e04d47748c410dae0062242c5ab117a430c80644359d423aca1f0c0df001637621dac7a318150ebe2698acc862b0c548248866875b42846158d40871f1a3c9a242a78d6a1a342df86f6812b025454a8a9b150a2a241d68a69151214643c38a85049a293494c8871184e1d6c1c786b1099203bc07c86331519025654d8a4d150a2a241d68a691426262c4e98095153a03d45468519231a466c6138a150b562fc49cc91470d622a445e680ef07160e3c439835d049222dc5ab88df16e2226c0b286930a8219da07ac6c3124502565428a89075a29a45478095150a293407c8a9b0c820c2c4038a890a32284c4c589d3075e46341c7887110e60d741218305176e363430e8b57117a132444d876d09323e343ba8a8b270e2a64549832d0e86429c6524095953629a45428a89075a2a3c18588070a32293450989d3151a379c15380f515220e1c8ce8a991e86025454540f58da22fdc07781190716004c6be4095809a07a47f5813b027a11a4690832101e203d40c988b701290a9e5348a9b1512379c5468a85075a0c2c40385190e9a293450989d30c6a0ed43d783e1151601343ce90ff086a12140f48feb0276348419080f5054d1216546864b152110d65448a8f1426262c4e9832d233a203c4088ed5214e10d446388bd080231ec311884e87c33d0c3288a99233a2a421dac635151a201c54d874d150a0eb45348a131316274c54b8f451032205c7a18a8b009a1e7444490ff240a430c45488c7126607a426e813d08d2171c983430b8a32221a161cb3709522cca160c6951169067618d929e82531fa48a440c79c0a22ca047c025263500ce2f786c501ee186a012c025264e023c60c8569006635e472880c70eea011c3d287a92802) (ReplayFast.packedGroup 6 0x82c1a988a710c2237c43a82cf088210cc4ef82c10012002c9dc42cf881621fc093936b1842083c335800882bf022c84d840b10fe15f409382d9005a23c4105835315ba10cc9b58c21041e062c45c88a712be25440af88750cd6002413a885482cf38543b5415f85b21cec3db87f6811723c40038a030116049c016820b0816426c43f82d90afa057c0b3936b041e0b3c13a82311e66049c016909b081621fc2be82d9041624d45068238859f426c205887f0afa049c16c802d041622d4501835310c22564004887482cf049c016909b081621fc2be82d90416022c003815f114e243c467812108ba0d4c21e805b10c20f2c1b988d710e9057e4788b3508160d4c1ed81830d32062c7e28b1907ce0e8c4468201085e422a003c08b08ba049c2058353213621fc0af80070d32062c7e2816307ce3b1c1d18107085e083c1a48377059e27bc7688af505be2c42003d09b081621fc2be812705b200b41058353114e22d445c88df11de24041f0818504ea218443a800705820024005820f07ca0fac22081668013049c84d82d9081621fc2be820b005a22e448088b511de229c46f8353046e329c67680cd02ce02340dd89e0800f001c043800913de08dc5de8ca7278d0f863748163087d057e04588f113fe34ec160815f11e22c5c4ff83db2602426c205887f0afa049c16c802d04160d4c7c4819503162f0476384d1041e2c8416fc2d9005a329c39d8ced10ea24042f985f11149057e4788d3b13fe0b0458583db2602426c205887f0afa1a2c09382d901160484016820b06a6383445388b5117231ec46788ef12022c841158ca70a360f845e0810f0b75022e093802d11e2082c205835301162cd44ff8a631a76426c43f82c1078238047c282d90afa229c45a82df1f11022e205808b02be061413a85290cfa2ef44f782c08cfb102c43f818504ea426c2be812705b200b4105835314b22c0c1e08e011f0a229c45a82df85be237c4778ca7046e380c9dc45298116426c04787af0cc2057c0c28275081621fc2be812705b200b410583530a5226241b98fc5114e22e443088cf120221d41f080c305bd14a6045909b0fae102c43f868b011e14a43d7815f030a1d9c33083490afa049c16c802d044a082c1a983cd052e097405d82df1396296c52e8e0d04561cec45a889f10ea17c452b81150b750b7e84d840b10fe15f409382d9005a23c410583530782380445388b91f123ccc46f8901045633b4701816682bf022c84d840b10fe15f4345812705b21f5c016822504160d4c7498b190cc226cc70688b91202057c5408861069221d433e8ab3079a0a5c12e8b23263608ac653852919da02ec16f467d824e00b484d840b10fe15f416c820b114e237c1ed8d99019a059c6d38d3282bf09d411c408b8cfa27d433e8a650116057c1ed8a8111462acc1d48880914722341e688a2910319f4532840b06a63e147008a030116057c3748127005a082c5598d99087a4dac10782cb123a22044bd88b51f1223bc44f866b046e1c9443a497b88160d4c105812702be022c33e8a651c023e145598d99087a4dac10782cb123a22040ae8693161a25ec46e90d502cd25ee501802d11de227c11b872510ea2f1c2f886d115fd247654083491406223411287d721be154c02c82991aea06bc48e87f31645247601688a7116a218446f889f10ea17d40b3467d8116057c374840b07b621fc0b1867d0f673f1421f467d911a0e8c4c488a3020d10fe1a9820b024e00b4205887f213615f4430887505b222e448086e91f120b04335800912f633b20b1c12721360b64205887f0afa00b4478820b139a016c1df8c211f8a3ccc48e867c81171ba4093802d11e2082c205835302c6426c43f857d05b2022c4e6805b077e3f143d98f328117022c4e58a4b05821d9c52c42c1824e426c16c840b10fe15f4016820b12b20b02045c12721360b64205887f0afa00b410583530782380421f8f89116a022c4ac41638eea049c016820b08160d4c50189b3161a27d454087a50f422c8c5778b2b046608ac771872110ea32c4777816311fe22d46768695195527d66bd812693671d9c4d9415f911a17744fa86e91476280c2ca80a3024e00b4478820b0816426c43f87d70afa0b644fd8b0d0d2a3afc0af8b311e6646e4118886906922a0251dc595024e00b4478820b0816426c43f857d05b227ec21f89cb14b224d434a8f33116a08c44ac443f824e426c16c840b10fe15f43ba802d04160d4c1e08e011f123e84220805b1d7e10fc4309397139e1e8465b49fb8fae011c713808e93eb1774446909b0fae218c411808e936735ec540496d82a2055432e8e529097080442582ae923b19ac7c448a386922eac249896d03f2154c00c80592365212e2ee8e2d10d638bc72d884a8cfb426c1a9887500b61edc9b54377877e041c1d58aa915422d744c442cf911a30a2099c11501ad049e1a9840b06ee21fc0ca909b0afa1f5c48e802b1ade082c047867d01860b3c06f83c1075204cc1dc8127077a280c5918ab315ba2a0482289c116560b7c1f38ec71d7e0a8445186611d262924325813523721f3a451c0b91f110b7e45388df0d1605743358f8902ce2c3437481af0a521a1475185fd0dca0b7c08a8c40859f102c43f909b0afa082c1a988c9119e236445382cf1f7e0fac220866b02cd19f61a9840b06ee))) (q (q (ReplayFast.packedGroup 6 0x272438040af80be01840408083010a01748e580af016213421efcd6310f90ce62ee8e2f0e29061613d8a0f015e0214041808100c20174058805f030a0ce43ba87a110a90ce651981850ed6291c1ef8a230f2209ec50784cf0672282c1e98185010a020c040806100ba017c403866b0ee2476c51f8fe9044a027219cc3df1446192426781850ece289c28d8a2f000e285c1f380ab015a02c4325813d02760364077862f17a218b426484f10db210f42888019143612d419c860a830b1ecc45183df144606143248a0b0c6a0204041805f010a01740308cb70a3619f451747018bba006233ec27b141e0f4c100867d147e0d2415787b723261c0452347b78d563d923d9c3df144606143248a0b0102020c02f808500ba018465b87850a3628bc0038a17015e02c43b787b3147d1dbe217827b141e2d7421b8a1e830b0204041805f010a01740308cb70ede28fc1ef8a230f0a02c405583e70a2e13243b38a270a3628bc0038a1704f6283c05691cb030a1ac4325862f01de309c444813b143e10bc5ae8a0a8edf0f7c3db8a228ecf0f7c511863d0c1a09ec50780ab010a020c040806100ba02c402f91cb0f22271428b84c90ede1e8451f89a10ee1146e0d983df1446190c75586b11466061651383df14460f9c05580ad01621e4428b84c90c56193c0c2863287bf146c51783df146e09ec5078ba9144e06ce31c81b28a37146c51f8767100e28cc3b8c78b20291d9e13d8a0f07be28dc3d1876a8a3709ec50783df146e1e8c28d89710ed5146e28d888d099d146e13d8a0f07be28dc2f283e7015602b43b388070416287c43081f914161dc4442851b02761ac451380ef17e91dc631a86410e3a1b64513476784f6283c1ef8a370bca46043d1902f000e285c7b3886b10c646bc50f82e9144e10dc62e87710f8a282c31a81f70e3d0f7e26780af01621d9c523827b141e2184505874d07ce02ac05688ef01de04ec31a8881145e22347b385530bca201c3eb887b07be2212477c27b141e218450580ad016223bc51788810dfa146c3588bb5144d23be505827b141e1e947b385e5100e243c31a864111de289a487ca0b0a36289c32888ef9892078c44286b1269921861a488609147228c50f47a780aa0f4c10089c719c607540e9808906861e9a451c3e72785220613d8a0f0692190c3238a23141621861e98db08cfb02bc058867c8f8b09ec50787a307ce02bc056851b08d6282c1428a1e8f6f02bc05887850f6720344234767947e19f6406877f108d19be04d807e8a37001c50b83e7015602b428d45bb87321f141d04007800e133e50f820b94260f9c33e8a4683671aec755418581de4e42003c05f00c20204041808500ba472c0d98a2f1426001c2248a1b0012291a003c05f00c20204041808500ba472c13d8a0f079a284c52384cf000e223451f400780be01840408083010a01748e5827b141e133c0038a3f14360d2424684930802464c0fc887d0bc61f5c0c280248367291c13d8a0f079a284c1f380ab015a133c51f81b31416191c1058a1b1d6e04ea1f3c7b70f6628fc1f38a2f074609ec5078a1307820eac5058a170cde1d9c31a86390c86289c511810f18a62d3c02a84e10571133e3c585ba8367133c0d947b394260eac50b83c114160f9c51784cf07ce28bc50983c114160eac50b81b39d5609ec507864303661e9451141b384f6283c31c8643144e06cc51144cf8d621aec7c043e790c20f9c3d98a0a87cf133c1f38a3f0cde1d9e80a880704f6283c05580b1101a28dc1328773181613243d18517144519be3c58a3287cf0e8c50983bb143e09ec507808501060204030805d00be0d244468b5d055e10bc2248bab0802286c42583530f421d9c8e58cb714561c8475483e70cde2222267c4cf0f6f287c1dd8a12899f18d413d8a0f099e289c3db8a230c92282c25488608f6f1edc430ca170756284a3dbc4cf144e09ec50787b3141601547d347b38782284a267c8770c6a0e8c13d8a0f0c1a190431e8a0b1446015410089c71426056c1d580eb142e042c3d987b710c245a426785d927c5218610080af010a020c040806100ba02c402f808b10ab28fc26891ca8f6f1ecc068825d0f6e01fc6e185df136214f43d18e728f6f0d0c95947b3898a130403f80d10e230d0c12e92b284f7290c13d83bf142509ee040808300be021402e806104f632dc521878704ea4dfa380ca130012286a33ec4151cb109ee02f808500c2020c02e808104f6476c5098a43148e48a4519466b815e02c44038821108e28fa2ddc0af01623d2a28dc0f9027509ee52380af010a020c040806100ba02c402f827b147e472c3f4878f109109ee02f80610102020c042805d2396284c28d8243046202bc055827b077e290a28dc51b205d14a6121902e8a37284c5218775272513467a58a46895f045c8e2443f89de1dcc31587010c5d0fae3b991c507390f86808832e85bf49cc9b742cfa6ea035a160cfe5048e30442d184d8831707e43888185a3720fc20b1c1630d2a1a4c45c416390fe21ec20c87f31171057e2d384ae824f12d4305408b8cae40b2004c00902be102c045887f21223a740c281630f6500260af840b011621fc84d812706a60f6c13a800903163f141f38ec707460f0459f83bb085e083c52989df1da22b3c16f92c08013022c84d840b10fe15f409382d9005a) (ReplayFast.packedGroup 6 0x1c07e42b38076001c15949fb800e329225cc007007612e2170c00705c127de01d80071f6927d6003803b24b527ce01d800727e9252601d8007129127be01d80071a6d00d6003803b00692616003803b130927ae003803b1b41279e003803b27b11f2e00387ca92cf00ec0038966890f001c24349e3800e41ca4f0c03b000e3d4a4efc0072751276e01d8cac93af00ec85b49d3800e37924e7c0071df52736003803b21d5272e01d80071cfd0a46003803b0521271600390ac81a7001c06949b38076410a4a3c03b128d231e003803b118d2686003803b27452676003803b26cd2636003803b231d2626003803b1f8125ee01d907892e700ec00390c292b300ec0038f10926b001c01d8fc2923b001c8c3490f8076001c7d748ef800e00ec8ba48c18076001c74f48bd80763bba45cc0071a1522de003803b20e1170601d85c085eb00ec17a48b580762632459c03b20cd22a60038c66914f001c67548a5800e40ea451c00700763b0a44fc03b1e79226e01d80071f792246003803b1d7d22060038f8890ab00ec0038f6e8f8b00ec66145c5807617123ddc03b1f511ece01d80071d4d1e26003803b1f8d1dc601d80071f291dbe01d88a4802300ec00847678076226a151c00700760a8a3b2c03b113d1d5601d8b6e8dcf00ec0038b568cfb00ec00388c08cd7001c01d88bc8c4700ec00388a88b4b00ec00388b6812700ec00380928a67001c453451b800e22e2035c00700d5145600388b48a23001c5b844d1800e31ea267c00719c91206003803b11650f960038b84869b4ddc56942d18f12309213dc5b90dcd073e98a8ef114f106e63d2853283671e8c8ae415583ea04340aa4139800e00ec1ac8b651a6610f46b0908f2182169475380930192031448088751b320fb416687ba815f0c241a640ab807600e46c78a34810f29cc3cc8afc80870f941f681890371010688d837f21a100fe1008c70807700fc1d1803b0272277c50180ab13ee274c1df83ab139e275c3d18265239900fe01f81cf139d00fe01f89d2807b1d5438e403b93a6281c09c89df015627dc01e89cf090200ec4ff813913be00f44e780ab13ee280c1d591cf13ad00f650183bf13c61e7480b403b93c6274c02089cf007600f44e540419406281c09c89df015627dc01f83ab13ae00c447889da807f281c09c89df015612044fb403d9406281c09c89df0f2e0efc00489db008602bc8d2403b800e280c3cb81b3027200fc01d8087007a25cc0208649079242846a082810a2e04ec16885c9031a09ea240c00913b600c402143e78dae3f220efc797197504e64e98a030272275c1d88042827304e40ef89ce839f073c50141df94060f140e7c9f30f26405c4e94139940627cc1f389e30f2202ac4fb813913960f440578bdc8273274c50189f307ce278c3c883bb08ba02ac4fb803b007a01040e7864913de145428b8139027612d42de80d903b612044f3861f1bf21ac44f586a10e36281c4488b611382077a240c64b0c16436450340af940600ec01e8041021e279c31e85150a2e02bc30f8df9096a16f44f786b113d6196435084578e2e04fc30543e7815627dc13287a307ce115c2738481099e272c1e88e210ebd133e4f38a03007a010409083c7039e19044ce89ef0c3e37e43588bc713d512061f389e7015627dc501803b007a010463e8bdd085e0e8c1e889cb039e190486889ef13d6195c350861f027204ec35880d903b6188c38b4457815627dc3d18b4a87cf02ac9fb89f68637360c4b891b084f7229c80041b394061e5c0d9420b8f4613a432a8eb8815f00f402080ae839f00ec01e86471dd506ce27d86431d61061636b8ffa827b16f428b40ab940602ac3bc89f28163001c3478da510fe19c433982db0ae2062479940af8d76187a055c03f008230444f9409ba1d2115c18d8d26810b49645484083857e0adc0bb816d0ab201fa040c0a1014603dc0e7406183ea041471b405f89020a7414f825f22f5014e3f48b048053001c0148fdd00a50176003802900762dca003ca4300be01840408083010a01748e580070f22288c3bc8a37013628bc0d98a2709d21dd4668864d0d623ae49408eaa8137017c03080810106021402e91cb000e1e2c51f8779146e1e44511827b141e291c1058a1f069222347b38553100e25c43eb81f907bd001e0c2824307ce001c50b84d1030a090c1f38007142e133c523818504f6283c121805f00c20204041808500ba472c04d91db190a28dc12f82630416287c0578a3f01623fa46b580ab100e209c4b88885172636b4358853f0cca4ca451540ab80be01840408083010a01748e58d6b0d16329c200827b141e1e840c2825f04c60d240558a2b015a28bc0d98a27224a44b45c040ad911a124443581f90e0102ae02f80610102020c042805d2396329c13d8a0f000e285c1f380ab015a335c5178f670ede288c5058a130c920dbc09e40b1830a090c0038a1707ce02c204dc3e7030a090c0038a1701620f9c0c28243000e285c04d84d1885e133e1c483511425026e02f80610102020c042805d23960614121809b196e482440380071b123b7c139409b815e28fc26781850486001c50b83e7013602c65108a1a813709ec50787a1069228f47858821030a097c1319291232601fc0588a2f0366289c89291bb013611340f981130ec902c644681ff10d6)) (q (ReplayFast.packedGroup 6 0x3a446848680810f305c04383d30349071674c8c26834b004c31c8ad30d162814635846e810f1a2c60b8b4500aa004c31c8635010e069403f846f098a162429e87a51622344c58b41a5838a18d45a28c17010e28140098639068606941528b130c0e14040098639160641ec58b460780aa43140528b6f27690a961a1807d00aa1e8c25f82e51c2e2aa4121860506a20eac0ab80ef071906960e28c17168a015431a87a5034a2d7c14241a5802618e40e28b45182e1e945888055034a0894430824316261c843bc8db3054917ae0778096854b2c4c58888d11d9d071631a8b45182e021c02a860720e906963d28345053d021e07581a51c39004e60b8b450c6a021c5028b0102422a9457a83510756004c5398af70fa60a941188995032603649148525082a07142f58afa854b2bdc57c82a5049a1d6a2f5cafd0f26267c3cf902f048609f47978e5d06660e0e28d8908838b1e4c3f48f19096a42fc6894013954a0d441d58af700aa004c58081c501b203ac2f587a31d9e14f427185bd01ce097c1c1876b00fe201c2f08afd0f1637ba2f5cb0118de2b3c1ba822521c61e949df41c5960207148718af71602071457c87a51d9e13246c2824316e50716305805515ea1e8c767853d169a138c2c485eb050a0714567876b100e1bbc442401395ea2bdc25a8b6715fa327c57d8b0111e21fa400d8abb1a2a2bcc57c801303652d9e25a8af716ce2be45bd917e8eb70eac3bc83510eb648241c480971c0e168c0df8fd31703235433e4b7b8fae2a9457b8af91602023c5b982430446356c9044b739602267c430803b159d2d9e3d2805515ea2a945af8285159e2c0421b86ef11110716131825f0f4601545af8019020a054c0e280d696bf139c2ed853a93e3145445e8874929b090c05b47d39aa229ca103c1c5039a0562043cc17168a18d41038a05010e29cc1df8af716021e4c1188009157649c457d86f3159e0f3c6c18449232246e49a38d890032253413846f3882a0de482680d90e8e12d43e94087940a2bf40438acf15ee2d8c5804087940a2bdc60b83cf15ea2bf4103808714e60efc5af86f315fa2c044f887e9157621f4424888f089236da5afcd131601081e5a282070f461e94871471187a2055c83a871126e9081e1038c17168a18d45af8142840f081c60b8b450c6a03ac5ac81fb140a2b3c580940918d5050e02a83d116de0064130829d067a0c340a1907496bf305c5a2805507a218d45a1810b18fa47840ab8af90486097457b80e7098244bc29c4207982e2d1402a83d10c6a2d7c2808b6716de081c00c8b7182162d425b7c05507a22dbc03f8b4d09820b9412e82b9a6ea0ae2172c29b05ca0a725b7c4c50baa14f25b3c261053a0c341cc4207968a140431a8c1716be01541e88b67003246541034b67982e267c00981f515762b3c2198a05130a2c020e5ce9103361b940e5815896bf1aa40758b59033207c43428ea30dc91bbe35d899f07761afc3608415208e10e437786e696b30f4470e46ef877631ac34b86990dde2d642884b5b8d6e1ac474b8a591dd22a9a5acc4171ad221f2362c3f10bba178c36280188b6701f41a382b70b6649aa5abc17110f52d2e34c8a1a9493203c3734a47a0722c12521c67d11ee095251fc1f7020a054a51dcf4319a22ebc3cf8827282528de49386e6946b1374517c9310cf9225605180a109ea008c13943c38786299a417c06b125520260eb8fde8e7310a426846eb92321b9a0d4c62d0352398a33dc25f1d5d0e561ca80d68cbf233428a460181d606b22fdc1e113950bde580864b163500163bf8005101a45144424005999e1dfc17b8bc30386188c49d86e7101a2024911887d10f6065c166856f0cca1444002854a85ef203442182f71909149e545909b15711496116841b13290ffe52e864115ed08862bc8170843f0b5c0b8c197110105465988a9707562aba009c081004605ec050817102a21134009821f22a5054639c81710102008c0bd815103ae11543428bc91ed21a2c2fd862b280e069e047887a82a305ec050905707f2454c0d3842c810305ec0a882210d0a4d7482b82b7085e11340408e5b179508860a881d703aa087e33d8a2f0dd5054605192a103ae19ec375817b07fe36b410f822123fa386c39c80a30ace38e42bf858508021ac40a8847d08f22214403886924ca4f220a8c0a30ace38e436e857f0b0a01ec3588151112a182c32f8525008e2d6c93692b08a4b30e4292877282a3028c2b38e390afe16140ea81cb0dba0284300860b02a2196c7298a350a4e02744174a358dba28da300c0a30ace38e42bf858503aa072c36e86b10c02056451a8a37808e2d6c9368cf7255a438a51acc390a4f1dcc3b5852709e5027e04f8b3094672ce46538b22945f05ec1fc90570ab64cc40d3807e94571f9c3f284d0916719e433a88bd0d2214521d3ce9b15020e9c55943b390e20ecc4f788b31c0e19f21c2c3850c39289e3b2867c9447104c97f42a5854a2be250fc75509a1286e33584d082c7464c2464007800e058a50bc0071e65170e0038ea4807700ec00385c29427001c81b40f38076001c0794a0f8076001c86d48e58076001c47244858076001c24240c78076001c0634a0d8076001c8de4a0b8076001c9c44a07800e00ec9904a03800e00ec89f491f8076001c48f49ff800e00ec7bf40fd8076) (ReplayFast.packedGroup 6 0x2dc40a14bd58cb61e945b34b7183ea2dc20d2caa715a20694583803117a3002455e41a596062c345718aa715a2002455e911315e63a645f680b91b2600e40d242f5961a0eec56883ab154e0e8c1df8a75078229640048abd089236745838b5d16161dfc17a8b050fd22f363a28bcb86d621f25e3c659040201543d180d51b860b9403f44a98cb212a25a3c52d1ff525561a482ae919343bc33e46cf80e20d6c1c4446780e2095a17ac721160907a6201835307b62c341dd845d168e34f475e8bf108d2119c0db8a0305f623242d2895505ea1b3c1b9922703ce07a47bb42f585ea2f1a5e4c90306610bd658683bb157a0d4c201837308ba2d1c366846708d2489c0c682f5017e3e4a5e3cebd15792f068228b0d134641341bc8371194e21fc43e8f3f01b221cc1a8835516121a2c2be8b0b154e220426886e90eaa2f1c3a38bc109322bcc74c8618978f2c343c9877914ea27045834bc18e8e44dc25a90bd15c50e5e1cb8e20977f20844334bbd83aa39025dac05505324e2c12f801901ce28fa5d4cc551e46247a5d3cc55015504ae095899c97231e146874b8d8e46018a024c68f1b4a012400e4b858e42304499f8a4297071a4c66a4b7b896e1d0a3ddcd8f0dee21ec43f87bb0aee24724f2c467036a11b2317c6510c5d251620c930891e31fbc4a2489787923c9a317c4e90f3e331c77e81150c5d1dc64788935151d0ec61d884372062309a265cb130c8e132c3218a5f04122ba2190cb2b04ea46245c18b7b106a2c74596857d076e08c434589af082a1fd41b8904d06f221cc1aa83570e8e03640ca84b50972145430588cd0eca18d406f84b709322ba444b864d16262be471d89e50c320c843b84b83963a2e0c11883b7209a41fc5954b83882a2cb25bdcb1d16522d8c596495380d6254c34f4b738126242244bc657163a08c427d83c1135e411484986f3028e4f74288806b09a225ec47a890512561d1c25e800f093e0d4444b4b6796de4e0400c4b4d87a638c25a2c349113128c6510824502712176245885d091d11ee23d8a7a8c2f1a5c30b49d78be60f924cfc5ab1fe219aa468d1370069209692b93ba817b02f41c547d3857a34023b7c7cf209221a23b5c1f7021605623adc6b7111200e405c86730376247a388c0bf030e0592377c5890df51b8620788908c1f05dc1fc46079ef225ea2fec5ab0bc300e4373425d84ba052a2bfc57f03d9092612483888bab25cc2684589976219ac9d941ef83de15fe2d288e68a0312f43a3446f8b9e01ac4a0442783ae28c2188d1690c150ac618893b683e323f437341e58ede505a0e2c1b70f8906960df891e82e713ac6d1415781ce14c40ab40d581d60352043ccd109d21b746744013802618e458880130c72021c58b807904ea47cc5028635046205cc23787e91a26353c3a5868b01b2049a0b9c0130c72021c58b807904ea281411891f310e21d143f4846e82a721c41aa83570e8e0044813408780f2281400986390c6a2d1460b8b1104621e4c41a83bf134e048427d846f0de641148498dc90a36144404341459cf60062043c909115a400a03cc0130c7218d45a28c1714ee021c03e8145098a01e403f8b11162a12d407580d515a6054c3d281a509821c8c0b981c5155105ce3d28b1100aa0f440ab91ed26ea2c4c12e8779053608943a34153993e2c5a0a2c0130c7218d45a28a77010e2c4460b805500f2182c075807f028a2c5c3c5807d162a28144d389e708dd05163d285e10a7901f603e846e81ab0f4c9f2407d80f2004c31c8635168a29dc0438c1700aa281403e860b01d601fc06a814516261e8c29e858b0afe433c0af4145962201540a285d50aaa164c72b87d70b6e2e6497441458e9a008c02a84f91d9e395c3d28ef5216a2c5c86787e925d1035630580eb00fe2c4411f80e70ab212cc9ad84c916261de406a82431821035606c80d500aa0a6c3d28cf681ab0e8c1e983d115a6321c554407d80f2004c31c8635168a29dc0438a05182e1314260807f01d601f406a8055028a05cc0a94145828a05ce9f7815f80122afa0a2cb591c3a483408f83d3035a074c9e2842681ab03ac0c18b1100aa269c090823f0176057c0d98b130e4205cc554835103ca03540a28e1d035a0f4c2008ad310ea17c44eb414580aa07ec0a28ad305362d8c3d28b1683cb054c0cc80d682e70f449ba839c80fb305c03c8b45098a01fc07584c1002618e431a8a7716220154502807d02be06cc0b983d103c905ce1398223014a1b8418c817322d5057e07581f1020a4e32040c273044620943e7407d848618e412f825d16262aa43bc835107560e343078c1080f3004c31c8a7708de01f431a8b451622305c02a8a0500f22c54012872301020ac42808b171c2e1e2c0af450180aa2d7c1428b9115a50ac65888b130ef22c544d389e682bf12d43a14081962a269c3ba89e680f3004c31c8b4500f21e943d18cf680f301e403e8c17168a015431a808122a23b3c0af853a810301e44f488071d32221203cc07d010e305c5a280550c6a14040d280791d2238a203cc635168a305c043807d0a0206942378a05002618e48d485630b1233dc1a287fd00f2039c11d8ccb0bfa3784040842680f31ff41a2850100f201544d3871115520ac49da803b15a516260d98081054b002401b41a5834a46a42b38c9309623b3a0d2c055169a)))) (q (q (q (ReplayFast.packedGroup 6 0x164e0128b03161a190c0098cd115c50d861ac843d034a009458189a31a661b0435f908f13ee263217cd045046213449ee897b1e7d0b1690791c4804b009458242b58cd630244ce42218c92312a10cc79d0aee15ec77b402585f22a9c10c8ad1161a088457186e913461e4458781a5004a25dc15a8a8f16c610546358b61161615f44e088811bb629d215acb0f04322b4458681a504422b8c3c889770dd2268c5838721211a0ad47e5903906c2100443f82c5110210ec0ca86e70cd624dc481866319ba2a3a1b0cb0f160e40e45858b0d034a088457187911f961c8415a908d04322b444bb8361157a009437489a30bae21fc43e868b058a22043eb842f0876060c4a28db907f20fdc373866b063e0adc0418937120601fc33185e304ea164c3d584c310ce05dc8dc466f865a3c641188d3f26750d8610c81e983d22b4217ccb0f043219bc56842c5858a43f443e42c5a7320b14440422184322b4458689a304422c3c9ff8985151d088611082f9160a2c1c3838b0a85f32c1458781a5161a086441a837b04422c1c32b84fb15a21ba44d187790e421ccc43e887f0fea1fcc44093990322251417c87a9087610cc33e80931252242404c87710de61d1c25e800d001e0d8424f473384322c3c2eb8ad08443086456887330e722c3c42289c128020882012cb0504322b4437489770049211639c8b0f0f3e179410c8b0515a21ba453a8bff12ee009441082210fae1c12110cb61151d00965868b0513462c2401281a7194e0884733477184622a3a39cc21915a22c2c5828b0f16c62a3a399cb0f04322b44553866f961a268c01d8a8e8cc721fc84689770d360cc44a241e983d22a3a2ebc415151d16ce58687930ef21e4453a8b07235e2b8a2cccb0d0f261de453a82e7160d087e1e7875e84332c3c10c821f00a62c2a13dcfb1026d086610f8b0b0432201c547845d0dd221ec1f4887d083a166210fc219161a2a3c37489a3111a087c3eb884d161e16cc34585d70e3625740fc827b167625c45848b0510fa2c1c8468d1f02e1175e3588c39043116ce68c821e84f7086458681f912e2300210fc27b0d162c3c10f8ae30aa62a3c0048abd22d2108c43d85b3011d09ee10f8ae3111a08642eb808b211207e413d45d7843e2b8c2f2888d0432201c3288be10e29087e5878b0d160a1e4410c88070dd222142eb8b071042087a2ebc88703861e4439090831f961ea4463459b86a2423a238c887061b0bfc2384219961e1ba458285d70cde2b8c10c821f843e2c2210cca8f161e08645828009157a166c18683f71b72198c3e6430d951e08641868b0b161e175c2cd9045111a1ba44d187d7167621f443d81ff09220d2453a871da12605c2337c5d70b360c345858b0f034a223410c8a8f0dd2268c2f28f6714ea08c40049271157a2c2484990450cde1c74248831f04fa1ccc3eb8b57209d1cce6dc886307ee1e7c583824d154e4744397c0830f991c761868b0b0bca22340ff81f9167600643a8807f0aaa313a337c88d068226a45f283f08baf0c345858b0d0f221e4c5718f6714e9166e587830d16162a3c2cd85e323262f422cdc4010b361f5c43e8b0e8b3710041868b0b161e06944468a8f0dd2268c434834914ea21fc0048abd232615ac5828231208a3724440430d961e2a3c2cd83e90619166e20e805310f90c36186821913461dc455e8d890b361f5c3e687cf0bae21fc200866387f2020e15e82b7010600642aa8e5f0cdd175e4d187ef0dd222022d3c2bd056e2c340d782bb00322a9c2aa8e5f0cde4d922cdcb0d106a2a3c22e86e910fa21ec2cc880d101e2044583859b0aea175c55382bb012624242d3832f148a21222d3c5a71619175e586803114ea169e3cc90931609166e37489a302e1166658689a3110a221c2cd85110b3224fc04890111089166e58688350aea2914420430d951e2c241f48df5083a0c322ccc1c309a214443358905116a16648d083e088e31efc3e0872f0ade167439c854a861b2c2458688350dd2268c3318d31142649045824219843206945874219951e2c3c10c830d1616177423a8bd0861b0864587842f134620d43b88abd110e11d433185a70bae27e210cc219061a166c5854219961a2c3c2178a8f0dd2268c2388477111a2c2c5e18771157a221c804888917e211243318811154e0d4486081a1071219f43738a0f01de090c47b8e4701f6184c43a8219113e1ccc12b849704ea25b406c8375044a052c073459b961a2c3c2178a8f0dd2268c3b88abd110e222422488110d622a9c1a890c10342283c72382010cb21c72186cb0d161e0c342178a8f0dd20fc43eb887b0d164f44443888908921ac4553871b06a243040d08e070402391c5074475889630da186c4750b7a0c34547859b0bba00642268bd1161d166e582831f161a2c2c52288490fd22c3a23ac31f161a2a3c4d1847516162c145228b0f0fd24f4442188490892166c5538d1307d20aec1a88dff211e15d450d447582d20d1c239847522d21c6a10fc723160a32c44d18b09034e329c10f8fe898032c143bc8b0697ff2c343c98b0497f70b5c1698c9497ef1fcc2884bf38d8a2f960ff8b3a97ab063c37f4a479aee20c217ac7210f5227fa0d2c3a3161a2a3c1dd83bf07560f0453a8a5905ea2a9c5688a8f034a196c06a8b7117aa2c2c0a187a3148e2c1a0a1c65b01aa) (ReplayFast.packedGroup 6 0x1fa41ecff10bf9150e2a48543143d1f9e1dd90948f67273c3fc8a2303ce257c21d84391a42024a2f5c8fb08520aa44d687c083d308c483f8d4f06e2064c4fd40538a223442012c05315a22a3c5878c6b161a014c5688a8f07762c3c2f58b09160a2d8c58581e9157a105401288931606268c34c869707622a9c4c48b6112ee345c21c87d709a2268433588851036201c58386179382359c94887cd06961dbc432879f1f4917ae5478b0f00a62b4458680251606268c2e2c415077631ac43e86990d2e1f9c4c485111a2e10e4145452b914e0d5c29545b38af6273a1cac0c90f65085612a8215001e322a081c413193a45dc081414f821e3b9c31984ef23b23b441d08d95029e0e540bb8e148b4f35946f840bd818202f20f4c05303d116665f883590272002c3d94593886640c475e44dd8f320a0a162c2ab00850a3627280188023004446141a58ae612f208ec3570ec9014e587811d16122a3c58681a500a62c1c0048abd058a166c14642c5804a2c0c5878b0d00a62c1c547811d1c1a268c58486171fde14440048abd05163814146caa7006229d49148b0485170d8435f86e6823b2a3c587802500a62c1c146859300122af422e8b0313461ebc7068599161620842d985eb10fa100420d851b0a2225a41628b3b0dbe169c5ca82bd09ba1b9c42a898d117216545fe8121085e0dec4ac801903b605b40ec885d023a0a2c1eb44dd80a62c1c5478b0f004a2c340d28009157a16645858b05134616cc5818e0d0bd621f420d85151262171404880391d321aec3768f0d15c61e442cd8aa716b600c426e45a7804a2c0c0298b0f160e0a343d78a8f0b3216cc4d18e0d0bd621f420d851b12d21b7c58582c50ff6145449885c5104245442d3809100723a6435d86ed1e1a18ac3b48ae30c9e1dd43d08a5909bb137453a46df8d824b7444245a7858a1f240298a8f161e002455e85990bd621f420087af18f22632162cb0f034a014c5838a8f00122af42f5887d08020b142cc8b0b10421ebc3e687cf0106169c8e88aa706a2423c830898c8bd72a3c58785eb208a2c122f5ca8f161e00940d28053160e0a342c98009157a166458588210fae1f342e282c50f9e169c0418d6710f22c0c2d98e0d0f5e11744d185150a36144450b88f7124217ac3738855131a16545fe8f85085e111c51681db17820764118822b01de095c04b45eb951e2c3c0128b0d034a014c5838599161620843e680391d323c34571842b0f2229d42f0c2311e5d17162d98053160e0a345478b0f004a06942c98009157a16645858821160638344d18c5510f621fc79187d705b610043e687cf0a220afc373808323a2166c55345b3961e00945818e5d16091666587802516063eb40298b07004a166474c8b030d822c3c5478b0d07d242947068009157a268c28886e71c3e2a9c018911514ea296417c8b048b332c3c5478025161a06940298b07051a164c1f48b031c1a002455e89a3110a00e42cc8e05036e2a9c7e786fd183e00c428a883d107e29d445788f71d9a2c1417c80508b3300945878053160e0a342c98039151e0fa45818e0d134616642e285110d2e1bda2ccc025160642942f0436189022212146c28d03ae06bc05186b1004a2c3c0d28053160e2a3c22e8b03161a268c582859900122af41b0927104622c2436f8e5d11123cbc8228e0d110a2f4428d8807101e24244908333088e09f44ca8243080247544ac436194ea2a3c58780250b32002455e8b05051a075c0d780a30d62014c5838b031346397436f90451c1a22145e884d1100e203c1b08b0b06921e8451e9125232625622cccb05051a07540eb86b1004a2c3c0298b07151e2c0c58689a30f2629143c88a7515c631f455386df110a3c340638b08851b1ac40128b0f034a014c5838a8f161a0a34371859509e216e45828bd10b6629143c8859904862b8c55385eb17412f460298b07004a2c3c5868a8f1606268c4448885060e00248228e5d1c1a2af428d851112d21b9c7028aa70062445453a8a5924e20be440f428d804a1b7a145c4ef0ee64494146828a96af10bc6cd494b80d208cc34e837516d6181c4a54af38b8a170c37e40a7814e010a4b6c2651c6a25765d58d9a92b336e41fc83f702ee0af45164869885e11d47158e34908b1d643ae872b09b1014e0298b0e8e6738cc1974053951e2f4401281a5161a2a3c58189a300a6383405c8b051cba41144ff85110d8238140db893f11122a9c21781bf0e661bf42e88d9315e6445452c813b0a0a01346c28d5d14e91dc6181891e8e7300e45d44733804a2c0c58686470026445452c4053901a1ccc13a8b0d151e00943bf845d1606014c2e583e91c1a1ce22e5c5cb1f351ce64d1901d13a5014e586877f00a6210a399ca75151e3514582470781e2256235ec44317ad198e35e887b10fa1a6416b89e08baf13c493e4361961225cc442430d860e0c32162cb05058a2c1c5878a8f161a009458180b9134641140048e0d157a27fc36090ec858b009458182c5085e2c3c443888917e21b040d2842f161a009458189a3151e2c140049045130a383472e8abd15a2144422486e7154e0d4470342c5858a2a9c587802516061d343d789a306c22af46c48db921da3814403882108021afc4438b0b10fa21fc22187ef0fe22d2a162cd95161e175c55e8d89057e0b122ebc009151d)) (q (ReplayFast.packedGroup 6 0x2ce22cdc3ab0b350926221824888fb196c3d3405f88fa017a503cf99140d03f631e80fc97ff0f3c8d34be5814a35fa148ce5d05211b8620686e0810f021c76b4b6f8cb62dba425c88d109517b61ed8dae86371e7c18d41dd877207722d4c5a90bd92f869f88b3897af0eec6c5496f92de2a6a19dc33b16712f469998b38912f1e7444b4221879208825e0c77917390dde3ce8ef681e70eec1bb4001800203ca25cc02f09710a163d18284972b1e8c9c54487805a121a5c3c52d25052e062279032843f2eac10f40d58cb603525afc79f16bd2dde3d1941c874b0e9464345c78142171a0f1c64d03c528464138a108b23396c2c84b5b8cae370a4d8c65713612d2632c8c4c866f0cdc59c4083857e020a1ffc3ff1645084e16c8212945313ec8994689a50a2aca341d35715351a068578b188c8b4dcc57f42f185e22ce21b4c36915910e1e1c38a9a8c6f4db457744f7a5522c8a25fd31f1655109e5bb8b3887fb392c59143eb9d162a021a6cb491535041e0838a8081372a241e08a5301da3a745a083a30572026c56642b980aa19743b582b881370e8c5a08e9d15120f0452991ad07462d0474e8a8901360d341fe8886869f25c413f434d9682201c13f8ec081370e8c1e08a53196613ec132809b156e36747708bdd07d6417c6c38f3909da2e649ba409b87b6026c6ce42b984ca01545e840ed9d3a2d041d1804707760f045698a5301da2b5c15c8adb069e2b343218cb3069a32cc567826519822b6421380ef02164714619861e884f099461e839e869f01543d184be858f343460f86990d2e0fa401c81b710a90ae65a08e9d008e0eec0768ad704ca0f04529827f12e2478415c8b8681db011c1dd834f01da13dc56740ed858e011c1dd8ad301da2b343c28fe71036109a27bc04707760f045298ad31d3a2d048bc8b5b085e2e02213c2c7008e0eec56980ed159a1e141e08b4106f6134c6c9916710de17cc99f942313bd0e768bc842716b50d3e02383bb01da1d341e08a531d3a2d041d1834f0b6a13dc1ce8ee122f22e545ad439d956e002456f434f808e0eec56f82c7008e0eec56980ed159a190c1e08009156e2e9c6df868b0c6e2b64876905c858f011c1dd83c114a62d043588ee906990a76340802484131a0c01240ed808e0eec1e08a531d3a2d04104834d01da1e941a740ed9d3a2d0402383bb0782294c10483a301da0984163810b1df20d34009874d053a0d3a163c2c7008e3a741dd83c114a60e8c05180550cb63cb2163c0ed1d3a2d0413082c714510d3e67c8ada858f2d0402383bb170e00241638455156d0b1e6028b40857311540048ab681db011c1dd83c114a60e8c5a08e9d073a03b49c0820900261d340858ef9053b176c1a68acf0cb60ae2076c05505ca0a74104834d159e004c1a79117014a42ec077861f0992196c2c340479d3a2d041d18a89078e29345e08a8d010a0b1c3228689151601545e8804701d92f463d18bdd097e46cca05468997822a34163868897832d0474e8a89078e29346f39178972b075c2da8a2897033a745a08261021e18cc8968bdb00491a265488b41074618340428689152a2d9e74e8b4107460ff444446899b2603bc60e839e858f2a4430680851d3a2d04121826501da1a24545878509a60b1a344ce9d168209940768a89078e29343068085008f011c67c8a988c8b2d041dd83c7149a042c1d1839f07762d0422a884e88c71a24012439b8f0a134c3228ff7103620745c042b980aa1e9455e853b014613246948f2c80fb11541cd40478cb62a245a08047150e2e544278433004a1ac48688cc5151a3fec5484047808e2a2474e80550f4a09d45a083a305722a44104807d151a072c92c8cbf17da201c23186f9160e4d4c01242b9808e2d0474e87a5270201541d18b910ed617947128b67151a3e7c99b84df0b6a0ae421790d1269e00925cacb411d3a1e949c080550746213c3588ee7010a1dac7128f9f0b5e40fa25fc265097e0b9488b8d9c85732d041d18d8905712d9e4038b411d3a2a241e38a4d008e2e445468887110a34f44cc842f0d622a1c01290f323724392023ca89078e293474e8b41008e2d9c5c8cffb0a5a09845ad4047808e00945488a971b8203b25b3c0471fae2e42023ca97170e03b40238b6697232a344cc802496cf2a647ba8004808f2a5c54483c7149a03b474e8b4107463f5c5ca8a8d1782011c5c88a8a808f011c02a8e250bca197482d876b0da616bc2db9337252e1a0c38b819916cd2f065468e1915212e56087911104122a2c3c28dbd17892e1e54e8b3907762b7a5adc10f07a20e72587c77f0eb12c3615e931c90b3216459b4b0b822a0e8214cc29907a60162584cc41047106f668b80390cd5032e3388677037a032a583ca9d0d1e2a42582c1e70df12c0e59c8acb164a4cf45414825904a1da2571c1650ce92b4658d91f916012af63d2937c954f1e9402a865d20b50e1631e84d307092a3e04788c294eb35e43df8a7d163e41fc54b4a599d062ce2397c72f0f9d25ae311896a948b2ce4580801324621862516c2bd08a6491250fcb1b279a2e1a4fbc6bf13ed268e97e8ad48bf7079c2fd48b391661a3433a457fa14e11ac5f885ab0afd257e0638cbe83e307c415445b9856247dc1fd45ad8b7216b438b442d835610b24acd0ed2561230e6d2887d15221054569483f9c22) (ReplayFast.packedGroup 6 0x2aa43218a850782117429d8ab500122a7c3e8890b09161484226830d0b0e05d4300490b968211745598a85078243841d180f3074e0d241578aa900c218dc3218ab50fa207d40fd858723720c340d347d18d6e1a3c5d3458789ee2acc030863721c20e8c0798b41074e0d241578aa9150a14ec55a890b0c860f04706845d1cba263c822851111c647bc69087d10b0e30f2485c0610c6e2acc3c88a850fae2cec43e815106d63fa2186cab321c20e8c0798b41074e0d241578aa9156a1a3c27b8e5d131e2a148228e0d09a2242c004845d100e46e4443888502a23a340e1830d088d1f4627b8ab300c218dc87083a301e62d041d38349055e2aa4542853b156a002454f86430782383422e8e5d131e411428888e323de3484268890b0b0e1bf444480390b7a111c43381bf0f422ab46df8d9302a219141fb82b7057a01fc5b6855b0539161e4c78ab30d621b0414e89ff08562ab229dc4f71566018431b90e1074603cc5a083a706920abc5548643150a263c345852103b607d469086f90dfe1b042de8ab5208a21ec70681a70fae27fc8dc8c351559148627b8ab300c218dc87083a301e62d041d38349055e2aa43218a850782263c22e848b085e2ad45f68bf118aa221c0048e5d208a21ec70681a70c8a21544038a9f0fae27fc17980b3089a2ab48dd87a10ed103ce55984f7150a43845a084010a422ac429d8aa901e62ad4866888d187a1ac47a6453b956a10045428b41194e0544004887f10fa2a7c345868f0fae464c2ad802502f60fcc8dc87d08a6b14b41f393d48a43100427b82e59b522ad2030c2e5156643841d38c531566438403092f30c8a2d0429081f505ca3fd455483a71982054467c8c508a430b948f18ab321c201841d3820b25e619140098b410a42132430f865b26a1148655990e1074e082c3d182e500c201541d1865b19c6028c2c343198ac21f32172cb41074e2acc870831907461e94430805506920a7c10e8a8511d645ec4bc82e4863321843d2834906324ed4413828485cb218402a83490f4a0a7c10e93370bb60a146738ab507ee002454f42738f4a0d2405285db1c1e4ed2030c061156620241d38273136a478a139c3a700aa19741d18b4104022acc29a85df02b6148417280eb00fd01861d38b4107462acc40485350bb2015432e8b53178e006408680610c0a4f9c1394061874e01545a0865d156614d42ec8809178e006429d87a304be14e426080608a772acc40491e28a6b438440483a716820e8c29d8535178f098c8f1453580aa19745a982010a6a07542968ce28a6b197402a820102b614d48f186058cba080402a820b04be138c0308ce28a77197402a8b5321ba2ab43d193e10a7648f45e345358cba015498586050a69314e10591e2901343841d38b4109ce4e0c1c0880910c131460d98aac989b05d40124a2f8bde18e44cc8039183641b47a88a2e946f13ec4058887199e1ac40e18cd1243e1c8c3ec87430b7e2e5c8a28c2305fe28da3c1c7830efe2a02625c3bf020d31260428cf89887137c43d8a9c98732cc459a9221199d005698c801487eb0fd42dd4c3782fa1a12619c01912e21ee2617c3f7159130b601c8484985713bc25946a58d461a9403f4015802a0062610c1f912e1005e1328016983b05ec36a86848e371774369871a9833110c3354c17885e2d721d4c3a914c912c62588de280c7018c57f42999b5a454c27781cd03a218ca04ec34905320272127c729190a371426b824f042907c617f81f0981305f40124c05976e06f2600c6b70f752ffe29f829c97c3221c40c8bb59a2e2fc43734b9582f60fe25b6c6dd0db6006259fc3bd14c908165d58204960b2cc470c8b2a94a722f428a41e183ce078450d4a3f95362cfc7ff827f15011f965f08a668f0b023c8a4472fa14e1cba2fdc5cd0c86307c2fd92bd03c219ac397c9fb1971199e5aa81728bf7173437e8edd0bf5175e07d876689cf43845ae83a6809317bc02487e51b49137e1e083690012299a1f0c26b0ccd08fe4218577108d047e5678add0c6a004c32085e514a60e0402a853d098a08ec8b4807f03fa2d240758b590e2e075491e811f067e08fc5ca423b8702139c02a85e51f220d145da82ed0476219c0738a3f12e107063d082650bad026e54480ed16823a741e08a530e5e03b45a08e9d01362a241e08a5307c20e8c30681c1159a1e9402a83810cba179482d85b709be39cc99b8b6f22d22dfa1d7c1fd0d4a1c5a0e0c0ed15120f0452983e116823ffc04d8ad71d3a0ebc31e8785106a1ba40e0886f0f524cfc15a87db8d9a508c6c941c18c7a1e146368d3521ce07045b682b4875f132488f8381075e2b3a397cb91159d1ace350829c87c3026c7e6433587c20cd2160c77d0581148e359852280070d5400140cb90e6032a371c699160903f626980fc8d0f11245ff439781661cba1c9c393072d00163ed80048cc31984371401f8cc2007a010c661004115963308564804b1a1c01246858d0a00923c7d217004905f60be80248abb157401246a78d4e0092354c6a9004905be0b7802482eb05d4012417b82f6009236ec6dd00491b5636a80248da71b4c01246d18da20092352c6a500491a8e35180248d431a8401245618ac2009236dc6db0049158e2b180248ab7156c01242e18f1e49c2160c00f0581000e00182e095a30cdc73247a795a2))) (q (q (ReplayFast.packedGroup 6 0x1f4443d887d1cba1a642008313096e0d0c59d81511fd20b5c24389c50a2a002c7aa8c3111750d0e0fd8de710b90c4e3a1874b0e4e0b5c24341d796820e9c0a280cf03ae0dfc58c83a306920a7c03083130ff62cec0fd80eb141a222435886b70d520a747f1860a86272d041d38145019e075c1bf834316720e8c1a4829f15de2a6c27b87d700c2054467983a90625116e221844510a90ea673387490eea1dec1128b2b052e3ae412f826309de46ec073815486272c644dd831286ff075c58c8b41074e05140678b390692018454d89bb0c9e2bfc2c283a30ff62cec0fd8a0d13d10c4e4af8afe83af2d041d38145019e0e8c1a4829f111a2d74044c2af186a396c100888d0cb21edc044871f00fe200c8c981d7109a03ac22d860b06264bd21a1c3a3074e05140678b41069212d41a1888d04020abc32c8c350f6e396c31d807e86870e8c5a083a7028a033c0308a9b06920a7c1bf8b1915de13dc59c87d70752215c28583430c022cec6798bcd0c9e1dec2838b2b12fa31a45b681088c0301ec0fd8a0d11110d0e1d183a7028a033c5a08349053e142c32783a910ae2c6457784f70d621adc0848b2b0ef618044ec834316761aa414e46018c9e18aa084ceb9021218b2285caff16820514067806115362c6459c89bb0a1607ec59d858592be0542285cb41028a033c1d192210a1630f442e450b9aaa2ce21d4cb390fae36ac1d18b41074e05140678349092a12345a681f5085e2cec0a889b5246e1e846228b8e86ff051406784b507460e9c5a08349053e2ce431a87d706fe2cec075860b05db1a2c43d429f80aa1e9447582ed053d0dfe577850b06872ce46798a9b09ee1f5c5e6414580c243841d48a9a819f1ffc5a083a7019e161431a837f028a2cd454d84f70fae0e8c30084b51672498c1a18b19111e002443d887d00362b2434584010c1636045b6862b0c5a13c409f810d0c290d0e31a83a3068518060679323028a2a6c27b87d716722f2c3a5458b8dae23a21a1cb3904020d0a2c2c37f019e05145778a9b074e2d041d185850c9e2cd458c85cd15362ce43ff92630c02162c00c882d00122b2444ec4751dbd162e05284f10b1618aa30acb3915361f5c00c833d18b11806050810d0c5a162e4be8b6c8b0b080432987ff1672498c1a1c3e718a20d0c63a88051ee216142c780191856182c97580e686870d0c177848b08ea13fe0048ac886ff051403084f71536033c57f8b350fae2ce46c68e1f17962cd45f493230fae1d2c59c8aef0fae12ec822866b13761804268432f90220cba1b6cb39166a26ec0ae86930d2a1b0c2f790d11b1a2fa430a837f0cd6446c31084d109fe08cc3a5415d90f62ce2067c3a7028a2d041d180cf0b16498a067c3a700c213dc0a28b1900aa13ec54d835113761f5c59c92630f46082c57f80cf10ea411443e8e5d1c1a17c4035836b125612f43a440cf95fe2c641a889bb074621bc39287271b4a411443d887d1cba383428a868b06da196c3b281cb0d0a03ec0ae80ce828b048427b87d700c22d0422e83a707460eac7fa898b028a2a74872820b151a162c5488013010a344c44486990d2e0dfc221844515e6186c43e82d710de2daa2c5c20b00aa080432e89c719c62d0c0ea858b1cb627b463a458b8f461c6438b805f0bbe27b440240e582ea401c0d680e50ac600920a2c63700c20eac4c583a70d063fd427b87d704ea2d0422e8a9d18ba2a4432c83a316820e9c7fa806107562a7422e82750fae13dc341898b0c6e31745488201028a2274442888716ca1ac42178a870e2e162c402919313d9227672d8c75110e10bc4f641458c6e3fd41d380610756204454e898b0d0613dc3eb82751682117443d887d032e319442487d7074e01841d58ff5153a21f4200887b0d16201c5a0845d04ea13dc341898b18ba2a4410087ff23be16f463382c9113a01fc54385850b1e1f545cc8659057a182c38b80e71c360512633c575032e2a744c5845d0a6627144a889350d35319616989d3066a32c425d89050e4e4ec43a54c5d8b9a077c42488111a261a6434b89d305a621f262cc00910fa2b24200844b091505be0b7868498a7043432a8e3698a3162c2f44c3586860bbc44c4bc78b9a1e5c3748a9d111e212418f8dab09292d4e2b0829c941b10bc21e848b23262b224f4c6e9136b4884444490b8f9a0542352c82513d21a9414e45878fde1442186c6a505cb1584079c6d305390186030863715662a148708b41074613dc3c880f3061a3fd42c38201121610bc245831f156a1fa482282e51106210a172cab50fd22acc3c8898f10921724172803906da0dac1b1841d11721d1426881bb037e21bc067897a921722243588ab3061a3fd427b8ab50fd2478c2c380f321c22a145a0900902a2242c0d786cd0c8a426c3298d5f153e18ac316853109e211d46dc490b95660c347fa8a8500c218dc27b8ab5208a263c1d3827516821174443881117e219ac48186e70fd21e4419a88490b921444300c41d10f9161e559830d1fea03cc030863709ee1e4454283c1131e0e9c13a8b4107462aa42c38ab511121fa472e90451c1a1b0450684d08b0f10bc2e686430f22117429d8d0d183e076c0c881b509160c7c42488470fda1fac4088af28a771b0435f8883108e38cc808852196e60cd2186c0610c6e2acc87083a301e62d041d38349055e) (ReplayFast.packedGroup 6 0x74e32d80d504161e8c02a820108fa271a02fc04100f205141d3805f0416498a02fc041028a0e9c03c805516820e8c10382010cba271c67181d303aa11cc34590ab0e2e177c93187a300be27b406a807e88e7010459c8b3508e61fa4591447380820572103c04116722cd40a283a700f201540448b4107462c6432d84f724c61fa43d193e1039621ec345868f05361a14103801886db158423a43198ab60092129cdc504a61cac3b242539b8a1d643ab825313e501e60208b39166a018454d8089028a2d0403c8319100e027c4068b2b264613dc1b686530b1613fc215c6531ace142a1b6caef16722cd43f48aff06da0cf414443ab8ca6142a18cd32300822ce459a8061153613dc3f4884116721fa457789bb0b920c6443e841d0a220ea670f8885116a221a18cc3e916710a1624480190daa0a7203cc041166a018454d814516822c6403c82850d821afc18c8e1f0dcd0c665a0808900822a6c59c8b1900c2051403c828506322cd457785cd13764c8c42087ef0fe20dfe706851086fb05ec0ec433d9ace02cc3e685610ac6156c23a80190657464c30743198d821adc3588b35100e027c08287cd0ac2156c18c8d2515920e5c23a9068863326ec34586990d2e1a1428883970fe20a2684d8ac8850b2cd45778b190b9a2ce44dd8e0d0df61a5c14283e90a210a1659a80cf163104164088a48819f387c7028a49110901e658c8b391c1a2c6459a812108ba033c36086bf00f1033e58c8b350242117470f8e05110a203c3e240799c3e1f12020c145024201845a0845d07562a74082863700822a4403c8a8d010a0a147fa8d0d183e222434c8443088a2fa43e2407980c20eac1958a8700f20e9c5a080cf089a11d427882890f4225c43b44289851201841d5832b150e2d040678475020a18dc0208a910c862a7403c8089028a048422e83a31fea2f1c3e88f75053720ac18c428980c20eac1958a871682033c23a8079020a18dc0208a91074e022413a845d08ee11cc1448ff50f2e139c27b42898f4238b2067c041074e01e40678401028a2d041d18289091a356444782938f42140a144c1050c6e01841d580411522190c1d38a9d019e10045a083a3063e0d247fa888f0f2e1734247884903b621e437f404180c20eac1958a8700f2033c20083a7028a2d041d1820112aa196414d848b067a010429a864480830e8c5a083a7028a033c2008955040201841d5807906562a1c0828637053627b48b4848b067a18f40208b950032183432c80a30b5a338c14982890eda132479c85b51bf20a7214dc42f08ea0f9c54688890d621b0c3508887053a15847a2410580c20eac1958a87074e01e40678401028a2d041d180550f46082c1bf8a91040219744e3837d19c648341fd89790536097c3028105098214e21bfcb41074e0514044807904e601841d5820b0f4601541958a870dd2496406a865b0b0222121bec055041619745a18ce2850b01e45a08061028a0eac1d380cf08020d2404487a1050a3a246f38d58850b209c6ea886684e70a1405182728657018421e832b019e10041d1814516820e9c1a482af00f21e8403083ab11121ac4042864f02110cae0308359075610f403c8089028a0cac54888871a66201c7a286b106fa2a3486886a10d0a2dd43e7437d8cb20f9c315862d09de04348b1853086573fd403083ab153a262c70f89f71a6501e603083ab21ca01841d58a9500f21de427b407980c20eac54a807902a23f5c1be924280f313dc1d380610756033c20083a3028a2d041a482af1522262c044812108ba01e454e87d1211a3f2c05c8e050cd60ea41bf880706550df61be8886875321ec5e0869905ae21521bfc98b0fea13440c1840f150e0d0e3e692910ab601fa067c0610756262c1a184f7019e2a441bf8a95103a206c54e908d10fa21fc70287f516950dfe067858509ee0dfc1a183a700c20eac044814504ea2d041d486370856141c7fa442b89ee01841d580cf074e2d040a28089068616141d4880708562a74653890a87532a4402a80d50cb6082c5468c31150e0ea42c0c8071e8a1f3c3e682b71dea01fc2c0853c88fb338c0ea81d316b601fc23e805f13d9161627b834300c20eac4c583a70b0a1e8454a881b153a18040678a908c0321f443f8e050fea1a644ff40cf80c20eac067858589ee01841d58ff51b522a72285c52d27a9141e22e8a9109cf262c54e87e918b90dfe1a188070eea01841d58089028a0e9c5a084f70d061e443bc834910ce18dc54a85db05090d0e03083ab06860dfc27b86830f22202431b437f86860dfc44243a996be0a121bfc77500c20eac0a286b1010a193c27b86830ef2042454a4343828a0d0c32c8b41040201841d58a9d110a221c86686b1085e1c5c27385bd1fea37bc27b434380c20eac54e806107560e9c5488b65150e262c04482751682117443e887f110e2214702868b160e1a6422186b10d7e1bb4335853b14561a1454c8151043b05ec8dc839680f30e9c5a0834900c20eac0a28275152201e432186370f4a218406a8c3b041a37849da821d014214c4073901886271734399878083af221466986f6819f2d046f384e68113051403083a716820e8c0678349053e075c1d583131522139c44680888627075c1d3806107562d040a280cf153a262c27b83a306920a7c31b87910fae048413a845d0c86)) (q (ReplayFast.packedGroup 6 0x2c945b4c08f16c12d3e4468349079a11441a74b4d83161242247c475003207e4247465f90ea08c4391822f0e8e35bc1ba84bb0812197c46b4b4b8efa1e545958a3b15dd2d0e35f8b41902e2212506ca0d1555286650c8a9688a307e4228849295e711d42484a4982ea4a32515c6570a7922c62e683510f16077c4248e071162274a514cf5d1485286e5d580148ebf1e8c0a1465597561d7a146c10f188236ec5b68ee880f3043c32a807918820a3232ac655169d28661e08a60941b487c699413995322ac40098afd053217bc09c8d8d176e1d342cd863094132db4322480b94ee29f4667880b0b7e327c3ec90a50d6e077c5cd49e98d161a122b9c2311e3215cc6cf49d99552296c4918af4814f3c045108d6106b210f4053464596a619124e5c62b134b276414e497994c6191c58b48bf9a664a5445f8aba92eb1e8c043496b913e1d0a1f1d369020d07965c08a7e82732ac454c8e8f165103c651081e51ac203c409c42cb901601bc64f85bf2012333c5cb8ebb041e0bfc16583e30565255661e8d9a921725ec2684615999e16fc3588bfe86fb1f641be4613a026430421e8d3316ca3584507810501f6184c30a41a987ce192c66881a891d7059433c48e984a235ca45dc233082228622e8cb690ba120a621b88750e4220a2372c16b0dc900be35f86c1005d22d65448a9124b24fea117c7230fc608ba298c039090a24f444288170dfa3f3c2e887910a6108be1178744805f024c0f0890908d500b6017802b005a44ac4c548959806262a42ec77518163df242bcc9f135a16fa428c3530806408c641484f95ee48cc4cc484d951a3f5c4cc484b951a2a547eb8c25151520ae1d183c71d3a2f74085834e905316ac411d08f1319202689a8a928acf1e843b744e3a5121a1200fc01f26610b767f987691482138c16e42098ace08223dccadd07723ffc5328b9115011dc61e38b911d391cce0e1877089d31b4431544af89d212bc416852c895f13a42578bf489d313a43dc87328fff19443ba8b3d08df13a475a446b88d6351c234423f847e11ba3dbc3b70462410412c90fa8c23085c12a45ad8cd607a452180710b5a44122c0c6110b011db636980188eb313a498287338a5a3fe2394c35514850df68208d1f06f917262e4857d10911c3e08e83708dff08c479046d782ea01fa329c82b0cba194a351d0f900311a0e4e589fb1085197636a801888df11bc4234653905a20ac322c01902f61a1231bc019057a114c400463192d6207a30ac89f10e90df66679009101645140e1837c8c0b036c0788136823b0d5408e46018026421457a45df867e42e2044c55f011116b620989fa8b172ebc66884e91e6a045c6648c7f0cc2045402b8e428b0b158c0444581a08214aa006c00d0942230229cce71159d14d60ba83f88a6300e44428c2d1a3e205c26881e10d221be2283cb110f222b92281ca2916f513de052866089cf2b4c6138aa88917156c10e802489131e8412f876c889b2a34361884e87df2a2c3248a4c878f026c1e3897487770eec04d430b9e8a0c2a1ccc51913490df60f88b9685d7308c3e142999332221435b8af4852f21cc33b40f38aba03ca14acbdb21a22bd2103c24314721dec64241f59ef6420c595419d9d42182a0c2c2010cb21eda0aac449040230a432c8f310f6e0d1c68e936482a300fc8028c28828b070c8ac40ab830a080c38740a19836247a044c4c126b502060128a0907f501ee224826b07320e841e7811a8047008c6e58b9900f61592031c7c30f7e205c2a54059852a0a5c3d2805880c34a1c0be405f900e2cd404f880d067a2caa020cb41074e0514044804100be0d240508aff00c62c64030924904e61e9443093b51656096c0408e1902a10186031804116822ce4050922116322bfc54d89bb028a0484030845d09ee39746c7904508b62fb2031c0411682017c1d183a7028a2554100806316ba2ce454d819d111a1a8c905871b08e9018e0208b3901420e9c5a0805f069201840208089028a048422e81551592018c0fa80ab04e61e9443093b51656096c3948081166107d602f8041011205141d38b41074625545ae83ef08ea45f467940ab95fe1b0c58c92490d1e38140554063808201840508a9b06a2018a0aac04101422bfc03086c31a65028610383a71682017c1a48041153602240a283a301422ce40fa829912aa05541f885e3033b464c27f41558ca62d744aa83492372208c0ce86d9089a0554318909924160bac44a8851052d0a6602083a316820e9c0a2808900be081c05081f516562ce454d89bb00c22c6427b80b91cba383435e8e050dce0a4e82285108447158c3e6420b967226ec2c186b71cba02e41c78e050072286a0fac3490f42088c086cf0b147a3b145df40a180be01040448145074e2d041d1931b0416088c58c8489167207d4050897110523694086844d16da0df2050cb41074e017c10584890f420a4c23a8e890142350c14c429389e21da20fac1f505251226020847d959211de54d847380122ce2111c7a106922d74865884b12e2067436c90f08417010459c804116564c6c0a8820715de2a6c59187290ef62f32103c3a71682017c1a48041153602240a282730f4a21849da8de10446096c6738b3922f60024617407983ea314a02fc04100f205141d38b410746017c04f926304162bfc0e98cbf1631) (ReplayFast.packedGroup 6 0x1bba09eca9910421f5c22e898b153a1d34374888d18a62a2c62c8a8d07ce04f4207818f03262a1c110842b149904f648e80e380c228c2070ca990fae11745348a8513162a743a6868b10f22c1c34786950f1e145454588cd18b22a341f38061149a038c518842b04350186324804d01c100065498a9d027a1fa4689868b10fa10040cb800104ca01840de8bb30c2a2a5c6f383f907ee16ec15e8a08837b2a743f4887d0f16262c0188a87202606f44fb90a5052222220dec031150e404c54e840d08ba09d40cb87e91316284c4248b7718ca2a2a030c78b13162a7449a8693150e00c4544897712ae16ac2888c3480032a74549813d1a261fa443e81970f16262c534826d00022a2467789771aae23c440784d114261bb40de4001953a262c549813d14d209b468987e910fa065c200868b106a1174000888f04722a448298697089247441fb89c50c2a05ec0ba80af05922a5c639807f040a0cf46dc80830b1e0182000ca9d13162a4c534826d1a261fa443e81970f1620d4374800115161eb40f780691f0e203c10741ef9a26065c3f4878b02e2284c2bc85c91bde1d2c13c88071b9e144a000ca9d131609b43c587e910fa344c3748c330e4a1c9c4378197171e2a345f48de7000201a4107400197d21ba422e8a9d1a26065c20087e90f16262c0b88a130af20c8c424874b063e09e48878a4d0c82000460d81ef027509b668987e910fa065c858893500361a4c10789c509a208464ab85ab0cd5083e3c582d706521d2c42484dd0a12346a09eca9313162a7454c813d1512083c3c9879114d22a2c4e0826523022a5c49c808f042209b454889770f0a069c6538e5d150e065c20084d105720a8407b42b98f7e345c4b9426d953a27040478939152e09948c08a8913161ba443e8401082e2ecc0d380f702e20a842b787c284232a744e08a8f0c5e0ae45468a4d0bde1b0c32090d1085e348c63e420f827a2a2454c8a9313162a744bb826d04ea270454b8939011e069c7f48ca7175a065c26884870852003c108820f10ea018c33487c284db04f45448a9915262a743a6826d04722a44829845308be21f420087051bce283c1fc470594d22a7454b84610452503a230ca9d12ee39744c5887b0d3213442888d17152e39bc5a18be112e610e42f5445f953a1f5c0478d67053608744108bb900324cc47598343044605aa229ca911a2e2a7458386b71b762f6c66b887f007218c42308f6a84db04f454c8a9313162a74374870510f621f42008bb304da30cc49c88211bce3b7c9488b95061a0062136c197153a2ecc5348a8912ee2a644c5874d0d2616ac003851109a223e422f8a8b17f62a3432583e7026a25c400c82f304da114c24291d523ea008c54b4bfb98b225cc4cc445f915a0dec3a684fb0c5e2a342f790d10d8610e422f85fd1d9a2edc32080508e0b1ba454e8a93027a2a244bb8a9913161f5c04787df0fe620845fd829b17721c14440887f2622100410e83f88e0b2a740c1939906861c1218ac5e50f3e0c525fdca8915321d342d5870115163164546864b07ce04d400c82f31ace2634382c433150d1c0641085e50f3e1c1209eca991526473c534879308ba2a64549898b153a29a409e82391522414c72e844917f621ec43e8da50d3210044e283f9045e05d43808a9697f72a743eb808f10420cf41cb8b0719be474209eca6915322a4c4c58a9d0e9a1ba409e887b10fa1a2c0cb878f1516394c5fd8c3318ce29341f78c5f0e96325425d82d31101319e44683cf04021964900871b0ed6006262fc19705ae1cf45098f1e9867065c3a28bad05ae22025fdca8b032e1ba422e898b153a1a4c5af8a8d1f4e29341f7804d17f603825afcc5921a226641178817112227123c7c79f0cae00fc972805712e22d7c5bc84f38682006209eca99111a29a45498a9d0e9a1f5c04787df1042314c5458e53027a183462c822305362ee42798cc9186607e402286d50f1e076209eca8b151a192c1f38fa7026a30cc52683ef00321324026813d25a10386288851511c6233413380e098b318f42f790d11332306c87383070c61314e2f2879f10c531061a890c11c3e30d63738105176237ba617d11514b91e063c08844985b353c2a6823f817e1b2433c40918122404411f4a4780822ddc625429f948e4742139cb77053e09ca615ca5b222a2afa608c82106792d1e446820124022d1a601c29f0aa527a644684490aa63d9c1a483cd18be164422883391ae9277e2248ac8853f0d241e9829e9257106c43e461d8306160c20e8b3b0da221fc10e89e8899f1de47e587a9208a134c0a385f10be6304443987db13fe19ac4ce84cf1bfa22ac1e0804e8b43190400189da894341047e59045211a0024361858321a213444ff88c10eaa12847e843bf8be217cc03584d112561d5425e85a0828f1de47e587a9208a21d48208c1b06a20d5c45389ff0c3a2e144ef8231077e051a5ffc685141f05d4380cb3b0439194632885e524361c7c33f852c84c322341a483cd08a201648dc82610e020fc21efca85008219442f2860d0dd21b449c183af0a322cec4438a0f100e43041a18d7c83e722342a983491ece1f5c59d8807237207cc1ef45e18b3617845354bf5959e2f7601d8aa497971b4431642b987a22ddc15c4b97969e2a025c7c6d11ff12bce2128af296f7261455b4b7595aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c4874181805a11743a692b7156a0d4415d818104722c6c3e586b70fc215ec2be8f63121d060655a88a1132a064c16d82bb0b362a0c59b845d0fae1d3409e80e115e21f842bd857718b22ccc4c6837716024b2c53383e70855038e3eb84271efa1e4c0e78735011e1fcc4c38f0d027a29cc00e8a76808b0dec22e87d700021d3401680450b06023c3ef87f50fe6002428d851511f2242449089691252003c0718a770d6e2f6c36f8bea81c729fc09e80e2801f08c4797833304fa096400780030e4e325428040e3911a20843a68a6d14e211241cb8d6718b21f348e893650d8a29cc2aa847900290116016837b08ba4adc02280e304722c6c56586b717b600e45d4940d222a0cda071ca83166e11743eb874d01c604f45788e53030203843f182d518b23254814418182de0de41ba8189031e21cc33982210d8640a20b7c0d901ba299c32c8f30827b22343cf878f0bca0602071c88d15061f5c3f0857b0aee15c45998747104221bc629867115e2394c36183772051038659b89cf0a36145439189090e8e3ff425a804b00da2bc489b804d023a197c3e5406d8f3e17945154045a56e2a0c59b802d08ba1f5c2be804300da08e458d8acb0f961adc6dd8bdb10e60d5c01c880701c22ccc4e780b3072e359c16a87cd26ca09f42aa855904860064022895a81c31adc5a187b1118101b6021857d0d161ba43c78af1226e1a7c4a9894f05b61c3a021c195032e0de2000c74d153a262c5498001150a038413a80e3106a1fa4689868b10fa04f4021845d086e309c1858bb3110e1ac4403829d0d0a19142ad856302ea05f41cb806d00fd010e09e8d130fd221f40cb8e1f0f16010c62e86971c0a086c61a82d7124e367a09ecd130fd221f40cb8e1f0f1642c4349813d0a22086c2d58c34827b344c3498e1f0fd21e2c16b82d31fd22dac421886f10e21c948608c350cfa246444f88f70a9a465c1c4838d11063ab2071c0e104ea00045428a93153204f4071851903de1e44545816f040a2a245428c27283222d2102c7a1153a1ba435085e50cae3e44102887a842f195c2f287a100aa08ec1c0853d098a01fc1d78b4918d248f2102ca8913162a749cc897725da309c4438881150e1ac4403856b186e0a74342848902ea372c258416f953a1f5c0478f0d116a20843e6855b05361e8435085e5177e46ac1a2801900fe1b540b741ef95122a645428a9313162a749cc8977184e221c5f886b1100e07bc43d86cf25da1a2c543868502ea08145d684870e89038e54c87a104ea2a145498a9d0692085c3c880e310f62a645458273149a117454e874d0d160a4454883870d2e1a6443e8e0505721ebc7868a8d010a364465f8039059b168c31842b99526262c54b8939057225cc49284d105ae0b34175874885732d943df82cd1389085e22e8a99150a2a4c4c58a9d0e9a038c43d887d0d16065c10b8a910d2e381410d82c905ae32447f48745150e2a5c4388821147a423c19e807f131a05d4626842f04f31f249464217953a21f4200887b15322a4c4c5874d0dd22234619887112721c8c860908f104228f44c68e4500fe10bc6f6413d9532038413a8001152604f428c8a89150a262c54e874d08a625dc1cc8c27110e001c32586b111f218b4077915507160c1410b8256827b03843d0827500022a145498a9d069204f413c879115160ae443d430d975e044c4b842b98d162c1c148c08b18423d9a13cc45d13162a743a6887b160e1a4c34a888d10fa086c16482d719223fa45438a97104209b651e886b00fe08be2ee81ff15e5086e28889c511ea0d6421e8a21211e1b3c12b413d81c20d2422e87a100022a14549898b153a1f5c04787f3177e20842de90cb15222c1c35b887f1a661bec0c7891c81c300045428a9313162a74534879301c21fa4689826d10fa065c09e89771aae309c3768a12827b2a746898a690fd221f40cb898b04da387c3c980430dd21a5c8528e05047219f44e2892905ae1ad46cf4043832e1fa461988710e461c9c8608c3511b623f448989370d3601a4155841f087a010c6b040e1952629a43c98001150a262c54e8a9901c204f4544851912ee309c8c6888717e24e64358880703de21ec43e92ed0d162ecc3428175040a2eb46198511176a496423082f31411081649c8b3b072d07be403874d0fae023c3ef87f309a2258c40f82f3211e35f41a186a90c8904f60708a99152629a43c98001150a262c54e874d08ba038c43d887d0d1610040cb813d04722a4454386971c0a271416b822f1e5e2a5c4c68821085e0cf459d8175212e313209eca9d152621f4200879310f62a644c5874d0dd22234619887112721c8c860908f10422634217843d150e0cf49488b9516760c3400c81ff1351038e54c8a8515262a743a687d7011e1f7c410833d150e35f421e90c11045038654c8a9314d21e4c000898b153a1d340708a890732146404a897708a616ac1f38bf1273230ec1d58a8b05e62634335872319621342070ca99152629a43c98001150a262c54e874d08ba038443d887d1b4a1a2c58386930d2a1e3c5458b5f151a192c07182c905ae324411780b505a609043a58a87152e090c64a814b096a20848ea8a4d01ce182a071c0e31389038622e8a9314d20004542898b153a023c3ef87f50fe6038443f813d04722a4448e86b71c0a363c0c780390c86) (ReplayFast.packedGroup 6 0x132496240f1966e0074078879115e203fc7b3827d100e266458040f1966e00748e78ab50002166c15d835103021e844df874d01e22c6c35b8bdb1b7634cc21792cb100e081458091251a8602ec1168af10c863b7415382410d221be40c7818d06e50a9e59b87a1100e350c3a682331a3e413c5998631080241dc2ca82458c1e0062120ca070a66134437388df12f6167c0b28745045622ca116c0ff166d08165ed86b70bde18e48fc8205176e00360068a2e81e3166c15d8351166e26fc13a874d01a208b48b482c90ffa4d8c599874510ea3b9411585ef117a03c447f867d0552151c3e1422d966e223437483490f421d341488af1040a2c0417b83e71dfa26e430580d906e631a420080190a5a311c3164205971a31620c0c01d000208140c0889316361adc56f87d7166e1e846dd880710c609045ed85bd045a10bc9698e751b3a0f44533418195be2cdc0c0879115e209f458085ef0d86309c55a89c116661f8c1168d2e83031ba456f8b370f421d342d58241045a091458082f704fa2bc414b86b10c56042431684c914ce03bc3248c9d030215ec2bb850e852f2214613880704fe2ad2116c57d045909f63d086570bca3e447a4830d0eb109162f786c31a5e243a120c7e311762ccc4e08ab4845b2b7c59b82750302104c0c8846901324b4c21c8903138212145994205966e1f5c8e78ab501a22c6c35b8351069211743d089bf1b76201c43382bb1a6616f407f8af10c863b7437b87cb0d2208cc2ea89ce81ff2c6c8e78ab504e6299c9fc8a3b160103461a487a1111a432c436880712e203fc5b28aca803b000400e8b2501a208145b08ad484370194116832719460de4236835703da25fc06f420596422c9410d81cf040a36945884205840a2c9210dc45d14f22c8459289ab0e9a002443d8ac10d161a3c3498695162221f43c7840108362b9c28d851109a22424471826704362bdc1f3824114ba0134110836f1ff90906446820113520eaa10dc63d0bde2fec0a290d081a32c8459289ab0e9a1f5c04787af01a21dd40e78f0d02c204f42f28ad50482086c2be8c6a84832efc56a8a79059208b41a58c811ace2b0210dc583142d058657b86c30bde2c9458880130d1e315448740d196422c9404788210f5e1f5c53c89ab00122b041cb85830f9e1f340688ad524be31ac4c4868b0d1e1a4c2178b11142e35a41168327062a3acc14183791fc6182c098816081a32c9404787d7164220840048ac10f9a14fc3e7858325220e5c6b387af13561d340688b110d1e1adc6dd838f17b621fc33a80b10072285c20081bb0bde18c42b591d115ee16541538565056218d421f40d1964a023c3d787d716421d348b4813d111a2b9c62c8af70c960f9c2969063003102d684990450b0614cc46f8515001208c489b804d023a000c6a78371117a21e480d401d8002007405a80d11efa1e4c0e7821b040a08ee5b08a6e824f0b2411986b922d2413406c81270e91086e6d28a76840b0bb43c740d18e9a21ec345868f00123e645b0887d13ce10040a78a7714da29bc53f8a7d10421d34446878f14e23164539864b07ce008c0e6862b0c5a1c5427780d10bc6131c30541cd911a4ebc296414f90f61a547cc8693208a1454494851b121223e4268851116c208c483f800f1e5e21bc4bd82bb11421b9c05f86c71bbe221205ac01d00021d344df8b37084e2a0c95b8bd10e9621bc43893630e461c9c39284b51a9e208482780d90802064c0e680b515be2c0c41487e725222ad426885150eaa24a406d8d9f14ce13ec62c8e53160208140a78d0509e2386c33040b581b22a0c22e80b5008907362bc856d097619c457886c31e1a2c0205ac401084e2a0c59b874d0592101c05a82d304822b2c12182830296012c1028b1b0d6e36ec5ed8039085e073455a82bb0c62167c8638678839b20848e88773074213249a381cd23761e9a102cb370e9a1ba48b4806d0c162bc462c82f6808b064c4df851b09a2240448b8755084202fc02d83ed110e0c04155401d80020114102808f0fe6086c7be8793039e1cd44c38a6f1e1a29cc41087d7003a00244c48a7714da10bc18a880084371fcc3fa874d0012160c016851b0a22134448488e311b2086c20a898918d616ac01d842f08721a3c37385950d8e22142cf823b14d602640f681211f0a0f640b280150cf217bc539423b846233741b8871110e619e210dc7f50fe6160c28a89290a36242447c8a6f001e166c0ca4205808a00044df8b37084e2a0c95b8adf16060f6c2d581ef030e060406081e700861adc37d86f90072190c2c4418795be43f40c392d283df019c2bd857d0ae21d1c895886f0e4e1c9480d867711ba02fc3b2418795be2a0c21387d705921f8c87e906b04822ccc2178243029620843b9910d23e903062d589bf01c606042098f2919ba0dc43a380c1030e06344398355052e11a4339849b08721b1c51341818b5626fc4e784d112e624bc24240e3937e010c4a940458fae00043a6845d01c601140168181011e1f7c3fa87f30012160c2f08511032a29fc5358a6d10420aec6b380b3072e2634373826f085e16545d886c7003207bc53b868f1e461bec32385c283df29fc3a6813d14e2316453991d50a5a07e408981d8832b1fd42c187f30a3624241998515125223e428887df0462003c13e89950576091443c86e7117a)) (q (ReplayFast.packedGroup 6 0x2424539823124e23ff479786df05a7013442a42b99cba424c53b42b18f2221f443d8197208a05c426885150d763f6408e82b10e8a181c1ba42b1997e2fb4183822b13b6198c60d88b88543004c43e887b032e41141508793130e29cc53b81a51cba134449682a70e9221bc392906c854f08ac39b836713b621d2150c01310fa21ec0cb9045005a0a845398231212620bc6cf42a190fa21ec0cb9045034a1d2c78c874304560d9c53b886f0e4a39745f68cbf1836278418388b8834b065c2bc81710a2a1aec4948e7903490a5e009904508ba1d343eb808f0fbe1fcc410833d157e2aec93f913914da316c6c78cbf00721e4c28d851511f224244b489291ffa1b7c40f800f10aa2ff409888a0852b00ac0098239003a00043a692b7160248c44428039111202845e8886f0e46306c13ecbb70c6102864038acb137e11743eb833d16661f8440b87cb10e60d440504205910a201c95b8a83084e1d341028bd10ae621bc3928925125a41b2102cacb137e11743eb833d26c62ccc3a387e11cf2054c3e5402b803a00043508205111a1e3c01586d10c9618ac316826d8e2a3d3438c84ef0bc607fc26382199cc6182a102c01d0d421ba40008f7d166e26dc9808a7f0462279c8229093165e01243eb887b02df010c4404049867a359c329402b8d421e3c0e7802b0012038443d9045001200b444686e9009221f420081710ad612ec8498e6f14da2084948807f03fe05d438d80e5135247441eb848e81c31f5c0478821067a00da024d0450012279c5388aeb157208c484988211b920cf44408d18805700b4350878f1ca6117454192b716022bc489b863d0056038453387e5192a4f7402480711e32413c3b284bb05a61452070c88d0d4208046338f4d0e362ad435886d5132a34cc00c840113522b2a024cc9505aa0864070402b80562ad44ca8193114100ae3508c6702de299c66e804d0e150076000801d00562c940248ad5040a2c44122c68f18d5081659082050c96047c5ba420596422bdc361816196ea27046474049803a00ac59087a1164a00043a68349040a2c4435b8049010e2b9c321818080932c4435b8b2513562bdc0248160840b473c5558b2501fe081457b864b023e2c7c116cb250b0621ec7f7859b05761a4c8e586c7168108164468b2501fe473c55586c310fa10045a2892314b9074e1e980d5138e01540e993e102162dbc00c41398e4622341a48b930f86201c1508df3213e464c05640f1911a21ec43e868b08020a445a2863e805703c400e8001001204e410287a10056224c4618a8f0fae270441088630b7a08b451d82419f4a1f32116c29900260a54441897d09cd08168228583136e2b1c56d841516c226242d592650fae1fcc217843922e6359c2888d9d0dce09941e885950d8e0e8400c8885022e168c57e831d1bf100ae374802b04fa192c08f808f16c2265c566814b95b21e444f3411f8f423bf44108f0b20ee350c8dd852d022618b2015c009040a1e44015899b159a063420a89c1236900ae3d090450b0600ac5b0887b132e2b3c08f8693029617bc4cc90d1028a1752015c08f0fbe27040a5802b132e0e944c742058dd200243a6802d13ce052c10289c116d22b62102c18d18b22fd20c6cacd00762a8a0a5c7a1208a160c3a685e50cae3e440a58b61159e047c093414b8e9a023c3f989c10a3614cc4b488df02961ac43618bdd1fd9052e44280391b2e14e487692dd103e17bc05d859f11d504e60788001208a160c004801d029606344db8ac7162e00c434786b719ae397455881390072144415d89750dce2bb43218f22831b052c3d08349031a1e441028a3b0a0e04346d242058692473c3d0829900260a54441818113b209cc572418d8692473c3d0814b208a160c3a6802d031a28ec086887b10fa3694974869308022aa44f3851106a2166c15d8b150dce21a441090771b1216548928244821b1f5c086808e831b0a640098295110606044f3812715e906066d2868f0fae075a0a5d0450012052c3ba8791031a2b1c99180310d120d443ff8afd171a06020c6c583239e0d2444680ff10f621f4345869308020a444cd852715461444268859b05761b9c2ca86c708ea2214248880712e607fc8658b3b15d5052e37490450b0600243a6802d13ce052c5638b2f00622ac42cd82bb131a10bc0c083e70c96063443d887d0d161a4c20085110dce1b1c44288070eb24b8c76f83f90a1606720c6c7d70fe6359c28880190a5a1b9c315862d0d8e13bc876811283031d3457e8c59024e2bb418e83d303a5052e3d08349111a03fc43d887d0d161a4c20082910a2222640a583e70c96060435886c70d9218b43738c4705e600620c0c3490f4222144448807085e432c6a180ad2406098c04e414b911a1d3431f812715f62aec410929104d9049e2f786c313322edc60d80390c6103fe3d087d7011e208486540f1803a00040c080f115be2cdc4df80ff1602049c3c88af1187609f47868cd1279a0cdc58d8b330d6214c2093c7a1024e2c6c50a8bdb1b762ad4217880704ca44946a18b0a824f16ac3d0864b07ce3bf413e829715e21ac436381090c5a299c0778649193a049c0c686e7140e0d5c2fb93dd1f0a02ec43a82250806097c9b1814b15950636179859b0032045c55a41278822049a07fc5ef0d8626648688807085e4b4c13282e70742) (ReplayFast.packedGroup 6 0x13445638e050b360cf433588072145034658b89b708ba48b40098afd197e00246c790451cba2b1c444803909a200c45588d8d08b619ac2d18d9080eb00b43d0834900ea28ec08680d1147618348e787a1208a21ec72e8e0d0d1603941a88e050b36280426885110cd60a2c35f8885100e44946a180bb12f621d4462849d0e861e44293830b15d5039643d868b1c1a39748228009131e4f3c55184d106161e4447d8429155e468c3918fe9168612dc4d687bd0456018c40c82a881a3269c283887b0d16279c974830b162901d68e7802d08ba004c44a8009208a028443d887d0d16107403a8e5d09a2144406880e51c0a166c42a866b05161afc5f88885085e168c82c8abb15f630443fd8b3b189a05d413c40e5954a0ac455140d180260024050887d083a473c44a851109a2100413a845d09f609cc01480d11c0a166c42a866b05161afc5f88885085e168c82c8abb15f6304429a8b3a81a34bcc527888900723e5c45c4075805a004c00480a110fa21ec82291cf112a11743a68aa915ea05c42cd82bb0ade15e4072850715ca279c61990d3162a21bc264807501a103968e78aa906a21e841398a5b16fa03e4078838d0a522c52050c013239e0d243d087d7011e0a5451e829b177e2afc55d91391afa2a7c2f38cbf17da09cc45f408180020074015802d04ea2cdc58d91cf156a02040508a3b15e21e442cd8e050e9a0394565830102134d8c59987450e86347c5a1822b096e12ec37388fd12320aa403140e5887a28845f886cf1191028600e802b000200b459b8081239e2ad458d829715e21e442cd8e050fae18341a88b370f4226fc13a845d0e9a02845658c1116661f845a187cb0126089411588f9013a095c131825f012e0e245b680ef085e18cc2778dad237502862cd8b65087a2fc44c685990cd6347c3f086f509a1020600091cf156a0d441a487a11636004c58092311a662b2c6c6859b110a201c040808d04e62bc47ec80ad0f220282056cc110ff62cec8c986a903f60392050c9bf26c62ccc3a28875168608ac2f98a26811b2c0455a8a67067604446c84081910a201c5f68acb137e1f5c0508c1110ce075c1198b330b7a15f44b986fd03221342016c6e90d42023405689b7005a2e3c36883e70c9613a499184ef0012279c5638b2f08ea30dc96c8a08805b02b44db808d0d421ba457e8009208a2b1c018802d156221ec43e8351211e0aec0b8856b0ade15e404087752646074c5318b7d085e03c4597804926be2012078c72317261d243e18817045607c2040d0450dd226dc0048ac7005a21ec43e81710ad610043a689e7165e2634024842f23be20145ca8db901020b8c639817d0ac61f52056c08d0d421e848e7888d01fe02b4070c6d107ce192c08f8efd1796042438a81190bc60822056c6a1052202b43c88ae115460d444cd888d06921e84374904510f621f4293840102e22d142b78a5516fa10bc09c8491172a2bac0ff8b3b1f7502b6350829106921e84374845d0e9a21ec0048f99208a21f407889e7080230cc0b8886f10e215e43a58225013a090c13180ad01a2166c01c93cf155e1ac432240ad954a2bec1c48821085e02b2068cf9918362edc4c686e7123e45044b5408d8d422cdc3d091cf05222ad406887d70b360aec04686d10c96047c77e81090c5a41944dc8218811b2bc43c88ab506a21e844df82750e9a2c0431e808d048601c404e8257044a23d447c913706ea1d9c04986cb1ef1023655a833b182e0e22015c01d000200ac5928b2114f2038411c8ac1052a02340e7879d14762c4459289ab15ee487c0098cbf10fa106c20e887b00721a5c16984d10a66276c2f988cf187e037c4a38bfd0b46048c30f408d964a2c8414a8b111356117443d868b0d2e1a6443e841b0a3624241138a3b15ce0c2c58f82db011a0aec110833315560dbc64a8c2e85b72c9443e841b10f61a6434b89ab16860d842408471239508860db82bb044230bc5554227935614cc467851b121213445888af7243e004c01c833305a6276c2f98227187e037c7fe813117fa32544a342d398362edc8e542958fae304404740e194f22c944d586e90d4222343c78ae700122b04016887b10fa100420d841d02e2284c2bc837714ba08047a6871b13521972016c7d70092023a015c45d003a00043a6802b005a3df459b89b7260229fc58b823124e2411415c8e0d1e5e2cbc268851b0a2a258c48489290dbe3ff433586bf110a201c19e87d71e32367c28682d2805b00ac11c801d00020a5416d80e1005a0c1c3c981cf14ee30ec3238a4a860f21ec7cc904510fa28ec15c841d07d6220428a82310c8624a46cf402d9476073c51d80e110f61a2c43e841d083611743a6802d0572146c28a806b09a222044808969125224ec18283070e8a3fa4438897b0dbe0dd406d885505e63cbc01b8a0914f90c1e118822b1ec20c1c185cc1114121fec59d844b057a2922183ce6f14fa1cf425b8b4300c6152c154881917250c169578d9e85b708e400e8001084e2a0c95b8acb05b62f449b1830198222cec35482eba36e282216dcacb137e11743eb8c1116661f843e5829715e244dc16ac9bf08ba0d4408e8ab5120e4454533804d192a0b547fe42978f3e021a14ac02b0472117400e80010e9a004c14a9045052e21ec43e819705421e4401682b902e2134428d82b112c6))) (q (q (ReplayFast.packedGroup 6 0x2b5492f80e1162203a443e8c6b0fae023c2c980e5158103a690f816081c32c9492f80010d4221f43eb80f1011d00be036802b003a00040178b37136e2b6c20a80e1162e21fc3458593076221f44c48ac715621f5c047842f04ca0a6c6b383a11412066c32240e1966e00040158adb082a0074350800910fa499456387d7183a031e14d879a814330740d9408180122b1a017c06d0056007400087a1005e020444980a101d2031c4e0882101a21f5c59d86a901c22f9450440e1802622540c681111cba2d841588ace81a3090443140c787b6028404780d101c221f444a8139082a106c20e818d15b22a843c88fe91cba448c5a18351211e031c11585eb09a103863d08265027e25c40e085df00310346047801301a20382074c001176604244e08431112a00245bd40a189f628ec00480a101c203a43eb8b3b10fa1aa4626817508024d82074c585104228441a1839701661aa434280e919c104465698aa9086e2622070c013208a023c0d3887d16c210744cb8acf15a62b640d28e5d0e46399c3a482a709a1028655f8c5b156e44e42e28d9713824792040c7a100021a840408c1d12e2038408881410142047c59d882518990506374808f027321f444a841502960632070c6a1183a25c43d082170cae179407086d30032098c19f886702220f54630920281031e845d98081021227044108431023e2f3c352411f8c96047a084c08f10f9020610b86570bca02042188bcf01c31a8427187168103195c2f286a104ca0d3c36a81c90e2d00be03687a104ea00ac00e800115be02f40408893163603845788139005e2704817894d156900be56f8d170f2209d405e83db1666347c017810908723c3a017cadf137e09d43eb87e102822ad49698c270b3600ba0a0c7a104ca04fc4b881c110ca0cfc00c413f82f6045c36e84550392076209ccb1b0f422c049188bed1e26221421782651382201c2dd8d9d074219ec17383d11faa454a070cb1b15be13ec51d8b012462503478989c11666345c5f68885085e205c4b98d9d127a0f4450f408180020074015806d04ea02f43d086a1183a25c409c80810da20f9c3258bcb1dfa0382040cadf0e9a2c0413f808113022ad496987230b36263209cc2171476044496992a282231a8460e834e817b2b7c56592bb06a6100c69e8ebd02820e4417d8a0312064404198408195be2c0413f808080db00ac00e800100da2c945908ad516c22c94088889301790446592808f0fae1a84078c0a100eb0024560406d80560074000806d1efa2cdc4db930114fe2b6c118841516c221fc3eb808f0fea1fcc34580431ace1bcc82683711e5e220428a8a090c6a1d1c08e89a11cf22bf2036c02b003a00043a6806d112601d405e80f11476073c06e830710f621f434b8699082a106c7cc8a6f09a208c49388f2f20fe258c4bd86df27ba2152078c013054203465b0887b132e2b3c5698697056102f63eb808f10421f3c3e680bd0f3e3e9442f876e817b1f3c722886506120d2a03ac01d005601b411c8001084e4adc56580d100ea2f4482793630802039459d86a902ea1c4c5044075884e01b411c8acb15be2c6c95b8a83137e00043eb8187052e2bc489b80e516661f8403a8ab525a622842cd80bd176a288c47740e59042359c1a186a9141101d6578864315be345c95b8a83137e01d47ad80e481a30074015806d16362b7c68b874d00262c049188885007203445e8886f0e4609f2068c00100560074036889304722b2c0098b01246203445788039110a2c6c56f8d17256e2a0c4df874d030e039431887b30afa3c8a072c039110a345c5a1878900862392068c885100e2c6c5f6842f15be2a0c21384fb01a21f5c5e8857310de301449240d18f3e2194187921280db0004374806d171e1b441f3864b039e18ac31684ef01c2039406880dc81cb2c0c56f40e18d4230dc342829d02f63f8c631860b033a04fc256406d8dd2000403680d101ba1e4c11d40dd90f63e645b0904510fa1c7453740d18d421f5c04780a1054901b63508001084e2a0c95b8adf16022c0c0368bd1209e1d2c4389363080212d46a780a101b22cec3058175035a1c24342406d95be26040008b030d421f5c0c380a126c601b4040cab525a60d4461392c9034101b63eb92b700da0202050c8210536088c6b380b30cba30da040d2b7084e2bc489b8adf137e4d8c59987470fc212d403a86590c1603641ba835713e901d657892b7150626fc1ec8a670fca0eb406e824311462892036c427005a12d43a3870126c500b63cf86570bca3e44036860b00ae05341f080e680570074000802b005a26ac5928b210f420d248e78aab00ea2c440408a3b021a21f484d841b083a2b0443d8e050b361a2c34b830b0a220a2c58f4081964201d458891cf15562c944d5845d0e9a2bdc90f8013141a32fc050887d1b1a257c6c7841b10f62fb42cd86310d2e116c2d1905880eb473c3d086a1111a03843508291164a03fc44686e9239e49a455583490f4226ac57b887d2136100420d8ac1113221ec52e92b502e203e4217856b071a2e5424882431f7607fc9e9809c805b00ac00e8001005a020403a8b1701a203944db874d0012411472e8e0d10f62b1c288868b00622ac4702859b05162634597842f141220b415e909e81cb034458b89b70fae023c3fa87f312da2ac41a88dfd0012) (ReplayFast.packedGroup 6 0x9d43508b2501221ebc41a82f10e9a18340278adf12ae260404988f9120203d460e8c73018e1f5c23380b7156a09943b98f390faa0fd4012404f8c7a183427d82750d421ba45928091106a0bc44df874d02122ad41a88e1f2182184c04986e70cd62b2c47c88ab00921f5c233809701f203ec027889f16d608ac657876682131a84048826502122554358829d0f8e3ce43b9410985362572048cb25106a2ccc90c82c30b7e333c80482ff0b3a39840e186ea80db00ac00686a1003a00045788b8f16022fa403687af01222b7c4ab89810126240405080f595be2b2c95d885081231e8c5c786a116ee074c95180a1259501b65928835166648645cd85be8057003435086e9003a2c9441a82f1137e000454192b724f23c5460e8b33018e1f5c5e88f19209e00ac43788710c6a0bdc32c86571a9e2edc5338af10326036c25d820f121500ae5418b2517a23c6443884b519b2353a006c01d00021d34015806d012203d44d58b110d1e1adc6868ae712ea2bdc14c8811101e24d400640f596c61e2c3f48d1302061a3c34a89a715a60fa497485110062310455440919caa42c4081858307d203d43f48f99003602444f384d101c629da07ac10313562c44288868f0d6e36ec6d2810510723bca048c01b005d01b6015801d106a00044df8b2505e22c6c6dd90b10d6e201c99a8811166601b413a809115e2343460f85fb0d221a340db8adf0cd627ec4aa88b1156902463a684fb076a37a455a8b0118620032036cb1b0d6e26fc41a874d04722a0c93c90ed00da2bc468692df183e17ec34881b70f8a011451a406d96361d3427d800d160233445d7858b03aa13dc71f400d97b61adc2f7800d23f100ae00e8835000200ac99190b1012200242c183e9020601b408989ab15ce2b0428884d101ea042457b813904222b5209cc64b120a09d441a932308ba00c407483351556201c1d48846822701b413a801d106a00ac9918091020600041f48583001242c43748b630fd200bc7cc887d13ce01142888401120a0cd44218807020a06bc15d86c9111210bc0898ab715b22b3c5508d8907ce03dc15e8b8682270384088864b12da03a454f4111957600c455240e1958a00c4557406d8122007441a802b264600043d6806d16c60382036c01d106a00ac3d693230122040c00083e90b0642c44d58a7915ce03d4268810915ee0f9c3258e6d00da2aac9348249218219aa084c5ef0d8618f401c82d282071fbc70940f5935620d458f92531db249941168ccf20121f7498186c9202222e2070c3e90b06002485886e90fd2344c0178f990d26279c28884d1120a038402280e3066a29cc42183e70c9639b4082806d057629aa071c4291f3208c483f8f2f226e21bc438897b185a19aa022c6c30c7a3f6402240e18b063e64268842914fa39bc118907f096e3cbc437887112f615348ed823f1a9d024600e802b21621ba40008b2515e2024407080e315be2f5c4ab85ab0cfa1b9c46a80f516020bdc0818437184e2f640d04103960226fc55a82651e6e04d45338c730c921dcc08184c91e56144207ac5ef0d8618f44cc90d10c32201c96984c9251d038e00e883500562bc40708091164a42c43748001002e2c0417b83e712da2ad40718acb01ca03a4416876101e314b431540e987ce4b8c0748c5108ea3b7c0cf8f71003103a61f38d6708561f3c29681a9056e0c42072cefd20ee14b400c862d02260afc90740e3887a1ed4444401788ba26fc361863d21a23f6488d842f008a03bc1ed8017259503865928b330b7e333c33682ca812300ac5788b25003a20d499190b10dd200043a687ad094a2a0c95b92791e2a44dc599809107862b7c090832d17ae255c2d5866f21f615fc33e87eb086e23dc0018258812326fc374845d008a2c0417b83e71dfa39b423a806d156a265420083f907ee36e40bb82bd237501b609a8c7302cd01162f786c30c7a26648689041028a00e488d81050bae247a015c6e9003a000427d865700561e8c022802f00da11bc92f8ad5135600740008af70d86160c1f4887d17d2161c2fe406d8002007437484fb008a00bc01587a30cae074c52e8b77155611bc07a8af6805f1e2c017404580561e8c32b804500da11bc580406d9332434440383b525a5011601587a303a6299c5bb8ab501ea1c0c580402b89f61ba400e88350002395425290b10056160c1f4802f14f2011424192bf15aa497c4f2869312ae472a022cac113560fa42c190b109f61ba422e804500da21ec43e86930802144449f85cf10822124082831f05761b245558889089212bc88781bf15ee0ffc88d406d935620d43eb87ef1ace1344288893f0b9e0c8c33581af057631cc00c8aab1c9e0e5c2aa9364808b26ac41a8b1f24a63b646679009045a0244364891e805f0fa42c190b116c61fa46898f990d26146c2888515121224fc49485cf1b3e37bc4248231065d00ae00e8e55216213ec000874d137e2c9454192b70056255c19685ab0cfa0a0c33586e7115e23dc02893dd113e07a443983510f6d00ae592801d1caa00045418f1516664adc41a84a50cae00ac5e88f19209e21bc43887270e4a12d46a780d90326182c34591690592108402289110ada236480d402b937e13ec37487eb0fda1f2c071887110e60d440a98747156a126c2578be70ce1007600e8001005601b40178b251642)) (q (ReplayFast.packedGroup 6 0x27248dc406d8ca2467c027c5e50a3a1942024d383007e05448b48bab0ffa0d1c92e403d96662cb468187e11f1e26fc16f849905aa054a01ac72105a2452c0a9400d80022cb439092b715062a744df91890dd22f447c78ca10f5200f40068b371a763c5c3bb8bc3181e341c4428499038600d42d6891e801b1ebc5968a83256e3e3c2bd87210f5232843eb8a9d0dd220d40068acb00922b7c02789810b562c0435086d1043a1a12027c62312c21fe420883271ad21ae410d81310505012654e8a83165a4adc7c7857b0f5e20d40068acb0fae26fc22e87cb06a22ad422480490c9604d48dc80b3268e2e1a024c873165a1c843d48a831f1e26fc580804926b22bc47e888d080932c041a88ab5111a12d44df84fb0cae05440a9805714ce125c24c94210c8237e427c8e730d422d4a006c9bf001a3c144e7403d965a3e3c2bd87210f5232844df927305be2ccc442888719ea3f944de87d90386016c48f852b0182231a015cacb08ba26fc16a81ef0f95007632b879f0bca1e3c09e916905de0ba4435897103f200f2006c4091e35000600e883500020034015804904ea013c036807513562c4404b87750f1a021c053801315ee32fc40388371b1e217443d83e90d121a5c28880ce812f2c444d5800907d2383456090a501ba2b9c2e68077016e21ec5b08cb90d2e274a03ac001003a00340158049009e09d45b1878b0fd2344c0048c9b07d221f420e8075012e397462e851b0a222ae4566890900620cd455188490dda033a04bc3e90fd21e2c5b1827525d22b4c50980311bde21245548811101e0cd415d8b7280eb1fa443e841d07d21e2c5b1827509f61e8c4ba801300ea397428d85150a2213444848929066a367c424884304561bb440381051112033c60581bf154a276c30d40758fd230cc5098af510de37bc4248be918362044290406d906a494c0368b111db2077c65f8ae712ea2bda036c83524a609d45b1878b1a2601b434b86990012326c1f490a50a3601ac288890912760cd442b884915b21bb406780e0809f0124015800d003a000404b8109009e1e3403a86a10141013e08489ab012e003435086e9009209d4015801d000200241f48ac1183a031c3eb887b16c221f456a841d0062284c55592691082013c4244109801a025c374804904ea00ac00e883500022d8c3c587e91a26326c1f4887d186610740b88a130ad615e46f788490e96201c408880f063e0cd411289f91206158c2b0866b12f606bc15d80bb003249541348bb3089e4f3a04bc001003a003401580490dd201b44d588351db2025c3c68b8f15ee2c7c92986a1199e40245f486b10d9a04241ed829d0a7e1ef43e0873107d207c2084d2c116ee4faa04bc83524a621ec420857507d205c4932406d906a494c13a8b630f16344c0048c9b07d24994619817113ce21c42ba8ad91bde2124070804f9022203c19a90c116e50126015800d003a20d40008e55094a0fa4024806d012e29e45888ac11c1a429406e8ae70b9a0c8c05b887b0d2e013c8e540b78fae1fbc05b40dd962216140538039111243b4217817d07f2100443f887d0d2e1f5c05bd1cb035e031a053c6b119a2487a04bc06d0092000400e802b1caa0fa441a84a5001a2d8c3f48d1305723e6443e868b02e2107428a85111252025c182864318ba077c17c81050d820b1a04bc2b90e9a13ec6cf82a104623d845048a6f011b20b42258ede80db0124000801d005639541f4800d106a494c9cd81a71936383434b851500d624a449d806d163e28dc357406da14a38341f4880b10ae08c47978d9f23b6013e2e686430d824e3a024c02b001a007400086e90d42013c37483e9106a129402489ab1582307463980c70fae2d8443d887d15aa05c42b5806c80931ba472a83e9106a12943f48d131f32037443e81710ad615d4849884114da201c024806d93f220142b0806988ea4d7a027ce5507d220d49299265034e326c20e8171142615e44208e6f1db100ae006801d106a00043a689bf164a0bc404887af00562c6c852804f04ea01b457892df011a2c040348adf12ae345c049866b11f2240407a8097156a4b4c1a88cbd0e5e221c41d8466812f099409f8e3518e618da034c275214a26fc22e896d156a0d4470f90c10126169447c890911be029c565809710920cd403280691161025e22e87d70fda0cf419a8cfe811b190c85289bf0d762fb45d28ccd183e00e47ec81b7012619ac33e890913f60474424894b08ca0cd2036cb1b0f4625d42c28b01246250345f68885085e201c1da92d3011a4b2c19e865b00aa0f4c876819f039630da027c01d164a00ac58d90a5001a20d417889bf000208e454192b724f2013c57887ad25be190c191806d1602025c32791c309923cac28b80b715be0cb45eb8d1703c211b4209805c816f0c8c4df845d222a2ad41a890c1132a228437381930a221f2c726409795e22a0c3f28ba315a101b632190a5137e1aec5d28ccd183e06dc2d2866b12a227ec7ce869c809f007441a9279001a02440278b0119a22ebc5b68629105a0c5c76f404f803a003459280910b0a13ec41a9279256e2a0c01582391636000431c86bb17da43b41028f13085e2b7c8fa824321f500ae00e800d012220d4000802b00da13ec04b8be9009d025e35086e916020bdc3688bcb053a1a142ad8fe3033a16a422b404f89f6) (ReplayFast.packedGroup 6 0x2ad45c289f301822bc2038c7210ef21ea4650898100e1025e3908779137e0d5411580270fce0dc45ce8747032616ca038c7790e4214ac6c28b8506a2278c43a40358dd209d459687790e42328401980350c9601c459b8f171bd62752038c64b00da2bc406e88350f5e2cb439087790f5232840388b9d0e8e44dc3eb857b00e606bc15d86c9012e02d455a8889051e0a1c2209191159501ce4df86230cfa258408e807280e320d43d78b2d0e421de44df82250456025c2d2867d00e2237c45e806709762eb443a8ea9019615c43a140978692223415d86c9156a22245c883cd04c210bc3fd93a480e308cc1158b2d0e4226fc311867d12c222f43fc88750a060472036c88d0ca2467c2a940358dd209d459687790e42328401989bf160200d459b8f1713aa2f0c44281c30b0100d658087af165a1c843bc87a9194209d43748835006a1a840308c1326b22bc49b7863d0fb6188c33e82b512c223dc0368a430c2208ac03887470af601ce8c187f880db3644441832480c3195c7b392e5237100d658090d10d8626642f7842f100e2d747b3863f1ee500ce59689bf24e62ccc16f8885110e132435881c3115224640198b0105ee18aa019c7a90cfa23dc4cc824f0a5500360068033000241148c48bd3012e1ebc374806100da40e4650908d14fe08c401a90d718d6031c0b7403580021ba48c4800d012e1ebc0198bd300c201b481c8a7f001247ec01a90e300e61a84071c6d114120a7415e844b0ab64c32039c64b207229fc1188f8f096a1c8483f87d7001247ec822918917a6160c17a81af05761b248f18959222a08f45c38b0d19f645a40ce40358462423439087a9207200248fd904517a61ba404a86a1006a18d46e480fc806b08c47c784b50e4241fc3eb8bd30c1603646a788a106f200d48f18401100e0e5c8e8406da08a2ca453d87e91a2608c484980431102134485880e3005d0186000904523122f4c004806100da01cc0848a6d14de187420a839105e904263259045001208c468186f30fae2adc30e82f5035e0aec8dc8aa1016f02cc9a48b8680e7423439087a9194220d482286e9016e08c403986350cb2372417a80fd159e077452b40fd8e42133c1df8146816f41145398a6f130231ac4ff866b17922512039c0090462340c37987d7156e2b3c04a86a1183a087434293490ed901b656b8a7b064231aa030d04523122f4c374888d00e6018439087a9211a02dc8dc806d0f5602d43eb8b3b10f62e7443e8183110208ac1b389f0816f192c82281af03f21b644ff87190b061a8205ac88d2372218c43285dd09e50186039845d106a46245e9800914f62b0c1188f2f00c21a841754073906a46245e980090dd201cc39087a9016a29b45398095016e29c4070c63d099d02d68c48bd300e6423439087a9111a117441a80090f5e08c468187d702122aec07087ab15c244dc05a86a101f902d611890450b0613442888429120a153405a8ffc81c308c47c7908d208a002427d80e10b060bd426885150d9224b449488890582308c0dd88bd0cf1042668187d7111a46245e98009012a1a8407087ab006e03f660e821d23721a1443286d309e5038605b8036812b1c842f7887506ae1282039c45d106a41140048a7b15862be411890931e5e01843508c1d016e46e457484bf226e372415885110a2a1f5c48288cd023a02cc11183331a9e02ec64a80de80c306540a74033812e0034000918921ca262c5cf8a9514d2423463b8fcb00e62a1c0198a8d0c9601845448095018e037635086d11395031e4cf8e3d09a1025654487a91f9629a463b898b0f5e03045428519012a4c5c613939907be1b244a440c18c9604d40e3918b003101863258001152a2e7c8c4888d009e01843d5896f262e132440389d1232607343154033950e1ea47e58a6918ee262c0198a89130227fc0c1841927322cec43f842f0d161a5410e848b20ae01fa019ca870f5220d4534898b0dd222340198e53151603f4269863d150a1f6c0aa8967149900ce543898b016e43442f7887500662a144b78d8d06ba0d6c4534033885e223422e837b02a2247c5268641006502de44686a1183a422404586d30cfe0062039c00d00022e7c8c48a950f523f2c5348c77211a262c87280970f5e0f6c9498a8500e601845448bb325aa10cc1c89399129101863258135237229a44c586e900021174446806d0f56394c54589d11f4e2934030818316764e5403f406d911a01b2039c3db001a000454a8a69231231dc8468b9f1316439404b87af0dd22a340398a8926222ecc226843319b62202039ca6925262a143d48fcb106a1ba40398f8f096a02dc7298a8b09a618f484287db0d42259c6338a4c816f22345349293150a262c32b80c1149a015c3209421099237e445b86a101431ac48444073a5262a143d48fcb18ee20d4374822900e62a2c269863d1b0a1f6c13b899c80e722347e5908d131602dc43a80c1149a190403980a113fe1d04207887c818322349c1816902a102de2f785f10be61a843b3908911362f3a050c87306be306c45386230dce37e449d87670a9e12aa04bc00d00021ba40508096814f13442a188fb279502860478d79231241fc4c389e714f9025e0478001152a2a5c5348fd72412221453a824b048e45fc4ee887d1726221c1ee82b2809f19448b486ab0ffa0d1c02780758316)))) (q (q (q (ReplayFast.packedGroup 6 0xdec07087af00e23d745c282ab0992128c68285f914ce0cdc06180cd01923e1409b83ed0802076c217883080e317d403840e1965a1ea433e88f70c4624ec59992731b8208546424095965a1c84754887515960d4455a83cd089239247709191181a090c08b92090032201c939807382e612d4a0f8b5480671de465087210f522c6c4df88351602004c70c8bed166600bc2f785f10be600cc5658a0f007a2ad46c683e513fa361201ec45d06f62ea4345831926c900ce3bc8ca10e421ea44df8e0311361d9c1158bc10e8e15ec039402f8e4221d48208357005d00ae0008b2d0ef2001c65087210f522c6c54e89bf08ba20d454192b717a208e492593710fae15ec3e5887306a20d541ab8ab5005e00f40158a0f26ca1a9c245402b937e11742bd87cb06ae21cc35b8bdb1182126c0158152805f26fc5808013148a306c453400d885e0682003c6e90002003413a8033000e2cf48728bd3005e0384053809521ad038639090450fd2344c6038bef10fa2eb4115819714a605c204ac02f0dd22cf45e989e7001247ec81c8b2f00961a840718b3d001247ec3748bd313ce40e4597872121c601d420e8dff1bfa21fc43e91e310e6010c3eb8147044a18d418e863d04ba080422c8b5126ea158c079828480eb40e48468721208a0bd4268851501fa168443a8fd109aa0472025cb3d0e421ea400491fb208a2f4c04a858311e6012c17a402f8dd22cf45e989e7001247ec822827516522c9c5b187e91a26435c43e8197005e22046198a130ad637bc4248807066a27e448185630ac225ec23a8d89017500be5948d13167a1fa443e819716c6435c00491fb208a2f4c13a86e9216200bc08180450a36144457c8909066a210c082804b835e1b2415d895923c6189c5c3400780660034000804b000e1de45e98074817b46e451640758ef220d413a86e900ea1a840538a890012279c55b8ad9183a283c34286b10da622243e98018814f1de4650908d0e4205e405381b708764e641c1846a814f1de439087a919420bd404984191212189443f40758ef21c843d48ca1211a05e43748125018e2a2455b89e7012a160c56c8acf13fe06bc36482bb237243b45508a2d170d001e025803300022a5456b8415135e1ba40048ca7208a2d846358ac3164e1f5c3f9868b000e220460e818323720d0a003c001152a2b5c20a8ca7164e00245618b61135e20d40538af90c96001c9cf873f018228745564007a08a26bc5b087f30b0614cc46f800712d2145428884151e52329c00486f30456261445e8391087221d465b8357023a1b1c03a40a7a08a2d843f985830a66237c00389690a2a144420a8f29194e002436185ef10ea0d5c08e8075910a4b740b285fd0a8a19e2025c0750ef2029c0068349111a20d401986e9000207cc5e981310d4202f4025800902121c8455d80e11571012e3bc872102f21ea4650908d03e60d2444688350dd22a2c54684d30c7a420c6c287db100e090c33582f5133a24f40c1804b0ba62cec28783f1096e178c2ee807f02722a144eb838482730f345d5817f091904c63bc872102f21ea41a4888d024a04c42c1809513fe06bc36482bb237222242178139006e03d409fc3f10d8a178c6ee41398692223455d8aa5079a28b45f98492826304943bc87210f5207cc5458a870226037454683ef149a03d409c813113fd04e6325869510fe10040c9818f039a09ea098c349111a06bc36491b911121b142228a2d15090496092840f0a3d049664887790e421ea484689ff11222642089c63d210901d6053800d069222340198001152a002403a8ac30d42042660e8a0f23721a14012870d0da6156c17e40758066000454a80a7001a01d40f9939e80eb002456180dd14be160c82289af0f5e117441a86e903e62ba462c864915f2192c07a8075021221ec349853309a2239c4bd826727ba18141128261155904263f9873b09a24f744bd407580122b0c4d78cb100ea145207ac64b16761ab40ff8425039a216a03ac0dd135e0d2444680f510ea22f411580270e8e036425a93490c161b14355807481eb26bc1a8811d155a44dc112826081bb223406e40f18c962e0407840dd968a06148c940cb8cae17947b38553180606e430585b720ca06c427c40a78066023c0008d79111a003437480cb0c96029c3bc887b0d162f4c8bf8b9d175a21f425a82d702e210040cb860b168a3a84200877905ea1b246df888920c2155a053c00d069200cc00089af152a2c9c06e8001164e2a544d780cb0c9600341a480331af2223437489e7034e1dd49cf868b16f20ce4403883317260bcc33480a6819700cc04780011af21ba4065877910f62f4c5ce8bad10fa0b5c0b887790f52213404a89e715f5032e0068349006600044d78a95164e2be406e86c30072032a06ec08f0dd2279c82281a710fa1dd49cf817116f215bc4038b92819735e42f780a7811e00248208875208a069c2c183570d26029a05ec6a10da2269401a40718e421de44df86230cfa258408e8875230622f41158125173900d632584e88067000459687210ef22a744df800d04ea1ba465087a9006600d456f8071166e3c5c5e18c0f110a070c21b87290b5901c656f87af153a26fc41a809700e22c0406586a10da22ffc05e40cb95be1ebc39087790f52328454e89bf0b5619f404988bd120221d407a835106ae) (ReplayFast.packedGroup 6 0x1de43908179211a01ac49d851b1202145446682f5057613440048ca10f521b0468b8885111236fc56c8ab71542201c21781bb055a43b400780c9026229bc5078a2d07f2415c2168a08801f002455b8aa110ea03cc08e8a0f092e3acc09940038022000c007877900121c840bc800117a6001c84687a91f9601cc70682f50a2a146c035853309a21b040db8e05119a23dc4988901127622246df82ad037e06ec03a860d01b6032401b81311eba03f412a808f1b0a45fc25184d909fa190c37e41318bea1a3c2a6867481fb22242178108819321cc6a780c911ad036e003877900022f4c3908179001242343d48fcb00e6383417a86c1036e381444481bf00ea18342178515126223dc22e8875023a03cc06d82750c22361426693f322fe023c084803681b722242178bd3106a036c07e8109941e41a4080c6a70ff6122a07ec08f20fe11ea079c68f0eb5036e28a811d1afa3d84769913714a2191c4a340759b7e222422e883500262ea437e868f00a6364c57d8aa51576283c01e40738ef23f2c84680090e4205e44f38abf162a018c03a8dfd10ea0bd428d84d1035e0aec48091b915520ab46158449019229dc1e68a2d1c9201cc00c40c984623b247c793dd093a1d5203ac77900122afc390817906a22aa403a841d0b0621fc507868b21f2282203ac3511552002455f84491f9642343bc845d106a0bd428a851b035e047448491b9092e0ccc6c4811522120e8437f8a7680c71c843bc801315ea01d40a388731bf9003e00880030ef21c84003817900022f4c22e8835152242343d48fcb001e21cc069860d00c63eac34c8a871ad6069c43f84010312063c06d8a0f23a2401c54290c10dce169406488ed124e3d7413a82350e8e127425e85f90c8602ec3dd80e38ac61ac423140c9950a21cc534896f049a0e3425180c90bf1036e34c86b70bea19d46c786fb0a9a190c2e840d38ef21c843d4908d152205e40428a05151a363c17a806b036e1f6c4a08fe0801f001c54880030ef200045e9801108ba003c0318fab0d322a1c0d3887f0802432450783f90e2611d45b680cd8ac2118a031ca910ef21c840bc82f50d82380c4428a871fae4234548877905ea2714702887f150a1a2c58380519412283c87c400f95221de43908179010a28145468d8f18360bd2001c0110002001c41a8a9500562c4c028800f273e19348c48009158621cc001803900ba423c556405d879a11246da84e11c91000e0008007106a2a54015860d208a26bc5898e5d1c1a14cc0288515001e1dd48c4834900063d74004879309a210a447d851112ca23d422e82570552018c36f805c80c721bc3ef87c3094e018a02ecac3135e144448d88d310e620d4145898d196e2c9c2178447141e0e3406481010c8e2ff409183f908025042001c6b7117a000c3238180801f26bc72e90451c1a145449488cd09a223642888965120a23d429980091586183422e8835001e29ec02e80cd0b362ab41e68449222a392452f9109092e191c07785f901863e1409b840103b620c2066d045135e39747068533001214444b284d111b201747ae842911f621bc15480cd0dbe1f7c6968fe900c6140c06940cda08a26bc72e8e0d0a660024288896509a2236402e8f5d11ea241428a88cd1252003c12b891b11a621cc437828b131a32dc223838d019204042fc8647093e3c8c5fe8743024621e41b9405d8d6e36ec66b85f70d1e00e440f859f25ba2b8a007c87310de08c4914800f1ffa41fc6a789951e5e1b7c02e887911ae191c79140518002001c41a8a95005601445894093a76a096c0ab405180a246244d780091cba38348228ac30a2a024c43a8d790e6a01c643d8da50d160baa028c9af08ba20d40048e5d1c1a4114561851109a214544b2805114f601c404988751af21c8c4bd8a0f0dbe02a435886bf08c632dc2ad859b26ca2ab2054c88521da201c05d85630faa118c15e8b6c812726bc1a8811d155a125c1e684491c9101c635b8cd70d1e1b7c48740519cba41147068515125214444b2890511ea22b426882312452003c7fe8f2f11421b7c1a8887512f6036c42a80338c860142015c9af162648bc0098af91b1e397482280390a2a1344494802910de21cc2f889db0456000c1b8802b0f22251c25e8f2310f21d22015c8731b1e411472e84d113b608ac1b885ef10de146c4b48039077e0ac47f486df10f21702014cc1b2659004622e8835000e000454e8b2d16361de439087a9194200ac019860d012a21cc8c180cd07b600a40388ab52182169431180931eba24ec48082a901521ebc507801122fe12742fc80c301920dcc0d08401085e401c1fd80bb057a158c5b6846280231de439087a9194221cc860862312c216947ae8915119e460c4df87f900ce2eb42bb842106e6030c46b80110c8e128c6b286f7182a03860918883034102a6599927305be128c6454071965a0f342248ee12322303472480a916da090c08b927b2412006493985ff02e500a63bc8873230609d465087210f522c6c6e086b717b601c40db8e05037e2ad41e691152322299c19b82430276449c7e786fd1b0a141401440cd965a1de404a88732306328439087a916362b2c70185a50126237c48080cd156a4b2c5108d6122862f6c12882c4819b2cb43bc87210f52328458d8e03012624042d2809510e6460c3068275106a)) (q (ReplayFast.packedGroup 6 0x22140e186b1000a2c7c217800915820fa4325802f0206160c85891cb0606354c3ae402f8d421acc322855b1bb900ae5e18b25110a070c1f489ab017232fc70685cb2396006e28a9011060624c43c0400b80062a4c00d8b750f5e000c0158af700362b5400586e9164a20d40008b1d152626ac6358b610afa00244c28f4f1302453c373866b123224dc4a188e10fee01946b482d90d3607b49ee864113d500ae001801b15262dd40018b2515260024560801b15aa31ac5b0857d0fae1a2c3d7800b0c96497c41a89ab0c3a285c01d82d915560de409a80c101b246e43058fe30f99006e0018001003600ac017884e806f154c8cf8060805f000c5928a930012006c0158af70bde1b0c0058001163a26ac442881b103a43440898ae703e629e40178aab24d236341d98874805f10bc57b888d08ba0dec0a8891f07fe306a015c01b00062c94000802b246635e458f808f005d00d60478583034e3fbc3de86930a2a1524334811d10e900be442887b0cca1ef2015c00b0002000c58e802b231201b499c402b8036002c4468003164a000458e8a93135600242c18ac11fe2013c573802b0d92009c55592690d7a3b8c373867d11da00bc2fb88750b2e472c3498b8310f602fc06283750ea6402c109402f87ca094c4418388804f03d43258135237202cc013402b911a013c57380f5163a22148768889100e10bc0138aab00520c7c1a08349068e14b453c91691e9a093444b8a5c8053223409f4027911a013c07a864b026a2e1c05a8a2d0f55006e005888d0006000458e8a930d42003400d9189267201848448b1f0d6236fa00dc6a1111a2c940048ac1002248cc91f80a111090046507810906da0092006c6a1111a192c01a86d10e321c547a6908903fe17745fc84f50362182a005c003164a2a4c588800b15aa09140018b250016497c56a8b11106a000454989ab001a004c90f8af70b8a31ac43e86e3197e004434b859307621f5c50b82d9100e2b045558d6906f202cc1118a0f13460364167400d95aa2c44592887f00221a2c2c983b115820144555400b80062c44592883500022c7454989ab0016487c57b8cbf2466204c0048ac1111210bc08485ef0161002e0018b11164a000458e800b0eea462499c834900360ff400686b7030100360018b2500022c74588800b0eea462499c801b01722a4c0048ac114ba1e1c30689ab00220034007886f10e21d3c55590d50e0e0e3200dc64d069201541e9886102860834049400d80062c445928001163a2a4c0048ac10202283c0079193155649a443a84db164a383405c86bd21821b9c2d291cb119623b47ae8697046e21ec45080c301be191c6b28123001a0fe2005c45d00062c9441a8001163a2a4c4d58e0d0172002c6dd86b70d1e36941c78dc1103a285c2bb897d0df6191c0e2400b80062c940008b1d01722a4c0048ac10c1a117441a89ab00220404507800f2326401c555926900161af4860872b0e5a1b9c3b380bb01c602a2008cb2524662c7c04788850d820b6a007c101141e4d92005c003164a000458e8a93155649a4005841b10fa0b644ca400b964a21d405c86bd218216947ae866b11c21b9c47688cb1c1a472c4d9869710f615dc00582371142030c06f85f90c8e128c37b8d6501c21d5a005c58d049a0a0437d86f7071a04b40f5400786a21c8428a851b117a240411588e88007001c0008003167a33dc8728bd300162cb45948e5d0012411470687e91a26006c85291fb10fa1a2c2008615164e003c504922f21c6004c01c82b1005221bc1df400f814a0bcc15e8cb701ee0aec556400b8002000c59e800717a6439467b87210f5232840058fcd1a2e19ac33e88f7001e32a459b88851e3a221c58786830d6248c496984370b5a104c77486111d9648d2007d0451c1a27fa005c0070006000459e8ca10e421ea48728cf708ba002c6548b37110a221c9b786c10cd6188c4818933001e0f6c48f83511a0e21d41899384801f001c0008003167a1c843d48ca119ee43940058ca9110a1b042d286bb246236ec59b8b0f110e492c8fd8275012a10f4514400b967a328439087a917a633dc8468009208a383481c91fb05ea0aec8f1800b21c6004c0a387db077d002e59e86c1256222245e9911523d225e488389471f2e1a2c347804d03ca2822001c007000220d4001800b165a2a540158b2d15ae10544d78b131cba21fc19086990762261453d8aad208a345c2178439099645e465b8d6d14bd002e001800700021de45e987790e42002c54e8a91151205e468b93a105e9002e3bc8ca10e421ea441a800f16362b7c68b86e70022002c580802f1c3217c42f980970ecd00463bc8ca10e421ea468b866b12061b9c4a1867d00ca019c20981e7013208c46818f8f06e21fe408e84991789002e3bc8ca10e421ea468b86e71196002c208823323061ae482783571fb635a2005c77919421c843d48d170dce232c2888bad275a004400580df004d0046533860d0ef2328439087a90dce232c33e801110e6235c6a78037086e221c1ca81a0806f2ad46a68b848023144443a835106ae047455a8a07097234142b884c90955003e3bc87210f5220d40bc908d00220bd40db800f0026018c3608d170dfa2b3c3ed8052801f20d400780119c1a1074569887f014e08c4021400f8ef21c840bc82f5001e2b4c21d8984801f) (ReplayFast.packedGroup 6 0x112404e8057023a160c28a409d911a45a41a38423169902660018aff0bde00ec06e8553012f299404ad0a915dd015e24b8057226e2bba02bc88d0cae42242f2808b25ca00fc73981ff2372015c4d8932e812717bc3908a9b1d522b22046c003167200ec54d86a1002213fa011c00300761ba454d8b23167226ec011802680a7223432586a10da22e3c274826d1795009e4f38b30804700ec0018a9b16462ce44dd80531256008c93183e7011a11d402e8a8110fa10046dc887b0126009c32586930d2a134483e897b01763bf421f87631dbe09ba049c64b026a2e1c6398ede80bb0f9c325805d01ca14b43d1862b0ec203a2046cb3515362ce402fd0b31591009e1f3864b0d421b443598b8f17961a142ad8fe30bd2182c90e819c8047014c01d864b00062a6c446805f011a2b2407a802707ce047c4108022804f2c8c0468ac9167224ac5958027156621ec3d78b3913761a4c34a8006811b426c59c40538076192c0018a9b16462ce43eb87e9166a223402f808d07ce047c41080091592008e6b38023072e4a4429686c500a645a423f8718811b00ec0018b3916461fa459a805f0fe61fd454d808d0126009c55983db16561ebc5918b391376160c003c6bd06a21c840034093a5362ce2046cb2316561c8459c87e9166a1fcc3fa87af13761a540048ac9004e2acc1a886bd000f001c43a405f911a192c35086d100561c6434292f90c5900ee0018b2300762b7454d8b3900be01ee5b18b34804b04045078eb320ae0fe403f81ab0c8a00942b185610dc9017e01d800316722b7458c8a9b164626ec02f9221009a2cac57f922111262b7458c8b39197e2fb475e88071ba22b245b087d70c2e4c6a02fc03b1126000c59c931316322a6c02f8b39001228cc5648b3115ba2ce4786807b010f1f5c5b0407b9042359c3e680d11f4a159a02fc00316722b7454d8b23165611f402f8071a6362d8202fca9b15ba2ce44dd804d0d621adc50790d90d09013668b80b9111601d4373403b800600ec910804d00e2498c7be932300e62b2461c926324422c6403d8889110a43b4217805e80f72ce45918b350fd21a3c0ae405f900e200402f85850f92067c6044075a08a39741bf40739a6622245ab8ab280e3000c01d8a9b009a01c49108885100e2ce458c8aff00d62b2454d806d00ca2cc43ba8b23137612040d78d8d1566473c03d8a810f2a0b74577407195fe2c645918b2b00ce11cc564922116322ce44dd8065111210bc7068042809b000c01d8aff16322a6c591804d166a11f40388cc1166101c657f922100e22c62031c44923a236e41fb817b010605f415e8c7300c60a72038cb39166a1fa46d2887b0d1621f4200904513763974706851107b611740678889007222145f490ed156610bc48f880723a206bc76f817d0c8a018e00c8dd31cf50136001803b15fe488458c8b23009a01ac5648b391646397454d8aff00da01945988d1f1376383426880631566473c9388a8080db2ce43eb931b052a208434785ef0f9a14fc338406b9a6608e48e78ab2809b2a6c59c8b2b08fa013403280679c322cc2032c87b1b4a1a2c008404d96721fcc3fa931b13763834268804d15661af405c8d8d0cd50136706844900871f7c1ed845d009a042201dc0030076498c0218775010e4c8a021c003164600ec59a92631536019c54080431e2a2cc2021cb39166a1fa458c804315920234032406796462c64931804315922ce459a87e900ce2cc404f8ccf0d62334465d8aee80cf2ce43f48b1900ba019643d8da50d16282202ec263105a112c15e909c80872ce48598b348077000c591804300762d2c540403b80062c8c021803b16562c640288ac900ba2cc454d91cf15662ce44dd90451cba383426880639c0a120444288870d7e306202ec77510423c2c0158c451696449423a802315020d2483b8a3d065646ea028c00308ed00ee58c8a9b0ef61df45778a810c9a00ec598847d15de2ce44dd90451cba383428880b91b7e450c360805d0dce110c559403b95362ce401d807108f900ee3bd8b3900122b2401586b716721a3c4dd87f30fea20d4706800b0075013e8848b8122e1013635b80b90072013201dc0b9007200ea021c00316322c8c0218b2b009e4c6c598805100062c8c54d8b391ad636943458fe9044a08c454087a114760274131825f16da1a1414e8c3702f64bba028c00315360a2459c404f80062c8c0218b2b16322ce4028802b1b4a2c6459c868f10423c343eb804f0166359c1cb8cdf00a747442dc87731c6a47548dd84750c1d0146001847c809f0d243d0810c80872c6459c874d00864c6c5988f7b1b4a1c846b5868b1b7e1ac49bc829c80872c6454d8b3908fa00ac0218da4809b1adc44487f30fea1a3c035800b12761b9c70281bb02621d6a021cb390fae2c64347874d10fe10041058ab3089244548e88db907ee35dc15e883104e20e848eb81152372199c00c403b9112014c20286e68057042450784750db60332005c7f517ed000e0018b251526000458e800b1642002456083e9167a26ac64b8005110a2c7c358802b162200ec56a92bf12ae2d8434587ef018e1acc44086450d0a158c4a2804302fa120c11285c680772c745908b3d192e00ac5888b25110a1ac40028b1f178610bc0048ac100762bdc83d802e80772c745908b3d192e00ac5888bc3164a))) (q (q (ReplayFast.packedGroup 6 0x2a6c53283bd15022ce400a83a300822d1c02b800906d10036015801500a6016c54a8a9d131600541d18041168e0f8c0068a9300ae04941b4405b802a00ac029804107462d1c1f1805709bd014e3b88040809f010462584a9077500ae0158b191536005402083a3164601f453283bd07722a0456e8053010601845778071009e464402d820700f62cc2038cb390d1e4a6a030c7a500c219340f18ba10c56176c0384083829211cc4ef40539536005453283b915ba0ef45408b39008200245648449009e014c0a486db0aba464c353829c80fb0e8c7748d050b6a01f4828866080fb3ba468285b516da01f47ff839d150101f6087911516122b22030c4e109ca2eac0a4402b802a03b422e8061005601f44c58a9d15222c1c1c38c0080fb005403083e301da01041d183c114ba297c3bc84df00b6112402791910292090c6428a6100f746e42af8c4f084a014a038c1170cc100ae00a80ed08ba01041bd807113162a4c54e8b9f10122a4454a8179017201ec543802d00562a5a03dcfab1c060bd2038c061002a03b41e08a5d14ce297c3908779179a137c015808e80c300540768041074615a202dc11700f901662f28aa680a7112488a829e80a31adc347873917b500b68a18dbf0e66321200ac015000e1dd4001803b15362c8c59c805115ba0024564805900a62a043ca8aef00e2179432b8f91104240bc7f992910e0209ac5209169167600b4304816a80b326ec0308b3880a7000c59c8a9b00a2022c56e40518076000c5918b39111a01ec07f91cf15660144564805b01ba01640298a6515fe21ec07c868b22360a4431f407b911a2a0400e879515dd009e6ba8022802b000c54d8b3913760054013806195ba37444c4402780062ce454d800716560024564803b16461dec577877d15021c844dd888d1ece201c0308b31006a009a030c5530fae2ce41768060802b00ec001800716462cac3bd8aef0efa2a043ba8a9b167211cc564800b2626296459c931315ba2a6c540865708e62b2459589bb0126026457f86c30142015404b8b608017195c4f4400780062a6c5918b39000e2b7403d800700062ce456e8a9b1376020c005874d00062ce45918a9b000e2b74989883500122b2401d801515fe02745408b610fae4c6c3ef882101321f3494887011fc645a4051860b0c6a049a051c0d919b90276001800716722a6c56e800b0117270403840158c960f9c05581350406005400c8c6907b1002e001800715ba2a6c59c89bb0106000c00389bb16722c8c54d8add2626002404e808b15fe2cac564803b01321b0c5b0887f0d2a002a050d0cd1671025e2f280990fae025c0518455177a10d430584c1098a1594867817701ad025e3d285e50fae46ac8dc8019012e060c005c00b1079021e04380a108aa042c0fb8f6d1d6607441cb88530e2d02868dc80bd00321f3404b8fe30c75025e948883e80ab17943d28055157a2dbc7488b7e812b2bfc04c85ef0d862cac05080950cb2195c04b40a1a2d222143fe93aa812b2bfc04c85ef0d862cac0508a65012a1794825871f0332068c61e83f88143028405380bd0149029e22a810b03ee3db438c81d11d6502968dc80190bba1c7c38a81fd0b62313a050c5e5070242242da8abc81331a8404c409d80062ce49898e828133307450782e50d45022e0018b391536001c56e8009159200ec325808b026a2d843eb931b237202da049c64b026a46e405e852d24f6006431585af1731022e56e8b391376020e4e68ab280d311241008185079e48e202cc3e708ea192c8e780dd00d2016431691690232415a034c7a1069214b462b85e325b501665ef87190e2a07fc0fc85e30032464c952807e80af03c4224804f09d60522029c00300761a8454d83490f4211cc5648c1d12e23eec6f9886b100617741718475213e0062013c00d0d42022c8448553019607fc36984c500d201fa006c0530019008e1a483cd175630a402c839f091a114408d917a800f000c01d86e915362c8c59c89bb004e000c0118aff00762a6c5918b391376001c59a92630fd224ac02b805f10fa10740418ab302ba1a4c049408396722c8c59a87e901322a04118887d080226ec22491d107ee0adc0578083221e299404e856b13f201fc0b68c72813b1fa443e841d0bde24ac268809d10ea4f6c4bd409d8fd221c43a2409996722c8c59a87e9125626ec0188ab302ba1a4c34a80938a2202364cc8d8d0209017e3508c1d05ca31cc44e801880af000c59c8b231536008c003805f1669004635082e512b9001e3d7800315fe00ec54d8b23167220d444680070e9a0234361801100ae2b2402d801d1ca6024c5598e130bde4b5c59c887d083a24ac4dd84d112f603ec2f786c3133200e46c682cd0c41024e3a6888d106a2bfc0aa863f024d016e410888d06921e8440a886b045e2cea02bca9b1a662224559805b172d0046410888d16462ce43eb80ff027a2a0411880091592359c3e686c51e720c7c4108f210ee5001e01d800315362ce402b847315920044709800316462a6c5958057000e340c540400780062bfc01d8b2315361ebc4468b2b00ae11cc56480110d862ce449589bb0692026459d818303fe10940038495079a2aca008c6a10021015e0018b2316561c8457f803b15362ce43eb87f50fe6023436185ef0126026443a8a8104622ce44dd83511566) (ReplayFast.packedGroup 6 0x2c8432c89e700122cbc56384490096007c5b8802f0d62008a00fcaed158e11741bd91150892150457e86b10d964214016802f165d00360058a99001a00566258002801b002c007800300822a641e08a63009e2bf431e8aed01aa18d45b889c716522c843908877136e00342f7801517c6112443a836506c6002c846926502a6125c00f9374802b17bc3908ea8801b002c0078a9900060f0453182010082013c57e863d15da0e8c00a8449004a1ac45ad919313da0032012c0030082112431a800b15320f04531800f009e2bf431e8aed16e2008e35092b1110a0b944038edf003100560058a99001247ea007c015153a003c00dca670782000a00ac00b21ca002c0078003078247a2007c00f0036005455a8a9d18962a0c0058b2d166e0d44126838d01de1e0c78b88850eba1ac409792308037003c090845d002a0e9c005823900362a444d38f0916262c5c3408aa914ee45bc4428bc306a214944f781c3088637f43ae8b8b114a040c463401b8016006c4c58f47069a2a545428a9914d232fc4428bc3049a1b0435f84430cfa1b9c4988f870b96009442285110b9a1a645ea887e80370e9c0118027101a32fc00d4027955a29ec1a882491bfa149470290a51f5a32da00dc783101a2f0c44286c10d7e38341f485cb004a225400d8854804b1afc360880d0c861bc403b853b0cfa247c12689311089008e1d3800b165226dc5588a7f0f0e0d4412692990a4a37f42228443171619f43e286e7136622bc28882810066169a00ac00f001608e40018c4b152a2a6454391151891003e00780410005003e0058015001e2a4454a8a991892002c54c898b222a282c5434015801609d422e801515e201e493a4015965a002c59b877f16364b7c9de853b10b1003e005837b0242117467b800f002a002402891fb222a438c92886bb197e4ac44ac8039174e201c01e868b02f605f42b18dd3096648ac14e4015801633dc78b8859051a48c2007c0130c8601e422c400d8dae4d92005c0150082002c3a6800d001e2a6c56e8a3f1ffe0ee44038971150228e453291e108aa34f4564400f802a0034020882b00150036006800b002a01045a78107001e00769b48b3f1535003e00a8041001600345a7888d07460804900801d0cb20614729815b0ed603ac4b8801900fe17741a387510e3e396c157400d80161d3400a8041001a03b456e8a3f15360edc1dc8971150228e453291e11e6e10bc4da400d801a00540058041239e041c54d83bd14ca2c6459c837b07462c8c7af823100d62b2488a821f2322469457f882704d64dd403684ed00ca1da459887751fd1003600a800b0082473c6258a91153a041c1e483e308ba0e8c11c8a87222a087c8c891a5002609ac9ba84ed0636073c54987d1015a157414a8b891cdd002e0078023153600540128a6507722b741de8a81001a2bfc591800b15de07d400a83a3111a01041a4845115362ce48dc80091592112402187fb0051002e54d801514ca0ee456e888d077a2a041a48aff13762ce402083a3006e3d9c2a986570f4a002c598836906a6102c01383390d161a842c885ef0d8610bc1514027802a0e8c446804106921144013402580462a6c00a80251ffe2a040068aff001e0104591803f15de07d4011800d002a01040078a9b004a3ffc540803f0cb22ce49898add00122b2404a80a1010d0096007888d00462a6c59c8015008201a427f4023802a0e8c007802b078e223402083e3069211440068025151a293454e8a9513162a4c5cf880902f23f2c26b80490d621b0c36686a113fe42240c1884b16760b9405a8261050e008a024c6410dd2005441a8dbf152e00dc54584d30fb604ac6c9402b802a00ac04d83c51d3a0484012800d151a2a5400786e900820dec41a8a93101200fc54584d30c7a1f6c02486cb1f960ad201fc65900b21e945b786ad00a900ae007888d001a0094546802b0d621b0c3508f4c805700945498a95002a003c0908a9d001a2a34020837b00922a2c01f802b0d16180a024c63d00a500ae4468048804b003c00a83c118960eec012802b14bd010e2248162805700541e08c4b077600940208a5d0e421de41e0898314ce0e8c4468c4b0692114437484df13ce2f342248a610fae46e40144025911a0d2400a804116ba2d141008bab0bba19649eb871f1cb60fc2007c00d00862c6457f800f14ca2a6c00a8b2b00820ee456e8b3900122b2402d8066801f0484006804324422bfc58c8b2b153626ec59c801500822c8c390802b15de1dec2698b05184a201c026800f1ffe2a042918009159228b400a8041111243b42178024801f2c6400a804106f611741e5827504722b2429b800e809b01d4486402b9646488457f8b19153626ec59c802b009a2b72015cb230e422c6454d8b39002a0104015810704721df4564805b17762f3202dc45d06f6003c2f780f2808700340218a95106a2a4c54e898b01a5010e00a8c4b0782003400980ed0082016c0158a5714b6299c52f898314ba1aec390877911122f3421784df1b1e010c047405ba73e0f041bd806100b648fc0478d7917990186009923116022cb40298af080b71ebc41a800900b62b0c57c8ae918b2003a02dc01308ba0dec02d800f00a21804572405b80262aec89c8ab900a71f6c1cd402b8f4a050a006c015008200ac0068a9b0f72005402083a3168e)) (q (ReplayFast.packedGroup 5 0x2c8c8598ac90d42017c30a8b30801b0004004c00b24c5001601884fe80030004002800b00122a7459b800d074601045238c4b001e2bc45808b2517d2005c008809080130034020801300122a3400a800107c619640058a99020e1e64100898b000a01041d186e915261fa400d8e5315161eb43b581590c7a03bc1c98d130d1621f488d84011866443c49c830f0031006e549800107c60804005898b000a01041d1801b150e30348c8821f0d0e09ac8c99375098a15449ad401b800a00041d180410036002c64885ed0d2a1a4c32a85951122434200dc6a10caa1b4c2ec930a802b00140188a8700162a644c58a93126a06f46894009801a0104009800b0002001462580310102005400480110d862552004c00b001249945608ac506d601ba00ac00506f600240884013801a0e8c020800f800a00041f38a1a8003001400780410001003e0078a9d0026299c00283c10001004e0078b1b00162cdc0098af10f2e4b7c090800508ba429403b8015160248c45d28bed183e06d43e2401580163cdc88a92788027003c54e8005148e0032007c00f001a010400a808500260f8c4aa80048027003c00a808500162a64548898b001a0e8c22e812100262a2c6868c1f11121a5c34c81db036a170c3f88bc6802704840078015151a0214548898b001a0104009800b000a11743e887bb197e222401c868b100e3d142178b770472414c400803d07e6018a00ac00d00820014625803109be057c002800d0082312c01883c1148e003c22e801b0012264c00a401b8016270a00ac01322720b1c55c400f801e08e40068041189644741f1400f80160014006804100623cdc9fb896d06d24c8c50c92530012310c64d926525d22a6434b90a50dc24022006c001000b001454e801b000a2a7400a800500162cdc0078a9d0006013c580800d00823c5c00f8b2507a62cb43bf83db06fa2ccc83d8024801b00145658005001a2c045968b25153a0d4c0058b371e2e352c00fcb2d0efe14bc9b7400d801e002c0028b37165a12a47808ab4800b0014007800300822a5462583c114be12a457c89af0746003422e800b167a2c743f4802307b6007c0108ae917d20112010c4490cb2080454a89af0dd22d6406a8b7113ce21f459384011b72474401080e6803f1a8400f89af0dd2279c5934023800a2a540048ac2800b001400590e4800b00340018c4b000a008c013880d0016266487140278006010402b800e800b000c0208023189600341d180052072003c58f80258d42007e770801e8047002c0048be2803f307400cc2e5003100360058a99002a002c54c80030782298c020800d136e2ca400786e9167a) (ReplayFast.packedGroup 4 0xc0058b3500022b7454d8b3916c62c8a001c007001600040028a9d15122a6400183a30082011c74e83c71e6e2a345f48b6712ae260435886c30c462a4c49d86a10252215c5438a971dc21912003c00900164394002c0010776000a000c001001a001c0208a9b1672003c00e80051501003e00580070082003400783a30002080400891c90d0e087c8c88c0d232609ac9ba84c30aa24a1a008c001167200340038041000a2a6a007c001000e0104006800f2442004400e8a81006201cc56440118002003c57f800b1646001c020800d16320e8c54d845d0242004461c8cbf100e004c3d691c90ed21124606821f1b1213b49ba401386f626ec59c8275009a0f2a008c0011646001c020800d00160e8c59a8a9b16721d7c54091c905c24644606821f166209ac0449374801f000459c800b166a2c8c3f4800d1632001c020800f15de4c8c2e68011003a2a044b6809f10810046006800b000e01040008f37222a4722007c007008200049fb8f35003a2a02003c00b00022a6c4dd8b39001e001c598809f19e600d2003c00f00022ce40058b35000e395401d800d15364c8c5bb8ab3164642cc56487e900ba2bfc0ae86950d2626ec59c82930119003e0008b3900162cd401d800d1536)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312865 : (runProg 6 (evenMask 217) (s2312865,get4 s2312865 0) p2312865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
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
  intro h42 h58 h59 h61 h63 h64 h106 h122 h127 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312865 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2801 u114 114) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z784,Z3972,Z784,Z784⟩,Z1481,(R u122 (R u106 Z2159 106) 122)⟩,⟨⟨(R u7 Z285 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z976 u148 148),(R Z4045 u124 124),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1628,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z496,Z3524,Z496,Z496⟩,⟨(R u7 Z1126 7),(R Z4130 u126 126),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1803,Z2464⟩,⟨⟨(R Z628 u69 69),Z3902,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1333,(R u70 Z1938 70),Z2653⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z830 65),Z3990,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1505,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),Z3322,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4064,Z1004,Z1004⟩,(R u1 Z1653 1),(R u106 Z2356 106)⟩,⟨⟨Z527,Z3611,Z527,Z527⟩,⟨Z1168,(R Z4149 u114 114),Z1168,Z1168⟩,Z1831,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z670 70),Z3920,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1976 7),Z2680⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2880 u64 64) u184 184),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z897 u90 90) u114 114),Z4008,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,(R u63 Z1550 63),Z2233⟩,⟨⟨(R u1 Z376 1),Z3385,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),(R Z4083 u114 114),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u106 Z1721 106),(R u63 Z2392 63)⟩,⟨⟨Z555,Z3696,Z555,Z555⟩,Z1198,Z1857,Z2560⟩,⟨⟨(R u7 Z704 7),(R Z3936 u126 126),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,Z2016,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2903,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z929,Z4027,Z929,Z929⟩,Z1590,Z2276⟩,⟨⟨(R Z446 u42 42),Z3469,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u70 Z1091 70),Z4103,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1774,(R Z2431 u127 127)⟩,⟨⟨Z596,Z3817,Z596,Z596⟩,Z1237,Z1892,Z2626⟩,⟨⟨Z749,Z3954,Z749,Z749⟩,Z1434,Z2049,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2807,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z790,(R Z3976 u126 126),Z790,Z790⟩,Z1487,(R u122 (R u106 Z2163 106) 122)⟩,⟨⟨(R u7 Z293 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z983,(R Z4050 u90 90),Z983,Z983⟩,Z1633,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z504,Z3550,Z504,Z504⟩,⟨(R u71 Z1139 71),Z4135,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1812,Z2468⟩,⟨⟨(R u6 Z641 6),Z3906,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1946 70),Z2657⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2839,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z849,Z3996,Z849,Z849⟩,(R (R Z1530 u90 90) u126 126),Z2214⟩,⟨⟨Z315,Z3328,Z315,Z315⟩,⟨(R Z1025 u5 5),Z4069,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1659 1),(R u106 Z2362 106)⟩,⟨⟨Z532,Z3635,Z532,Z532⟩,⟨Z1176,Z4154,Z1176,Z1176⟩,Z1837,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z677 70),Z3924,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1378,(R u71 Z1991 71),(R (R Z2695 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2885 u64 64) u184 184),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z903,(R Z4012 u126 126),Z903,Z903⟩,Z1561,Z2243⟩,⟨⟨(R u1 Z383 1),Z3412,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,(R Z4087 u124 124),Z1057,Z1057⟩,Z1746,(R u63 Z2398 63)⟩,⟨⟨Z564,Z3706,Z564,Z564⟩,Z1207,Z1869,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3942,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,Z2023,Z2736⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2909,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z937,(R Z4032 u90 90),Z937,Z937⟩,(R (R Z1610 u64 64) u160 160),Z2281⟩,⟨⟨(R u106 Z454 106),Z3473,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u70 Z1099 70),Z4107,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1780,Z2435⟩,⟨⟨(R Z604 u5 5),Z3824,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1277,(R Z1903 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z758,Z3960,Z758,Z758⟩,(R (R Z1452 u61 61) u157 157),Z2060,Z2764⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z2815 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z800 1),Z3982,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1492,Z2181⟩,⟨⟨(R u7 Z297 7),(R (R (R Z3312 u124 124) u126 126) u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,(R Z4055 u90 90),Z995,Z995⟩,Z1637,Z2333⟩,⟨⟨Z512,Z3598,Z512,Z512⟩,⟨(R u71 Z1148 71),(R Z4140 u114 114),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1821 u164 164),Z2476⟩,⟨⟨(R u6 Z648 6),Z3910,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1353,(R u70 Z1951 70),Z2661⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2857 u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z860,Z4000,Z860,Z860⟩,Z1535,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3372,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4073,Z1034,Z1034⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨Z538,Z3645,Z538,Z538⟩,⟨Z1186,(R Z4159 u124 124),Z1186,Z1186⟩,Z1844,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z688 7),Z3928,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1382,(R u71 Z1999 71),Z2703⟩⟩,⟨⟨⟨Z163,Z2891,Z163,Z163⟩,⟨Z913,Z4018,Z913,Z913⟩,Z1566,Z2254⟩,⟨⟨(R u65 Z396 65),Z3422,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z4093,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1752,Z2409⟩,⟨⟨Z574,Z3746,Z574,Z574⟩,(R u57 Z1220 57),Z1879,Z2606⟩,⟨⟨(R u71 Z727 71),Z3946,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1409,Z2034,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2927 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z947,Z4036,Z947,Z947⟩,Z1620,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z477,Z3495,Z477,Z477⟩,⟨Z1105,(R Z4111 u126 126),Z1105,Z1105⟩,Z1789,Z2440⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1915 6),(R Z2645 u123 123)⟩,⟨⟨Z766,Z3964,Z766,Z766⟩,Z1457,(R u57 Z2078 57),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z2821 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z808 1),Z3986,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,(R Z4059 u90 90),Z1000,Z1000⟩,(R u1 Z1644 1),Z2345⟩,⟨⟨Z521,Z3606,Z521,Z521⟩,⟨(R u71 Z1155 71),(R Z4144 u124 124),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1825 u164 164),Z2484⟩,⟨⟨(R u70 Z661 70),Z3914,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1967 7),Z2665⟩⟩,⟨⟨⟨Z88,Z2862,Z88,Z88⟩,⟨Z870,Z4004,Z870,Z870⟩,(R u63 Z1543 63),Z2229⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3378,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4078,Z1041,Z1041⟩,Z1699,Z2387⟩,⟨⟨(R Z551 u140 140),Z3668,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1191,(R (R Z4165 u124 124) u126 126),Z1191,Z1191⟩,Z1849,Z2547⟩,⟨⟨(R u7 Z697 7),Z3932,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1387,(R u71 Z2004 71),Z2712⟩⟩,⟨⟨⟨Z189,Z2897,Z189,Z189⟩,⟨Z924,Z4023,Z924,Z924⟩,(R Z1585 u127 127),(R u106 Z2262 106)⟩,⟨⟨Z421,Z3441,Z421,Z421⟩,⟨(R u6 Z1076 6),Z4097,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1768,Z2415⟩,⟨⟨Z578,Z3757,Z578,Z578⟩,(R u57 Z1229 57),Z1884,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z735,Z3950,Z735,Z735⟩,(R (R Z1427 u90 90) u124 124),Z2042,Z2754⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3178,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z963,(R Z4041 u114 114),Z963,Z963⟩,Z1624,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z484,Z3505,Z484,Z484⟩,⟨(R u7 Z1118 7),Z4126,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1798,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z619,Z3898,Z619,Z619⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1923 6),Z2649⟩,⟨⟨Z775,Z3968,Z775,Z775⟩,(R (R Z1477 u89 89) u125 125),(R Z2086 u42 42),Z2777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2804 u114 114) u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z786,(R Z3973 u124 124),Z786,Z786⟩,Z1482,(R u122 (R u106 Z2160 106) 122)⟩,⟨⟨(R u7 Z286 7),(R u63 Z3231 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z977 u148 148),(R Z4046 u126 126),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1629,(R Z2324 u105 105)⟩,⟨⟨Z500,Z3545,Z500,Z500⟩,⟨(R u7 Z1127 7),Z4132,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1805,Z2465⟩,⟨⟨Z633,Z3903,Z633,Z633⟩,Z1334,(R u70 Z1940 70),Z2654⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3991,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1509,Z2201⟩,⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z4065,Z1013,Z1013⟩,(R u1 Z1655 1),Z2357⟩,⟨⟨Z528,Z3613,Z528,Z528⟩,⟨Z1170,(R (R Z4150 u114 114) u124 124),Z1170,Z1170⟩,Z1832,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z673 70),Z3921,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1375,(R u7 Z1977 7),Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2881 u64 64) u184 184),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,(R Z4009 u124 124),Z898,Z898⟩,(R u63 Z1552 63),Z2240⟩,⟨⟨(R u1 Z377 1),Z3386,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z4084,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u106 Z1724 106),(R u63 Z2394 63)⟩,⟨⟨Z556,Z3697,Z556,Z556⟩,Z1200,Z1860,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3939,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,Z2017,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2906,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z931,Z4028,Z931,Z931⟩,Z1593,Z2277⟩,⟨⟨(R Z447 u42 42),Z3470,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨(R u70 Z1093 70),Z4104,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1775,(R Z2432 u127 127)⟩,⟨⟨Z599,Z3818,Z599,Z599⟩,Z1270,Z1895,Z2627⟩,⟨⟨Z751,Z3955,Z751,Z751⟩,Z1439,Z2051,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z2808 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z792,Z3979,Z792,Z792⟩,Z1488,(R u106 (R Z2165 u105 105) 106)⟩,⟨⟨(R u7 Z294 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z984,(R Z4051 u90 90),Z984,Z984⟩,Z1634,Z2329⟩,⟨⟨Z506,Z3560,Z506,Z506⟩,⟨(R u71 Z1142 71),Z4136,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1813,Z2470⟩,⟨⟨(R u6 Z642 6),(R Z3907 u90 90),(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1947 70),Z2658⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2844,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z854,Z3997,Z854,Z854⟩,(R (R Z1532 u90 90) u126 126),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3351,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),(R Z4070 u114 114),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1661 u161 161),(R u106 Z2366 106)⟩,⟨⟨Z535,Z3641,Z535,Z535⟩,⟨Z1178,(R Z4155 u124 124),Z1178,Z1178⟩,Z1839,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z679 70),(R Z3925 u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1379,(R u71 Z1993 71),(R (R Z2697 u114 114) u124 124)⟩⟩,⟨⟨⟨Z141,Z2887,Z141,Z141⟩,⟨Z905,Z4015,Z905,Z905⟩,Z1562,(R u106 Z2250 106)⟩,⟨⟨(R u1 Z385 1),Z3413,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),(R Z4088 u126 126),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1748,(R u63 Z2399 63)⟩,⟨⟨Z565,Z3742,Z565,Z565⟩,Z1210,(R Z1874 u5 5),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z721 71),Z3943,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1400,Z2025,Z2742⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2910,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z939,Z4033,Z939,Z939⟩,(R (R Z1612 u64 64) u160 160),Z2283⟩,⟨⟨(R u106 Z460 106),Z3488,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u70 Z1100 70),Z4108,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1783,Z2436⟩,⟨⟨Z607,Z3825,Z607,Z607⟩,Z1280,Z1905,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z760,Z3961,Z760,Z760⟩,(R (R Z1453 u61 61) u157 157),Z2061,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z2817 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z802 1),(R Z3983 u90 90),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1493,Z2183⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3313 u124 124) u126 126) u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z996,(R (R Z4056 u90 90) u114 114),Z996,Z996⟩,Z1638,Z2337⟩,⟨⟨Z513,Z3599,Z513,Z513⟩,⟨(R u71 Z1150 71),Z4141,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1822 u164 164),Z2479⟩,⟨⟨(R u6 Z650 6),Z3911,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1354,Z1952,Z2662⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2858 u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z863,(R Z4001 u114 114),Z863,Z863⟩,(R u63 Z1538 63),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3373,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,(R Z4074 u124 124),Z1035,Z1035⟩,(R (R Z1687 u105 105) u113 113),Z2383⟩,⟨⟨Z543,Z3651,Z543,Z543⟩,⟨Z1187,(R Z4160 u126 126),Z1187,Z1187⟩,Z1846,Z2511⟩,⟨⟨(R u7 Z691 7),Z3929,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,(R u71 Z2000 71),Z2704⟩⟩,⟨⟨⟨Z164,Z2893,Z164,Z164⟩,⟨Z916,Z4019,Z916,Z916⟩,Z1571,Z2256⟩,⟨⟨(R u65 Z399 65),Z3424,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4094,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1754,Z2410⟩,⟨⟨Z575,Z3749,Z575,Z575⟩,(R u57 Z1223 57),Z1880,Z2610⟩,⟨⟨(R u71 Z729 71),(R Z3947 u90 90),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,Z2035,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2928 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,Z4038,Z950,Z950⟩,Z1621,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z478,Z3498,Z478,Z478⟩,⟨Z1110,Z4123,Z1110,Z1110⟩,Z1794,Z2446⟩,⟨⟨Z613,Z3895,Z613,Z613⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1918 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z768,(R Z3965 u114 114),Z768,Z768⟩,Z1462,(R u57 Z2080 57),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z2823 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z814 u145 145),Z3987,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1499,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,(R (R Z4060 u90 90) u124 124),Z1001,Z1001⟩,(R u1 Z1647 1),(R Z2351 u42 42)⟩,⟨⟨Z522,Z3608,Z522,Z522⟩,⟨(R u71 Z1156 71),(R Z4145 u126 126),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,Z2485⟩,⟨⟨(R u70 Z664 70),Z3915,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1968 7),Z2666⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z872,Z4005,Z872,Z872⟩,(R u63 Z1544 63),Z2230⟩,⟨⟨Z368,Z3380,Z368,Z368⟩,⟨Z1043,Z4080,Z1043,Z1043⟩,Z1705,(R u63 Z2388 63)⟩,⟨⟨(R Z552 u140 140),Z3670,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1193,Z1850,Z2548⟩,⟨⟨(R u7 Z700 7),(R Z3933 u124 124),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1388,Z2005,Z2713⟩⟩,⟨⟨⟨Z190,Z2899,Z190,Z190⟩,⟨Z925,Z4024,Z925,Z925⟩,(R Z1586 u127 127),(R u106 Z2264 106)⟩,⟨⟨Z424,Z3443,Z424,Z424⟩,⟨(R u6 Z1077 6),Z4098,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1769,Z2419⟩,⟨⟨Z579,Z3769,Z579,Z579⟩,(R u57 Z1231 57),Z1886,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z739,Z3951,Z739,Z739⟩,Z1428,Z2043,Z2755⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z972 u148 148),Z4042,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1625,Z2306⟩,⟨⟨Z490,Z3517,Z490,Z490⟩,⟨(R u7 Z1120 7),Z4127,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z622,Z3899,Z622,Z622⟩,Z1322,(R u6 Z1924 6),Z2650⟩,⟨⟨Z777,Z3969,Z777,Z777⟩,(R Z1478 u125 125),(R u122 (R u106 Z2155 106) 122),Z2782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2805 u114 114) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,(R Z3974 u124 124),Z787,Z787⟩,Z1485,(R u106 Z2161 106)⟩,⟨⟨(R u7 Z287 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z979,(R Z4048 u90 90),Z979,Z979⟩,Z1631,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z501,Z3546,Z501,Z501⟩,⟨(R u7 Z1129 7),(R Z4133 u114 114),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1806,Z2466⟩,⟨⟨(R u6 Z635 6),Z3904,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1336,(R u70 Z1941 70),Z2655⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2836,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z845,Z3992,Z845,Z845⟩,Z1510,Z2203⟩,⟨⟨(R u71 Z313 71),Z3325,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z4067,Z1019,Z1019⟩,(R u1 Z1656 1),Z2359⟩,⟨⟨Z529,Z3632,Z529,Z529⟩,⟨Z1172,(R (R Z4151 u114 114) u126 126),Z1172,Z1172⟩,Z1833,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z674 70),Z3922,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1376,(R u7 Z1978 7),Z2692⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2883 u64 64) u184 184),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z900,(R Z4010 u124 124),Z900,Z900⟩,(R u63 Z1553 63),Z2241⟩,⟨⟨(R u1 Z379 1),Z3388,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1054 u69 69),Z4085,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u106 Z1730 106),Z2395⟩,⟨⟨Z559,Z3701,Z559,Z559⟩,Z1202,Z1863,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z714 71),Z3940,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,Z2019,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2907,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z933,(R Z4029 u124 124),Z933,Z933⟩,Z1595,Z2278⟩,⟨⟨Z448,Z3471,Z448,Z448⟩,⟨(R u70 Z1095 70),Z4105,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1777,(R Z2433 u127 127)⟩,⟨⟨(R Z601 u5 5),Z3820,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1271,(R Z1900 u69 69),Z2630⟩,⟨⟨Z752,Z3956,Z752,Z752⟩,(R (R Z1450 u61 61) u157 157),Z2054,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z2811 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z795 1),Z3980,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,Z2170⟩,⟨⟨(R u7 Z295 7),Z3310,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,(R Z4053 u90 90),Z986,Z986⟩,Z1635,Z2331⟩,⟨⟨Z507,Z3582,Z507,Z507⟩,⟨(R u71 Z1144 71),(R Z4137 u124 124),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1814,Z2471⟩,⟨⟨(R u6 Z644 6),(R Z3908 u90 90),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1949 70),Z2659⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2845,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z856,Z3998,Z856,Z856⟩,(R (R Z1533 u90 90) u126 126),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3352,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z4071,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1670 65),(R u106 Z2368 106)⟩,⟨⟨Z536,Z3642,Z536,Z536⟩,⟨Z1181,(R Z4156 u126 126),Z1181,Z1181⟩,Z1841,(R u57 Z2503 57)⟩,⟨⟨Z682,(R Z3926 u114 114),Z682,Z682⟩,Z1380,(R u71 Z1994 71),(R (R Z2699 u114 114) u124 124)⟩⟩,⟨⟨⟨Z161,Z2888,Z161,Z161⟩,⟨Z907,(R Z4016 u90 90),Z907,Z907⟩,Z1563,(R u106 Z2251 106)⟩,⟨⟨(R u1 Z386 1),Z3415,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z4090,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1749,(R u63 Z2401 63)⟩,⟨⟨Z567,Z3743,Z567,Z567⟩,Z1212,(R Z1875 u5 5),Z2594⟩,⟨⟨(R u71 Z723 71),Z3944,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1406,Z2028,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2911,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z942,Z4034,Z942,Z942⟩,(R (R Z1613 u64 64) u160 160),Z2287⟩,⟨⟨(R Z468 u90 90),Z3489,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u70 Z1102 70),Z4109,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1784,Z2437⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,Z1281,(R u6 Z1912 6),(R Z2643 u113 113)⟩,⟨⟨Z761,Z3962,Z761,Z761⟩,(R (R Z1454 u61 61) u157 157),Z2063,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2819,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z804 1),(R Z3984 u90 90),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,Z2185⟩,⟨⟨(R u71 Z301 71),(R (R Z3315 u124 124) u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,(R Z4057 u90 90),Z998,Z998⟩,Z1639,Z2339⟩,⟨⟨Z516,Z3602,Z516,Z516⟩,⟨(R u71 Z1152 71),Z4142,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1823 u164 164),Z2482⟩,⟨⟨(R u6 Z651 6),Z3912,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1356,Z1958,Z2663⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2859,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z866,(R Z4002 u114 114),Z866,Z866⟩,Z1540,Z2223⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3375,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,(R Z4075 u126 126),Z1037,Z1037⟩,Z1693,Z2384⟩,⟨⟨Z544,Z3661,Z544,Z544⟩,⟨Z1189,(R Z4162 u124 124),Z1189,Z1189⟩,Z1847,Z2542⟩,⟨⟨(R u7 Z694 7),Z3930,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1385,(R u71 Z2002 71),Z2706⟩⟩,⟨⟨⟨Z187,Z2895,Z187,Z187⟩,⟨Z919,Z4020,Z919,Z919⟩,Z1572,Z2258⟩,⟨⟨(R u65 Z405 65),Z3425,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),(R Z4095 u114 114),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1760,Z2412⟩,⟨⟨Z576,Z3754,Z576,Z576⟩,(R u57 Z1225 57),Z1881,Z2613⟩,⟨⟨(R u71 Z730 71),(R Z3948 u90 90),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1424 u90 90) u124 124),Z2038,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z4039,Z951,Z951⟩,Z1622,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z480,Z3500,Z480,Z480⟩,⟨(R u7 Z1113 7),Z4124,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1795,Z2450⟩,⟨⟨Z616,Z3896,Z616,Z616⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1920 6),Z2647⟩,⟨⟨Z771,(R Z3966 u114 114),Z771,Z771⟩,Z1468,(R u57 Z2081 57),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z2824 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z821 65),Z3988,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,(R (R Z4061 u90 90) u126 126),Z1002,Z1002⟩,(R u1 Z1649 1),(R Z2354 u42 42)⟩,⟨⟨Z524,Z3609,Z524,Z524⟩,⟨Z1158,(R Z4147 u114 114),Z1158,Z1158⟩,Z1828,Z2486⟩,⟨⟨(R u70 Z667 70),Z3916,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1973 7),Z2667⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2865,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z895 u90 90) u114 114),Z4006,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,(R u63 Z1547 63),Z2231⟩,⟨⟨(R u1 Z370 1),Z3382,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4081,Z1045,Z1045⟩,(R Z1715 u42 42),Z2389⟩,⟨⟨(R Z553 u140 140),Z3689,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1194,Z1851,Z2551⟩,⟨⟨(R u7 Z701 7),(R Z3934 u124 124),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,Z2011,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2900,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z926,(R Z4025 u114 114),Z926,Z926⟩,Z1587,Z2267⟩,⟨⟨Z433,Z3445,Z433,Z433⟩,⟨(R u70 Z1086 70),(R Z4099 u124 124),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1772,Z2421⟩,⟨⟨Z580,Z3811,Z580,Z580⟩,(R u57 Z1232 57),Z1889,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z745,Z3952,Z745,Z745⟩,Z1430,Z2045,Z2756⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z973 u148 148),Z4043,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1626,Z2311⟩,⟨⟨Z493,Z3519,Z493,Z493⟩,⟨(R u7 Z1122 7),Z4128,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1800,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z625,Z3900,Z625,Z625⟩,Z1327,(R u6 Z1925 6),Z2651⟩,⟨⟨Z778,Z3970,Z778,Z778⟩,(R (R Z1479 u89 89) u125 125),(R u106 Z2156 106),Z2783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2806,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z789,(R Z3975 u126 126),Z789,Z789⟩,Z1486,(R u122 (R u106 Z2162 106) 122)⟩,⟨⟨(R u7 Z292 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z981,(R Z4049 u90 90),Z981,Z981⟩,Z1632,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z503,Z3547,Z503,Z503⟩,⟨(R u7 Z1130 7),Z4134,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1811,Z2467⟩,⟨⟨(R u6 Z638 6),Z3905,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1339,(R u70 Z1944 70),Z2656⟩⟩,⟨⟨⟨Z35,Z2838,Z35,Z35⟩,⟨Z847,Z3995,Z847,Z847⟩,(R (R Z1529 u90 90) u126 126),Z2205⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3327,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z4068,Z1022,Z1022⟩,(R u1 Z1658 1),(R u106 Z2360 106)⟩,⟨⟨Z530,Z3633,Z530,Z530⟩,⟨Z1174,Z4153,Z1174,Z1174⟩,Z1835,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z676 70),Z3923,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1377,(R u71 Z1988 71),(R (R Z2694 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2884 u64 64) u184 184),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,(R Z4011 u126 126),Z902,Z902⟩,Z1555,Z2242⟩,⟨⟨(R u1 Z382 1),Z3390,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1056 u69 69),Z4086,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1742 u114 114),(R u63 Z2396 63)⟩,⟨⟨Z560,Z3703,Z560,Z560⟩,Z1204,Z1866,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z3941,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,Z2022,Z2729⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2908,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z935,(R Z4030 u126 126),Z935,Z935⟩,(R (R Z1609 u64 64) u160 160),Z2280⟩,⟨⟨(R u106 Z451 106),Z3472,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1097 70),(R Z4106 u114 114),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1778,(R Z2434 u127 127)⟩,⟨⟨(R Z602 u5 5),Z3823,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1274,(R Z1901 u69 69),Z2639⟩,⟨⟨Z755,Z3959,Z755,Z755⟩,(R (R Z1451 u61 61) u157 157),Z2059,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u63 Z2814 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z798 1),Z3981,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,Z2179⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3311 u124 124) u126 126) u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,(R Z4054 u90 90),Z992,Z992⟩,Z1636,Z2332⟩,⟨⟨Z510,Z3585,Z510,Z510⟩,⟨(R u71 Z1146 71),(R Z4138 u126 126),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1820 u164 164),Z2472⟩,⟨⟨(R u6 Z647 6),Z3909,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1950 70),Z2660⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2856 u127 127),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z858,Z3999,Z858,Z858⟩,Z1534,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3353,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4072,Z1032,Z1032⟩,(R u65 Z1673 65),(R Z2379 u126 126)⟩,⟨⟨Z537,Z3644,Z537,Z537⟩,⟨Z1184,Z4158,Z1184,Z1184⟩,Z1842,(R u57 Z2505 57)⟩,⟨⟨Z686,Z3927,Z686,Z686⟩,Z1381,(R u71 Z1997 71),Z2700⟩⟩,⟨⟨⟨Z162,Z2890,Z162,Z162⟩,⟨Z911,Z4017,Z911,Z911⟩,Z1565,(R u106 Z2253 106)⟩,⟨⟨(R Z391 u137 137),Z3417,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1067 6),Z4092,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1751,Z2404⟩,⟨⟨Z569,Z3745,Z569,Z569⟩,Z1213,(R Z1876 u5 5),Z2598⟩,⟨⟨(R u71 Z726 71),Z3945,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1407,Z2033,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z2926 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z945,Z4035,Z945,Z945⟩,Z1619,Z2289⟩,⟨⟨Z474,Z3491,Z474,Z474⟩,⟨(R u70 Z1103 70),(R Z4110 u124 124),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1786,Z2439⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,Z1286,(R u6 Z1914 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z763,Z3963,Z763,Z763⟩,Z1456,(R u57 Z2076 57),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z2820 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z806 1),Z3985,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,Z2188⟩,⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,(R Z4058 u90 90),Z999,Z999⟩,Z1640,Z2343⟩,⟨⟨Z519,Z3603,Z519,Z519⟩,⟨(R u71 Z1153 71),Z4143,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1824 u164 164),Z2483⟩,⟨⟨(R u6 Z653 6),Z3913,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1365,(R u7 Z1965 7),Z2664⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2860,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z868,Z4003,Z868,Z868⟩,(R u63 Z1541 63),Z2228⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3376,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z4077,Z1039,Z1039⟩,Z1696,(R u63 Z2385 63)⟩,⟨⟨(R Z550 u140 140),Z3663,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1190,(R Z4163 u126 126),Z1190,Z1190⟩,Z1848,Z2545⟩,⟨⟨(R u7 Z695 7),Z3931,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1386,(R u71 Z2003 71),Z2707⟩⟩,⟨⟨⟨Z188,Z2896,Z188,Z188⟩,⟨Z921,Z4022,Z921,Z921⟩,(R Z1584 u127 127),(R u106 Z2260 106)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3427,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z4096,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1763,Z2413⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,(R u57 Z1226 57),Z1883,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3949,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1425 u90 90) u124 124),Z2039,Z2753⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3072,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z954,Z4040,Z954,Z954⟩,Z1623,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z481,Z3501,Z481,Z481⟩,⟨(R u7 Z1116 7),(R Z4125 u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1797,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z618,Z3897,Z618,Z618⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1921 6),Z2648⟩,⟨⟨Z772,Z3967,Z772,Z772⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2083 57),Z2776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z824 65),Z3989,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1502,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z4063,Z1003,Z1003⟩,(R u1 Z1650 1),(R Z2355 u42 42)⟩,⟨⟨Z526,Z3610,Z526,Z526⟩,⟨Z1163,(R Z4148 u114 114),Z1163,Z1163⟩,Z1830,Z2487⟩,⟨⟨(R u70 Z668 70),Z3919,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1373 u123 123),(R u7 Z1974 7),Z2679⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2869,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z896 u90 90) u114 114),Z4007,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R u63 Z1549 63),Z2232⟩,⟨⟨(R u1 Z373 1),Z3384,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z4082,Z1048,Z1048⟩,(R Z1718 u42 42),(R u63 Z2390 63)⟩,⟨⟨Z554,Z3690,Z554,Z554⟩,Z1196,Z1852,Z2554⟩,⟨⟨(R u7 Z703 7),(R Z3935 u126 126),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,Z2013,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2902,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z928,Z4026,Z928,Z928⟩,Z1589,(R Z2274 u124 124)⟩,⟨⟨(R Z443 u42 42),Z3446,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1089 70),(R Z4100 u126 126),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1773,(R Z2429 u127 127)⟩,⟨⟨Z590,Z3816,Z590,Z590⟩,(R u57 Z1235 57),Z1890,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z746,Z3953,Z746,Z746⟩,Z1431,Z2048,Z2758⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z975 u148 148),Z4044,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1627,Z2317⟩,⟨⟨Z495,Z3521,Z495,Z495⟩,⟨(R u7 Z1124 7),(R Z4129 u124 124),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1801,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3901,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1328,(R u70 Z1935 70),Z2652⟩,⟨⟨Z781,Z3971,Z781,Z781⟩,(R (R Z1480 u89 89) u125 125),(R u122 (R u106 Z2157 106) 122),(R (R Z2800 u114 114) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312865 ok2312865)
