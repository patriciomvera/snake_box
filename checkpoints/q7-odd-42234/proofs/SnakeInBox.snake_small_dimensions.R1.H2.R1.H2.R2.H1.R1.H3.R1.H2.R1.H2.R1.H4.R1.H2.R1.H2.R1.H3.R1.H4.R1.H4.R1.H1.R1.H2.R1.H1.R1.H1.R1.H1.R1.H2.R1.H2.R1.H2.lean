import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458062 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072795) (lf 155653) (lf 155653)) (node (lf 87650737709102135901454371) (lf 3506539) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17248526513) (lf 126459138850916) (lf 17248526513) (lf 17248526513)) (lf 53332555817045)) (node (node (lf 385031) (lf 3195139) (lf 385031) (lf 385031)) (node (lf 1053944579064422562) (lf 14227767301) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393151171) (lf 140202833862871)) (node (node (lf 30238247673875) (lf 3195173) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464596172608782372) (lf 12483436602) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480325) (lf 55531981545509)) (node (node (lf 4093878299) (lf 3162443) (lf 4093878299) (lf 4093878299)) (node (lf 11584834534455803985946) (lf 139650057355316) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 120960776315028) (lf 13429788191944442740780))) (node (node (node (lf 1597587) (lf 1711438235534327868) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 3252619) (lf 125906229436579) (lf 125906229436579)) (lf 5570617411) (lf 105180088500219139439820828)) (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 16912449541) (lf 15906250925) (lf 15906250925)) (lf 12101424440460528091144) (lf 53332690051153)) (node (node (lf 100615985488019) (lf 3440943) (lf 100615985488019) (lf 100615985488019)) (node (lf 30239992635415) (lf 15704662122) (lf 30239992635415) (lf 30239992635415)) (lf 14027448519) (lf 7449927751)) (node (node (lf 14832345237) (lf 3424597) (lf 14832345237) (lf 14832345237)) (node (lf 12685107357) (lf 119859250413626) (lf 12685107357) (lf 12685107357)) (lf 119311441649815) (lf 61030076833839))) (node (node (node (lf 1122439) (lf 17114718431) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 3539325) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926090784102505085681668) (lf 139103322218653)) (node (node (lf 5570224147) (lf 3490067) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 12483354682) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 123710025212065)) (node (node (lf 10330428900450345598984) (lf 3211577) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339772813353) (lf 125354526933016) (lf 31339772813353) (lf 31339772813353)) (lf 114912858317001) (lf 6912811049)) (node (node (lf 12819112095) (lf 3178845) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705583) (lf 138551887888456) (lf 69823216705583) (lf 69823216705583)) (lf 136903762043033) (lf 140203773452495))) (node (node (node (lf 630813) (lf 141304358969569) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 139269) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 53332690001951)) (node (node (lf 83417800140907063963435012) (lf 3162395) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 15704580202) (lf 3691421747) (lf 3691421747)) (lf 6241755211) (lf 6913040483)) (node (node (lf 10404368998033204142098) (lf 3309887) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136901614297241) (lf 15704342568) (lf 136901614297241) (lf 136901614297241)) (lf 6107586627) (lf 13355938164705535475786)) (node (node (lf 10805829785) (lf 3260771) (lf 10805829785) (lf 10805829785)) (node (lf 105015911309471) (lf 136353804124246) (lf 105015911309471) (lf 105015911309471)) (lf 9150593986187708924056) (lf 140753327751344)))) (node (node (node (node (lf 286727) (lf 2089147) (lf 286727) (lf 286727)) (node (lf 93469629776035) (lf 3309933) (lf 93469629776035) (lf 93469629776035)) (node (lf 855787295642878112) (lf 139653278580836) (lf 855787295642878112) (lf 855787295642878112)) (lf 51133398294605)) (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 7315234859) (lf 14630469637) (lf 7315234859) (lf 7315234859)) (lf 7896134315035445444742) (lf 122610245099727)) (node (node (lf 47832447000599) (lf 3260711) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464596172608667668) (lf 14228267092) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465227) (lf 59930162274341)) (node (node (lf 6241394717) (lf 3342667) (lf 6241394717) (lf 6241394717)) (node (lf 1548349) (lf 117659958689846) (lf 1548349) (lf 1548349)) (lf 1761367) (lf 15906726061))) (node (node (node (lf 73733) (lf 16980353213) (lf 73733) (lf 73733)) (node (lf 1026919682161262724) (lf 3449251) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 13356277955) (lf 105181121531399715324264476)) (node (node (lf 663569) (lf 3195149) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 139271) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 972891882211819716) (lf 70925010329633)) (node (node (lf 6715326495144419672198) (lf 3375413) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437233557518980268054) (lf 16912621692) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966972619) (lf 13208364209366475784230)) (node (node (lf 2214846491) (lf 3359063) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 128655343566906) (lf 12685058221) (lf 12685058221)) (lf 118761685827734) (lf 69826438291503))) (node (node (node (lf 40134926082057) (lf 1153061708313116862) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 3441023) (lf 127005875298467) (lf 127005875298467)) (lf 112713432342723) (lf 8265136760400524181660)) (node (node (lf 10134659219) (lf 3277077) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 14228185172) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 123710025113761)) (node (node (lf 101715631349909) (lf 3391803) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136297) (lf 138548666662936) (lf 66524279136297) (lf 66524279136297)) (lf 123709085556937) (lf 8120770601)) (node (node (lf 14966579355) (lf 3342685) (lf 14966579355) (lf 14966579355)) (node (lf 11732412989545260630046) (lf 123159530176596) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 136903762026697) (lf 16040960209))) (node (node (node (lf 1679505) (lf 17249067233) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 10200743941) (lf 58827831894059) (lf 58827831894059)) (lf 56630687899719) (lf 69825364451415)) (node (node (lf 117108257235091) (lf 3408159) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 16912539772) (lf 3959873587) (lf 3959873587)) (lf 7315529805) (lf 7181492323)) (node (node (lf 102814874558611) (lf 3490115) (lf 102814874558611) (lf 102814874558611)) (node (lf 1116994424628740248) (lf 100067638165556) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 51132995624981) (lf 13355938164155175485482)) (node (node (lf 123705863938201) (lf 3391845) (lf 123705863938201) (lf 123705863938201)) (node (lf 9371806279240076607646) (lf 125358956118106) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 51133398278219) (lf 203416228479026)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144052859522465978) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 3342703) (lf 55528894275619) (lf 55528894275619)) (node (lf 1153025970560958624) (lf 139653412798566) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 68725718605853)) (node (node (lf 1695889) (lf 3326211) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 15301640197) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 140202699579551)) (node (node (lf 84023517438318590189256710) (lf 3457321) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366442524820) (lf 14630920282) (lf 103366442524820) (lf 103366442524820)) (lf 5302214727) (lf 15839568036)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860077) (lf 126456051843126) (lf 68723570860077) (lf 68723570860077)) (lf 1540282755446358086) (lf 16980484301))) (node (node (node (lf 1122437) (lf 70927023726655) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 3187075) (lf 30239321546787) (lf 30239321546787)) (lf 1613893) (lf 123709890977949)) (node (node (lf 1712273) (lf 3326221) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 10201653272) (lf 3154468903) (lf 3154468903)) (lf 972891882211803272) (lf 12986944728738600452128)) (node (node (lf 7896026205551422750854) (lf 3506485) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 98966247473176) (lf 101717107859607) (lf 101717107859607)) (lf 16040845519) (lf 130857387475110)) (node (node (lf 2080595991) (lf 3490135) (lf 2080595991) (lf 2080595991)) (node (lf 16980091037) (lf 116561655005256) (lf 16980091037) (lf 16980091037)) (lf 119311441764553) (lf 16040943823))) (node (node (node (lf 900799099506311300) (lf 70927023808609) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981061849222) (lf 3178881) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 125908377182403) (lf 9298167940976408625308)) (node (node (lf 1220629) (lf 3227927) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 14630838362) (lf 16040583343) (lf 16040583343)) (lf 129206509461699) (lf 123709890896033)) (node (node (lf 7969822186296669536392) (lf 3522875) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279119897) (lf 12482723880) (lf 66524279119897) (lf 66524279119897)) (lf 8265082710607389065360) (lf 61030211084363)) (node (node (lf 8191210140627843104918) (lf 3342687) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 136353669906516) (lf 12819325103) (lf 12819325103)) (lf 123709622395033) (lf 17248919761))) (node (node (node (lf 1417373) (lf 2105597) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 12080021509) (lf 102815948431523) (lf 102815948431523)) (lf 98531217785703672605851654) (lf 69825364418639)) (node (node (lf 99516339658901) (lf 3277089) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959840787) (lf 10201735192) (lf 3959840787) (lf 3959840787)) (lf 100344827939109294114947140) (lf 7181459491)) (node (node (lf 120407194820755) (lf 3293509) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064487963) (lf 117659824472116) (lf 33539064487963) (lf 33539064487963)) (lf 1531274456545771540) (lf 59930565189709)) (node (node (lf 1335331) (lf 3424615) (lf 1335331) (lf 1335331)) (node (lf 17248542909) (lf 138553095848026) (lf 17248542909) (lf 17248542909)) (lf 12765570287955625001034) (lf 141303956054201)))) (node (node (node (node (lf 1204359) (lf 70926889361469) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 3424627) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 138555109113976) (lf 5033730115) (lf 5033730115)) (lf 68725987057741)) (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 15704342533) (lf 11611234469) (lf 11611234469)) (lf 4899528713) (lf 9371954918371161129118)) (node (node (lf 118207768879251) (lf 3260715) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 15302008932) (lf 1499191) (lf 1499191)) (lf 7449731143) (lf 1892455)) (node (node (lf 10805813397) (lf 3342673) (lf 10805813397) (lf 10805813397)) (node (lf 11658617006051033448476) (lf 139650191573046) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1540282755446259734) (lf 9298226494919463764140))) (node (node (node (lf 73735) (lf 1720445434923434046) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 3416479) (lf 56628540153895) (lf 56628540153895)) (lf 55531042021443) (lf 123709890928845)) (node (node (lf 3422724115) (lf 3260687) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 12080701492) (lf 7449468967) (lf 7449468967)) (lf 58829979623499) (lf 12987084341976316379168)) (node (node (lf 31338296188951) (lf 3424567) (lf 31338296188951) (lf 31338296188951)) (node (lf 101167352037526) (lf 116558433779736) (lf 101167352037526) (lf 101167352037526)) (lf 53331750395977) (lf 6913040457)) (node (node (lf 6375596055) (lf 3440987) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 125357748158536) (lf 1564735) (lf 1564735)) (lf 136904298930391) (lf 16040911023))) (node (node (node (lf 237573) (lf 1729453183866962016) (lf 237573) (lf 237573)) (node (lf 2751782921) (lf 57349) (lf 2751782921) (lf 2751782921)) (lf 125908377247941) (lf 69825498701915)) (node (node (lf 29139004497941) (lf 3424537) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369121227842879504) (lf 15301927012) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1053962173398212802) (lf 9445746397716005191840)) (node (node (lf 50031738724379) (lf 3309885) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107974297) (lf 14630469672) (lf 101717107974297) (lf 101717107974297)) (lf 5704933395) (lf 59930564976683)) (node (node (lf 10625473221738958618640) (lf 3490145) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12819292319) (lf 123159664394326) (lf 12819292319) (lf 12819292319)) (lf 8265118743802991411352) (lf 140753462198448))) (node (node (node (lf 253969) (lf 17249018081) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 12482723845) (lf 129205167022243) (lf 129205167022243)) (lf 127007083520195) (lf 123710025195727)) (node (node (lf 6641530511650192507012) (lf 3424547) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538661834773) (lf 12080783412) (lf 33538661834773) (lf 33538661834773)) (lf 14027432133) (lf 6778806341)) (node (node (lf 981886983818403986) (lf 3342663) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638576050203) (lf 126455917625396) (lf 34638576050203) (lf 34638576050203)) (lf 121510599237829) (lf 68726792429645)) (node (node (lf 2886000675) (lf 3359083) (lf 2886000675) (lf 2886000675)) (node (lf 12685090993) (lf 128657893703776) (lf 12685090993) (lf 12685090993)) (lf 12765570287405265141786) (lf 16711876792))))) (node (node (node (node (node (lf 286725) (lf 2072763) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 3178861) (lf 11208532131) (lf 11208532131)) (node (lf 17248526497) (lf 128658162139236) (lf 17248526497) (lf 17248526497)) (lf 53332555817037)) (node (node (lf 647175) (lf 3219847) (lf 647175) (lf 647175)) (node (lf 1417261) (lf 14228168788) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 123710025162911)) (node (node (lf 47830433718291) (lf 3227941) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363464596172608782356) (lf 13422362641) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906611405) (lf 7315693637)) (node (node (lf 6241361947) (lf 3195211) (lf 6241361947) (lf 6241361947)) (node (lf 11584825526706189451290) (lf 102266795671606) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 118761551593620) (lf 15906726117))) (node (node (node (lf 1597603) (lf 1711436585126035516) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 3375481) (lf 125906229502117) (lf 125906229502117)) (lf 6644359235) (lf 105181121531399715726983196)) (node (node (lf 139273) (lf 3227913) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 16912523388) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 53332690051105)) (node (node (lf 118208171532435) (lf 3457327) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638307581975) (lf 16643981329) (lf 34638307581975) (lf 34638307581975)) (lf 14966989007) (lf 7449927719)) (node (node (lf 14832607389) (lf 3473749) (lf 14832607389) (lf 14832607389)) (node (lf 16980091067) (lf 123157785346106) (lf 16980091067) (lf 16980091067)) (lf 122609976533143) (lf 69826438324303))) (node (node (node (lf 1237127) (lf 17114718399) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 3359103) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 97926681079912863791333380) (lf 139103053717709)) (node (node (lf 3422773267) (lf 3178773) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 13422362631) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 123710025179345)) (node (node (lf 10330428900450345582600) (lf 3227961) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339772813337) (lf 126454038577176) (lf 31339772813337) (lf 31339772813337)) (lf 14027448525) (lf 8121000009)) (node (node (lf 14966595743) (lf 3195229) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705567) (lf 139651399532616) (lf 69823216705567) (lf 69823216705567)) (lf 123709622493385) (lf 140203773452463))) (node (node (node (lf 9887797121271134814212) (lf 17249067257) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58826892337187) (lf 1187845) (lf 58826892337187) (lf 58826892337187)) (lf 43435608825923) (lf 69825498701903)) (node (node (lf 83418980732527781374738436) (lf 3195163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 16643981319) (lf 3959857203) (lf 3959857203)) (lf 7315497035) (lf 7181475939)) (node (node (lf 87421711769747) (lf 3350935) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622745) (lf 16643981352) (lf 12416622745) (lf 12416622745)) (lf 6107586579) (lf 13355938164705535475754)) (node (node (lf 123705863954585) (lf 3309923) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200551866551) (lf 138552827412566) (lf 140200551866551) (lf 140200551866551)) (lf 1794139) (lf 811091)))) (node (node (node (node (lf 548871) (lf 1925339) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 3342701) (lf 1351717) (lf 1351717)) (node (lf 1153025970829459632) (lf 128658296356966) (lf 1153025970829459632) (lf 1153025970829459632)) (lf 68725718605909)) (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 14630821978) (lf 4094042157) (lf 4094042157)) (lf 8486430125394151096454) (lf 140202699612375)) (node (node (lf 47832446984211) (lf 3309863) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973625493) (lf 14362001425) (lf 101716973625493) (lf 101716973625493)) (lf 5436465223) (lf 13134568224772871192612)) (node (node (lf 4093878293) (lf 3457357) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504365) (lf 119858981978166) (lf 33539064504365) (lf 33539064504365)) (lf 52232641470487) (lf 16980484325))) (node (node (node (lf 172037) (lf 141304224653533) (lf 172037) (lf 172037)) (node (lf 1026919682631049348) (lf 3473785) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 13624713411) (lf 123709890978005)) (node (node (lf 1187977) (lf 3244301) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 1187847) (lf 1433647) (lf 1433647)) (lf 936859236700815496) (lf 53332555735073)) (node (node (lf 7895918115861830975622) (lf 3391797) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437260579666835849238) (lf 17046683665) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040714443) (lf 131407143297191)) (node (node (lf 2214846487) (lf 3408215) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 136351925076026) (lf 12685058205) (lf 12685058205)) (lf 999917878962077846) (lf 13503516619794991923246))) (node (node (node (lf 79791760533807327459983364) (lf 2105473) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 3473791) (lf 127005875364007) (lf 127005875364007)) (lf 117111478853827) (lf 9298167940976811344028)) (node (node (lf 10403094675) (lf 3326229) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 14362001415) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 123709890961617)) (node (node (lf 6789122479188201341064) (lf 3440955) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136281) (lf 139648178307096) (lf 66524279136281) (lf 66524279136281)) (lf 14027432137) (lf 1621361843396968520)) (node (node (lf 12819095703) (lf 3162463) (lf 12819095703) (lf 12819095703)) (node (lf 11732696719070832476190) (lf 125358553464916) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 119311307448473) (lf 16040960177))) (node (node (node (lf 1286277) (lf 17249050873) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 10201636888) (lf 58827831861283) (lf 58827831861283)) (lf 56630687883331) (lf 52232909938719)) (node (node (lf 99516339626131) (lf 3178785) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 17046683655) (lf 3691405347) (lf 3691405347)) (lf 6241755205) (lf 6913024067)) (node (node (lf 120407060603027) (lf 3178821) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 102266661453876) (lf 1531963) (lf 1531963)) (lf 46734814781461) (lf 1071986469458493610)) (node (node (lf 15100813469) (lf 3424613) (lf 15100813469) (lf 15100813469)) (node (lf 12819341497) (lf 126458467762266) (lf 12819341497) (lf 12819341497)) (lf 51133398278171) (lf 2039929)))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 3482023) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153024871049330848) (lf 136355146301546) (lf 1153024871049330848) (lf 1153024871049330848)) (lf 53332555767885)) (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 15301910628) (lf 7315365933) (lf 7315365933)) (lf 4899528773) (lf 9371954918371161194702)) (node (node (lf 84023517546408279781031942) (lf 3506473) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101167217803412) (lf 15033171985) (lf 101167217803412) (lf 101167217803412)) (lf 6375989323) (lf 15369535652)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (node (lf 68723570860061) (lf 128655075131446) (lf 68723570860061) (lf 68723570860061)) (lf 12617996332616565440534) (lf 16980484269))) (node (node (node (lf 1220741) (lf 70927023595583) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 3219847) (lf 56627600613411) (lf 56627600613411)) (lf 46734143692867) (lf 121510733455565)) (node (node (lf 1204243) (lf 3162383) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 327687) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 12987084341976450695200)) (node (node (lf 1253401) (lf 3522869) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 100065759117336) (lf 105015642742935) (lf 105015642742935)) (lf 8781650092566125297862) (lf 15503769766)) (node (node (lf 4228112411) (lf 3539287) (lf 4228112411) (lf 4228112411)) (node (lf 139100905971885) (lf 117661166649416) (lf 139100905971885) (lf 139100905971885)) (lf 136903762043093) (lf 16040943791))) (node (node (node (lf 237585) (lf 70926889590881) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 3211649) (lf 22542605918217) (lf 22542605918217)) (lf 117111747322053) (lf 1826911)) (node (node (lf 29138736029715) (lf 3277079) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 15033171975) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 981897982156300482) (lf 123709622460577)) (node (node (lf 7969822190145161576584) (lf 3178813) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279021593) (lf 13422362664) (lf 66524279021593) (lf 66524279021593)) (lf 5839167571) (lf 61030211084331)) (node (node (lf 1318945) (lf 3375457) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 138552693194836) (lf 12819325087) (lf 12819325087)) (lf 136904298930329) (lf 17248919729))) (node (node (node (lf 1679517) (lf 17249050849) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 12080685108) (lf 102816082649251) (lf 102816082649251)) (lf 98531217821735768159698950) (lf 69825364418591)) (node (node (lf 117108525703317) (lf 3293473) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 327697) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 106993846205060452603936802)) (node (node (lf 837756402579759250) (lf 3342661) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33539064422427) (lf 119858847760436) (lf 33539064422427) (lf 33539064422427)) (lf 1531270608053633044) (lf 59930565189677)) (node (node (lf 2617548835) (lf 3457383) (lf 2617548835) (lf 2617548835)) (node (lf 12819308721) (lf 139652607492186) (lf 12819308721) (lf 12819308721)) (lf 12765570287955625000986) (lf 17181909208)))) (node (node (node (node (lf 1335431) (lf 68726792364093) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3473779) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5570601027) (lf 139654620758136) (lf 5570601027) (lf 5570601027)) (lf 68725987057693)) (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 15704563818) (lf 15906218155) (lf 15906218155)) (lf 5436416069) (lf 9371954918370892693662)) (node (node (lf 100615985504407) (lf 3309867) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638441930775) (lf 15435874321) (lf 34638441930775) (lf 34638441930775)) (lf 7449862223) (lf 7449927779)) (node (node (lf 12684894365) (lf 3227987) (lf 12684894365) (lf 12684894365)) (node (lf 11658900734477227884572) (lf 109963645616186) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 12617996332616565440534) (lf 1957999))) (node (node (node (lf 188423) (lf 1720445434923302974) (lf 188423) (lf 188423)) (node (lf 30239724199971) (lf 3441021) (lf 30239724199971) (lf 30239724199971)) (lf 46734412161093) (lf 139103322218709)) (node (node (lf 5570207763) (lf 3293455) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 12214255623) (lf 7449600047) (lf 7449600047)) (lf 58829174300739) (lf 123710025212121)) (node (node (lf 10330320810210796666888) (lf 3506487) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 855785096552431766) (lf 117657945423896) (lf 855785096552431766) (lf 855785096552431766)) (lf 12396576851988690042896) (lf 6913040425)) (node (node (lf 6375858207) (lf 3473755) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148527) (lf 126457259802696) (lf 34638576148527) (lf 34638576148527)) (lf 123709622509721) (lf 17114718415))) (node (node (node (lf 368645) (lf 1729453183732744288) (lf 368645) (lf 368645)) (node (lf 3825541157) (lf 1105925) (lf 3825541157) (lf 3825541157)) (lf 7822338331541218279556) (lf 53332690034719)) (node (node (lf 46731190542357) (lf 3473689) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 15435874311) (lf 11879702701) (lf 11879702701)) (lf 1679437) (lf 9445746397716005126304)) (node (node (lf 50031738740763) (lf 3162431) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 15033172008) (lf 136901614297269) (lf 136901614297269)) (lf 6107619411) (lf 61030076801099)) (node (node (lf 10625756950164884652048) (lf 3514795) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 17114325175) (lf 125358687682646) (lf 17114325175) (lf 17114325175)) (lf 9150593986187843240088) (lf 130857723101360))) (node (node (node (lf 385041) (lf 2105569) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 12483338298) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393167559) (lf 140202833862875)) (node (node (lf 7822122132367603810436) (lf 3457315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 29140480991253) (lf 12214255633) (lf 29140480991253) (lf 29140480991253)) (lf 14832771277) (lf 6778806309)) (node (node (lf 1286173) (lf 3408201) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 128654940913716) (lf 32439015923739) (lf 32439015923739)) (lf 119311307415701) (lf 68726792429613)) (node (node (lf 3422871587) (lf 3391851) (lf 3422871587) (lf 3422871587)) (node (lf 12685090977) (lf 136354475212896) (lf 12685090977) (lf 12685090977)) (lf 14967087323) (lf 140754200232120))))) (node (node (node (node (node (lf 548869) (lf 2089195) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 3195245) (lf 11476967587) (lf 11476967587)) (node (lf 12416589985) (lf 136354743648356) (lf 12416589985) (lf 12416589985)) (lf 68725987057755)) (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 14362001413) (lf 3020251173) (lf 3020251173)) (lf 127008023044291) (lf 140202833862863)) (node (node (lf 30238650343447) (lf 3211559) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363446580124630417428) (lf 13422960712) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8707854109071898132676) (lf 7315693605)) (node (node (lf 2214830101) (lf 3244363) (lf 2214830101) (lf 2214830101)) (node (lf 11584834533905444192282) (lf 109963377180726) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 120960574849172) (lf 16980484331))) (node (node (node (lf 873787397950718084) (lf 16980484317) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 810742502000967812) (lf 3408249) (lf 810742502000967812) (lf 810742502000967812)) (lf 6644392003) (lf 105181121531399715726917660)) (node (node (lf 270353) (lf 3326217) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 17046683653) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 70925010329681)) (node (node (lf 118209782145171) (lf 3178801) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579666835947558) (lf 16644186232) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040730831) (lf 6912794663)) (node (node (lf 8117414157133615939732) (lf 3490133) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399665325) (lf 125356808634426) (lf 103916399665325) (lf 103916399665325)) (lf 122060287959238) (lf 69826438324271))) (node (node (node (lf 1368199) (lf 17114587327) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 3383707) (lf 100617059360931) (lf 100617059360931)) (lf 97926681115941660810297348) (lf 139103053717661)) (node (node (lf 5570256915) (lf 3195157) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 13422878792) (lf 16040468655) (lf 16040468655)) (lf 12175328519692063694914) (lf 123710025179297)) (node (node (lf 101715094462613) (lf 3277113) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136309) (lf 128653061865496) (lf 66524279136309) (lf 66524279136309)) (lf 14027448521) (lf 8120999977)) (node (node (lf 10671579287) (lf 3277149) (lf 10671579287) (lf 10671579287)) (node (lf 69823216672815) (lf 117661971955796) (lf 69823216672815) (lf 69823216672815)) (lf 136904298930389) (lf 9372022478413690945710))) (node (node (node (lf 1286289) (lf 17249067233) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 1089553) (lf 58827831877675) (lf 58827831877675)) (lf 47833655337027) (lf 69825498701855)) (node (node (lf 86321931657363) (lf 3244315) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187619) (lf 16644104312) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 6778806339)) (node (node (lf 102815008792731) (lf 3547567) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 16912449576) (lf 16711622837) (lf 16711622837)) (lf 102157552558725185994768402) (lf 13355938164705535279146)) (node (node (lf 15100813471) (lf 3342691) (lf 15100813471) (lf 15100813471)) (node (lf 140200551833775) (lf 139652339056726) (lf 140200551833775) (lf 140200551833775)) (lf 52233044189267) (lf 811059)))) (node (node (node (node (lf 286739) (lf 1925307) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3285391) (lf 29139809902627) (lf 29139809902627)) (node (lf 1153025970829459616) (lf 136354877866086) (lf 1153025970829459616) (lf 1153025970829459616)) (lf 51133398294557)) (node (node (lf 1302673) (lf 3293443) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 15033171973) (lf 7315267629) (lf 7315267629)) (lf 8486466157489704943750) (lf 122610245099679)) (node (node (lf 47832447049751) (lf 3408169) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996881045) (lf 14362484822) (lf 103915996881045) (lf 103915996881045)) (lf 6376005711) (lf 130307497435301)) (node (node (lf 6241361941) (lf 3490125) (lf 6241361941) (lf 6241361941)) (node (lf 33539064504349) (lf 123157516910646) (lf 33539064504349) (lf 33539064504349)) (lf 47834326425623) (lf 15906676941))) (node (node (node (lf 303109) (lf 1153060608667254972) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 3506553) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 123709890977997)) (node (node (lf 1319057) (lf 3260685) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 1187975) (lf 4228259887) (lf 4228259887)) (lf 972888033719779464) (lf 70925010313249)) (node (node (lf 7896026202252887867526) (lf 3424565) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437260579116744491030) (lf 17046839422) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972615) (lf 15973802182)) (node (node (lf 4228128799) (lf 3424599) (lf 4228128799) (lf 4228128799)) (node (lf 16980091061) (lf 138550948364346) (lf 16980091061) (lf 16980091061)) (lf 122060220711062) (lf 16040943847))) (node (node (node (lf 79791760605864921497911300) (lf 70927023841401) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 3506559) (lf 819750800901554310) (lf 819750800901554310)) (lf 125907571876035) (lf 9298167940976811278492)) (node (node (lf 10403111059) (lf 3162391) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 14362402902) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 141302345474265)) (node (node (lf 7969714099905612644488) (lf 3473723) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638497305) (lf 12080021544) (lf 31339638497305) (lf 31339638497305)) (lf 15101206733) (lf 1925227)) (node (node (lf 14966579351) (lf 3277151) (lf 14966579351) (lf 14966579351)) (node (lf 11732696719070564040734) (lf 126458065109076) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 136903762026649) (lf 17248936113))) (node (node (node (lf 1417349) (lf 17249050873) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 327685) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687948871) (lf 69825364451407)) (node (node (lf 117108525670547) (lf 3211553) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405331) (lf 17046757502) (lf 3691405331) (lf 3691405331)) (lf 7315497029) (lf 6913024035)) (node (node (lf 120409073885339) (lf 3195205) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638710399019) (lf 109963242962996) (lf 34638710399019) (lf 34638710399019)) (lf 51132995510293) (lf 1941613)) (node (node (lf 15100813465) (lf 3457381) (lf 15100813465) (lf 15100813465)) (node (lf 12819341489) (lf 128657491050586) (lf 12819341489) (lf 12819341489)) (lf 52232909905995) (lf 8658034745)))) (node (node (node (node (lf 1335429) (lf 70926889492573) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 3359091) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 138554169589866) (lf 1597507) (lf 1597507)) (lf 68725987057749)) (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307651620) (lf 15435874309) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 40136939708425) (lf 8265145767599913156766)) (node (node (lf 87421443301523) (lf 3162411) (lf 87421443301523) (lf 87421443301523)) (node (lf 103366241058964) (lf 15033573472) (lf 103366241058964) (lf 103366241058964)) (lf 7449731147) (lf 129757741613220)) (node (node (lf 12684861595) (lf 3244369) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810925) (lf 136351656640566) (lf 68723570810925) (lf 68723570810925)) (lf 1540282755446358038) (lf 139104127590605))) (node (node (node (lf 1351813) (lf 69826438225983) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 3375485) (lf 30239724216359) (lf 30239724216359)) (lf 46734412128323) (lf 139103053766869)) (node (node (lf 1543675923) (lf 3211535) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 1105960) (lf 7449468971) (lf 7449468971)) (lf 58829174317131) (lf 106390194929471084095471648)) (node (node (lf 18143619768341) (lf 3359031) (lf 18143619768341) (lf 18143619768341)) (node (lf 104465954168998) (lf 102264782405656) (lf 104465954168998) (lf 104465954168998)) (lf 1712209) (lf 130857387475110)) (node (node (lf 6375596059) (lf 3359067) (lf 6375596059) (lf 6375596059)) (node (lf 139100905971869) (lf 119860189937736) (lf 139100905971869) (lf 139100905971869)) (lf 119311441764505) (lf 17114718439))) (node (node (node (lf 368657) (lf 1729453183866994808) (lf 368657) (lf 368657)) (node (lf 2751782949) (lf 3277185) (lf 2751782949) (lf 2751782949)) (lf 125907840344261) (lf 53332690034775)) (node (node (lf 46730922074131) (lf 3375385) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 15033491552) (lf 1450033) (lf 1450033)) (lf 1053955576194228418) (lf 9445746397716005191888)) (node (node (lf 7969822190145161560200) (lf 3195197) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11511308765289750265880) (lf 14227767336) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6107603027) (lf 59930565173323)) (node (node (lf 53328528793625) (lf 3408225) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 139652204838996) (lf 17114325179) (lf 17114325179)) (lf 136903761928345) (lf 15906513073))) (node (node (node (lf 1679533) (lf 17249018081) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 12214255621) (lf 129204361715875) (lf 129204361715875)) (lf 113812943986883) (lf 105784551419033653416149022)) (node (node (lf 117110136316053) (lf 3326241) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538930286643) (lf 1187880) (lf 33538930286643) (lf 33538930286643)) (lf 13758980293) (lf 1876069)) (node (node (lf 981871590655615122) (lf 3162439) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576115755) (lf 123157382692916) (lf 34638576115755) (lf 34638576115755)) (lf 12544200348022960848916) (lf 68726792478797)) (node (node (lf 2885984291) (lf 3228009) (lf 2885984291) (lf 2885984291)) (node (lf 12819243169) (lf 125359358771296) (lf 12819243169) (lf 12819243169)) (lf 12765570287955624935450) (lf 17181909176)))) (node (node (node (node (lf 1597575) (lf 1711438235534458972) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 3506547) (lf 99517413499043) (lf 99517413499043)) (node (lf 6644342851) (lf 139654889193596) (lf 6644342851) (lf 6644342851)) (lf 68725718556749)) (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 16643981317) (lf 11879686309) (lf 11879686309)) (lf 44535120437257) (lf 9371950412022486253726)) (node (node (lf 118208171548823) (lf 3457325) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 15436226662) (lf 31339772698647) (lf 31339772698647)) (lf 100949364644900102929465414) (lf 6913024071)) (node (node (lf 14832378013) (lf 3375445) (lf 14832378013) (lf 14832378013)) (node (lf 12685107381) (lf 116560715481146) (lf 12685107381) (lf 12685107381)) (lf 122610110881991) (lf 69826438324327))) (node (node (node (lf 319495) (lf 1720444884026638398) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 3473789) (lf 56628540137507) (lf 56628540137507)) (lf 55531042054213) (lf 123709890928797)) (node (node (lf 1812127763) (lf 3326223) (lf 1812127763) (lf 1812127763)) (node (lf 91277957943850287122169894) (lf 12214919222) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 58829979639883) (lf 123710025212113)) (node (node (lf 10330428900450345598996) (lf 3522871) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 104465886920854) (lf 119856968712216) (lf 104465886920854) (lf 104465886920854)) (lf 12396644407632502292496) (lf 8121016393)) (node (node (lf 86441664369572614550798358) (lf 3490139) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638576148511) (lf 128656283091016) (lf 34638576148511) (lf 34638576148511)) (lf 136903762043081) (lf 17114718383))) (node (node (node (lf 630789) (lf 17249067261) (lf 630789) (lf 630789)) (node (lf 2751766537) (lf 1089543) (lf 2751766537) (lf 2751766537)) (lf 8412634141899923931268) (lf 53332690001999)) (node (node (lf 46732801155093) (lf 3490073) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450159) (lf 15436144742) (lf 1450159) (lf 1450159)) (lf 5436448843) (lf 9445746397715736690848)) (node (node (lf 50031738707987) (lf 3211583) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639129) (lf 15301640232) (lf 12416639129) (lf 12416639129)) (lf 5839151171) (lf 61030076801067)) (node (node (lf 10805829789) (lf 3195235) (lf 10805829789) (lf 10805829789)) (node (lf 17114325167) (lf 126458199326806) (lf 17114325167) (lf 17114325167)) (lf 9150562459341049888920) (lf 1153052362329948336))) (node (node (node (lf 647185) (lf 3162371) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 13422362629) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486189767) (lf 123710025195679)) (node (node (lf 7822230220957683957892) (lf 3522851) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538661720085) (lf 12215001142) (lf 33538661720085) (lf 33538661720085)) (lf 15906513101) (lf 59930162520133)) (node (node (lf 2214830107) (lf 3424585) (lf 2214830107) (lf 2214830107)) (node (lf 11584834534455804051498) (lf 136351522422836) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 121510330671253) (lf 13429788191944845590572)) (node (node (lf 6644097059) (lf 3441003) (lf 6644097059) (lf 6644097059)) (node (lf 17248526521) (lf 138553498501216) (lf 17248526521) (lf 17248526521)) (lf 999920078253801626) (lf 2089213))))) (node (node (node (node (node (lf 155655) (lf 2089179) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 3244397) (lf 11476983971) (lf 11476983971)) (node (lf 17248493745) (lf 138553766936676) (lf 17248493745) (lf 17248493745)) (lf 53332555816989)) (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (node (lf 4094009387) (lf 14362386518) (lf 4094009387) (lf 4094009387)) (lf 127008023109831) (lf 140202833862815)) (node (node (lf 47830836387863) (lf 3227943) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464594523139899412) (lf 14227767313) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 6778560549)) (node (node (lf 4093911069) (lf 3260747) (lf 4093911069) (lf 4093911069)) (node (lf 855787295844155546) (lf 116560447045686) (lf 855787295844155546) (lf 855787295844155546)) (lf 990910679573102740) (lf 15906726093))) (node (node (node (lf 1089541) (lf 16980484285) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 3424633) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 97322144410151951708749891) (lf 105181121517887267174711324)) (node (node (lf 401425) (lf 3178765) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 17046741118) (lf 15906349229) (lf 15906349229)) (lf 119311039013061) (lf 53332689952801)) (node (node (lf 118209782210711) (lf 3260721) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437260579666835947542) (lf 16912449553) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13893198023) (lf 61029808365639)) (node (node (lf 1302559) (lf 3539285) (lf 1302559) (lf 1302559)) (node (lf 103916399665309) (lf 126456320278586) (lf 103916399665309) (lf 103916399665309)) (lf 122060287959190) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 140203773386943) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 3408255) (lf 127005338427555) (lf 127005338427555)) (lf 97926681115943859833552900) (lf 9298167940976811344076)) (node (node (lf 82814444134824463330082835) (lf 3227925) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 14227767303) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 141302345490641)) (node (node (lf 119309428007063) (lf 3359035) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772715033) (lf 136349643374616) (lf 31339772715033) (lf 31339772715033)) (lf 15101206735) (lf 6778593321)) (node (node (lf 12819095707) (lf 3293533) (lf 12819095707) (lf 12819095707)) (node (lf 69823216672799) (lf 119860995244116) (lf 69823216672799) (lf 69823216672799)) (lf 123709622493337) (lf 17248936173))) (node (node (node (lf 1417361) (lf 2105599) (lf 1417361) (lf 1417361)) (node (lf 58827026554915) (lf 1187973) (lf 58827026554915) (lf 58827026554915)) (lf 47834058006599) (lf 52232909938767)) (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187603) (lf 16912449543) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 6778806307)) (node (node (lf 120407194837147) (lf 3424579) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 17046683688) (lf 16711622809) (lf 16711622809)) (lf 1744981) (lf 13355929156955920744490)) (node (node (lf 10805813401) (lf 3375461) (lf 10805813401) (lf 10805813401)) (node (lf 140200551833759) (lf 123159932829786) (lf 140200551833759) (lf 140200551833759)) (lf 52233044189211) (lf 679987)))) (node (node (node (node (lf 548883) (lf 1794235) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3309935) (lf 55528088969251) (lf 55528088969251)) (node (lf 1153025970829394080) (lf 138553901154406) (lf 1153025970829394080) (lf 1153025970829394080)) (lf 68725718605901)) (node (node (lf 1433745) (lf 3318163) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 15033475168) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 140202699579599)) (node (node (lf 84022336846697872777953286) (lf 3424553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366442524836) (lf 14630469649) (lf 103366442524836) (lf 103366442524836)) (lf 7449747535) (lf 15839568068)) (node (node (lf 6241624093) (lf 3457359) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860085) (lf 125356540198966) (lf 68723570860085) (lf 68723570860085)) (lf 52232641372183) (lf 15906676909))) (node (node (node (lf 565253) (lf 2089087) (lf 565253) (lf 565253)) (node (lf 25841275035683) (lf 3539321) (lf 25841275035683) (lf 25841275035683)) (lf 111063963566275) (lf 139103322218715)) (node (node (lf 1450129) (lf 3293453) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 10200743943) (lf 7449485359) (lf 7449485359)) (lf 972891882211819656) (lf 12987084341976450695248)) (node (node (lf 7896026205551489900678) (lf 3473717) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091751) (lf 10200875032) (lf 105015777091751) (lf 105015777091751)) (lf 16040714439) (lf 15973802150)) (node (node (lf 6375612447) (lf 3473751) (lf 6375612447) (lf 6375612447)) (node (lf 16980091053) (lf 139650460008506) (lf 16980091053) (lf 16980091053)) (lf 123709622509781) (lf 17114718443))) (node (node (node (lf 684626317392527492) (lf 70927023841377) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 3539327) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125907840311491) (lf 9298154428528259072156)) (node (node (lf 84672462880915) (lf 3211543) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 14630469639) (lf 16040452263) (lf 16040452263)) (lf 120410416439491) (lf 123709890961569)) (node (node (lf 7969822190145161576596) (lf 3506491) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279119913) (lf 12214255656) (lf 66524279119913) (lf 66524279119913)) (lf 15101206729) (lf 61030211084387)) (node (node (lf 14966841503) (lf 3318163) (lf 14966841503) (lf 14966841503)) (node (lf 12819325111) (lf 128657088397396) (lf 12819325111) (lf 12819325111)) (lf 136904298930377) (lf 16040730801))) (node (node (node (lf 1679493) (lf 17249050849) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 1089576) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98530627489893313900199942) (lf 69825364451359)) (node (node (lf 117110136283283) (lf 3244321) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840803) (lf 10200743953) (lf 3959840803) (lf 3959840803)) (lf 7315628109) (lf 7181459523)) (node (node (lf 102815008776339) (lf 3227973) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399003) (lf 116560312827956) (lf 34638710399003) (lf 34638710399003)) (lf 1531274456545771588) (lf 68726792478821)) (node (node (lf 8264866511433774596240) (lf 3408231) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12819341473) (lf 136354072559706) (lf 12819341473) (lf 12819341473)) (lf 50033349713947) (lf 206716776947768)))) (node (node (node (node (lf 1597573) (lf 70926889492541) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 3391859) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294659) (lf 139653681234026) (lf 4765294659) (lf 4765294659)) (lf 53332555767837)) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 15436128358) (lf 97318390292645) (lf 97318390292645)) (lf 5436416071) (lf 9371954918371161194654)) (node (node (lf 100615582834835) (lf 3195179) (lf 100615582834835) (lf 100615582834835)) (node (lf 846777897163456660) (lf 15301640209) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 129757741613220)) (node (node (lf 14832345243) (lf 3260753) (lf 14832345243) (lf 14832345243)) (node (lf 68723570810909) (lf 138550679928886) (lf 68723570810909) (lf 68723570810909)) (lf 1540278906820018198) (lf 139104127590573))) (node (node (node (lf 1613957) (lf 1720445434923434078) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 3391869) (lf 56628003282983) (lf 56628003282983)) (lf 55530505150531) (lf 121510733455517)) (node (node (lf 1812111379) (lf 3244303) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 12080021511) (lf 4228243495) (lf 4228243495)) (lf 58829040083011) (lf 12987084341976450596896)) (node (node (lf 31337759301653) (lf 3408183) (lf 31337759301653) (lf 31337759301653)) (node (lf 104465954168982) (lf 109961363914776) (lf 104465954168982) (lf 104465954168982)) (lf 53331750412361) (lf 8121016421)) (node (node (lf 4228112407) (lf 3391835) (lf 4228112407) (lf 4228112407)) (node (lf 9298010295745849426076) (lf 123158724870216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 123709622509769) (lf 16040911055))) (node (node (node (lf 630801) (lf 1729453183866994784) (lf 630801) (lf 630801)) (node (lf 3825541159) (lf 3309953) (lf 3825541159) (lf 3825541159)) (lf 125908377215173) (lf 53332690034767)) (node (node (lf 46732801122323) (lf 3408153) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941189365801) (lf 15301640199) (lf 26941189365801) (lf 26941189365801)) (lf 1053962173263995074) (lf 8302034753247350751392)) (node (node (lf 1269787) (lf 3277117) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 14362001448) (lf 12416639157) (lf 12416639157)) (lf 5704933443) (lf 59930565173291)) (node (node (lf 53328528777241) (lf 3440993) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819292335) (lf 119861129461846) (lf 12819292335) (lf 12819292335)) (lf 9150593986187843240136) (lf 140753462198480))) (node (node (node (lf 918828892453732484) (lf 2105593) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 12214902838) (lf 129205167055019) (lf 129205167055019)) (lf 118210990497987) (lf 123710025195735)) (node (node (lf 117110136348821) (lf 3359011) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661834789) (lf 12080021521) (lf 33538661834789) (lf 33538661834789)) (lf 15906480331) (lf 7315693667)) (node (node (lf 981886983952629915) (lf 3227975) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638576115739) (lf 125356405981236) (lf 34638576115739) (lf 34638576115739)) (lf 1531274456545656852) (lf 68726792478765)) (node (node (lf 6644080675) (lf 3309929) (lf 6644080675) (lf 6644080675)) (node (lf 17248542897) (lf 126458870415456) (lf 17248542897) (lf 17248542897)) (lf 12765561280206010400794) (lf 140754200232120)))) (node (node (node (node (lf 1335443) (lf 1711438235534458940) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 3539315) (lf 125905692565667) (lf 125905692565667)) (lf 5033746499) (lf 68725718556701)) (node (node (lf 927837191354318982) (lf 3383707) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 16644087928) (lf 12685025453) (lf 12685025453)) (lf 4899512329) (lf 1843297)) (node (node (lf 118209782161559) (lf 3522861) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307680279) (lf 15704342545) (lf 34638307680279) (lf 34638307680279)) (lf 14027448523) (lf 6913024039)) (node (node (lf 12684861589) (lf 3391829) (lf 12684861589) (lf 12684861589)) (node (lf 12685107373) (lf 117660227125306) (lf 12685107373) (lf 12685107373)) (lf 122610110881943) (lf 61030076833871))) (node (node (node (lf 581639) (lf 17249067247) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 3506557) (lf 56628540203047) (lf 56628540203047)) (lf 55531042086981) (lf 139103322218701)) (node (node (lf 3422740499) (lf 3391763) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 12482723847) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 141302345490653)) (node (node (lf 10330428896601853558792) (lf 3178809) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515577) (lf 123155503644696) (lf 1515577) (lf 1515577)) (lf 12396644407632502259728) (lf 8121016361)) (node (node (lf 10805829783) (lf 3539291) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705591) (lf 136352864600136) (lf 69823216705591) (lf 69823216705591)) (lf 119311441666201) (lf 131407411994831))) (node (node (node (lf 368669) (lf 17249067257) (lf 368669) (lf 368669)) (node (lf 89462576903014139050622984) (lf 1106053) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8412670172895966150788) (lf 69825498701911)) (node (node (lf 46732801187861) (lf 3522841) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450157) (lf 15704342535) (lf 1450157) (lf 1450157)) (lf 5167996997) (lf 9445746396616225063072)) (node (node (lf 10404224882845128286226) (lf 3277119) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622839) (lf 15435874344) (lf 16711622839) (lf 16711622839)) (lf 5839151123) (lf 58830516477995)) (node (node (lf 123705863954589) (lf 3228003) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325151) (lf 128657222615126) (lf 17114325151) (lf 17114325151)) (lf 9150593986187843141784) (lf 140753461969072))) (node (node (node (lf 253959) (lf 3187075) (lf 253959) (lf 253959)) (node (lf 1053944578930204834) (lf 13422862408) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023060679) (lf 123710025162959)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 12482723857) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14832738501) (lf 59930162520101)) (node (node (lf 1946378261) (lf 3457353) (lf 1946378261) (lf 1946378261)) (node (lf 11584834534455804051482) (lf 138550545711156) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 120960776315076) (lf 13429720636300764741676)) (node (node (lf 6644129827) (lf 3457387) (lf 6644129827) (lf 6644129827)) (node (lf 12685025441) (lf 139653010145376) (lf 12685025441) (lf 12685025441)) (lf 1810525) (lf 2072811))))))
set_option maxRecDepth 524288 in
private def p2458062 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x26946898a811a2b17143f94d13805e00ac6864d1186b61fd2687c45900ed34362a985729a170d6c19b4d099132244266ac7e91252291450a43f18f2e01da14bc3f107722a1407f8cd5052e29d4677c35f066d0a5e1dc80030272074c0d8815700b60164530802d005600a4000831f19de0a5a683c6150aed33be016802b10c6201c5448ced14e20c14498889b134a322c6774297954a0efc1e28a7902be238443f892514da0a5c53883051256225448682d904bd0a5e1b2839d08120e1c187880d052e0afc680c20504f933561f88a851a022a5454e83b903a6055c07f8a6314b629b466a889f0e92290c53e847f0e5a1e6c3dc87b70f6a027c55281d10ca61a0c41b8851151934164038a8919162a0466c8a8d1a07214c6644d0199ae2a7267fc7fd154933f64048a7899f7289467cca39146d33de44a8a371041336e41e8c9b995a24a21f8ca8519b62a740018139036203fc02c800114b2326c53a8113119a233c468887f1106221c475892511c622dc0af83f102c133ce2d987f887e3016c02c8a61005a00ac0148a6d07e22a540ed8cf3154a196467b8a7105c60c14494892b113e2254521890d107a097c15782d899ef33cc5528a6314b62984016802914b231f466e824b07b2027c2838487011616a42d98a81191626744cf889f112a290c486883d055e097a1f8ca6d0266016c530802d005600a438c8cf3154a32cc546865907e229c41718305125224ac44f88951486243441e825f0f520b621f8c35f14b6009c63e8cdd059a093c00f8203061e0c4c1d583f101f633d62d987f699e70d7c678c3db066d322e017802b191533be5408ce58b661fca64dcce5193533b64318ceb86ca1fd2674c8770fe5339e2de87f299cb00b401582e1060a0c94671cc2f1251336e54280ff19ae336c54a4ce190a2196441d4cdf8ca6169a66dccdb14d933761ab833699b7335444f8a430e9229f423f872d0b5a1e6c3da8653107a2a9266cc5af0d02169a66bc73f14d933565318a5b005e00ac4ce873f0e922a5453e847f19121cb454087b90f6e15cc2aa809f1512334e34685ac9267298452c87ef1446227c521883b1072146c4994cd194c6296c668868f0d22027a668ca6314b616b4243872b013e0f7c4244ccf8f361cba666c895199728943f749338f52022a44ec89d1265000e0018a6c99931ff45504cc7875e01da662ca6314b6009c2db854f10f61f7c36e86df0fc219fc341878d0f1e027c03b82d10346103a661ca25147224ac1824cc18ae632fe44d89a4997b15cc65dc3051973269465bc9db126132d651c899e996716e463d4cb1944632b65228a42994b214c3028820800703fc001810914ea32b454e822d194932be2a386da995b29d41168a6314b61cfc3a48a9514fa1ccc397847d0f72027c655c3d90679325641c8c779486227c51187ee8007000c1168139036203fc02c8a61000229645428c93153a325453a811318fa233c4688a711106221c47188b702be0b8c4848929113e251c63b808b056e0df41c78aa1195321b4653c35f0fe931de53a822d192631dc54e4c95845a324c54e8139005a00ac190832304722a54397879b0f6a2a9464a8a43113e24a443b824384861fd2649c73f19262a52652c35f0671328e1be8ca1913e251a63bc50714c6296c1af833b07b20f5c04f490985c61c7e016802b0609162e1af87f686f729f41b9c47f19110bfe22b84b084870d941828a70800708b409c81b101fe00b401582b118ee0de41bd8373000608e453a871f0e821c8c39f872514fa2a7463e8a7105fe24a444f89a9142a290c1218a851212162c3f44c9d90d61fca484c591107a154c5528a81120f218c482c5c90fe5090e2de8c950fe6217c552400383620ac463b837306f60de4116805914c2000c0008a59152a32741218905120e242444188871116238c45b88d302c2022c08986670ab61cbc399879b0f6a11845528591107a327e4d68a291491327654a822d027200b40158109150a324c54e872f0f361ed45528c951486227c49482ff193729c464cc365192f21dc3fa4c95907220f442586a90fe616e45464c938e9231e453e4c91916e25de5108976991f1ba43f44c8d88c21cca645c5550ae532262d885a8990f1e2c4164c858f6a1f7a641c8690b6e1a0436e4c5998b224aa640c555150131fe1d6841298fb0d6c19c4c7b90ea1fca63cc47f0e6531de02d8059000600040af826d11ce2466506891898eb0b8c1c7830098e721842e987f698e303bc2c04c6f875201da636c5b30b4d31ae20c84df0982110c4c08a3112d531a638987110a021e3c03b4c678e261c44280845a98bb14bc62e4c6585a21edc04f4c63909a20e2630c6e30ede1d8262fca4513f13176168809e98b71b8c3b44c599472289262bc10d0216314a62acb3f01ba2dd24f9ca1313e5314e11e823f184b30940084c5181a215c2627c89913d9313610b8b5a989704241934c49887a15ba623c2390649310662089a8988b11a45db4c43912a24ac1814c41913e267261fc5bf0b5130f651988ec987722d461cc063110622a261bc87f01ae21f643e8010986b0044031887d1462229a619ca3110f930c65118c2f948a24d2616c79300ed30ae1df8838985314b42d1869a984f11fc2d24c258116220451988b4984722d40454c21912e28ea60fc0330196064c0b9808d00ed) (ReplayFast.packedGroup 6 0x24c43fa824306be0d9453a8d6185c229c268bc6150c02349c5504d0b8852122a67fc7a7106d33163c68076921f298c52d85a7191214b4341809f08fe2a54013854f05ba1cdc3f08a910f1a1e3c66281eb00ed23863c187da863b28a44874003800606c407f831d021229d46858a9d1a2e0ee4470835119fd23861dc802b0052050c46b88dd112a226c4958a2d19ba23826afc78b1abb115c3874d179a92345a6adc7910f26066403b4d478f1a1f8268bcd47005600a40a188d711b6237444a8899113624ac4888a2d14da3194470ca71121233c43f78a7911c220244268aa498cb0d5c5318a5b005a00a466e833907ae0f6c1ec822d154a027c12f8d170e7e0b545468a950a8e31943ef4d4f83d630b63c88c2c9a8b0f6c66e4d0b80060c740848a7501fe353c1dc8d0b14e20d7c6a98a7906de3512610cc211259356661089a09a9f03fc001831d021229d46a78d5790ee355619f87f49a9f00a4015814311aa227c5218d4f1a2229c467888d7112a24ac016835f1aa629e41b883049aa70f3c19b4d4f909621e44318a8d154a0d6e32f883a863b000c0d880ff00b2000452c8a85063a0c6408988cd119e21fc441899111c6057c1ad8d491a9d354629787de9a9f00ac014814311ae236c46e88951132226c495897f145a24245388cdd07b62a943f78851151a298c52d805d14c200bc0148cdd07ae0f6404f85070cfe14f42d6846108f635362508a7c9a9711fc3964d479a8e35261a98a6c9a8f00ac014814311ba226c516884b0fdd0d6e02c81b10002296418e83190226233c44188e302be000c07f8a9d06b60ee41b78d0b14e23516678834d14d9350e41b8cad13a533c6016802b0052050c18488878642235a1adca9d00b206c40008a59063a0c6408988cf1106238c0b0815f11a2221c45b8983150a000c07f802f00560d6c19f88770fee16e42d98a8d150218042aa8577133a267c44f8895136a290c4ea8d4319e22a926a1c05d14c2001452c86590be21ac4284808b09861e9441e4d3d859a027a4a9c89713ad0d6e017802b0052050c46b88d9112a225c495899f13ae24245388d0b12a60d6c2dc85b3151a2a04300857692a7212c1ed887910da2a945468aa10cb21814359488f8cda1e8c41e435b86b61fda18eca85000603fc015802914ea0c7418d831f111e254c54e814311ae237444a889b133e28b469e8aa51a0a1fba69ec3bf14f234f43f74d4190a2198c69dc6b71a6b143c41b4953805600a40a188d7112a24ac12148e180b60164000815f11c221fc4a9839a99270d943fb488f805600a442588771a762a72190ca3912550c76001802b005234d4447822d063a0c840a188d7112a24ac1218c931539090e016802b0485324e6498a6c9a7f19dc2d3488f9a6a000c07f888f068e29b24f4ca3913d1223e017802b0052050c46a88d7113e225449a899f064a1f9c174857314f22a046728a9d111e2024552488f805200ac0a188d5113e24d419282e914f2223c69ec84d10062a8269ac003036200ac014884b1a6a0c740a188d511ba227c44d8a43145a34fc5468d41154a218c69e4d4180b229840008a59107620e433186590572215a69fc84b10f234f63f78a9c9a6b212c00180ff005600a469a8aa510c62a741a58d3b8fde050c69cca2d1a6f276c46e4d359096223c1a58d3390ee2a72447c02f005600a40a188d511ae237444f8895113624d4521899f145a223a698c87b151934be3ce87289a5b225c5134d2b94622382694c83b0a3620e2693c8011511223e41d83250fde194c3f38a9d0ae631b454048578116058445a82979466238a001c1b101fe04e40018297021229d40e98857151a223c1dc83db154a345c54e8d2586be325a68ec86d0fe9345e32f88511a492576263842e911f29d44478cef1539223e53a8a8d111e2a8442987ef1446227c52180590002345c53c815f11c6220c4ae8809154a197c41d883705760f2268bcaa1151a214c3f78a25112a24ac0168c7519ff3374538488f90e2348c538888f05c6200c53c488f805a00ac182892b112a28943f7885119fd215e53a81d300b22984000869f03b623ac47688f111e621fc441888b111e22cc470895b1386249c52b815f02c2156c42b83db154a19a468e8a9d10f2349c550802d1a2e344463a8a709a4f21e4016802b1a3e29c41718d17060934761ed8aa507723474550884d1a4b1fbc658883a9a3b074c1ed8aa5077200b40158d1d1a3f21cc5318a5b07ae0f6404f8027075a0d5c209830f06720a741018227049e1e2c2a38c650fad215e53a802d0056215c54e835f10f2342c2068a710712345c18448578ab629d45308a5910ae2a8468f82ad0cd20f04426808b0fde288c44f89a9148634862c88519106d0ab653a802d00520f341568cdd14e231d44958895121a346268fc55b1a3e251e02d8a61005a00a466e880514e22a641c78c7505c624a44958a6d113e22544a3890d06fa097c13482d890af156c34f8a7500ba0164530802d0056296440988731a4629c41718d21060a24a44958931113e225444d89a9136a28944d287ef1a2618a442b8669078217c42c885110115215e40988569a470eb41ab840c9a43156c3fe8d1f954a19a4016802b19ba347653882e3060a24a444f89a9142a290c2c887e9107a118438e879b1a371cb454a4d1984be29b268bc9311136)) (q (ReplayFast.packedGroup 6 0x103a6d7c3510fdd36b66ca88209b570f542074da98aa6369e06e85709b4b0d4c57a4da388c2368621884aa90ff2c1439e8c85163921f643f887c9b3f11a42c84d939b262bf26cec33f0712104a6cccd991459366e3b687e09adb02bc6b64d99997e15c26cbc33f1b2b28ec44bc897144e1fba6c9c3db0821364606e83029b1f022c3d588bb139e283a6c6c26504d617cc2f8815902ba12fc25c8c34987f047c61f4981946226026c5c20306620c4a6c4c6e10dc630343d68c129b0f208451a889f148630aa6a3c54d1a8d331e1d88cc69b0b13f427c870e9b071ee4123872e9b0307ac32086d898cb121c6324d7f8a0601dc32087989afb059c2fe4d7b89fe116a6bcc4851aee1cb42d687b90f6e049c04f4d778046121439687330f7209326bacbf50b722f6a6b9cd73176e16e45d94d738b7a173c5ec4d7189fe117a6b7c7b90fbd35b6033806901621e643f04d6b97861d1c6044d69806a00dc53f87470e262a4a6b3c34d0092050a6a6cbe50b662f526a4c2e105c62e0c4048b989a6b34cc5dd874716bd34ce39c873b16a5349e3fe88011836347e32c8bee93f306fc0e5840e8bdb208c51a889f13f228543b085ed0fd1346e2e886dc9a330eb41884d0588fa1cb2681c7b50e5933f63da87d699af19fc36a4cd188fe16a2666c54f095d33263f082c50fad330e101830e92ff284c4bf4c658f6e1cb2495cccd125530f6016802b05c2330c3f74a618eda1c3a52dc22d0e69274632a86b293971ed43974997877e0d6a4bdca990ede2a424aaccb51449251e116872e924f227c521883c9223344c54248dd913e26a42c848db903a22566568a3491172a74699800314d2220e1b387f48c5317043f9437b993620da156cc9f0b21090e51489ac80bb31042c8405b948a26a202cc8770fed000e1218a9d1a92000a002c08b079222e4506895e800700140848a7504862a74083800301fe016c5528cc914ea2a941ed8cdd14e201743f78d0300b229841bd8cf103b623ac478887f1116256c4938a75154a0f6c404833d14f208b4156894686f70e3c67e405d87b63374538802d005600a45128a2b145a225444c889b1256244446e830902860e240e9833d045a29b412f82d510ce103a02dc05b00b22984016802b00520dec4258851109a2a34550888314e201745408d13133e269444a889b11ae24c40a183091212076c1cd88ed1466255202ecaa100ba0164530802b0052159c4008803151229e42ad8669121224a4495889f112a26d446b85f3028618a40ed8c3d1385220e015802919ba0ee468f81d30286236c44c8a6d122231921bdc02b0052009c3f78a25145a225444d892b133e2374689814315020dec538890914f20f3c19e8a6d0e7e1d143a48a95152229f412484570e261c3c152822486f71fbc51588991222288c44f8a4300b22984016802914b233741ab83b9067220ec41c835b045a19c40ed88eb10fe22cc04582af1a3100165428243153a03fc002835111062a941bd8d05134a226c498890919f90dee666837a910703fc1218a9d150a0014441835100b229840158029000229641bd889511ae28940a187ef035621444cb437b805e00b4015892b133e0c143f3857315020dec536488384862a741a8802d005600a41708305125624c444a889b11ae25ec51289a50286090c54e87ef020a03fc4418d051549220e42581d300ba0164530802f005621344288aa1151a076c47688831386335c54a89cb13a22a024e5c02f005216bc31d83730b521b7c6a68a7c800b090c54e8d4900091a9e3c18710800b090c54e800514ea03fc5388a8519ba0f6c552802b00521a9c425884d10a2349c5508a8d0286074c68f46a784862a740028a7501fe29c45428cdd07b62a941dc805914c200ac014800114b21fbc5118a25145628b444f88951132226c521899f12fe237441d814303721a9c4cbc11303b624ce4668a3111d50dee39f874906f514f62868d34800b03fc1218a9d1a3600145528cc9150a14f454686811266335c54a49338f6a21241ee8cd10e5d243e2a78c828a7b0d2c42987ef144a22544cf8d071502335c5428a9506e629f43a48a6c800b090c54e8a711a362a140998a6314b6009c0028851151a29b4027873f152a1d2453e85b70a9e11fc2574005805200ac1218a9d06962a1407f81051a4e050c0e9805d00b22984017800514b21fbc5118a251456227c44a88991486267c488897f1ace20e441d851b0d4e2a340ed88eb11e221fc44588b312ea272c4cb893308e619d429e8c8b09422a0453e85af121d359e016802907720c8c1df8a79073a103c16a8d189a4f235c46e88951136267c51687ef109a21445508a8d075a359c5408c8b1a4d359e53180270b5e18ec2c0882d01ee30b26a6c4610a6a128268dcd1b15090dee1bd8a949a37346c4338aa49a0f00bc0158d069a630e741874d1b9a6200a40158243153a0d2c42587ef145a226c46e8143145622644bf8a25112a267c511889f148603fc35388370f3629b439f8d1b0e7e2a543a4847f14f91a9e017802b0052194c35386a30aee2a042d385ad0b6211846a649d18aee322c31248bd93a2224e0458893117935961c7837e997b154c65e4243848604246928a749ac7156c32a85f28487355c1214d17933e28e44ea4243950a21dc67485b9151a16cc540802f0056345c2bb89a51136) (ReplayFast.packedGroup 6 0x394a72cc79b107121fe412887f00d201942fd8e57816202b4326887b0db9395651b881c9ca72c14728c0b101560bfa70fc15515e137164aa856e996f21bc36e4a438f16371243fc78b016202bc717482580ca01a452186cd10fe2c342d788250c9d26964d28cb70605374e218856e904b02c405788249b6337bc58c4c579c320c9a43fc87f164a01a40328a430b8a193c2e98af116122c442ad86cd0bfe315c5968669135231fc57c49a981ba37fc4ce8a45135238146538afc98af290c43f8b2500d201942e28c5698ff02bc056836518fd238e08480dd05c237fc1938c2f133921fe588806500d2238c3348b2d10fe315e3fe864e944f0c9c62b8324916f22dc045487f9622238c3348b2d14861b3405880af10fd267e08484690b2d238e5218b110ab61b3455580a10bfe36c45968dd31c3e1fbc5128a27144628e45148a45133e26dc50b8a49135217c42f98837107616442ca82bb0a3206dc20f80bd011622d451988e313063944584863b1c7a2ca2728cdff0ade05fc26f815f09860ddc3ad87e89c3f1b344268e1f165139063c5870e9ba736c45968a430d9a02bc056833f1ba6104c1d68af91c230d3c57a4dd3867e290c36685ff165221347204db194861b3405880af00ca01a46d8864f10ff170c43f4db18d9a3842521cb1100ca01a458a86490c9a36c46e985cd164a16d458685cb160a21442ff855b0caa290c41b879b1055290e5248a43145229144d689d30b22125c3574db1816202bc6d88b2510d6209641287e09c9f156c32a8e049c2302c40578e109b63374c2bc85ff1b6216c4726cb051beb1d2457a4db1962a19643f58af1161a177c2ad848f1bea28a44eb8a491b6137d605880ab135a37d26d8c85106b6196441b82bb0ab62aac05086b30d5e075429e808b116628c44c88db1144a28e44db85f109ba14ea6d8c85106b60ee405780ad1b5e2be41d68db09c97022c45c8a0d11e20762724c79b0fb927664ed89d89c6f11443874e138ab638126cbc76d0e21227e43180af015a0f6c1af84108d2b0e24410468b871e20822fdc68b10ce384c34a868b0bf62c342ff889e926b016c4e9489f965202c405780ad1c922bf471b889f1c96104244fc0af015a0cfc1b28363164a2bc46cb810910421fbc1c48a23081e227c1dc83d5126a37945804e37816202bc71b8e4b908e1f7a71bc0af015a019c0328e37081d392605780ad00ce01941ed8e4b082138de40483b69c271a545948e131c6e2c944298b150d763922725c40f10120d5c1db4e4995ea1d247218b049c8f20245804e458f6a1ebc58e86e9164138de34585fb1c2602440468e370b8a391234ac5fb1c26024404686350c761a52722c8070d2938de42587f29867004461988ea8d1717ec7098091011a1a6c315869c8bf7384c3458b2d1c6e2ca42fd884b109e213458a8d15164917ee2fd868b1c6e2ca459686530bfe38f605880af1c7905160468aad028a032409445fb8d16024404685fa9c8702c405587450962115c58c4e41815e02b4208841307720e2441d8e3f912a208271ec7e10fbe1db43cd8e3b903a225441b45fb8d7e17ec34c4e09816202ac3a18e089c7333e44ea4e379c26024404686350c761a6271ac1570be538ce18e89d68d1701a434580650d021ff43264e1380d2019470985fb0c9120ae05880af0fbe20ac3ed4e31816202bc43587de9c5f21c43f04e2d8f3620da648cc91011538ae05880ab08fe16f42574e298b7a1fe2713c0dd0609384e35d86bf1c261fcc5924e25864a388e5248939945224e24f8ca2913e138865268cbf0add384e70986bf1c3f02c405787e10f1637866f08b189c3b047c1ae81529c27384c03480650ca219dc3274e1b8f161c4270cc9b113b624ea70bc9ab1472285a70ac55308d210f42c88c410add384e048808d00d201942fd864f0ffa1a72708c7df0fc21ed43c58b1d1c1f1cdc58c4d93815e02b419f834b1b25254e4a98a2691370c14498889b134a37fa02ec05d1bfd383634a88070d35382e1b28af89c1312c45824e0780b6288a702c1090b29380e2578b049be32674084889f135216524f6c9ed060537ae2ff86da9bcf154c2b74dc78caa37aa6ddcce3064d226644c86f51b762c746d1c73b15e927b602d8928913337e42e78b15165a197c2e48b090aa6379c59086e3016202ac6e38df1133a268c44f8899135227b42c88da30e1537c62e48b090b9e2c546ff86150c0237c2700c35f15f937fe2a985709bfb075435b4dfb84921cca6fccdef160937de3cd87de9beb164423084aa9be737845924df1962220045944c7d98fa2bf26f7c74715e937b632f88369bd7201c5884de99ab2208a6f3cde1164a379c1b28af5042e2be26f3cde1192e2c926f2c2e9064d378e1dc83bf081e0e8c5804de18e8a2bd26efc33f0fdd37762ae887c9bb7200434e4dd990de20b26ebc871105937563b7881e9ba71ff45964dd18e862c126e7c5570ab230d26e6c1411b9724d452288d49b8f1db43b78dc69b9302c40578d9a9b8f2ca46e2c0b1015e21ac3f04dc385d21fa26e0c79b0e5936fe4388b28892b165c24a813e910328cc4404c3b9876022a6dec1090b2d36ee05880af00d2019c3da885d0f321f6a6dcc109065136de3b4876309c613026dac0d90605343606e8d0c90bb02c4057885d1909229e45380629b67194c36d4db190e2))) (q (q (ReplayFast.packedGroup 6 0x22c64ed88b0931b276c4de498b93b626c228eca130a3913c650984f0857b284c15e48c194262302100ca1304011fa650f87e892d328743f4496794321fa2491ca150fd1248650d87e88de72774379491f93ca1bca48ec9e10de523f64ef86f291f7278c37945659336159228ec98f0a3913c64c584f091f32634278442792ce109a47bc969084d0af649182bc91d3248415e4295923e0a52460c91d0529080647d8200917f23e410048bb91fa080245cc8f7040106f647481bc818f22fc06348b19182031a045c8bb011522b645c808a80c722c403148ab9156018a448c8ad00c500464488010911b2234008488991120042442c885002135e600e8d789aef00746bb4c53807a314a780c7ef17f5217600e885c9a5f1ba46974e8b86ba3a2a6c0c8731b0130f61a28c3c822300ec08842d9814e0b620ecc0a503b1076e05281da81c700ac071421b805a086a089c03b0225043e01d810e848300f4120446f807e11ba239c03f08e511c601f8470888700bc2214c6b805e31aa220c02f0881111e0178446888b00bc222404b8052012a29dc0a90a7514fe054853e809b00a402640e18056038277fc3651a6131fe4368c7e9d0302c47404d0b808e342a6bdc0371af535c601b8d70891b011c2464489808e1222245c0470915014602080508aa302c42a840f9806603e207dc03301f503f601980fc809f010402741ef815a07ba62ec04718b930a60e68c288253010c094412b808604aa097c043025d04b6021812c849b01141264131808604c222dc03708b508ae01a822a84a30114128424f808a093a22fc03708bd117601b845c844f00d41134229806a08a2112c035044939b627a8e6c9d0f3a247434c8f8db61b540f685dc942f28e450b8c8e9dfb14c429187de9df71f6429287e09df30d0c6254ef790a62f224ffca1313fd3bd623f85b7095128de51b87ee9de70f1441c4ef198ee37b2496ca29125927ee51c89fa832306442064edf8cbe3b2a45ac5210e5922a677187a3011622d451988a91dbe1ddc3ba80629ddf11342174a37946e2892776c55b17893bae2a686da9dd3034c09e4ee78f0e1e2403b4ee5831a2082459c8b301150a6e14d827c9dc7186c770c39710413b7e40f881d072e0e5430c80629dbb0aec15c83249db70f1c76cc66510753b5e06c839706053b560c68302915f018c4e788ae9da719a4768c55b0b213b3e3028bc69d9b1f6427e87de9d970b840848343065238642cc4ec9864604f2763c1eb081d2206440801092e3273c4b8496f944225ba762c0d106053b0e4c9896d946625b2760c5d50ff53afe3978bcc9d7b074c2044ebb8f363ae6230872c9d6f181440e4eb582122ce2759cc9f1c0928de51c8a37103d3ac62ea87f89d5f1964756c79d106d3aae2ad8bc69d5321ec753c54f0fbd3a9603b8ea388aa1c3a2c7c58f065133163c78cc492eb28c44ba4ea185d20efc1bf4e9f84920cf274ec47d0e653a6e0e581cf18d93a663f78e070b31380651d89d70c3638044104e97878e19cc41d4e95870e2034165827c9d27191432180769d2318fc32080769d1f197435b850b0b213a36189830f033e03ea745c3d902360cda744c807101e2eba743cbf31d0b20245d04c6798ce3a0e01b87129d0313f42a84e7f942e1fa273ec43d176934f60228d3c9cf700cc01b85829cf32e745cd8ba11cef15546244887910e0c0a73ac2e305c22e0a739c5b30b0139c6572809e9cdf072c2d64e178dc21b8c6054dc39b86385c70248b3946222ca736c42b09a939ae5f785c9176939a63f48e170b21399e01980370b09382e2308e0a9caf022c08788b9141a234a71ec2e30601382e07f859691c7382c4718b1d1486368c58c4e0b904a2ca4705862b162a395c71e4e659476208a71ec8251c1618ac58a887f0bfe2ca44038b2d10ee197c71e4e6390be1fca730c76f1039382e47185fb016202b403280690ca221d436e85cf160a2c743a08af49b931eb439648e1816202bc3d688e0996f172472849eb9ab215ba4d0ca291341238e6748877196e238a4d4ca2913d5238e3fa8b2910fe209405880af0bfe37243ef87b5165a398458a862b0ba62c2457885531352238c40e8a3b145226842b880dd1c15238e19f883306be0d9457e88e315f126a62a989a91c15398643f8b290bfe197c4278e3c90ff2094400887e91b328a446c487f90fe398272bc84f1cad21fe43f8b25161a019403485b30b721942730c87f19d22c9272fc8630fed395e4038b2c9cab21dc6494e0f86be01624beca2912f921fe58685fb00ca01a465b8e0f0ca221fc58e8af50e922c14729c5b1184d383e2fd80b1015a21ec36e85b71c9938266d28af09c07365440e4e01830e1aca65bc801104924f64b2893c935b201c412487f8e6e1cf458c8b050b62394a42ec021090a04a42d6482b94723952412c5fb016202b40328069104a20ac3248cb70c9d20ae43f8b191c022c9441285fb14ce01a4707882b161a1694242847f08ba3822415ce01164a395c31d8b15162219542ad8e0f10fe2c6441280b1015620ac42e879b165a214441b8a49145226b42c884610e86380a72eccb1106d383e7008b25163a21fc7074e019cba20943f94de3815e02b41dc8de31c0210426f1c0af015a378a72ec86b1cad396e05880af0eda1dbc3ed87ad1641395e2fd882500ca01a472b4e538e7a) (ReplayFast.packedGroup 6 0x1b9437380df01ae0e2c43e88a71e9b184c7a0c43f0add1be637c8f410ffa30627a0cf410df13d2e3fe8bac9e931ff45e94f478ffa2dfa7a2c7fd17f93d067a08f438ffa301a4c2c4c3110a26127a0c7451e493ce63fe8be29e672dcc32a8b709e4b1ff45b24f2397922f1c32a8bc49e2f1ff45f846f99e223cf437c8bd1153a2fec5b18ae3180a2fbc5d58c1917c22df4300855505c63c5c5248a47149a26844b3898f13b23ce46ff4f1797560b8c300821716462b8c5928a9f153a2b74799833f06ba2d1c44dc0dd11351be67978f3d1e223c5c37c833f06ba1fbc5128a23145a32d4190898f00b632b44ec883b106e0f0c1e08f2305c624247928b5b16ba2d545798ab316ae2d642ad8f289e4b20dc1908cb51e822f2c5838ac7178e2f1459c82170ab61644182899b0a32034c3728f249e833cfc06e8305042e2fd45ed8be90c0237fa79fcaaf15de2cfc7988b3c9e7b37b460d4f3b871630d237cc6f917a22a7454f8b2517f62d8c5718b23180a2fbc5d58c1917c22df4300855505c63ccc5248a47149a26844b3898f13b215c479cc6e50dce3cde2f986b3016e05fc06e887d02b63cd647581d89e670b8c2aa8601042e20ec41b83c307823c541a68f3113ae27544d0824312ce263c2b885910dca1b9c2f980b70a323092798c5550c021abc359853d115a23c40ec817d030a17cc2b889a113713c5641d8f3113ae2754496898f1e2a38f2798c83b07820f0c17186af0d6614f40e98c23081a260c1c48cc71c7a136c4948965124617c437286e309851be637c8f2f96a23cb63a28ba49e430a5c61146f99e423c9c5ad8b6516ba2d545a68b5716b20b8c2ad86011e561be45244f2b8c0229bc57a88370f363cac4eb86f99342259c37c856e9e571abc359853503a61f5c20683b118593ca63008a25145a32d44c7899b13b215c42f985f10dca1b9c35780b70a123092793c34f0e8a2dda790c7ef144a288c5168cb50642263c02d8cad13b220ec41b83c307823c8c17189091e422d6c5ae8b5515e62acc5ab8b590ab6164430085f10b2a266c28c856f0ae2106405a8f258dce3092791cb6f16ea2adc57b8b7316e218042aa85910ae21acc2f985950a32061405b8135184623140704f218fde288c656883b07820f0c41b8a2d13b2016c512898f05c61d145e58ad7162e2fd45ed8be90ab61644300899b0be2146435784250eb61374611898309853c7e2ad85949e3b1acc6a0861318753c5e78b8a491a5a3c6e3f78f199e320d241a78b689e332d341a28b4e9e2f2ae441d8b8717122e345a78b69171e2e2c2a9834f05c6085c30087ef144a0c844c783011e2b0dbc2f94f119e223c4c5f3866917b13c4e32c865f17ad3c465ff8be50caa2fca693cd2717f53c3e17483249e1b2fec3028bee9e17148c29684ae9e1303dc783c3ab06213c16084859895932b245a54f039e062d3c1a98b329e070d2c1a48b2e9d072e4c3b78b8e9cff2ffc3028bf29bdb3024576c74516cd2ba60e181ee95cb331403b84590e292b86123873495bb2e545d58ab918352b666028dd518252b56228801715aa17ec31b8cc50e1d2b562c085850896177a294c52d0a5210ba568c06f00d619347334acd808e010c2d44ac9966a2ae45994ac597f218145f64ac1982e1dbc6044abd806a3a0a55cc3bf10751a5e01a803306251a4e34b809b0d252ad604b80930d352ac60e6812a955b38641944a9b81560142533cbf50c0a2fa252fcb8f14522da251ccb3d02122e2a50eca1d14722072522c583034215fa51cc81f071e2dd43028b729467270c3028a0c9463011c02287348b1b16341944a1f840a287a514c21718e9288618983110546089a50eca1d1039287e14c8224943b2e8c3028ba09437213c6f64025950e009250cca831431285653b8a1494272a8c5094a0d951e2832502ca9f140927d655389f493cb2a6c4f249e394fe278a4f0ca7313c1277e53589de93bb2a5c4ee49db9526276a4e7ca6f139d271e53d89c693872a2c4e1409f94ce027a4b1ca6712c50106018804080a300c4028404f8062013a025c0a300950136051804c809700e4025404d8072013204fca5f013d007600e809e8037006c04f40198032027a012cacd004928665648024942b2af40124a1395d20092506cad500492816572802493eb2bb401249e595c200924f1cac50049278655c802493bf2ac401249dd95ba00924edcad90049273e55a8024938f2b0401249c395a200924b1caad0049025604a80248127024c0124047808e0092022c045004901060208024812f025c012404380860092031c96300c500464b1801091eb258c47a48a592c62292465c9631195022e4e7808a911b273c44649bd939e271a479c9cf11e52476506891c915b28344564891941a2242444ca0d1111261e506898691fb288447e456594421592442ca21110926de51089f4928728844a149039442240a468ca2111a1231e51088c69147288445146f394661bca4daca33140926c651989c2930728cc4c149179466245a480ca331201231651988c492b728c44ad491594622452466ca311199259e5148966884f28a421348bf945222fa4cdca391cfd031e51c80c6931f28e44db494994722522491ca45124522e652288b892cb29144da429592ca0a5245dc965117525464b2895091bf259446f48f993b623e247bc9db11ed)) (q (ReplayFast.packedGroup 6 0x3e4e2e68f589f0b1ffc5a248c1842e0b8c2ad87eb0ace3e1449189691336248473489d31252262c4c68a47007e3d0c2ca888b1f023e3c7a1821705c6156c2f985f10d660dbc1838e3d026a0cfc1a088c09f1f1fac44580ff042e0b8c2ad86070c0633bc5cc83411c0a042c71e830501c60e2c46388aa9f0306dc7a1803f078220dc28c88ad116623244788f8f0be61acc0ac8f809f1f0b8c3038603114e0e2c1838e3d016a0d340714f859f0a30747c6c3bf1f17329c5cb4f858dc63c5c3718ca7077e3e0e3ff8b929f030dbc0ec834d1c793d2e05e85f89e8b283c3d54c91807e0f0441b8519192211c27a1c0a9014a1ada78bc7ff182d3c565ff8bfd16ea0b8c3ff8bf90dc6266c5238e79994e2ae45c646f98df20ee473c8f151e953b061b08ec09e2b3c5c78a4f3997ea2f6c32a8be89e2f3ce47a286551e2d2c46588801d0032006c4e14f159e2a3d0c5e58c0515222d7456b8bf516ee2f6c5f48f63869e0b8c2a986010fde28945118a2d196a266c02d8f5d93b216447a4cf270d5d3d0e7a48f4317c22d5c5428b0b15962f5c5b88bd9069e085c2aa8f5c9e873d147a18f5f969a1d145be4f438aa63d7c7a18f249ebf2a245678b0f16b22fbc10b834f1ebb1fbc7a78a249e871d147b14f159e2a3d0a79ec443002225ca793c4230a1615c42b780d7092213947c04f159e923ce478b8f451e8e1fac7b18f249cf33c4473c8f151e7a20ec5248a471342090c6968f5d1ebe3e147c5855b0b2216547c18b551e4e2f427c1c98f191618042b885f10ade02d420f843d1f053e2e5f08f2716ad3e166028f2716b93e0e7c58f89169a3db6171899a9ebf2d645f78f279e4e1fba7aecb5b17f63c9c7804e799e222e8c5ce8baf14f22afc5d28b6b17422e7c300883b1f1a15545248cb5131e090c73c8de71bfe17cc2f8848f0872037c06b8f8e9e2b3c4478a8bd517962f1c5e28b6f17a620ec2ad82e314923e144b34f159e223c545ed8be516ae2f5c5b88bd91076085c2aa8f5d148d3d661b387f69e2b154c78a8bf317d22dcc5f8883b05c629247ac89669e2b154c78a8a9115ae2fd45bb8c090c020b8c41d8a49148e29344d0824312ce263c4ec856f1bfe164421185f10d5e137c24880d71f053c562a98f1517022d345ba8a71107618045248a471342090c4c7856f1bfe16442ca85f1087a10e405a8f8a9e2b1fac78a883b17fe3d8c5b34f1585c6154c5248a471342090c4b3898f1916164478a86010be214447af4f159eda2ff237cc6f90fd63c543fe8bd3175a2fc45fe8b7f17c62d9460386551ec53e464b28c5f1b1a1d8a78acf111e2a2e8c5ce8baf14f22afc57f8ba516d62e845cf86010aaa3e3465a898f1cf215bc6ff85f30be2123c21c80df01ae3e3c4c5805b149a274c41d88370d6606b428a82bb1e433c840af4f8f8b2216547c481b11336057c172888511c93e365ce8ba3174215543008aff157e26ac4ea8a470b22165435786b3107620dc28581ab0576224c456899911ce3e1c2f989b9134239e42b7848f087e14ea7c3c1ab017a05f40af48c182b2056c4d589d50d5e1acc0e984dd0a12076449988eb11da164c2068411130222cc61c841f07120b5426182690ee6230278acf111e2a2e045b78b4d16ea2ddc5388ab715ee2dcc5b886010aaa3e1c65a898f0ade17cc2f8843d0872056c0ae8f8b0b22262c526883b106e0f041bb85151846266c37388809f173e244cd82ef0e763d827c4c6e10dce3d827c3cb6f16e215544d58a470b2a2ae47bac0ff19de2da278ac2e31e223c545ea8bcb178a2f4c5e3855b1eea266c7c2c6e31eff1ffc5e74f7b8e8e3d827bacbc70ab626ac5238595157203fc6778b869e2b0b8c7888f1515222b5c58b8bf518122f6c5f486010ab63dd465a898f133615bc6ff85f30be2107406e80d702b6137c7bf85911ef63e0e2888f81888625ac4ba887d0dda11c27bfc98b00b629344e9883b1efb0f047984f7b8b22165428884910d5e274c656883b15723de61e08e569eef234445b4f75948e3d6e55c8f55994e2e3a78ac2e31e223d542aa8f1516b62d9c5798a6d156618047ba8cb5133615bc3808f5a9eeb2d5c2aa89ab1ee7291c2ca8ab901fe33bc5a74f7195723dbe4cd8a469e2b155478887eb1e2a3d8c5ff8bfd1eda26ac5238595157203fc6778b8c9edb0b8c4cd8f6b8dc63da63ff8bf89ec7155417186011ec626ac4ea85910b2a1abc359850b111606ac7b48341069a24cc2f989b913423d7c4b34933835605640ae81d91266043a7b4c0a90a1600fc10b85551ed21b943738f5f133a269c4b2889d0be617c471e815902ba137479d4f5f8dce1b94370803f0ade37fc21e80d71ebd3da605482170aaa0b8c4b389690fd226e465f889d0be617c46ff8e3d02b2137406e838b1ecf07647b2c89111e13d8e300855505c632d44c7899b191615bc6ff85f30be21b8437286e70dc610f421f80df01ba035c0ad8f610b22016c4e986af0d6614244c3c1d90986261c4784f61807e14447afc471002225e278ac2170aaa2a1c5f28be3161a2c2c5658bd90c023d744ea8a47157220ec5c483c307820d7c798834d1e293d765658b0b150a3d6e6aa8f4e9eab3c445f98be716b22f5c6aa8f549eb31b8c7abc7ff17d93d562a98217161e2b3c5448f4f148e3d4e55c8f51994e2e2a7a7c2e3196a0c844cd83051c7a) (ReplayFast.packedGroup 6 0x3eee12680230406319a474c03f05c62f3430088e91f732ae46538b909f6f327c41b4fb581ba3dee300857091d3292452689a112ce27647a4471d845e3c4438e8f7b17e22f8c60e855b194e2e5c55c8a49048638144744fb395720efc1a082391c463c3a7d8cf9316613ebe1df8c469f5b162c5c44fa9820a08b41188fa89f570efc1938325020a04041168fa9846a22143978733116e1e6c23084bd0a6e14727cfc3bf064d3e0e374879d1336291c41b4f818a5e12227bdc78b14861c3c55e84590fe615e47adccc710593d563ff8bbc9e97082c70d471d8ace08bc37a8f110e3a2fc45fe8b7f18322f8c5b28c1d0ab60b8c1a787ef144a288c190898f133632b479d471d8e3a3c5e5a68b7d0f161c3c22b87218e922db238ecf110e3a306c5f28bf30ab60b8c5b3834f0fde28944cd8a2300b616442308f170dd230443c587110e5a1ccc1018f5a8e3b3c4438e8be116ae0d3c63b88370f361ffc5ef879d1e962f7238ecf110e421f8c7aa8b631f0229241218d2d0b221fbc2308f190e3a2d7c6fd8f7a9f0320dc3cd87ff16c21ba47a58b5e9eab3c443908f55149234b47d087e31f3a1ba46068a49048624e417185910b2a03fc7c08461181a1ccc1168f831bf62e541a083249f0711847bd8c0c9f0311841dc83bf172a3a7c7bdc72d1eb71e2c3db87110e1e089422b845905be15443f04f559eb6263c19087e30dea20dc3cd8f55069e3dec3ff87ef17da288c374805b17d63ae42c84f7b869e242441d83c1078620dc3f185671e762b4c58987ff17f21bbc378875b0f4617e445b815d11093cee1a7890910760f041e188370fc61fbc5118a2d00b627642c885951e8600fc21187270a323e0445b820d1e7623f2390c2e31ef62d642ad8e691336118452388370e421e6c3968b5e9ef70b8c7ad899b0ab615742af8a89159e2c3c5f7834f0fde28ac5118cad107620dc1e183c10f361ffc5f6879d0f462fac45b88850e5e0834135822d04013d6e5128a471f423d5641b879b1f3a1e746068f4b8f161c3c3eb872d08ae116437cc5210aa108be788836b0df208bc6038b7718122f6c5f4855b1e9630147ad8a4904863e4c5a08e051ea93d2e5ed855b05c62fd458b8ad716ba2a442b38fa1144a288c5168321131e266c02d8cad13b216442ca883b106e146421181b7078222dc7c087ff041a300c79dc8850eb63d2a117c36b0df2159c788822f1e762fc45fe8b7f18322a845f18b65183a156c7d082171f3d3cee79d8be11ebf1d145ab4f3b9ebe3c4479d8f831ef62d647d3c74517dd3e961e18fa3878230ea7bdc2e30ab6248c5118f7b18363e845b34f7b85c6156c4cd8a47106e1e6c7bd8b630e6e39a475c8b5e9ef70b8c2ad89231446159c10b8fa1153a0b8c2ad899b148e20ec4b4898d1316248c49489d31ef639a27d0c34f0fdd3e0e79d8f110dc63c5c7ab86e31f0623027cfca25144628b4190898f00b632b44ec85910b2a3e0441d4f838dc63e741a787ef19623e0a7cec7ff18253e0e10b86e30fc6159c3ff883b18262a641a787ef144a288c5168321131e016c4ec85911ef73e042ca4f3b85c62d6c5f38bfb0ab60d3c3f787ff144a2fe478ac6e3133508be2b38f11045e2f945f18b57150a2c2c5658bd716e22f6410b82e30ffe2f7c37182bd14922934496893912ce27642b18561194e2e241df8341064a0c9c71e830504620e341c5888510fa22ac461860301c604d435942bd9572329c5c4422f8ace08bc5f98a89159e2d645b98bf1042e0b8c3ff8bed0dc63d4c524892d1272259c2ae855f194e2e2c1df8341064a0c9c71e8305046204241c680e311122322117c55b0fd63c5411783b9057a2dfc5738b2715422d9460e82e3042e0d6c524892d0486259c2ca86e50dce3dec30386031e7623a67c98b48857b0ee42ad88e917022d341ad8f831492291c5258a4d0486259c4c789d90b22165417782e905e22da47ce85f10d5e17cc26e815905793e763038603057b03fc57b8ab714e21ffc1af8f9316f61fdc19c8b310b9208b40838b6d08ca119c44288b711560b5c3d28269057923a61dc855b05c623a44b4899b1316291c41d8f93169638147bacca7173123a647486e31e2e085c37386e50772156c3f5835b149229347bd892d0486276430386030b2216547a1803f11163cec7ba4f9b8b9a0d861b087f69eeb1b8c7c98f84845f156c1178b8116fe3e0c7cc835b1492090c4b3859505d23dd27ccc3bf1f2f329c5b44f8f81fe0cda7c1c6e30ffe2dea7b9c15d186908be2ad82e3045e2d9c5b288e912d2266c4c58f7291d31b8c460c7ff16c108be171855b0fd623047c1822f183a0d6c5248f7b12cd08be171855b0fd63e3c49189691336259c73489d31316263449b8a47129600fc7a186af0d6616542f985f11076142c26e81d30356222c0ac815d083e3c5c6c6837d07120e2c206840f114e0cfc1af82d5116621f45cc8edd045e23a27c7c7eb0dc63dec41d8f169ef71b9c37286e10ab629245238243131e16442ca85f30be2222c0ae8f7a9f070b8c2ad85671f06248c4b4899b13a624a44c58a471e86165441d8f8e9f07180c30382170ab61b943738f8315ce2c9c5508c1d06b629247c9892d04862d242ca8f3b869a040c79d8e3c9f071b8c78b855b06b62924121859501fe3e0a7cac881119e043a7c1c6e319de3e4c7c28e051f05)))) (q (q (q (ReplayFast.packedGroup 6 0x2cf45da80dd060a0c0c6b3820d04260e343518da70aee3eac21d88a6986730cc5e38f8517d22c3c5678a89149a2764524892d13420b8c3f985c10b7a2cf45da834d01ba0c14181820b041a084c1c68fa9114e3eac7fcc5731fef10c43894fab8aae156443e4fa98c263f127c2c7f30b7a3cae3a38bb4986729244d08c331efe15543008da70fe617047c24c338fe617042de8d551492268452382e31fa229344ec898f125a1c7c79585550c02259c2f98da70d661bc40ac815d02b62abc61981d89e57292449682e30e3e29344ec8f43148e3f4449c8a4b158e2ce45d88f2b12ce3e0c3788bcd194e3eac5c34f2b958e29344ec8f43149224e452582e30ac61d045e68ca7170e0efc1938fa91e1d31262aa860118913ca63a38bb091830b8c5b28b5516b21554300865911822d8c7fb88370f363ca45ae87ff16c23e0c7e68b5e9e53196441d83c107860ee42aa8ab314da2bcc7948ddf1e553fde5248a4d134234b44ec85710ade1fbc6d786af0d66034424d833f1e322cbc0e98b530b7e3fce08f814e91832d6432c8b550c0215547f988c09feb03745974ff3956629b457982e31fe6292452389671292263c7e886f11b1a17cc2f8815902ba056c25c84bd110a22ac45b838b07820df27f9cab91fe3329c5a74feb8ac622127e9c7ff18051e5e3cb822f1fd62d746728b630e861cdc5a98fd316bd3fae3cb822f1fd63394602873b0e8e2efc7e98c0c9fdf2c6c56d8c3a9fdb1d145f44feb9fbe1d1439f8fd318013f7e3a28f638e922ee23cbc22f1ec61e5c3298fdf16b62fec7f58e531f9d3fae5fd8fe98e922eda7f3c5b51fcb047c2d34fdf8f2e194c7b1822f1fbe19645ac8bef1fc2394c7f1c73f17d53f863a48bb49fbf1e5c3298f63045e306c5b38fdd1ca63f627eecb671fb71d245e14fd18dde15844cd423783b21ae2119c237046630923cbcf63045e1e5c60d8b67183a3f447ecc73f18213f467e98b2d1fa13f3e39f8bf68f2f3d8c117879716ca30647e78fd78e7e303a7e7c7491fa62f0278bc8370f36352c54bc74917811e5e78b8a971f9e2d8c5928a9f0f2e1d045df479788ae16c42bf8e930f2e1c3a7eac6031f893f3e39f873d1abe2d4a7e2c5390d5d2a5e54b8a491a5a3f3c7e28fd39ca60dcc6a58531039a1a627e2cfc5164a3f4655e878b18ca1c3c7ad84590fc2331c16f8e9310593f1654d87ef1b5e0cfc78c834f165e16d408f85a702a631947e24fcf981a3e845af4a97906e1e6c54b8fcd9a961cb42438f5b1f8d3f2e389870f1f930a941124fc78f161f5a7adcd850aa12a5e41b879b152e2c743c587d70fb20b7c7498d851eb53f160e186989f870d747e0c11f066d3ece1c5821306013df64ba896a9ec73394117471d8ac615840ad8c24857b0d7c5c2422f9e2208bc37a871d057a2f4c5f88bfd16fe2b9c5938aa117c62d9460e85530c020b8c7ae883b15720f0c1e08b97194e30641a787ef144a28b465a89d90ae203747984f5d8aa6292452689a104863d744b348e995723e2a15ec6f51e220af44748c1b17fe2a945758b6717ca2f545f98f63170123a615e8f1111d22f145f08b5716162b2c5eb8b7117b21554300834f0fde28945118a2d196a263c65689d90ae217cc41d80dd02b63df2474c2bd1e221ffc4748b6f169a2dd45be8b7316f6154c3008fb31492291c52682431a5a263c4ec85950fde17cc3598353069224ca7d9cab9106e2da43cd879d1f662de2474cf11057a1ffc1718fc30ab623a45ad8bfb17f20d3c7c18f011f822fda7e1c2e3178e2d645f78bed0aa60d3c7c187ef17d63f06511805b195a3d262c88ebb106d23a617186f50ab623a47a48f8316c21cfc60948e98ab6292452689a1048634b44b389d90b2200fc7e087ef069e2d5453688e89f8300fc5e88a9d11d13d262ad82e3157220dc3cd8f491f7e18043c587d70e1e14d421886af1a2e15ba46ec8dd14453efe5c38fb38f161f64397871105be09241124f49981a3ecc5af834f0c021e2c3eb8f378fde14d451689d90d5d23a63008f48857b3c4415e8bff17ca2f545f98b810c02154c17187ff182e23a43748e691336248c2308469135627544ce8bc30b2a1abc35985710ade14d409a8431095217545a548e985c62f945ea855317fe180455287f30fea0d9c5a585d901ba123c6ff899d00b6259449185910b2a17c437786f102063d82465c94b137236341be42bd9e22232c5e28a8515962f5c5b88bd90aaa0b8c30087ff17be0af45248a47149a26844b3898f13b215c437786f11e6d232e37a8f110ffe23a45bd8b6f16ea2dcc2a986011f2e29245238a4d1342090c4c789d90ae215bc2c885950be217cc35786b3016a105c25c8159092204d422180e1119625ca7cbcab91f2d3ece5e38bcd179e156c7c148e985c61ffc7888fb30ab623a45e48ad3151a2c4c5fc87f5067e39e452489a1125a090c4b385950dde1bc41b38b3f01ba040c6ff830310fa1834304838b114d3ee66538b8c9f670b8c5e385530fea0cfc1b38b3d01ba3d4c52489a1125a2b262b983050862082c38948e985c61ffc788855b11d23e0c5b08fb3194e2e4a474c55b1e220dac7de87f30baa23a44d5898b196a293455c8ca715923ed45c348e98dea23a42ad859108c21cb439982cf1f72329c1264fb98406386a474c55b152a3ee447482ac9f7b1fcc3fa83670bb1) (ReplayFast.packedGroup 6 0x1cfc3a48c0f1782115c3978fc98e261c3c1018fc89f9b0a5c48b826f07063e8e05b81609ed31e6c551879d1ed2303c076872f0e26092422880449ed32ca45518c689c831d1460c479790163052313c73f0e92303c7298bc086ef08bc4008bd3183a0ddc32f8ce517c50dde5e98b6506ee23a45e982e3149224e46728be3194e2e5c1df83271f2604245a4437786820d345cb8f9b16910a565508b270d661adc27380631392189a11bc2b510ad08be1178797046e2e045a68b7f052a2df41bb87ef0e7e1d2478c835316f22db45988c3f88fe30fa1bbcb6f16ea2dcc30085550cb22894511898f195a17cc2f8883b106e0ddc4cd87ff0eb62dea14acb6f16ea2dcc3008555052a2ddc7208f4f96ea2dcc32c8f969c8329244d08e410add0a5630085550cb20a542b8899d195a3e5a14ac6010aaa196455b8a71052a0ba45b48f4f10760ddc2f9835f13721fdc4d085bd0ade10f45b64f4f85e20bbc30085551492291c52689a1131e27642b785f10d5e10e421f843d0a1221f44c2c9910a750a5630085550cb22bdc55b8a71052a20ec55c883707860f045b4835f0fee17042de8b3116da035421e856f133a259449185f10dca1b9c28a8c24852b18042aa8a49148e29344d08967131e27642b786e50dce1b8c2f985f10d5e10fc0ae8509130908de3cb823717fa2d6c14a8bfb069e24ac5e48b5b17ce0d3c2aa8bff1e9e3e8c7b48d999b321fba7b4cbe70cde19b45e48b5b069e155406b8b13151a2b4c17187ef144a288c65a899b195a15bc20e8f691eaf1bc44408f5718453e8e5e48be716b63d3c7df834f16262a345698bff05c63e8c181838d1ed53e8e5e48be716b63d3c7df834f16262a345698bff01be3dae2aa87ef144a288c65a898f195a15bc2f985f1107620dc0ad84df0a2a3e8a7a7cb5b1f7e2c4c5468ad317fe18243068c391f42288c7a78cad0cda19bc3ff8c2317f23d5e1e087a510713d3e5898ad317fe288c656883b106e1ffc1e183c117f21e8c61142958f2e08dc5e48be70aaa2d6c5fe822f052a3d3c5fa8629167e03747ab8931197e15cc720c4311c813d5e1718f4b06093d3e5ad82e31e9e24a47b589229e9f085c14a82e3060a230606e84738c522cfa14ac33f069a1fdc2e08b3e846f0b8c3cb822f052a2a945758b2b16ce30745ea8bf30aaa18042398c1b069e1fbc5128a2d196a0c844c7899b13b2369c2b8856f1f7e037c06b841d1182196c3ff8c170de2222443e88f1046e229a460c41d0be21abc26f8509114e260443e86f1098511ce5ea86010aaa2d9c5958aeb154a0b8c2398c090c522d2c1a680dd1976369c460820b134e194c46f87f30b7a2f0c024813f01fe1c4c63384290b592306300855505c632ec6d3820d0426267465a8965124627542f985f10d5e05640ae842509ba30d2239c2e3042e3e143148b4a852b1e5c11788c1052a0d3c23986590cca198c5e38a89159e2c3c5f8874517d21fbc5128a2b144628b465a832113f6342465689d91eae308c45b88b311d624947a78fbf1f8e369c2b7857101be30e411bc4e5046d3f1e30b861318713efe1a78fb385c63eca7a7c8a3178e2c3c5678a89069e0b8c3f185570ab2221410683051c7a037c06e85690716076461c86b90a6a14e426e804b05b2097c3ff8fc703f22fb43cd876888e723041a784730fde28945118a2d195a276441b8f4f0e8a2fa45f8879b0ffe2fb43ce8fcd17d53d3e41d83c107863d0c41b898f196a0b8c2aa86011f523cc44cd85f10ade15c4359800b01061d6c26f80df130d11ce460834f17a61fbc5118cad157220dc2398c338e8a2f2a239c79b0ffe2f3c3ce8fbf17990a5614a8bd317e2306432c847310762ae47d48b971692268e1af85c10fed11ce3008555149226846d3862916910a561718589052a30cc32c86650cc62f1c5448acf161e2fbc7a78f57184622dc459896d11a225dc3148b3d069a03747fe8fff1f0a369c109899d1346269c491897f113a0c0c1c688a70fe616f45da8049087614e42508741084611ca7ffc0dd069a0b8c35186170c26229c1c58213061224a44988923197e34dc2b98d67083a110a7fec6650cb20b8c2ab85591ffa2b3c5448881041a0a5c58782e30b120d3406e83050fe624a449885bd194232fc69b8bb50aee359c024843b03ae04fc61c816102260e2c7504f57878220e43d28f569ffb2c3c5678a890d4615a430b86131ea63ffc8014f53841a084c6e74f4f8cb20b8c10b8f531e9e3e148014f4f9ea619643519003042e2c3c5678a89069a03747a788d71ff93d4e32c82e32002400c10b834d01ba0c144988cbf0aee10f47a950018d4615a480090038c522cf2800c2171fff0d3418289311a6e3ff66b38f5399ce2ed2619cc331ea62fba79fccb90aed30ce41d83b906d630cc5e88add1f523f0c5a34c33906e20ec1e083c305c630cc2aa86011f521fcc2e08f3f0ffe275c4ea8b4512ce263c7fdc75b0be13ea6300855505c60d3406e8da7133a269c4b2889d0be60dbc1814f85869a32ee06e8cbb1b4d30ce55c82d7994e2e1a14aca47131e29241718c3317a22a745718b2317de1554300865912ce17cc2f8815902ba056c7ce8425148e263c5278d8d0de212e425e8755110221f44538c230716084c16b8294986729246198659178e2c3c5678a89125a23644d082e30fe61fd42e085bd067e)) (q (ReplayFast.packedGroup 6 0x18543458a3b1342341c51f89d9146a32b4696892d05c60e3c3f78e3d1ffa3ecc1818ae31646083406b901a827707f41df903d02763ee224ec6711a410ab633882ad19fd04ee1e083bf0786178c1c786150d1628ec51a8a3f134223644968243194232b44ec904b208a2d3c1af8ab314da2bcc3f582e31d6622cc61188b7127e0a5c468835501ba369c18385771bfe15647c68b57022607d41c181611c52075c5a986b9093a04ea822c3bf156629b457983c107860b8c71e8ffd0606035c06e8b2f195a411410882192035412e825834d0c2a1a2c51d89a1077e0e3c683904f194e2cca827ca35195a28fc4ec8eb31476090c49689a1077e0b8c82282170e8e0c1c06b904f0cbe154c2ca8f4300763de2827c6291f5a17545d95045a08a197c2a985950d5e1644491803b1e4d412e30a868b147e276451a8cad1476090c49689a107820f0c171838f0e3e38f47fe8fb30606083406b80dd209541362c58b329f5b18a47d6504ba096197c2a985951e8600ec80d504ba08e18a4824cacb1616406a823caef155e406a822cca7208718a45c4503d87820efc1e183b910260dac81e8b5b15e62acc5b18b4f0c2a1a2c51d8a35147e34b465689d90fde36bc19f8b2f2076197c820cfc116ad40f61e083c30bc640f45698a8d16262fec1a787ef207f0d3c171838f144a288c67c832112921a2c40f8fbf1c7a3ff418184ef041a035c2b488a7115622144918d2b122a1bbc0b0826f070540f61e083bf07860ee4409836b0c2a1a2c51a8a3f195a2764812833f069e0d345718b23172a2d1c81c903b8d6620dc35781d30a1e103420888b3053e23ac1db817b03b140e61dc865f1f822f82812c6150d1628fc4ec8a35195a28ec696892d13420f041e182e3071e38f47fe8fb30e3e0c0c10680d70fde2b8c591901b845e3ace331901a845f22cc7598c2283fb08bc0fe9024a0671b8c5bd502590022dfa7c2c8b318463f1c7c28f8d1b313e1606d80d51d67229c21a888091d30a241c147978dce1b9444043778cbe40220fec22f03fa20045fe41fd845e0ddc8198b65183a07f45a48797183203741a68aa1164e2b9c17185e31d660c0c4948931194232b465f8f85041a084c47486650cc6409461183c106fa0ad441c50259f8e369c7c6c5570ab222027c2c0dd05c60d342f1879718323acc18189311a6e24a46568ca1164e2b9c7c6837f06fa0d6c41d8839036a0ad45f186530cc6308c14b8f851ace04f45e080ff0b7a169a7c2c1b503ae1a8c0b085591f09408e05e81129d6703741a6838d20463e346538b97204a2f8c32f85531d660d6a812c217180e082c5508b2715ce159c3f985bd1782409481c8839149226847fc50398f36409c607879d0d4e3052813c72d090a319a812c2e30aae15647a990270c2610ec4ce8576a0470d3406e82e3060a24c465f8929195a30bc1c5838d15422c9c5738f8d107620e43328663194e2e5c19383251dba040411888b3184622dc44288a71f8e10d23cbc0dd069a2a845938ae705c6178c6d78a2506423ff47d98305041a0bf481283c30782408c3d18796a06b081c13d4f7987863de20fecb6503fa0d3c60c83411f1507f62f18b6503fa220c60c4cdf926e291c193883b01fe337a813cc2f194232b4192883b10723b6c1188663204d07f63f78a25064204cc5508b2715ce40dc71e8aa1164e1fbc51283211f662b9c0999037055e0f041e18a23195a28b44ec8ffd0572198c6118fc71166229c4509023077e2e5c1ae83b91456342465a82e3071240d44cd840b03fa0b5412f856f0876012a81bc7ef144a0c847d98ffd145a27645118cad041a0bf481283c3078220d415c50358aa62f8c3f187ef144a0c847d98ffd145a27645118cad02662a845938ae705c60abc1dc83c3077e0f041b682b9172e198c1ae811f20460cec11688b8a0672004117503188b61c52817c55317c9407618286e319a93c764d28dfe99a32d741a88b2f0ca6197c5ab811f0b4e16fc3a18b52924b16fc66848a38492121c80142d9887a15ca15cd01d03b23c72157c2e30fde2894190830501ba035c7d98ffd0e3e28b44ec8a23195a28ac6848949107220ec3328663055e408c4598c23114223ac49288a7052e3f1c0ec81610d720e1429c81f900960b6412f42af855e0ad415c825f070a05843a488e51146012a816c2b5187540ae4cd8573083a23ea811c7ef144a32d481142fd8fde288c656883b0cc6199441c8a2506423ff44a48cb5041a00b4171902b129232d4109820d042e00b417186131f8e3d4c4578c2313361e943d482b511f610741be82fd0ae540ae81090270aae15bc814c41d1335409e444888511ce22dc0b082b5070940963f78a2506423ff45118cad196a20dc41c86650cc60f04811c8b3116e308c4538fc7086a2214810c55901ae366221ac557086a15ba7bbc3271dba3ddc088501f88621c5280ec8eb11da22cc7e3901b8a7a1aba80ccbdf0c522d1280bc6e317bd40561b3835f1665404e21e8576a0232a1c3148a6aa01f17543f9500d9e863d9c359500b8aae1bbc4b350098aa61652803c55312cd3ff6171838d01be0c0a1bbc22f06ee20047fe8c1ca00b070c2075003803a00640224ffd98322d945e98ffd0ca6197c313c62717c54006181817f06fd3ffe3b184e30ed13ff65e98b6518320d3c3f78a23195a20dc3cd8e41180e) (ReplayFast.packedGroup 6 0x1a8c4568c2319e2239c4698c3905120e0c0b090231dd13ee67dc9019958e3e4c5574fb98bc641544948a3b0d1618641c7881f1dc629244a583c107863ee480c88f3106e419c8428f9314d142163458619071e207c77183c107860b8c61c88a905121dec1c18161018a003400789230e361bca833c5e315022ce48338629178940661e083c30cc6197c611908518721ddc4059018a10b29a43148a84a1072e1c59c90491789415651d868b0c3217fc1c7881f1dc629244a583c107860b8c38f8e3d1f660c0c837905b041a229c0688ac707062454739826f15961d4c50d4463a0aa28ec69684630fde2c8a231d055147624b451f89d9146a32b46508a3d13fe34b4121897d08c541fe3d1826e88c70e3c1718303077e1fbc5ca84630c363b5c0c28b470d660d7481c44638fde2f441c78e3d041a28a417183031f661c7c2f1907f0bfe1864231507f877e2e5457183c107860b8c1c78eb3011622dc61189f718723f343ba907f0d5e20dc29c90818f3a1d2a83fcae30ca6197c41a8be11fce2d1c06988850dde12dc3b050558d163b8c2ff861920f24154496897d048634b4231507d8b022f42231d07905c61c7c7d9889111920e3c18180d1187228a41e083c30fde2f445718c051846198c2c085850862115c5df853720f6034c024906b08c6128283dcbd101c62d1c05d80b50b6a16545f0507985c60e3c5918b070e8a2c5c3f78a2506420c0c068858508ae41c63a48b02a0ab0b8c82a9071005600a4001871f20ef24c469b813ea0e34154524894b0d1618641c7881f1dc60f041e185e305c641c401d800900722b8c3f78a25145a0c8469b8fb320b6050445783830d46246c41b875304dd41c62f1906f113a28bc524838f103e1a2c30c8ee307820f0c3f7907120eb20dc839c8a920b941c61e083c30cc6308c61c877720b941be524894b0d16186477183c107860b8c1c78e3d1f66416c1068c39115e0e0c611891b0cc609bc4548836a0ab1a2c30c8ee320de41545a38aaf14d2418e1e083c320c541be171865f20e241bc54e892b0e3d41c601f803b1d322b8a837c68b0c320e3c40f8ee30bc6419a836c4570afd41ae71e8fb320d3083461a50678cbe252c1e083c305c63ee44798c391f660a24494838300b60584832c55f017a165282ac68b0c323b8c1e083c320aa2f845428acb20c71fbc51283211f6630e4611866311e541561df83b920c641547e18abaa0c73f0c53a506188a215fa82fccd51451416e1718fb30606224405b88e702c1415634585ff077e0b8c1c7905b07860f047718a490d16186482a883711e622a461c8fb3113a28bc3f7905d9016304a82dcb95170e1fbc2da8a2506424166762858091e729244eb88ed11e6308a82ac3c10786194c3318fe718462f4461c904b92563efa7dcca4913ae239c69588ad11d6198c479c53d03b21ada09dc5e305c607f41c7813b17fe2a945758b2b16ce18543458a3b146a28fc4d08243194227644608341069e0d3460d8b4b0c522f942a98de71bfe34844b3841d01be23cc1bf837d03fe221447281610cc206a435948f391e606ec668c1ad0d6523ce6ff80df1bce1074690855305c623cc159838302c2239469588d1110a23ac08786e703b2165c79386b891e70f344b088f30116076474748c18c2a1a2c51d8d2d125a2684171838f0fde38f41818a291836082c06e8c09169618a45f28ff71bcd04ee17181fd071e04ec6688a8d16262d6c8228fb9010a23041a68b3f0c522f642a9867320aa20ea460c2e3071e230441d8a49148e24b41218cf912920c0c345837f01ba15a40d88b3f0b2a18a45ec48c185c60e3c0da867306fe2f644a5892d11820c0a7dcd04516b6178c7dc8d5516262a34171838f20ae412c41c505785c60e3c15a837d129625444968a411c7a28a440f820b1b2e2fd27dcd04516b6178c7dc50559492291c4b38cf912921a2c40f837d0c3a187c3ab81ff051222bc48d826e9f732b4c5468b1320aa0d047dc505585c60e3c8238d2920972924523892d19f225247fe8fb30d160dfc30e904b20a734ac453504785c60e3c45688b311ce411c345881f0c3a187c4538ca39f660a246518928a08f0b8c51d8a35125a3284825837ea08b2d6c171838f17f60d3c7808a25144633e44a48cad103e0df441c875310162fe2668c2e3071e18543458a35194232b41bf837d107220ec15a8cd111fd410e3ae826e99a318543458a35195a20ec331866510720e3c1718ca106fa0ad41bf8a3f13b228ec49689a119f2178c6838d2119a22bcc55988ad1846239c0b080df060e15c40fa8f8c99a32684690883b0cc619943298839056a0d6c49685e305c633441a0834d20862bbc5579044a087411c821505181be0c1a823cd210bc6411c8248b0b208b22b461188e7208941262e08fe4a08f18a45654cd19342348441d86650ca620e415a835b125a178c1718e3d1ffa3ecc181904b041a037447288e7208e412448c85c104de337c2d3900b023e2aec44248ff8cc6199430a868b147634b449689a10bc60b8c1c7893f15e62acc5b188b318461fbc47f82971a423c640b08cd100be037c37a8307209f07d410d493f8bc624fa825c2e31ffa0c0c06b8160927f18543458a3b125a2684171838f1a0e24fc1a78ae31646308c14b8d21208b058406f83070ae240f61068f8c9a43156406b8570927f))) (q (q (ReplayFast.packedGroup 6 0x3446214dbb91161c7c6dd8a7499e319941c7881f19461a2c30c900105c64224448800700762aec473832702c224dc4a4837e910f1a2c351865f0ca617fc171838f19e2424c0518b0b1fce39cc6368aef01a203fc4438140a1271a2c351865f0cca194c1c7881f1946186480082e321122244003803b00722b2c4738fe702c22abc1bf814111b2252a800c2e3071e400283cc5e305c60e3c84a9079147628d44968d2d194232b438f8e3d1f660c0c1bf837d06b620e441d820d016e0ad4332816111ca239c463891901c609bc3ae89670aca002c8458daf164541e62f182e3071e1a2c40f85ff0c32328c83c90932131425e82d8993118e425a849d093153a426e61e8a74a12b178c171838f0632425451d8a3511b224b46508cad0e3e38f47d9830306fe0df41ad88391076083405b82b50cca058447288e7118e234448c80e3022609bc3ae89670aca002c84580a50146050284ac5e305c60e3c345881f0bfe18646519079212a426641d8a49148e293446c892d1292276438f830306fe30e444880b720b6264c4649097810e06c40d480e30d6e0504024853aa12b1a2c1c786530cbe1a8c8498cf199e22a147f38a68a1273a3c84487ef15c5423e842908f06820b5a848c8a7112222ac69588c9084341940718161060e06c410685990b2a1084442508f85c60e3c6538b87211e40067718a3b146a24b46509000a11f2c1c54085e305c60e3c847883b1492291c496893919f22524193868b06fe06c430c905aa11f2b1c5838a810bc60b8c32f908921162f1467c8b390b82337a846cee318423b5a845c6630cca0b8c1c79089147628d44968ca1195a0c0c1bf837d1072034c11b50898cc61994171838f0d16207c30c8ca3187222bc6118a09211220e45248a47125a252482d837ea1130b8c1c787a5056a0df43bf894b125a28a2651c2e3194542165838a810bc62f441a787ef1d1f0b8c1c78a25144633e41908949195a1a2c771837f10761864332905a8a3b04ec0fe83bf0a3a2d3c7478ca716c53f1651f89d90d653de630c8fc49d1f178c774833f06a22d541df8b4f165e41345598af307820f0c1dc881306d602d451d8a35147e090c65689d9106e40ec30c861b1f822d5c6a0ce8f1a8214640ec85990b2223ac2af88cd021d3a3e1e083bf078622b444988f11332076435b853b092e16642c880c11ef102d65aa8b4f165e41345598a6d15e60b8c1c7868b1dc6207c30c9085106e2924526892d048627647e08b571d1e231461c829101693a3e46788ed184607647475085956629b457988a910162d82479c8cf11e6308c12190838a3242062cc85910182043a826c6530cbe3f9c5ab4ee9956629b457983c107860b8c1c7904d0fde28945118a2d19f20c844a48cad1a6e1a2c771881f1c7a0c0c30c829101a63ba444888a7115e20dc4738915141222a40b0877f07060844137504d956629b4579838f0fde28945118a2d19f20c8465689d90d163b8c40f8e3d0c320a4483f451d827607f428e8d55209902d618380e3016a157c2ca507f987242146114e8f8d6e3a3c285855f021e166283ac2df0fc141ce3ce8c0ca09b07f41b5813b0a3a0d3c5e883bf172a0d345a386ab16462b8c54e833f07820f0c1dc82e3071e204c69d892d04863eb451a8a3f195a276481d85ff0c32186c826506781a216027d6c34f069a2f4469d8243125a0efc5ca8b470d560f041e182e3071e1a2c77185ff0c32419c4e98cad1f5a20da833c34d069e2d1c5918ae3153a2f44826cfb90b962efc82688c5187241ec1098306a09b23b461181d90a6e1ada7dcc34f20fa034412d83069f5b2c8c5718a9d07820f0c8394d3b877e2e545a386ab16462b8c54e83c1078628ec52490748d57194c32f8fe717c1147623183bf0a3a329c57d451d877e178c7dc8d3b096e329c55d44b7871e0b8c496830301a63b5c71e820d14523ecc38f87eb07820f0c28e8a3d146a28fc4ff8ca1195a276425b88370d56416c4538383122a41fc45946ab906e0f041e182e3071e186475986af0116308c29c89f721023f3225bc3c107860b8c1c78663106a22dc611888518723f3425b87750dde1d8228ec38f05c624b418180d31dae28a47d98e3d0e3e0f041df83c30d16207c30c905b114e22bc83588b31412198c28e838312a2293c41b88a90efd1476496871f1dae186445388b30cc6245444888d3041a2364811826f12ce22a43ac855d084220dc0898a4b0a3a1aac12e81409a7724b41c782e306061fac1df85e31a7628fc4ec901920ce186c0c286b30ca6197c84190871f5a4132843c5b30b9a2cea833cd3b147e276451a8cad194224b47d982e30e3e0f041e19067210b198c759853d0c323d9c35b5067871e24b471e820d14520b8c1818fb30e3e22b40458c23119223c44fb8c391f9a038c0ec861901761ae44b385390dd21d2a69dc38f125a38f410682e306063ecc38f83c107861a2c771881f0c32416c4538c391122245447688c903b2038c00380bb1166259c33190230706253c4a889d9149e34ea811c75704dd3ee62f1894b1476292434585ff20aa24a4498805b1a6e3ee4811803f007600e4563813f028203443518e730b322b2a811c0030d1618641c7881f1dc6178c7749022800700ac0148003027d408e41b83c1077e0f0c4548ca710162e4a774c3c1077e0f0c17186630cbe) (ReplayFast.packedGroup 6 0x2274520868b0c0a3d4225bc6a11eea0f041e182e3071e1c7c71e8fb30606083425b86050cb21a2c51d8a35147e090c4b28cad13b2406484680d30cb23d0c3598fa3026a00fc2cc8ce5159540663458a3f13b228d465685672032406e7a18eb30d663cd645981851e6912de1df8567159e2c3c5c590551f3612dc59e4f7587820efc1e183b905c60e3c409836b125618143458a3b146a28fc4968d2d12ca32b44ec871f1c7a3ecc181820d0fde2b8c5918f751fe342340698fa38cb23acc3578c231872220426e85610be13dd65ca8b2315c619645a38d4d86ba40ea495cbef1b2a2c3c5678a891256225c83746a185c60e3c3508d1f15122b3c5878bc70c2a1a2c51a8ca1195a0df441c883b1a520ad433290469a3f181432c8cf58d16225441d497f8c2a1a2c51d8a351a5a32b43f78d1f10751a861df865d05ae0b8c1c786150d1628ec51a8a3f125a259465689d90e3e38f47fe8fb30606083406b86a10cb2155441b85f112ce14543ad842512fe2aa6261898900c62aa4008497f89ba1aba350c0d70c2a1a2c51f89d9146a32b451d89a107820f0c5678b0f203519768128bc717a2147630288f686c314542128c24827704ec28e8b6717aa0d84223c341069e0d345cc8c1b1f362d2a1b0c13b0a3a2f545b38b2b154a2ffc2f182e303fa0e3c22390010cba306c1b08929126222746178ca11a6e29041bf837d0d16207c14486191122239c29c832717323e6c5a587f30b922f0c0248141027e07547d14539836202f40b0436197aa197460d900116562bac55282e3071e38f47d98303041a1a8451d8a35147e24e465089d906fe0df405b83610a7222bc82d906b123602140d8826f064e1bbc5cc896706be15746a687f686c302dc5ea8b4b01c617341b088c3173234ac19381b102c11a861c782e3060603448008b2b15d62a94345881f0bfe186473985810b0a2f942e685c908622d2c5e180d3009241ac2ae84650d423ecc457891b1c7a0834171837f06fa416c04281b5204639a232ec92b0cba23de6ca868a8cbb0e3c171830301a23ecc5ea8745181240045958aa50bfe186444b85851156252c22b88c706fe1fbc5e1905b016e28b40d881a901c634dc0248140888f04ec28e8bd516ce2ffc2f182e303fa0e3c6518c1b088e28ec51a8a3f125a24e465089d91c7a0c0c7c98b4b0a72423432e45398c3214e232ec2e3125a0c0c5a580d316ce38f41068fb316562bac5528cf5115e41ac1c1891b056609bc37789670aba33945f2453997aa1fcc2e48bc30a721ae409a8255194e0ca45cc444797aa2d9c6518c1b0bc60e3c3458ee3103e186447b892f125224c44bf805b1a6e111c3bb880b182d111e5ea8b2b15d62a9461c88ab12de3e4c5a587f31a9a17245e1804920ae111c1dd8f74888f197461184671fe21644381841b088d415e0db81ad02813fc629b8467094119760dd865d184523de2ff8b2b15d62a941718e3d1f660c0c10688af01a2246c73985810b0a2f942e685c908622d2c5e180d3009241ac2ae846511ee33d41c186a1929625f412184a10d42164267ac1b320b523de159826f20461d6447b89689947365434585ff12560e3c5ea874518120b8c18180d10b0a115c7ed451d8276178c0fe851d16b62f2467a8ff110af2c4c5468ad305c60e3c6518a3b146a24b46508cad06060dfc41c883b1a5205fc05b9057036a215a651c2e3071e1a2c40f84ef194627140c1818d06fe0c0c496894a99eb2f2467a8ff1869e0d345fd8f93167d33d61df8b8d078624746538bfa938b188444889c4923b36541c7874516262a34171868b103e225c4a58565031a24ac181456589de0b8c1c78621138227244e28d2b00c63ecc144877712520e0c0b0800d001e031439f891d1245147609d85e305c607f41c7851d0aca2d545798a6d210e0cfc67a883b1492291c4968cf912921a2c771881f06fe0df430c82891156231c481870516c6423c59783431fe1423e2e687f68e0b0d4438250898036273a382c2892112038c18381f50e09422600680b7060e1c16382821a99eb0cfc32f8b57209a33d45b1504d9e320d448268b2ea10f29b457982e3071e4004843883b1492291c4968cf9129238f4181868b06fe0df414281f5016e186445588af1122240c48d88e7043605846ea808504dd421e8008ab315e60b8c1c786650cc6421c51d8a35125a3284656830306fe0df441c80b7046d421e32f8b570cc619948008ab314da2bcc1c7868b103e186481687ef19ca2d8a816c2e3144a288c1908949195a38f41be8839052240b22b2c2e3071e423c2b2833f06820d3c1a68cf1107629245238a4d125a090c4a489d906fe0df467c85e305c60e3c3458ee3103e1864144842120321fdc2e690871e8629a484844218bc62e5454e8ae316462d1c4558891118e239c738842117c139c65928fe71f821a3434483d71ce136ee00d8a0499e3197c35590870fed1aae5ca86ab168d159684785e305c60e3c8009079110e28ec51a892d194232b438f8e3d1f660c0c1bf837d06b620e441d820d016e0ad4332816111ca239c463891901c609bc3ae89670aca002c8458ce51615221e80082e3071e1a2c40f86191946221c41d8a49148e293446c892d1292276438f830306fe02dc7a18c39212e22aa443c68b0bfe1fac171838f0cbe221c6dd8cf115f62c2c2d98e7319be)) (q (ReplayFast.packedGroup 6 0x41b273fc6530cbe2dc42da8fe716d23c6417483bf19bd33c65988b7d088e2dbc57b8ab714e22dd467886190c3639fc55c883b106e2da41dc83c307820d747e08b7111e604ee61c8391103e1ddc09d4e7f8ca6197c5b885b51fce2da478c82e9077e1fbc5118c2f064e39e607f85a699e32df42238b6f141f2d34443c81d0a131db4239c7450e922ddc6ae8b6c888f2bdc5388b75169a0dac30a844716e619642aa847316fa3d3c5248a47149a33e44c789d9143a20842f985f10526138c1c9837100c6259c4c484250eaa130c28486ae88e7155432c861515ee2adc5388a0f110e29245238a4d134233e44c789d9104217cc2f8839302ba056c1b8847312cd283e2aa86590c2a0d4c3f78d99144a036c67c8f6b07222082443c65910760f041e18ab916d22bdc55b8b311e620d744ea8cf9110d111e5a684471cf20d1c5b48a0f19e139e65078b7d16ea185457b8a71166233c45b48e791492291c52689a1048633e44ec8821103a0e441c9862916e2197c2a98de70b2a1acc276810d1ecd39e65ba8a0f19e22da41df8b3116fa0d6c3148b7099e3329c5be4a0f888e0cfc5ba861515ee29c45a68f1906a62cc46788e791492291c52689a1048633e44ec8821103a1cfc3a4839107262de45b68c3f16e2197c2a98a0e9cf32cc45ba835b10762dc4329811f0b4e16fc3904cf589e61542678cb310c2a2bdc55b881306d60ee41e183c1110e28d451f8cad13b240ec39f87490cbe2de45b68c3f16e1221e1dc8b310c2a208440e83890eda103420581e715f229cc3a2874916ee2db416f8ea4888f2dd430a8af7156e29c45a6888716fa3e642238a3b146a33e44d08939195a0d6c41c883b1a522dc4329866519e22cc46538b6905d20c9c7878cdf1dba040411885bd184622dc7c6888516da10cc2b74cf1a09217045b482e919bd111e5ba8b4d110e2df47cc861515ee2adc5388821103a0e441c98cf1088e20ec5248a4d134224e44ec86b30d5e13a44538ca716d20ba41938f0f026a08c47d5857091832be400c801d00362782223cb75169a221c5be8cf10c2a20841c98391103a3e6457b8ab714e219943318ca716d20ba422388391492268449c83271e1e04041188235045d111e5ba86630cca2bdc55b8a711182111a678cb310c2a20841c98391103a3e6457b8a710c522dc432f855306b6292452689a104862764507cde70b2a1acc276889111e206ac0ec49a3906e1e8c09d488796ea185457b8ab714e21fbc5128a23145a33e465689d91042207475983910726221c41c883b0cca2304611808b1872283c3ba89878e7e1eaa460c7a50275221e57b8ab714e20f0c1e08447984630e43ba813b90162dea09cc1fd027604e45b3888717aa111c5b3888717aa39fc3458a3b1a5a090c5f987ef1836411c7c98b4b194e2e646728e1317c9221e73f868b147e276451a8965147626845f98aeb154a2ffc17188c10aaa0d041a7834d12ce2e6460d8b4b110e17c42f9815902ba056c239c4250d661abc0ec850911d6261c378887c827304ec1b581fd102611cc19f89a316b62bcc5598b590c0a196468f868b07720f0c1df83c1147628d451f8b4f1342090c65689d919e22d5467a8b631f362cbc3fb85b30d662d5c09c8f1e99eb2d6c5ac865915662bcc19f8351207533c632c833f0aaa369c81d49a388e604ec0fe8341069e0d344d18cf117ce2e345fd8b3f1f36221c5e4883b0c1639e2678cd1f17162fbc59e8cf1110e179c67a4e79912a1a2a4d1c473069a0d3c1a0813b03fa268c5f38b8d17f62cfc7cd88871792182c3458a35195a39e24d1c473067e1fd44d14cf197163e6c59e49a388e60cfc1a0834f069a07f409d89a319e20f041e183b906d6204c7868ae316461a2c51a8a3f195a276481d49a387820f0c1dc836b102612dc2f3868b147628d451f8965195a27644d18659106e3b3c5838ac720753b3e32c89a107860b8c2aa89670be217cc28a875b084a05644c3c56f0d661abc272898693472b3c5878b8b167a40ec443c9a31e21179e30a8ece896f0f041e182e317a22fbc7868ae31646155432c868b147628d451f896712ca32b44ec85f10be620dc28a875b084a056444988ad131223c426181d909ba1ad2239c13b05c607f41c7847316b62bcc5368ab316b2181432c8d1f0d160f0c1df83c1147628d451f8b4f125a090c6968965195a276471e8303106e1fbc5b1835f096e2d547cd87f7165e16cc3598b57026a3c7a25bc55501ae259c2f881f706c111ce09d82e303fa0e3c25b8be71eea11cc494889d194232b4520837f1076179c34544739eea3e8c2398bc9071e38f4514820b17ea221c51a8cad1076411e6728f1088e72f9c171838f0c161a2c51d8a35125a32b4181883b01ba11cc7884fa397ce2fec8238a35195a20e441d873f0e921e6c7d18f10a08f0e3c171868b0fde40665128a23129232b41bf85e710753e8e5db8d4b17ed3dd61df8b8d194e1a865f3836b17f61d145fa86a11eea22745208a1d0eda1d246ae8bb69eeb0e3c5fd874517ea2f9c3508e3d04161d245db8f5188ae1c4a443c36b1b2e2872350cbc90c161a2c51d8d2d1e0112de09d81fd096e347c5448b0f1d1e1fbc5f78d1f161e2b3c54490010d42159c7a88b3d211620ec5238cf9110d3d4668f8f51146a32b41ad862917ad3d4668f8567110d12de1df8f75096e) (ReplayFast.packedGroup 6 0x7f62f984e10bf104ee09c81fd143a2ae409d8567055e2b9c5938aa116ca2e5c3138b4906ba2ad47f38be31daa0a5255acb4915722e5c5b2883b07723cec5a48ab9172e20ec1dc85670bc60a547e08be2852b0d3c5938ae710760f041e1883715721fbc25d8a25144628b4190805b13b22b7414a81d911d6233484188b28c4f0abc5b28a1d0276159c55a862717e21d246488ad517c5189e3138b65069e36bc51283211b6a159c51689d90976178c14a8a2300b620ec41b8fd7069e0c845508b2715ce1e6c171880b182a1e8c767872d08c2166409a8f9b19e12ad61578b65143a2ad43498ad59e2e3f5a55ac2af16ca287455c8b97106e2ad434686891fae2ca4551879b0e5e09241259002956b0abc5b28daf144a0c840998a1d15722e5c41b813b05c63f5c1a78b2915461e6c4058c151e9e1d146038ad50e5e1cb4124824b0a5a2ad461490030392033a7a7c0d1060a082c10b8f69180d3cee7e086929dab0d3c41d83c107863e845128a2d1a5a0c844ec8add20c6180c3598eb31c95353612587349a7303fc09f4cf1820622042ae899b08461642122c245066932466d78a2d13b23d0c511805b144a263c190883b078620dc171855b1336164479d86e50e4e324256ec83b07820f0c171838d0572406c1814a1d827207f432f865302760abc313c62716c91a8e4668112888f0834071830485730b8c223413b827204ec4388bfc855f21c409c423785c60c0c1bf837d01ae06d411b413b827204ec1578f6519e2287441d8fa91f2e2fbc30b86130d450abe32c887117e104ee09c813b055e3d9415c8a1d0c2e184c0fe86a381ba0d3441d83c1078620dc1718daf097628945168cb50642276448483051e86085c1068f75115e020c67f87a31ea640aa15cc2b91439111e1c68ed48573185c0fe883b07820f0c1a784bb1f422894516832113b224247a182b8855f0abc4008b6485fb0efc7a78b4e855f0abc50e834d0d46037417e80a31646050c69c8fa085fb178c17e42af943a178c22382af10e22c9a157c1fd0cc60b8c1a784bb1f4228945118321185e24247e382af077e2aec76744478cbe194c4d1844715de2c2c08f85a70b7e41c24d1c8011831111e33185e3069e12ec7d08a25064224247e389a31d9e2004573413b82720dac09d8d4d15722b745a78b8715f63e7c2234d4d85c61994331865f1a9a2bcc5368ab316c62d545a78f190fde0efc6159021144a288c65a8321185e3ddc7878edd01ba369c611830503e63e326a6cf85143a35342f181fd05c63e845118c2f1f320abe157803b007a0cb455d42af869e3e84512832112120aba7ccc3bf10e22e5a09dc13902763e647b28f9f943a3e5e41d83c107863e5c0fe4f9b841a0c127cbc34d01ba3e5c6d78f75145a27647594f999eca3e167c28a1c9b6b0b8c1c68db49f0b0d342f180dd1f2e0bf67c281fd01ba0d34331866505c636bc7ba8a2501020c8417e83049f2f02a405280a30d72050c46c89d69f0b0f04331866503fa3dd606e834d05c636bc25d8a25145a32d41908d3712120c141068f85007600e409f413b827204ec7b2c87116c93d3e32f8b5707723f0a09dc139027633c650e8f4f164633c47a14f4f83fa111e41d83c107860d3c25d85091f422894516832113b2242415cc447057104ee09c813b143b21c45e9413b827204ec50e8d4d8152029459186b919e3254c7d04a1d8bc607f44d1c34f1f4228941908909088e0abe1a79037055d14261a787ef18b23ff225dc34f209507f64388c188277197c09d887117c504ee0fe835d0275111e4388ae683fb0ee47e0813b90e22d2209cc1fd02722e045a68b75088e2dbc09d8b730c0a12ec7a78a49148e293449c89d9134512ee2238b6f169a0dac5be8509148e33e425d450996fa2dd45b986590c0a204c1b58ab910762da41e183c10a1228ec51f8d2d13b2283c41d83b915ee2adc5ba8d4d166114265be836b0977142450e413b827207f45c0844716de2bdc55b8a7116ea2d342f1813b19e229245238a4d127233e44a489fb13b2268c30c861b194e2da417483bf1e6230e44538d2b122a3ec41a383271e1e04140808539046208d41bf838510fa308c40d826f0dde1e8c25d87609e630e4440f828906f93b3e1e183c11845268e67c88210712268c7d88ce516e21acc0e98ecf194e2da4174834718953b3e1dc83bf081a0d7c5b44ea58d661abc0ec84e91ec933c609c81fd1702111c5b7813b16ea3e5c32f8ce516e1268e329865f16e216cc63687f701fe0cfc1af8b69110f0ba47cf413b827207f45c0844716de2d345be813b1492291c6968cf9110e17fc4d18b31141f0d4c3f749a396fa2d343a287491d49221e5078b7c827704e45be81fd1702111c5b78af7156e29c45ba8b4d19e20d4c3f78a25145a34b467c89d9110e20ec70083c3078239fc30c813b13462e0273fc83b07820f0c410881d0d5e3acc1c884e91875221e5a683530fde28944a48cf90bc62bdc55b8a710ca61994331865f16e2221c30c861b1cfe20e47678c23052e30e41c8881f05120df41c082f102c13b3e3d48b790e92394c5b64e7f95ee2adc53883c1027704ec6114887969a0d4c3f78a2519f2221a678cb7d088e2dbc57b8ab716ea2d34409836b166233c451f8cf913b239fc55c883b16d20ee41e183c106ba40ec3a287490bfe3a965bb8b6d0b96))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40b606e813ea05721e47c95001938a19b47d2488b929629248004029805600a4445871f20ee29a2812c1412047237c4d9501b90f2162a800c37d0ea620e27f9ca2519f21a2c1c7881f09de0c841a782b912921d141e183c11f4a19b481f85649faf07b47eb4f6b87820f0c1a784bb1f42142481f860b1ed52b562a980d715a91bce20e86f29fe328d47f3c9650be13f5e1ae8ff295bb119c56e4fc7997e25a27e2c6e312cd3ee60f686d89f63154c5aa4fa99f52308a7d6c62b0b0122f65e78bbd0aa60b6606e82d88ceb22f433a4fa98f2e248a65ec34d01ba10f465e4fa391da076a7cfc8791f33173c3f94f978d0619fc8014f85886203442b94f7581ba359a7b4c0ad016221fc36d43f18f2a0fc27b2cb391e7707b41ae840c9d7b1ffc4008bec8bf717ec75e4f17806600dc541863b0b0d17ee05680b10bf61b7a70ec1ed0b763872774c6e312453b562aa82e301ae05744584ebd815a02c436e4ea58c761602747c03f0076165a738c063133138e62fc85f102ba05643048c349b230b8c1c69050923f004448f4d4183ca103a4e6c8ad1846273433a8555187210ec304856e984f18ac83644738b6e309a09cc13910ee11ca69dc61b19470e4c4104c218486268480481351bfd24fe2188de68f9b38e440e4473927e0abc5c08b75169a04e45be87cd08e6194c32f8b710e422df45a6873f18422de478c8d4b0f3631dc63144738f9a2df45a6883b1492291c5268d2d19f227643a48b6d16fa2bdc5388b75169a1cfc5bc8ca30f8e1ee43db847311822dbc0d386150fde208440e835307220e4c7524ca3969a2df439f8b790fde3c641a98b310e5e1cb4125847d1d1623023e6cb7d16ea0efc5b487cd0ca6197c6108b7099230a4440f4c298722207a610caf9169a1d2439f8b6d16f211fc6bc8dfb0b5a04944f047cd96fa2d343a487cd16d92b761e083c311263e9450883910f561ddc40f47cd87722df45ba8b4d15ba1e6c3e387cd106e11cc5248a47149a2dbc6968cf913b218543f788210d660cfc1c48ebc95bb0efc5b48b4d16fa1cfc5bc874516ee0ee457b8ab714e229cc5ba872f0e5a0924125847908fa28c44608121066e0cfc3f78a25144628b46968cf9195a27647008e7f0c2a2dbc22b8fca95ab043c2ca4ab584723c3a49fc2af027221c45bf42af8272017c157893f16cd25fe7e2868a927f24fc43b8c1a927f2ffc1a7865d194524ae218891d8aaa15ba480c6ef11090abe02f82af183923fe23286a091ef233443e8465210123ce068858483ff07fc811485798421a2a382c34d1b211aae61083028d4315742c8451d805600b418344b78b821fe2211c5530b211086211847085fb16f4613413b869a36d47d98c3880bf04e443b813b00be2d8c5fd82fd067e0d341a08b9508422f4428e8bef096e347a28ecbfb0c2a1a2c51f89d9146a32b46508a3b125a26841c782e30a3a20ec41c837f06fa34a433282b5127d14765a38b2315c62a745fd82e307860f0481c901b1d660c1c2b8903d1d9d108602f8b6302760bf41a0834d17f60e3c35584211e1a1a2c51d8a35147e24b4656851c88c71e0c387442180be2d8c09d82fd06822fec1a686ab0ace0cfc1c782e308c62924523892d048633e44a4868b1dc618643508f3108420dfa350c05f02762d8c17e8463148e33e45fd85671f59118e02f8b6302760bf41a08bfb069a1aac1c784630d1628ec51f892d0a3b276441d83c107862c8c5718b25153e0b8c80d8eb30d660c1c459820b042e23ac60281d902f631a2231c05f02762d8c17e8341172a0d345a3833f0bfe39c45f08bfb0c361864355883b07820f0c41b856716462b8c54e838f05c634ec479892d0486231461c8213060e41ec7dc42fd97f62d8c1c782e305fa118c5e8897f0c2a1a2c51a8ca1195a0dfc1be88390e0a20ea17ecb2315c62a745fd8b63071e0b8c56a8bef1e1a196468f868b07860f0451d8a35147e24b44b28cad13b231d41818fb3041a3fc480d40b591023b3a02fc13b00be2b4c5468b1316b60d3c35085e3016a2f24780904507860f0481f40b58ace0d3c2f188570786247202fc13b071e0b8c28e834f06a22bcc5598b2f016a2d5430a868b147628d451f892d194232b44ec805f0cb22d6417e883906fe0df4382c2b511fd02d628e8351069e2acc579813b071e413405a8b590c0a1a2c51d8a35147e24b46508cad120102d62b3834f14da2bcc1a28351067e0e3c17188f71492291c4968cf912921a2c771881f0c3202d4798837f06fa22ac46389030e0902d62b383b907860f0405a48f7869e41341a88ab315e60d1478c833f071e23dc3458a3b146a28fc4968ca11203276402fc83b07820f0c1718eb30d5e1acc80d8ecf11660c1c48088eb1322076402f806102fa14ec1c18743209d23de41d83c107860ee441b8567165e2acc57986190c363f045ab80b5147628fc12189d91a81147663b813b11ee24ac28e8b5892572acc5368af30bc63ba441d8d290cca1fbc800838f144a33e4345881f0c3240b247bc13b0cba24ac2318d1f210a2f1a32ec61511ed118e32e902508c524ae09d8ab50cb22b5449587ef15122c3c7474ad58ace118c800856708c641e255ac5671076118c28e892a852b181c14a4a1d98261b8c602413b8276292469682af16ca3e8460c46279a5a3e8209dc13b055e2ff214ac1590be5) (ReplayFast.packedGroup 6 0x2d1c06e834d10021ffc5f78c130aaa23ec6028217203923ee59286228c4f0efc1dc82e306d60d3c313838918b223ec5948b97169221ec028c1ed06ba104414f83b70346067c36f81550a9e014247dc2e3069e0e2462c8745077e1eac43785fb15262d041d788fb03da3a4447ec54d0dbd23ee6638031006629dc53588d383da0d740aa47ab8f160b8c1a783890f55189e1a783bf07720b8c313874518b21e9c43788d311eb2e3c79d8b4091a70b8c1a7878b0f571eac19083010de7082c3884627869e0efc1e183b905c61a7c1c687450c4e2b9c5508c070f4e03747d08a25145a32d41908d37060a083441385ff0de523367d28ecf09d63e342b9482781ba40846d48d991f1a23d2379c3b9077e1e9c06e82e3060a082c5948aa30e22111e43d84471989189e3a28626888f07ac223462790de17ec1b7838b071a07f432986f315222b5c5498b171fa620046c08c2d17d220b42aa866d0bfe3e9425c85f70c4e26e23d5ca251f411bce1dc862390de1e2c4168abd0f55111616f840e83fb0d3c7d0886f06de0e2c1c683b905c628945118321131e32b438f883703fa17fc31784c517d21e2c22244c58aaa17ca222ca8b112d07f641688010ffe1e2c5f48c0315ae2c5c2aa87a303fa3e92089c3bf077204e40898a9f164a30645e88b9510de18ec2c08445198e0ec42a686df07f607b419b80c901f11116437882d098a30b2089c1390226194c2228bd316122a0c4378d81185a188c41486f28c4721bc5418b090772209a222c6530e8a188c45c87490e7e2f042228c0f0cd2394c5f148b990de18ec78b85fb0de71b542a68cc68c471d1432983bf0772188c5948c070de61e9a311c86f0c763c5c75285fb0db2356c4164113869e04e40898b27160e21bc31d8745162e1df46434113877204e408987450c462f4c5848a83179621bc3c58897075e331c748854d0dbe0ffc6a3489790de209e41687ab9d220b7c20786d10fc1188e1a783bf077204e41b586230efa2e5c43d87ab169207b41ae8411053e0edc31e80f30dbe1b647e08fad029e151c08d869c8f571d146038b290de704cc379477d90de18ec78b85fb104e225c2c08a49033e20dc3cd87d90fae0a7c2a680768c471d141df83b90efa1e9c31d86228f4f2e5c5a4887b1e751df67d08133069e1d141718a2506420c0c0688ea51652301c379c04f05fe2a5a29fc2df0fb90bfe2a782fe8a1f156c2ca859119e21464767411387720e24287853f0c4e044a311c86f1e2e17ec416878b185a16040798b408a7f2a84540886f0c7620b43c587451521143e52e8aab15ce2b1c437863b105a30b42c084c58332111e20787d50dbd044e7d083b9077e0e2408986f3149220dc4dc836f07160e341a782e3144a0c8422384c51d9e3e9446281fd0ac615840718f9b110113161a787a30a2a17e42fa855b0bfe131410b9044898b14fc2478a9b0c4621bc416878b1fa5111e512832107720efc1c481130de6292441b834f05c6111c825850f0e8a41342628f4f172d143e1e083c30a1d1bce5e98b39170e21bc79d450f912628444c38836888f2894190883707120d3c1df83c305c61e8c28c84470a1e085c18280d11d7a2e5c5f18fd71691143e1df850f091e3af454d8623972e2f8c70e8b48888f0e341a782e31446016c51283212102164446788d30abe157446284471111044e0898fa08a7f1bcc7aa906d1fa5143e824904b098a1112089ca49106e27f44dc836d06de0e2c1c683c107860b8c5128a23145a0c8402d8d37022613c42878ecf1f4a224c50881fd0fc6158c2b08881041a22e411987ab09721d9c27785f48a1f292441b89b906de0efc1e187a30a2a17e42fa85630ac217fc28780d10b023dfc5e9450f871a0d3c171869f060a083444088f489e3156c2c885f90be614642708fa4822720dc1c5838d07820f0c34f90472092143c7678fa5112622b44b68983136226d44cc88d311e2188c0ed904f106e0e2c1a783bf07860b8c34f8112898b21bc41688010f162fa2222cbf1180e309c5e04113944a0c841828217145a34dc5158d67027a14fc089800f018211144cd84c50e9e1d6c27844c58efa1314278450fa092413c3d1850f11f51bce603906d1781143e28a850f0f461e9c512834f077e0f0c171869f0e922334379899a91f73af45e948cd8d3e412c82a46f3944a0c841718305042e0834515838b071a1bcc00788fb11fa25c44de88af140e111482846f3944a0c841718305042e08345168d37071a23d437988cca0ab289419082e3060a085c5168d3714560e2c1c6857f08622334060813d03b623b44d889b5027641463119050919b289419082e3060a085c5168d3714560e2c1c688cd0c4623d44da813b20a31df427848f5919e23b482848cd9382272446688f520a3044c0ed813ca08f0e2c1c6834f07820f0c171869f208e3b3c45688f103b64144068904d209141465168d371446016c5128321060a04f41068cf0a08f288c02d88370f46143c28a85190e9216642c881030aba411c824cbd310022f1a823ca25064228ac1a7869f208e4124182904f81a241362c0904b8c7618ac5f85049841a085c442887d140e22ac4b5877d088a13c2823ca25064217fc31189c110fa0834822d0670609316606e8daf18b20c0a81ec1f5050a09ba81dc4710b2d40e60fb821aa06f154c2ca8e070fdd)) (q (ReplayFast.packedGroup 6 0x33e4190894900b632b42db868b103e36d463a8837178a1594106850e851b0d3443d838f0d3e170c2d78de3177e2f840248ebd125e22746848a41103e2a5c1098777051a304c3a0825f181a08b465ec7ad0e5d2a5e44e8a410d160e3c40f84ef0eda24a46568b2315c62a7437a83bf07720b8c3a08c0d0e222a5c06c89c5197a156c4914ebd869a0e3c1718c750606082c10680d101a63ba43458a350e222c9454f8cc50c7a3af2774c2e3071e0c0c0688c75041a082c2ff8d97103e28d43888ebd995a32845918ae3164a2a7c54e887b07721e0c6628c1303d6103c0d287d502ae1b6c1c18653106e1e8c3ae8ecf124615744404de3869a0e3c7d08a2519f20c8440f8d8998ea1db43794d5b841631d2223c13910f60efc1dc84470b1623d43a28cf08b1704e40fe8c330b1634e67ef837b177d162e2c58d390bfe28ec3454c3398662f4269cc34d125a34b451487ef1809162e2a7887b071e1b54329858b125222746568a41106e207c3cd8cd78eda1f5a2c5c34d19ad111e09c887b077e0ee42c589bd088e309c3a48cf1972a3cec5a34cd785c60e3c82c4c27970a3cec59b49bd9eca2e1a223c54f10f617ec17f8031009e111c0f687e10dbe0b7c31e863900ed162e09c887b0bf604cc027858b15060bfc6b4458b869a162c44e8a2f137a1fbc5e849bd827221ec2fd8133009e07f42c5889d14821a2c2ff838f103e1db44b88a2f069a309c4de4cbd89de22bc8008a09106e1d3c3bf4c27871e2274520881f0d161db42ff887b077e0ee43889067154722745178fa1152e1d046064a978092227451789311a6e0d347d08d67027e2e540e980ff081e3a7c545c2df044928462a38cd68d4701241a68d67027e06240ed80c10d4623aa4dec7ef177d25c643d85fb0a9e12bc36f87e10fae1c4429781e505ba0b7c00d82248b1704e443d85fb0266013c1a681fd071e0ee41718c750a3a0c0c105820d01a6162c45e84470e2123ee3348591007e11a42328467163602d2223c87b0bf6331431e8446917b2f4444bc7491761162e43d85fb07860ee42a782ff160e2b1c388876d0f063314223858b103e2f3c31881eb0bfe28ec51a8bc70dba259c4b28cad0ca61bbc2f888370a2a3d5a2c5cac7160e21ec2fd83b90eda1e0c6628447103e2f3c31881eb146a2f1c36e8cad0ac2194c44088370f463b3a0fec3bf0272044c43a81fd1f150b5e2e2858a83fb0efc17182d703fa31ec43a83b91bc6225c6538a76912f173c2dc85d307121a7c4008cc70ffe225c47d8929126232fc69b88bd16822cf45a285551dd122f62b3834d01ba25c44de89230dc622f45ef49bd8aa61d1c6b94971971e2ee41af80491a720cda47dc705168223de3a38b36912f21d43fa850987f2351a0fec875077e07f216bc3bf05c60b5c2848c7a8c471f8414e87108a13173c2dc85d310ea0ee46f186230a122a4c5358a8714fe085c65e45098b9e21d428489711059142643a8623185a07ac206835f057a1d1c5c742d790ea07f663d85c505ad044e1df82e30272044c0fe83890a122b9c5938aa1172e30641a78fa1144a288c190805b06020c0c10680d111f62f4c62c80d7169217442dd81ed06ba2a6c5e08be30296154c07f90090b2e19c423280b48a130e241df82e30a122a7c5928b95198e18fc2a68791112e2f4447b89bd1809281e3828929140e154c3a38be10b6e2efa503c9231b121f5a4dec8010ffe2fbc60985550dc6248c4948705168e26d62e88747177d23de5e8886f10022fbc2aa88f7168e17442dd8e8b191e1a744c3c5310fad23de38280dd126232fc2b988cd88621c3a44bc79105c616bc2e38f9d10022f845a38bef0ab60d343d58c05042e1b8c66a8e3c8f571164387450990de0e241df83c305c60d3c7d084bb0e8a2894511832100b61c7c1808303041a225c28480dd01ae1eac56b8a93162e2c645a083af198e17442dd81ed1d22136c2a68bb917b61b6c453865311ed225e1c4834f05c63e8451283210602083438f8a23195a016c3a287ab17962b5c58b85af0b8e20045ed8b4117d2225c2878836904f19b441b47a78c7618fc31788251506331a0fec3bf07860ee4171869f03fa2b9c5938aa118321e9c1a78fa1097628945118a2d196a0c844fd8cad1a6e36d447d8bd301ba31643a2830506da301c1068827119a1bcc3b68783130e305247dc5c3152d07f61df83b905c607f44da88fb17a126d643785c30c762efc416878b06f71d1c60241fd83fa0dea4c3c7a3106e144c3b241fd8e8a0ee40fe86cf0c5e2094437840f05be3a443118a9283fb0efc25d87450a120d3c1718fa1144a0c8438f8cb510de0ee441688010ffe1e2c5f48c0315ae2c5c58c88f50aaa037462c899b0ae207f4378866d119925c6367840f09e30b7c748437b86f621bc1df83b9100213c43a288f489e30d3c1718fa1144a0c8438f8a23195a016c278874506022f2c56b8b1717d2225c10685af106e143c5ed44f186de13c43a2889691e710c4479489797962fa42d786278cd22f6a278c34f1f4228941908db505c61c7c5118cad00b6263c25d88370e8a2f2c56b8b1717d216bc2788bda86f721bc1dc878b105a18ec31788251506225a089c3bf07720b8c09c81130c4e2a7c5928c1910de23ec1c48cc70c7e15343c886d50dbe194c1ff81ed0fba2d1c3cd837b0e0923ee5ca886f1e76) (ReplayFast.packedGroup 6 0x1bf440e456d8ada0c127a4c7ad1a951bf665a899b0dfa15ba79dc3050e1215da720c7b70e5d378e2a784b09b03016c329900898671ef46194d4f8b72324e43c8c929a731cb439987b90499343e37286e710f933c6811813e9973171473d4c6f92d2310e4c58dbc93db154c06e89ed1c0930ce3dd809e95bb0aec61d4ad9887e10e461a4aa3924628d254bc5531c0a31046d34a2f8c02074c3594a0d802e00540098109064e24ec4c58e050ab6281e40089c2938316bc2c049bd81ea0c424dac07300e21e621dac3b3076a01da4d8c93d0fd125f62aa8fb491f7154c06e88f5934a15ca246c429091923a62ad896691730c9c44bcc43126d07e615881f904d91df63f283008c432c5400d80191419162e17289668acb0e543bd881e8a3b1b9c172899a888f00fc61c84468a1f0e3c30584f1860632e42b844dd86c634c225dc8630c5112860e28128888f145c0dd8c22856f0c9c15b832885ff15742328596851b034c173830283fb16042c181a31a1d06267848c6e816b21ec1a682e30a9e02d40c480dd03fa085c1828929126222746568cbf145e20ec32986d50bfe3e842b88c190aaa18bc5f741fd90f617ec6028c0715263e845118cad107620e4329879b0daa36047488c2d0a7d0626619854f10f60d3417181fd051a062443d85fb180e2a4c31d882d1a9e1b7a146c3891c7a085c6028c070efa194c45c41fd925222746568a2f10763e843298c190c761b520c4c217060a03447528e40816b153c43d85fb05fe12c4218803708aa02d460c8bd301ba3e845128a23196a32b42bb883b0bfe194c36a40b590f61e2c663882d09e21f82028c1fd02720a3443d8051016a06246028447136a26f2223c189180a0e3c171834d0aca28a444e8a071a71062634f87451f4212ec5488ad7162e3fcc7b58564816b0dac409887b077e0ee42238a9f164a2e5405a8b470ba216ec2e381ed06ba2a6c5e88411053e0b741db81a3033e052c07f811b022e062451a868b0c162fbc21385470cf2323a213c01b003a010a0c4cbd117c2154c5df887b00b616542cb865308c211a46478c0d0f9e1cb205acb23153a0e3c1e182e30d3e0d3405a80dd0e0a24a4498889d194232fc69b8a410d16207c305861d0c3e1db447a8bbf0092359c09f81db11d623b46958c390a7223a205ac34d16462b8c54e838f07820f0c171869f17a2170c2d78bbf17c201240c48a3b146a24b44be8243194232b463a8fb3060636d410680d101a623ec5f7862b0b0a10c405a84a10a7a3b3c7d28fcd110213742ae86ef084d02d6232846701690626024834d16462b8c54e838f07820f0c171868b103e13bc28789291262328402d8cad1a6e06246b3814101b2034c28e855b11f619a449185910dda2b7441b451d89de18844e289c1051234ac29c8382831306240ed88eb11da22cc4d8867108ce3b44310450f871e207c1a68d88888f0e3c1e083c305c63e845128cf906421a2c28e8de3088e2a8c30585d10e922c0c561903e888f111c28785c7112d143e28784478ba2170c59c405182720dac0fe8813051a21ec1df83b90bf6111c2c5874500a22e522c5c44702720dac0fe8813051a21ec2fd83bf07722e3c028c58b00a226f22c5c44703fa2b642c5444782720dac0fe8813051a21ec2fd83bf0772111c54b8b9500a22d1a54bc44702720dac0fe8813051a21ec1df83b9152e2a6c3a48b8519e22cda54bc34f152d3c5e0f6815499e30d740f6841102aa0a7c613c19f076d25c60d183b6888f04e40fe887b0bf60e3c1e083c305c61a7c099834d009e25c462c80dd0e0a2b8c59189291262227402d8d3714821a2c22385ff0c16187c5df8bef1ace074c0ed86d911d6194c33b88b317c2119c2114971827207f4146887b0bf60d341c782e3184e2f444b88a3b125a31d4181820b01a233c2774c66d19fd33c654f85810c7a31a247dccad0ab619a47a488fa92e325c45e84c279bc607f24b8c38f10260dac345881f0bfe1db42c0819f076e1a8e1518710888f0e3c09c868b103e17fc3b68970851b07f41c782e302720a342238c27069a316438286a3180a227469c887b140f29042a7881f0eda281a613c3bf077233c41e083bf07860ee47d08aa30ba2309a551ca2519f21a2c30582e3071e0c8428e8aaf15de40fa351c567071e0efc1e183b905c61a7c099834d18b2037438289291262227443d8cbf1a6e2904345881f0c3a1db447a85dd177e162455186a3203e15ca47accad10f62c8c57186f5091e153c2db8be10fae154c3cd8573124620dc20e84430ce225b47674447851a07f41df83b90272111c56c88f50e8a33c247ac87b11e92b661c782e3069a3164382889d14821a2c56c860b1d7b202c5f74447877e0ee409c84471d7a33c643d8cf09d7b0efc1dc81391d7a309e3a4887b184d3af61a781fd152f365409c887b0bf6153c1c7868b103e17fc3b686df03da013c4b84447851a159c0fe838f077e0ee4171813902660d3462c80dd0e0a2c94498889d009e21ec69b8a410d16207c2ff860b0eda2fbc4b88bbf1ace2a8c0e9840f0dbe1b6416e85470a9a19f400e9030851b07f409c8447051a15924decb47117b1d145a045659866170c69c428d877e0ee443d828d137a33c42e385c30a1f1d2459b428d8dea0e3c1e182e30d3e0d341468bd1160e2b1c5408fa109763fcc5128a23117a))) (q (q (ReplayFast.packedGroup 6 0x172415a4027804e29ca4abc5b90b4d01ae09f8dcb065100de11c84691d95009e11b8a9f004e29ac01a8a7f0e8e29ba01ac3671d61009e53b80150026005c01a806f046e2a7c77f89e100d62a9c4e7874713c600dc013876f12ad00de01b8031109e2a3c2e78de2804f0b841a180dd042e0c144948c2f117224b451d89311a6e32b45328a5d004e32e42b28c73103a08d41cb86150c3a224461c88f11846076c7648d289973005c00a8013125224b46178a3b0652207407f81090c2a182c0128a8f138616e469f4c738d56207a62bc27d0f720b1c3974ad18e8a29ce55e8a9294671e8c4594a0d878e0c9c0dc883a940f02dc0af4957901a279245cc3c7020a0c9a41fc7ef1c0e165a383c803142518d64b487e9197e22742b98707060900ce01b80330c690e6e1cd889112ad01be0378017002a004c1b0ca05046f00dc01a8713046e2a4a15acd69139d08de3a28a6e80df004c00a801700de284c53d806b154e29dc7f989e1046e2a3c41f88b906860ad40128361143216cc73d4361868619641df82e914ca297401386010aaa369c65d899d195a30bc4b28923107a0c9c2f881f71dba041408083609173004c00a801700de284c4368e66907f004c00a801700de281c50942b594f60efc174865f141908de00a8013002e3fcc4f082b5193a281c53d83bf05d2005c00a80130b72174c54389df0cd22832037ca7b00d629dc037823714e620fc7c58a9e907f29dc035823714e62a9c7e9884d077e0ba45328a5d0fde28945118d2d19f225246568c2f18c62ae46948327064a3b740dc808b1236213417483bf1e6200cc00b8015002600d418a8389139e207c1be8231111609ba11bc69f154e005c00a8013056a20fc502884d071e0efc1748a6514ba009c51b87ef144a288c67c8321129232b43458f3118c62ae46949019057213bc11b89c4907f0ad41c78aa7077e0ba400b8015002631ec2dc85c50ba62a1c54189df0212037445c43eb806600c478b42b5806600c419f8343068a29ac54f81478ba63c5a037c06b154e29ec53b83bf05d2299452e8017002a004c547884f00de278468f838f1eaa1a2c6c38a3b146a24b449c8cad19423b6c1ad8d2906fe0df415a8c23052e051c54f83eb068621dc80843eb86060c9c0bf8538828f3f4c41f406f80d62a9c53d8a77109e0efc1748a6514ba00cc00b8015004e004c01a8f8b06260c54502833f07121fbc5128a2319f225246568c2f104234ec798837d1db634a41928619114e0ac4459406b80de2114035409f86260fac18a406d88321302035c86714ee005c00a8013028e01bc3fe8c57140a3f4c329806d006600d44048805100e29ec13f89c305d201ac5398313062a0d8c1fc89df14661a143408687013e2a1c169855b021238141168aac9467004c00a801714262a3c5688a331f3a2a0a035c80914f629dc00b8015002601bc3fe8c57140a3f4c509806b107e2a3a035c80900da01ac3fe82f3076e29ec0098015002e284c1c78a7705d201bc62b8a051fa6194c34286810d0e027c5438c73150627b453581ed195f0b742074c73806e00cc2c286bb1cf5315e0098015002e284c32988631f1620244f08a7b100e0b841c7903f18ae1a046398a8713be27b465c8a1898af004c00b801513863e2c4f08f7f142505e60848c571c0901be0a38a77002e0054009806f0ffa284a037c0150026005c0bc89e1203a2a3c037834506862a7c6398a6a80df4074547881310ce21241ee83df013e0f5453d83b9002a004c00b817913c201ac0378805100e135c4e1904514d607b48108caea08b0b8482290231505411601b80330b0a39ec2d78a870d96156c0848533064e1184621cc431275408e2aa902298e70d9c639501d802a004c00b817913c2407481fc34114dd407634f881310ce21241ea8a7b002a004c00b817913c20b8441f8a9f100e270c7bfcad11506155428780dd1ccf220c535483f8d3e214c6ca883e99a319846684c33821a165241fca8f002e0054009865d0d1628642ff8e6682f300cc01a8313062a05e41f5884887fb22444ab839882f300cc01a831307fa0c520a3cf7f18660f7c53b806b002e005400987fd101220fc4038841142629ec0bc89c305d240745478ad114662a0c0a385891f3a2a7c8088f8b13c20d0c811c0dd0a1d3e2e01980351f153e7601980351fa6214c80f865d144a29cc67c86950629051e0098015002e284c5418a8f14ee00cc0188a870caa051c7ce81d101fe04b42ca815513160cfc1b38a2d140a407e42987ee9f3b00cc00b8015002600d40f089df152e29cc18983fb0629051e5438013002a005c5418a77006600d40a381e113be176c54b8f9c828f01b4035801303a204b40a38697076e103280ec80700d6004c4048179108220fc3fe8c3307be01bc0f281d1203a04b480f90218c9e171c73d501f8db61b640a387cf082140760098017002a201c3fe8841107e01ac037901d0c9e1b642dc85b7140a29fc3da873d13b93dfe00b801500261ff440389c30ab615547bf8024a03b16bc73d50019246288a7bfca191efe39ea7f9c033006a3f7e1d683149fa70cfc1a28fcd8d2e29ca7ceca731f170d941894f7f8b5e2b4276cc3c31db1139e27284e71bcd3dae0c7818b1bfd3d961c78a369eaf0f1476e88389eab005c00a80130bfe18547338a188c6b18d42c24f4f99f2) (ReplayFast.packedGroup 6 0x366e4128b2910f602bc05685ff11c62c946cd8a49148e34b467c87ef1b3a20826cdc87b11c620945948d9b0ace21ec2fd887f0b12177459280af015a1fbc19f84111d520ee472c4d9b8bfe02c40578a2519f2366c40e4f6995ba15ba24ec05b195a12726edc221062937463d48c6290ff2c3443f8b2510ea421a6d8ca49148e268467c8e1f0add2b762188a609487356465c487f95e2382443d887f161a20945948aab016202b4050808f011a298c04885fb0db63da42db86530cee2cb45828b11109a182c2aa87ef1b32289451180db196a33e44c78cad0ade34fc40e84c50be220dc41d843b052606cc28a8adc904b21bc5218b250bf636c458c8825161a16dc6e84825816202b441286db0ffa024404685891bb536c63c5909e948717ec2e78b05148636c284fc0b1015e1f82412c62f1049427608f814aa1330c4c0648d7ea12f0754359509581ce052a849c0b10156115c255509194362cb2772c32119f20e5c7728308a11f17c43a888369ce339c429d508d932614ea845c08f011a024430a860b162a19ec5884dab815e02b46d550878b7217ea7b4cb0d0d023da2842c99b210724dc625508188220f541db507b9356381283cc55b1ede3dfa7cdc2e51f35416e244872c9b4b36947264e5182aa054c06481309c3f10c4530881c9bc3370472e4da59bc2416c05880ad0156394425784b116121184218855320f226ac4c58cb5145a15cc3f780d1067e369470f50798aa6416c05880ad015616442cb86530cbe03fc58a86d70bfe15bc65a8a250fde0cfc0a98e08a0ef06dc45b506f90f617ea834c0f50b01418e257848d0961416e42588510bf62c52680c3cf06ae01c482c819303320e1c204880d057e3404187505986ae0c422c6c7e70b19415e19c8e7b066d41560d08d7b20a3008407d504f861e0e961d283a700ed4136189830f0e221c4c0cf8501054e01da825c65f10a220dc2c8851908e105b61d0816d0349412628181a300ed3fae2b08feaa08f1edc33f8532a08b2bf423f85b70a9e12bc6a58c650f72400c34185ab023a013a3cbc98f0be2131441d8515036602dc0bf82bb115a22dc61188e7110a1e5c0af82ef13353c862fc85f10366060c790503f905a16143868314a043153c2e186d492b716bc2d243c9871e0e541e4895b114d40767bc86af0d6614dc0c38c3aa0072bf400d8019003a28527f9c62b13813f362a7887b0dbd3e5e0318a0b0efd277e578801b003a00644ef4ab58d420c94193823902122d0a350cbdd156a2e7a0c4c4170d41004e0098188876b004c1da4ee780263e5a213c013084d0fc600983f083fb004c0fe48a38026228a749c01320052b960098ae4812b004c04a40938026024a021c0130085025e0098096808b004c0224acd80262b32023c013008d28c60098a309d23004c7494cc580263312746c0131d2136ce0098ee69aff004c7464cc7802635fa616c013185931a60098cc695a3004c6344077802601da55ec669106d2a9e27a84d284f70a6413d4a9f8332103a549c19d03dd2a3e32c8a8790a22a0e63b8ab894ff13fc3874a7b8cbe1aba4e7c54f095506be2cb85170b2904f60838595035e04f210ac5951b6604f2107c215041e30d2018c21105ca0c12013c1090279005e42587f4802b173c02c40138026005400b8abd1526273c018884b194e009a502c127066d0b5e43c82d690af215c63a49cf939e28124f0c1c502550d863e486da8063005c00a80130062009c1af8360939f1d144e7469788d20fae2ad86550b210abe083866b201107ee337883a8227049c19e40b5872e036418440338ce233fa018c017002a004c0188aa714de0d82018c017002a004c4e78a7f002e00540098031006a2b445024031806229fc55e8a93004e005c00a801313be00cc4e38d5301fe02d43a28a04816b005c00a80130d2e01644f085c90b9e16f45418a8f150e18541bb8c411b5100ce0188a7f03f6005c00a801300662a7c34b805913c217242e785bd05c60e3c5418a8f150e1854037403380622af454981fb0fde28941908a291f9900c653f81fb157a2a4c0188017002a004c5098ff313c21ff45538d1d140a1fbc5128a230642016c01989df100629ec17189cf0272085c08980b5060a170c06e8a82806729fc3fe83eb151e005400980171fe6009c55382af066e03fc08f8a871fa60ddc4e1803314313f4e2ad8fd294ff29fc64b8a9e94ff29fc55e8743152540463ce88389fa719a42ca4f9d8a8e1f5a7c5c0ff07720cda7bfc66910753d562ad86550b290abe01383cf14f600540098017055e2782535c6151bcd07ee00a8013002e0cfc0fd8a9f0d2e27844e7834d14d62af454980350e8e29fa537c85f0fe907ee0fd8a6e9e2f154c2cb43eb8ba20faa0d6c1ad035e20ea77fc0dd19713b261ae811f1aa539ee166824e9ccf093c19e41fb867e0d3c7e641f383f607cc1804e0785da15644cd450d8d72143429d4df1886630d26f1c109201136ce0e98db29b9710e42b74d698bfe1b5269fc60b104132e62aa860b0ae129de2da858294e722ac532c903043529761099068934b19c423385908e0f10e44424495907634a433a42b581ba154c47d8303125224c402d8d37092901be06e89a51b51009e00b8015002601bc0138706846f15546d486691be1009e00a8013002e08dc54f80271432005400980171cf6)) (q (ReplayFast.packedGroup 6 0x3e1451287e114c636fa58ec86d163237d4582808f0e222bd4110873f049a31e458e4f8599f232d47048431026e2c5405880af06ae238c3f0884b10e22ca430a88210aee0e2406883109cb301a43b68df5160a21b458c870f1cb23cd622b8b089e2721b458c87131f0a0c4a72cc86d163204dc58a80690c2a1db44668de69c6321b47188b189c87007c1108d7e9b8f04dc58a865f1b8e2cb26fac8e31bea21dc84f4e3191c61c42708c6590c0a1aba705ccb51bcd37d66fa8b249c1321b458c88e30e1d371e09b8dc716290f8e1f183349bdf197c6d5c599193e0d6a6c9c11f06b20ce267fc01f01f1238e4368b190eda1e2c471493f9afe426400f905691c701a459440a1804205ca034ccff161a02845928137162a214c0348b090aa6185405880ad015624fc5968867103a28ec4d082431a5a379c2b88a631bea10c4068833f1b262c144718af0927f04dc58a80a1164a214c0348b0919fe2c3430a80b1015620744158da5147611842eb89a1127e12aa050cc99014135b66d88a1a99ff028467f8c99164933fe0348b09026e2c5430a80b10156214c67f8a3b134234b45318d6d01a215dc2188df5160a12c42df8e089adb0cfc05680ab15ea0d4c1a48af1213a2bf267fc069161204dc7238b1494c704dc80f8b14814302845318091011e02344608c739a4a2bf41a08af4983f03fc1bb4a638122023c04688c11c222c92471c14b1c1612aa050c8e3164a307c58080a10122023c04688c100d22c2409b8b150c2a204c4d389a1113a28ec5558b2d1a4a218c57e8af51b5635b4170838906ce1c1457840a1983e2c040508a3b14c52aae427881c94c701a45848137162a1854404881d109e2cb2050cc1f16020244047808d1182090c6398069161204dc58a8615161a379c2a9886d1556298c404880f165a3c4c427881d1056062451a8a3f0142248c4ec8f2714f531ce60f8b010122023c04688c100d22c2463980dd19723672639c8e3164a01a457885c11cb1307e048808f011a23040348b09026e2c5430a838f104628ec4d0892d183e15545888807165a213c02f4c1f98ea082c09b8b150c2a21b458c8ff70add238e0348b09026e2c54470c8530c2a380a44fc38f18e5209606e83430605019603280fd015a02ac04688251c62052a34dc66319fd05161c7881e80d321b458c8137162a023c046809100d22bd479a8b1d028a2c944298749160a390c22b909308fe23842e5847915e213545078a2519f220742ff86050b0a2c4409b808d00ce02440348807101e1a6c60f85fc828b05146928afc828b04dc58a8af51e6a2c7444f8b2d109e0c640a288e3045a1cbc399879b08c220dc524824319d217342d98def15e1238e57a8f35163a227c5968319028a02c4057906f0f3621dc3ef414591c604dc58a86530cbe2c3473985b30ff20514636506f95ea3cd458e889f165a04dc58a884f106e292449c824319d217342d98af1161a0d1c77c8f049e6b21b458c873f0e822c9465b8b049df316347024e5b90c63e4a72cc367104938c62e081309be708141134d6d815e02b403380652102104a436c86d165a1ff44368b2d1be6217c4368b2d0dea02c405787df0f5e35b2715c01f040635fa6fcc2e10651227e42f889e9bdf3c145864da38746375a050c137162a197c02d8cad1556028453187e705ce0b941ad8837093a165444282bb20ed21b64368df29b3b203c588486d90da37e264ec2e11df1308601080f890db21b458488998b9233a2436c137162a2aac0508da3163a21b4594884f1cb6185440e8a3b146a28fc4d08cad13b237bc5828e2b161a197c1ad8a1b1bfe1acc7598cd10576308479a486d9b462c74047808d012221b463f88c115ea38c464e87f50f5a0d9c578874701ba2c1444c8d9c9c9b38fc41c4e478c2a2072722c5cd0ff120ae32f85530c2a20ac2c84df789de13a435c4da18406089a6cece2b161932163298c77106d2c862ad86691b3d04de43d81368bf7007c0b94137826e2c242fd85c50b8639345924af9907626b60db8594826f04dc83785d3164a1744726482b905626aa43fc61f1041211e30e843b0add209605680ab00ca05540a980c901f904de09b882516522be4592884d165a212c05880ad135a2094594813715f22c944268b2d015e159c42585fb10fe16242ee8ea90f5e2c8405887e10eda39143cd8553155602b4050808f011a298c04886530cf6422c4238b11081e0e244118a351f22391a57cc137109617ec43f8af1016202b447185cf0db62c143298553011e02340488d250fea2bf457a833f06ca04247028049118226cc06e88df027d227e05880af190904de09b8b2d10f62bc457c889f164a364c3f7489f826e2cb443d85fb10fe154c5788825165202c405688e30b9e1b6c5828653211636744d58e05113e2bf26cec553196a33e42b7881d086210f43b6870f16312be643d8137165a2be432980b1015a26b64d686da9b373d3c2214af99446016c5128cb5026e2cb443d887f0aa62bc405880ad1c0a165457e80ff1b361b6c2ff8af89b3732d409b8b2d15e221fc4128b2921162be66d48d4515f104de43d80b1015e02b46cd86db0ca604dc6fb8836826f21fc05880ad10f6366c36d86530bf6154c5788a491342090c6968e050b2a164457e84611a4a154c57885890ace02c40558b250bba1fbc09b8da10ae5) (ReplayFast.packedGroup 6 0x42e603b84590afd35fe6bf80fb00e2089a85bccf91d6d290646f8a40a16b1cbc12580aca1670f6c85650b18a421222857c5c71d621602856c867109142ae12583e5066942a63e087c3084d429e54d81528d6b350c35a439b952e389c4b186150c2e184c10c839aa14b154c7344a338f4a28ca851c35d1aa54286428805ea13f03c4188509d8c1617da84ac3ab075201da849c5550c023662848c0f300ed422e43b8ce6a11316cc2d24f818e5e3e043995019944a33e41c782e320321a2a13ac2750035421e1d0839f00ed420625c8c3aa0ff0f3c19a4d8f907234a46c75077a0ee2d7439f8c00a0ef1cdc3a28b5ea0df301c836c74516c941265fd860117dd01960329048a09f0194827504d80ca41321dac06507693b9e0328ee687e301941f841fd80ca07f2451c06511452b960328ae48037019400d401980ca006200ec06500393a460328e90998b01946624e8d80ca3a326d9c0651b6535e60328d78998f01946634c2d80ca30b2634c06518d12b460328ad098bb019462e407780ca01da823c29307f940062a990010fdd40d63da89cb0e5a11f4047502780ca18dc3198076a0470d640094fef8ffa20045f94dbb80ca00746dd4f89971a08e45fb4f8590ea339a7b0cc771efd0e9603283a48027019400989bc9ea703c41b183109cc3185473043618f8e0d82723c84f1c8d3cfe032801d21113cd603283b50f163a8a584c06506721ccc584872e9e4f03240944f138b0216142e1845c9d63019431c863d00ed3a4e032801b003200744e34e7180ca115c836870f0e26291428182a500ed3966293842d09a5392e092833c9c7300840954173838a05ca3e8c6d90fa21b5a718c4870a8e411a717c60b103938a639b8b789c2b11ec2d24e098f3a2dea6fac34b16d1371e0f686dc922b24544534a078bee17c40da8a069b7f0b7c2094da580ca1f643eb82df0a9a3a34634882c8247048c0494d9d9342379a69ec6150cbe38542a98a49148e29344d0824319f227646f38dff0b2220744108a7b087e062c236877b1ce1347e3ef87d90a6a1db43e686ae99eb418c027c065009d147e28f8cf4865b0efc174832c822b04540494cb782722daa061c0c302bd31fe2dc85a498fb092c3974c73877e31664cd8c1f948e20f2596ccad12ca20ec41b85f1057614546c7405980ca153c2e780590daa0d9c02784b1095e10a46b84b2996d60ba45b44b259546207258ccba5042e2d4252fca5f169d1946038865082e703340b9442780ca006421345e78bce2f243058be6962b04742d34a278aa639a43f4846d08d624f45134b0d85c2154c08480dd0686312c49b893b196a34dc4c585710bfe085244bc8971895284e032801b003a00645094b0983963172582c2cf01192c0609385a6811b01940464afd909e41fa57ac7e31e4d014617980508a1f15542874af186a2316256ac84f1a3d017e179805e92c70b844b1464b80ca064c03b46478c8e01cc3254a318aaa38e21e4c397079127b606e8ad4841f00b4107450f85c6143a4f0c02d1ea5017e417805e846700f411949dd85c6408a4b1c34313d925560528e4a91c7352c813465d90a61972436ca951fdd1eae3c687aa90af107c7b04425884a3e220ffc28903fd12b6163903484f7081413d44a1819a1282246c431095104de2568521096102be032801b003200744ee40ad9a0a0242055c0cd13c102460328019003a006c518408f80ca34f2046c01b1d2501a6112871480cf237c4d340658122023c04680ab118202bc5928c730122023c04680ab118221b458c8df5160a02bc5928cb7161204dc58a806506be0d9c57e8af105c203740568b2900d218543b687110e1e082c2188f3f1c4d01960578b25091a019468e8b2880cb0244047808d0156230457e82e110da2c646fa8b051c522c3465b8b0900ce01a472c876d134e1c4444e820b044a389c00f806515e112360578d25164902c630a8cba815f2bd40568b29026e2c54034876d015e2c2430a88530122023c04680ab11820d3c4368b190e221c3c105843110ae2c040588a25196a15bc2aa8d9c81630244047808d01563e8446040af9bea2c144368d5d163102b605880af11c638ba055c86d163202ac1108e30815702ac6fa8b0510da2c644b1844d1c1102ae4aa8b25091a2bd41a98af106922bf419f80ad0156045c84a4955891a0cfc6fa8b051c522c3463f8b291cb2267402d8dc710da2c646fa8b05196e2c24246833f1c522c342a98137162a3ac43fa8af11096381457e8c7f10c62ca48048b2d0c2a03fc6d8883b07723372246c86d163237d45828137162a255465b8c7f06ca2c245948e29161a39642a9899d195a016c60f8591091a118439687f50f36218c848448d90da2c646fa8b0512aa0d947148b0d18fe2ca472c899d00b632dc5848c1f201203fc034876d0e2208843878553016202ac0478091091a093c25785d515e2381463e4c1f9bea2c144aa83651c52371c5864b1d85d20ca2531c35707b60cd24aacb251bea2c144368b19026e2c5458e8b0d14c62cb44288da51c12115c2268b09183e176c2a9896306c61fbc11089551e25298e5928b1d161a1ff45948e5912aa298a60fcb2516122c3409b8b15015a02ac4288da50fde176c511836301ce016c60f814a963b21b458c8df5160a238c3878b1d1e6931e61df8f0e963b238c05880af163a)))) (q (q (q (ReplayFast.packedGroup 6 0xf7c6dd5007a00e2f82911cb8716d2369c599522187ba0f7c509521f8f7a0f74424521d8822103416f83b6a3732e748dc8f0f170d486e5e691b91b714866460838f1d25485e1a78a28a42b006c00e89daa427466460a5211974e2e7c5cd91071b3d483e0f586daa38f01c48e342d387ba0b4a452c8a512e543663f38570939329dc90590d92205189603189c90c4906660cc819b0621483605d80e2a417172c83450d59f56435443e5005839e4012904c2e31245481e49e832a875f1e4c1d7882c8c4300743105205a10e0f442075203803e03ea900cba305c62dd28ffc0a9014a1ae28fec4691e090bee17d85729947187c65151fb866a2e526e7c5770ade037c6e74c298ef630a28fcc81d028a46128fbc565114d47d60d080769bfb018c61c8999184614ec6fe51f386ae0cd279fc0191e7d1c9e3938590a3e3261435b51ef89da207243fc39710fd47b630c8779103937ce14c8df2a3d7187c7b58820a3d3200460751e790f647960f68d1aa3c7153c2db86d4a3c3433419b51df8a9a01da8eecba70f3a2ea28edc1170085471e07b91c6a3b30e3c171837ca3af0d3c1a98b30a3ab19cc41e51d381ba0d3409f4d87871e361a8e8cbb10c2a2eda169c7bd05ba0b4a8e7cbc108d22f8a8e6c7bb0fb9472e3dd8848a393150c3ee48db91b620e28e3d0270b09100e36a84030dad47161b190dc9b7700646dd51418c5a45028e1c5bb1b8d47061e88caea37f0e5441051bd8afe161407a85de8ca301d4328485d8b4a16ec42e514f9d16453a8ddc6310d9e1b34222c44500ed46e65aa8239170d46de02380430b5546d65d68bc1181e2f8c5fe8b9717a611a432f82e9214946ce5e091b196ca1d1c60351af971a18545c35199a3322fe28d6cbbd0e8e2d826dccb871b722ce28d5cb6f042e2d528d4c1091bf1469e2a98d9e8a47148c29887dca34b2e4c5ef89631689468e0f58fcca3432d7c3ce8b60a33f154c7c151498f7a219c8a44a158086011419f8345067628528cec87b191d466e1ce9102a33318545e751978cfa17f28cac24b0669464e8b38bcca32345b45f15167a2ce303a8c7c109110d46367e0893ea31730545ef8bf914d62f3a8c4c31307f20c528c3c6531cb903360668042a30b2eb45d18615173943de87b8c1aa05f40bc5ea51838d92103a8c0c0f3215d45fe5d1865f173d45f65ee8e05168545ee5e48bd916ea343459f426f87060dfc159826ea2f32e7c8b6868a832b1c7c5384191832a06428bbcb851b3e2e428bac4690dd245ce1748e68a2e32f345e28d9f17612a7e0cf8a9ea2df3d0c589516d97b218545e2516b85d22e52891d123170545a60648042a2cf18545fb5165868a0d445995163974a30ac5c75161974e2ae45c8515f97c62f4c5bf8d0d169105c60b88092a2bb05145ba515b8a5639b28acc1e51f99455e8828138a2ab0e3c1c151538b5203245664b299cea2ca28a8c3bf170d453e2138336a29b1ee416e9110a2972eb41df8b96a2930b743ee5017a02e2f6a8a3cbe316fe2e5c64e8b48a28b072c213514382722eba8a0c63100ed44fe5e9855317c544f61b1830ea2772f445d58c1317c230345be85531bce1ba41718fc6a27306840d18314a263026c8985137973e042459a513586b20c4a899c1c7019e024a867c2d1219d44c604e83e8a25f0b7c88a512d8ea60df2895c4f50856116a350cb890d422d5a894d0950629449e5d58b7d05c60dfa892c00314d1448e8838b9f1c0a2cd27b7c6e91ede4042484c90914f12c6658c8b6a9c1338245bc5121982a2e5c5bf8be3181e2d243ce8c9d1c4620f288fc357144144763718ba8a23710a42445119982a1e7460742a984520aa288bc4692149445643887dca2271674244511190f61f72882d0ff1836441460e510f96ea213c5c04d6585c63592886cbcf0dd22f327c4cf8916b5442e84a910986ae0c3a883cb9f0aa62e72882c85317fd43ce8798bcaa1ff441487f8c18a20b21344288bfca2070d8c4de5073a0e6304a880cc030f3a300287fc84f17f543f660e8be30cbe2ff287ad0f517b543ee5fb865f17b9385e70b8c030dd2300287ccbe517fe29ac5ea50f797c2197c5fd50f58cbe2fd2879c61517e943c627c845aa1df0a4c61d50ed838a033409850eb981e182c5f550e980e601d41db4dc790f6371a1ddc3bb077a308a873c6830cfe27d600d89f491fb21ec47e50e589f213fc36f50e387ae1042870c40b081e0d740f74ef9935624dc77c50df9bce15bc2aa8bd689e7112425584f3085d437603b9095213d436e1c98822a1b313fc84a4d1b8a9e346a86bc5c31ce14356178892292c3093439a43cd811625841e64a7781ea29da7b9c1591ee54316166824ca1531a44347808c9c972124854833d218a228a570c6910d1e2114420809104960cf472585a315c1434608f85bb0b4d3856695815e948b16c470a40f98b06291407c50a9824e42a2725d0d5067a392c85490d1008543561f38112a1a71cd43db87b9003532ae0938caaa197121c1ec83d7219543462428734a19f0b0c3ee49f5803200744fa50cd87b2023c1ab83d7084e0ce2865c01b218543263db87b9084d431e48188aaa18b1a44093872b0b5942b63da90aca18712142438019008d009600e801900360092860c5ad090e024285fc8651091228e12588a30b5942f6263853309f210ba85dc8a10099) (ReplayFast.packedGroup 6 0x165c41986731aca47640ab80bd04d609a42fe88b709aa10544424285871e0b8c06e8da90e0a0c1c40a861d0c3e1d8c142826b14e544ee376887b056a2f445f082f30bfe18c48a08da9198a0b7c5a38efb0fb207b43e2913b05a210c420782a30e2d00ce1c7881f10fe404401987770eea3e9293fc6ed056a2eac400927ea50f27fc490527f85c6303460c838f17a22f842a98923125221ec39c8bbf23ca2d1c7cac70516c52bd622a80768ddb0ad460692870c4b1ba482e45378c2a0e3c37686eb0dc20b8c2a988210c4a28ec51a8a3f1342090c65089d914d6185c690843110fa2214440871711d625ac472820b24fe139457a84430b2e3e5429b853907763592943c2b513472f445d589a310024a1a30bc0df0c2e15c2943c80722094a1606f857093472fec5f085532506268a73fc84f1cfd1e5e2aa879691531e94454489785c2225a850c69f21413d4e1d58f52a13b155484e4d01874e340273fcf431cfd1e5e01587969bfb3d0c6fe439b86860e6a80ecf43203922a642788a89a7b213c69e4d1f909e347a57ac03f15e920ae427882a80a320bc02842ad88da0ab242ec48510b946ee31691ba9c23213c7084da590f6369244fc2e3113d44be3c9912ea2ab0b8c8aa4fd78b763f5a7cdc34f1f350ebe43883aea43f219c90f511386ae3462873c52d2225415634090e680db137c0364aa78afa4152215c42b154d01961538064a5070b8c30a928195461a2a93fc5531b4e1abc35c866103b149f60d48160a4f7197c7565279816e09ba93bc0dd1b3145f68be8b90856b200415a52758fc23bec2a85273860648244944eb59d6a2f1215ac2b5196633a464b82b5100e0d942c485bd1ae7491c6b9926f96ca1d045e04d73a48e49bc939884f247e35ca939cbc30e822d9a938cbc9109e2f52937d247027246d65cd91938e822d42890c26b1b6d42ee43c8cea9bbb2f346c3cbb11ad31d045aa4d598abe37723fdc22120991236230848c856b326469282b48c4b1a2c6ac8da8856b178c59482b50d3e48f43fd8bad15422c9c5e98be316fe2e5c5a483430212201c60e914b110e225c49b838b071a32d46d4915f09d61892637cd6917a91fee91e8b29100e202c3fd8bc5173e2e245b88be516760efc1c780dd06860c0c4948c2f0d411fee403923d10f22ca463787fb15fe2e9c5ce8abf220e2dac5c18ba9166a285c06e83430212235c49b89ab027e22e415b8df90b2e06bc459823908d242ea3fdc879247a201c6378b291ad21fec5bc8b9116860e3c1df88968ff748f4403887918de35a42a98b291b0e2da45bd8b31077e285c084893713560c9c2cb833f08d21fec2e78b6c9b0f154c91e838f1b0e2ccc5c986e90fd222743828b4e9b0f0e3c2a9923d10f20efc44b8b45142e24dc6c385cf166e1d045974d878ff60cfc55a8b2e912f03741a188969ad32ca45e68a81160e2b1c5b78b8722a22f3c91b8b39071e32741a1893712720c844a48a1714920a3463a91d90aba20f40fa82690ce219cc6124c6f96522ebc5ea8b81173231bc5a5838f0b9e153c1a18d6900dd0ad615a8807183a43f4405914b181e305489086e9006a46d215acb29056a1bd4403880b1b0e2e9c54a8adb179a464c5fb8bdd16f230445c8865f109e3d744cb4d879652201c6c38ba3173e441c5d78ba9109e197c7c14d87900e49bc8c88bd917122dc45f2923b109e361a937c2b51652201c43b92590aa649bc4418139109e443c5c68bf9167e0efc50b8937193949be5ff8b81182e18541c786e924a6248c2188a3514c2208a92cd259179149b6427805e98df304460b86e918dd496e3c7870e9f2b11a42a9892d0486259c18391a70b2e1bac37680d703723e52513c22118cd0ad615a8c07181e289c92d805990f2016292dc739178148f643c8f598ba63d6215aca2710ea496c19f923d06be01641b2836719662ca469a8ba5171e2f6c5bb8b41177204241c782b4a4d72d443a38b9aa4bf497c5d9523da47a2f3292fc74716ad31be8178bc317ca2d2c5cc846918dd496e513924d90ea1fd2513c807144d34ce5e58c61179d338e1518076944f21dc64c8c97067e0d7c1b39247144e2ff45fa8ba317fe2dd45ad8b8d1f1228a41df8ce31e1d289e51387f30b7a34ca513d25b24be185492641938686289a07dc0cb032603ea934cb67110e2d3a933c80b175131463f38c51062149963709263887a494a8d9c50309f61f82699d1b324c634cc5d252638272213c930d25518114936594925b24be49348838b6b163232ec59a524da49a04e292fcc1d17c6452c92f524da21e213c92e8b9916ce0d049265247974e491c607525f96522a845738b27180e2e5c5b290fd16fe1b841a08a26a4bb0e3c887525b97a62e7492cd24517a9495e3a08b5ca4ab2f0c3a38b66a4a73f1c2b7525186820d34599524f946a208a926cbd517ca01bc5a54e5f86ca397a925d1691441485600c9214a4930d3447d524798222fdc922c84f0271481e6de8109068e481c4d94c6f85d231ba921c98b12d149061018044a47f1d045ad4fb19f622d5a91ecbcb0e762d528a8d151173948ee5f2879d17bd38267048b80a4732ef43ce8bc2a46f2f3c3ce8bd4a46b0a74151840ea4672f8c4298bd8a4632e5c4298b8ca45f2eb44298ba2a45b2fdc4298c0ea45715343168c8ea4530d045be522782120d1c194522587ba)) (q (ReplayFast.packedGroup 6 0x10f46024c3385d23d3a330c6611865395e01d8e56a59718542a98a25144628b46968cb500b627647008dff0846402474786af0d66142c96552cd881610448439095054e066c1db52cb835604d44aa52c99b862d1a963c6e31b854b165f0917317294b0e88d8fcaa5832fdc5e48bb7234e2f6295fc2df0fb14af65fa8853180d0526207814908154aee14e87daa57315143ed51a98496272a8b2cbe316922dfc5cb8351235137d68b28df516614ade1108714a56b13ac27286aea56730543718c06a563013c25542bf857e09ea142c6eb05094abe39e873f16a53ee62e38fb8a55b087c388515da2ba2e8a955cc13180a1dbc60c52a98e861d145a942a9885a1cb2140c28105514a9e0f88c34a54b28ec67c82431df23c12951c48925114a866338fcb044a01d422d529fa4fe10b49444d7f9afe288294ec7b501214a6e3e0929989061cb294bcd83003538fe71f8836a52b14b4298872ca5270b14160872e8d8f1b0c36387f2a5232f945c08b99193a2d2a6dccdb9178944ee5ea913b17c93176944808f18ba1cba947c825167d46d600e801b23694a365bb82e1171d4a2e5e58bdb181243d421152898e662c14396527f8a56149c3965239a10e103215ad239177503f601980fd0cee203c15a4cf58b9e48f467a41938dd21d8a07ec0330fd6203c0c98c9901f9495e2a386790fbe0b7c1fa91410db534d669a92571771499e8d68c02a4af495c60052599076225440f4d7380463f2a16dc2db2409209617088248067201c019908b006621dc400880f0b1232646b987f2a45703741834e1f85ba0f5c70f4e9382723a4a908ca9915be2c7c61d51e995222b5c58b8c3aa36b011c02185aca34b2dfc5cb82e116fe2e5c5a491178686389a82ed23f17ed413e3a38bc09f8f1dbc5bd4f71824e109a728c821103e484c3b790f29c4b012406e806a808b010c02283389c3f1044205819b03dd336e71288388d571aac4104c6f9f8e369a1cdc2e10aa638144d5832107351c1e4d089670ade0bb41758706955b0bb4442405d8aa601724f6c78d1d452296038872784462b4234ac3a5209e0c4411180f100ed013602688a5088500ce3f5880f006503f65b78b7116f20ad433c867d0ca6349407e8e5110162ca45bd86e9222d00ce34a8bd117c230345fd8553100e306c87b89ed00661b846028801183218544d18db113561c9c41b40338d2a201c60d8be1175600cc5be89ed21ee2fec4008bd10aa6303460c8a730c2a2e541ab8537148e49ec82e4a7385d23dc24f6c8012209268e30a8cb519f2387c535469580661a524b1c10915591a5664c86949217129c387469596d620045bf8807221e04e229bccb519f2266c34a8c508483080c12740338066064c5e88c0d175614dc33e86791b76090437086e9180a304c33dc87b05ba1e0c3d987d884830b8c5f08c0d200e27f451d88010cf6306c33e86791b76194c60c838f0aa63db44d591a7177e0b8c4918929148e27bc1558ae316462a7443d82dd0a9e3aa43f0879b0f661db441e8c1310461d8c1df83c30c3a187c132826b115e22ac7d2890b11a211b44f68729060e0954120453783262eac6068be117a2178c4b18807183620043748c130dc230145fd8ae316462a7460c90ff0f0614da4b1c9a3032700cc0c98cdb12c62e9c374926692c719ec33c867d0ca620045398c0f071e2f745e6865305e603f45a189631a4a2e42539c80105e61ba463782f301fa29ca8bcc8750a9e3a043f0871100362a2a66dc033032619e433e8cdb23d22f345ee8553174e0b8c491892905e60e3c07e8b430e0a2d7a66dc033032619e433e8cdb236a0bcc7284cdb90020b8c01981930cf619e433e865305e631bc66d8be30aa625a44c591a71782394607e8e5099b719f433c867b0ca60bcc63780fd071e0b8c728911717ca2cec692880b171248ec1df8cdb1049445e2a989691cd2262c2349009166e34940848b849ca3173c2a78cf481fb21e40f683670ba600d454d8e5102aa054c08b842701fa0b741eb8a9e98df2f4c5e28d25101648f46374e8190ea33262a78cc88327064c4008e8105e6201c9234e818dd2499c374880710020bcc4058139182a305c4278bf894e734944058c15071e4692312ce810fb1064e019865303262b6c5fb8bcd152a2f745d3855305c6201c6088f6d12ce25a44ea8a47147632fc30b880122ce39fc6074193806620043298193173e2eb48838b9d174646144038baf109e189459a8035242226ac6928e75133518966d38a97133a2e0c656805b06be0d6c7c5900883270bcc4008653032629cc403803522f20b8c3129117178118962a982e30c4a39a42348bc3109e2eda539c80117a6201c92c419385e62004329880714e634940c9517997ca2f649228be2a27736a45a5419383262f945ec8be31712213c8bc88951571064e0c98b3f17fa2e341c7896283270b8c89d8aa1164e2b9c60e8b492296064c5cb513b8aa60b8c941899b109e26ac622cb4b1c0a2e62539d25917a5278e00c801d0036278a376c5d51cc5189617185532506311473442858aba11ac7344033856a30343128801056a306440586ed10f60ad45e88bab05c62f842a9899b1356259c52489fd0fd225444918929146a267493f8c05181a2b8c5918a9d1826201c60d879d006644ec1428b4703da479436d8bbf2456151c23491a7134a) (ReplayFast.packedGroup 6 0x1da076c0ed0125445e1709116a6df33c4804536d948638ba0f7c19903dd37c62aa8cb90ade211c06d80d51be11ea63d483c110714dae3028ff11d6d483e43d920ea6d3202c72c876a80330f7c1ee8018a6cf11e422584a8a6cb12149b1c5a50cfe4d862d485a30b4942e675890b8a6bf1c44387822308b201da9aec0f70c7a16029adc2a5044d4d6694a9288a6af207460e53558cb22f22737cc0917ea19645f44de99972182c6f445e187a6023204bc5ad0b4e11fc2f04095839e39ba049c093012e025404653539b2a3ada9a8ceb10dbd4d3e3c3854d0fad4d3684383d3081d4d2e8178be522763104622529d97aa182c5f9526597a2182c5f752158f72485290cc6db0db2153c2ee4ee79dce16b290ac7b70119475676791d51845482e4398c69081946de3719179900a2d12847cc191c7e306a834c863194d409e5cf82e9171140761ac8fc0a00703dc03b4fb7944632b4512898f211d3eb632c8edb13c6407279fc7b51a953a4e4328681109136ee17582ed110a12fc79040f98916342c01080f89a2b04246258e191fa53336101824c993f15545924b119efe327c7e94acd93163f4a53bd0272415004e8348a7709fe004a545c8811f1a105c2b94a1992ca28d2509c6050fc633e44c78aab13eb1d542f849e5807600f46fc8aba93c720dc15d883a93bf0d8c1d6840c93b72e6455e8b8893870f9c04640af887a2cda046c019011a02ba460c777072a207a458c61d0eea2072310d2b50add011e2e18ccc80333cfc00c873f1b750116759804192aa1aca01bc6010aaa32ea012c2e30ab6057408180d3051a22c4498401d9fa619a47db401b8ca62ae200cc0452006006c00e801910ee00dc403929d162202bc64c88c105c201040128ce50ffa286450985550c16422c4f192651385010601b8c991182201c58880452006006c00e8019008e01044ed89e32692241c01a86211432277c3008655152d276e01b929d015e1d0479f4037806e326446049c3a542485201bc9c313c6006c00e801913ea00dc79f82f313ca1d1c4ed49e58036007495049c3938627d401b880f1622006c00e801914320114801804700824d2401a86210d32277c3008237004a16f48db49c79c3237e201bc877006e345431040379132278c43b8f9313be006400d801d159a009479f80452006011c32f80371a7202ba4e1c04520063cfc1a082e105e627d443b801b003a00644e383bf13ca2b347c9802513be3274084893712760c844c58fd3138620045099219060603447d68621109e3a4a4f2c01b003a00644e3808d0036007400c8a19008a400c4fa83bf1e7e0d0417082f310ee02bc07e823916220c942aa89371eda1b84374921513ca1e0c3f992a10e2245e454584a6808b007400d801906be0112566c5b31599023600d801d0032011c0468732a693173c66641e981e607a40a653478aba1bbc4cd4c71839a31c409545ab8b6e11fc2d544f989f213fc36d50c997aa185460e4119823a046494b80428c4b35bc94987b90c49168e2d181cd25111e5e3cb8836924b24946a5811d21914d163f3835106054d0e29784aea68312f43cf8760a60b21dc7c94d9b961e201c59540b999f232d42aa8d3f103a15bc149818b09da229c4488063119225cc50593430172038417c9341260a266a05cc00f0172366a9a1ccb50aaa15bc276898f087a10cc3bf934101c202e405b899b0eaa42729a0ccb50ade13b4690930310f94cfe00780b7213a131428984c29ce7197c32a8b99100e2e2a326ce730b061164326533d8e5a12146a588e304064a827d6c5c51f5949fe56088072655416e7278b409c1709a41be4d7f9c1626aa154c2a924fe416a510cbd917c618145eb40c9944203246bf533ba35e2e5a99cc80f260d4cde0118f80a66b008c2148d38a6672f642a98bc8a663497c5ed532f8cd2108a817d02f100e3aaa996c74716b13aae75592f117893a0e7418b9686573c3c89b832a95832b0460e532b97d22fc43b78beca65328e45eb4f2b97d23cac5ac5327971e4c965a7874717094c8e9358ba49d574bc4755532188f234e298fc58500ca0c426b7d2931add4c7639687b725110e9e1d3838692af1a0c4ab531b99724c660338142a62f1a0436a4643903a20842718181208d11762d485a5039a3c9c09485810042190c22e5315845a37e2989c05b0d2d4c461118076a61f008c986c2031f014c2e1058308a09341245e8530997962fa43008bf4a60f179c5f88bfd0c022f4a982cd0f0dde1dfa981c51d05ca1dfc980c6f113354bfe252845b091215ec4e04edf975e2e7c5c18ba316d63b7c59a52fd885a4bee93f84d4a5f3073470652f788f2113425552f580ee0fc475152f397a24124978857092bb257400e49d197a62f8c5f8860113a14bc62aa855317ad150623e8541095513ce23c84f28a4b149429886dc894f1c3c77d87e1094e3d6a977c55517e54bb65c1814516d14bae230822d0e514ba6817866117c94b3e9678bd0a5cf0a84153840ea5cb088c38852e38eea1ddc45549e5803a006400d89e4a5c3088438852df9316165a96ec78f0fb54b6e2188576a36b00648da52d9840e093296bc6e325a70d1496952d19156229c44292d102160ada96ac87d110a229c4728265071605841c14299853209f2969c2e120013c5e01f803b1e2e2b2a968c8b310fa042c0d752cf977e))) (q (q (ReplayFast.packedGroup 6 0xaf643587f506ce326443587f3057a16e451c87f50ffe200c40087fd094e3c947378f2b0aaa2f2c7948b549cdf0cfc1af8b29264e3cac737915117922f2c5e78b9d0cb21b8c62c89b10f3648dc1168ebe9cdf3cac7c79323077e482c5fa8b7718064c24737897d18de267465689651ff620f2905d2ef24162dd44bf926316d94bbe5b08b5b16a61b8c931c60124c5482e3a38217006e2eda84cc747176d0af651c87fd094e498451c84a7057a3e3e5a08f4d91ee2cba15ec4a7147220047558f4d266221ac3fa833f0ffe499c401932306be2ca415e8f8f21322e3a7c7cf8f021224dc49d899b13161b8c7e98be8a1331d1c5a74f8f877e312a15ecbb917662ed415e86e30cd2370a7a6c86b19d528e643587f506ca21ac7cc87f30b7a1fd419f87ff100620043fe84a714723fbc5c08c0917fe04845a58b671f1e2f5251ccf111d560cfc1af8b29241625a465f898b2246426451c8b71178a2f5c5ec897d167528e659489691a6e449449189291336291c4c58cbf208216547478a3925de2cc459c8b33165e2bbc59f8fb31ffa19841df8f4d114e28cc41e52ef9b862da45c6897d170d42665bb8bcb21322f6a905ceab202e25fc82086e3179642665c78b4126122a5a820cb9317522d8470c8b44a067026c04c87c49f1f085c01b4f25894e1ff49304e1f96a20b8c5a64c71925238f250ac92d042e38f493540cf819e024a4bfd03316ed24fe2308a5a8f0b0f7c2074121975e0b8c5c040438242010a362d2ef17a9189e3138be8894f21ac3f986c5094e1e2c388829d04161c3c218886b10021ffc3fe880319321fd419f822500460d7c1b383f9165220b42ff85791af616f49c68f111d561e1449f925319762dec3748b78927f2e745e28b87221a370a3c2cb39168a2d0c37492528d8b129c3c58711053a21ac746882d07f21fd2253c78b10d61f846c287f3094e1b2c634882c89a30b3c16087d885fb16f423f82fd0a624d821f1c1ed10f6104a19dc0991c3d09161ed8335048a4e0c42490ad0f762c1412781e504061044885893f0f9e18e436d424587b6351416e921f21c6091420586810d921b140cd86c1229231c4662935b213109e63c5939084ef0b741ee8410822f1e149d08785169a0d4459783451e320cfc9058b59022e2d4409c83db20822d6c792855b0caa18144bf868b147628d412189651eaa24cc2f94117a4162d643c28b5b169a0d445978f19067e0f3c7e08b570caa156c08b880316ca181413b89ab1f1e3d5213bccf9131e20842f9838902ae0e1a08bcf19079e0cfc5a68351165e045c13b91951d160cd4046921504924a6450a4277867e3c645a68351165e0f3c08b8fc116ae482c5ac8b5f04ee0f8c13c820706750f8e78c83cf24161e145a68351165e0cfc2688a1484ef0b1c13b833b86760f8c5b080ff16ce1e7400e44d196be2d647e08b57049e0cec1f180ff02362d9c349873d011a2d4c2a28475003a1e6c3ce853309a22d8208bc117066d482e3c288070272203c5a850a78fb610043eb4fc596c21dbc5ae4785969a0d441a28f19067e1fb443d8b2f03da438c3c28fc50b8e3ac416f8413082201941ec808d0a8e148c36e4fc5965e07b43c28dbf16ca17fc8718b55214e02342a38fc501fe047c5ab93a500ea01c416f864f08261044403838900ca0ee45b3920b0a7d4e966df8b6522822d649d2840d0712068c69f83b71476090c7e9880916cd4e961dc83db16222d9a7e2cb2f03da438c853808d0a8e1e142ff8b4d16ca3f14206841307720f6c1e782df16ce2d448a0868b16b228d46568f7f10762d5c32991c29f8b2d9459781ed21c6429c04685470f0a17fc1c480651f8a0ee41ed83ed16ce4444905c79b1c993f160d18b2f03da3f1420850a79d162cba7e2c29f24151e160f690e3169a1e147e2808d07b2046c2068411053e429c2e88a9b0296067c905d0a3076d429e0f68fcd214d3f165b281ed14da2bcc2a3939b0dbe1b6c5a985bb0b8e194c33c868516ae3ec45aa8b5916ce182c7e289b9147629242f985f1104220747bf89e309c606cc1e44fc59342090c2b78493265d1e160f690e31d1602342a386df0db616ec2e386850a623ec45b3878524161e446d247858ca60ee41e793a310762d443c5878514920b8c5ae8fc516c14e8e41683ed0a45438e16e90e29b7f20a46df8e8ca7432d6c429885116ca4e7e3fe8b66a73b07b44388363075a104c7a982df185a3a349c8539b83da174436f40af815e2ce29ccc63b1bb14e5e11a825ea72b0e149c085f6a72726345005391875a376296dd2db09553cce5b88f330cbe201c5c04e1982120d1c7028e19110d4e3e2dc9386944f008c513538d8e221c3c3f98f99094a129c399829d24820892553c63f1d1a088c8948715061e0d8c5534a0b81e20d64188478194161e02075c0eb012543c625190f0a7071a149c1538b845a35ca9c4c66910794e1e43087f2a70b4c441874dab8cbe03fc6d553838d0e02329c0c98d129d354624490b11aa14dfe296937d839a023296fd2df12d110ae2e28c7a857f1f5c3ec854708560afc3b54d739c821ccc7c0911b1ae54906011801f24821c423d9c7b10f6602329bdc74118214de62e185b7205d3fc67f8881c886f220421b8c3893630ba44d88f0ea6ef2f9c4278bf2a113121c94a9088a6eb1a440465373909e196471d5371832e) (ReplayFast.packedGroup 6 0x21ec84a840d081607ac977c2df00ed4a9e9c18848916b219c3da88b50fad49ae07f90c0a3f315143eb51238f6a1c444338f858e5e134466641c59f0a071400f4f85819a0714010478583ca1e1276fcdc722924e0a58cc78f1ab92c2658483348e0306b40ed45d5868a0b84506456d8bfe3f32232c2df25ce1f8206cc7010ad9009e674802701b211942de91071dbe175459a8b9d19322dac6d389a7113a349458c8b82804f036423285bd220e3b7c2ea8b350b9e2e8c5ce8f8519322dac6d389a11476269c46f899d00b6037443b8b9f057a2eb49c68d250fea1db45c19123067e47e4354802688cb4f74232513790ee3ef2232c4650b722e7c43a8c9901b24f8c5ce4465966a2e6c15e8bad1f0a03645d185d9193211944278baf0f6a4c8c809d33d0e5d119689b8a3b01b22e7464c8b6b01ba0af45d691f90eda404c4d3889d25de32645b580d9173a34942328710a02703645ce8edf0aee404c218870f174944de06c8b9d19322dac06e8edf134224b42bb901308622e94692871308cb4f945c140d9857a3e149358bad260a2cd464c8b6b10ee349444c87f30fea33945c18b29173635cc5a885c5067e2e7c89b8049045a2e8c0358df901b224ec4c589d91c9e2e844038baf08ca213c32f8f78a4d72e9444c926a8257072c0954edfa7ce2e7421593e7173a2e8c15e8c99175a181430d86191742201c6928ce90b66119615e8bad1f0a17342e48465175237249f68cbc88cb2cd45cd8b5100922dac5c18343226e2ebc5d18b9f0cbe2ca44278f8514f22bfc55f93231ae608b476f92a500d6118423288c101a64a9c69c53ed88c208b476f53eb840608929f3c56727ce1a7c15e9184a7cf32649f340678ae6019c09f53e797464f9c6598b9ea7d304940939296a7cf3e7c63d85d310f24f8e6538b6b166a03742c48b83165204245b5834317363e145a89323232701249c5806a9f0b464c01a8d252326422c5c193e1173a2cd407e8ba1057a2eb430591931f0a2e7c54b93e2a3272e6c8c98ba6a7cb082c88b53e399322daa9f0cba716a221dc3a0890517354f7e6738d3496332c6488b53dd86ce325a504ca0917594f6e0f6835d08214c0e6568eda941329e42aa86010ae220840c5856f103a13b457f8293115e28244538d2b157e17cc05b8c3502be06a435989d52606411a761c4431d8614ea99fc5550be617c499f815f010e130a7c2d3db17463e142e78b9f1cc619a45d753db8cb219545d78b9f10be339a9ecc61f01b636629ebc249008547be3f78a2519f218748f78dc483b306b40ec53d58cca06b435950978cca425a05cccb5017232e29e9c2e701ae0c12893c1b50376449a9e8c5b11ce14f3e0f286da9c170ba44428881116e0eec7054ea588fe16dc9b140e99d4a18ec079906107e242e495680e8a79b010c9e5c163019d4f262e3858120c203a29e3c4910add4c6698c8570986b00ac61a4d9f8b12367a9a0c023264105d63f5805081df1ba49a0409381de024a0b4c1690125058e0b1809282df05bc0494125824a024a072c0e5012503a6074809281cf039c04940cb8196024a059c0b3012500860108174803f007c0ba4129803e04a2095c01f025504b600f812c8263007c09843e787ce023a9e2cb39167a34fc5a453c396b2182c5aa53c196e22f5c59d80dd26d94efe5f88bfd0caa2f8a8d2d1a517a545f60688cb89f6b3ed45e651778c1608da6cfd17d22ee16546cf8109166d082611082088daf1b5c3f886daa1d743ac5e653bd983a2eb45cb8be316ca38645a453bba1922ffa9dcc6151b4d05ae0b58092a76f1fec075831091bb154c46e87eea76b154c24e4dc58aa637143f747bf811a1efc05653b38a061034205819d054201da475c4231bce1acc357818903b2142c475897508e14b2e51192cb195a278a9d8c2931ecd4ebe0c3818f0d6544d607a9134a6e718149b953ad8c322072128c20304a130ee0ad8c3a986b17cc2f8817f083230d29d4ca471075010632f884f133a32d44d08cad093a27547008e9713c60102720cc5d1c824a549d453aba1960f64399935927530ccc45153a7839e31729d2d2150e6139ce5c68e7317114e862a284ae85fb0bf46a54a938826102c0e08a92a6c342645fa5355890a1cb2996c389070d4c2643b8628a58f2ffc5ea8bf316964b1c5cc52ef96a21d1c5d24ad5877e2b52931d26317f14b1e1708036a4c72f3c5a28bed12fa2dea7dacb4317d62fdc7da8b78a10312f4840525f85c625a216cc2d9165d2ac619b83351562007c12752378d9e36fa905c63f18d1445616e9114a2a34d545e3504197d615545e6501797d215545e54ffb96b215545aa4f8f9672155459e4f2780ea01c432483ae88bb16942d4845d039a3c9c2c14f4d8ab63ca65da8b590e822faa75fcb890ab62e2a735d15117a928e670b899a90d71ff460444a790062e9215ec8010ffa21ac3f982bd0b66171478885cd0fea200c253835f147239ac5ae8ba517b62e3c5a08ebf17d13c965a68b7316e22da45b58b311d7f156c70c4e6b894e200c3ff886b0fe60af42d985cd10021ff42e28f110fea0d7c51c8e6b0fc6405c37190409cd721ac3f982bd0b66173440087fd0b8a1fd41af88030b921fac9928e6b24d539be4d58e4e9cd7497c7888f4d1b86156c9968e6a94731ffc40187fd1fde30245f28c17175e2d2c5cc855b258d)) (q (ReplayFast.packedGroup 6 0x35c436a401d853e11e423e846101fe4b6c9f98813209e1db49f28e5d25563a6463f854f10f607940e687d70db61f84856879b05be2b048a0884d003a4caa74cc0ff27e6204c9c692f9215a2b04866884f1d3139769f2887706be4fdc9eb8334853f03fc96d93f31026413c3b68dfb263a046c0df81cb039a010c027872d0e661e6c3da833115820a7c9c690cd109e397400e87ef2656501c955429fa692153c02389cf10f6112420692190fc24c8c14f908712e14b6e23f8dfb25b6049c9ff52db90261db49fd847f187e013c99e904f06e616b42d493e70ca616dc2de938d2556214c30a901f144a28b465a89d919ba1abc7e3853501ba4b6a9fdc47f012a4854398808f23f215141fb87daa39b219c8e653378d1a1a24046531390260b049fd50a98fb23bec3e242c190ee204c8278fc505e61a7ca0a933d266e201c160932b21524fcc6729312a82b204c80b941386ce29baa08cce527e5503e600876f18154cde40982f30d3e405a989c9dd27cd42a69c686051f8e0e3c17190a9177200d444c933d00de4f9a854c2e321521dbc5148c0b262624a2854c55b1806300434b8a1713550b0642f938d1026201c9958fc70eda1ed43eb87d90e5a1cbc16084610a4208b404690a927e619547658d251d0542a685493eea02f4e349228ac09c47463c6dece23132d353e409880915823a0c9f98109209e32647e3809b1a9e008c99b8489045a1cb46fc879b1272292450d4d4f8132213c4098e8302120934407872f26561e6c00e4cf599ea4f7499e4cf592ae4e349f388131d0633d45dc8c99251a353c8798fc718061ddc5488ad701ba0d0c6d3899d134e32d4656889d13aa0c0c40b838f004e20244078ac11f5a4caa6a7d38d1026405c4039407109e2b0267ac95721e64f9c64c8fc7271a21dc409803519ce4cf49f98f39152d255e4ab88131c2e4fb499e8cf527ce03f499590171a9e3f1c06e8dbd251a5036491899d197136f61af80151a69353e67a80fd202e204c99593e727da4cf46008e1710ee300c3bb8b1715222b5c688cd4f06ca4fcc00a8bb908d236f46888e829b7b182c0848dbd25be26ac1758cb51be133d69f6804f1f8a300443b876d19ca1d045dc854f269233d429787d6a817012498c53ed8fd64fb2a04c7510be14fb640993ed2555501e4038c9927e3203c9f4c139004d49fe4eb8d2d19fb413c3f741b7962e300c3ba8a910eee204c9fc87ef1a5a4e3470088a7145a2764511805b195a1db428581b727d22b0429a886719f93ce632f8f39100e2b02285cc030eea1ddc58b8a911026380403188a713324fa429d850b0a7a0fac93f53e9962e2b5c60188130d5e1adc30281d52656201c5608a331435458e16f8eb09f3b204c4ab92ab0a9e500261bc321071e0b8c9a38c37060531fe43d92151f3a4fda4e6c80f2655255e4ab887b247a10ac99e89cd1f322ee24e6d3e719323f1c06e93f31026413c7e280491116009c404880f15824cac313860b26de08dc07f8e8306be354a445cfc51026413c9f9855318061dd43bb8b1715222b5c4ee838f05c64cac382806f100e24a449688150c3e2b0461c849d1d9e222a4abc87b10261db49fe8c7f090e4fdc4ab85a1139a1fcc95549cd8eda21ec63f848727ee07949fe847f1772255c2d086dd0a9a204c9f48e830db2047499e93ef158221349f8834b1d621fbc16f8a230fb24d34656879b22c5255e40993ef1582079423f8bb9090a162434f85a712ae16ec2d792ab267a273486581d11d3e50160b7940382e220429f7c3df215927364098e8306964f9c0d38c030eee2c5c5488ad7109a1fbc5128a231a5a32d49f78cad185e203c5d2916305d20efc4458ab90a363b741c989cc98ff204c3b693fd18fe4aac2d684730b4a2ee42dd85af27e2049c6fd93ffa42a4d5409253fd90f619fc34193f6a7e34cf43b693f110f6073433f93f6a7e31db443d93f10f6e3e729f8c8131d061db49f893f7a42a023416e87d8a7e303fc1a58813039642b4560884d0fde289451193ef185e203c4438ba4a7d3121424393e8a7df4f9c65a8c030eee2c5c5488ad710264cac80b860b1be24c061759300823312142438118892f204c82781b7909a43349c687ef144628b46968cad13b238047bc84971d6606da9c6d3f717e9125e866884d0fde13bc5118cad106e186c0db87a30e86300a0dbc84d0fde288c65689e3107628b44ec805b257206b40db86b7092e166295cd0f518061dec90850f58eee1dbc8f450cd8b12197c87a504f867e4e348278fc527de4fc495583491d064ff47459215219a33748ca8335011a4a66124929923b543369fe938d209e3f149f892ab06923a0c9f78e8b242a1db486692b923f24ffa87ad3f721e94ae68278fc527e24aac1a48e8327de4ff4866938d1d1648543b683f7257250067e293ff8e922ee29fed3f127f741dc95553f9a57a214c9fbc76f17f14fd62e88fcc95f319cc57c53f397be1dbc5ed53f199324fbe8278fc5067e3f1c1a78c9725554fb601a8d34a7cf2f3c3b78bca97732ef43b78bb8a09f4e346038b6527ce2dfc1a792ab006a413a9f3cc9920de4aaa9f2c3d707b202329f1d0cd20394e369c68e8327c64cf47e283531a4a4aaa7e3cfc716ed4f8e9c68e8316ca2d241a992ab069a2dfc43b8d10a71b4e345b2834716914e367e28347267b2d143b78b40a647) (ReplayFast.packedGroup 6 0x156c32a8dc313992bf64098407109e2b0400e82c1139b20249f048b5880e212c7c94407803a4fb420347098e72302a203d33d102600744258407271a213c5608ceb1f8e4c4c24bc809004d101e9f38813003a03f499585551096385c4bd89570ede1dec56f8b1f1816101c6888fc6880f00744ab93e7102603f49958555102e385c14f8e8306be00540db429f85c23354412401d90260074741829f2556101c3da8ac1092e205440b884f271a10ac64c923d27ce3f1c99e82e1068601bc45a449790260a7c95584970e124cf491e94068e13204c00e8e83053e4aac64c8fc705c21c24524892d209e3f144e693e719ea085c71349cd90260a7c955842b271a007420387b5242a326443b8899202e33946a780268e13125c409801d1d06101c3da8ac10f360a7c9558c2b0a33203c01344979026007474184070f6a2b0490a81a70f360a7c9558d4d2656326443b8fc7092e4cf428c8a3b149220dc41c8abd0cda0f149f992b919ca21fc9f3451990260a7c9558877003a3a0c1218519085633949c68e4f27e5146649689a110260a7c9558c991f8e0074741834305c24f9c67a80dd0c16155471387090ae9125e409801d1d060a7c955932b19323f1c1708877080e1ed4560879b247a3e4c31493e7260e33d49f992f10dfa291c55e440790260a7c95588771026101c14f92ab0eda1f5c29a8519004e2bf424b8813053e220c955449790262b0414f92ab092e4cf49c68813139a204c14f92ab003a3a0c70889d71342090c4be8e4f28224f9a57ec813053e4aac28c8027003a3a0c2158c9927ce203c7e3932b05c2155457e933d0686037465c899d134e248c44e8e270dfe255a57ec813053e48f4955451990260a7c955801d1d06101c56083bf0a324e3457e923d26792bf6409829f255632647e3838f08564f9c00e8e83112e22d665993f2880f204c14f92ab080e4e3440480270a33204c14f92ab0582125e64c8fc6880f204c14f92ab10be201c995801d085632649c7880927ce3f1c59493f3004e182c1c7923d0fea4cf419f806e853f101c9c68813053e1ed4560884d0f3600747418cfd109a204c5118497195a4cac6158ec0880f204c00e8e83080e0a7c3da8ac10a32213467e451983ca21ec426879b034e35343b68813144a288c65a8cf9195a30ac41b8c631d32194c1e285190db61f842ff82df10423ac48a093e7265632e4336818b257114660f2887b0f9e15349a6429f8eda0a7c9c6887b0fae153c7ce87431771142e34393ee853f101c3b6881310a60a7c560880710ce4fbc99587d70ca618148278f36853f204c285932b10a61a7c61e87ef144632b4407829e8a17214c409801d1d0633f424bc6590c0a214c5118a2d1a5a32b44ec8e011d66142a203c01d0eda204c90a8c7f116a2b046b88e9915fa023477893f30a32125c7e38bb90a8a47e474e87db080e33346984ef195fa31940464afda42a1db463f938d102622d45608afd26564fe416e87db0a6a49fc70848b590ce22d49fb4d7190260074741876d18fe4e3457e932b27f219645418c3d9026413a57ecafd28010a7e409801d1d063a6417483bf27f24e3438c87ef144a288c67c8c2f1eae0a7a57ec01d0eda31fc403880f1d322bf49f992151a952bf64098ac127f23a0c866904f150514664098e83068a2b049fc938d1a9a43343958c3d0fde28945118a2d1a5a33e46568c2f00b64c0c4ec8e0113c627947a192b9115214646018f050ef62bf2285cd4d1db6142a14fc84d1a5220ec6a686652572014c69d8d71053d3b064078e99975235c63b78ba4853f2b7c6c7401d902600747e28d25053d35363bc877518051cd6305805c86670ccc39a4cef8cfe222e341808c8a17278c95c429f8e924aaa0dbc76f24cd00765dc801d008f1edc682401d9772007440981b708f21cb494487b5008e326414f9017004e0f84677429fa692142c0274047902611e439687b515821e6c94492db27e6413c9558047267a1cac14f938c8e572134778429f902611e439687b51582213496d93f3209e153c2e884a926ce10c49f38dc50bfe4562023c81308f21cb43da8ac12556213496d93f30f36007482781330fde013c5128a23196a32b450d8c63271a0ee44e7804708624f9c6868cdd1f8d06de5dc829f036e48546a6808c836f1cac027933d25b6204c7e28d711f8e3a6476092ab036e011c9f3874511162e920dbd2db1026413c7e293f91b5e289419081b70ede28a45d441b7a71a4fcc4098f39036d3b069a4802705824e3274cc01d25b64fcc409904f07c20cdc40788090e5a4cac560879b1cba0d7c9554e5d909a1fbc6588abc9ae30d5c00e91e0853f2ee414f872b86ba00749f283368a1721d4760429f88c22ee496d93f31026413c7e2933d053e4e3439592ab27f21fbc5118a2d1a5a32b402d89d907d64cac4038ac1219a1d14285472ba5b64fcc9c68c991f8e2264160802710264f9c407855327724cac4ce805b265e2024560429f809e1db4409854f053e1cac9558e810b9e21d4215808d0962070c872845e8e57194c2a78461003a4b6c9f98813209e1db439587d7109621943f78ac1144632b402d883b0b220ee42ad833d2656092c33e808c853f153c02788130eda0a7c955872b192b21ec3eb472b803a204c827879b0f6a1cac560833d109a0ee464a429f8a9e173c43a842b0962)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x46dc8668d2517320b849308bd5169603745b38347277630745ff9145101e2fcc963897d0416268451d8d97103945168a28026a36f32645c05145871e1aaa872c5b319d143362158c7b1f3e2f0c5b3937b16ce3e7c5e185d3169601242dc902f17ca2f5464c8b8124c203741a68d731f9210c403381091a4a2e62827c76d104540960f2934ca02f2f244ee8b3e92db25b42214d7f9afe108a80ac5c91ce13f1e2aa8a169f8b267402d8fd29f7711847694fa3a04a3f4a79cc5c519253cde1c7882491c74f948ca808c806716e42d985e7101616e42d985bd1e6e34942f380330e5e319464c880f004e204c9dd91d10272212c427862516b633343a388e321e53cde2d985b90bce00cc90a81a7233232642de85c1101e009c79c90f31a4a3cdc8d586151f3b4d845ad4f398bce00cc3dc93371af248540d38c99101e009c633820b1a4a3cde2f385e310264eec8d78b29077e04e4427925d24e2443c59f8b13151a2d6c30f861d24a238f44948c2f19420c9c1bf837d02020584132905299230e54648877c83fb0c4c11181fd06211916071800d24f10ece74883b31d22088c18a8e91044619141f8857d0e291e5630291be80d301d43ca80689e170fc44164c21984233fc8a94a15942a3992778c61111553b863de93829dab0b448a24cc18ab64212560cb6d0e822d320c2c185270d2ad60f2808c90c3208c2f48760830b326443083db156a0614404802710c20ee441785b90b8a40bc2e987b514de1cbc19f822d15822ccc5a091b713612b0655a85cf264e218455a88091652201401383b9105e16e42e2902f0b9e174c40387eb1e562b041a3834316992b06998810924ce312c8428937127625fc37186ef196a0c840148bcb162e2b5c5ae8da91b6a445c76a860914b92ad60c288610b7217142e783dd1ca910f6370843d1982497a0c2c5b9030a173c4cfcbb317ba1d045ab418590c20f6c4048861077216e42e285cf0ba6061449b89ab158220bc8178ab516a62cbc4cf8b5e956b009c1748ab519323a02560cb8517221d045a741858b722024013882f0b8a40bc2e785d3030a2e1c5c28b3317222b044028b929583201c5c58abb14ea2bec5608cfd8ffa2e5a0c2c5b91012009c43083b9105e171481785cf0ba60ba467e8bbb179a2d0c4cd880518164d1c3788b5f0212201c5f58a9515b60ba434f8049068e312c49d8d371316050409f82af030a0354760c8811f4533f6404802710c20ee441785b90b8a40bc2e785d3100a0ba44cd86e919fa2d144d98109127a0c9c1a38b609d3303745a1486190122182741cb7917d62f344ee8b429d034944598834716d1397e5a68b5916aa277459742479ae6395404e8099048e4a8c94484291f9539567dd8d729c2b2ed45b68bb113ba2cda6f8cc7d254d35c65f68bcf168a2dec5b0834d13b933f65de8b45133e2e4a5dcc60b1be12b063058cb519f2285c1778df107221ddc4114861804e20142e985c510c2201c15e8ac1182a2fb45e78b450fea0cfc4ee8c9916f52b065608bb90b8a174c013880717d633f45bc886119d533f65a18bcd057a303c4ee834d16bd2ee643087b5254e21243618d6e96032cf406e8bc695832b0443085b90b8a174c2e78b0110c2329a580c6e9105e40bc5808bb912d2262c5a78b2f133e2d4a5dcc02705d22d3a580c2bd16021fd258fc74117092c063748719105e40bc403833f06ca2ca4491896912421fa44ce898b13e624f46cf921b0ca621243cd858f172e2da480a8eff1715163e11c858f0e512b062dc85c50ba621844038bd7178a2cec56087f5067e202401389dd19322dc2560c5b9057a2f8a551c84f1476292476d88a8939b18142ad936b0eb62c924bdcd2512af2e3c43b8905264922d69a187c48cd7156c33581070b291c2630580b882a3039c8ed8150880f1a0c58042c18a5e1f1202cc3591379007602c801d1a69016640988b52556226402c41b78b66395202cc813116a4aac64c93e7102622d4955801d01fa4cac2aa860b080e385c7e3805915822024013868b05c62a8a02ccfc7105e01649c68cfd102622d4955801d01fa4cac9f381b710ee101c70b897b0eda0b043cd879d0fae2b7c58f85350c1638444eb89d5134225f405c42c18aaa182c41b8e3f149226844b382f91971016602c8813116a4aac4ab876f003a00d43848bb880b33f1440988b52556255c00e88770eda013c3a38bb90a9e3a042e780590fae3c2c3e241b7902622d4955801d0ca60b0456089cd01fa4cac32c938d12ae01640db49cd902622d49558cfd139a4e344ab873b1f89273640988b525560b0456088770cbe5042160c813116a4aac403932b1012009c6b889cd271a195416093f31f8e16cc72f49cd902622d44e692aa9ae3204c45a92ab0ca633f46b8938d12ae016439c8bb89ae3204c403932b116a4aac43b801d0caa4f7c9f941ab8caa18145128a23145a33e402d89d910420a4c0d543718d1e4dd20d5c98f0ab616549d786b323fe266c2f981ab017e229c1b88e149a9f3ac48104d4d86ae4c8a688c6111dc133f600e940e99eb3ac47dc4cd58b5e03e42d24c3d811a2bf62a391cc880f204c20392ab116b007483b4407803a101c4ab876f116a3f124e6cfc5003a255c3b788b58e76302a203cd25116a4cf49c684071026213c56088072656007470b8e8315fa3f1c72f85b327e6) (ReplayFast.packedGroup 6 0xa345ac906b268e20145f64dcda52a4e9a48fc015122a05b40c28d251026373498386050b6617242e68ad3151a2e345ec8b3f176e41742ad82e313360c841a18c7503ee082c1c7828d021224542e485b30dea109c4a487190e2611447c0822d1bf224ec4c581af0cd60bfc705891e9b9b0c841c7801502da33e46c4c8230eda29bc19f86f2922b0c8467c87f30ff2212c19f8d890289005648a842b002936d61798e81169e0d0c5974915a4da21dc5468ad3002a2524190838f1a4a24149828ce5171a2edc59f8bd91d420efc084834323b2327463a8db5051a07d449d8d3713163f4c17f8b5b110a0124472927d02811a2e6928b8a828f02140b04015864233e41c78147002a245430a884f0d15245643b8d250fea2e341b3928e802b051c00a882f19f20e3c4099271122a1bd44058e50922b33e41c781450eda0c845e587110416355c71e4147802a03f41798879028e24545e58f9f194e32cc1234915828e0c8491e8b391d8a0d345aa4147802a03f4190924d071e0b8c19f836706be31d41818ec5041603745a087131f3e3fd200ac82f19f20e3c4098015260e3734411868b109e49c45698a8d0aaa1bfc0a34015922a0c841c782e310f2374c91e924d067e0d7c63a820b1d8a00543898f991feb4cd46334ec5871e0b8c1818c7505e628a47fa91aa802b00545e54dd3864248f45e3838f05c6374a48ac82f064233e41c782e3122a2f1c6e6923d1ba72cf43828b589b9b204c9838dcc922b245419082e31ba62f2c5e68d25170e2b545e4923d19662ce47558343142e31d45e7820b0d4d374e67c838f1a7e213c0a3c38f0aaa182c1718dd317ea00561908cb5028e2e3c1af801516ba2a6c3828b410ba645f44694147904a2d041b3803515362d740a383411d89374e67c838f10461db465a8d919ba61c3a48accf9071e204c9a18a95179a2b6c5f590eb2082208c37fc76f0ef21dec213894906420e3c1718f6d0a3a1b9437f8f7304de364448a534385c61b844cd873b1ff537369bb868a8dfb0cfc76244278dfa2c1c2138b23014602941908cf9071e21dc9a18c751a4a33949828afb16162bbc9a481091b9a463a9a4c20b1656366c0c28b130c0a2bcc41182170eda1c4458b5343a6862cac9a4926d16254d2643b82d715f63e4c1a18aeea687396c9a48aee884f0c8402b805300f601f402a8079084e47a490b8af2923321344028b2a884f24642138cf91b36213458dc1450eda4d82213ccf9071e32945898b1b0ab62c2c37e8b070b5e0c8467c838f05c64d0c9b380d11382160c2ff8eb108ae1a2c16f884d165633643408afd243e169421393ef1a154d9e48c8302a68716bc3b6878f198a051475881eb109a1f443408b2a96371bf4583807d00f601e402b805300aa0c8467c838f05c6266c9a181451046212c42688530bfe2cac589891918ea0c0c10580d1267a27043888783198a48440f586e916361ed439687130852122485892950db54d8619086f2a6871db419089190de71bcc63a4919869e2bca37eccf9071e0b8c48c88230d164d84591884d1b36155437e8b1726c22c8c67c8919071e208c3b6870f08624d0a9b0ccf912321a2c65a9367161e15549b08b132772213c577941316554d861909360a6cf33e448c868b0642178c6cd884f26c22c4a48cc3210c2a2c4c48c8b2326c34d8406e923d15dd4d861c782e306060cfc9a48aef0ba61fe29a4c34d15e5246648c8af2a0731bfc81c491999f2182c6cd884d028a1fac03d807900a62524190838f05c60d3c028830323b2359406b856902c2266c473891903fd4d0e67c8cb50d1615bc42685551b354cf622b85c30b053d461a6838f05c631d41058705051a28a46da906b158e2b5c3a48f51158540a64038ace8837106c814532f89da13ac411532b85ba21ec0f683e3082201948674f7d97aa30743058b2b154a2bac88280b888e301d4038864e884b10742f8842309be109428884431efa11c2993c44d0e1d39ee6c98e7b1f814c766e68df8a6331d246ae8bc2a6271cfc5b352db82da2d9c1a78c1aa58f2e641a48b66a1b30be486c52b984620ca293fce5306e60734094527999f221fa81fc82d207e03dc1f8526785de248a90dc8911156239c4428419140d46de8ca914e833f0a8c0cf80768c4f189c5a08b8f1bc62f6a649c5cf1925225644a8e2ea19b2fb43058bce9ad71524356c4550961075e09193ca82db46dc15e8c1d02da43345b38ce91a4a00d484585c9173249445a58be517aa4eec17080dd152e3c74788838f0a3105b68db90cd03ae44dc5b38d6b057a30745b393dd16960d341798bc3009243345ff81d717ca499c3b68cc510ee34943f98b9924361d0408489371276304467c8d37131635cc0a0813f1c9e3f240e980d117e615e40b68027228649743568822a4cf2d9c1798bc3219a075c3a08c110f5635cc3888203044a0a7443b9274a4372d9c9ee8b4b069a0bcc0eb8be517862e643a0810905c230449c58328a37f202c7885053843e01da7c3c0f503f9075e98482bd21ca2f545b38bc3169601248668c1d277634945cc91b701ba49848df81d7004e3cdc1c78931125a32fc51d857715ba208a0ebcbd5169603745cc834727762ffc5958aa506d6203c5f986c5258e25f498c820b042626744d381d70d521a9c4b288df098a17c460b813f1f0e12e482951bfa1ca)) (q (ReplayFast.packedGroup 6 0x47646b2814703fd1bf667c838f104218440a284ef084e2524171891f0df91c7e81e91d88dfb3b144cd44fd884e33e41c781451042184427e92e28d9324044cd45e999f205142b38777071e375441085ff09de1a7c213832105c61c7c63a83030572271406892e31fa2160448185c709fa00245578f51043513f6277842712920e3c1718219123e266a1f3c27727050866378877712f502460488cf9071e0f9c3b688230bfe086443285e927061ef427e45e999f20e3c1f3876d104617fc10c8865243e1bf40efd21f0bd102460ef8cf9071e0f9c3b688230bfe0864417902f0d02487c04885e98f762ad41b04091900e204c67c838f07ce1db4411809121d6086441781df205e1a042ff886512920c8474983b907b600646b285470bd61b6c5c58bc703da20947c74091843220bc0ef902f0d02201c1f3921f100a1ed428590ad01220f6c3d741df99f20e3c1f3876d104617fc10c880710260b8c0ef899b0d921a0474985e9100a0f6c51c921f07be43ac04887af9c62217427b84d68d930b8c1f3899b043233e41c7876d1046077c2ff8865100e204c17986c9147243ac2858805219a1b8c3d7872f0e5a331461d868527064a5c16e824b1f963aa499a8d5098772194424920f0a8e317251cc6e90dc243343c187af9796182c5f446c985c60f9c10c8cf9071e1db441181df0bfe2194364921f0dfb21241ef86fc8d9321949c184fd89fa0b743ef44fda7060f7427e87d50d861b2443292e700ee2a7c2c046fd811a151c36d83f50fbd1bce60691ab1826266c3c186e1180917a643286811d2616bc66c9021262e16942bf81cb0a8e317468541df8bfe21943d787b50f761ef43e49383011a1b6c0ef8cc514710f9e10c8807122a0b8c1798c3b07ce1ed42f48c0d2356285c4038bef0f761ef404693830f6a21942aa8bd119b216bc0df811d0dba153c66a45e987ce30ec3a686fd0bd21bca487c5af080d17a610c87bd27061eec0468b1503ca243c2f44b158b762c522f4c2190f7a4e0c3dd87b50f36201c4fd832119f20e3c1798cd51f1e0d449a28c75160203741058711003a34cc2f488228dfb0f9c3da8c3b0e9a0c841c782e305e628e481c87108de70f9c3da8c3b100e3ecc10c8807105e0c8467c838f05c61bf475f83451ab61bca37ec82f205e08643de938310ca201c37e91b51a9e2c6486346fd8e9a156c83346f3a05e1d341a2830301a21bcc9bc86fd0ab646d639e8bb4a0cf08643de882f205e4e0c432832119f20e3c8a78b3b06a24d1463a80d104161bcc37ed3790e7a2eca379c5810bfe1c4400e882287cf30ec10c8865100e20bc48a8321071e0b8c37983e707b621249538e932356419c50b86fd205d419e4328807071e0b8c179914905ba1af43618b5f27b60d3c18190671d0546ae9268bee984b2b8c54e8c2487cf1bcc10c88650fae1cbc6f8854707cd1bce10c86f31d261a0443287d7243e0f7c2a391b4a0d727ec4a48ae3153a2fbc5ca8c0d1fa2056c0ae8f731c161dd407746f398761d3448a832105c641ac50b91ab14721bcc60651ab843221948aa506b8432219483591558fae1f64397872d0a8e153c949848900460932863c91506422fbc5ac921717d141ae417902f0432201c190838f05c61bf47d9cbdd0ab62faa37ec86515fa4e0c8a486bd0d861b242c086fd04ed2bf6432884900322bf42a382df07ea3ac436d46f397220d143794c3b922a0c8461d88051826300c90b8b609ca3142c63f4c3b922a0c841c78711041638f440282f3189a304a58dc7bb0fad086658d8321122a30ec5fd82191ca22fd258dcc3b16b60c8448a8bfb069e31d41068fb304322fd45468ad3100e2c6c7fa8813084e263c4a48cf9071e0b8c3b68783198a208c562817b0c1e3f444558f73123e0dfc8aa8a1713360ee4916875f215a194c2fc50398416313471e4c3b922a2c6c42991ab2072431c19f8cf9071e24544038b1b1fea181441188531026212c179836b0eea1ddc61d922520d61044205819b05460eda835c33f05e60b7c5b182250682080c8fd4c3b922a201c58d8ff510960b8c28387bb18760ee4424868f0a5a2f84396906a9877245454e8ae3084e25248ec8d6504d2056461d524d97c241ae8358c0ca3572014609514f86ba0f6c90f88490f76453a863c32118ea082c81cc38f19f224544038b1b1fea1814411876d0432214c3888c049feb2fbc4298be69ca31bcc6e9c2f318992c6e403891519f20e3c4108f0d0432299c1798b1b189b0d3c08b4b1b99f22c6a4bdc9491fa21d5c4bd491f8bd63fac0fa91548433201c37a8cf9122a08645f78be710a63fd210cc6f519f20e3c10c86051ca1086648a891f06420e3c5fd8c4d04321fb471e4c4d99f20e3c62688230c1e18445468ad3100e109c4fd82e31156201456286e3133617a47f5826b0ecd313637a8dd292f73dcc1c1491f8dea40e248ac97b19f2247c48a838f1ca125ee48a8d89123e06145338015064225ec72d83191b6a31d45148c4d0c0a2d62835c55b142d410648f8915207333e47facdd302893b1614890c72071005600a816d1b12245467c838f102606149838e519046374e402801c922b24546c4c807123f00540b64915802a0c8467c838f02da362448f8a891a4a2e2c567838f002a24540b6818517ce109c190881305c64c1c30d86190b6617345108b3d0686) (ReplayFast.packedGroup 6 0x46c16f8c270295060e0f688130ba224047e693e5118a103416f8970818b387454d91e51202222a028c91504362b8c14680bb005a109c4a48cf9071e0514410829109de060c02891d903ea031410b8f970eae02ec0168cf9028a0e3c41084ef0522109c4538091122a204c17182f309fa266c8ab8fab03fd031667c8145071e208427780bb052200b421388ab122a2b8c1718ec50dfa03144cd4051817600b467c8145071e20842778291084e0a3410d818311222514464891502660c8417183bf00a23b141aa8303133615a49064183922a2524190838f10260b8c179836b02f6186c0c182b917f60dfc19f887b03da0ee490e421b864233e41c782f3109a208410d861b0572063408b421b909a0c1c02f40c5817633e40a28291071e20842778427005a22bc48d88ab12062244473894905c6086c6ea826f018a058404281b30e3d0c1e42682f30d3e063408b851c851b2454409828d01220bcc8ab428d81762454213838f05c60c1c2f48b470bd61ec45a38cf90416085c60283210e0a2f441a6830301a24cf45df828d1dae1bfc26d8d97104617fc30789c117de41f42c2845125fe1a9c26a8711198a1d046068dfb02d6465c95147b1922a0e3c67c80bb0416085c602832105c61c145e8834d0606034499e8bbf00920a3476b820d005a109c4a48b951d421bfc3d88bef0c1e21766cb88228f632f44571869f1fe62f848c78109127634dc4c5814105fe06a476046ff97a2085c602821315c61a7c016820b19f2297437f8bef138a3fcc4118be1268e3e5a37fcfd10de71a9c60945eb922a2d8c2f4c69f064233e41c7884d104206342f482b90a3917a617981168a3b0b8c21380bb005a33e41c78821028a13bc762899b052222bc48d869f12920c841818569138a14742f58009158e17a4137418d817633e4426814505220e3c41084ef005a109c4a4832105c6485c0ba834f1aca0c0c15c8f97123e15a40c6451d817633e40a28291071e2084277802d084e1bf477843078a8e026c43d869f0176082c48a8cf9071e0dac28e884d028a20843b685ff1df61f5c16f87b10a6214ac297801d241e0c1c38b8077089e115464786f30bfa17ec06685ac8de702ec67c884d028a0a441c7882109de00b4213832110260b8c9e293c306a22bc46d781751dae40644e2451d922a0c841c782e3168e14747ca8bd08a3b245405d82e30a8e21ec1058b63042e301418386790a6219fc5f787d717c2156c94a86f2860f151c43d83071df61c5c16f84591d62483c03b40bb922a0c841c78e3d1ba602ec42e43078f1e3314758920e81771474048891505c60e3c1908e3d060e034405d8dd310264414425802b067e109c0f68b630c8a0d045ca8fd721c6046c04686ff11a72f845e885531336151c5718cf9196a051c16f8901177e211c4698c8f0bfe45044118bef0eda08643eb87b11825234e2a386790a62499446949018a8e47949cd85310bfe234e82787d68dff151c2e388d31b8e2a6c296845709511b26015861d0ad21b24455451d922a0e3c1908e3d1ba614745ca834116c51476171891501220e3c1908e3d060e034405d8dd310264414425833f16c60d345a381ed21c6191408d851d011919160a5814f0ba22a6a28ec91501220c84171838f060e034440980bb220a38f46e98c0516c60d345a38fd715c6212c015833f19f232d42a3814705be14742ff91411d62208c5f78bd11d561bfa28ec1ed27361b7c36d85c70cf22f449678eab24ca15ba0a3c1ed028e0f8a0c6c5eb1389051e2a38efb0fbe3bf4032836081770c84171838f060e00ac71e8427129233e40a2882109de06340a386f5017619144488f9711ce2324480835113361d5c1be8383036602dc28e81609203109c67c838f10420514277832105c60c1c01581470dea06343228f970176024448a8949183625045ca899b077e24024a0c915071e0c8471e894110bb21745a3494182660c640488915183633e41c78821028a13bc19082e3060e00ac0c684270c8a30e44a081470dea3e5c05d8e3d06aa247e67c8145122a2524171899b00a224063ab91d88c8b0c84171838f060e33e4410818d028a38f4048891512920a247988383036602dc322860b245605844728943123e306c1df8900923f0c841c78dd31c791916190838f1c7a0bcc6268644918b21ec9ed464586420b8c1c78307129233e40a28289070602dc7988821031a38f4048891518360efc32280e3118a2504480c05106a9191648a8321071e217471e40bb86420b8c1c7830719f220840c681451c7a245421389490ad202ec322877705123cc41c181b30bd6058447288c701c60d4475e8c128c8b02ec2b4818d09de00ac44888c91201051e19082e3071e0c1c67c8821031a00ac71e8915028e15a405d86451203038c1a8885d869a2d8a3d7c9f10e51191667c838f104205142778091084e252417188c3119234ac448856505123cc46048383078617ac0b0414786420b8c1c7830719f220840c6814509de00ac71e8915084e266c0a3835101a62b8c6028d0f23ed051e1718cf9028a00743a68321071e0c1c71e891505e6051c6268c048a3b34fc071414799f20e3c410818d028a13bc015842712920b8c2b2851d112222bc47388c912361914137860b028d07fe34f89c4828f33e443f838f104205144a482e30ad2035c4cd81610366))) (q (q (ReplayFast.packedGroup 6 0x2c1c1158b270f161c3c21890f1094a09bc57b834f064601dc14e87e10ffa212c4378b2b04322372191c47f161611f42308071044a4a5c10189cb16560c8c46e8dc50ca619a42ff8d7d161d0c8e0388851162607ac7468fcc84df1e2c387843113da088c1108f35100201dc07587fd161e0ae4595866911ba35fc42585ff105908ae23f8b0b0aa608a44f6847908c2082c05380a304562bdc111822100ee03ac15c851d1456288c684805b04be165c11680ff04dd0ae619f8f0684df11e439793cb242908ae23f8b0b0aa61184114820b014e028c1a7826f1456288c6848cad00b6097c2cb822d01fe1cbc4e5879b1656318c1dc8323067a2bea114c22b16461d141148b1684df0d3c28e9070845308ac591822915ee0d3c15c8b270e221c4c3b687491606115c583851d144a33e42138aff04de15a6429850d162509be137881c8a3b407c58987ef0a1b153c425884d165613f63da84f58a160fc66b780ac84df182c13742b984562c8c02a807d00ae01ec02980791c360ae2115c22b057a2c9a115c1ff04522bdc02a807d00ae01ec02980792422028c052822b06aa13d427e8b1307e221dc3148ce515de2c1c06e86150286290440e43f183fe2bdc02a807d00ae01ec0298079242208ac1aa84fd16260fc4583850d00aa015c03c807b00fa014c8f488990e8e2c0a286cb0b15ee13f458981ff00aa01f402b807b00a601e4908822b06aa0fc4583930515de13d405180a50e26115c6b9822d1a4a2bec084931c89fb015403e805700f6014c03c81ff242208ac18384f586aa0cfc1a68aef09ea48f458944f587e2391458343f18c2a1f348ff43559aae212c05180a501520c1c589884f1656366c3da88090c0a41a457f8afb0fea01441b388d7135627543588aef1c9e194c0a08b0b27de487c93543078146029491e842b15de2c1c06e814311ae32d42138cb915fe09be4078b0e845701f403d807900ae014c3b6871121e908a61148c99164508a602a807d00ae01ec0298079057208ac593822901a2028c052826f209a0cfc3f78a2d1a6e2b440a180f115dd09be425884d10a62cac58987b515a2142c3968713227203dc61d842921e235bc9c1422b8452034405180a504de08ac42583ad061e0d8c577814311ae32d43a28b1710022c3c1838b070aaa3fe2183c0f707663c2a115c26f0452015403e805700f6014c03c822b05731d148f4426f867e0eb4187422b81a2028c05287ef145a34dc0a18aef01e20fc4388422984de08ac1148aef06a607fc18a8389146e1db4388801c845708ac137cfdf164d08ae425884d10a62cac589850b242a44a48c48ecc84530d8c18942198cbe2c4a019cb13165645bc8ff865f00662c2a0ffc1ff04522c8a0ffc7ff03fe086405180a50e8a1d2458b8b030f0627b47a4870f0e224b9484a8077238a2c2c226822101d62bbc1888353141e0d5c5168afb1a6e04240a04229993207fa10ccb27109633ac48c8b2283ff07fc10c86a7162d086e40684ac84332bdc3ff8b27197a08b410c890d084e203457f4219842e029c051825f069e0d343a38b2315de00d458141ff943e07fc114822b040601d415287ad26d21cc20c1c7830306118a0ffca1f08c61c340c1c7ad10161dac27a8e591b9105865678abd1595051e28686b281770d8c1f14091998a1e3c8c0405186422454048805118362d9c96d9217181202ec0bd8ffd198a4c645ea40bb86420e3c171809100a24b6c18180d1122a306c5b39217181202ec1068fbf05e6204c8ab8aeb005a109c67c8cb5028e05844558feb133607fc411860b030507fe10c8f9682c3178c997860f10461db40b08bd50d8a15ba0b0d31916cd051e190838f05c6024402892db0606034448a8c1b16ce485c60482f31026455c05d820b19f2051c0b088230c3a060e5ea933d1fb505863ba86a7182d051e04880510642245460d8b67242e30241c780bb041633e442e80bb005a0c84048891500a2306c5b38fbf084e224447388af1236229c90b8c0905e6204c8ab869f071e0b8c96d8303041a2bac4a489c51f56035c4cd8a5d0d921bac60b826f18221e0c0b081a718fd031631e8ad080a3245410d8b631026024448a8051220a212c10d8ae3051a02ec0168427131e25241908cf9196a0e3c171821704260834062833f06ba0c0c5ca80d11d420efc0bf80b723b2051c5df81ff0b8e16ec5e88be10aa6211c44888af114e2974473891b186e106c81e8183010a182c0b041ff871e109c48a80bb04160a3410d805110260244882821706420b8c062833f060625241ae8b951d4205fc1df91d9016e301437980d1041a084c5718cf903fe208c2ff86c920f907fe57187750eae1bfc4f0899a830708341098ae3005a32d46e786fe828f30140f68ae30a9e47942e889011f9a4cf432985ff10461db43f082dd05be02348a0868317de3aac2f88d8d09c63e5a062c915012202ec146821b1026014488281ed1096109c4a4832119f232d41c782e3018a2e547508341060603440bf80b70c8a03fc443893b1316051c2a791e50ba224047e6932b26f9051e32280ff15c600b45df8a9b02aa171c2dd8bd117c2154c17f884714b903161c78cf9051a245410d80511096204c0489105017607b487180c5005a109c17182f306d6060c54d81ff0a8e051c46982df0b8e4d420ffc1ed21c64f9404688c5081a) (ReplayFast.packedGroup 6 0x26cc49e800880ff1624563800b15c63c5c4c58a2d00fe1fbc1b28ad31096001c56d83db0f6a37c21b2c00b15c6407c225407f87b60cfc0038adb00162b8c19b8335156609241a98aaf236e4a6c8ed403d90d20292005c03d15a6002c02d842701022b2a01ec42b096d002e01e8ac3007200ec46a800b1926173c215923d15662adc80d8ac7155e4944816400b933a00f45618ad30016201c6768863159e2adc4828ac712fa403c557400b8016109c5658ad315d6197c01f8365158e108c4d9893d00fe3474654833f13c901fe0198ac7133a109c56585530c2e2bac32f89d3146a01fc52c803f15ce1854535884f10564ee453d88210d6613949d84365807a22645614081807600fc2cc8f550cbe143201ec427159600ec01f82bd15ce00f4575880714de2b3c2ad84d50b2626ac1b28809156e245455f403d884e2b2c25b842b15a60af4573803b007e197c42785991bde26ac12189d71ef24c14557803319f20af457384271596020401e807f14b200fc64c8ab7122a3b2c01383c91042203c3028ace896f12dc9ee8aae8a1b40a457544b7896e326428e8ab6896f109c5658ac70016154c01c803b01ba04fc46a805b1d1d109e213835f1576326455b82e119d2109c19f803d007200ec2d985c10fe22b1c557806b01ba33ac55b4427801633cc2138acf101e2afc3fc85b915a612dc5578ac70fea212c06e82e315660af41a68ae70c2a4512213c7f90b722b4c25b8aaf19e62b1c01c803b084e269c46f8c990a1a2ada28ec34d1565109e4be800b99322ada003c0071596109c0058ce715861d04559450da3a62aca004c03d00760ca4174800886c30d741ed8fc0857f1a3c8e5416186a62aca041c3491565002e43b8426800f0d84567855b007600fc21384d50b3626ac65a800715d606145698ab30e822b0c3768907155e2b1c4be8ced156d00264048abe800f109c01f803d06c22b3c2ad803b0cd2166c4d789f31a5e26ac4c78cf90106002c004800714b2058456982bd15ce213c30285f10be60afc75b88210ef61de40c08aa8857f0d84567855b007600fc334859b135e27cc0b08ad3057a2b9c01e8d2f1356263c67c8a590a19058601f803d06c22b3c2ad803b0cd2166c4d789f3057e058439442bf807e00f41b08acf0ab600ec334859b135e27cc6978adf0f360afc56b873b15650afe43a878308c61a9c40682be82c300fc01e8361159e156c01d86690b36090c52489b3127a16243f2871b02c2212c6928abb1aaa0ca2286c033109e181475b88210be217cc14984e303023e5a26ac6690caa05b40c28ad288971ff4573436186c2109e571873f15650d8638c8361085603f21b0c361136624f42138d251575109e4038aeb007a00ec196851886c3201c5758ad30cbe00ec01f859886ab0d3c559432395660d2455d431d85d62ab2183c5f306de20ea17ec03300b640240858cad276a20ec4f1831f1f510ae60b580ce84df2e745d68d3f174109167998b74845734840858fc484530af45f74219985639cc41b41ffa296469464d883882eb19a439a41438e2610a463340e98c3a3d02019c03315e502a63cd8c8506c1028e3c58c69273101f631c88fc80f7171c074407980a2332a02bc5ff0a06392472640559b7e3f32029c3ad221100ce03c807b00aa01f40298057006621b4051873f164502961ab8245229e4e0c0f690e2814701e403d805500fa014c02b803310da326457b80a30e822c0a051c07900f6015403e805300ae00cc43680a3014a00d48458d2515de49445858afb021208e498e40a7889615fa019c05500ae01e403d807d00a600cc8f480a70e8a2c8a053c05500ae01e403d807d00a600cc8f480a3014a355c3a38b031f3e2c4c05488d710ee403c4828aef160e050c06e80a6815332d443b82bd164e339c807890516162bbc58385532772029e64c8af6806707fc59182bd19322c9c57b8d57060e07fc5918d570452082c0548c9915ee0af4593835502ea08640548c9915ee0af459383551606029c05180a504be08b46b98ce9006616cc2e089d7160e2bbc46c8f7484330af4593891313b200cc67440a999322bdc15e8b2706aa029c05180a5015220bc0c287b514de366c589872f067e1814116826f0d7107fe8388175845207fc1158b230e5a1ccc3cd92150f6a1ee41018b2b199a0ae458581751abe435c87f821882eb07fc114822b0e661cb43cd92150f72080c3da8b2b199a0ae4585822d0f6e2c8c4f682fd02ea212c2868b2703ca0f64691818da46a08920bac2fd0d3e2c1c105831d0cd22c3c4008b27101e2bfc0c68839077205d46a68af6831b29245238d2d031a283c57b8aef0446471218ec0a7014620dc524831d048634b412f90091f420cfc07f91e115ed0bf658988510cbe350c8b742b996460294054812719a63b9c61f8c89012e2c3c5898b070ca6180442886b484573e7c15e90150e5a2c4c5938b0704560bf4585426f9c66097a0ffc47f161611e411481ff16463e7c15e8c9916262c9c80a8b0704561cbc7e482030e1a43c495d8224845718542a9879b0f6a2cac4278d6c83ff07fc6af8b270ad207fc6ae8cc508ae11fc585847908c208a410c8b2b1b36272c2ad82031f9603ac2c282b9032e20fc07f80ce843339c42e185cb16262bbc32f8f4306a6254c3f741ff83fe11e423e822913da135423f8b0b08c2)) (q (ReplayFast.packedGroup 6 0x28944c78cb5260e3aac5f88b6517c62f4c2388bfc883b10745b2421d807e0d8c1b2821d257a1d14837841d90a62d6a01fc569007e29dc1d49102807f00cc0038569007e0f2401d83630266123c3f5856d0b2644143f78a25144628b465a8cad185e2764405841d2322484c74b84e71eae4d1c2e08bc917a6197c395861b0c321e8c51985ea8b8300cc0038cad185e3d5c74b805b20024ed42a98d130de21ba444988b712f2173c44244e7a426464402d8cad0fd644143f3849d063e2f242738bfc863f1f9c32f835b063e1652273c033000e0bb417587e71d2e04cc1798d130c3e139c1e2831f1166308c2cb88c301c22a2a273c033000e0bb43f3813305e620e43d28a3311860d9407085e90ae510763f591050fde28b44ec8a23144a33e469685c1083a0ba42738389073a20845d645eb92aa47c22f4c033000e0bb417588b718460c7454584392515173e085903a89cf1fbc5128cb518a2107600380330fde288c6178cad144a33e465a8a0d1eae10745ec8bfd151a4ed48f78821103a47ac877441d8066001c3f78a23195a30bc7ab8a0d145a27645128eb3116622dc611896b11a210745428b5717c6238427385591f1a044495c44e7996a15bc7a7841b09da110a20ec033000e1fbc5118cad185e3d5c5068a2d13b23acc459896b144a32d48008a7b0aa6344c6f3865f083a139c17e84428b8332b45e28bc917a64c0c32f80448b2720042b4456d8266123c400803317ca2f545ff8aa50fd644149dd8c1d0fde37145128a23145a32d467c805b13b220849ab91eb25d20a4c2768c391ece264c0a34569807e0f2401d81330fd6002c2b48bf30ada44147be8cca8adb2d9c79391c513da1d1460445699e2204cc2b488711e4e15b44288b5b238a27b43a28bf48adb1fbc5418a23145a32b44ec883b0772200c4ef8ba1173a28bc5d14569800e1fac7558f11220a4c1c3f78a25144628b4696898f195a276441d89e3078e15a45f88be317a62ff4262849d212627440bf89548ad300cc003804517922f9c5468708808b001c4f18e01008913565d08b9d14122e8a238c2950cc21cfc475403f90f600fa040c0331a26135201fc03f08e215249cd85030ada0d8c2b48081102227b485387ad20ed15a61b18569007e11c42a481ed0ba21b749cd8503073a10341e98987011911c62e89095220615b40f68fcd08e247122c3c05b185e221c7e98ba08adb479c1b186790cfa02342b4c5d103da153c9958fcc89ab3dac82344b78ba207b42b643c987922d3a01fc5d1007d0f9e42892ca807700ec1a483c98e8a0d945c7435581ea440c1d490ae86470d8c10ec86903da0f9c8f240818ba207b443d8fcd1b8e4cac2068055270644c40e7869c80ab153c6e3932b19dd00fe0f6836310e6015201dc7ed169e00ec04083c9007e2d940038363061e08747a980771a3203445ae800b16aa29b483b856916ae3ec43c8939d10021ff41aa8b5b1e222d9c4ce930305f900fe1e480810fda00ec5a7800b09aa12dc4d58a47007e161c5ac403f96aa0c8c01f458786c615a45ab87ed227a080c4e58b671fa60c6c7bf456988fe330c399403f96ba13544038b67007e207451a8925000e2d545368b571f622be417e86530cbe479c5ad403f96ba2d5400e87030dee00fc4078fb116a20ba492944b789aa2d745aa8b4f026633e425b8569103a00747a4880f1f6230cc5a8456986462d5226acb5d0e6e2d7a25bc033000e2d54536870916b10f263f6803b06c60c44073808107924c845af43559ff62d645aa8355197215c45ad8b650bfe4e421e4c73716b90d565aa8b591ff63dea040c7ed00760d8c187822313da471201dcb4f00160e745a882e9007642541d58cc51d4500ee1d68b65212a0e2401d808116c10c8e2ff861516b605860f693f4810341dc3d6854b0f0e429a01fcf4920ed00ee5ae8dd50dc628ec83b8967124a3ec2005c5cb01ea440c84a84530b05001e0058ae301020c8c040800b15c6001c0b08aae800f0d54003856900162b8c25b8ae7007600fc4e485cb01ea44d402c8acb07120a8c84a8a7708a62b3c2c3855b0c72165c56989ab19f232921aac08100160d5457140818ad2020426a83c88103170456985930102288a2e0c569000e170c73883c88b27164c5594599a00a1b722c9c56900162b8c25b8ae7000e1d1456b8d5d163233142c9901f15a5164e2b480070b863ac48d1456980162b8c56187491565020602d80808a1b03b40b181a486ab0d5455b44b7800e0f2425b850d1aba21c43d58c690a3b49d441682df1d2114363c583c889ab001c9e88aca896f0f2400388730c76321c1e480070f5631a21e4cad700162b8c3a28ab2800f001c559400988fe16dc257400780162b8c3a48ac30e8a2b5c1e4800915d62b1c25b8aaf13da001c3f7884b109a21445738ad30f1631a42a7882d00ff1f8401cc2df1d19001e0038adb13da00e401d8a23145a016c69b8f17027e01fc23f8d4b01a22adc39987b9212a44a41888357199912de0038adb00162b8c3a48ac30e8a2b5c1b28ab7079212dc22589e4896f001c56d800b15c61d245618ac71276262c4928f1688973a2c213d21521690f260058ae306a60d3c5578ab706cb27b4041c8a5238901fe01c803b20590026559800b15c60024565800715b61d2479f8ac280132b1c0058ae300fe2aec04185891e2e) (ReplayFast.packedGroup 6 0x2c63f5822919321a2c5b980b11f321aaa058c7eb17de28bc5f587f5016233ac653833f06ce2bdc9bb822917e11aae482900f19ce2f1c98386ab167902c65f787f519d6329c19f836716e62e2c59e8af70272009c11480b1120a339c5e393070d572f5c7888a96816305b46758ca70fea0cfc1b38af7167a2e2c5b980b119ca2f5c78893291ae608b47658df908c224e43968a491c5902c65f88ceb194e1fd419f836715ee2f9c5b98b8b05c22cf45448bc7260e2c047de86ab1aee0e5c1ca880d2542319c5f681f1041602c47138875125a173c51d88b095ef2dcc5c582e1167a2d647cf842b19662ed458093292325053604e80991c1904560f18115029914766af851c95e74c343884aef868e311a575c07308b201a467f858495cf263c4d54ae398d237622d1cd4b1ca60dcc3db85a28a3b1e2c43887ab18d2028c28e4adf84d209944a04adb967a195459f4ad980c625ca4c1c12520ad130e4c184c295af26042e74a45976a19545db468f8d1e29124c2c6eb13092b4e0498580959f027404c92a295972fa482d8b8e958f04244e38e4e9587121c9d24abf8722255255dc30d0b092ade2c2845921292ad613588aa956730b44168e9105be2a4a4c1c9830df92ab65568bb6955f2ecc3a08bdc955b1d045fb4aa98662033a551c07125ba0a7456841fd81ea0d642da81fc93874c4488543e587ca270a545c0650b0929de07b912894bb03fc4434a5998ca485463e808c949b03cc0d242a5854a008c1134a4190062e823fcc18f0ff128e66ca8a33803a2072518c803220924662e0883a918f061c491477d903a34ec2e6c7770eea173a164cbfb17c243dc32a880717dd082614a8940824717e42fa88850c0e17aa04fcf1916c648a45ca408f890e121404f8093011e0884389409f890e121404f8c5d024644ca04fc221013d023e049857b011e072c0e785a6811f023404782c90411137611084dc8637069c0af40e38ace17242e68b37167e29a4427860501c626ac1218cf913ae292441087951231038e17086051462213c2ad88ff134a3d5433080e3148e293467c89d91dc61e547ea900c81c7042c42782e106b6278c022831b0de624b4463870303ee1df4182839701c5011642789d7008928c6427855b20f2266c4b383c7135627545238e4f008928be5da874116b1282638186f293cb2dc42ad8b7293c32ecc5da9177166d277e3a08b6c8c8726e451d8a490be617c455c864293a31bfc2e749c98dd6173a4e2cb7116e62c845b6499385c22b024c8cf4d0e8211a45978b6102121ba496f497b99e23f4a18ecb65109e2d6a003c00706390bf600382fc806700cc6124971806641aa4b5c0331f2d25560198f6692a7001c019921a8e13001c0198708892b001c0198494928b001c0198aa29287001c0198e0a928300cc0039080800b001c0198004926b001c0198c348083001c020491f8066001c6dd44378066001c21b4919800e3eb248ac033000e4752489c033000e2972481c00700662ee23cbc00700661e5a480c00700662b62321c0330c8523ae019800725a92356003803325a1234e01992e2873700cc1cd48cb8066395a462c0071ab122de0038f3c8e0f001c38348b3800e43521fec03307f922be0038dfc8ceb00cc0038674879b00cc00383cc915b00cc0038d8e877700cc00383ba9157001c0198f729153001c68748a7800e00cc5194893806634f2448c033208d223600380331659222e00380331e41222600380331f2122160038fea841f001c019820e9103001c0198a30888f00cc223487d800e3e3243ac0071f5504ee019813a90db001c0198ece90bb00cc0038fa48ff300cc4e247f1800e2552117c007006608ba3f6c0071cfd1f3600380331eed1ec6003888c8023001c0084787800e222238fc00711011c76019800711951c6e00380330e391c0e00388848dff001c43e46fd800e00cc61146f3800e00cc45b46eb8066001c45946c9800e00cc44946b5800e00cc456408b800e00cc04546298066224230dc033115d018e01980628bd700cc45545e9806630e22e7c033114d17060038f5c846700cc11945bf8066001c4544593800e00cc6c6456d8066314a28dccc526bd135657c893519a111c69548f6316b90f265b18c050e763032191c5d1256104ae19c812b066909de75890031e2509be2ad823f8cd2386210ec2bd172d061e8b58baa8183458460840bd91ba2a0c5c440b9a0a245a202ac1ed0b7e01547e6403f90ce09da005c363007e425400589250172229483b40b9a13e01da01fc00b124a27b483b403b8066001c4a482e918562ae41df88871eae283428d8f770116030405e891b13363a841c282872085002e01f87fd00760f2401f800b100e0d8c09982f3091e087419193070fde289465a8cf9131e202413780b907720f741ef808d030e2e845d18b9f0caa13520c3c0070066141c3f78a2d13b2288c02d8c2f1d56123c1748f0f064e08b474e8f890d421984085823f116626442388061030e051a238c033000e22cc46187ef145a27644aa80e10d663664273423f846a08fc5af40b98066001c099880704de0e244338a2d13b228944c78cf9196a4c1c206840b03a6078416e808d0f76212432984d508e21acc5e48be7151a02e22b4c0e70621139e5e38655179109be5128cf9260e09bc41093bf08e328b44ec8a2300b6)))) (q (q (q (ReplayFast.packedGroup 6 0x159c07e80b10cb215544098647109e18546748c9910ee04e464b85391492291c49889a119f2437c6458571155634fc276888391221aae06e87088a7319642aa884f0c2a20dc3cd8d1f05be10141fc89ed00ee14e43b68eb726da28d406889651c6a069229cc90b0fad0c7e845841d0a7205f40b6884f0ace185464c80350272009c40780b11d561aac6e4801d14664f0451d8a351342090c656922324c620dc18f89cc8d571184355884f10564f0229cc17d02da213c2b3861519d23264845841d0272009c4078eab1b6220dc3cd84a58e5a1cbc2528fc882fb05f48458567110602c4999841d17b205f401a8c9918aa32e44ce805b0a71220e2b39333083a2f640be880f1932009c5ba8015135614e601a8b3f1c0a14e20bec877110605f464c8b7482fb159c59f8bb7130a05b454b80b1101e009c1c7801511ae24dc0be85399a4a2e320bec2f30162203c900802701ba0d0c41288b9110e24a46508ea116b6359c0be853903b60a5c4764a97967e03742b38bb719723e744d38d25113a2e3488b820b0e26319c99a905c930b2cfc06e8807016232e44d38d25113a2e3479b849692c30e4c42e4897857a07fa16cc2d916a51aa62dc8b3a8b7b10ac123439b933a24a456441ff8b7a1aa464c8b7f112e2f4c0ff8c07183a2a8401a88771692339c5f1913f1f3e2ff487e8b65073634945cb439b9c320e6a3cbc9ab048632d45248de70ae210e43cb4931948e263c52489a10c1a15c40bf85f2912f2f040ff91b08ddb0ee46d546a983fe301c5b2874711322f0229ec53d1309179e6de888683ff179c44b81ff17c6179c5e08d25172e2d94354842b217648f45e98b7f1ae63a045a482e10dd91aa65b28d25172e16f43548afb03fe2f8c2f38bfd193244dc9828b7f1ae63a045a4822d158d24164eb89d3048632b47698ebb15791aa64828c0f0d5210ac9828b4903fe2f8c2f385bd21fa30746928c99192e2e5c5bf8d73067e04241168ecb1bf2118449c872d14921e6c407914b107924162f3926e8d5307fc5f185e717822f4c07e880f0d5221e485d923d16ca1fd46538b7f1ae62d2419f8b9716521bb611681091c491aa60ff85e7226d07fe2f38bc10b7a30746598bfd16ca1bb464c8c6516fe4c245a4834d1a4a33a443b8b971aee16cc31282e118ce2f4c1058ccd006e46943978bf1125224c43cd880f195a34dc8a581ff107a1aa47ba46ed912e179e8458f9f19322dfc80a913f17a634945cb8be30b7a43f401a8b49277a4ce454b45bd8bce061440386ed1692398c2de85c9277e2f8c9838bd3120a2582376c6ed0bcd0b1e16392d892c341a45cb4905952e33b45bf45e7a0d2217c3fa83670bce2f8c5cb885f0fea0cfc0c28bfd100e02c45a48e4f021233b444b89b316fe1ed4397893d2629225e9378c0e8b3b217c3da87f31092167468145e790be49bc60787f318ca340c3da92210b3a21222c7c0230906258228cc78d14fd139e03b909503420c4220ec28d083a20bca038f10883b21dc28c8b0f09ce0a34329816d205e201c48388090bce107401386e9193234941228b292501146664c8245051a194c28c8f1110c62024013904113de24dc1718e5b161e139c4828897120e349420e8e731b6a1ba462383b910921e6c2c78aae8a33201c56d8518961f20140b6882f237d245e48b86fc9617035c06f89d0960f1e249724adb851a04e2522c6eb0b9910765fb841d17b9225e5ad841d16ad139e5fc8bdf083b197c32a816d100e02c218ec8091e210a36409841d09ce3c440b6884f109633ac8878bd910660c741468905006a203c9388b3f004e48041a6925d00de225c65391ae851b1074425828d194e39ca146c41d226e1074273816d109633ac8878f11109e2f644199305167e327449b828d0a31139e20e884b1026194c403880909ce28844838b57148a21243cd880517be2f743748027100e02c467690690fea2dc4594833f06ce0e3c59d85ed13ba1db400e8bc51aba2aba522c41d09ce194c42589071012009c1dc83db19da1fd45b8833f00a224dc3504907960e42b2273c9070ca642b420e884b100e02c432a8809004e2fdc5858a4520d239cc1748ced0fea1fcc5ba833f06ce17241c78adb09ce179c0374b0b900e02c432a923e920f1074404802707b639cc1748805100e02c432a8bf90ab62c2c5fb86e91246267491f8a45006a241c27385e719da31546ff4b0b883a212c583c3dd07be02346819035192e4a6c1f98d50883b204c32982c9220a214c58390ad27de40d45db874908392c1e916873f083911f623e93a095ff2d64114cfa701632bec0588ced16e502c60588afb16b22fa43a38bb510be1bb459e8a6f067e241c6738eab030a1fac1149307178e085c65d880920d239d257dcafb15fe2f9a581d1110a8e1534812808c95ff2d640588be90e8e3e7c5da4afb94d62f1c44c8bb516b202c43a38be895ef213c8f64a6b8fd608a457b8bd70d3e3c442b38eab17e24c1c0b68d25171602c45f48c9916e62a5c59e8041006a39f45354af78162422c79546ab901a0072058c87701611a2e37f85cc81631aac34580b1030a1fd48348a2f215a448c3da8d0307e61e3437c87de945f33b43f988410e5a1cbc87384291f911aae794868b81621fac482900f19ce2cf45eb8ced20d22dcc5c58db504520b845e3818517e24c1c037838f092d) (ReplayFast.packedGroup 6 0x24dc5a0918f171d02d60be80a105e612ec05a82e10a3e0c7a05ac17d030a005c050801d097616e467485d305b202d451d8823071e009c40780b102da147c99884a50cd20d7c9929253214a124c4f042d982fa028425d869f0b7902be171856706be497c4918cbf13ce24a416c82170e0a02bc38545bd8ace154c7d88bb30e8e35d205ac9a1266202d46d48b408b7332cc0be435f8dc646b218fd325251902860be8cb3002e05f40c2816d0976159c05080fd016231ec64c8d250ba6267c97886691b3e26ac65a8cb9063e16e41af8e9916f116e65bd80dd16890d7e50b874113262d3a050c4bb0141005e64c8017060e0d7c3c185670976202c058860b02fa06140b6884b0fea1fcc3878711067e174c2dc84310416437c4ce89a700b6227440680271d0631d44e2435f8976005c050c17d193214e200bc017217605f200bc4bb1a6a028400b830681430d7c1b384bb02fa06140b6856710261eb43968461014202c44068cb3004e4cc43348ed31356005479240a18f5a0d7c40780a0892f22547bf430799320c1a216c1a10dbd078e0f1811b02a50c2604685470cfe470a05ac9a1125a125c16c821711ee03741a6857500620c249e980b5072a2402183c62702fa21e47ac83071d0236d45a64307885a02c4305855509760c1c0be86d7147628d44d0892d127216f436386a91b4e2d02354c7e5195a15540c2816d0dc64c9437082d9141a085c4468c7b222e19a435445bd8aaa259c946932505c216f236bc17d085a02c4717876d060e182c51984bb10f234d463d87ad0b724552363cb770b7b2db43a38b4c885b12ec183856702fa06140b68879102603f44078c7b0fea009c2dc833f101616f4216879b014116f600e8b29028a4bb44bf8b3116e20efc2a99084885b28ec51a892d195a30ac52f40a190f231ec2dc880b0fea1cb43979155136a16f4011842d049a02646b780a10d8e1b2c2fe45bd8b7221e487384892162354492b83f9080a46ec36b430782fa32cc31385bd0162182c2aa84bb0ace05f40c2816d048e31ec2e9882b0cd2367c4d5824319f2263c5248d3f060e2072415c5670976189c123899e8c4f147c0be45bd8976159c0be80fd0a7332cc2de851f90f2329a25dcf9f02f912965c782371681125e017802b0ae905f664c84a50a3e05f424b8b7910be339c56044978a3e14e40be84bb1b6a218c6738567092e201c40480271cbe1d0470a449782fa129429c851f100e02c425d84971685137e4b284c482fb05f4a09851e84c72b64221417d8a72129420e851f100e02c42aa817d0c2a098c3138b6916f229c45b88de3021226ac4d98cb5131e24f42b8856f0be2035420c84df10561bd45a68741068e08e445b82eb065120ae31384a516f22ddc39d8b4c8c4f098c29c851f100e02c424bcdb513ba125a133cacb17b5098e59d84a5168614e420e851f02fa185413186e922f1098e40380b10aaa2ccc5a18a6916622cbc39d823905c20a144cd87e912ce248c7349253135626e44ce84690cc217c46908617100a137c45b8913168a22ec13382631281129641584a527ba159c313841d0a72147c40380b10aaa20145378809067e009c5948d711cbe247c5a08b310dc6417a48fc55513ba2da45b8888392fe370a415cced0a3d129664c86270a3e159c43187f31f7a1ed425246278a3e14e49ee859d8f6a16741ef83dd0253211468190c302524302199c3330b5914e6834851e87cb0f940468113024e093c2d680230915147e6928296873332b44b2883b106e278c2f885f303661454002431f96da037459b429782fa0a5c535880f004e05b44278626852f0a5c52489a1148e15541cc817d0c2a15bc30a816d19f22b74555429782fa05b432c85550bc60e6442785670c2a147c14b856f0862118c64c8c9706ce3ed47569262852f05f418f83990a3e05b432c8555109e159c30a88370f361cb439784610286080c7b4816d0cb2213c4f188371076155430a8eb726d620ac51d8a350a2a25942f981b30dfa0a5c29c8ab90ae2162e05b817f02bd14e63cd871902da19642aa8a75170a2e249aa856f111a02cc2198c990eb61c7c2c58b688a3f05b432c8555109e18544ce89a112ca28ec5558821060f0a4c2f981810be2138c41d883713c60c1c0d987510a2a009c406921087330c7c44180b10a3e0e645c28b8f0e722e421ccc17d02da19642aa884f0c2a247c5248a47134233e44c78aab146620842f885f309c61d340c082930a7239dc53e8bbb0c361b844ac896714e60b841cc491f82fa05b432c884f0c2a2ae4013891f134228ec485491f82da05f442786591572009c41b8615101a0ad473b91008a3f05f40b68883016219642aa831f109e185438c8c990a3e28ec51a89a1195a25942f88931003a261476d8ab926e620ec4f1888d0a2a1d6c37989671ac2247a4c2cb851cee2e3a498c80d27d1147e43b884f155628cc3b687ad197a1f5c268851f049a081c3b54883993205f40b6884f27e11c1e14b86fc8c4f326409c4539952225aa18fc5390ace0c7c07e908b02fa05b4058884f0c2a326401a8139004e220c498865913c6159c2aa8a3b147e268412189d91f6a488c64586271d661b8476d87070de524c6427890b901a28ca441c6590aaa213c30a8a49148e24c44d0824319f2322c2b88627155634fc57b88828a73422c0be831f02da)) (q (ReplayFast.packedGroup 6 0x33143e387cb0cc216140cf84128cc3068c549458f9612115c92d87131aba09249f58e710b96013c98f80f7012613cc03b442f88fe049c092844d253e10ba240c7ef144a32d411087130e2210c43b68573146e03441c48dda879328b44ec84a51d660012022cd2d094a01121cccb9319fa2e345c4821d172a201c5c589651ce63afc1cc8b3314ea18142f884b906f6283c5a74399843a2e543fe923086f728944c78cf90c0a3adc4fa81aa843b1a3c10e837b17222d3c80a8b1e86f721dc1cc82bd172e33941bd4399879219845c48b8d1ce6120404c82bd172e326400a8b870b1e2e6409c8027101e2e2c302868f19d240541cc89051ae61e6c3598fc9049a080c71f81d30af215ec568838902ca0692347c2bd172e00544ab8b868b1f0af45cb80150b1e2e1a330cb8d057a2e5c00a884f170e2e642c7c9570f6a0e62240c2bd242a2e5c00a8b870732255a21bc42b100a24c21ccc2bd172e00545c3842b171a326467490150f561cb439785b30df23f24551933527d6439c388876d0732212c427890717310e6615e8b97002a2e1c67485b3085639cc64c8b8d10ee241c5cc8139004e203c5c58ebf0c0a3adc1cc8a348793225c00a842b170d0dee00a8b86843b2e1c00a821c845f275c51d8a491c021abc40e88210fda13a444841bd8f6a1cbc862824d029a42b2098c6e90e5a3032070c80717de2fec54e83b9244a0f541ed85071756061c3fe88051832304c7868131037a0e240708c052556208c51a8a3f194225941bf837d02b2056c0ae826504d209ac37586fd12821c6c2e784370be21a9447c40e182621ff44028c13037a1fcc1c4880718323c345fd83d507b6061c5d5922507722fbc0708c0d045e1a3c330422f953a2f442aa87e912d2259c4a88cbf045d0a3e662853e82632014609884307b62e541ef83dd244a0ee442587e30dd22874606858f0e5e1cb40568c65045a11842908be11aa21f5c5b18a9b199a093490383f507e633140a18131168e03cc0a541bd908648940de8c0d1a0a2efc5b1837b01c31ff44258843244a34144038c191e1a201460983d507b6061c5ca8bab0a0e0f741dc8bef0b1e1cbc3969123198a3194666876d01c2354411d80f7231106f64028c130ffa306440383d517560f6c0c38b9507721c640de88170eee0a3c5a38b6315de24dc4a4837f06fa09ac4b8428f8ffa30640de8817100a4aac1dc92250a0e0f545d583db172a061c1e488071e1a304c5f78bfb153a0a3c5be848117a23574330cbbf0e822d8a240c55524121f4a147c7fd100a06f49558c13108a210c912836322060c3c0708223044247142b48481217906f61ed8b95100e1ff460c8f0d100a304c5f783d51756061c9128507077208ec0de828f06c6440c1888bd101a250321e4c719100e1ff460c8f0d100a304c5f7876d047606f41478363062203c466283c8851f2d1c5b18239068e26c20dec80717de3c3411d8bfb0aaa2f448818b47037a2d8c5778937129227ec1c281d58bde1d9a0dec5630ac22a74132826904d62214019871b0cb604140ea81bd19f2263c41185f5072612e42f5423b953a2df41c78823147628d44b38ca10ac2158c1bf91d902b609ac4a140e1900e2fbc5f0855b07b60b241ea8bab030e2e54912850707722fec54e8bd12092266c3f4896912ce39a492989ab131a1c7420b85950cc212ec14a85930216038446188c90dd61bfc314823b051e22ea070c3db172a2f844038bef0ab60b241ea81871756266c4d5859502162fec4b4898d052a32fc97983b9153a41244b3871d1b8620bc40c80e114aa0e3c42a4819a0922f445f78be10ab60b245fd8a9d133625a44b38dc3135632fc4c6871d0b2a4bcc25d8295021618a41c580e08fe7201c5f78be10ab60f6c16483ed07aa061c5d5922510961eec3f98c690f2247223f9c38917de0ee454e8c191e1a259c38e47d38fd2259c4ce8951045f15541bf837d0e3a05640ad815d04ca09a41358657045d1cae7e38bd084c71c443da8f848003003c00082628daf320444241f78c3e18741908cb50ae60c1418180d903ee0e5453285ea815702ac1c346c790321fba354c78b0e862fa22d4c5b708fe37ec9b281250b51125645c84948cff219416e87cb254d140e43283dd07be140c04683f50f76189e2a387de8a070f545d383db17220ba41ee83df011a151c3dd880717d64e0c1dc8865030a303436d86dd0c4e140c758863d0b8e16bc29f8cc51b662d0c5ee8e1706963302313c3dd07be02341f680652399140e5af880707ba0f7c046854710ca4e0c36d87bb063e303c36e83db17220f545d38185181a0d2433f86270a062de432781a106220fcc3ef467f87ba0f7c046854710ca2c6a313c2f31d06174430cc7491775174e16f934c8b7b0b8415b45b98a9e170c8a493831a9e1b7416f81e51879147e4288daf06a228945168a370e5633e477289d9072a1e943d1817d115d12ee25c86090be1129651689d9144632b49ea449386ae15342a393e526450d7e2a78fcd063f44bc746430783da18ec2e3807d075e42442c042d988121f4c206417d8c321dd455540b593c60012050c57505f2208a00ac01502fa028425d90bb0d8d02be06491e0802f0efc842401582fa33a42e985b9002e028400e818502da0c1c25d856705b24cc405a860b103202c44078c97004e147c19f8015015e) (ReplayFast.packedGroup 6 0x4ff423943b18bc22ed42a7887b27362cf403f8bf116b207bc3cd80a516e602c45f7873f17d61ed490a8bf303ca213436d91871b5d01fe0588bef0bc22ed45ac887b00fe0ebc41683b10e8a4bd45f4407f8bc22ed42a7887b00fd163e43d8eeb15c508a61708f5683df1a3c0f78bed0f0608a20f7c1ef045113062a787d684532d6443d80b117de1f5c2a78fe083df07bc114868f16b213045f8851f10f602c45f780a516e62a243b68cc502f607ac207867f17e621343a4873f09022ed45f58bc71a964bc45eb858f23de28dc5128a23072a33e44fd8cad00b64ed42e785e9103a2be445386fd106e20e4159829a89c3289402885aa845308a42704627976a1786058827917dd13862608bf10a3e21ec0f780b117de02945b98c950eda2bfc5f48cc507422e847b2884d17e619fc3ef44c195fe2fa43c58da487ef21ec1fb8c690c7e15343c886db07fe1f721fbc87b07aa369461687d51d8d0f5643d831f105a483c61643d19f3621d214dc7630eca1bbc270851315ae13020f7c0b117de02945b98661014a2dcc0588bef05362fcc1e88bf1109a07bc2a382c300f22e820f7c87b03de1f7a1e8c1ef07a244443c5868e87a302c45f7854f176a1aa46d242c387a2178214dc1ef07be0f7404688690c4d07be0f7822981622fbc2a7840883df0fb416183f7077202945b980b117de2d640f7865327062fcc14d83cf174208a45f483d517e2213402893a887ab0c7c643429b83de0b0c9c181cf19de1a743298b59077202c45f791311fda2fcc0588bef10062fc4426883b1962163a0f7cb5907ea0fcc1fb80b117de02945b986dd0db648dc2ff8bf103de2fcc4268fa1144a33e466b881c83df0ee485983d517162e8473a8051126e1fb4623822d0e5e2faa052c0b117de07bc43d829b109a2fcc05283cb17d61ed442183dd10320f2c5f580b117de07bc14d884d0d8d210e43d80b117de07bc14d884d17e60f2c5f5850b0fa620ae3da8d6f254d0f2e05883cb17dd0a6e0588bef16b20a6c7f147ed87720f547878ba0853721ec14d8bf3014a1ed43f682dd254e20661f983ed061e1fce666872e8fdb0a6c363cbf30f6a1b1a3e9c87b0a8e15340469095243e0f7416e918285370a6c5c5849306ae21ec0588bef16b21d2439f8745176a2fac5f489ed1ade04bc37cc3d926450a6e28f80b117de31dc14d458797d21cdc5f5448181622fbc3a4873f0e8a2ed45f5812d17d10a6e18c887b01622fbc14d879b106e20e4615865307722e841ce8b590e7e12045f587cb1a824852240c39d10f607bc40980b117de2d643a4873f0e8a2ed45f58be90016153c90a87ad1aba013c0f289ed0e22229497b86db0c9e08840b481bc85370c6443d81ef0a3e02c45f786c705ba2d643a4873f0e8a2ed45f58be90016153c0968d4b009e1f5c4f68bc70fde2f5c9948eab25ee33143c190951446161c24093b702d20a6c1f983a68d8f02c45f78ea908132ed413cc74916b107be5f8868f1c36088c7468278837f0d5c9f2840903de06fc8f046c586922d6228fc0b117de2d6428f8fec8d1f2d640588fed17dd147e0588bef16b20d4c59e868f16b202c428f8bee8a5339ec08f93e3203a432c29485ac8d4b17fc282468f81622fbc5b98661869e2d622e4ccef21a116ae4068ba08b1f02c45f78b59141e2cf4129834f16e6147e3a4836517690b160588bef0fae0b143da844797d60f2e39f8b58858b1f843eb82c50a6202340e181cf0ca61e6c5f98e3f071202c45f78ddf081907d60fa826c8737062c1fe425381621fbc5f741f7909a1fbc511849d23de27220eec84d05c21fbc5118c2f195a3d5c512832119f2266c648887f06520c9c0ee8b3b23de20fc223903683bb1fbc5168d37144a0c8417080dd222e366409f825303ed0706096816d18362f545c08df503820e6c81781dc87372e641708d4b08fe1ccc11682cf266e16b407f8329100224dc744805118390cbe4d5898b196a0c845168da90d8e20920eecb9916962f940848b8101ba05b460d82e11bea0e6c617805b079507065c0812d17aa2d2c06e816d18362e641708df517e61b140e081dd0736016c1978be502120f2e1948597045a3232197c12d17aa0b8406e81c11a9611fc399822d059e0ca407f832f0c022ffc82a85aa865f03742b889a7113a3d2c88b41dd825a2f545c086c502da306c5a58df517320b8406e8bf30382307494e8cb90a1e36644ce89a7220a016c46f8ea517022f545a580dd02da306c6fa8b9917ca4a449a58109027a199c2de83cb0d6a257a0e0cc2f073506f662b8386833728ec51a8939195a20ec948412fa42a02b2096ce710b96172486b93d108ae1c4c1058d5d0eda123c3c58cc50f0607740978221040a080c096836913963a740de880f03824a5c3498165070e066c0e841bda2ae44148a1917f0a3d04be0ee93d121ae39c42e584571f96357466280f70b0a06f40cb91c70f061e2c92d8c572682033c408812f07a60e9a0eecd5d198a115c19781dd0f6a46a47e5872d1a0a023407b847927990cbe6ae8783198a1e2c22b925b0b1e07747e580f7238e1614408819718ae0e9c19783e1242a1cba0eecd5d198a115c1248d830e5e3a7404693e503ba1f1c3e58a9f1516103a28fcbab175e2dac5d68ba9173e2cd45d18a790a3d070674e8c5d03821cbc22b87131aba435c73885cb0f56))) (q (q (ReplayFast.packedGroup 6 0xa5c15e81ff083a0b84014880d02123b2c3a083291df22ef449c8a1714923d34403816d056a286a14cc2bd03fe005414b802917ee2f245ad88990e822eda14bc42b112e00540148bcd1f3e361a136c42b16dd091e15e81ff002a00a464c8b7916de2d3444c89de838b081414c419b922e09b2071d0e50052349465982bd1012422c0ff82971bb900a66928247193200a43b680e3033604b4387871108b2114450f831d0b6616ac1c381c5255a192c9b88580838b038c64c80290eda066c1238711143e3494096870f08a20c742d58387100633944078169038916ae8448e9b18b907162d981c5019631b432686bf0b010c765798d73159e09320cdc029101a066a071c80d0052038c0cdc01d112d038e014876d048e1c3c22c90868053203c03f82bd03fe038c12387ab101204b42d58c991a4a08749828877192e421c672831d067e35cc11682c71f921144567824d03e21a4c0148b3116e22dd49528eb68053349410e869302da1fac17080290d1e181475b90b726e628d40cd893713aa291c76e896507720f1c75983870de6055c44285f28d2705b4887884f0d1f2cfc5ec8109138e147a071c5ab1932091c4068d25043a0af40ff880902da038c425910f109e4c144078ce5063a0b845fc8bf5167e2f6403f86e30cc3042424040e381c6189e407807e81c720240b685ab048e038c2f0cb5b17ea226484c40e38bc2203415e81ff01c6207451f89d9146a32b451d82430bc6091c692821d0cb24dcc76d89e30f3621dc67282670a76384468f853505be1f5c3cc84db0e8e14f22f0d305048d038e12393050bc616ac15e81ff14ce32643028b751a4a0874170880d158a1b8c123880910ee33a40b68ce5063a288407184808b5710ac123453b965e393c5ab451f883a13867098bd881db03b40eb4247881220345e78a81101e01fc692821d16aa091c8458bb1101205b415e8c991aee07fc5b782e109c22f248a8930724e21d1c5e5901325421e6c0f893731c7e20dc3bb8775072e291c2f58a130dae266a270ccb3048f20345e7880f00fe349410e8eab178a091c64c8b6f05c20af44048f9f006a07fc0b68bc91e462ce475a8e050902284c4d5424799322ec46928b55048e12163a38bca81c7171408480e3166112062ad92430b29110669585ce8813005444b43cb804e2eaa1dac16d18350ec625f84b913a109e619c8e2b20ad07be2f4908c835b37dc9d6403b86b20ed45059384801b34a4174803b001a1f32058c96d0df9025695a8440810f0b9c381407f80fe02c45f7809516e612045f8851f1fea1fbc51280511d0e12045f883b117da02545b980b100fe3fd45f7851f07962fac0f787ef144a01445d08a23185e32b441780870f4a278c1148c631e222e2c1dc8ec916b21d145f48a591af2049c74f816f019e169c04b857b1f95021e03f8be7016212045f88ff517de147c3f78a2519f202545b983b11dc62a245f6817d1182018c4cc85e9145a27645118cad0812021c33281ad0d6e09e429d4409890e198c37e43b1812a2dcc2408bf1016201fc7fa8bef0a3e13843f741ef816201fc2408bf11fea147c04a8b7317de07bc2428bf283df02c403f848117e23fd404a8b73076201fc2408409034e194c0588bf11fea02545b98be7151220345f681ef090f28945118cf9195a16fc41b440980fe102434c85310b560f2c5f584870e5910261e58beb0b5602c45f783710f86352c20445ab816201fc2408bf11fea147c5f7809516e61a4c242c7ef144a0144742448180fe2f9c0588bef0ffa2fcc428809500fe1ff409c8a408763017c5d0434b93c60f22125c3c51ba1025603f80b1049602c45f7807f012a2f5c5f383b110062e842408b8b090a2cf4994834b0bce3fba240c871075a01fc0588bef06ae2d643a484810e8a2ed47938be90f1627b4273882c876302c45f7807f012a2fc428f87ef144a0ec45eb8be70c4e1a3c09689a3178d092e7fa8bf100fe2f9c058824b17dd161e3bb8391146d111e4538c2a849721447f74095812a0c64125807f17ce02c45f783b1088e2fc428f8ff50fde289467c86271e7e2fcc5ac84810e8a2f1c5f48e470eda1ccc9208d38890b02c45f7800b0811111e1d88803174212143da8bf3077e111a242c72d0761111e0588bef00fe2f9c428879b1072292469686c50fdd092e1d8847f0c4d02565c58447012a0ec41ab8487090a092412590c300864782217c33b06e102561d88447171602c45f78dfb04962d643a48745176a2fa4097842f012a3372223cb8b23e632ac9f28ac3076302c42238bee84a7214493d41ef8a3e094a0efcf57115902a613d8710814f029c56940a586ba46da03fc1ef10f601fc3e482c517e2077c2ff80a9014a1b6a054c1ef01523b845f940a983de01fc1628bf103be17fc28f80b117de213405280a8858b1f243e5887b0f2230b4634864103d6103c36d82d1039e14c404641df83de01fc3e5887b01622fbc162884d17e61ef43dd9383011a077c0328784858b147c03f876d0162380c5f740a580fe07bc0588bef03d6079466292150b0d01fe43d81ef014a2dcc0588bef0bc22ed45ac834f00fe2fc41d885ff0e7e12045f58bc70f6a2fcc42685ab058a47945808d98858b02c45f7807f17e207bc2f08bb516b21cfc5f587b517e621341d885ff0a9e21ec3cd8653106e32c416245ab9d56) (ReplayFast.packedGroup 6 0x189243bc39112c1218e42691ee90bf21c49d140138b6a004a42ad1650909213e2e59142908b2b8472544e589ca3b0a25dc5550975210e0158b0a90330d6473d4323864612a2016c02d1225203e4398dbe805f00bc4804807805e22da052d3e501492006433914e8fef0d5c8f047f58f6e47e23f6c065276507a62e381e885b701d416d47eb8b5241123e6d09b0a911f0e3418b148f7b2bb41da4785a57a09b2395d2310a3d1c1e91783ca8daf48b415e46c7a46610aa362d06f09091afe6f683b48d6f10a48784117822e16722fec5fd00fd1aa6400807e85730ae403f46a185ba1f6a00ac01520e5038600a80e08477005411d4131802a04c234cc0150e55027e00a809e8d2f005451842c9802a0b22349c015118d061e00a8186812f005404b4033802a00ca347c0151439193600a91268c97005490c4603802a423a2f3c0152589178600a92ce8bbf005495545dd802a401a2edc0152449176600a91bc8baf00548ce45cb802a44122e2c01522ad16f600a90fe8b67005469345ab802a175a2cec01516c5162e00a8bfa8a93005454e453b802a176a29cc01518250da600a83688a3f00545ca4485802a3062233c015177d10de00a85de885700545f0441d802a1772204c0151e010ece00a8bd086cf00545be432b802a2d1a15ec015181909b600a8c0484cf278c46540c38be217dc0da80c2843b2dfc3028b74817f3c7c2ad80bf20ca25a44c685f283ff1b9437388d4836f00545ca8be125922eaa0c2c015100e01fc5f0855b0592306478685f082db33e451941458a9212aa069c2e7076100d674982bf0f7a0232014c5cb1ce1009e1d683b3207d005664c8015006a034c0db848f192e33a469283670bb216740134015806a06dc247853901a60af40ff8015036e12145aa402781a60af40ff801516de05b45e4802924da009a069c029004e43940a2884b1f26034c40382bd02da07fc427842b192e34948878bd9167e0cfc10e8d89126e463a069c07f028a212c7c990e501a600a401382bd0856325c69281ff067e087420e826d100a00740c2821d00fe00a401380511356099c28f8b3e84cf00a4013805113560e3c10e807f036e123c302853b142a099a136cd25043a0af40ff842b028a212c7c990e50052009c0b6910f109e014459f89ab0a3d051601480270856051403f880702710516872842b057a07fc20e80d31a4a10dc10e88771f2600a401385e3028a06165b889e511062cc20a2c5e3057a07fc0698d25086e007410e8c97067e21dc7c9842b21ca00a40138051028a26ac51d892d0bc231d413382170a7503f6549882c81a721dc0db848f006a14e49828ce50fea0cfc653821d00522ca46b9822d01a603f40c281b7091e00d49828ce50fea0cfc653821d005235cc11680270fd631e419583b5077228bc85641858052009c49b8051112d03f65b8824513ca2cc44b18e0481a700d465381b7091e33946b9822d043a1fd419f85390052009c40382bd02da07fc1df8c79083a24dc49c80511492443c41d4035836e00a40138035100e0af407e816d03fe10ac922905c806b102401a8bcd1ad206da01ac2bd0fd609b41da8e5b01a6061403f8029004e07fc834821d006a2de45ee8b4300a239ba01ac18503fe01fc0db848f0052009c01a869713560144560426d857a20bc0c2869f0052009c92281fe81a716cc7078029030a1a7c069816d043a01fc01382bd03fe2b544278cb6830b06146598466830b102443b8467030a09b2233d05d036d0b5e5568b5a830b06140b68897081201fc0db848f0052009c02889ab08ce156c334858b179a3e4c16b8d9e8b1701fc0c2816d0812119c0148027112e01444d58b21036d119e0148027112e014449b818502da2f147c982d7167608741df83430d4106de0db846708122ec2233c4670b1641a410e458b88ce06dc431900f19ce20bc8178ced030a225c0148027002a10745e28b3916de0e047024467836e00a40138f9f057a32640ff8139002a49c20dbc89908ce2ecc2d98e6308ce2ecc0b681b70052009c5b6842b176e49b444b44678052009c2338899176e061444b82d710f240ac79c85c502da08743fb8b3716522db41df833f00a2420a233cd25260a226410e8b53166e04241a3846700fe3d544d582bd03fe00a4013805119322db2233c029004e201c15e816d03fe213c2f3438180a226aa1a0c4690ab639a214cc8ab0245041e2ad848112ce041c4fe8246852f201c03f41238246180c2fa42478ec62b7c3b040e382b60e0201ad0e5006a2d5a069c5b31cc500d68728aae805300a407182bd03fe005401a8bc516ae22645574035853221dc0718297057a07fc20e8247002a349410e82e10052203401a8b5f16c22d5453688991f262d4c597899123fa201c0b682430b5500d614c887701c60a5c15e81ff083a005412380291a4a203410e836b068200d46058a95179a22647c98bbb16860124084858b100e05b42d588d9048604fc78288ff01a6119c49c834105c237e445c85bd046228222d5ca49128a286a2c5c10900fe3d343028e4f135626cc4c788df127a17cc2f8813f193a16f40d9858b097a1c1a01ac2471a4a08741a082bd03fe0054170802901c6203411c85ab101e3aac886899b0e8224dc5d880351b7116ae43b88991f2616ac3a08b368b572264692821d0472091c1a0829901c6)) (q (ReplayFast.packedGroup 6 0x351432745438eda0d5c2a4862707960bc417788c913861a248b480930fee09e42a188d58f6e1f5a344c7ab20a1191e071826d06ae0c3c11090590bea121429c85490eda191c1e582f105de1a24464c17b01d6173420a86fe8d13219c1da884b06ae0c3c110905905e6162c2a4935f0766414430a8c5122d2268419b8279045e0f6472082c88c8f41641ab8d531a0245a44e18607889e1c3a2fac0e304da1db440183cb05c60d9c1d68dd70bdf014c111835714fe139a26fc4df1339038e37a85df01c60a0640183ca823f0de43dc8c7c81c71bd446485df01c6162c1da86590d51038e3b685390ee21dcc37a85df1192038c08f828086f31a34344808c86ef0cfc1a68fc106550db62ce8747187e119a140c3b50ee61b8c2c582810ea20a644b389b90d5218042f842998aaa1aa2140c58b0a9207c4354420984d608f445d41f3869a0caa0f8c5550c02259c62c89b907820f0c10485f0823f07c429c40fd81fe047c07e41f18dea0ed4371836b030e0b8c1b387e70ace162c2a48871075a41641ab8053105a16cc35485ff034222bc32389ab00ea36841138339240603fc6c980fd86ee10aa071c8c90dea177c29c876d076621c440183cb11f2038c4168e9105be07c40c382e306ce440c1ab80fc83e31bd41d985df10e21db429c88c911f2038c4168e9105be17fc40183cb0d5216cc1da87730ee21b8c2c5854903e20d9c88180fd06ae147c1df81f3107a29245238949131e27ec14c89670eb217ba0f9c2df10e21db43cd87d883e31bd42ef88710eda14e446488f901c620b42ff83b310060f2c35485b3076a1dcc3b8854903e60e342e781f10f461d4c46a88a710ba26fc0ad8951070907c62a4880307960e342f582f310e220b474882df0bfe1aa42d98539076a1b8c14081f1129a25244ff8a470ed212f442e883c85031aa4135836d110a31620f8c3cb0a7207c425e8c5b140227fc4c68a4b0bea0dbc41e41f18a9217ac2e783cb0a721bd442e838502ba056c37582ab050207c444283b118b64e4c2f841f390e21db44168e9105be17fc40183cb0d5216cc1da87730ee21b8c2c5854904ae167410b8379060224bc49489ff1942259414c84bd0eb207ca1bcc33f08160ee448042578f461d4c46a938103e5038e40183cb0d5216cc1da87730ee2162c2a48389075a0d9c17183790f461d4c0f9894f131a038c2ce41f387060df40ac885c81c7085c3a887530f4a1e8c17187730ee21b8c46a86070bd2173c42e86fd01c6056c4a58123125a22fc12b81f286f30ecc1bc855b0856241e2d1890588ce17e63a3859c86f30ed43b987710a920b8c371890124be259c1e083c3131a27f414a89410ed20de42fc4901907a3164523856112920dfc55a837c91f3236415e48f7830e31ca475d3e521c1236639d859c8bdf1f9c2f7838485331da42f8826b0ac20a6246ac7a30f4a1d442fa815b02b22722071c75301c6229a464c6f50ffa177a457c98f115e12fc2f848af931e266c26282ef115510be1b090b306ae219c01e842e915b0f6c45787c18f8222b439648af900a1ff445788c7803a1b1245bc865254d22be10e876d0f6a272c3968c7d04921c3c046842900863512456c52d215921a63cd8d4a87bf33146ae40c3931e4c0450b82ed0762030a1eec10b0e3d091637886ef196a263c6ff8de70976131405b8806843b0f745ba836710d208741ef8f1b06cd08761ef83dd16ea0d9c14b8a2519f2091440288090ffa2ca45bf821d10a63adc519876d115a2db4891873d16f122b64028b7b052e3cfc6ae8b791f8e2dba122c3dd052e20145bd82451e8d0f7e1ee8b7506ce0f7c434c8531e8d0f7e1ee836707be21a43f788af06ce20048eb8b4c90d30f7c1ee88ad10ce0f6c1b383610fde0cfc19b833b1ee10f7e14b83dd100a2dec456886707b62dd41b38a25145628b467c89f313b21ff45bf821d1d6e3294519876d071209144228b790dd220ac32983de90570f6c90f90b3011a1e6c093811325d616b21efc86707b61abc359853503a64524207808d05be044c9f58710848b2dd41b38a7116e209141bd43dd969a0d9c1ee88690e921cfc5b68b790a9e20aa1eec3dd07be0d9c5a687490e7e2db40978b78915f0cfc04f83db115a4be419b48ad87b6219c4028b7b06ce29c414b809d0f76225c15f92a70ca614b45b887fd16ea2dfc429837b0fde1cb408b88998e7e2de21bdc8530ab628941bd8775216d225e3dd90b2912b10ac28f83cb0d1e156c4d84131876610ac2ad86690b1618046f38d7f24a626742308cad02621e6c41e481185c649ca34ec24916110b366c982cd203907fe3f181fe8a5319a429441ab90a606aa1a2c0230689030e3f380c287cf197c1f340d98fca03622f1c5e30d39193e2f188108c93178c32746478bc6192200fc5e3003d00862f1802089b3178c32344d78bc6135a269c5e309a505de2f184d882e3178c0bb407f82e201fa0b5c16b00fd133e267807e8c6718cc03f46378c6e01fa0b3c16700fd132e265807e8d1b1a3403f467d8cfa01fa33cc67900fd19de33b807e8c6318c403f462f8c5e01fa316c62d00fd18ae315807e8d131a2403f44c9899201fa405c80b00fd07fe3f281fe910700ac4a944fb8c164cfa02bc4fb00ad1e5e17188ea8a53156c3cb434586b214a2114c34504510cbe1a1832e90f3008c5794625813a) (ReplayFast.packedGroup 6 0x494c4ce875512ca23242f887808a6b162c30a86010d5212121bbc1250766162c14883770c2a126e401848486ef038c136876d0e1e10c409283b30ade26744178697024a0ecc01d858b0c4e19642aa88c90a71043e0f880e30a7200ec092837707960ecc148810e86f3194c34683790d5e485429a86a0823f35dc08f8d78821f162c20a810f105e1a5c1d9858b119226744e988cb0766162c6d3832b124a119c2b7849b0d5d043e41786970766162c2a4842b0592154c08788c9133a274c4658de7114617043578cd1106e278c29e84910e9e39a2465c76d0bfe18546d18484919332b4491874f106d0dde2ce80e304da07c409283b30a7220bc01d858b0eda017c2e587811c36155432c86010e1e082c21883770856379c45dd253133a1d547f343778b16180432c855506ee147c2b79253077e26743a7892680d3113c03448af93ba0caa1bbd3ab1f860ddc01b832a9147162c2a4842b059224623f2c6c90066262489047818d52172a0f8c1f1079620bc34b81f1079614e415e8125076600ec2c582911f06105632c8626868b10ac164919e85231554313425b86161c42104c51f0b3a0cfc1a3809f065627b434a41f18b3a14e415e86e9002a04941d9803b0b1615240f882910a3e0efc11c86a9090a16f430a8f6f1c9a30ac66d8393149e096c2e6820910e90a4629c858b007604941d982bd002a16740f886a9068907c637485490aaa196430089670fd231640f889b907860f041488289098a17c40ae84bf097a08cc45d8032868b167441780e304da1db42e283570e1e0bc42338455089a42549db89c285e31d0415e412581c609b43b68345082a049417846899386116431992b70b0a1a244c146ad88ce19463a0859c824b1c441e5882f024a08842e241259c6e1eac1e585bd105e162c092842b0b8a4d7c4528093212a3c248e29059067e0cac711851e824b38dc387865114b2500c0924651825a31947ad8e371a72171430180ed26bd049652c81250132033c2bd864f06f2169a20ac0e304da1db420a812d0f561c448438e370b2a181e63282c31eb60814328860714b1081638892ad040a4a5c03b8165070d194669c86030c0f02640b781c5070d180e90a86a12185165609687ab1c6e16543878711025a180c88d930f1a71180e04e87b70fe516568438711079e2b3c43c81c5070e05bc0b49215254601dc39685211545105607184148a6f08e4913419b8566066a20ac2bd04da1db4177434581c6147413642f1857a0bbe2ce82cd9aba099e3a08466836320241e5410f89d213bc2768a7b1a2e379a05ac0630f0100ee3f387e501c609b42c585390a9202d409986030766181c1e5818705e20ba41718367007612143bb87750c2a043c0d8842b059222bc4d589d5148e3d5407f8d45076a172c32841b18b16121430a82e306ce0d741b0901d076a172c1dc8659119220ea087c48507660a5c2e58297076a162c30a82e306ce0d7417482f102661f9c3f28537119226ac4ea8ed901fa3acc087901d059a0de46c98e8b0772228c80882bc821f1f9c21582c904ce165201dc18707960b8c1b3835d05de0ba417883b30266162c2a483ad2226014c01d80d1044215a420a844f0e3e0d14467842b05921aa43f386011bfe267402d8965201217cc0d8810e8c0f1ab428f82e106ce038c13680b506c60e743b684dd0ad2181c34a46ad8d5a189a464c7e70fca292452389a119f214dc2b8882105f20d9a356c8030b16180c1d98601016a3b24164842b063204cc3f387e50a92121440483b50b961c244d589d5148e02fc804865193c63acc57c88ca8c0702d43f380e304da162c29c85490eda194446486ad23360d9c17082e505ce147c764842b0592200c24288090eee181430148c98ca2038c13680b50c4e1ab61e5818705c60d741b389bd01ea2ada328c0b50ca218cc31383cb030e408c17183668ca302d4071826d0eda19441e5818705c60d7446483668ca317fc05a87e701c609b429c85490eda466c1b382e105ca0b9c28f8ec908560b24401848510121ddc301c5cb1aba180c23385cd07621bfc2f88ae711fd02d605a81870c4e02d428f81871006038c13686510a7212142c586050eea1ddc170836705da0bac17487e70a921db440483b50b9619649af817b076222442f88a191041194607180b50a3e0b840c387e704da162c2a4876d0766200c24286151012189c1da85cb0cb208bc4d08d908beb196411745438a961ab205ac5390bea12143bb831906561f9c2c585490a8617fc328836705c60b9417383cb1012189c1da85cb0cb2180c1d885f1131e275452390971d6602d441d46518a8617d4071826d0eda0d5c32888c99e124d7a328c6510c8f146427345438bea121419587e701c609b42c585390a92191c1b3854307120e741d4909507560f2c4f682f105de119c46485cb11f20ecc30a8821147626842b8856f01b610cc34548f988b22aec57248c986ae219c4568a630676093c1208ae51c85191e29c84850eee0cac3f3858b0a920b8c17282e7079620243138697076a181432c8603076217c44c7898d13aa291c51f8837212e16fa301c4850fce34441cb8a350c062594a0445438bea1214071826d0a720d5c82c830f0442191c19d8543119245a447c8d010332193c1ed840c91f3270c4f6844f20a241842ec81270b422572464c3571aa6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c437f80b70ae908f60d383bf0a921fa44b3895114920b443a9823d18b10b461df838506fa060440b84470b9908f64b38a490fd22544491899d0cfa1dd43bb83b30a921d4c13582691856205c40a8ea1047a11cc23392530ae210cc0bf80b70d1506d609283cb0a3e0ed41df8539016a12143ba8777030e009401d869f057a00543748f6f142e316449187e9102e20544f78a47133a2544750837d036a09a411e85890cea145c39482390b3908f61d98549085619c448a85e902fe15c2092c0b5090a177c01d887b030e00941d9851f0eda154c2158677047a0dfc53082d10982456c09242d18cee0dfc0c3851f2256049615e867707960ed41df887b07661c4416881ed06560bfc3168d470bfa0ffc20280fb024a0c441b342ff877e01dc2ce82ff15dd0b4643d84f900ee0b7c91a87d905a242a21bfc87b0e1e3a9463f81e509f235dc22d423d807600941d98553085619dc3f180b5090a177c43d8187079614e42a4876d02f607ac318920f0b9a1b642a788750b7608f43878c7f22560d0e0b385fc847b14e4135851f076a0efc15e8015047a0d0c2fe815709420e142d6894b08c21eba1a1c4b322561da438a89fd041622fa17fc93700a222941b342898b5a16942dd80ff06560d0c19341258796055c0b98d650b4e252c2dd892d1e6e0caa05ac03b030e0f2c01283b30a3e14e405a826d0d1e1aa4144855502490a261df8234824b259c52487e912a21dcc3b888130d3e1524092838506fa06040ad85cf0bd2294c42d87fd088e0ed2092c8130d3e049411ac7fd076904963a982fe816b204c01d8187079600941d9851f0d3e14e42a4876d0dea1ff435483b50aaa0efc1de8235065607b414480b509b613bc2768ae3101e0d8c1b381250eae0bfe4b38c59149219bc33682fe824b0efc2aa8453070a0574710854918560dfc42d89fd024a2942229c94b129a25244d089ff148e15d406b837e85131db4141829305123a341be858f1292194c60f42358796147c01d87fd076a0efc3b688130d521bd40c38025076614e42a48235016a0a0c14982891d1a0df49c8894b06ce24b441242358eda00ec1de83cb0a3e1ff41da80250766204c35485550d3e14e427784ed0b3a38841a383bf0aaa152441e8c2b0cde19b442d8a5114ae1bac11a8f0f136224dc37786f1196a1ec406a8574877b1e6c6d2437f8a9230ac7ff885b0dde1bc437f8a5085ff1d4c1348c2b0dd6294442d40b58aaa02d43068159033e252c4dc83850eb217da0e3c6f11085067e2aa900b12ce1bc43ab875511564e52092d00b021e259a08ac94b14920dfc1be815b02b21d4c13485cf107a19b4375410f8de21bfa012c76d024a1c3c092810f08ce147c01d85390a921db422c80a3090a1ddc3ba81150b5e171c215832b0212067c1c49087212a0f2c0c3836700a20d0c49b89ab231e312c58e82ff076a0ef414b8e510ab6009415e81af0ad9067e23385c7065616bc21585790af6116428f8549033e0b7c2ce8077068e01240bd81eb034a17a447681c7076a394417841c782f6147c084869f0a6a31fc0d3816703b63e8a0cfc10910f63bec3ec87e11cda1b0c369840f0826176c16182d1067e0ed41e5808d231e071c49d8acd0bf90456092803b021e1db40cf8114880721ec16f82dd1d6201dc9c181eb0db104562e0845110f61c4463f81e5080618f4758857d26be0b7c9568a9b082604541b4440398fe079404c887b0db21b7c80293fd0f9e42c412bcccd0e61067e29c803b024a116405184850eea1ddc087851f0a921db41c49087212a0f2c0c3836700a2291c0cf82570fc61ba437786f10e9e1d5c3aa82bd115639441c183b5129e30ac4c688150bed067e22c862b0b02067c388425788ce1db412b83b51ca214d212bc4590146121484a8367210e0f2c0288a47126e061c1c4851f0a92095c3298669085639e428f809f110d095e1df87750eee240455c881504ad0496087851f00761db42ef868f0ffa18ec9cc8803076a1aa41e58187077e0c1c57183ad065615341b38343198210ac2d7845d0afe100c2968cef1a161ee488a410f80761db42e1810f0bbe18ec2bf845315c5043e86b803a81c7162c1d986010aaa0af42a4842b0592177492982851372248c1a084c5133a123c2b8844302fe2b6201dc10f076a16cc29c80e3007604943b6826d057a1ba440c484193da229486e48198b160a5c1d98601052e1554290870e8fb718042aa8c6e8f8327741b3434185920d02348c867057e0f941b886911082452416e842f0aa201cc87488ea8683119c1a0842a8f034f4435643e5a43e225c1f2465182b2056c52245c18a6a119a2d9c0e304da1db46ae8467024a14d632882bc86b30d643fd88188a4310c49294377852e18042aa865306e213142f882950556056c4a0412581c609b408783b50eda0ddc38889cb0f6a1c3c39685350a42049229acaa327d50dde071826d021e0ed43b682f3115a1c444e587b50e1e0884862824d0e5a1f0494987db024b128c7ad410f81c609b43b6810f06ce4b8409241f1a66a1c3a092c0e3007614e409283b303e2043c1b383770a6a1db4136882f0e1e10c42d98781059217023c0c70f18ca39b4327811f0d2e11fc35b8d7b0c061a3403f85fc8d2f34e494481270fed16ce136876d0e1e10c429a85b30d52155445d856e8b8320bc21585531bce) (ReplayFast.packedGroup 6 0x5c41b383ad092642542ef8a7f040f21ec36d81c787fe1f820b8c42b0712032c012803b0eda05c41e590870746177c2ce81c70656019c06e834d0bfe13fc6d489a7113a4c2c38b41c790f602940f68d1b0323099c15e417185e60e2401293e5019600ec43d836b05c6482449481c702e20cac0f6835d27b6438c16f808d076e046c0c881d0838f0e2443d8c690a9a18fc36d81ed065605c6382859c819700ec012876d0196177c3478170838b4f94207417190f6071467783d705ba05c4571854d0fc107163fe81c50656200c1e586a904da21ec215855b038e4f942f1859d03ca0734691833706ce0cfc1719209042e24a41808e2707124e641d941c78656200c1e5887b0a8e14c418f859d272220b41b383892412085c1a68c70838b200c1e586a90ca621ec9ce81ed06ba3a2c1b3880f21c60b8c677808d0856217c19b80ff0901027643d8cef07ae0b740b88ae3105a153404e80cd0b3e0cd41fd88fc82e31b04414840e807321ec2a789ed0fc200e457140cb804a1db401d887b036a032c15e8171011a0b743f0854f0d5906d62a3898682e30af443d86872066130435640cb90f631fc6e681e5039a337474f818d0e2102d643d80b527ca151c36d83f51df502d605a887b019602342a3920f00ee0b7c77d40cb90f60794207840d0db607442ce854f0f9e0cc4233872f05e102d61e5887b016a05c40f280cb081e1b6c1da87cf116d05c604681710a8e483a065c87b105a12140f2840f081a1b6c36c82df067e0d5c2a7807706ce119c4ee8051076626ac2d78e37085642c40b18b211bf60af205ac87b016a07940b38444816b21ec0468547241e01dc0b985fb0a7e1edc733406780ce189a04ec87b0a120cda033c76d1b4600942ef803b00ce421c2a68da3016a0d9c242887b065616741a6809d0196033467786db0daa074c2db85af08ce0ecc02480dd2635033616e82cf0fb9032e843854d079e21ec83f833d07f623f42cf86da813b421c43d809d05ba351a04ed0870a9a21ec04e86db03ca0ffc0da409da10e0f3c43d8d4707f2354c55881cd18fd019e01d80250eda368c2ef80b506ce0f3c43d832b0196103c20581eb03ca0cfc2ce809d003e0e1c138827300ce01dc02489ed08cd02761e7887b081e07940f581b50fb2027458282cb067a0e1c010c021019906d643d8efb0119032e01d80250eda368c2ef80cb05ba0f3c0da808d02ca0e1c0e28710836b21ec2a38987241d032e05a8367065616741a682dd05be0f3c43d80770a9a27b423380490196019c1c3801f03924f3a033c32b038a081c5728715067a0ecc21880ff01ba155403340cb844a1c4205ac3cf10f60d5c1ce8d011a6210342058311044608840f282dd04fa0e1c31380210195009605a80250c4d06062a386790db504961b4840c822b1bbc0e34025816a009424d40c3a3820232012c0250766155405a836b0a3e00ec29c85490eda00743bb860b022a0ed42ce887b036a1734695812503d6079463f82bd0472030c4f78d2f0e821184233854f0fc20c8c16f8af4824b14e428f8025016a0dac1d98555003a1ddc3058115076a06d42a485cd1a5600ec3b6820918fe069c0928cb5131e4c040c0832b047a10ac33485f30be2057c3aa8e06847b1f0c63f4181876615240c0890308cd049601d869f036a14e43ba85490eee17a4476851f004a02d41d9801d022a0ed42ce85cd1a561db4092820918fe069c0ed83d311ae26ac523823d08ce0b442158d7727fa1f0c195834700923dd40a0836701fe289c1dec16f03a10b462aa8669107a269412dc3c50dd508f601d8539004a02d41d9801d0eee04540da85490b9a34ac3b682090e32234c4db876f091e1d2a0c0c87b0a9e1f8416f8c7f026606041e9908700ee10340b2836904b6376c0de42098a72147c1b585550c160ed42ce887b0a920af41de82390186421c4f791c11a5e1d04233820909821f14298852523ce16dc195842b0cd23be20dac1150076167401283b30c1600742aa80b50a3e1db40bd81b5047a01dc16883bd8a9a0af443d859d0fc21f5c16e9033011a14c429784f906ff0c8c13342d18a9a21ec2ce83b303a607940f6832b009e0d1c06d82d108aa13043f0814505ba14bc046423d90f60ecc2aa807505be08f40e981ed06560d1c06d82d105ff153c3f042d186560ecca058466847b21ec90290a8836b05ec01d887b016a1db463f81e5036a174c03b41b5807600743b68180833f037c278418198fe079404c887b0e221c3c4f68ccd089e13e49fe8f80824b00ec43d85390a921db43cd801518fe1f643eb81a705be1534453807702f6173208ac809016b00941d9851f007614e42a4876d0796061c05a8485022a0a5c728860b0aaa0af4374869912d227bc4c6812507660a5c2aa859d04721ca43a0846108ce153c2908322824b1e7c3d087510ca2427208ac539016a12143ba8777030e0f2c01283b30a3e15241da83bf024a182c0cf8a49022a205c1c98c2b157234a42e687a50cde1baa092c3b5016a12142ef81870796009428f803b0a721db409281b518fe08f437786f10e9e1d5c3b68c7f0cfa07940d383bf0eea1ddc43d83b30a9206041688c2b129620544d082ff01a2210c1b388a50e1e13e484a80770c62059c0d242ff876623342ba4181876615243b68a49148e26844a4838506fa060440d870f0b9a)) (q (ReplayFast.packedGroup 6 0xcd632b8334898719642aa8a25144628b42528cb5131e32b444689d90a1215bc2f889e31dd2106426140078fce372c00345098c26188227fcb550e7e2f32278c55519c2180471044ef8e7e2d6a26fc73f16a9136e5128a23195a30bc443800d01fe04cc04b44338f9a29c217dc9e9196a266c17d870a80eb10ec21980750b9d132e2aa8cb50642263c7b685731c7a12ec1c58114896715543069284894316a423842b58f36130415a449b9c522dda237c6091085117633685110be1114e33b85a4888f19f404644458ce6043481b408785ca021a20fcb2117b1003e007841f111510f60458f44885b1d0c5b64405966a393c5cf440198ee0fee55e88370cb22f621fbc6550cb22f921facb991c9e2f92152cce11efe2f6213bcc2d0f2203dc13b82a506290fbe265809287db1ce415e43a383da171c03e439f82c2458c9ed41bb837626b21bfc24902550cd632d86fc84671524379823312ee1ca43a0846e85470ecc2aa874d004a1524490896718b227fc4dc83c30ec6091c3068592843f147c47b83ca838b0714151821f0b390a8e746879310de41d210fc54f05e1071610f8e8d0f26386c14e82a30389087e19a82bd1d1a1e4c31d886f06fe386c387821f0c461adc69c437f90060f2c28f83bf030e0cd415e862f0c760ecc2aa8e8d0f2621bc3a6826d0d1e259c524859d0e8e119c2a78ea50fae10ac3cd9388867b069c12343358e320cc615e86ad057a167419a878b06610cd62ce803906631cec13642f188ce1d1c136401f873a0e1c00f862685a311fc69c42cf80ee4714188841d08590b2e3058c9e83330664662429990160092134c9ff19421d843b1864d0a2609a433a427d8a4a2c0a139d3730c4d09c631383ca848320341e5423d821a042c01941e192ee10842cd4173998a079c1d082d882e30e7c1d090b882cf0e242008deb104105662dd9364808b288c65686590c0a0112089c1e1242903364048bac80d318340ac84df0add008e011939100d22b8a065d195048100060008574817f2c8421540b58cd2469a03ad2671165019e03a80710c9100ee13685a91209009601d80bf0766019c75882df004a18ec2ef863d0eda07141518ad080cf00ec033887b0eda02d4571882d0a9a071a05ac76d0076019c0f28c7f017e08f41d94067817e0ecc065803b10f63ee40339021004a14e43b686db0db2163c24985470b5e177c9f280b502e21ba415e871110f2063205ac87b0db6151c9f2854d1f720cac20782dd016902fe065803b10f600943b6856702e602fc4168485019a1b6c249854d0a8e0d9c9f2840f081a0b7c16e833f06ba01dc046832b00ce192c1e5812713ba059c0e840cd82e61db401d887b017e20b42ef80cb004a07940f68067079631fc06683db07ae0fd485440cd83d6159c08983670926270c06689ed0bad044e29c82bd0dd207b419581d310f620b42428051071e235c2ce8f7508ce044c2158553053102fe0b9803b004a1db405f82099d1a0b7c0e2c87b0fc23bec36881c4817f17fc0b98567019600ec43d80250eda177c24280bf04e6394463f93e5076a0794207840d05be0cfc1ae835703460cac1b380dd041210ac3348da913ba01744ce83cb08c225946fd84c502ae06f2104c1e510f616a40938d791d3e35ec0c68716817f02fc2e041a38c5a18c403b40bf857a12142ef8173019600ec43d80250a721db42a784c123ce1f84195804f05ba044c21581a30d9e02fc9f287c5081a0a5c404803d067e1f041e540bfa3ce0cac3cd876d0a9e1ba424287750eee17fc2a48507112e14bc1da832304fa10c40bd86311bce17342f48669133a34ac656805b12ca20f433580bf098a21b40af41a3895e14bc831411390f6153c3f082dd23ce013c26081130b6e22d20b9c1730076482c2ef876d04e105ce01281a30ace032c01d887b0eda08240b985a914b20f640f281270db6337474f8d790a9a063481841738412068c065803b10f600943b6811302e60f5c1f690a882e700940d1803b10f61db40b987d70fb2151c16e83f90483281404641738eda00ec01281a3041216740658113057a21ec819817305ba1f842a7826682e7068c065802500761db40468fc300ce05ca089c87b07b600d490f87110482044a066c87b06ce0d5c249918d23e60334120417387960cac29c82bd0dd216741c4887b112e151c90786db07de0fec1ff8337222205cc29585fd0aaa0a641b383ad0c9d0a6606e834d102108260d180cb007621ec3b685df04da0e8c1d68c690b1e0f2c1b3854d03ca07b41f786d506560fdc2db80dd242a119c15e82990879068e065803b0eda08242a382070eda00ec10481a304e60af413ec54710f63bec3eb82df0a5e167403b84ff06fd09ce01d854710f61db446a42098ace032c012803b0a721db40b8868f0dd20af4104827183461c4428c8ce2841321ec63f81e51d16192a0b8c42b0412154c0b8420980760ecc10483ad212a0eac1d485df0c7223e2104c3b30eda00ec104863b1d621a8c2ef4209876609cc3b6803b004a032c104887b204209c457185df047a1c4443c82a3044909c69f2887b0a9a43a436d83f704e2079490a4273819600ec43d9087073e18e467a806684e34f9443d83f718d21e9c3e2854d0b1e03341fd8334847b0af401d85df21ae1ab2104d3e510f642b42dc85c082e3032c012803b0eda) (ReplayFast.packedGroup 6 0x61c1e59103066a0cfc19583bf1982083e21582018e761d1c15e85a308cd04c605e8037075a041c3fe8803066a440c19f86bf0262057432c885104022a0c5a842018cb221445418f2c82bb0df45a7413197ea2d6c5c68bf91746098c59f86e305d20efc6608bd90b463fa205ec7ff0ffa1aa405e83b5017a041c40181870796162c32c82a30a3e0efc29c815d006e0eb4438878b1c3620b438781f1044210c46bd82d1026105763ff87fd017a1a3c29c826d076a02f41d9858b0b3a041c28f85490d52200c30085550cb2061c1e5821f12ce24843d287a3137212ec14a85930be217cc25f815d02b600cc1078231040102f63fe88030d52041c1e4878b017a2d6c5b38b4f16aa2d441df88cd09e102f64388037075a0f243c5882d0bfe041c35480bd17fe2f5439f8c111c3607c43878221086235ec69c82d108c20fdc6bf8be4817b0f24083803710061ffc35480bd0692132c42886591506183453c846e899721c41d6878b105a17fc40186a917922e8c13185551c3607c43878221044614642188d7b238a15bc1688b3f133a2f64617918e817b21c41d6878b105a200c3548b8d170e2e0c42886590e7e1d2445287110a322e445c2822109ce34e4168833f08c202f21e4c10710061ffc35483c916ba2d6c5b38b61169e2d545a888510cb21b8c2aa8a7287930df41a4874507910df63a28b8e806f1ff401b851d06f900de3ff803706ce0ed41be858b020e027c347826d0a3e0b842ce86a90cb2200c1e583bf0e760af43a384670b4610ac44a855b045a333c62c437d8ffa1ffc01b83b50b720ecc1b381070a3e0b842c58549013e14e440183cb077e1e2c35486010aaa196470d870f041610c4929856f09961bbc378899d148e32844b2837d10790a8e15185388b731ff43ff8037076a09b41d98367020e147c2c5859d0a92027c29c868f10060f2c35483bf05c218042aa865924a625a44b389b10e3a32fc118838d07163484017423591322d3201bc2350a3a00da131cfcf16b500de40182630ca21ff42dc8263046a1ffc3c58803020e2ca4354809f0cb6386c387820b08622a945b38bd5182e2ebc3008555006e494c2b78b4b0dde1bc44ce89a70e92259444e8bc31f7e3ff49e9892507620fdc44045b984c6200c35487ff020e027c32c885121421834219846f816e2e72131c2350ffe21c43c58803020e2ca4354809f16b62e345ba8bc917f22e8c39f8bf704c61c3c5ff843108de24dc4d58c790e9208b45db873308fe11847698bd888df155465a832126023f442b9856f1f7e11ba11ac107013e1ff43548803079218bc11a836c879316e46044235900618bc3fe86bf214208d21a7cbcb0e8a2d5205bc8510cb21fbc5118cad106e1e8c4f18ce1144a263c300855521260f2426285f1094a4c0405b84bf1411041e4388107075a17bc1a7859d0bf609b49f2874708ce011c30945ef820e0eb4438834f020e0d5c19a90770bde11c22fdc35700a60eb443891f308160b7c6d045ef86ae112c023869d015d0d3e3c585ef10590cd61d6887122063c245594107820e147408386a9066a0d3c215855b05920d9c3c5880307960b8c2c587ff0a720ecc300870f0ffa10c41da813124a6379c6bf83c307821bbc378899d12ca131422e815d00650d3e083851d066a162c08386a90ffa0ed432c836710060f2c17187ff0a721934151c2bd002a1ba41514335820e200c19a834f0bf6194610e836c8bf7041c28e8dd3020e0cd41a788030d52145c3288e1b04161ff42fd8b6702422f543008cbb0e922d2c2258bc28bf7374c8508b9f0bf62e72328c34f10061ff432d434f8f16200c5ad8b7524020d3c39f8bf70a3a386c3878bc9041610c43a48bb7089645ec59f89a7113a389a19ac8030ffa194419a836d86da2e0219ac651020e147433841238ac2158c38f871b07620cd409146718ffa200c326865b8cb619b67ec8b668cb7428432bcb510e7e2e9a328c1070a3a2d6c7e7864d90e2296470d83d9024e3a7c112818d1d1601c457480968c7f2e045ba836d96d6214409c41079006041c3fe862f06da37b2317cbf50c471d145ad436d90a204e479742358e8a2d42083c7ff06ce09b434782350b161aa408382810b3a0b8c309890707661f6c1b6832a8c431d1c23346138e760af2083c2810d5210ac2ad858b0cb21ffc29c859d004a0b8c7b6925f1356263439d8295057a1d1c233842b0a92112c1958ed11d76041a306cb9317f22a1c5d445fb8cbe214446e87ef08c237820cdc42b0656042417083b301ba154c4cd87e9210a144c4d5889d03760efc0d7803106060a1c0cd45f78cd212022efc9f9200a025a2dccbf5171e2a3c5d245b38586103a2d6cb4f0b3f1cfc5c8459b86c6079c07881548afb11440b545798de21e5a030ceb30d5e1acc29e80610fe115d61a8902c8ae34f94065456da7ca46da29ac1a7000913865c684e1167d136e2c48a23195a2a0c61583bf0ca6136a295d1d7022d12ce3348fd31f1620f2063c2e90aaa057408080d5018d0e161718669196a0c844a4898f1eda4d1c2598fbf09761bc444085e9115612f43af886d07090df63ad875d11020e2c1be452596de154c5b845178aaa3bb217ecb6f16e219a417e4513a50e1d8a21ac555196a15c42b78d21131e144c21a88828a27155465a898f1a4215c438183b111ca281a288c4610645))) (q (q (ReplayFast.packedGroup 6 0x19dc23941dd8942009a0bac743166d028e3a18bc080bb1d0c5bb4027804e027c02e826d06ce0ecc19583b50856147c05181750b39066e1d085b282eb00241708485042e226c305880a81470b841d9842b0aa60cac13680250a721a3c0cd899b210a20d483d405d8012009c04f871900ba028c5ea8b3917a62f145c3884d02121fbc511805b1fa6202a051c0090146009c04f81dd1522301c0ba8c0883bb2bb40518719004e017404f80d9109a10cc3f78a25144633e4617805b10fe15940f880dd03b907c64268b3b1666218c22281ff25a5077642681c5813e1fbc5128cb51972202a083c0090d890366004906c8147002438c802700ba027c5bf8a7116ee2e045b78b710a4a2da442687ef088a288c17e880a80bb01741a7809f020e03646048c17205e2d2c5cc86e30145036600e809f109a28dc21987ef072a0e5c5128cf9146618742e780d902eb2d045ed8b8f0aa604240ee40d980722d1459d92d7166500e63f78a25064232d406e803110ea15cc06c8038820f00245cb8c0725662d2489f80a385c202f202ec009013e2dfc5388b7712fe2dec5c08b6f16622dc42928b69003a2134084886327b228dc3f79001107e289417482ed05d627ec1fe8743050e215c3b34027801221ec013848504da0d9c1d9832b076a10ac06e859d00ba1d1c3d68467008e1cb42a793e508c211e465e8c7d0fae09243df8db30086058c0f281d10ca61cd433e405d80121a3c29c83b30856154c19580dd04da12142a4887b009e16741a6874708ce153c02e87df0fae0b7c6638799020e14040a283cb08c205d4313405d90f61c643cd921507b2079402e867d0c9611940d1405d81ba0d343a382170cd232e4305899d1136017462f82e505ce215c6304027804e11c4295804f0f5a21ec2a780470e5a32f49a78c7d0fbe1f5c9f2847904921efc3b68db308be058c02181e50962074419b86bb0cfa0fe40d280d1101a028c095834f0a1e01ec5d7412b801241ba051c00916fe2e045b7807b909a4db2013c0231bda0d3c295802718061d145b040278012009c03d8c071682213406e8f6526da02763138ba480f70024371874516ca3ec442687ef146e28941ca82fb165e00e605e93d905ca0b9c01740278012231a011c13116ed002601183ad004e00243c58039154e4e42011c0270012008c05180270012008c03d863b15d5008e01380090ffe1ff43c58039004614e41da8331038a386c1d78207261e0892011c009004e1e2c01c8803013a008c32b81f1063a014c1034023804e002404e878b0072008c029812b16a61cf45af412b8012009c3c580390412014e0f88d7b0e1d008e013805303da002404e878b00721aa43ff802315c6163c47e86530b76145c18e85ad04122d845a98b5722ea2d7a029c02710e600243c5809d06d2083c416838910062ca404f86a900a62d345aa8b2f0aaa0374095420f80121e2c013887310061ff49058e8d101e0b7c0f286d10816433c1f44053804e21cc004878b00721aa43fe882d15c6014c10382098e7e1862103c02700121e2c571854d10e620b48a687e119de0ffc2c7409d8012009c3c58873013a07b41ae8e8b21c6203c04681b50b1d071e5a88749173504ae46688f4813b0024013878b013a482c104409d8012009c3c580390d521ff4439882d15c61534029809d038e163a029c54d083a081c47e81e507fe148c2f14009804e0024354812b04da167440187fd273a09dc1e583b50656014c1d983310a3e155411f842b1d4a1882095c02700121aa440187fd273a09dc1688bcb18122e945a0812b171e014e107805282572d742aa823f05022f6a029d391058a0ebc9ce805306ae0c1c9ad8da1025509de1d6863b27320ebc13b42d1804e0a041684307875a17ec24983d719de0f52168c745004e00243548517273a21cc3ff88030ffa2d9c5b08b51165e2d5c37186691b862d3c2fd83d9006d0a560848fd2841f19049ce85fb22260d5c24993e524064144925831f0f6e415a004c0090ffe0a541b3826d0d1e009c31d88030796167410b87ff004a0c1c354832b069a0b442ad820e85a30b8c3f49209113a279c18288f30e150a5601380090c7621cc23880370b864562140d0771d4a11c2098c745169900263ff800904da1a3c354853907660d9c2ce80270ffa0ed40e28131069a0cac0b08620826314e42aa859d004e07141408107842e0b8c90489290e8e389c23381610655002600486a8806f41dc238802da42a153c1f84009801200b43a2939e805b21ac004c027005a0c6404f800916ba2d845a68b550dc60b842aa874316a602f401b8b2e817b037431a4009805a1d145bb8bcb0012129a034c2c3011a07942064009804e0efc39f8c01001211c401bc5d1006d00260138873009e2d04238854f161a00245ed403783da21cc0b0854f06be3a341629074805b009c01681ed006e2d3c1ae880f02c211c201bc027005a07b43a28b8f06ba203c0b08f62805b14ac0168b5d16c22d345aa8b2f0dc6155406e86351006387a016c02d0e8a300a016c8bd004e200c295804f0e8a2a445bb8bcb174a155406e82e320ee11c43f58bdb0cd20e144d58ed31e3e118408189cf086215cc034899d134e2594904889d09761bbc0168304804f1ffc01b80bd020e21c401341078ffa1aa4098868f04da0ed401b83ad017a041c28f859d1006) (ReplayFast.packedGroup 6 0x10f20cac027032a30240d88009180e11c40ec935317e907660048c0710f603f40d585ff1d62019440e82df146a3aa4656879b242a2af44fc837317b5021e02d8cad0ab6021c0dd8f7e836300246038719004e1db400e874d08e23d240d5800917b619a42ad8c0717ea18143f784a5111a288a0cac6bf004e0654083874508e206c49a98b5a836321ec07e81ab0bfe3ac4032881d05be28d47548cad0f36485455e89f906e62d5a0cac02700121db4362874508e21bdc00e877914da3d240d58b57032a2d6a0d5c87b01fa153c83a8eb0833707ac0cd419583561fba0bac80b0039056e1df8a0d03bd021e6568087114e2af20a3ceb70c4d03f62e1816122b2013c90a847d1d52036616e808c80ff01fc0e8408780b632b42ad8f7f157a2be44d282bb087900be34780e91245009e0048087013e0c6401784850766009c2c5861506ce152406c882f052e20144048555004a14e434783cb071e208c51d8a35134232844b293b906560d8416481850b2622242f9851523b2056c15d83cc81b3002406c802f057a009c2e583b5010e027c18c83b306ce09b407e813101460d9a07ec0090dc212142c586150a920b24215855311260ab4941883b13c6135400240d9805e09b44828009010e027c01385cb005e0ed419f84850766162c30a836704da16741a6832b01b2017c51983cb1476354c12180fc810f00bc03d802f0766009c04341319d92017c1e5408783fe0024242858b0c2a0d9c1368087100a202401283cb071e208c51d892d14521672043c3670b3a09b410b80090b960ed424784850b161854136854901b200943478a33147628d451f89a9134224b465689d90e1610e421f8615010e0c142b58b24810f1f9c0438da70c2e23bc4ca81d9028d03667a4880b085614a40ba402f88e200bc06c8dd316ed03660178dd3026100be1a78009004e06c40178c070f0a43cc5fa865d203e2e945128cf9121500be01381b1091e0364004802f052e201470b81f5003a065416587370dad065614b8805101208fa017c0090b961fbc5128a23145a32d467c8321195a27640fa856510fe00bc0ca873717ee459c60888e115ee12947598f3b03de03744aa86b8805f00243f78a2519f221fc2b28cb50fce0b94173802f0e6e459c2b741f580121cdc60740d9804e06c41038297100a20242aa823f01b207d45128745203e2d6a11fc00905c648043838bad2126007417c8a36840f009c00482071e921b143a2801d11c22d6a103c0090b961fbc36287450d7e2d6c1f38b56836300245bf8b7511c2407c0048b7f043a2e0400e83e716e23d2424d403990f600e2074c2e30361028e051832a804f03a401381ff857a2364136419f872e187c0cf41dd871201a2074c02720ed012e3058626807307b487185c8804f00240138039090a0d9c1d9804b052e201440481dd0c16155401283cb0bc20e3c4f58822809700e4013804b0b3a2494178404b807201ec0ff803906ce09b40138207013e1674004851f08560ed41d984850a92002410b82e10a9e174424787ad0e9a04cc43d816123ce202c754934f0bfe194c11582d50c9205ec10786e70dca22a4008878711422624473804b01d224344d5825f127e3b4a074c553196a263c02880e909f637fa107c553214a123492942078f5a31f474587be83ff00e41d9842b0aa60d9c1368027004a1a3c0ff809f120a00242428161040e17fc1e5838f0413482492741ff80721a3c01283b306ce09b4013807b0a9e10ac2a9859d042e07fc28f82e11242313c8f3870b0ca610c42888e6883ff0024242842b0aa616740ff83cb040f21ec0b0835d014a0f3c3f687f483ff48244948a288073009c0ff8038806f142c01b41ff83ba11c20fac051223a266a0eec8650f6a20142e8854f1ade1f7c3eb93830542331c36a403980720d3a0e2c7ef1446016c6568af903ed00e623881070046374c01c80270266112c0ee8c09109a07120eec13303ba21343de41dd9ba6071605e880a82eb1eb44058fbb0e5900e601380231ba600e408340bd8fde10cc3848a24807300e4238403b8cee169a01ccded109a1fbc5128cf9096e28ca013c009004e0a5c10e8805101200e424283b3065600941e5860b01ba0e3c52188228073009c1a782971012201410e8555007214ac01d8b410e8a2cba01dc9dd1e5d00e60048c0725662d245d6835101ba0b8c31a4027804e00e401d8f4900f500ee004803907660d9c242803b0a3e0b84347826d004e241423f85b70a9e114c77a85550c16148201dc0390076009a051c34d0b3901ee233805d8bf209b201cc34f001201740ee803900f6301c6048b41251a2134578838f101a2e9203dc02700723d2402e81dd00f605d47a480a3109a4952051c0dd038901ee0048f49014500e6004805d03ba027c01c8a91180e300c6048b41171e007442680dd0fde3d9451b807b144a288c1ca839719f20c844fd8cad185e28cc45891170baa08a430d85cf114e246c41b81f5053500e602e81dd004e027c01c8c1716962e6437182e1017a155433b847324c100e604f81ff003a213421987ef146e28941ca839719f228cc717861d0cee173c239803902e907fe0048b9725662d2417080bd0aaa19dc23980a280bb00240ee809f004e2dfc5bb8b8116de21343f78a2519f201747a4842c80bb00245bf884d003a01747178b6d03e3)) (q (ReplayFast.packedGroup 6 0x2f242aa823f0c162a345128a2319f232b46178e2f1a2217347db82290ca62e3452c8ec9024e025a12dc05f004600bc5ad812d1fd108a611485d5114e209c37541938b9a173c307881c8117017c183823f16ea1fbc51280510c4e2e8a02fc30701160aec10b82870326096c13b86010fde130c02f80b684b7022c011802f046704b4108c2070e92077a0f4d30107b9064e04583070272189c0ec408b805e1c64183819301161fbc51281f9196a2f5455282911701022e3138193060e04e4011802f0e320bec1b68b9d060a29e43f788e102fa28b40f481f90eda022c4ec837914b2049c745809683270c1c011802f0f5604b43f78a2519f205f40c990870c4e3adc3b685951c6e181c38841f98c0a28b44ec8d37144632b46968659008a20dc4f184a51d66000c21e8487045d064e011802f060e04e409681c682fb060c50f86a6811728940288b8303f22ea2017c30702fa04e40178367076a0ecc2c5829b0c2a167415e82410a72009400a86e91c8e236c51d8a3d146a26844f889ff195a34840c9869b24f63ab41598665000a08cc170900a805f19b4131831f060e05f409c84ff0fde289465a8d2d004618544708d07069600bc20a822e805f289467c861510420a4c1f38cb51a0e288c65683210dea3b8c139802f17ba302c5af825b1d9217345a180dd07a24ee2017ca25196a33e430a882121b23b8c1498a23195a28b44ec8eb3094a1bd4045802f1f8e084220fc0dd06fb1cfc597434b860e04e45a8873f06f90a464be870884e71d344b584ed052215ba129c27700a22e72125ccb50c1636a4384402f944a33e4723861510420a4c5118cad145a276475984a5196a341c4fd927921b2096c10886e90f3a404450b81f9005e00142ab8981056636da108cd070c2a25ac5c984ed1bee092c2bb80dd0fe107a65ce81d907ce2e7a0bec1e9060e04e41e5858b076a0a6c406802504e500be771817d005d07e65128a2319f232b4771821083d319b418381f90fde288c65681390cae094c40681e884a70c1c09c81f90fde195c511805b0696094c5fb8bb7083e189a129c657101a1fbc511825308032eec3a48b5e84a732b439f8b6104a62d5a1a5c263046a008c22b8463060e04e40fc87ef0cae288c6178cad144a33e404587cd0c4e100402291a104b60c0417085372475022e18c808a83f308d43368307027207e418fc25f05af1cfc0ef41f980464f4416b87ef0046195c0fc880d0dea28945118a2d19f232b44ec87cd04b61a6c1808edb04961bac50186271d6e1e547088eaf09d21dfa180c73f169d096e7718c0b17220846460817d04b6173a0fcc3190fde022e3138a23195a022a0f4c30704be0c7c75682a68117338432c8605069500be46085ce8047022c017802304da009c0a3c87b0b3a0274310408b804607fa036ceb103da0e8c843807703d243b45264031879e07b41d1835d247100be0118367004e00c40368805004a162c14d82970c0a09b4100842b0ab600bc51a8823071e20241af406d8046162c14d8031052e18141b3826d004e2014012868f01d22c942ad8201085500c601183070b160a6c17e83cb088a00c452390b70c4d00c601180270536162c1da8307087e0b24215836705fa0f2c222880d0d1e14e413685490ace20ec4f188370f46051c51d8a3d146a26a449689ff12ca114c28f82e11d2e259c4e684390de61b24045855d0abe230c4c4891b0e060844018870b060201b41ca83970ece48340fc92a488a70f2c215829b063200140d986270c0a358a0a3c3070536162c17e83cb088a051a139c01504e511164068024887f008c1368027040308042ce4439914e3bcc375425b9db616fc41b88390cc6096a004c0090d21019e0048066885b0024a0243ff8012193a1fec0090c910fde00484d8830b00240c243e98012473a1ebc00927750f5600491a4879b002486443c980124cea1dbc00925990ebe0048784875b00248a34385801221521bec009248d0dce004872a86bf0024383435180121b5a19ac00924410cc600486c6863f002487e431d80124462183c0090b950c16004918485fb00242e242fb8012213a17cc00922950bde004915e85ab00248c542d1801216f2162c00913690aee0048aa0854f002460a42a180122e5a14dc00909090a1e0048b7e850300245a4427780122f4a12fc009181d08fe0048bfc842f002460e420780122f020fac00917c507be00483b683bf00245b241d980122eb20d5c009180e2fd43c28eb6819b002417180cc832b16bc229418990f61ecc3eb87d90a8e03620bad2bf00ed00de8f38161073e3ac49f2878905be148a011d0770012008c4258175180e1e144268037181105d60118175020e214c31141758046212c0138471013b170c04e40fd909a37b204ec54f01fa06ac75882a705421f7c90a81e50b31008e0838023013a365414b8805003a3adc404915c813b008c23887b510ca02562a784f480471afc0048027032a008c0ec85c50139008e01180270b4611c2011c1df032a008c38c80270ace041c0ba87430fde289467c881f103a063c2b28a2d13b2288c02d8cad13d21d145368b5716b6025457b85cf12ea062438587e30dca412a0c4c2110df60bdc462899a812b063c27587f90bd6197c4b781890129077e0ca802703b318ac07e84708363016c656855b0cd22af424e8af913c6) (ReplayFast.packedGroup 6 0x435c01d805f02c202145c0828716e2382472e4085810a085c5d78b4b13ba2f52042c517010a0b8c03c82bb04be07d41408277063a0a9c33480dd0dd24294408896718b211b41c6838b137212ec42e4079909a01e2042c1d9173e477472e407f805e008c031c5b70a9e21ec7e686d503d633bc6628cc88077189c03183b506ce0a6c01181b3005e0f2c171838f0242069c042846700fe17fc31586310766331401d842b1e3a154c06b80df05360f2c1c782e30a9202a40128539104628ec51a89a12016259c65088470af100ee0d1829b00a224dc01d86cd0d9641d203fc02f024219f403183b50366040c195807f027a06cc031829b06ce0f2c0288937076a040c195802f024201fc215918f0a3e008c042867d10f607941ec8d730db209247e5818d08a215ec9e68ad080ff19f414d83670796014449b838f05c6008c01d85af07660374181892910f602a403f81e519421b6c28f8ea10a9a0efc0ab828925fa17f201dc4070076297428f410380c6008c01781b306ce048404280230232071404c81671ca9021614d83cb071e0b8c0f8812d08560ecc04285ff00de040a042c12d03e219f4042813d90f60794325412180c60d9c1e58023036600bc090813d0c62071e6628c7e827b06cc90a806305360d9c0288937076a00bc09e832b038e147c63e808d05360d9c02889370046151c63286790856463c28f872f05521cb412485fd090605ac551822515a104f603181b3242a0a6c1b38051126e0ed4011802f0232071409e808d18fa147c0e3c94718f104f62a386790bad048690a829b0796014449b83b51a9610ac85a851f231e040e042832a80c7189c03140c390f6485406181eb0205030e43d92150186040e66287d70fb2153497740c390f618c41d081810185018e03181c717022ebc0908023036600bc43d80a9182e07dc5a58fdd17ca085c02889ab11ae0e3c552854f025a2f5481780dd11f601bc0cf8303027a204427585ff12521bbc37882151942040c3cb41f780c6008c01781b3010a3f720e3c063036600bc0f88fdc80c706cc0178063038e0a1c4268b6b004602a45bd87ef144a288c65a8cf9169a07dc096872083ef016c6568287109a161c5b88a7116de149443193b523d62be40fb885d0f4a318a0e3c287109a1a7c2c4811916621fbc5118cad185e01fc143884d16d62ca45b483bf1eae12520e2c7ab0c56171c04885810e224f24079905280c700bc03181b2823316ec08c406380c6008c044821082cf0d740f6887b030215b2044c87b0a9e011c6b7808d03ca19f436d86310346331483a40858a9e21ec8f381610cfa18c40d19215051d018e4268ccb038e213416d802301521a7c37a8cb519f227ec0288253122221fc5d49107173e22c446087ef00c618a42e781c5144628b44b988f1010a02243d28cad1a6e1c0421c8c63106e2e0c1dc82b30ca62d440b38b351a1a3dd4134416790f6479c0f6835d27b635cc20682df27d6059c3ea8710838f21346658023025a071a16dc2db03e2084203fcc650cee29649f2811f03ca049c74f807e85b7213416d8cca82334d8c08c803a85b707c40e3c051038d02a60c187830cf602a2158c2e10a6d0a0e20c880684d331ac22186ef0ed1099643d91e703da058433c867d03460b6c04641b38c4e06cc6089313076906ce0d9802f00460a0c14d854906ce0af41d983cb05c601444d589ef148e0db423382690856154c23489a5033e202c29c8025002a1ba4697851312460ac4132899d122a211c2f4426985360d9c1e58051148e24dc1c782e307660af434f8589101614e401280150dd20f4441e83dd06560374181892f04d224a21eec6770b763f9428f8c470b390f4633b829b071e0b8c2a483c1077e0f0c28f90d1065603741818811125e24a449685570ab227fc6508a3b0fca1d8c3b08823096a09ac30f879686db0a6c1c782e3057a0bec1bc842b0a7200942a986e90bba204451d80dd104612dc195428385060b9c1388097909a025a141c36d036600bc141831e86f321ec2a7878300be0bfc0f2867d05be0de2141c87b0046153c4268ccb196a33e41a58a7116de2de45b58b710a4a1fbc8f58a23195a016c57c87a903ee0a0c2c381a316f6017c0f2867d0db50de60d186da86db00bc01182fb04e2008c01782fb05ce0d2e42687ef144a014432b42fb90f619dc8f182fb0c62331217dc87b0cee478c17f82df034506ce017802321ae1704011802f21ae06cc173c25f0e7a081a0d9c023005e435c0d9884d0523304439e8bc2836700bc01190d70c4e06cc138cb7904b71cf45b641b3a1ae025e04b87ee83132ebc0288b80812f2894028808b974e1cf45cd405f8f060622017c08b00be025c1d985550b160ed432c829b0c0a0d9c0178307004605f429c802504b6391c9b990b726d60b941738a350f461e9452384bf0066259441d81b30989096e2aa8659053614e4012937305961d6c9b5409780be022c011802f0f56162c1da8659053618141b38307027205f41e58539004a421c9b990b70f361e8c3d289d5148e20ec04b842b139a33441708004812f0ee409687ab18ca4d543978551154601dc04b82c7070e05a40b29296812f0c6429a8a588117017c183813904e1017e01783070046017c5ba823f151a2ffc0458139174605f45fc825b1792025c2048bd904e7092c51240978fde)))) (q (q (q (ReplayFast.packedGroup 6 0x9bc28f40df9652037c4268fdc81bf085c17c80d281af085c17c83ac81a721340fa82811a2a0a8203cd2150e5a01e429685e280f3171c0f6887b1b8e33d403c854718ba48d2062cccd18cd02fe1b380d7079501e638880c50fa101d6011807d18ca00ec017887b00fe025c04c81e50d0601e403a83b306560a6c1b3860b13ba03741e58cb9058626846bc817d1476040c012836903ba208a03ac023005e00ec03e8097016201d47ee4079817e034a03ac023012e02c403f86f500f229c41438b6d16de213430585550fde36640908a251446062c65a8cf90e1215bc423881d11220a4c03a89030de225aa03cc023012e1a0c05881e5013201fc43d8c6500f20b0c06f8d7902fa05dc081836900d20e241d090870a9a13e409e8cc50d4904f61088121909a36b2081c1271d3e0ef205fc78d0d0602c404c8c6502b216ec6e380df08b61f249f287f30e2501e60118097016201fc108884d00f21fbc53c80bf1739034e34180b103ca21ec63285bb01be1b649f28052812f01fc43d8c65011a4a2494b8d6f0d6e3f2a03fc87b18ca1eac03f9215011a296462e872f05ba13440488369076d01fe2d7887b03ca1a0c36c85a71d6203140e5923480fb01f415e807f007600bc0118103012e1ab4050c3b3076a0d9c069854f0856156c43d82bd076a0d9c0b091e701420f4c0e4880d0a72009400a90330dd21f5c03281208143479c0b085d10a9e10ac2ad83b50cd221ec15e805f0bc614e40128015036a14b43748cc500ca12a40cb84310142291c41e83b902431fb41c3835d04c2147c170851281430a6c1d9860b196a33e40508698812f01f4017802321ae1702036d0d7012e2a6c0364103805e01f415e807f0076040c01140d386560374406829b1972267462f8555057a152429c8025002a1ba46f489230ec20e541cb82e501a5040e02a86ac817f048451240b5824e0f8419b4087882e34ba03ec66d00fe00ec017802300fa0a1c5bc873d16da040c05f407d80fe00ec01780b500fa0b9c426813d0fde2894511805b010e05240b38b2114fa092c5d84167950a04845e2408785ce21343f78a2519f234445168d3714462a6c043806d83ca21ec01883a30ba601b209ec03b016a01f4173884d027a1fbc51292af02932a545e6824b17b904f601d80b500fa0b9c03f802f0046025c42687ef144a288c5168cf91a6e3444043d125101a4abc5ee8bbb1816021c4608192812f21ec2e3803103da0e8c54d908700da47043c782df04fa023203ec0b500fe00ec017809707a601f406f82e7109a1fbc5128a2d1a6e449427f8121996a1aac65c40df8d06079443d85bb023a470c36c81d10a9a065c1fe407d8d06079443d85af00fa1b648b1934c812f02d417380b500fe00ec0178023109a025c06f87ef144a32d40908b431dfe2f32090c84d0fde289465a84df083e32e206fc87b03da0c2416e8d472409025e017887b0046025c06f41198826103c1e7836881bf16bc0b8887b142241842c0808d0586122c16e81490336308205ac0b5063d01560588054816b00bc01190d700fe00ec42680df016202d4081c02f0046213443d81030fde289467c8e2f0eda130440690328207435c26f40df909a435c02a80bf016b2a545e680b517b902fe02a805f109a435c247887b09be1fbc5128a2319f232b4717876d056a2af4042c73f16ad015643d8063017e013c02a8085210e0fe48d940bf80c616dc86b854f10f612bc6b5847b07fa023416e819a810b21ec8f381ed238233ba03fc08507960a6c1b3805113560af41da807f007600bc0818467017e0a6c028893705c60af41da80df057a0ed42d784070a3e3ebc2ce410383ca21ec1e5829b06ce014449b838f05c60af401190d701620ecc215860b00de0cac0b091e700ce07340e7859d1f5e147c1ae8645081a06840f740858cda01fc01d802f010a29c41438b7916d6040c5b7811916e2096c058c1e510f6153c05841198aaa182c42688630fde3d841568a2510ee33da081cb790046435c12d408580fe00bc01d808500f20c7a042c1e510f6076453c884d010a022c5ce854f01622e7c05ac2730fdd02c634185b70db9021601190d7011501fe03f83cb004600bc01d8367010a119c14d8051135624dc17182bd076a02c41d980b50856037e06b859d15363ebc70e851e81af0ecc457829a8163008c017803b06ce0214233829b00a226ac15e83b5017e00bc43d802300760d9c04283b5012e16bc14d838f05c60af44e0857f20c2284406884590916134c18180d7125e24a44968539004a00544ff8a3b0dd22184904408585360e3c17182bd076a435c1d9860b00be14e4012801505461ba42f6407f80fe021417340979d620b7c31e8cc51c6e1f8477d86bd0916256a042c07f04e201fc148809700ff01fc2ff803b005e008c2a790d701be02c4143805f03b20b8c10b81f50cd209dc12f8085054e1744374820e816300ec017802321ae037c28b848f00fe17fc37a810317022de45b58b7116de213433488631ec2371446e83c107860ab423580b082070d2c33640df805e008c86b807f0bfe00ec06f8c1117022ebc5ea8555042e0e3c86b8bd510f6017c60b86e91022482406e8a351696208c8f3876d199233ba06fc31f069608d203fc07f04e201fc148807f05ce01fc04b40d78f061ecc3b5827522a501fe03f802f0046) (ReplayFast.packedGroup 6 0x27fc1e5851f0a920af437480ef0d2608ec2b1856107761c7c13581d507050046037801100464f44108406f804600049e888670d0201fc2d7921f0b4a00d407c87bb057e2844281863d198a2bf201ac7c306110046011800127a2219c0088c650c4a0dc49f7808c8023008c00093d1043a20240458051144a1fbc9578350800b000410e8805052e0c644048005006a145c008829b0a9210ac0748539004a0f2c1d98051071e182c4d589d500de208c1958a3b146a200403a89a112ce2594329858b1bce1ba42f98f1f1da23484212849112661ac2008c035000a00041ed88051012219c10e8297004600443da89cb215a1cb46f892950492194c70692f91f963a2c0e181c9066e10c435b84290076063455487d701662b44068876d02f603942878ef7113d00460008005006a087418f82971012004403a865700f2277427f407986fa2d0a03ac80106ba07b401f9382806b001400083db100a2024433821d052e0d844228035017e00ec03a82e304be09dc1538281047e1ba43ed403590ce0f6c4228681006a02c41f240758076014451287ef10a6405a01dc35f060a2e7459a855524ed00be23b8eee800b00044028809043a0a5c4178023000a01d4017829b0a920af421580e90a7200941e5855b0dd20e3c4918a351252207c41186050c1e162c42c803b14a6167409d832a805f008c000821d000a01d4017831e80eb008c00083db0f6a272c856812d0e5a4a5412492c2805f008c017806da1ae0136957840080770f6c43385c70746100c9ed402f8046000410e8005002320144048297001e1fbc42984ef06a1003e512832100a224245d18ba9173e002632a837a800b0f6c402880910ce0a5c15f8845001e00143b68cc502f6002414d85490b160af40748539079618143748051071e27bc411882b147628f451a8371125a259c4ff8965055631d4077859d041a084c091400990ce0f6c42293d1001e0024173400f921e00d2004c86707b621149e88809052e00143b6800910a60d4439e8bb680131fbc7b28a25216e2e8a002d3d110ce0f6c422880900110006081803b00ea01b428b807d0046000410b83b517022f945ea8b990c1600140e08b4b22762f0c084832f134e165c46f84990ae900160008b81007601d4036851702062e645ea83b517ca01e41b5802300fa1c64017817d16ce305c002865323ce3f6a002cb67042e0b841da819f0c162a9400289ab1e3e3b443a4810b08c22f0c2a783230862379c929899d0de2259442b85f0800b182c170898f133627d408a400180f20dac081806d00ea01f438c803b00461bd4000800505360d9c19583b3085645dc28f4005800a034c4268833050e07d413b828105420b8408480dd046e378c9b78609135632d419082f707aa106c12e849f0099001628b81190fde10cc3348a251446263c656805b093a06c457c8f7f13c63f4c769800f000a07a437e400180f20dac081803b00ea01b428b807d0e3200bc01186f502fa004414d854906ce0ecc215851f004a14e4170860b0cd200040cf822b022a24dc4d58a471fa6269447f810d024a1bc411e8edd078a20f2092c60b12ce494c4dc8a3b087617cc411815f072a110208ac60b19f24c0421a83951045000614d82e1085619a4092860b0a92119c8f38001126e26ac52381150dde1bc40b3883d064e223c3d2823c82cf1bc4377842b0cd20a6c1dc8831078e0f140b38507097a178c2f881c9137626344ff8a3f0eca208c130932c82cf08f40f086f2822b0a6c305854912ce26e451d84bb10460e5c1ca861b13ee1d2a000c60b05c232d467c898f2602266c41184bb0be20e5c1ca811500020ec2092c60b1fe20b2c3ad8e3a8023145c01187190dea049415d828703ea09dc15081df054e00443a48206802319a4170848f0a9e17440b085ff041e08ac37786f1048a00444d589791da61084230845d064626e42188d9c824b04cc42687ef086602f45128a2316de2f3c5c38cf9195a30bc4608d110452064a08cc517085607d45b88b3b178a182c93b410380da01d4011807d005e040c03c887b01ae037c1ec81e5013635cc124818d0e222b440a1819b0f961cb2081c023005e01f403a806d10f6035c06f81e500f205f41ec809b13da4d3484382df00ee05940de8249040a1f2c39740e58a2e0aec14381d903ea09dc15381df05020bdc1719249133a248c1c589650dde1bc41d8888081bf485485a8c7d0e5a107404684830a5a42c436a86dd0fae067466240d790f607b41ae90e301ae026c05240d7a42a0234397872d0a8e092424187d723b63314072864480f3008c03e803b02fa0ffa036c07d00461eac03a803b005e21ec03c81e500da046406b83d3210e049206bc023005e00ec03e807500f204640368103004600bc01d807d00ea01e4036811906d204b406f87ef144a288c6568c2f01ae059c3cd81490311059e0f28099013621ec3d581590c7a059c3b68a370712104c20687d5039e483a0b3c12d1c6e1c44244825682b333140ba414993b62af46158b9e8233079404d887b025a1eac6b9817d07fe09249a685951f961f2c88d872c80db01b405483fe80f300bc43d802300fa1eac03a803b00be01e40a490870b2a331431e81eb2382046404687d5252a483a069c0d3109a0a1c17082a08293008c017803b027b017c1ff4103876a167419583cb0856)) (q (ReplayFast.packedGroup 6 0x17a01cc00106ae00e413c8127027900365168d37144630bc5128cf9196a34b42c4884d010a00340018096801b21345118cad006201140068b8c810b000442684ff1a7e0e24042400d944630bc6568a25077e003461540a38002229403b402f80020d5c1ac87fb009e260c2268477005e27b438784ab099e4254050c7d5037d027e00085af26ba1c9c85c409780762e347c48c78807700dc01d409180020d5c78489c3198a116495b8e371305022e000807506ae3c246628688810b45f482c407580020d8c2da8f8680df1fbc618918e80cb01945c4406da1f60302032c3bf05d232b46178ab91eae34a4032406b806e34fc1cd8cb880cb283433a40518dfa3f4438f403b8c0a17d201bc2f3000100c61e181fa804f3adc40e860b1791008e5c483e7170d0046305881d146a25942f940018002045c00891d703e60d9a008c001013e0044011887b067e035c0f6802721c602742e383a3153605540f180f3242a023403b854705be14fc36f806507c5008e000809f00220cfc08b803106ce0d34195802307b6200494a91b6804700c40008011013e045c1b3834d06560cfc17e8023079500c60008dd3043a0004008809f1ba614ac19f82fd16d6008e052907f21461edc94c40118046004410e8001013e01d408b8dd303e5008e000809f00222014404821d052e045c6e9834d053603a415e858b0a7200941e5832b0c0a1ba41c78361104610ac4748a3a80230004008836701460044000802300d60af2011c001013e0cfc01d80310046004421582bd06ce0a6c86b8161076617fc2a9803707960e3c0288539004a1ba410440518ba2058486b81ed00be0de408d8067029e27b48fa4037807600c486b8011004602841324031807621ec00883b506ce0a6c000809f004e09b401883cb00a2291c01b83ed08cd00de43d839f23ce00dc1dc8653002a20f201bc87b006d00ee000801106ce028c00882bd000200ec035c4670e82045a01dc03b00460044164858b057a0ed41b3829b060e000404f833f02720f2c1e781731aba0ecc30a880d0a7200541a282f51c7d00ee00882bd04da000439d81168023004411a4023804600ec1b38001013e0cfc01c80a28077008c000809f067e00e429540238002008c1b380a300460d9c000809f076a0c1c0984023800214ac000809f1d9218fc008cdd30001003e6328f3f10ce022a002c60517910006000821d00460014008800f053610ac28f80e9007601b440489cb1ca20f2c116878f00a24fac49b806b06520424195406d852e156c402853901d20af450b893700320cac158859c80330af400c86ac807710ac14d8297059200ec3da88090e5a0f2c230809680770a5c14d858b0c0a10ac2ad8805004a14e4074851f0dea0af43748a170682259c4d589b91476393c0c28823065612e41ca802901c5003e00880050002087414b8023001e00ec0fa82a10ab601b412f87b513961cb4116912308c21e3c9f5806b0502310c1c2406d852e156c0668805054e285c49b873d040e00640ef82b1050100ee0078011000a0004011803b0f6a272c728850b198a1e3c0f593eb00d60da401f9383011a02b42a38e550c7a483a035c7b50e5a142c0488143206a02f201dc00f00220014000821d100a0a5c01d806f00da2f745e68b9116862d7c30582e101ba042444d825504ba01aa036c51700da1ba4042830105c21cfc03c896916aa037465f860b1bfd01be037850316be186405ec1ed10ce153c2e881611dbe019433f840e80df4abc00cc1ed10ce153c2e8816123ce3b7c032868527060064657406d8e7e2d8201dc00f00da008a007c01100020a5c011806f001e07d413b823f0c02195416b825f0f6a272c39684611afe10c47e4400f8022000410e8805052e00ec3da88090e5a003c23087ef06620a341af809787023b4201dc0230dea000414b8805043a004401d806f0a2e001406986e9017a04cc062811908661fbc04b8009179102f628b80bd01a72f341a88096817b13bc42980bd09bd025e3059277017901be0088001052e008c03781f5047e195404b823304bd025e000821d000a0a841708297002207d42ad8805054e008c3748a171cd224dc1f4872500520e12037c011000208744028297004601bc404812d001e1fbc4298fe916b501be02680230dea000414b8805043a004401d800500de025c4048000818b214c1988373051a2cfc1708660812f003c3f7885306a20cc41af8373051a2cfc374807d8ab6370a037c029004500ee5fc8a9917be181442986550ab61fbc5128d2d19f2263c85b8e010f2a17c4271896a80230014000821d100a0a5c417802310123524008803b053614e401283cb07660e3c305807d012e01ba01dc03b018a025e00080230a16025a062c001002200ec011804d017f0a5c2a7806313da320c0f583fc807700440028001004601bc01d831e80df219c4e58f3f1aee1894062403b8002201410e8809002201bc0028297017e00ec028838f01ca289437487ef10a60dcc5e48b3f0aaa0a7a05fc001043a20240088005052e04cc05f80e501a613ba072cbcd0cba2fda069c65d09bd02fe1af80bd173901be5fc8ba90cba2f3a008c005000220bc10e8d4910ce2024402829700464f4403780110b160a6c29c8025079618141c7807d18ca022e31285db00ff0dc4856407d8536208c51a8ca1147a) (ReplayFast.packedGroup 6 0x112c1ab85a901be27b437c407390f6027407c801d146e0e2400083570d3a112c064830f0fee4d6c3fa406f800203640378805052e20bc247800900163cfc039902f00fa009c429835f06e60cc41468bf917922cfc2708dc30c1626ac3718244804f1fbc67d802680fb20143b69123003901ce000800900de3cfc06c800b100a0a5c096807310a60ebc1af837317f22cfc3718331051a01f2039c00100de2014004812d003a036400582970b461fbc5128a2319f2016c1cc81ab1d6e207403982e917f213842f28f1481b3002403780d780021ed41ab8d45216642ac0e6937f26b101be00083070012035c081800b0fde28945118a2d19f232b4617805b1a6e449407480d901ba038c0828023021601bc5ff89a317a9042e174830717ca2f648b68bdf043222e4453877c8047008c5cc41058f5a060c353878308c60b1c13d873109461a82071c3070fde2894071806f17fe30245cc8bd5079a40bc619406f80de008e0118b8c81d3000406b80090206002c23f8f4901d2352c63289ed0e664a2469c909524821f1c3e585de81d30c1c3f78a23185e289467c8009146600741eb8305235e221c074810509b5040e0778097015f000422580ef0a760d5c34e804f08fa02ba07cc00106ae1a746e48047084e11e4079c0430fed03be000835701d71a7423f80e481d32cfc7238b3881cb0004632869681af00041838009025a035c00585a30fde288c5168cad185e016c69b912501b2037407180e500de1afa072c009025a0c1c06b815c81c70c1c3f78a23185e32b45128cf917ca2f645ed8b89204e30a476c8af71a760efc7ab85e91a521bf206ec30716962cfc5998997167503661838baf166a45fc5c18b9f106e3814782879b08c2296c2c640d7800204b40588389212a28dc2a5876d003a1eb485340b18002112c1ab869d025a44240238227053a06fa056c5551b21028e00087fb1d6e32943b683891c6e15a2049c00106c6022e07a831304463c248e2935f08b24c7a036ca631a8a000407a8d8b223d0026004831e807f018c006c06d012d00260009077001a201414b8657009a022c004869f007a435c2a780bf0a2e01e401f8b5f0a062e445e68bdd05d2182c084809311ae24dc4d582b706520abc0d786b504b223c409f814101b6076a049c001052e435c05f851710ce32d42b7843113da2294387909500ee19fc763403f8a2e1cfc5b08b4f16aa2d5c37482e90c16494c08484310a224b7a004d077009a0034402829701261cfc54a8c0b17ee0d443f78a25001233e401f8bdc812741dc026800d100a0a5c5ad8a6d16c2214c3f78a25001233e45ab803f9d6e018c3b6803e81170004042800a80e72e0c2028ba2807f000445289ed00ee201414b870f0e221134110825109ae03ac13f81d705a602341b887bb08f61514299403580020d8c0f6803f0069019600083630025018e000886707b6298c6a2842f024e0afc582400d863e0034336405f8146022c031400d801a195c42690770dea019405880930a2e01cc3f78a25144632d467c8cad185e034c018814900be182c6518e2f1a7e15bc1c884ed12d61e8c0564073816203040264071800201cc03881eb07560b3a069c91115010306000849306ae021402780c100e60eac9db9323089a4f9423a84aa81830004042804f092621ec66289c309820bfc22a82dd0956118c1604093800241dc3f78a23195a02f40a4879b012607ac1d580f70c7a376c2c284510a1a04f2049c87b012611640ac40938002331495b871504463ac403b85850a9a024c28284cd07fd02f6000887b06ae124c7848cc51386116431c92b70b0a141404984c70e2a4f94186840d0816079406c40b1909a1fbc5128a231a5a32d4656805b054a0fec1df8835016202f4036804c817b025c28b92c122e2341c01d40b1971a29d401d406d80020d5c78483de80cb000483b800d0cae2134026848f00da1a7c43d90d706f2153c6658cf9014a002c3f78a23145a32b461780651a6e017c431912519464ed405e82b52342331439f8631241e194c06040a581620292036d077009a1fbc5118cad185e034c04b821900da1cfc3918c79169d034e026806308ae086403684630e7e4682066c0c5000218ac0f583ab01ee06942c28ddb0af9031628d8000817b21346318c2b10ba161c5c940b1800221ec1ab807303d618c4991818127c902960008085009e202c249887b198a270c17f84c10c5a115416e81450a0a149c3e240a38002124c1ab8f090c5633144e18459256e14141f78584814300041ab87fb0b3633144e1870f089e054204bc0850a76013c2a18001010a013c1ab909513864edc22684b1026e0284387408580020d5c420406380020d5c7848cc5138611643198d5d0bb1003600080970cae41dc02693d10146002c027800d0b6e018c2a780451ad612c404283fd0e1a0684894400d909a0032051d077009a4f4404b8657109a00e4006c00d0fdd025e0008657109a41dc37a804d05f6025c00593d10fde28945118a2d196a33e46568c2f1a6e276402f91251946029407f80a304c63b64470861510423acc05688b109da06b45a281350aed02b61c885cf12d621dc4538c62814700043c1846313da1c4422680a3044203ac15c40a5910e167c934409785f600ba042c87b0b6e153c17f84c1095e0b74160405f979a39ac8dc40458162))) (q (q (ReplayFast.packedGroup 6 0x33143c681990756139c9db905905b203ec1ec8dcd253e17f2079c0e3005e02bc23840c7818e00ba071c00100120cfc78480e301df1eac4e140e3805e032c23840df805e002419f8118818f112c23840bb85020d4c0ef407385420d240ef402f80020024039804d005e030483b40ad96ba0d4c5a040958002124c43d81ed21c6024436d862d0346425416f80ba812319e4223405782a6047418482dd082610441c490950772015c47e407f8cee21ec2d7862b032a478c5088d0b0afd00be017807e8117022c000407f800201cc004402f805e41dc006804c805f0004004802f00e73c0c005804c80632d6c1a48b8c805f0004004833f005e41dc04880311c86260c1ff8783264e0132018c085009900be83b802f0099006e5ad8353167d0026039801b00fe07d4004803103b2084442580010f6a035c150800b012a0a040848297047e393c4e589b3045a24f458e407f803600240398f3f042101ce00d82110002006c03981f500620c1c10b81d90012038c1b2807d03be0a0406f826f054101ce018801b060e002475282108063006c018821080a3000404c9123144e0884662878d14ed00c6018801b00a207d400487ef1446016c14b87b5008e1cb42308ed107d6194c11f8335217d0146004801b006201446328099066a360c03f405180123cfc018c01b0422000400d80e3001204b413b821703b20aec38c836503be0a045078a25144632b461780ef0062155405682a105f20ba403980c7260234a47ab805081df00041b2821701be08fc07782a1132e30ac43481f481df00041b280df025a03bc04b409d90f60272071c01b0255032e00083570896168c058837f009e4254213804709e603ca056c0f907fd020600083630b8e3e1a011cbb10e922d5200dc0010012006c0718135144e026408b80231fba21341ff8001003a33140f5887b075601bc0d18a270196040c54d810b01b2060404682dd081e0ee432586530fde288c656805b1076048a011c0010012006c0718135144e026438c83070fde289465a8023000a009c074876d0159008e000801b026a00240718a2701320c1c3f78a2519f2008c098881c8047000400d81350012038c5138099060e1fbc5118c2f195a28944a48cb5022e1db4387812700a610c416a802321f2034c3bb87750252048404083bf110e30ac55c83931a521e940dc89c8810300dc5ce8081173d04a60008a2701320c1c08b8129060904d600080090036038c08b806f0f56033c84a807701ee376c04c83fe824700045138099153601bc0d180cb02062f94817801d198a0eac0f5810b0c96194c622401d8e1e44ac00e40998002219c4e580d701310416000835702460f6420641038cee35dc081801d0bfa05ac66240cb81960412098c0e3003600245118c2f195a289467c83d7060a04c41e48c79185608b466741318002474440f838906ae046c093819922da0b643a483b906b62d6a029c001024e1c3c8958a2718ca1a5c6bb80531eb6180c216868d0bf9049e000806f06ae191c09341298eda1c3c895801d0bfe0f5c8cc881b024e0f241df8c2b05d244b2093c0010e1e44ac51380a10236048c82c80fb0bfa4a547068125839a1fda091c0010e1e42546c2844f214e1edc0799214823700041ab811998ca15c2050c00106ae2a6c050856d18ca16aa00ec70f00de21ec63f867d03ca007427c80768133093404c86250fa635ba067c0010f564254037807701ee376c06686370b0a0c442c0845106c605ac21b80cf18ca168434b411780de060c2568cbc806b0004285803d0f6a1a047498035243e04a208ac3b90ca642b2087c61121b5042e000887b06c602ec0f682dd05be0604206808d039619f40a585d701e2477a082c00106ae124c2eb867d0cf2238a081c87b1aee4bec2a684f70db6079463f40cb800219dc43d835709261b6c0f292150206032c99184c91c61040e865833281fb440c00040e9860e2f540fc8bc8800b182c00240e3803611c2039c2e902b501be4528000803b068c33e8342803701bc2a7800910f613f4000806f001221ec04e854f00e6002c752801b109a2a945d78be5205e2d2c5ea8b9905d22bb460480a9114a27b40278c1700ee4bdc0bd801d01be182c074899d1342038c73240e98c160424174848f197215bc06a8431139e11842cb92df135626cc37786f1048a24f438f86670776312a071c39102120ba4617805b12ca312c15b866b06de250484e40df800222944f680770c62037a00ec0010eda20542e6870f0e2210c4110925301661bbc087401b80020024037807300163a9443d809d0a9e1fbc5128a23196a33e4656801b114a27b4027807725ee00743b6881d0bfe483c32980df0c162f54735883a81bf000445289ed00ee07ac752887b013a03640c09215011a0b74753401d800222944f68077212a4edc0f5887b013a130463f870f0e221e6c21882210616058c0d285ff0346145c0a4856f17a9006e000800900de01cc005887b013a1fbc5128cf9144632b400d8a2d1a6e4494752801d146628dc2ff818f009e3cbc1c880dd034e0364305860f179e173c5ea88a70291037690a8c7f1d520b1416e82df00ee0234280854081b321ec0f2867d0c95006e752887b013a1eb440584c10eda36cc40e81eb0bfe182c3258bd5173a006c5c3407380de002403e80fd00e501f6000887b013a) (ReplayFast.packedGroup 6 0xbc1d98553057a202c29c83b5002a00941e5802b0b1600ec28f8187077e3dba01dc0030016167415e80a504cd00be00183b510160054005859d07960af402f851f030e0efc11c802f19b60334168402f80060cfc1a3808b0655009e00182bd001616741da8027005e0b42013c6270006009c005859d076a0af41e5880b0a72009400a802b0b1600be17d82668057000c00480050dd20ecc30a8e4711b628f451a89ff195a1d8c34d826b06ea21b443e8b24804f000c005807f00ea0c1c195800b00be189c001800b0b3a147c1a382bd04720ed41e58187077e336c00a87830599008e7278243007500860018005001209b4624801b934200ea005c00303fd00260018548800b0a6c001c0050576000c005800906d6028c40482170036008403781df01761d24103812d13da09dc05c8077101a0a9c05b823f10f607ac8e08023008e04bc161819b02ca0e1c3e582c70e5d008e010800300de001400481df0e92081c4f680770146002c027801b057604b405d827706d6202410b80b9101a0a9c05b823f0a9e4bdc09d887b03d6470438882ff012e33341f9816900d900860838005800a0084005804b1e0600241b588091fba21343f78a25145a32d467c8d37224a006c30585550e1232e4717856f1a7e036c05a40218056008a002c00910120084001806f13da01dc0bd8009210e012c015800b009e006c002887b1d4a153c0f592f7238204ec013884d16962e645ea8be50c16042401780970282048c026920f1b022672017c02f0042000c03789ed00ee0024843804b02d209340de8e9d0585009e015851700163c0c004836b0fde28945118cb519f2016c06980270c1615bc03c8d3e804f03ec5ea40058016012c781802b0006008438c8307004e00143f7876d144a03a43878cb51255012e01080b90057008407f8002804300244048021069e002c01786bf109a00240158f03009628e2015c0090006002c0798d530d3a0322010c6bf08e2002c0018009014602740588f030b46189c18380030e321fbc0fc8a2300b603f2001c00910120c7c001884d0cd9000e00190770012006c27f860b0aaa03dc1b587ef1b322894010802b01b632d467c891d104201e605a881c809b034404d8ff70aed003607780c4800741dc0058009009a435c9e8830704c600343138f030fde28b40108d37000601e207fc009014604b400587ab101a01bc03b808f01de165406f870d0b06161431e843681ef0cfc00580ff0012028c05e8f0301ee41448b4815281730024051800b01e603dc0a180ff0172354a047c0a300de1eac03b80ef028203dc0728d7718ae023c0b4812681f7002c5e28b39052a2e1a018c5af025600c205ac4ed01f501e6511805b1a5a00ec1fa4021801601e2000c0a301ee03cc09b83cf1aa602d46f983870002008207ec00b09c22f643348bfe803f04c409f80fd0492089a000c01f00010556217800082a709e400040a7814e00020a8d1f3000100de01b822e829f124c000414b8fa600020a4c3550001051601b8642811f023c0004143a0b200020a0cddb000104fe0fe8000827b298c000413ba76e000209cc365000104de8848000826b2c1c000403d807a000202cc059000104c689a800081cf039c000412ba6ba0002094ca270001049e1d38000819303240004125a4960002091d139000104868cd8000823b447c0004117a12a0002089d1c5000103fe721800081fb364c00040fb806e224207bcd01000103d66a2800081e70d5c00040f187560002077c0f70001038e07a800081bf0c5400040c7862e000205ec311000102b6189800081470e7400040a18752000204dc30b0001025e110800081270d8c000406d80020e9474a872e80170004005836300121a541ce831109ba039c227878d0e1d00be4068008801711c4000800b089641da00dc62700130004017800900da3c0c01e801b005e00240368f03067e0004531886700c60cec00680851c860264127408580023c24077401b800200bc004806d1e0600f4004806d015a00bc78180bb0036000414b860510a6351407f880500c628cc51d82431eaa3d7a036c001010a002c017806d00a20132042c001005e00f40368093010a02840264093812601b6000809b005e035c83b405380da0002009c013000100c62d790b8805f000404b802f00120cfc0298f03001600c41aa81ed017a01bc3fd80730f6e4854041854d0f1a146438785d7089e07340738644810700040f6932300ee3b54078864480e721ec039854d0f1a1f5a039c083000100c6000809700123c0c0058a9b258e01cc017833f00a600c405185ab0b3611c403787fb198a01dc3878d85089e039c2b481550226429a051c001109a002419f847100de1fec06787ab0146425403b8a350ad2079c6568e3705b20ee41524057871203f2029c001012e002419f8f03258e002c54d807300a6213443d81ed0b76015a029c001012e0024781800b005e02f40378075022e47143c683ff00a502f60008009012e3c0c04dc00b08e1025e000802f00120cfc04b887b0926046405e809b00de01f40388077198a14643eb85d70f6e049490a409b805e002419f80970232031c1bf804f08e2010e00080f901ba026c1ec87f72646010c2248479139d02f60178097013a02f42384097805e037c004833f01c603cc04b811707fe0004050806f024e)) (q (ReplayFast.packedGroup 6 0xb2c32c9373146a0bb41758ff10f4a1e8c65684bf1db600ca009c00304da002c01287ad0eda004c43d84c11209004e0018005001200540128805076a09b43bc877b0ede147c00083b3001a182c2aa800b0e32162c18386590042051423389a11e9210ac00981b106d628d40354015800601ec00a80f30016112c06b869d060e013c021401580060054006800b0036119c00b80d70769006e001805c802f001400180010766182c40e8a35195a28ec12180f30016005c2158ed31d7612ca00bc0f301d6002a00ac0030016009407c807a801b000c00a832b00020ecc00d842b0aa6003428f8297076a202c347859d068e189c1e58187002d0056001801504da167431080930a9e479c0b0932b0121006e001801504da002c00ccea512090056001807b0006001400480010766162c30a8297060e003428f83b504da0054195801908560b246f18243006d00660028003052e0c1c00683b500020ecc2c5861500163d245198a35195a147c23f862707963704615401580060024002800b00020ecc2c58615052e0c1c28f83b50266024c492842b0592154c01b8041048637fc2c880d108c2004c05180c70e66080c69c4013800600142a986150a3e0f2c0c389971e9e291a006c003001603cc0068119012a0dfc2ce804f00860bc2006c00300f60004057800a8003000c00580010f5601bc03b800d025a033c08b859d0282050c04c851f076a004c04080311d6207ac195842b0b0a0694137845102d20f2a009c00300160004096800d0f56045c0a08099076a050c28f806f00ee1674067830702260cac009842b086e0424137858116220f2c0cb83b9101a06f2009c00b000204b400687ab022e050404c8143019e01bc03b8c651aee03947ad80ed0c061e0c04783fe8003000c00a851f00022014347829700260cac0058809030e16741a38019006a10ac2ad8cc1022a06da00cc003002600540008809030e2014347829704da0804001851f065610ac1648660802b0004009800b0f6a42cc0aa80f5027a03cc0e682491c720492000c0030032000c00280090002147c183858b076a004c195801b0856008c31380148037000c100826c8003005400980a301e60f3c6a981370c4e37cc00080aa802b000c00a801984da051c005401580061674183858b07960ed4009832b04da005428f8187068e006c00c8e230855006e0028009068e0efc32c8ab91492291c49c8cf9064a379457b8c291a7608c408085cf0bd622144548a728033000c009832b0b3a147c1a383cb077e061c136800b1016188400180050a3e16c493f80a719be17fc0b6401580061674136800b01961882009c0e300160524049801500321ed400980270e5e333405640198006001400a851f02420f2c0a4858b0126038c1da83070036181432c8ab9148e33e400c88208037000c00280150a3e04841e583b5077e0524183801b00ca0b2402b92588037000c14c4019871202f200ac0030292162c04980e300160164098811d1d1602846d08053003e434c0a88339076a0c1c21584610dd9002e0018015003600f401c8003057a002c2ce801b002a00f428f802908560a5c01588050a721a6400c8937005d00ae001803a8053000c00a801b0016167404f80bf0321006e001800b0dea005440280250a720a5c00d80290056202400180050012147c1d9842b0ab60b242c58605057a1ba41e581870d2645d46e1917324a6259c2408285146a274c23684e51372043408788230d6212ec55f402b80060054005859d057a00fc13340298006005400d800b0b3a201429c82bd0056147c01480399012061a014c297000610ac2ad86e9142e0d0449b8029005f14dc195402b81e60212013c14d243d006e00180050012005414b858b0c0a219c15e88050a721ba4012880900c60f2c0c3801b07661554165869312ce038451a89b913fa0afc087882307220ddc90f8849011a1e6c19e401b80060af43c0800a802b000c15e859d04ce00140018027076a006c2158669005e009400a93730b160af429c86e90016167401583b30c16155437a848f0182147c11c80390f1a1e3c089832b1bc626ac4d78cb5131e4c0470389f30ade12ec04388068073001400183b5004e00bc012801526e6162c00580c10a3e153c00d842b0cd221ec01583b30c16130417f903305ba0234298852f23ce0c8c19584311bc6310448e401b800600141da8027005e009400a93730b160af4005859d00360154133402f901a006e002800300560f2c013800b076a0af42ce802f085619a400d8025002a0a8c9b981870b160304133401b8006167415e82670006002c013802b005e006c3c183b5085619a41d98555079603044f69327026a147c0c3811700ee0efc09d8113067e05e4195402f80060014004802700560ecc2aa83cb00160ed415e802f0a72009400a86e926e6162c01c81870d26087c4b38a350cde27f40878246805f000c005859d004e00ac15e801b008a099a00dc003076a0c1c00180050012162c1d9860b08c610c400d891c80570014001802f004e002c1da82bd0056167401293730b1600ee86b8266805f000c1da80150057000c00582bd00061e0c17740278c4e000c1e5802708560ed415e859d101614e400a86e9005e0ecc2a9802b05a200ec28f821f077e08e44d88653068e1d0419591e708cd00ae00180270856) (q (ReplayFast.packedGroup 5 0x9429c851f00020ecc006842b0aa6001c2ce83b50026182c334801508ce04a400b832b0092378c0848e19068e25ec7d189ab135e0f2c06880d5196a33e44c793011a12028c06f8de7108e208c2f985f1126a082c20c81a9097a0a2c9cb8032802f002443d800b000e01bc04981ed00e61edc90a80830f1a14642a6870f0db6113c0e680e70c8900560028003076a003421580130cd200041d9860b0022003c29c851f0aa6001c37a848f02720cac6f189ab196a263c12293011c0e379c25d82830be1004e00180110a3e00041d9800d0856154c004887b0016001c2ce806f0346004c54d801d198a03c40f5810b0c960cac06c86531c32030c1e540138012001c044800a80230034004887b0016001c000807d01e6053c0948071198a31fc0f28104801b0024005800700de0004632811b006a3a946bb8129001a003c1ff80a3058606f40b4816f038d003e004800700162034054400d8002002c00380091d4a04a408d806f0346202c0814009800a000c00580070dea00041d9858b0c2a002414b87b5100a202406b8555001e1cb429c818700a210ac16484611cd2123c7688245135500260018009000a00041d9858b0c2a001c1da8307001a10ac1648553134600dc6d889ab13aa26844f18af9084629ec28493c70a7900360018005060e0ed400083b30b161854003800d0aaa0fdc32c801326da391c00890b701a228ec0ab89d513421acc48e81d308621c3c2318cc507fe0e840d240138006002c003806f004a060c10d8cbc801b000c002800b000e16241da8001076618542ce811f0c4e202c08d83cb0a72009428f83bf1c8e236c51d8a350f361e8c3d28939195a352c3978edb025208b437980b318f20cb446883470221001e001800b002621ec00383b50f6a142c2ce814b07e20bc2003c00304da24140018009000a003400b842b0cd2004c00a851f00020ecc305855504da002c00c868f00360cac6f181091b8626ac2fb8cb5131e381c0278cb9000e17cc06e817f11ca0c6a00dc0050006006434780130a9e002c0068017085619a443d801500020ecc305809302c21744033932b041e331c0c387f5014601a200cc003001a005c2158013002a147c2ce8019065609bc120401990f6002c3d684c10f124d3c08940138006005400b8001076600342aa800b0592004c3da880510121a3c1e58eb90bcd004e0018005002e0004164858b002a10ac009851f07660034305855504da0ed41838497004214a485b81bb078a378c4ea8a4700c1005e001826d00160064001826d120a0014001858b0026005428f800107660034305855504da002c7a48f3f0a721a3c1da83071cc2) (ReplayFast.packedGroup 0 0xb000e002443d801100020144285802c800300140018011001e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458062 : (runProg 6 (evenMask 217) (s2458062,get4 s2458062 0) p2458062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h84 h96 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458062 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z814,Z3808,Z814,Z814⟩,⟨(R u96 Z1628 96),Z4147,(R u96 Z1628 96),(R u96 Z1628 96)⟩,Z2330⟩,⟨⟨(R u7 Z293 7),Z3319,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1056 u69 69),Z3917,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1783,Z2414⟩,⟨⟨Z477,Z3489,Z477,Z477⟩,⟨(R Z1291 u58 58),Z3988,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1950 70),Z2551⟩,⟨⟨(R u6 Z641 6),Z3661,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1452 u61 61),Z4062,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2166 u105 105) u122 122),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3181 u58 58) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3854,Z880,Z880⟩,(R u1 Z1655 1),Z2351⟩,⟨⟨Z315,Z3351,Z315,Z315⟩,⟨(R u70 Z1099 70),Z3935,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1821 u44 44),Z2437⟩,⟨⟨Z512,Z3539,Z512,Z512⟩,⟨Z1336,Z4006,Z1336,Z1336⟩,(R u71 Z1991 71),(R u52 Z2600 52)⟩,⟨⟨(R u70 Z677 70),Z3710,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 Z1510 96),Z4081,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2205,Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 Z3251 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3879,Z919,Z919⟩,Z1715,Z2371⟩,⟨⟨(R u1 Z383 1),Z3408,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z3952,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),Z2465⟩,⟨⟨(R Z552 u44 44),Z3582,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1377,Z4025,Z1377,Z1377⟩,Z2038,(R u52 Z2657 52)⟩,⟨⟨(R u71 Z720 71),Z3742,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1549,Z4111,Z1549,Z1549⟩,Z2259,Z2849⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3296,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z3899,Z1004,Z1004⟩,Z1746,Z2389⟩,⟨⟨Z442,Z3441,Z442,Z442⟩,⟨(R u57 Z1220 57),Z3970,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1914 6),(R u57 Z2490 57)⟩,⟨⟨(R Z602 u5 5),Z3611,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1411,(R Z4043 u84 84),Z1411,Z1411⟩,(R u57 Z2081 57),(R Z2721 u61 61)⟩,⟨⟨(R u96 Z771 96),Z3771,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1572,Z4129,Z1572,Z1572⟩,Z2275,(R u120 (R Z2911 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u125 (R u121 Z3144 121) 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3816,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R u96 Z1634 96),Z4152,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2334⟩,⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1067 6),Z3921,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1794,Z2419⟩,⟨⟨Z484,Z3503,Z484,Z484⟩,⟨(R Z1295 u58 58),Z3994,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1962 7),Z2560⟩,⟨⟨(R u6 Z648 6),Z3670,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1481,Z4067,Z1481,Z1481⟩,Z2170,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3194 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z895 u84 84),Z3861,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u65 Z1670 65),Z2355⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3373,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z3939,Z1105,Z1105⟩,(R Z1846 u116 116),Z2445⟩,⟨⟨Z521,Z3563,Z521,Z521⟩,⟨(R Z1346 u59 59),Z4012,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1999 71),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3716,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u96 Z1518 96),Z4085,(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R (R Z2220 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨Z161,(R Z3262 u123 123),Z161,Z161⟩,⟨Z939,Z3883,Z939,Z939⟩,Z1720,Z2377⟩,⟨⟨(R u65 Z396 65),Z3417,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z3958,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2470⟩,⟨⟨Z565,Z3591,Z565,Z565⟩,⟨Z1384,Z4030,Z1384,Z1384⟩,Z2048,(R u52 Z2667 52)⟩,⟨⟨(R u71 Z727 71),Z3749,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1555 u32 32),Z4115,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2263,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u96 Z3300 96),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z3903,Z1019,Z1019⟩,Z1754,Z2394⟩,⟨⟨Z451,Z3462,Z451,Z451⟩,⟨(R u57 Z1229 57),Z3976,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1921 6),(R u57 Z2499 57)⟩,⟨⟨Z612,Z3629,Z612,Z612⟩,⟨(R Z1425 u84 84),Z4048,(R Z1425 u84 84),(R Z1425 u84 84)⟩,Z2124,(R Z2726 u61 61)⟩,⟨⟨Z778,Z3776,Z778,Z778⟩,⟨Z1586,Z4133,Z1586,Z1586⟩,Z2281,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 Z3155 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3825,Z854,Z854⟩,⟨(R u96 Z1638 96),Z4157,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2339⟩,⟨⟨(R u71 Z303 71),Z3327,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z3925,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,Z2427⟩,⟨⟨Z496,Z3512,Z496,Z496⟩,⟨(R (R Z1318 u89 89) u122 122),Z3998,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1971 7),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3689,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1490,Z4071,Z1490,Z1490⟩,(R (R Z2191 u44 44) u59 59),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3220,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3866,Z900,Z900⟩,Z1693,Z2359⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3380,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z3944,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1851 u116 116),(R Z2457 u44 44)⟩,⟨⟨Z526,Z3569,Z526,Z526⟩,⟨Z1356,Z4016,Z1356,Z1356⟩,(R u71 Z2004 71),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u7 Z697 7),Z3722,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u96 Z1523 96),Z4102,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2251,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3270,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z948 u84 84),Z3887,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1727,Z2381⟩,⟨⟨Z421,Z3425,Z421,Z421⟩,⟨(R u71 Z1156 71),Z3962,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1890,Z2476⟩,⟨⟨Z577,Z3596,Z577,Z577⟩,⟨Z1391,(R Z4034 u84 84),Z1391,Z1391⟩,Z2059,Z2703⟩,⟨⟨Z735,Z3757,Z735,Z735⟩,⟨(R u96 Z1562 96),Z4120,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2267,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 (R u96 Z3305 96) 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z3907,Z1035,Z1035⟩,Z1769,Z2399⟩,⟨⟨Z459,Z3472,Z459,Z459⟩,⟨(R u57 Z1235 57),Z3980,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1926,(R u57 Z2506 57)⟩,⟨⟨Z619,Z3639,Z619,Z619⟩,⟨Z1434,Z4053,Z1434,Z1434⟩,(R (R Z2140 u44 44) u58 58),Z2759⟩,⟨⟨Z792,Z3787,Z792,Z792⟩,⟨(R u96 Z1617 96),Z4138,(R u96 Z1617 96),(R u96 Z1617 96)⟩,(R Z2297 u61 61),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3174,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3837,Z863,Z863⟩,⟨(R u1 Z1647 1),Z4165,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2343⟩,⟨⟨(R u71 Z311 71),Z3335,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z3929,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u52 Z1809 52),Z2432⟩,⟨⟨Z504,Z3522,Z504,Z504⟩,⟨Z1322,Z4002,Z1322,Z1322⟩,(R u7 Z1977 7),Z2594⟩,⟨⟨(R u70 Z670 70),Z3696,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1502 u32 32),Z4076,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2195 u44 44) u59 59),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3233 u59 59) u61 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z3875,Z907,Z907⟩,Z1701,Z2366⟩,⟨⟨(R u1 Z376 1),Z3386,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z3948,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1860,(R Z2461 u44 44)⟩,⟨⟨Z533,Z3575,Z533,Z533⟩,⟨(R (R Z1372 u89 89) u123 123),Z4021,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2022,(R u52 Z2650 52)⟩,⟨⟨(R u7 Z704 7),Z3737,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1534,Z4106,Z1534,Z1534⟩,Z2255,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3289 u32 32) u56 56),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u52 Z961 52),Z3895,(R u52 Z961 52),(R u52 Z961 52)⟩,Z1736,Z2385⟩,⟨⟨Z433,Z3434,Z433,Z433⟩,⟨(R (R Z1187 u32 32) u56 56),Z3966,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R Z1904 u69 69),Z2484⟩,⟨⟨Z590,Z3603,Z590,Z590⟩,⟨Z1404,(R Z4039 u84 84),Z1404,Z1404⟩,(R u57 Z2074 57),Z2710⟩,⟨⟨(R Z760 u32 32),Z3762,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R u96 Z1566 96),Z4124,(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2271,(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u96 Z3309 96),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z3911,Z1048,Z1048⟩,Z1775,Z2410⟩,⟨⟨Z468,Z3481,Z468,Z468⟩,⟨Z1275,Z3984,Z1275,Z1275⟩,(R u70 Z1944 70),(R u52 Z2544 52)⟩,⟨⟨(R Z631 u69 69),Z3651,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1442,Z4057,Z1442,Z1442⟩,Z2154,Z2770⟩,⟨⟨(R u1 Z804 1),Z3801,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u96 Z1624 96),Z4142,(R u96 Z1624 96),(R u96 Z1624 96)⟩,(R Z2302 u61 61),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3810,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u96 Z1629 96),Z4148,(R u96 Z1629 96),(R u96 Z1629 96)⟩,Z2331⟩,⟨⟨(R u7 Z294 7),Z3320,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1057,Z3918,Z1057,Z1057⟩,Z1784,Z2415⟩,⟨⟨Z478,Z3491,Z478,Z478⟩,⟨(R Z1292 u58 58),Z3991,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1951 70),(R u52 Z2553 52)⟩,⟨⟨(R u6 Z642 6),Z3663,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1453 u61 61),Z4063,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2167 u105 105) u122 122),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3183 u58 58) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z3858,Z889,Z889⟩,(R u1 Z1656 1),Z2352⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3353,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z3936,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,Z2439⟩,⟨⟨Z513,Z3540,Z513,Z513⟩,⟨Z1339,Z4009,Z1339,Z1339⟩,(R u71 Z1993 71),(R u52 Z2601 52)⟩,⟨⟨(R u70 Z679 70),Z3712,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 Z1511 96),Z4082,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2214,Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 Z3252 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,Z3880,Z924,Z924⟩,Z1716,Z2372⟩,⟨⟨(R u1 Z385 1),Z3412,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1144 71),Z3955,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),Z2466⟩,⟨⟨(R Z553 u44 44),Z3583,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1378,Z4026,Z1378,Z1378⟩,(R u120 Z2040 120),(R u52 Z2661 52)⟩,⟨⟨(R u71 Z721 71),Z3743,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1550,Z4112,Z1550,Z1550⟩,Z2260,Z2850⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u96 Z3297 96),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1011,Z3900,Z1011,Z1011⟩,Z1747,Z2390⟩,⟨⟨Z443,Z3443,Z443,Z443⟩,⟨(R u57 Z1223 57),Z3973,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1915 6),(R u57 Z2493 57)⟩,⟨⟨Z607,Z3613,Z607,Z607⟩,⟨(R u96 Z1413 96),(R Z4045 u84 84),(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u57 Z2083 57),(R Z2722 u61 61)⟩,⟨⟨Z772,Z3773,Z772,Z772⟩,⟨Z1573,Z4130,Z1573,Z1573⟩,Z2276,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u125 (R u121 Z3148 121) 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3817,Z845,Z845⟩,⟨(R u96 Z1635 96),Z4153,(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2335⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3324,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),Z3922,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1795,Z2420⟩,⟨⟨Z490,Z3505,Z490,Z490⟩,⟨Z1309,Z3995,Z1309,Z1309⟩,(R u7 Z1965 7),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3675,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1486,Z4068,Z1486,Z1486⟩,Z2183,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3198,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z897 u84 84),Z3862,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u65 Z1673 65),Z2356⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3375,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z3940,Z1110,Z1110⟩,(R Z1848 u116 116),Z2450⟩,⟨⟨Z522,Z3564,Z522,Z522⟩,⟨(R Z1347 u59 59),Z4013,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2000 71),Z2639⟩,⟨⟨(R u7 Z691 7),Z3718,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u96 Z1519 96),Z4087,(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R Z2221 u123 123),(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z163,Z3264,Z163,Z163⟩,⟨Z942,Z3884,Z942,Z942⟩,Z1721,Z2378⟩,⟨⟨(R u65 Z399 65),Z3420,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z3959,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,Z2472⟩,⟨⟨Z574,Z3593,Z574,Z574⟩,⟨Z1385,Z4031,Z1385,Z1385⟩,(R u120 Z2049 120),(R (R u52 Z2668 52) u56 56)⟩,⟨⟨(R u71 Z729 71),Z3750,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1558 u32 32),Z4116,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2264,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z3301 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z3904,Z1022,Z1022⟩,Z1760,Z2395⟩,⟨⟨Z453,Z3469,Z453,Z453⟩,⟨(R u57 Z1231 57),Z3977,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1923 6),(R u57 Z2502 57)⟩,⟨⟨Z613,Z3632,Z613,Z613⟩,⟨Z1428,Z4049,Z1428,Z1428⟩,Z2126,(R Z2749 u113 113)⟩,⟨⟨(R u96 Z781 96),Z3778,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1614 96),Z4134,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2283,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3830,Z856,Z856⟩,⟨(R u96 Z1639 96),Z4159,(R u96 Z1639 96),(R u96 Z1639 96)⟩,Z2340⟩,⟨⟨(R u71 Z308 71),Z3328,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z3926,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u52 Z1802 52),Z2429⟩,⟨⟨Z500,Z3514,Z500,Z500⟩,⟨(R (R Z1319 u89 89) u122 122),Z3999,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1973 7),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1491,Z4072,Z1491,Z1491⟩,(R Z2192 u44 44),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3221,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3868,Z902,Z902⟩,Z1695,Z2360⟩,⟨⟨Z368,Z3382,Z368,Z368⟩,⟨(R u7 Z1124 7),(R Z3945 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,(R Z2458 u44 44)⟩,⟨⟨Z527,Z3570,Z527,Z527⟩,⟨Z1365,Z4017,Z1365,Z1365⟩,Z2005,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3724,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1525,Z4103,Z1525,Z1525⟩,Z2252,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3276,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z3888,Z954,Z954⟩,Z1730,Z2382⟩,⟨⟨Z424,Z3427,Z424,Z424⟩,⟨Z1158,Z3963,Z1158,Z1158⟩,(R Z1900 u69 69),Z2479⟩,⟨⟨Z578,Z3598,Z578,Z578⟩,⟨Z1395,(R Z4036 u84 84),Z1395,Z1395⟩,(R u57 Z2067 57),Z2704⟩,⟨⟨Z739,Z3758,Z739,Z739⟩,⟨(R u96 Z1563 96),Z4121,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2268,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z3306 96),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z3908,Z1041,Z1041⟩,Z1772,Z2401⟩,⟨⟨Z460,Z3473,Z460,Z460⟩,⟨Z1269,(R Z3981 u84 84),Z1269,Z1269⟩,(R u70 Z1935 70),Z2511⟩,⟨⟨(R Z627 u69 69),Z3641,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1436,Z4054,Z1436,Z1436⟩,(R (R Z2141 u44 44) u58 58),Z2760⟩,⟨⟨(R u1 Z795 1),Z3789,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1618 96),Z4139,(R u96 Z1618 96),(R u96 Z1618 96)⟩,(R Z2299 u61 61),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3839,Z868,Z868⟩,⟨(R u1 Z1649 1),Z4166,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2345⟩,⟨⟨(R u71 Z312 71),Z3337,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z3930,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u52 Z1811 52),Z2433⟩,⟨⟨Z506,Z3524,Z506,Z506⟩,⟨Z1328,Z4003,Z1328,Z1328⟩,(R u7 Z1978 7),(R u52 Z2595 52)⟩,⟨⟨(R u70 Z673 70),Z3701,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1505 u32 32),Z4078,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2196 u59 59),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3234 u59 59) u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z3876,Z909,Z909⟩,Z1704,Z2367⟩,⟨⟨(R u1 Z377 1),Z3388,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z3949,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1864,Z2462⟩,⟨⟨(R Z549 u44 44),Z3578,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1373 u123 123),Z4022,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z2034 u56 56),(R u52 Z2651 52)⟩,⟨⟨(R u7 Z706 7),Z3738,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1545,Z4107,Z1545,Z1545⟩,Z2256,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3290 u32 32) u56 56),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u52 Z966 52),Z3896,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1741,Z2386⟩,⟨⟨Z434,Z3436,Z434,Z434⟩,⟨(R u96 Z1191 96),Z3967,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1905,Z2485⟩,⟨⟨Z596,Z3606,Z596,Z596⟩,⟨Z1405,(R Z4040 u84 84),Z1405,Z1405⟩,(R u57 Z2076 57),Z2712⟩,⟨⟨(R Z763 u32 32),Z3763,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R u96 Z1567 96),Z4125,(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2272,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 (R u96 Z3310 96) 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z3912,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1777,Z2411⟩,⟨⟨Z469,Z3483,Z469,Z469⟩,⟨Z1277,Z3985,Z1277,Z1277⟩,(R u70 Z1946 70),(R u52 Z2545 52)⟩,⟨⟨Z633,Z3653,Z633,Z633⟩,⟨Z1445,Z4058,Z1445,Z1445⟩,Z2158,Z2771⟩,⟨⟨(R u1 Z806 1),Z3803,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u96 Z1625 96),Z4144,(R u96 Z1625 96),(R u96 Z1625 96)⟩,(R u125 Z2305 125),(R (R Z3104 u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u125 (R u121 Z3142 121) 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z824 65),Z3811,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u96 Z1630 96),Z4150,(R u96 Z1630 96),(R u96 Z1630 96)⟩,Z2332⟩,⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z3919,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1786,Z2416⟩,⟨⟨Z480,Z3500,Z480,Z480⟩,⟨(R Z1293 u58 58),Z3992,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1952,(R u52 Z2554 52)⟩,⟨⟨(R u6 Z644 6),Z3665,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1454 u61 61),Z4065,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3192 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z892 u84 84),Z3859,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u1 Z1659 1),Z2353⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3359,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z3937,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,Z2443⟩,⟨⟨Z516,Z3545,Z516,Z516⟩,⟨(R Z1344 u59 59),Z4010,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1994 71),(R u52 Z2604 52)⟩,⟨⟨Z682,Z3713,Z682,Z682⟩,⟨Z1512,Z4083,Z1512,Z1512⟩,(R (R Z2217 u105 105) u123 123),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 Z3253 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3881,Z935,Z935⟩,Z1717,Z2374⟩,⟨⟨(R u1 Z386 1),Z3413,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z3956,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1878 u5 5),Z2468⟩,⟨⟨Z556,Z3585,Z556,Z556⟩,⟨Z1379,Z4027,Z1379,Z1379⟩,(R u120 Z2043 120),(R u52 Z2662 52)⟩,⟨⟨(R u71 Z723 71),Z3746,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1552,Z4113,Z1552,Z1552⟩,Z2261,Z2858⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z3298 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z3901,Z1013,Z1013⟩,Z1748,Z2392⟩,⟨⟨Z448,Z3445,Z448,Z448⟩,⟨(R u57 Z1225 57),Z3974,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),(R u57 Z2496 57)⟩,⟨⟨Z609,Z3620,Z609,Z609⟩,⟨(R u96 Z1414 96),(R Z4046 u84 84),(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2086,(R Z2724 u61 61)⟩,⟨⟨(R u96 Z775 96),Z3774,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1578,Z4131,Z1578,Z1578⟩,Z2277,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3149 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3823,Z847,Z847⟩,⟨(R u96 Z1636 96),Z4155,(R u96 Z1636 96),(R u96 Z1636 96)⟩,Z2336⟩,⟨⟨(R u71 Z301 71),Z3325,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),Z3923,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1798,Z2421⟩,⟨⟨Z493,Z3509,Z493,Z493⟩,⟨Z1312,Z3996,Z1312,Z1312⟩,(R u7 Z1967 7),Z2586⟩,⟨⟨(R u6 Z651 6),Z3677,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1487,Z4069,Z1487,Z1487⟩,Z2185,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3863,Z898,Z898⟩,(R u65 Z1679 65),Z2357⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3376,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z3942,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1849 u116 116),Z2451⟩,⟨⟨Z524,Z3566,Z524,Z524⟩,⟨(R Z1348 u59 59),Z4014,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2002 71),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3719,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1520 96),Z4088,(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R (R Z2222 u105 105) u123 123),(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z164,Z3265,Z164,Z164⟩,⟨(R Z945 u84 84),Z3885,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1722,Z2379⟩,⟨⟨(R u65 Z405 65),Z3422,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z3960,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,Z2473⟩,⟨⟨Z575,Z3594,Z575,Z575⟩,⟨Z1389,(R Z4032 u84 84),Z1389,Z1389⟩,(R u120 Z2051 120),Z2700⟩,⟨⟨(R u71 Z730 71),Z3754,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1559 u32 32),Z4117,(R Z1559 u32 32),(R Z1559 u32 32)⟩,Z2265,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u96 Z3303 96),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),(R Z3905 u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1763,Z2396⟩,⟨⟨Z454,Z3470,Z454,Z454⟩,⟨(R u57 Z1232 57),Z3978,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1924 6),(R u57 Z2503 57)⟩,⟨⟨Z616,Z3633,Z616,Z616⟩,⟨Z1430,Z4051,Z1430,Z1430⟩,Z2135,Z2753⟩,⟨⟨(R u96 Z784 96),Z3780,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R u96 Z1615 96),Z4135,(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2287,(R u52 Z3070 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3833,Z858,Z858⟩,⟨Z1640,Z4160,Z1640,Z1640⟩,Z2341⟩,⟨⟨(R u71 Z309 71),Z3331,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1079,Z3927,Z1079,Z1079⟩,Z1803,Z2430⟩,⟨⟨Z501,Z3517,Z501,Z501⟩,⟨(R (R Z1320 u89 89) u122 122),Z4000,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1974 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3691,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1499,Z4074,Z1499,Z1499⟩,(R (R Z2193 u44 44) u59 59),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3231,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z903,Z3873,Z903,Z903⟩,Z1698,Z2361⟩,⟨⟨(R u1 Z370 1),Z3384,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),(R Z3946 u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1855,Z2459⟩,⟨⟨Z528,Z3572,Z528,Z528⟩,⟨(R (R Z1370 u89 89) u123 123),Z4018,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2011,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3733,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1526,Z4104,Z1526,Z1526⟩,Z2253,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3286 u32 32) u56 56),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u52 Z955 52),Z3890,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1731,Z2383⟩,⟨⟨Z425,Z3432,Z425,Z425⟩,⟨Z1163,Z3964,Z1163,Z1163⟩,(R Z1901 u69 69),Z2482⟩,⟨⟨Z579,Z3599,Z579,Z579⟩,⟨(R Z1400 u32 32),(R Z4037 u84 84),(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u57 Z2070 57),Z2706⟩,⟨⟨Z746,Z3759,Z746,Z746⟩,⟨(R u96 Z1564 96),Z4122,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2269,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3307 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z3909,Z1043,Z1043⟩,Z1773,Z2404⟩,⟨⟨Z463,Z3475,Z463,Z463⟩,⟨Z1270,(R Z3982 u84 84),Z1270,Z1270⟩,(R u70 Z1938 70),Z2541⟩,⟨⟨(R Z628 u69 69),Z3642,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1439,Z4055,Z1439,Z1439⟩,(R Z2142 u58 58),Z2761⟩,⟨⟨(R u1 Z798 1),Z3795,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1621 96),Z4140,(R u96 Z1621 96),(R u96 Z1621 96)⟩,(R Z2300 u61 61),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3179 u58 58) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3840,Z876,Z876⟩,⟨(R u1 Z1650 1),Z4167,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2346⟩,⟨⟨(R u71 Z313 71),Z3339,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z3933,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1812,Z2434⟩,⟨⟨Z507,Z3531,Z507,Z507⟩,⟨Z1330,Z4004,Z1330,Z1330⟩,Z1979,(R u52 Z2597 52)⟩,⟨⟨(R u70 Z674 70),Z3707,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 Z1508 96),Z4079,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2201,Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3877,Z913,Z913⟩,Z1707,Z2368⟩,⟨⟨(R u1 Z379 1),Z3390,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1132,Z3950,Z1132,Z1132⟩,Z1866,Z2463⟩,⟨⟨(R Z550 u44 44),Z3579,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4023,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z2035 u56 56),(R u52 Z2655 52)⟩,⟨⟨Z709,Z3739,Z709,Z709⟩,⟨Z1546,Z4108,Z1546,Z1546⟩,Z2257,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 Z3292 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u52 Z967 52),Z3897,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1742,Z2387⟩,⟨⟨Z437,Z3437,Z437,Z437⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3968,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R u6 Z1909 6),Z2486⟩,⟨⟨Z599,Z3608,Z599,Z599⟩,⟨(R u96 Z1407 96),(R Z4041 u84 84),(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u57 Z2078 57),Z2713⟩,⟨⟨(R u96 Z768 96),Z3767,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u96 Z1569 96),Z4126,(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2273,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3317,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z3915,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1778,Z2412⟩,⟨⟨Z472,Z3486,Z472,Z472⟩,⟨Z1286,Z3986,Z1286,Z1286⟩,(R u70 Z1947 70),Z2547⟩,⟨⟨(R u6 Z635 6),Z3654,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1450 u61 61),Z4060,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2161,(R Z2775 u56 56)⟩,⟨⟨(R u1 Z808 1),Z3805,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u96 Z1626 96),Z4145,(R u96 Z1626 96),(R u96 Z1626 96)⟩,(R Z2324 u105 105),(R u125 (R u121 Z3132 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u125 (R u121 Z3143 121) 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3813,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u96 Z1631 96),Z4151,(R u96 Z1631 96),(R u96 Z1631 96)⟩,Z2333⟩,⟨⟨(R u7 Z296 7),Z3322,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1065 6),Z3920,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1789,Z2418⟩,⟨⟨Z481,Z3501,Z481,Z481⟩,⟨(R Z1294 u58 58),Z3993,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1958,(R u52 Z2557 52)⟩,⟨⟨(R u6 Z647 6),Z3666,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1475 u89 89),Z4066,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2169 u122 122),(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z35,(R u125 Z3193 125),Z35,Z35⟩,⟨(R Z894 u84 84),Z3860,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1661,Z2354⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3372,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z3938,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1836,Z2444⟩,⟨⟨Z519,Z3548,Z519,Z519⟩,⟨(R Z1345 u59 59),Z4011,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1997 71),Z2606⟩,⟨⟨Z686,Z3715,Z686,Z686⟩,⟨Z1513,Z4084,Z1513,Z1513⟩,(R (R Z2219 u105 105) u123 123),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3257,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3882,Z937,Z937⟩,Z1718,Z2376⟩,⟨⟨Z391,Z3415,Z391,Z391⟩,⟨(R u71 Z1148 71),Z3957,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,Z2469⟩,⟨⟨Z563,Z3589,Z563,Z563⟩,⟨Z1383,Z4029,Z1383,Z1383⟩,(R u120 Z2045 120),(R u52 Z2663 52)⟩,⟨⟨(R u71 Z726 71),Z3747,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1553,Z4114,Z1553,Z1553⟩,Z2262,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 (R u96 Z3299 96) 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1017,Z3902,Z1017,Z1017⟩,Z1751,Z2393⟩,⟨⟨Z450,Z3446,Z450,Z450⟩,⟨(R u57 Z1226 57),Z3975,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),(R u57 Z2497 57)⟩,⟨⟨Z610,Z3625,Z610,Z610⟩,⟨(R u96 Z1420 96),(R Z4047 u84 84),(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2117,(R Z2725 u61 61)⟩,⟨⟨(R u96 Z777 96),Z3775,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1579,Z4132,Z1579,Z1579⟩,Z2280,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3150 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3824,Z849,Z849⟩,⟨(R u96 Z1637 96),Z4156,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2337⟩,⟨⟨(R u71 Z302 71),Z3326,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z3924,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,Z2425⟩,⟨⟨Z495,Z3510,Z495,Z495⟩,⟨(R (R Z1317 u89 89) u122 122),Z3997,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1968 7),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3684,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1488,Z4070,Z1488,Z1488⟩,Z2188,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3211,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z899,Z3864,Z899,Z899⟩,(R (R Z1687 u105 105) u113 113),Z2358⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3378,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z3943,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1850 u116 116),(R Z2456 u44 44)⟩,⟨⟨Z525,Z3568,Z525,Z525⟩,⟨Z1353,(R Z4015 u84 84),Z1353,Z1353⟩,(R u71 Z2003 71),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3721,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 Z1522 96),Z4089,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2250,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3267,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z947 u84 84),Z3886,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1725,Z2380⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3424,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),Z3961,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1889,Z2474⟩,⟨⟨Z576,Z3595,Z576,Z576⟩,⟨Z1390,(R Z4033 u84 84),Z1390,Z1390⟩,(R u120 Z2054 120),Z2701⟩,⟨⟨(R u71 Z732 71),Z3756,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u96 Z1561 96),Z4118,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2266,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z3304 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),(R Z3906 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1768,Z2398⟩,⟨⟨Z457,Z3471,Z457,Z457⟩,⟨(R u57 Z1234 57),Z3979,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1925 6),(R u57 Z2505 57)⟩,⟨⟨Z618,Z3635,Z618,Z618⟩,⟨Z1431,Z4052,Z1431,Z1431⟩,(R (R Z2138 u44 44) u58 58),Z2758⟩,⟨⟨Z787,Z3786,Z787,Z787⟩,⟨(R u96 Z1616 96),Z4137,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2294,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3173,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3835,Z860,Z860⟩,⟨(R u1 Z1644 1),Z4161,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2342⟩,⟨⟨(R u71 Z310 71),Z3333,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1084,Z3928,Z1084,Z1084⟩,(R u52 Z1805 52),Z2431⟩,⟨⟨Z503,Z3519,Z503,Z503⟩,⟨(R Z1321 u122 122),Z4001,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3692,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1500,Z4075,Z1500,Z1500⟩,(R (R Z2194 u44 44) u59 59),Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3232 u59 59) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3874,Z905,Z905⟩,Z1699,Z2362⟩,⟨⟨(R u1 Z373 1),Z3385,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z3947,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1858,(R Z2460 u44 44)⟩,⟨⟨Z530,Z3574,Z530,Z530⟩,⟨(R (R Z1371 u89 89) u123 123),Z4020,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2016,(R u52 Z2649 52)⟩,⟨⟨(R u7 Z703 7),Z3735,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1532,Z4105,Z1532,Z1532⟩,Z2254,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3288 u32 32) u56 56),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u52 Z960 52),Z3891,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1733,Z2384⟩,⟨⟨Z431,Z3433,Z431,Z431⟩,⟨Z1164,Z3965,Z1164,Z1164⟩,(R Z1903 u69 69),Z2483⟩,⟨⟨Z580,Z3602,Z580,Z580⟩,⟨(R u96 Z1402 96),(R Z4038 u84 84),(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u57 Z2072 57),Z2707⟩,⟨⟨Z752,Z3760,Z752,Z752⟩,⟨(R u96 Z1565 96),Z4123,(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2270,(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 (R u96 Z3308 96) 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z3910,Z1045,Z1045⟩,Z1774,Z2409⟩,⟨⟨Z466,Z3477,Z466,Z466⟩,⟨Z1274,Z3983,Z1274,Z1274⟩,(R u70 Z1941 70),(R u52 Z2542 52)⟩,⟨⟨(R Z630 u69 69),Z3645,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1440,Z4056,Z1440,Z1440⟩,(R (R Z2143 u44 44) u58 58),Z2762⟩,⟨⟨(R u1 Z802 1),Z3799,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u96 Z1622 96),Z4141,(R u96 Z1622 96),(R u96 Z1622 96)⟩,(R Z2301 u61 61),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3180 u58 58) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z3841,Z878,Z878⟩,(R u1 Z1653 1),Z2348⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3341,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z3934,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u52 Z1815 52),Z2435⟩,⟨⟨Z510,Z3534,Z510,Z510⟩,⟨Z1334,Z4005,Z1334,Z1334⟩,(R u71 Z1988 71),(R u52 Z2598 52)⟩,⟨⟨(R u70 Z676 70),Z3708,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 Z1509 96),Z4080,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2203,Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 Z3239 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3878,Z916,Z916⟩,Z1710,Z2369⟩,⟨⟨(R u1 Z382 1),Z3403,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1139 71),Z3951,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,Z2464⟩,⟨⟨(R Z551 u44 44),Z3581,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1375,Z4024,Z1375,Z1375⟩,(R Z2036 u56 56),(R u52 Z2656 52)⟩,⟨⟨(R u71 Z717 71),Z3741,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1547,Z4110,Z1547,Z1547⟩,Z2258,Z2844⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z3295 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z972,Z3898,Z972,Z972⟩,Z1744,Z2388⟩,⟨⟨Z440,Z3439,Z440,Z440⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3969,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u6 Z1912 6),Z2487⟩,⟨⟨(R Z601 u5 5),Z3610,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u96 Z1408 96),(R Z4042 u84 84),(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2080 57),Z2719⟩,⟨⟨Z769,Z3769,Z769,Z769⟩,⟨(R u96 Z1570 96),Z4127,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2274,(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3318,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1055 u69 69),Z3916,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1780,Z2413⟩,⟨⟨Z474,Z3488,Z474,Z474⟩,⟨Z1290,Z3987,Z1290,Z1290⟩,(R u70 Z1949 70),Z2548⟩,⟨⟨(R u6 Z638 6),Z3656,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1451 u61 61),Z4061,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2164 u105 105) u122 122),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z811 1),Z3806,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u96 Z1627 96),Z4146,(R u96 Z1627 96),(R u96 Z1627 96)⟩,Z2329,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458062 ok2458062)
