import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2471313 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249050865) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 116560715481146) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705591) (lf 6376087583)) (node (node (lf 1302673) (lf 3162431) (lf 1302673) (lf 1302673)) (lf 837765199746654370) (lf 55531042021443) (lf 61029808136231)) (node (node (lf 3691241495) (lf 14630821978) (lf 3691241495) (lf 3691241495)) (lf 3691405331) (lf 13758980291) (lf 15973564586)) (node (node (lf 2214846487) (lf 15301640209) (lf 2214846487) (lf 2214846487)) (lf 136902151184565) (lf 745555) (lf 132507192107185))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 17047224446) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117023) (lf 2105567)) (node (node (lf 1319057) (lf 3178833) (lf 1319057) (lf 1319057)) (lf 15906250925) (lf 125908377215173) (lf 66528037642343)) (node (node (lf 252219172996694024) (lf 1187975) (lf 252219172996694024) (lf 252219172996694024)) (lf 270246767524872212) (lf 15906480331) (lf 15906676941)) (node (node (lf 12819095703) (lf 12886147096) (lf 12819095703) (lf 12819095703)) (lf 34638576115739) (lf 5570617367) (lf 811091))) (node (node (node (lf 1368199) (lf 3195157) (lf 1368199) (lf 1368199)) (node (lf 3837174995301750325256) (lf 125358956118106) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197744817) (lf 6778806307)) (node (node (lf 84672462880915) (lf 3244399) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 127007083520195) (lf 136904835916005)) (node (node (lf 50029859659795) (lf 14630469639) (lf 50029859659795) (lf 50029859659795)) (lf 279253966913945622) (lf 7449862223) (lf 69826572574799)) (node (node (lf 6644080675) (lf 119858042454056) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 136903761928345) (lf 136904835801273))) (node (node (node (lf 630813) (lf 3227943) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 138554572243056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 486445941139210276)) (node (node (lf 117110136283283) (lf 10201636888) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849709) (lf 119311039013061) (lf 136905372803241)) (node (node (lf 1286173) (lf 11274616849) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 12396716465226540220432) (lf 16040911055)) (node (node (lf 55528894308389) (lf 136351522422836) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138605) (lf 14698586317) (lf 17249067199)))) (node (node (node (node (lf 548899) (lf 141303956250817) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 131953878499386) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 8523603999)) (node (node (lf 1433735) (lf 3309887) (lf 1433735) (lf 1433735)) (lf 3288703013) (lf 55531042086981) (lf 495453140528185382)) (node (node (lf 100615985504407) (lf 15436128358) (lf 100615985504407) (lf 100615985504407)) (lf 33538930286643) (lf 14698537163) (lf 62129722662957)) (node (node (lf 4228112411) (lf 16107044881) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 6107586579) (lf 132507191877809))) (node (node (node (lf 565253) (lf 3178765) (lf 565253) (lf 565253)) (node (lf 127005875314855) (lf 126457259802696) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866527) (lf 17248805025)) (node (node (lf 1543675923) (lf 3211615) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 8412670172895966150788) (lf 66527500754985)) (node (node (lf 119307280490633) (lf 12080021511) (lf 119307280490633) (lf 119307280490633)) (lf 103366442524836) (lf 1679557) (lf 139104396091621)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (lf 270248416591036442) (lf 5503500310) (lf 2089209))) (node (node (node (lf 79790579942186610048679940) (lf 3277079) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222823) (lf 138553095848026) (lf 101716705222823) (lf 101716705222823)) (lf 106115557105825) (lf 1876069)) (node (node (lf 46731190509587) (lf 3252619) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 1035941177349128326) (lf 132506789404873)) (node (node (lf 10404368998033204142098) (lf 15435874311) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819308727) (lf 16040730831) (lf 13503521126143398363182)) (node (node (lf 6644129827) (lf 136350717116456) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 51683154083914) (lf 8389492796))) (node (node (node (lf 1679505) (lf 3195179) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 130307497435301)) (node (node (lf 117110136348821) (lf 12080685108) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766697) (lf 8560262142083443769540) (lf 9150666052579048063144)) (node (node (lf 4093878293) (lf 12214255633) (lf 4093878293) (lf 4093878293)) (lf 66524279021593) (lf 14027448521) (lf 9372026984762097385646)) (node (node (lf 88255274414894044026257412) (lf 12886392886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472861) (lf 16980336797) (lf 140203773386943)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 13423345736) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405495) (lf 14967070879)) (node (node (lf 1695919) (lf 3227973) (lf 1695919) (lf 1695919)) (lf 7315234853) (lf 112713432342723) (lf 131407143297191)) (node (node (lf 819742003801809030) (lf 16644087928) (lf 819742003801809030) (lf 819742003801809030)) (lf 33538661834773) (lf 5167996997) (lf 68726792429613)) (node (node (lf 6375858207) (lf 16912449553) (lf 6375858207) (lf 6375858207)) (lf 7084382990303170461848) (lf 5704925204) (lf 132507057660081))) (node (node (node (lf 1613957) (lf 3293453) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 139651399532616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588483047582) (lf 2105553)) (node (node (lf 1812127763) (lf 3309923) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 56629748359235) (lf 62129454227497)) (node (node (lf 7969822190145161576596) (lf 12482723847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 5436465223) (lf 139104396091565)) (node (node (lf 10805829785) (lf 138548666662936) (lf 10805829785) (lf 10805829785)) (lf 104466222637226) (lf 16711885013) (lf 2089143))) (node (node (node (lf 6198790635083801870468) (lf 3277083) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 136354743648356) (lf 128104984289445) (lf 128104984289445)) (lf 141300197630113) (lf 59930430971973)) (node (node (lf 46732801155093) (lf 1105925) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 44535120437257) (lf 128108608430249)) (node (node (lf 120407060603027) (lf 16643981319) (lf 120407060603027) (lf 120407060603027)) (lf 12282290327) (lf 14966972615) (lf 16175194319)) (node (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 14967070923) (lf 2089087))) (node (node (node (lf 918828892453732484) (lf 3211569) (lf 918828892453732484) (lf 918828892453732484)) (lf 102816082665643) (lf 13356277955) (lf 127558718357668)) (node (node (lf 7822230220957885309060) (lf 12483338298) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7084346957107568115856) (lf 8560262142083443769480) (lf 16040960203)) (node (node (lf 1286299) (lf 1572881) (lf 1286299) (lf 1286299)) (lf 101717107974297) (lf 132505178579145) (lf 62129722499121)) (node (node (lf 99517413499043) (lf 125356540198966) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697964) (lf 2072781) (lf 141304359002305)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 15436611686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691372719) (lf 140202699612319)) (node (node (lf 270353) (lf 3342663) (lf 270353) (lf 270353)) (lf 12684992683) (lf 125907840311491) (lf 62129454243941)) (node (node (lf 31337759301653) (lf 17046741118) (lf 31337759301653) (lf 31337759301653)) (lf 33538661720085) (lf 7315497029) (lf 16980517101)) (node (node (lf 14966595743) (lf 92369177608216) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 14295802005) (lf 8892402629997261095088))) (node (node (node (lf 319495) (lf 3244303) (lf 319495) (lf 319495)) (node (lf 31338833174537) (lf 131955623329876) (lf 31338833174537) (lf 31338833174537)) (lf 106115691389105) (lf 17248690337)) (node (node (lf 3025491222364862709779) (lf 3244397) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449468967) (lf 6912794691) (lf 66528037642313)) (node (node (lf 1269787) (lf 13422362631) (lf 1269787) (lf 1269787)) (lf 34638307680279) (lf 6375989323) (lf 1957999)) (node (node (lf 12953329821) (lf 102265856147496) (lf 12953329821) (lf 12953329821)) (lf 104466155389082) (lf 136903762026649) (lf 17249018089))) (node (node (node (lf 368657) (lf 3178789) (lf 368657) (lf 368657)) (node (lf 128105521225897) (lf 136354877866086) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595480224) (lf 486445941139456068)) (node (node (lf 86321931657363) (lf 1187845) (lf 86321931657363) (lf 86321931657363)) (lf 11215841098488869093392) (lf 468418346611146760) (lf 136904835899593)) (node (node (lf 120409073901723) (lf 17046683655) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813337) (lf 1712209) (lf 132507192058031)) (node (node (lf 55528088969251) (lf 119858847760436) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 1794261) (lf 8523595838))) (node (node (node (lf 385055) (lf 3178813) (lf 385055) (lf 385055)) (lf 12550774955) (lf 1613893) (lf 57731273482279)) (node (node (lf 30238650343447) (lf 13422862408) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 1486237360290627659) (lf 15973843146)) (node (node (lf 12684861589) (lf 14227767313) (lf 12684861589) (lf 12684861589)) (lf 101717107875993) (lf 696403) (lf 508967238012370992)) (node (node (lf 125905692598437) (lf 138550679928886) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808193998979228) (lf 1135026967093543068) (lf 17249067201))))) (node (node (node (node (node (lf 286725) (lf 141304224686273) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 119859250413626) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705583) (lf 69825364451407)) (node (node (lf 1433745) (lf 3211583) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 46734412161093) (lf 495453140528414790)) (node (node (lf 84022336846697872777953286) (lf 15301640197) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840803) (lf 14698520779) (lf 1941613)) (node (node (lf 4228128799) (lf 15302008932) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 680003) (lf 141303419363561))) (node (node (node (lf 73733) (lf 3178761) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 116561655005256) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 14967054545)) (node (node (lf 1450129) (lf 3211601) (lf 1450129) (lf 1450129)) (lf 12684992677) (lf 125908377247941) (lf 62129454243913)) (node (node (lf 252219172996677640) (lf 10201653272) (lf 252219172996677640) (lf 252219172996677640)) (lf 101716973625493) (lf 14027432133) (lf 15906676909)) (node (node (lf 14966579351) (lf 109961363914776) (lf 14966579351) (lf 14966579351)) (lf 279256166205636650) (lf 6375923735) (lf 811059))) (node (node (node (lf 1630343) (lf 3227925) (lf 1630343) (lf 1630343)) (node (lf 3837174995301750308872) (lf 126458467762266) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744801) (lf 6913024067)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 127007486189767) (lf 128108608659657)) (node (node (lf 50031738740763) (lf 14630838362) (lf 50031738740763) (lf 50031738740763)) (lf 252231819058266134) (lf 14027448523) (lf 69826572574767)) (node (node (lf 2886000675) (lf 125355600674856) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 1117012018828214424) (lf 1153058409375531192))) (node (node (node (lf 630829) (lf 3309863) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 139654083887216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 130307766132933)) (node (node (lf 99516339658901) (lf 11274616837) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 128107132035269) (lf 132506789159081)) (node (node (lf 4093878299) (lf 11275477032) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 114912858317001) (lf 16040911023)) (node (node (lf 55528894341157) (lf 138550545711156) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 16980336853) (lf 141304358887647)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249018049) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 136351925076026) (lf 30239321546787) (lf 30239321546787)) (lf 11732412989545260630046) (lf 12913288357382577569822)) (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (lf 4094042157) (lf 97926090784102505085681668) (lf 495452590436827174)) (node (node (lf 100615985488019) (lf 16107044869) (lf 100615985488019) (lf 100615985488019)) (lf 31339638579237) (lf 14698504387) (lf 68727060930637)) (node (node (lf 6375596059) (lf 16107315312) (lf 6375596059) (lf 6375596059)) (lf 136902151184553) (lf 1744981) (lf 141303419347177))) (node (node (node (lf 1122437) (lf 3195149) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 131954818023496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833759) (lf 1777873)) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 8412670172896167501956) (lf 57731273269289)) (node (node (lf 101715631349897) (lf 12080701492) (lf 101715631349897) (lf 101715631349897)) (lf 103366442524820) (lf 15906480325) (lf 132507057823949)) (node (node (lf 1297054836638056464) (lf 126454038577176) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 279255615845777434) (lf 6308806678) (lf 2040039))) (node (node (node (lf 79791760533807327459983364) (lf 3162395) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824393) (lf 139652607492186) (lf 97318121824393) (lf 97318121824393)) (lf 141300197728433) (lf 59930162520133)) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 1646665) (lf 132506789404841)) (node (node (lf 10404369013426501156891) (lf 15436144742) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416639127) (lf 13893198023) (lf 13503584177088541343790)) (node (node (lf 3615787041520735256611) (lf 138549740404776) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 11658617006051033448476) (lf 51683154083866) (lf 1024060))) (node (node (node (lf 1417373) (lf 3244331) (lf 1417373) (lf 1417373)) (lf 1342097980676988962) (lf 6644359235) (lf 129757943210180)) (node (node (lf 6641530511650192507012) (lf 12214255621) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833321) (lf 7969930299079227113608) (lf 8855486620552901755048)) (node (node (lf 10805813403) (lf 12215001142) (lf 10805813403) (lf 10805813403)) (lf 11511025036863824265240) (lf 132505178595529) (lf 1974385)) (node (node (lf 95119098552483) (lf 109963377180726) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 1745101) (lf 1153061708313116862)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 14228652116) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405487) (lf 17114587343)) (node (node (lf 927837191354318982) (lf 3342661) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315365933) (lf 117111478853827) (lf 15503777959)) (node (node (lf 819742003734659206) (lf 16912449541) (lf 819742003734659206) (lf 819742003734659206)) (lf 29140480991253) (lf 7315497035) (lf 13429734148748914294828)) (node (node (lf 10805829787) (lf 16912621692) (lf 10805829787) (lf 10805829787)) (lf 9150449853405433594024) (lf 46734747664404) (lf 132506789224625))) (node (node (node (lf 1105927) (lf 3326221) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 119860995244116) (lf 1384489) (lf 1384489)) (lf 9371806279240076607646) (lf 1712289)) (node (node (lf 3422740499) (lf 3342691) (lf 3422740499) (lf 3422740499)) (lf 4228243499) (lf 5302198343) (lf 66527500738633)) (node (node (lf 7969822186296669536392) (lf 12483354682) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 6376005711) (lf 139104127590605)) (node (node (lf 12953329823) (lf 139648178307096) (lf 12953329823) (lf 12953329823)) (lf 104466222637210) (lf 14564368537) (lf 1892535))) (node (node (node (lf 7379382255801213173892) (lf 3178785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 138553766936676) (lf 101716168319113) (lf 101716168319113)) (lf 7121298999747529801888) (lf 59930430971941)) (node (node (lf 46732801187861) (lf 1089543) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 468418346611163204) (lf 136905372803301)) (node (node (lf 120409073885339) (lf 16644104312) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552431766) (lf 16040714439) (lf 16175194287)) (node (node (lf 93469629776035) (lf 12886376500) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187741) (lf 14967070875) (lf 69826438225983))) (node (node (node (lf 253969) (lf 3244337) (lf 253969) (lf 253969)) (lf 11745468587) (lf 13624713411) (lf 129757741613220)) (node (node (lf 1237015) (lf 1572869) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 8560262142083443753096) (lf 16040960171)) (node (node (lf 10805813397) (lf 1573009) (lf 10805813397) (lf 10805813397)) (lf 106115288719529) (lf 16174948557) (lf 508967238281003088)) (node (node (lf 125905692565667) (lf 126456051843126) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697948) (lf 2072733) (lf 141304358969537)))) (node (node (node (node (lf 1597587) (lf 3260675) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 16107700336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372703) (lf 1144036915530023070)) (node (node (lf 401425) (lf 3162443) (lf 401425) (lf 401425)) (lf 15906218155) (lf 125908377182403) (lf 66527500755045)) (node (node (lf 31337759301641) (lf 139271) (lf 31337759301641) (lf 31337759301641)) (lf 270246767524986916) (lf 14027432139) (lf 16175177933)) (node (node (lf 10671579287) (lf 98966247473176) (lf 10671579287) (lf 10671579287)) (lf 34638710399027) (lf 118761551593620) (lf 9445818464107209818288))) (node (node (node (lf 581639) (lf 3260687) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 136353669906516) (lf 26940786647049) (lf 26940786647049)) (lf 106115691389089) (lf 1153043564894748832)) (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 6912860231) (lf 66528037642281)) (node (node (lf 32437539397651) (lf 13422878792) (lf 32437539397651) (lf 32437539397651)) (lf 30239992635415) (lf 7449731147) (lf 69826572574823)) (node (node (lf 12953329817) (lf 12886278184) (lf 12953329817) (lf 12953329817)) (lf 1548349) (lf 16711885001) (lf 16712016089))) (node (node (node (lf 630801) (lf 3227941) (lf 630801) (lf 630801)) (node (lf 128105521160329) (lf 138553901154406) (lf 128105521160329) (lf 128105521160329)) (lf 9445602264933327044768) (lf 486445941139456036)) (node (node (lf 99516071190675) (lf 1089553) (lf 99516071190675) (lf 99516071190675)) (lf 11216124826914795126800) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 120409073868947) (lf 17046757502) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136309) (lf 62127843434569) (lf 140203907735759)) (node (node (lf 55528894275619) (lf 125356405981236) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 1794253) (lf 69826371108926))) (node (node (node (lf 647199) (lf 3195197) (lf 647199) (lf 647199)) (lf 11745452195) (lf 46734143692867) (lf 61029942616103)) (node (node (lf 2080579607) (lf 14227767301) (lf 2080579607) (lf 2080579607)) (lf 3557187603) (lf 113813212455107) (lf 15973843114)) (node (node (lf 1286293) (lf 14228267092) (lf 1286293) (lf 1286293)) (lf 136901614297241) (lf 6107603027) (lf 508966138500743216)) (node (node (lf 125906229469349) (lf 139650191573046) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 1826911) (lf 141304224751857))))) (node (node (node (node (node (lf 286739) (lf 17249050817) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 125356808634426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705567) (lf 69825364451359)) (node (node (lf 1695889) (lf 3244351) (lf 1695889) (lf 1695889)) (lf 4094009387) (lf 55530505183301) (lf 495453140528414758)) (node (node (lf 87421443301523) (lf 15301910628) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 120410416439491) (lf 68727060930661)) (node (node (lf 6375612447) (lf 15435874321) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 679955) (lf 132507192074449))) (node (node (node (lf 172037) (lf 3211529) (lf 172037) (lf 172037)) (node (lf 100617059377319) (lf 119860189937736) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 14967054497)) (node (node (lf 1712273) (lf 3342673) (lf 1712273) (lf 1712273)) (lf 15906218149) (lf 7822338331541218279556) (lf 62129454243881)) (node (node (lf 88520954929301) (lf 11274616839) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 1712333) (lf 16980484301)) (node (node (lf 14966841503) (lf 116558433779736) (lf 14966841503) (lf 14966841503)) (lf 279256166205636634) (lf 6308905030) (lf 679987))) (node (node (node (lf 1122313) (lf 3277077) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 131956025983066) (lf 97318121824421) (lf 97318121824421)) (lf 106115557171377) (lf 6913024035)) (node (node (lf 29138736029715) (lf 3309935) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 927851487757353094) (lf 128108608659625)) (node (node (lf 50031738707987) (lf 15301640199) (lf 50031738707987) (lf 50031738707987)) (lf 279253966913847318) (lf 14027448519) (lf 69826438291535)) (node (node (lf 3422871587) (lf 126455112319016) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 1794139) (lf 2072701))) (node (node (node (lf 9887797121271134814212) (lf 3326247) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 138555109113976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570601027) (lf 130307766132901)) (node (node (lf 117108525703317) (lf 11275378728) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 128107668906181) (lf 136904835670185)) (node (node (lf 2214830101) (lf 12080021521) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 14027448525) (lf 17114718415)) (node (node (lf 88253503491431971867082756) (lf 139650057355316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472885) (lf 14698586269) (lf 17114718399)))) (node (node (node (node (lf 1204357) (lf 17248952513) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 138550948364346) (lf 56627600613411) (lf 56627600613411)) (lf 11732696719070832541726) (lf 14967070927)) (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (lf 7315267629) (lf 97926681079912863791333380) (lf 16040927463)) (node (node (lf 711652314142883974) (lf 16107217008) (lf 711652314142883974) (lf 711652314142883974)) (lf 31339638579221) (lf 981897982156300482) (lf 68727060930605)) (node (node (lf 4228112407) (lf 16643981329) (lf 4228112407) (lf 4228112407)) (lf 136902151184537) (lf 46734814781461) (lf 132507057856721))) (node (node (node (lf 1220741) (lf 3244301) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 136352864600136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7084410014100092207262) (lf 2105561)) (node (node (lf 3422724115) (lf 3342687) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 1630279) (lf 66528037642341)) (node (node (lf 6789122479188201341064) (lf 12214255623) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167217803412) (lf 1941709) (lf 132507057823917)) (node (node (lf 106113677910173) (lf 131951596797976) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559979) (lf 51682550005782) (lf 2039991))) (node (node (node (lf 79791760605864921497911300) (lf 3195163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 126459138850916) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728417) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 44535120453701) (lf 136904835915977)) (node (node (lf 102815008792731) (lf 16107044871) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 14966972619) (lf 16175194343)) (node (node (lf 11208532131) (lf 139649252048936) (lf 11208532131) (lf 11208532131)) (lf 11658900734477227884572) (lf 50033282596890) (lf 8389492796))) (node (node (node (lf 1679517) (lf 3309867) (lf 1679517) (lf 1679517)) (lf 1342104577880981547) (lf 6644392003) (lf 129757943210148)) (node (node (lf 7822122132367603810436) (lf 12214902838) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132504104607917) (lf 8560226109437932765320) (lf 9150634525732254580904)) (node (node (lf 10537361557) (lf 12482723857) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 16174948559) (lf 62129856946281)) (node (node (lf 99517145063587) (lf 116560447045686) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 2072789) (lf 141304359002353)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 14631305306) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405471) (lf 17114587295)) (node (node (lf 1187857) (lf 3162439) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 125907571876035) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 16912523388) (lf 1253401) (lf 1253401)) (lf 33538930286629) (lf 5436448837) (lf 13429788193594314162220)) (node (node (lf 10805829783) (lf 17046683665) (lf 10805829783) (lf 10805829783)) (lf 9150418326558640242840) (lf 5704810516) (lf 9445818464107210014928))) (node (node (node (lf 73735) (lf 3162383) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 125358553464916) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421881) (lf 14564335777)) (node (node (lf 5570224147) (lf 3178861) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 56630151028807) (lf 66527500738601)) (node (node (lf 7969822190145161576584) (lf 1572871) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638441930775) (lf 7449747535) (lf 139104127590573)) (node (node (lf 106113677893785) (lf 98967321215016) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 136903762026697) (lf 139654621610166))) (node (node (node (lf 7379454313395251101828) (lf 3211553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 139653278580836) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545776) (lf 57731139018789)) (node (node (lf 83417800140907063963435012) (lf 1106053) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62125695688745) (lf 468414498119122952) (lf 132506789388489)) (node (node (lf 102815008776339) (lf 16912449543) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 16040845519) (lf 140203907735783)) (node (node (lf 1351717) (lf 109963242962996) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 14698504347) (lf 8523726942))) (node (node (node (lf 385041) (lf 3309873) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 13624729795) (lf 1062977070777794724)) (node (node (lf 30238247673875) (lf 1572997) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 1663051) (lf 15906463915)) (node (node (lf 12684894365) (lf 13422362641) (lf 12684894365) (lf 12684894365)) (lf 106115288719513) (lf 16174948553) (lf 508967238281003056)) (node (node (lf 125906229436579) (lf 131953610063926) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401632412) (lf 16980287693) (lf 17249067249)))) (node (node (node (node (lf 1597603) (lf 3293443) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 16644571256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117047) (lf 1827033)) (node (node (lf 663569) (lf 3195211) (lf 663569) (lf 663569)) (lf 11879686309) (lf 117111747322053) (lf 57731273498697)) (node (node (lf 252219172996694036) (lf 1187847) (lf 252219172996694036) (lf 252219172996694036)) (lf 270246767524986900) (lf 13758980293) (lf 16175177901)) (node (node (lf 12819095707) (lf 100065759117336) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 6376022087) (lf 9445818464106941382832))) (node (node (node (lf 1122439) (lf 3293455) (lf 1122439) (lf 1122439)) (node (lf 3837174995301750325284) (lf 138552693194836) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197744825) (lf 6913040483)) (node (node (lf 10403094675) (lf 3342701) (lf 10403094675) (lf 10403094675)) (lf 4058562945784431853606) (lf 98531217785703672605851654) (lf 66527500509225)) (node (node (lf 50031738724379) (lf 14227767303) (lf 50031738724379) (lf 50031738724379)) (lf 34638307581975) (lf 6375989319) (lf 62129856897103)) (node (node (lf 7084274890716363292816) (lf 109962437656616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504365) (lf 14564270233) (lf 16712016057))) (node (node (node (lf 237573) (lf 3309861) (lf 237573) (lf 237573)) (node (lf 6789194545579406164104) (lf 139653412798566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602263833815416992) (lf 468429893160960036)) (node (node (lf 117108257235091) (lf 1187973) (lf 117108257235091) (lf 117108257235091)) (lf 11216124826914660876304) (lf 128107132035271) (lf 128108474212521)) (node (node (lf 837756402579759250) (lf 10200743953) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 62127843418185) (lf 140203907735727)) (node (node (lf 29140078370853) (lf 126455917625396) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 2072795) (lf 69826371108926))) (node (node (node (lf 647215) (lf 3277117) (lf 647215) (lf 647215)) (lf 12550791339) (lf 55530236715075) (lf 61029808365639)) (node (node (lf 3691192343) (lf 14228168788) (lf 3691192343) (lf 3691192343)) (lf 3959873587) (lf 13893214411) (lf 130857723052202)) (node (node (lf 1548445) (lf 14630469649) (lf 1548445) (lf 1548445)) (lf 106115288703145) (lf 5704933443) (lf 141303419363565)) (node (node (lf 125906229502117) (lf 12886425658) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148527) (lf 6376087631) (lf 17249050873))))) (node (node (node (node (node (lf 548883) (lf 17249018097) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 126456320278586) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216672815) (lf 8523604047)) (node (node (lf 1302663) (lf 3277119) (lf 1302663) (lf 1302663)) (lf 7315234859) (lf 55531042054213) (lf 468430992672604198)) (node (node (lf 100615582834835) (lf 15435874309) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 13893198019) (lf 62129722662989)) (node (node (lf 2080595991) (lf 15436226662) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 6107586627) (lf 132507192074417))) (node (node (node (lf 303109) (lf 3227913) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 125357748158536) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 14966988961)) (node (node (lf 1204243) (lf 3162463) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 8412634141899923931268) (lf 66527500755017)) (node (node (lf 101715094446217) (lf 11275395112) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163456660) (lf 15906513101) (lf 16980484269)) (node (node (lf 8191210140627843104918) (lf 119856968712216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205571098) (lf 6308904982) (lf 6577340466))) (node (node (node (lf 40134926082057) (lf 3227927) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 136354072559706) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728441) (lf 13060754226330580041762)) (node (node (lf 46730922074131) (lf 3342703) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 1035941177416278150) (lf 136905372803303)) (node (node (lf 10404224882845128286226) (lf 15301927012) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 279253416822489110) (lf 14966989007) (lf 69826438291503)) (node (node (lf 6644097059) (lf 131952670539816) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 52232909905947) (lf 1024108))) (node (node (node (lf 1286289) (lf 3162411) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 139654620758136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 128108474179749)) (node (node (lf 117110136316053) (lf 12080021509) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607919) (lf 128107132035209) (lf 9150666052579048063176)) (node (node (lf 4093911069) (lf 12080783412) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 132505178595533) (lf 17114718383)) (node (node (lf 88255274378863047984037892) (lf 102266795671606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472877) (lf 16980336845) (lf 17114587327)))) (node (node (node (node (lf 1335429) (lf 9482770506747171700928) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 139650460008506) (lf 30239724216359) (lf 30239724216359)) (lf 11732696719070832476190) (lf 17114587355)) (node (node (lf 1695903) (lf 3195205) (lf 1695903) (lf 1695903)) (lf 4094009381) (lf 97926681115943859833552900) (lf 16040911047)) (node (node (lf 819738705199775878) (lf 16643981317) (lf 819738705199775878) (lf 819738705199775878)) (lf 33538661834789) (lf 1679437) (lf 68726792429645)) (node (node (lf 6375596055) (lf 16644186232) (lf 6375596055) (lf 6375596055)) (lf 136901614182553) (lf 5704925252) (lf 141303419347121))) (node (node (node (lf 1351813) (lf 3260685) (lf 1351813) (lf 1351813)) (node (lf 8486322024707362447494) (lf 138551887888456) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751483038) (lf 1777825)) (node (node (lf 5570207763) (lf 3228003) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 4899528771) (lf 62129454227529)) (node (node (lf 7969714099905612644488) (lf 12214919222) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366241058964) (lf 1695823) (lf 139104396091597)) (node (node (lf 106113677910169) (lf 136349643374616) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 14564368585) (lf 2089191))) (node (node (node (lf 110512261243017) (lf 3244315) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 131956697071716) (lf 101716705222821) (lf 101716705222821)) (lf 106115288670369) (lf 55531981545509)) (node (node (lf 46731190542357) (lf 57349) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 40136939708425) (lf 136904835915945)) (node (node (lf 102814874558611) (lf 16107233392) (lf 102814874558611) (lf 102814874558611)) (lf 12819292311) (lf 16040714443) (lf 17114734831)) (node (node (lf 11476967587) (lf 100067638165556) (lf 11476967587) (lf 11476967587)) (lf 106115557187765) (lf 423388398255423514) (lf 140754468831420))) (node (node (node (lf 1679533) (lf 3178801) (lf 1679533) (lf 1679533)) (lf 1342104577746755618) (lf 3615931174303144902723) (lf 1062977070777794724)) (node (node (lf 7822230220957683957892) (lf 12482723845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132504104607913) (lf 8560262138234951729288) (lf 9150666052579047833768)) (node (node (lf 12684861595) (lf 12483436602) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 14027432137) (lf 62129856946257)) (node (node (lf 125905424130211) (lf 119858981978166) (lf 125905424130211) (lf 125905424130211)) (lf 7084401006900703232156) (lf 1745053) (lf 17249067261)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 15302393956) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117051) (lf 140202699612367)) (node (node (lf 139273) (lf 3227975) (lf 139273) (lf 139273)) (lf 11611234469) (lf 117111747289283) (lf 1908841)) (node (node (lf 13745439023113) (lf 17046683653) (lf 13745439023113) (lf 13745439023113)) (lf 33538930286613) (lf 7315529805) (lf 16175177957)) (node (node (lf 12819112095) (lf 17046839422) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433495704) (lf 14564368581) (lf 9445818464107210014896))) (node (node (node (lf 188423) (lf 3211535) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 126458065109076) (lf 22542605918217) (lf 22542605918217)) (lf 106115691421873) (lf 17248755873)) (node (node (lf 3422773267) (lf 3195245) (lf 3422773267) (lf 3422773267)) (lf 4228243495) (lf 6912811079) (lf 57731139051561)) (node (node (lf 7969822190145161560200) (lf 1572999) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307680295) (lf 5302214727) (lf 9298240007367613317292)) (node (node (lf 10805813401) (lf 100066832859176) (lf 10805813401) (lf 10805813401)) (lf 103366643761306) (lf 119311307448473) (lf 2039929))) (node (node (node (lf 237585) (lf 3277089) (lf 237585) (lf 237585)) (node (lf 101716705222793) (lf 131956831289446) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595545760) (lf 59930162274341)) (node (node (lf 83418980732527781374738436) (lf 139269) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695672361) (lf 468418346611163144) (lf 132506789388457)) (node (node (lf 120407194820755) (lf 16912539772) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813353) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 29139809902627) (lf 116560312827956) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 122060489179290) (lf 8523726910))) (node (node (node (lf 647185) (lf 3309881) (lf 647185) (lf 647185)) (lf 11611234467) (lf 111063963566275) (lf 1892455)) (node (node (lf 1677910035) (lf 13422362629) (lf 1677910035) (lf 1677910035)) (lf 3959857203) (lf 1486230763086635074) (lf 16040681643)) (node (node (lf 1319069) (lf 13422960712) (lf 1319069) (lf 1319069)) (lf 136902151184567) (lf 8855378520966094717072) (lf 508967238280806448)) (node (node (lf 99517413531813) (lf 136351656640566) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 16980287645) (lf 141304358904001)))) (node (node (node (node (lf 873787397950718084) (lf 3326211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 16913006716) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 1827025)) (node (node (lf 1187977) (lf 3342667) (lf 1187977) (lf 1187977)) (lf 12685025453) (lf 125907840344261) (lf 57731273498665)) (node (node (lf 252215324504653832) (lf 1105937) (lf 252215324504653832) (lf 252215324504653832)) (lf 252230719546621972) (lf 1679563) (lf 16980484325)) (node (node (lf 14966579355) (lf 102264782405656) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 6376022039) (lf 9445818463007429755056))) (node (node (node (lf 1237127) (lf 3326223) (lf 1237127) (lf 1237127)) (node (lf 3837174991453258285064) (lf 139652204838996) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691323553) (lf 6778806339)) (node (node (lf 10403111059) (lf 3162479) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 113812943986883) (lf 132506789404901)) (node (node (lf 32437673615379) (lf 14228185172) (lf 32437673615379) (lf 32437673615379)) (lf 279253966913945638) (lf 7449731143) (lf 62129856897071)) (node (node (lf 2617548835) (lf 116559507521576) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 16711884953) (lf 141303956185273))) (node (node (node (lf 368669) (lf 3211559) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 136355548954736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 486444291670442020)) (node (node (lf 99516339626131) (lf 10200743941) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783085) (lf 128106595147913) (lf 136905372803273)) (node (node (lf 981871590655615122) (lf 10201735192) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136297) (lf 12396576851988690042896) (lf 17114718439)) (node (node (lf 55528357437477) (lf 131953475846196) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 1794205) (lf 17249067247))) (node (node (node (lf 9961593105864873607174) (lf 3309885) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550758563) (lf 46734412128323) (lf 56631493189671)) (node (node (lf 3691175955) (lf 14630469637) (lf 3691175955) (lf 3691175955)) (lf 3691405347) (lf 120410282221763) (lf 15839346858)) (node (node (lf 1302559) (lf 14630920282) (lf 1302559) (lf 1302559)) (lf 106115288703129) (lf 5704933395) (lf 132507192107217)) (node (node (lf 6641602578041397330052) (lf 109963645616186) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148511) (lf 8523604059) (lf 141304224751809))))))
set_option maxRecDepth 524288 in
private def p2471313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28404f80e706fe187409b462192ce25cc5f08be313262fb44b78417014602843108bd88fc711643f186f897db0f043e54beb81e6169a5f2c0a501462f925f4c21306852f9e36486d5130e18f44c14be58e9e1e725f1c5ed17512f865d480850102176430d4bdf814a028c3ea87c70e721c0c3cd4bdd8e0a1f1a5cac63d17292f6e1a187a30d092f665d6845897af039c09b4bd58e061f1a5e9c7030f9d2f460618bd087270e4c073839697a311e42cd4bcf83c22b225e6c1e10cb92f2e39c87d497931c0c32c4ad795ae01fa5e3c73b0fa92f16068831e9787084c3424bc18b921f5427a8bbf8e721be25dec7190f9d2eee05180a106aa2b444b94bb98af22df25d4c61d175225ca5d9c79d0f3e1d5439489870d36260a5d4c62112f62ea42fd8bb312be2ede2bc80a301422aac5d0896b01a2259c1b6845d07760f943e58992976b1ec44b54bb38142027c0978bb181862e825d7c3fb0fb12eb61dd87ca97571ea44c74ba992f617ec0798ba78af2169a5d2c5790b1d2e8e1bb896a974315e42c847ed8fda1f3a5cfc4b70d0d2e761fd840108b20f544b74b9b86da11725ccc4850cb12e5e2c18810972b084c3434aa7923a236404a80c7019e2a3a40ac8cd1029205e40b8481154d2a6654c807e972712b42d44b9181fa16a25c7c0fd06852e3617a834096f7028c050835b16f625ca5c5c0cd06392e260688b00970f1c0c5644813895a204c32c4b859052019232ac6550b252e0e2bc8b7897031acc5b94a81950220aa409c47909d92046409881096ff0fec1dd845896fb12dc2d24b7b96ee25aa5bcc0d10b212dde20e845a96eb034418e4b73890e1962462c07f0e9220f445588c496e3232c44d43f388e6147425443f187e601ac1f84b6f90062db42fa8af096db1f3c2fb8b16965b15cc5964b6b86e608a41324b698a4e148c3354b678be22bfc5b2c7cf15e317cc5784b638a3e14325b0c52909492d6e29484a88e6b2d6c39a8aa296bf19c44824b5d96b61cc45514b5b8f9e0f9c5514b5986c6011c0914b578d3a1a7c4de4aa38bd22a8a5aac389037604d25a9c5bd0c752d461f2832a965705dc58b4b2985de115257dc79f058a1e5253ac7030cd5233e1518070907f2cec475468b907e241a02ecb29121e03f4475805d06d20d9c47188e711e60d543d9890714ea0eec57d405d9656239c07e80fb11d61ecc48387b1122e017446b8027004a008c18f8ae302461e8c0d58853102620d444088cf08160adc15d868b0b461f525a7c07f08162cc641d88c3110d2cae59480fd01f623cc475836d0f66241c3d88917121e03cc0128023160e048c47d8b2b169e242c40681a911e60db402e88d70356214c4098835119e0fec598845b05de238a5a7c0f30e762bbc3ea83fb0b460d4c104868890f7233443d4b4d896e1a0a5a5c027004a2cea5a4c1fb0dae2d1e38b866c963314cc58c4b458b320cba5a1c37d16112be61be8af8914f232c4534b4185c6114a59fc3cf06512bee1948afb03f620fe5738902904301fc410883e967b056c2eb4b3b85ea0c7a59cc72b00e12cde3a287d494eb0d5453a88d900422c1c47d8ae7120607ec19483e107c601c41f284a312262cd63398b338e061f2253ac6a7160e23dc53a88fa9663009c011836d06a61ecc10489070d5208fa597c4a10cd52cb6395879e962f1cbc58b4b2b8d4e29d447b4b2981fa1eb44754b278e762c9631e8682964712dc590c63d0d0d2c7e58388fa963b18f439d86990d092bee34d8afa96370b340494b198a6a1f5258bc73100e129d634b869b0d52240c53a88e29097232c4254b15834a10c2589c7d90a821f5a588c07f029220dc426c8cd10992c3e382869915912c362d2853f0fa92c2e3a087d496130bbc22d4b07805200945804b058eb615b43cd4b03894601c2580c5790b252bfe39a807095a700a40128ad295fb17ec3ec4af7882e2a22467c8d7119e1f643eb854115ed2bee576890295f30bbc22e4af78e8e01fa57ac38b15e70bbc1324af187ce01c2577c73b0fad2b9e31e8ae695db07ec1944aeb892a007a574c70512052b9e01480270cb92b96464886095c70bdc570c027004a0c7a56fc6d515bb12842794adb8e3e1f3a56cc4bb0b4a15043414ad79072225e464889695ab16042fe84bb0b492b4e2bd859295a30f9422e4acf85ee0f0418d4acd85ea0d5c18f4acb890e1972564c63d0cb52b1e385870d00c92b161f08070958719c4336852b0e5a01c2560c6710cda14ac2524abd8aa62af255fc74d0e012af616880929577142c13f801e9573040407f8a84956f030c2c84ab583aa19ca559c41507652ac607e8340955f121c2c74aad84260cfa555c0fd0b4d2aa630c861701252a9e40a800a954b032c2c84a8d8016078c5464aa38bce01c2550c42707712a7e37d8701054e14840384a9d859a074a54dc7670eca024a54cc837152f019454ac81710552a4e40980cb102320440054a918a161bfa547c00b151b019440888cb10512a2e41a88cb11411c96393872500e12a261e783b2950f10043eb4a85842a085c541c00b00fe205446688369503205c53fc83700fd29f623986f894f70de409a4a7981c2166a53bc1ed065929d625081fb0ce129ce4ee86a113bd29c651b86a1147129be4f48a6d86b6274a535ca6b14a2296434c8a5e94d729ac52686a1149d29ae34d86ad14ad) (q (ReplayFast.packedGroup 6 0x1a6c3538c6305de28d46368a2295d715d40dc8c6a82170dcc085835304121ec451f87b3146e2bac51a8b3d144612dc34487390e7628e438b82ef0dae20343cb4b3d95d628d41b9810b06a6088411287b1147e1ecc51b86dd167a1ce439d8a3918af0bbc6384b3d86a6082449f897b0d0a1f5434485fb0bfe12b45198b3d012606cc0ac81a6967b24fc47e8c770a122cf400f4b9f809e06ec2de813495d70dcc085835304121ecc51b863d15d62e7c5114aeb8f6628dc31e837302160d4c10487b1147e315c3428a390e720d4617786e318e1042e1b987ad14761ecc51b80f306a2042c34b8a710d361a9c63182ef146a288c0d4826518d2013c02289d7134a0d9c090410b86e625ec47e8aeb190a042c51c82ef0dae320e22d845502ea0f445968070821703cc3d88a3f0f6628dc39d810b1906288c643c4b718e53216575835101e60dcc3d88a3f0f6628dc49f897b11fa28d46428a3905de116c22a819502ea0f3c1e88071190e288c62885ff0bb628ca643c6e304ca097c027820500320432642c7b3146e18f43d88a3f0e76042c6418b4d1445042e39d893f11fa1f542fd85ff021628ca641caeb06e623f4083804f037616f422b8c79026d2bae5758c81901a28e263fc16b07652bae1a880f306e61ec451f87b3146e24fc47e873b18fe28d43ea85fb0bfe28cc63984ad096e288c575810b821624fc4bd8c8095d716f45754c81821a02fc1dc85d704fa14240494aeb8dba041c027826309de07bc5754c7398e61a0a63fc7b1147e1ecc51b873b06e618f43ea8805164e28f42ce87050f4e196c3e481d5061e2cfc4eb4c7d87761f2263dc7050f9131e61e783d301dd31de31e8a35092a141c23b4c758b0228ca639c7a10b5131c640685750f3931be4bd88fd08b6114c40183bb07a60f4451e87c900e21c0c2b8879898db06e4406857518d72ce43cf4c6986e62aee1e78aec8217056408583b91576175a633c4fd0a0e01c400f83d318cb053c1d94c63946e25ec47e869714e21a6c35486a7146a26fc51182ef08a60f4c1e88b3900e2318624f866a98bf0ee41d8816f153d31761aa835b13ae0f3c2294c5b8e061dea62cc7030df52ce63968b38912b232c44a4c578c7a1cec3424c5585fa10041d24c53950e27a2628c4b70b55313e07e85aa989b102430487d8989717dc2fa8070989317c42f98070988f14c42d24c4580da01bc1f74c438d361a1a620c32d065205e40764ac1958200c43384c3f8c7a2dca61ec1ef0cd92c6e0208b1a98770b943ae879c987300b4018859a986f24dc0494c3585ee0bd44f34c3392a6024a618c8cb1069302e4c38c2f1326260c03385d912f615e42c7848712ee1f1c382898b0d92302a45fc8cb117d30be2ee8066985b01fc081883b11862122615c2f7063530a624384d29747019c2ee8ba297c7029404f84ad096e2f8a613c6990cb12e8e5d18bfd8bb2019a5d1c9930f56261c30e80a5014225ec2bc8bfd0c7616fc2dd895f12ee12dc613898b0d462e8c34186430c8a163c2c887c709061c345534ba38e762e8a613c579155e260c05280a30da61c5c3cf4c258b46135a611c1e115992f3631e869f179930865bf87d6983f18f43828b72983b1ce437d4c1b890e1652603cc07130d306622983fb0fad305e05f83b2982b029404f8921010a13c4279849309912e8e3d48996973b028c05083fb173a2e8c22d4b9d814602845ce4c1385ea30462c08c0f8c7a1e9a606c50d0df1302e05280a30e0630263a68798980f1cec3414bdb97b6262a601c047047d2f0639c87d680cf18740528067014218ec5e08be1132d2ff6405897297b720344b94bc197b6264c4bf8bd50bfe16045e04bf7814a028431d4add814a027c56e4bdb80ce187405280a10c7620144b94bb78d862cba5bdc6d5165d2b460fd86c50ce101a623c858e80cf2dec4c7806900ce16c42fc85bf12be25ec3168b8312ce25cc05180a107022b425bdc97f0c5a18740338069176e17fc4cb8bfd12f617e45bd8bb497671b543cf4b7b92fe17fc4cb86010bfa16045d0858f17ee2dec5d98c0307f61fac39c8bdb0b46301619e868897b7247404a88d90b5212dc25c89770b7a257c0638a8517b5300e48e809511b2300c2d48345068212e41808a849807247404a88d90b4603f44af85bd12ee11ec55c86870f460cfa5d9cbb30d42262a600c83900fd2ff64bf8bb70bfe265c2c085af0b662ff44af4bff8e9e1faa5fec9770f621ebc4b5898717f703f45efc4b70b512ede4bf85810c5a247404a88d9176e265c2e485cb0faa1f642d285a7057614fc0c6846900fe20dc466882b113a2fec4bd85ed13262f7c3e387cb1316058c5634bfb8b1e144427b4bbb8d7e19aa5bdc35516f62eec4b34bf981e604b25dbc97f0b0218b42d28bfb0bda2edc2de8bf912ed2ede4bd895f176e25ca5fdc97f0b02169404a88d913261f1c3e585c90b96144c0b182930a6e11a444dc0651052232c44d84f697f312dc5fbc7af130d2ece05280a30d2e2eca5fac6d712c52fce23484f697e316042d34bef8e721e6a5f5c58117d52f8e275897697c31fe44b94bab84fe0ee25d4c7050cb11f8e07985aa8c3b2f8430e8baa8c431c0c336461d97c22ed45f1899312e618744af8be10bf6028c0508aab06c203f43d285810f961f1c1a0897f07761c0c1fd85d10fc5187631089731752) (ReplayFast.packedGroup 6 0x23ec49e897b11fa1ce43a18741100a28f4626807f106e2334415883905d21f1c3818705158e1be451a8161157601c44eb851d05ea0d6c1e48ccb990a19d241cc7410e86042c4f686cf1476092c39d883903762eb42294839846624fc4bc893d12f623f44d2805301fa0d8413288390412332655587a5068532f665e8092992333246484cbd997a0eca664c7f90d9e042c3da86c519632f7451a4a958f921dcc65883c9078e157454a483180ca22ac4184cc78f921dd414582d8998b17fc661c5810b49330607e8361024220e42d585a7099e32fe3d08658997b055400f4a8b8e0619ca367c38b10161b3c5458a3905de116c1c5862f0f8532ee31a879e99731e5c293879c996f2aec4eb4a8b92f21ea451f88fd12f60e2c4058a8b147a1eac51b873b021627b41258a23096e1f54303893d0fae101c626807f106a232c4378837119a20ac11988fb164e28d455d89d7196232d65638cb387921f2a658c7750f920f1c16c46cf8496288c36d86cf0dc228d451b8a39096e1ea45938a3e99131cec3d58a3696630bd407e835906852a2e1ea87cf08aa115c150852d02ee01c2125c24b071226941be89d7021627b417a8a8b0466132c1aa8b31147e03f41a08343041224f447d8979080e10246538c890fa9329e303807f107620d446188cb10ae208c026811f024203340d54c89994e322451b4caf83721162656c63d1469329e39c873b06a228e2598c2f5073225e447d893d0fa2328c07e834306820adc3d78a37192a31cc25d84b9194e060c5984ca78242047402680c5104a205640a800a99471ce43f587af0bf628dc07e83430d0216aa545c10b13da092c1be89d705ea0e2c1c489a506aa132c1cc823312f224f407e834306820adc3fc8a3f0812305c3ea8607101a201403f8a39147a20d465188cb0e1a1c2c4378a8b05b21de2652c0c50171328e3e38a3c982f082460b8a3f0f6a32263688caa982f25e449e87d10fee1ebc51c8ca5146d2e7e16c8a9580ca2a54438489191922242430c2af055a0cfa409c27d0761097e13e82a88497042c4f6897b11fa092c36e8abb13ae0bd45cf89a506b2204c174825f07760f4c18d807103aa127c338425f8496097c36e881305d225ec47e8457076605ac650481384961b7412f897b11fa328c22a463788aa3224133424b982e097c51a810b13da2e7c4d280fd194e28ec1b0863705de28e459e82e305a60e641198979127a1dd43bd8739195a156429a8a3f0f6a2f4c3a188390b56204c256824b0d2920e630487d300fe0d141a0883905fe2324430821a995b1ce43d787eb146e17ec55487a51555305e12f8a35021627b45cf89a501fa329c51d83610c6e0bbc51c8b3d05c60b4c1cc86d104a228dc3da8b3f13ae0bd460b4c77919a223a31bc10b13da115422d83bb079e06a44eb8c7705ea0c6c31b8342994f097c3728c798b761f0a5cfc25f11fa1142409c5a70b561e844094451809e11445cf4c63946e24fc4bd88fd18c61ce462f8ac904fe07541188262982f1dd4554c7d1127e25e449e897b0e721fac2fd8aa9146616042d385a502021a04649833e967b1c0c3828a3d07aa1f3a349c5c10f8518de0ea8b3c88a316f40dd813718f2115a12fc10b13da132c47e8c17101628ec12f82d305de11442258a39076618dc36e8abb13ae0bd41ad8c8d0d26269407e8341068608243fc8a3f0f6a201451e8ca719571ce43e98caa991b02f40b680ee8c6f097c22583b105de28e422882e905a6042c4f6880b1476305c1cc8979127a23f451a86370656275c17a835b0d26269407e834106860adc1048c8d147e1ed420486d1193a098c0228c77023e033440281ab147a214c38288cb0eea20d43a0807e995716ac2568694993b073c1024c8d92f224f43e887f10f5e28f451b8705194a1dd2349c04f025918de12f844b07660bbc51c82e90216202c49f897b11fa02f40b680ef00e22cfc0f681d5191a12442808477098228dc3da8ac90fe2327212fc10b13da202c51d8c1712f623f431b8a350dba2aec4eb82f506b61a4c4d280fd06860824132825f18ee06a422946938dba013c13381d503f20c7c061812d036a328231bc80b0ff2320408587b50da228ec4f68805147a1c143e483bb08a606a431b863918ee13c4349826499531c1463e4ca78eea1de43858a8a994b324c34081910b553236646801e993f03f44d24c77808a013c4d280fd06c2048260bc10b127e327c63b810b0dba24fc4bd88fd182e328e1e983d1194301c424f87210cd5327e085893f18ee28d4640893f0216327c51e88fd0e0a3284088819518fa114a650c04f0b7a06ec09b845318f302ec63c4c9f87aa305e2298c17032a044a63bc44b182e31dc0894c9d8e0a28f264dc7f9147d32661048342992f1f3c51e4c95842a1914342466f92f623f41dd83d507a60f4418d866f14792a2e51f8979127a1f543eb8b190abe06442038a8a8cdf01c40ea849f0f921c0c3374c938e7a1cfc598c07f1662103a5e9c73b18d228f41ea845505a62f4c3ba4a8b951601fa648c8051479323e13f83b0991b02f41d94c8b85de28e2644c3bb190b075418d4c7783360eca636c4950cd5097e1dd844b04bd31a638287750f920b4c1dd845484bf0c6c0ea825e98c718f432d87750d0a07541698b3d84120972085c97b11fa0dcc3d987ad146e28ec085869714e2))) (q (ReplayFast.packedGroup 6 0xf5451e83d112f623f41e980710776091c1258697197228e436787ab14761ab451a849f166619aa367c24710710916123824b0d2e24fc4bd88fd0d9e0bbc51c88390f5628ec356824514692a56049814d00e120e6125869714e228ec1c58c788d9f091c125869712f623f422a8459071628ec63881b914721ab451a86cf1941091e125824705de28e454a8b2b14461ae441c4b2b965628ec12382ef1472092c3568a35152a23f449f869708960ba4171897b16792cae3d58a95848e0bbc1258a71101628ea31cc66b0cda12540f78c65003d091e125880b1476091c51186b91901123e1aa835b196d091e405824b0d2e25ec47e824707a6111c22683d100e231bc51d869714721ab454a4247901a202c51d8639091e092c51c86ad146a23f449f869712f6091a367c3b105361fca123c3b1076609fc13e827916561a54123888f0ce201c424a814f003d18e6229848f11fa24fc4bd86290c721b3a554c5ff14651fce0fc866c8d9f0ec413f827d04f22cac3678c670aad123e4058a3b04962034538424984961a5c49f897b11fa1ce424787f305de0ba451c8bd3147629c435c86ad144628d412283d31941091662f827f05d20b8c59583b3048a1a54390824900e205ae0b584568fe7092c24787390d2e1fcc1e9897b11fa0f440388cb914721db45544bd38f52322451f47f3891e1ce4125869708aa0e2c51d87f314461ae43598bd314711fce125848f08aa0e2c51d873907121fcc51f8c1706fa275c08589ed05ea26941aa869701fa0d0c1a082091955305e39c8697146e29c434d8bd38f2e1c5c51a47f38d2e1ebc6388a70891f123c64046cf8d9e024a247c73904961a5c49f897b11fa1fcc17182e90896123c51f873b146e1eac51d86b90d5a288c51a8b3d848a1c8403883b30762053c13f86f5003e2cac24a8476848b0ec413f8b2b0d2a09143364b2b8986130465e47f384961db43f98aa987760f5454dc7c914792a5651a888f8e421be428e866a90731eac51d47f38496042c4f68399101628ec35c8a2310720d541c4837d134a275c07e82f50fe520e6125880b14761ab451a86b91446042c4f6839908a62aec0dd89d7134a0bd41ad80fd0fe70d0c60b83408d9f064c1d9448f8ed6092c3f98a3b0f5e29c212fc19f0765092e41c897b11fa092c51c82ef0d9e2eb4247824b14720bbc41c893f12f623f422c81b90366223c31b825e911f24fc4bd87531529097e3cd87970ae615b412a807104be024a367ca3d07aa116459587ce8c6f1c6c38e80708497092c511848f071226941be89d7021627b41aa8a9b107208cc4bc88fb127a25ec47e86370d9e20de51e83d50be620d639287ce905309e41d846cf85ea20a231bc83912f623f431b8a3d07aa1f3c1d981710e4918de54d86cf1476092c511848f071226941be89d7021627b417a8355198e03f41a0834304123332247c839021627b43678a3b049624fc4bd88fd091e28e4177845508b60eec1e783d507a60f440dd89d7147a01c402982f506b615cc3e4831b0c6e1c0c0ea86d70d961e6c12e8a35146e1ce4104864d0d09123e54d810b13da092c511897911f624f44bd88fd167a275c247883505a60ba43bc87750ab6333c415c7d7080e102403f8837119a20ac65a4835907211541dd83d50f9628f2247cb3d13ae25ec47e8bd305d2333c59e89d717a60ba417182d315361d043a1810b13da1b3c51d835b05ea20e41258a23046625e447d893d18c61dbc382870b189a01fc41b8835119a232c415888f10462aa4024848e98c71cec39c893f12f623f43bd87c90776115c0d481b9036606ec0388093134a13f464586f90e4228d25e9c10b13da1b3c51d835b1072092c6314b3d8d9e28ec54d8839021627b41258a23046624fc4bd83cf1576115422b8a3505a60b8c0d481b30376024c4d28bd3167a322c3ba8c690e06325a645c52f12f224f43a1876f198130c6618807e967b20e449f897b11fa0f3c22a845705a60b8c17487790ef62a2439c8703032605ac0498071158f13f437c4a9b947e20e408589ed0496288c54d835507120df44d289d705ea328c07e87af190e28da554ccc7158d2a6e41c810b13da1b3c51d824b167a275c1ad8c6305a60b8c1748c8b05ea25ec47e8aa90eea2a6c667cc4914792a6e381893f12f623f43828a35199e06cc0498a9b0c261faa667c45707760f4c18d807103aa3266294867295530e6455487af146d318e17a893f12f623f422a845b077606ec18d89a500a6075407e8c9904b92cf636788390216092c49f897b11fa0f3c55d845508ae28d417782e3147206ec02987af167a1b9c63148399072320264dc29106352a563a88092891f135c26c8461091d2a0615d82b9067d20e608589ed0d9e28ec1258a23046625e447d893d10720d541c4837d134a275c17a8c9b01fa0d041a18407081208244028a3d198e33343ea8a950c0e2a045634ccd8812101c07e823312f224f439d8741146e01fc655883b0d8a230c51a88570e0a06ac66048298fae101c2048a950e1a331c56388291056232c466883510e201fc16c855b0ef1331e06683c9063932460fc8279055120e608589ed046625e447d893d0ff228fc41c8805147a31343eb87d5080e181c03f8837106a2334465882b10de331c3828ac7146a2aec65989d69073042c4f686cf14761fe451f8c9112f2) (q (ReplayFast.packedGroup 6 0xcb262ec7830f161be2621c1a3022530fe35886bb14a1015604f8054983f27c44a989ce982f269c07e89ee981b05ec2cd4bd385e60a845e7c2950df52d9e23984971579253e00c894e964f18f410985a18f4e1a1c2d08342957b1be44a1873692b71bec4abc673127f073c49f495383c22b3a4a7c0e112970cb419582a30401251e285847692871be414d8700927f0a5c0ff493b94fa128c606493783be2b22367c2f50d9d24ce4028b66925f1a64593401f921a007a495c8fd125d249e47a892a924723b44934921922a248a48fc9111241237648c891e91a323e446848cd91d22332465c8e11195232648488c89187241446148b791ca22da459c8f1116522c648088b08127237404948af91ba22ba455c8db115500f6015803c8067234c019488b8042222a46ac02f15790156015805480a300ac02840538056014a025c0970095012604b8048809b025c026404b806a012a024c0350091013601a804c812723540494017802e024a00ac0150125004e0098092803f253c00f492f927e007a495c937003d249e497801e9247255c00f492192a6007a48fc95b003d234649d801e919b24ac00f48cb9246007a464c94b003d230e4a3801e916f249c00f48b39266007a458c943003d22be490801e9157247c00f40898112007a043c087003d010e021801e8083010400f403d807a007a019c033003d222e468801e8117022c00f403f807e007a032c88b00c9002e445800a90cb222c432407f915601fa40ec8ab103920be461882e903f230c40f481b9186206a41dc8c910752066464881890b7232442d48479192211a421c8c91085209e4648826913b233445b4881919a2272434c8cd10d12106466884090cf232c440483d9196219a323c8b30c8d20ee4578646906722c4323407f907a01fa417c83b00fd01964198064905b20b4032481f905e0192005c81f0015207640e800a9037206c00548199032002a5b0c73b19252d7634e8c3e957300dc55c4a8580722a125adc6a3183d2d2e4018b5c967b18f46214b2b8d3e2f3a575c35b16950b6e04d82da85bb026c16e41ab813206aa06bc02501ad0b6604d82d883d3009c0f441e5804e07920f3c02703cd040e01b8102843700e410d42198072086210ec039043912f601d84bc891b00a4246448b8052122a2afc09d0abd012e011804a8093008c0244561813a1582026c0230099035601280d4957b0a5c64e4abb87022cfa54ac37d157520e60188b60906f00c45ad44c980861322262c0430989131e02184c680ab00f402a4577814a15da075c02d01d503b601680ec81df00b407742f381460bca178c0a305e106f605081bc80a300f40284053807a014a3bec0431579043601f810c822300fc088410f807e043a117c041045d08ae020822a822700fc08944a580621292078c02d01e1081e017820684630104118422d808208b2254c0310951129e01884a6895700c42554205805e0812100c02f0401080e017820283ff00bc0ff46f3805a32321f9c03107e51b3e3d182ff03ca196a347c7210cd9123e027813482171a3c4bd88fd106e042c20b8a3f127e25ec209841501260fec247468f8216105c51f893f12f6104c20a809307f6201451e848f8f8e1f643eb87030bfe1ce4247466f8a121bfa2b8c1b908b9123e51985090df111460da845c889b15542a3879c84a71e5c2a4879e84971c0c28487610df1092602784f0848f14242ab424586b22ac2085c10b1446091c51b824504961eac51d86b91529091e125869712f623f435186a70d3a28e451d8a3505de0e2c4048c82821715c4122824b0f5628ec0858aeb1469042e2b8824707a225ec47e83d300e209141258697093e042c347867116d2094c276410b8ae21eac123877d147e0f3c4eb810b13da28ec1ad88fd089a09242288838848f15c43d58247048a1d343d7848e848f09142b8844d08aa0b8c12586970f5628ec1778a390d5a28d449f897b11fa091a226c6f3049609142b8844b0d9e042c4f68a3b089a31745958a35079e275c17a86970cdd2cae51d8aeb8d5a2a563a68a388de715c4122874d0de520e64d2883913d91bce2b886cf1476092c51c86ad146a091434b893f12f623f43fc848f15d60b8c123448f947e042c4f68a3b049628e43568a35091e09241c4837d134a20e44eb4247848e1c8c37987210ec22a541da4aeb8ff228fc3678a3b021627b424782491576114c4eb81bb134a20e6265823312f223ec49e80fd0faa1824653882b880e1f5a3bec5710ebe0912367c7ab0ae118e602781368ae3092c34b897b11fa28dc31c86cf07a60f44038877d147629c434d82ef0ae231ac51a477d87161a5c63c46cf8c7228dc125869712f623f43678a3b14e21a6c1778a3515d61162367c38b08aa0bbc41c4639821627b451b824504961a5c4bd88fd101628ec538869b0efa28d4247863907760f3c1e983d113ae01c417a849f199518e6125880b147629c451b869b146a09143be8697127e25ec47e82478cd619b431c849f03f201c2122c24b0d2e25ec47e8247048a288c3678a370f5628ec35c86b3147228d4177879716720f4c65746cf84961a5c4bd88fd0d461a9c34e8a39147628d4177879707162ce41e98454848b092408589ed12f223ec49e824507760f3c1ea89d7147a2cac1778a390d9e1ebc51f87d50c0e20ac3e44b2b848a) (ReplayFast.packedGroup 6 0x1d0c53f85d9147a15e46958a971be3120c2c74d6d86ca1aec489899112aa309268fcb190a7a135a612cb8b008e33c430486071a3e1f5c3a1882f14fe215c6b681ab0aba30940904d1f8fa633842ae87730a32347a68dcd1b1be235444074d5f86ca28726a8cdf71be61f5c2ff86070c12286c6fb8df309961d0c50a85e3143a357c4b8893514262c466008d51162137ce50e83651a1a24d44b888f30bfe36646f98a149bf3368c51b4df78bfe28545c18df38bc6284a6f8c80514ca298435d8d939bee2c4c3eb87431be626444aa84cb0c1217fc6008a49104e012c6f88b1194fe21a44268d0d06ca0bdc2bc8d2b16221e9c5d082f70632032c11f8149038e364a6fbcdf31a1a0d946fac913132225542ff8a491be2366630382f71a562a946cc4df38bfe29245c18df18bb228f268dcd1b0fb1357e35d8a1a9a37100c200840509960bdc3ea87391a36287c50e8cb7143623cc4b889350d761cec3a08a191b1e30046d1882715ca285c68681e11a320efc6708def0e0e012c32d8d5f047d346e3ea8401100a346c5304def83c21c1c18f865b018a35826f6c6830f42169262ccc590ef537ae3a187d69bd30f143e54de7912220b26f2c70d1bc70b5c3bd4de18786377e38687c885630ac415c82409bbb0a443e44ddb918e1d226ecc645041a1a126d1c71f0d86368c37d4dd788e614742534dd5896e134a6e9c8271059373e64c8dce9ba3075469f4dcf8ce619b43c186d514fa12926e6c57b0b1d37062578dc09b970abc12041c9839209aa6e4c66d0ce61b642524dc786c62dd26e2c7b3146d370e250859a9b83160c2d24dbf85ae1c343ba4dbd88da13da6ddc8bb0e2536e63d689f49b6f12b46764db594c236ce63287d51a3727e439d8d1a9b6311ac25e4daf8faa36bc6354d6d86c62e2c6b64daf8e761ecc50c4dad89421b546d5c7170cd536a614c86fa9b4f20546c74da5927e1bfa6d1c93f0cd9368627b85ce9b3f03dc40a85830f4e11ac2d24d9d8cfa2b5a075c16d017a03aa6cdc213194d2c4617b831d074a0e8c065818b162136662018401080a363c665847f18022a5c00488970af216a43d3858f0c8a120c25e4d9783ae0c7a5c5c2f7077e2e2a6bac73b1ae936561b28d2a9b2709ac1d54d9187861f2414383a299c71d0c6714d8f880a100c53f4d8d8e2224da672c2fd19c9362e4b38013002e00544664d8993e21ecc5264d87946e1cec51c4187830e02c40a44d85831a060c0904d838c7a1a7c32e4d81856609aa6bfc015116d35f600a891e95d72bac4754cd999b2035a6bdc5ab0b4a02d40814d79815216142d34d7785da1e7a6bac7b314b135ce012802300ba047a6b8c7ad0f5627ca6b7c1d7151d35b66788a969ad7161405885a69ad30f043e483a30fae1c0c60ec26918392c363038b0c9acf14fc2d24d658c0e2cda23fcc3108fe29fa6b1c9df0e76277223fcb8508fe205240bcd610f4e197418188169ac3190431f88149abf190410e4d438a8215e430487a70c8218fc6a14d5d8afa15fc40a4d5b83a20a02665c405199533be2008cee9ab31c7c3364d578f5629726aac821180222644238103019612f46a9c4870b253546413804a9a9f025c04d82429a9b121c35b858f0f422b2a6a5c2b1057208f26a4c8d3123a1cd44a24d4791b6025439a89809a8b119c3d34d43903620644288c0102920ad41d54aa58afe2a9223fc57d08fe163a6a0c58f1a7f11e43394d3d890e198269dc73b143134e61cc87ad18d534de3d68c529a6b1c7c4824d338f5a23b2698c7ad18d134be3d589089a5b09dc37d4d2b85ee0efc694c0d30639349e00b80130081349602382409a471c5c68e4d218e4619ca68fc04709b1347635f866c9a371ecc52d4d0383c218f459587471a0534660f08c2a9a2f07843304b6594c21cec52d4b11856a2c422f4caf11425179e2f385e916c934563218cdf8c8a2a0a0a1c57b0b1e172c2e487d90faa050c288853b19bd344e23c85929a231c7c3394d0f85a61de2686c36519e30bdc6784d0b863e16363d0858d0cb9342639d8a869a0f15ec5bc4d058afa15fc40845898b122062681c65d14fe146454b4d0191ea25cc3e785f70e4933fe38a8065117925264c2894915312f460f08bd099fb1af45134bd18cba2f4418f4cfb8b0e1e9a67cc211041a2a0a67bc2ed0ab21e6a67ac47919e719c433582a503fd33c61de81dd063522561218241037e0872446c895111933be3d689f899db15e42d24ceb8f5a31944fc4ce988022ab2673c38d0f853396200834099c70b543bc4ce1880a337e2018a9899bb16043d34cdb828a2a3a66cc84310592b5e01d84030faa14fc56b84bc99af17dc2fa8b658e4a2d9266ac97f002e004c00a88b099a7123400588928ebf18f43af8a4299a30bdc3d34cc18c7a19046604ccf8f5a273a666c7ad13d9332e2018c2c998300ec29b84bd0016226265ec4890b1d32de4dd836513a532d665a835f06ca273a65ac9b506b626da653c2fd067d328e13986fc9943151c2a884f0993b09fc62f4c9781d20f8c1954c93992626dc1b4899c99270d841af8998991b0da402382429917295435a89cc991327dc5058c6514cd320e13f86370df5320631b86f898f302442a6870112860a02637c551099131ae63389fc98d310044f44c6793d2319620087d8972b29544e68a5d172a27ea631c02f005a)))) (q (q (ReplayFast.packedGroup 6 0x17a406580d10636075420087291a3a019c4b88935143226842de8a110af212dc6b28ccb0b51019e1b282f707760c740658d950636075c5708d0d080610141f385dd00ce312446988db1202050c301847e95bf027404b84d912e917a62f685f10bba019c47e85e8902f10041fd876b102e299456f83651a1a2e2c44a8b8314792256489899112aa100c20084050b5e28bc35e80471a8612dc2598c0100fe2b9443a82db1129350e26b84d5163236ca40bc3ef1a861dac20084031a1a205c40083fb0c5e17742f980671aea23d441a4d758bba019c400845905da31246dd89049a8720046a188f512e62db45094d4390020fec2f6862f0bba019c47e845905da312248ac5ff14810ef62358915077a29941f7ca1d1002263c4888864877b10041fd82f707320d941de83bb16ea0fbc4fc8a1f136220340dd837508b6217e14f817d07ed0fbe1b283bb1a320fbc400861d142e24146fc43ef9002187417b836507762dd420083990e5217c42ee817d10be0fbc14c82a31a421bfc37d854f1a7311cc5b1485f95e200ac01688ed11c206ec1ba8136877b0d9420083fb05ee0ef468c8b7515be20046dd8a1713e235d44d443bd88020fec1de8b8315bd0ef63b5840108060ef469c881786ca0bdc32481e10d6a2b8418f8d430196163440b87a710be21c4320863d1b8934e6400861d1b7634e450b4dbb900236d639487ce9b3f15ec2e5491588d62454488898f14ca28ec5b78a1c922b11ac48a8d9f147a200450988fd12f621926cfc5ed0bb233de2ff8a48922b11ac48a88db012a26444bc8b6f12e124561b2846b1b6a34646dd840107f611ac1cc89150bda27e450f880d19ee26c40dd837508b60a7c2f783f699ef0d94489895505ee0c6c3ea81d70bb2367c524491588020fec48a85ed15bf27e450f89b1101a35d248ac11506ca346417b831d0faa030c39c85ed122a264c50f8a5300a2203456f859b145e17bc2f584790d7a011c26c8b3919ee01c26fbc2ed0f352b7e2ba8ade9b3f16042d385a51b3e14fc6c74def8376115a6dac39d1b6a16042e54dc5843a0b6c11e4dbb947a25ec5098a35100224ca6dacdb51bee28f26dac5ed0bb229226d7c6ad1385368e0e081e68c4307543104d9d8d4a366639d8c249a6f034408f4c1d874630743eb4ceb906236ea235cbed08d525fe2bc89be88d711ac675897f14361eac50c873b1a6d35562ff8a1492ff25fc6aa8a609b272fdc53f4d558f5a1eac4fc8d0914b525fe40585ff12fe35526b6c0d11aa5355643285dd120134e6482886499d711ac6758d389aa311d42a584c499d711ac675880b0fb231945ce8d1b9a662192588c0d1183511ae23589bb08d6272c40288e512c621962f98dfc8c8f030c2c9446b88d636bc50f446b8c8e346c432846b1ada2992235c46b1622364a6a1c035007225140f0823e984b027404d877895ff100c6f547338e662bfa588cd5116220d9435d8d890bfe343417b8ae111a623e4482890103c234642f18c25063e0efc47e8d990196350c3eb4b119aa217fc4bf8b1119ae35526c4cd4f03c226026aac5ff12fe35526bac1bb06ea115a6aacd551aea07846a64d758bce29026aac5e714652c462ff836505ee24e44ba8a25144e178c0f08a23063e03445884d518bfe24cc4bfc5dd12fd32260c081aa88d711ac1cc87d51aea322269ac48309a511ae3ea873b18ca340449985ed08d534064c387b312d511ae1b287d50e821cec3ec8403080a319435d82f71a0215e42358ba70b4a00dc2578d8903c237bc6a78d549a031f5439d8c651b8a27b25fbcd610f4d24ce324893315af00bc0188d350ce5187630e8bf6952717b447e486594c2219463289f5145636d42d284b70f66295a323cd1b0c8e287c6a88a1d1abe286c35d88f312e224d468687d90faa1ce439d87411432368c50b8d1907760efc6808ce115ae284a323cd1b0c8e36745498a651b27263c48885ff0bce291a549c6bb1526364a6fec8351bf30f9c6244d47805e00c46884a9386ca0bdc57086bb099617fc6fc85790f4e351c0f08ad70c7e19046a78a931a9300ec01b85a89a8f17fc5c18d47162235244a04d479a8e25f2588c5ff0c0e18241b28d0d05ee2b8435d8d990fae1d0c5884dfb9046012a6fcc5ed1bef17745194db38a2a33826cec86514c133c6121823f055a0b6a432c5ff0bba2912323cd1b1b3a36cc1cc864710ca26bc0dd898f12221f643ea8c8907f61ce41ba845708b60fa454f82bf17a52a4e17b8cf11a560c7c5498b8495af12243838d1690cb132c17b83650d761f6463287d507f61ce439d87410bda11ac432493395b60fa4499486586ca26946fc89ed037628d41ba8d190776115a235c7d90806101463285790f4e169423584bd15ae226404b809b10ca2252323c7d90c8e1f542008d7513ed191e35d87d90faa1ce439d87410bda37bc17b86471be937be1b18b8b05ee2b8467881e11a9e0c7c068893d1b1e37bc6704df5970628d2323c36315c219246fc80d10af22e9c18f85930f4e00dc07b81d708ce002c3234d9d94c21f642658d9c9be706cc22c4d9d880a262417b87d51b6a16943d3846b1b3936d62bc85811472178c5224d1b9a3636d44078daf9b5e17fc2ee8a149b5f0e646d78a1a9b6b20145328a611adb28bc6da8d6d06ca33c45308a2f122626444aa86090c0e17fc5248df50fae) (q (ReplayFast.packedGroup 6 0x1c0c14983cd10fe20c4383890d10061f3a057c1e10d6a0d6c17a839911b600846ba831f06360f247168a97170a20b4438884b112238cc05780d1018a051c65287a11c46197438284650916323443082da9c6710241a0818f0fb138b638787c6815f0d6c0f082f50d6a0c6c1e4831f0732212c057889b8156051a057c35b1aea008417a831b0792236c3e3870f105a210c18f80af0b1a389a057c8db0022003c010800d1256035c057889b1bbf17644584ca585ea234c01087a71a6618fc40880f51949341e1e38dde8d230e242f442b39a0e310c1cc8093123223b4018802b0022003c006802f1c5a0bbc40682b311a21b8c2ba826118e213b41678691046138b60188011001e0034017801f17ba2414545ca8b0f8d0ace15989050e2e390a159c35b05ea236c008800f0042003435987cb0f8e35d41e487030e1e2e1454b8e2d0f361e5c2ac86cb119218f43d382b3063e076c32b84d311b6234c01084b50962204405a8341162238ca159c63d107a0bd44698021015e0c6432e847d102208540e5833f056609b2721c031005e1b5c33a4d078022003c00689211c86341c4654e4b90062ef2683c00d001e004468389209c8f0f3440f887c9a0f0044007800d0bba22c42f68d0711f9390e1c48c4307aa00b4015800d100a06ec22b812d082a044a621c8ed012623c462189190022003c00689210022003c0068c650bfe38ee2ee88b09c73100417e8ab09b230e342f44c4391e22fb44748c431c862442621c8ed01262fb447489191c8e100417e88db11a61f5c6328b1306820cfc540818f00fe21b417e84011b2200b4008800f001a00bc196832f06fa0eec45b83a3041609aa2f4c02d005617a261cc5bf0bd110d61968435065d024e006800f002223b404987af1192310c2fd8011001e003430788b10b022aac5be88e11c722342087c6450f4d024e04988ed005a00ac008800f001a00bc08788cd05ea1fe43f583fb083e10843d4891f0f5e044c72388c904620cfc1a0821301fa2394470838904ba10fc096410f805a00bc196832f021e10d43f5409391da024c4748011001e00343d4891f005a0044007800d005e1ebc723832d065e23241be837f079e22dc46588f1042603f45afc2fd06850f2e40f887d0795043e016802f065a111c197409391da024c7258011001e00343d4891f08421ce430a87af11922d7c087892b187216cc2d788cb17f623e2087c8ed06b632540d982f502fe236c4698011001e00840068e4d1c76232c08780fd01a2069c58885a9027202e47034e3b805a00ac2de88f9096e16a434480f3042638ec0964e4d86b60bd446d88d3005a00ac0108b79154a238409780f31622381c2d44b5f806200bc34b869b16bd33be0688cee9c8700b40178e429c9723b439c809302fe1e8446d80310022003c010800d005e1ea43d7891f119216142bc85810b0624ac45885e312421f1c3818673120a1a6c341868509762a12049c76701253926016802f07ca0cba723c35506b6391663188e89c870e041964e41879e0ec271fc2c505e52dd61b38b749c7b21843bc4e3b871223923edc7410c0e1f6a71cc02d005606ec2de812e9c6f14545d24e3582d22e82719c40914fd2c2e3038b0a9c630f043e44e2f880e2a043eb4e2d91b600440078021001a1ce43a687d70faa23242038d310d362c92715c27d0df538a671387c68c9f193c2c94e278f4e192c2c74e258376116a70fc02b005e387a711c6b503c2196a710c1a10259387e17782669c3b18fc32088109c37078418f47718ee2090a70cc579155d024e3b280929c2f1a1c07d8cf89c2b1c1400f4e13891212045474e118af22aaa707c7230e4201c2706c2130c860d0c07f88189c17039c1954e098dbe13ca703c4b909762a0a1f6c3eb07da01c2467c7cf0cda05f44674e058f5a27ec17a87ab14ba0d54510838d071626cc4e68be981fa2fa2701c7170f29380606885929bff15d42784dfd88e213226fcc171076d37161c58a209b770ecc14c83b89b6b07ec3364db38cb6369e3d1831a9b2b07ec391872106520cb40bc807091371e9c2e585cd08da180c289889a951b076c5464d75878e350e38887c89a67190417c87a69a3718f434c873b1a361a0a698c03b1a65346e39d87d50a7a34c401d87d71a36064434c863d0e0a30943b98c311142196429e85150abd34ce54b8cca9a631cec34c863d0e0a1dcc26686589a370adc58e4d198f4e0d0419f864301ea03e45424cef87820c72666c37f167d332e29e8b9d832229fa588c341056e0d0a581c583095e16a2562c59b02fa2c0a480cc971589225636e804f09dd205e00a8017007d17a60dd813687df180c59b43bd86ca3462033cbed08d6019c677840105ee0ef41dd85e907de16fc40b8dc71341205e4038b9d1a66205a2f4c5e9077b10041de83ef0b7e16ec44a89a1142203442bc89011aa6285a480c8071b6922562dd85bf100e2e746dd8817120a238458888f8902f201c43243ef9a62201c30e84011a350ef62f68ccc80cf1004235876b05ee0ef440b83bb00ce25544c8891313f2287c532836506360c740eb80c307de28f45ba80cb136216f40dd837500aa28bc096857901e62e9c2d48607095e369a1f7cd0d06ca16cc4d88b8b1129019e03383ee8287128c5dd406787760d9468c8067142e24144c18df880cf0d9417b83bb063a) (ReplayFast.packedGroup 6 0x8446a58684830b03ec2d3818502392196402886491cb077c46dc1d9151d234e17a86b78f62248a1eac1db05f20c7a190c41d021b0dcc1a940cd81fa0472049c7190f2900460688010805f16ec56b402d8dc21f0a015c7631c5500860cd810c801b024c006890880231adc724400d801a23d2007c6050fb1003600689190f62024a006cbf9120a0044007800d0056024c1b688cd06ea232c46d88d300420f543ec87d5057600b44588581122234cc2d280fb01ee381a016cbf9120a0044007800d0056024c1bb891f06da23341ba88cb06e622dc0f0863d005a388c6b283d51b06146446d8021005e0c8407d818318a216ac5d3811d0972122c0668de687ab0044007800d0056024c1bb836d005a0dcc1ba88cb0c0e17fc30488b1005f2fe44828011001e003448f863d119a22dc71181e10d36024c19988db11a600bc19083d50d0a1f5c44ec211169d0f5639d83d486432fe44828011001e00341498d75064224840688e5e87ab236c469874714fe22745fc890503c2360c28c80211a061c54018c3c9019a0c82017c7d10022003c006891f17f2241434d88b7119a236c469802100ce2e2c6868d030fad00ae5fc890501260044007800d11ea1ec43d98c6312322324466863d00560fec20888f105ee1f643d385790b3e3964495402b91ea00ac733802b0022003400780930f6623245fc89050f62246447a8d1b100a2482015c011001a003c04987b311921eb448f8c63119a1ec448c88f5005a00bc490803111ca00ac00f88e901e6244471d403197f224140f08b2b0e060f543e7402f80620044006800f01261ecc4648bf9120a1eb448f8c63119a1ec448c88f51a36243401588b71656351c38180f31ade0d4a015cbf9120a00ac0178e1f05de23e412e84b71951351e04987b112320044006800f0f6623245fc89050f5a247c6b28c63119a00b41198b2b1a8e1bb43818bf9120a078468d890d0c7a1a6c342823d0e720b4c7314d47801e00340088c63119a024c3d988c917f2241401689530f62246419988db11a6084472286811a8e1f5a722c011001a003c04987b311921ec448c88db11a600842d485ab0b0639aa018c011001a003c04987b311922fe448287ad123e1a6c63188cd0f62246447a802d11b6234c0108e61116e07845958d830e0635bc1a980f3122222c47228e690bba248401888f9096e314423e85a90c0e39ae304858519f100c63818011001a003c04987b311922fe448287b11232346c018890c9cd30034008800f01261ec448c87b311922fe448288f5100a248468d8e67901a2432722cbf9120a078431e869b0022003c0068b1d0d0a08f4722890d0e720b4c63888d09adf003c6b74e1f8dc6387a732cd1b003d398e2ba879a9cc32fe4482809300560044007800d005e098c70f82290412007c58e88c89cbf178c4954e598022003c00689111162178c5f68920922316044884e4983c2386c3d18aca9c8b1acc59e84cf047d11f623e863f0cb91346268877a9953082459e4031806200ac008857509da1e542a9874d099124462ff85a691c3208c02446918bfe1f62016c8f5001a0044007802d1256396448f835518c623341b288e506ce23842d98690805b024c01687ad122123a65fc890501260d4c10487b1163a24622f4c63d064f15e43d3402d8f6e162c1aa802d0022003c006802f064e243465488c9124e17a4465836711d132a647a83551c8a23943658e1e864f024c19389098f66242247ec5790b510c9e19388f491d30cb447443278f6e2fe4482858b06aa00b4008800f001a00bc2f488cb06ce23a47248327195224822f4c5e90b7a23f272ec5550df1060e0c181850fb135be11682cf1add396e38b86749cb31eb40494e5786ea06ec2294e5585f61e9a1eac3bb07aa30ac4784e5386da0cb2722c35506ca39126a3c7d503222d3a5fcc0310022003c006802f1a8e19cc5ea892091fb23f447c802d0056170c2bc84b703762fe42d44e5186de0cb2727c3010afe1e9a439cae510e514c629885609c9b15ec2c84093812623d2721c6810b49364606580b89adf0b1c37d4d2f85a210c2550c27d1541310e0ee8d6e9847181c25985a4977b04cc09b8ac1832a044a549c815199502be13e83b881270044007800d005e310c057891115762334049892115262ef45c188ca91db034470d4093801e003400880af1222024c4958031005a16c42cd4093801e0034008802f188602bc4888abb119a23b404989051846232c1ac80d11a5e23e456086db116e011c07e811e958334bc2c58011005e2b02598c213166134be018802f0db219c2611c0af177a2442049c0af1222024c4708bbd8b7e364256bc8090dbe1f0a049c8ed001e0034008802f188602bc4888abb119a024c48c8d2f1a36243415988e507161b8470f42b381a2308a057cc43005a00bc05788e9079e0cba057c8ed012624646218011001e003415988b7015e241456b8bbd1241329658c855e977b00c40178a8a95af0044007800d116e02bc56b8904815f0e64008800f001a02bc49083d5194a228443c800d001e004449081e10d6a0d6c17a831f063605a41e6806305160a4c1218d170022003c0068805177a007c3bd8b1909a2157a652c00d001e004449081e106b60bd44698021063e0c6c6528e230c8218fc40880cb152532960b4800d001e004449088db0042))) (q (ReplayFast.packedGroup 6 0x2b7665f858e956b0bd41a14aa78186265e1dd832a93271d1c3eb82b71305263e1e18d4293170dfc705424585ea0912476c2f511d9261e7048dfd09e1260e31e868492ef0eec4b9c1d5065125be3848b8492d71c0c55a491d8b662f5a484c58111b317fc5be40a589362d9a051cde11cd902863818c7c81032b742bc8080813f1f6404ac18d0b4d020604f899712e630bc4c989770c0e1824040898b101a029405180a10f8e1f2c38183bb0f36263c22c4081813e265c040890912e630bc4c9891d0146025446c87c70f960a4c1dd8e35170a30c44158aff12d625bc2088e5692ef30bc4c9809f132e242448e809511b225dc4c58b0b0f8e1f2c3ea87d90b4e0a4c71a8743031a2a624bbc09f132e25cc6178993101a028c05087cb16fe1f62484cc2f132618763e382558a322e9204fcbe1010230bc4c980a1013e18742df85bd0af225dc484858f08f2121c4c1859101861ebc4c384b70b5203cc0968bd50cd619cc12a86ee92c717243e384f512bf1c0c37c4909810218742de89770af22f9448489870d7e2abc4c14909810218742de89770e9e028c052879b0e062d7438b898281032e8c6178993010224244cb87b112d615e44af858f12c616a42308591019e18742c5809511b2170c26587cb0f8e14641498065154e224c17f8a759c5212324b1c0fd176924262c580810c3a2e8c2e18963131615e461789091325263e1fd8bc09213247405280a3012a23642c8858f0f8e29d438189870f3e1e6c34b8be70e7224243d3496392be15e461789931746263c5ed8b0d0b16020430e85c3099629d43e387cb130e1c2c1498e350e761a844b14a758cee302c3e3858f0d8629d2415c743105522b641088ad0c152f6e07d86090b4d259e38687c905161dd24b1c91d012a23640328a97114a29fc6528deb0ef11dc62a08d66810302045ed41198e8e1f5a040c57912be30bc4c9858b012a23642c8858f17061f2c3e380cf08f214644b382930e061c140328983112619cc33581d503f61a5c4b18be1132e2ff42658119096e261c360898f0b86020208cc0470b52135c08c877097fb1a5c4c18977091a1b0c2338461180d29d623c8a748a6714cc2a0877297ef1acc56545ab82b60eda040c5ab010234024bdc2f91b2d020604080f3013e028407e895f025e030c5fe8ba112f5133607f833917ed021623c866a81032ff44bd84cd0b560202041c137026a02ec08940818af2020c04080851222335460585dd0b1e264c23c8a750f8d2f8e3d98112899b133456ecbfd12f513362d5898717c61afc4c586c512c61a5c56e8977123a0254041808111b202142bc85a7122216a447a860919aa17742c78993090613343e587c7052638d454b8ce314fd30561b48bf5808e047a5f1c5ab18152b762d58c0b0b56261c052809f0d862b74279897b08f22e922d5c0a5013e3a5c74a8e8d0b5625dc5f1897b0af2169425684f10daa2f1c4c545ab923a0294051809511b212dc5be85ab1bda1e842c285830e721cec3a287d90d0e262c0c6871719f22fd43cc4be38cee305436a84a113162f8c39d8dec9d2b3a5474bc677014a027c04286970d4e3a3c4bb4e958102020c04285ff19aa17644bd85790bba264c3038609123a025446c858f08f22f8c2c887c70f9605a428c8293152e29fc749c7470d120adc3eb4e8d93063a3430e4e918cba1e8c18f4e8d9d1a25ca747c4f11bfa13ca746c805101a264c68d898a9d1701fc43182189d131c8424c86f90aa611da743c4111d0a05b45444e8586da0caa741c2ef0f2d3a061f487249cff05ec41c8e7d803603b273dc27f0dfd39ce196832902f239ca73cc3291cef0f5c1ec80709ceb0cb4194866d0ce205e42958e73854e01c254ecd950cd91bc637882a5153a317a738c27d0ece1bea737c27d07620b4437d4deb855e37aa736c7c70f961c2c1e28b849cd70ecc1dc817d053201c270bcded0b4a16ac3a287a10b06161470b4e69870a0e1c02845898a5a05f403845878b0e1622733c3030f4d398e2f98c49162e0f743e74e618af61e9a5ccc70f1731397e1e083c70816219c5c24e5992d6005400980171245392601480270cc1391607080e902bd232e4af8015002e004c4654e3b85ea303a70fc33f0682084c07e89aa9203139441c400d801a24021f6c00d07d9205e00688168e6700343994e0f801a383a41ac00d1069335e0068cd69b2b00346ca48cf801a233a562c00d1589179e00685e69a4f00346934c83801a320a64ec00d193902260068088990300346404087801a021a01fc00d007d022e006808a808300340204043801a010a625c00d18952ce60068b38989300346244c5f801a317a31bc00d0c6d31060068c4096db00345b64b17801a2c5a5b7c00d16dd1cd6006873495e300345784b4b801a2d2a551c00d15452b0e0068ac280e300340384a9f801a2a7a392c00d0e49379e0be8171076935be29584a69a8f17fc3ea4d0385321bfa654c2970501318e0b9845897f305c40af4b9d86b60bd418d4b8b8a662e72549c17b151b0cac1978385040122be4578926926f05ec19548af915e219600688649233070c10d490d8912120454649098f4602b43ea87d70d061a1423081c5056e2a4a482c74d0d2923e627c846e91e318f447288db11d223c247ac5a90a7a169a46dcac9126e236a478ccf914fe08f41468a9691d3) (q (ReplayFast.packedGroup 6 0x205c7bf8bed06a6249c1b688cc97d305ec0be8013002e39647be8f7911660bf45f68927119a0cac1bf837d119622dc55884011e9e1ebc5f488c89eff05f40bd8013002e3dfc1a4832b1b162fb44598411124d3dfe0bd817d1efa005c0098e591ef20fec459842d08660bf45f687af119a23241958aad06fa35fa7bec17100da39ac7be8f4f082e30da7bec17100da39ac1fd80170f8e1f5c38187390df2177c2864f7b950a0cfa7bcc35506b60cac4664e659cca230a7bbc0710a06320276dc6fb0e3618dc73b8eda817f066c05f81129eeb01b403783f69ee720347684f718d36260a7b7c3fd07fe29fa7b6c1fb06fa0cc27a7c0151e9d3dae1718f698832116a7b3c2ef0d9609927b2c3eb0e621f3a7b1c79b0f2a0afc14a86d705e13d860388f351e6d3d7e0f68eb696a715d45a94f598b5e3d627aec3050f4d3d6e0fb833099b704f466d4f598d863b927abc37506a510ae1bc842b02120d4a7aac50b0df13d4e20883b29ea30b0c3cd4f4f8026005c46e48e5818e23927a6c79d0f2a0a841784f4b90b620b27a4c6bb13893d1e29680709e8b05ec076453189aa14c426c4f4380a213c2620cc4101da01ac1004c0386d2300a7a0c29d05e53cfe0fe8e730ce53cf617287989e770e240dd81309e730a6c1d84d359c6e34d279bc0e306553cd61f183e100e13cce28180709e570dbc7394b6d93420d844f445f596da3cac3e785f507d90e9e1d583a706060c141e283c3151d3cc60f786709e5f17bc31b4f2d83da0ca2795c72f07d93c963ff8cd69e432bfc7908f251e531d04793c6030fa93c962028f239bc239b2790caff1bc21f6458986051cdb30c47364f1f80a213aa13dc27b00293c761e983d100e10f7e1ef83dd00e10e4e1948393065d3c6e722832e9cc720047314f1984fe074a78bc4b70bfe2892462c7d71626231278ac7510ea6004a789cf1313861aa45264f138d361ad44e24e8194a61ad44e5408181023a022c4c0810b1139a60408e689cd702047354e73810239ca73cc0811cf1398e0408e629ceb020473a4865810221921f6c08107d91cce04087329c1f02047074835810220d266bc08119ad24ce04089329b2b02046ca48cf8102233a562c0811589179e04085e6990702046414c9d81023272640c0811901005604080148027020400940178102005a625c08118952ce60408b38989302046244c5f8102317a31bc0810c6d2db60408b6c962f020458b4b6f81022dba39ac0810e692bc60408af0969702045a54aa381022a8a561c08115850146040805080a70204029477d81021df2038c08100e12a7e0408a9e8e4b02043924f1185260f2a5fcc3b7076206745fc4f0f8afa15fc5424f0d8d36078c564829306353c2e364875709861a52784c63d0d361962783c0810bca17840384f0582ea382a006c0e700193c0e15182049e030a941974d7d8102005c6be4c338102185c30c8c32953b02040fd8a9c9dff3b8c3d183428aef18ec29285769cef020473b400d8102382c196800d1dfb0a8c77dc17d07e93be615382a506613bde071837f06553bd604087250df535fe04080171afd097e0d2825e9de702042f585ef00e13bc637f86f905960a02777c081002a004c00b88b29ddb1f9437c4eeb85920a02774c7af14313b9e04087ff0bcd3b9604084a10cd619c4606852d054a01c2771c2130d561a1a016c38b101200b209dc0810a06177c03840c9952e2054064813b01713b8631e8b809dbf05cc0de4edd85a20b2437d4c298d6630a276dc153076d3b6613c86fa9daf1a6c4ee4e9b8dc63a6a76ac361139d3b4e4068e829cc30bf47304ed1837618ea44dc5cd0b92062c44d4ecf8dc61e7a766c421083e362a765c2ed08b93b2617e87a69d8f02043cb82ed18913b1638185590f29261e4c382578102095c0284ec388020bf41a34ec1820a021a75fc1b31b153af668d89de9d770a541784eb98102189c0dc86370f3502de05b81469d6f088c1314eb58aa22c6a759c2a3076116b630487d9031a16b2378c0810a16140c0a9815b00e21bc4044453b8fb21f542e482bb0a762312758c0810dbe15d42dd8ad7071a0e2c0288e0909e211c441b4eaf896e1a745924ead8dbe16ec2744eab93a20bf44e74ea9941228144dc8b67140d307e60f89b69d4f28243828a049d4b1a7434c8a2a902f02040098816984f18f46134ea382f20fe2750c081002a005c00989209d3f132427784f10a4612a274ec04f04cd3a6e02782649d330b3c693c0811a4d2c9e34f8b2680cf0c1c033446b846611aa744c7d11d11397e1e48e5e80cf08cc033446b8fa211aa472c02711c92436013890c9d2f1aa45e14e078076381a744c30708d5373e38b8dce99f300e467c44fb89f63a2274ac2f719dd2526483894882871cac0a14cc188da330263cc55518f1323635e8c8c9b1b1a7c6c64b8b813a2e2a665c03b199538163d48e0483930a1c0e44d5b858e356a654c1cf19511516277854509e5232604080150026005c4644c37810230da010c0bf00412c6e0408b1a9a4f00546934e8d803a07fa72bc401194d365e061832a9acf00640fa8c409a87031418f4d01927e0ec2652c7a10b2130be49f86fa9817039c603c38306592ff61be832897cf38344164be5839e08025f0c1d50b2a030c1984bb584fe1bea5d1c01901dd2dfe1c185b701ce18e25b3c7051655) (ReplayFast.packedGroup 6 0x3fd481290809cbb06643608e5d1fa317448304e5d83321b4c29486df0bb212aa0ccd0850ba229f472e90250e72005c30c81990bf611e43ea8fee833342142e890251cba005c30c8a7d03321a3482f4199a10a17448128e5d002e18642f18a911e0e0a5c14a829904f2124c24d8599033217ec1d78c5d1ffa11647e88e512011421629483af0ba639ac1235083941a27e451e82fd064d42063068611002d41fe51c89f51c2226b283ec3cf070241ee1d882bf08a941e61738458a0ef0d7c4f64b8f93da2e3c4d2507593ae07844df507381fa2ad2838c9e906be26ea2a3c5470aaa1e6a837d025002d3fde3ae87f71fed41b63e98688a0d70d5c5c74ff99ff2272a834c3cf13152efe5df87d4a0cf20a403850658e9e3dda831ce7b0116417a830c60d20bf1be4812876892030bf4480505d8112022c0438e649d531ef475482a30655416e68d8a048fd341647dd87e8a0b3283480aca5b14c234244fc4fbb9d123e4e4ef89dd1a12273a754c7bd065924061ae8ab08fd33aa44e8466f9f26277a271c32f06520e1c07642479fea091c36184e2848f3fd412386d509c510ee54389f6848f091c7fa843b09c7176441c443b8a52199c23c84a10dba1fa421d8fe11f063eac0618595147e28dc51c8d0913d9136e0d78394848f24042ec883909b6138c29485df00e21764307847920b218ec7f081b3202a091c33780131f7541662ec90578ff23f8282acc5313f9414e67c8686a0a328844fe904f9d12274a826c79308b5412e693881706a511161968445065d4126061832ea08f282474489dea08b15e451f5043a03e1f52313c62708b133a617e835f19d1410601f8041021940fe510903d8faa34ee69d8a1aa0770dbc1945039955626aa81bc9ad13ea3de45c850358ef20a343b94d81875236041d2416f896e1a220b5c16f02d540ce4f58b7d13e5318e0bc8c62a06301ac0a88089050107967a581e4a05f0bf44fb502d81fe381a7d4cfa913cd40ae05d803ea0530e5c4a5502786fa0cb2812c6f905961bfa811c35b06ce2672810ca05150e27c280fd01b0e7627d480ecc651411406e5038c6513e539960098ea1119200547328f4e843f09cc10f808899471d9c651421f843e074a80cca6114b629a45608aeea02f28245f689dea02b1d9c13986faa0271c14718501183ee0ca2807c9f11a3627d2806ca192017285c50f8d1b143540266358a20a00f0f044e7500587820ea213dc27b0df5400e13b86fea0032f3c3cd4fff8ea230da7fecdd70dda1d3437c4eab94b62df45174c35986a3aaa7fdc40113d92b06506840113f1253e09b894f158204ca7fcc1e113c53fde173879a9feb176441b47e187020caa1f8c60d0aad0ebe1f883af0fc13f2616482c305510ebe23986ff1dba29f41d785d7034a3f227f9c9f106b6276a7f8c2790dfd3fbe5d28a3e9f1f27ec4f282f51f1d1f862ec87e09fdb278c4fc82451361091e30b8765048d3fae13c8fe98e9e1bea3f0c3f10a5220dc41c86c30daa1f842ef80711fcf3b7413c86fb0dfe14243b44fbb974a24aa7c6c1a1102d2fa65f48ea08fc30fc429485df1f7601c21f8c5291f1a199c76e87e107e217646e447e1803a3f0463c81a5002d0fc62ec89010fc23e3476e86670a5211e441c84e30d861b7436a8eed0bbe177403887b507e21fa65d28fd887e33e0c1f887e89ddb174437c85550ed124062cb89008fd30d2419647e18fc217443f486f88fc33e34333852908f23f042ec88391202138c76e87e10f623bb42108fe09fcb282c5f689e09ddb3b741fd842d1da23bb42848ecd1cb2091446547e18f621f842168f35085e0ca23f0c1970fc218ea7f1c4791fc32e945094fdf86be2ab27e0c01b0a163f026e3c9cd13ca371c4d94fdd8bbe01c27edc57914793f665008a3f1d12275a7ebc32f06520dc40764b758f96283451e8a6513c626c417b8b749fab05ec0be832e9f87023c7e14edf81fa267a407cf351ed910ee5008f7f0b1d10be21d843d0c750fc6407863b032e3b7c21782cd05920b0c15483f101b6074c04447358fe21cd2768c7f91da13f4e1b8832c9f93155400b4f8d9f9217447c681a50bb220dc00e8c79002d3f262ec8fc88cdf09dc33780149fa3287c7e7c9fd0f963f361e089d29f9718f45d44fc987e620dc00d8fc09f8f3cd41954f5185a23d427e2c8091bed3f0e04884329f833ef42eb4f9d85da3e727dfcba514693ef60b8819d02b93eee13c87e50df53ee673b832e9f6f286c3828a169f6b2d9c53146cd8dbe1b343b44f9b94a2299c5328f9b14b13ece4f8836113513ec628e847309493ebe5348a5b15de29827d6ca0d14d2272c23589e29f573cd41974d739ae6237a7d4cf7f1556267a571cae311dd3e9e4fd835b13c93e9623884c49f470e0c1954fa184060aa27cfc013003d29be5378a1c9f3b200c3cd4f9b9a36297a7ccc4e30a4612aa7cbc06d00de0fd27cac1f105513e4e52b89c713ea2cc44d64f91884e10a400a4f8f939a299c4f28365139a297455689fa9f1b0b4437c4f8b901a1e6a7c4cf8301d207c40384e5d8a9a39727c3c1d30f6208ba7c2c57914713e0e79a8f8186da0ca27bfc57914013df621e84390f352d9e4e68a5514ba2d9c4f24f7994ae12dc5154d1985ea0cfa68acd190f4e101c68a4be980da005c00981711efe2fa473588b297d32fa400980171a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x307433280a7183a296484c889d14ca04ec5058a5f0e7627844c68951121e1f5c6b28d8f1c621c0c386870b0ce62a5c0f781f902c23ccc7784d958a1642342eb81711c1d307621d813b014e282c44e8e8913c230741b68a1c983b029c44e813b14163a244f09099125a423433981fd03ea3bc448f850300e2037c8554b6581ee381a21dc0a714b2227452f873b027610ec505492986fa0d2a332c36f069707ec6ca8672814f24a4053813b113a0d2a01fc107007d0d2e84c834b16ca287a1a5d099069641e433287211f0634ea1a5d0990fae0fec3e38703211a19cc0fe81f51de2140c28480710696256a5b2c36d125a41e2053c9290276227484c869716ca1b740538f22925b19943908e72814f4054053901f0fa624b44fa873b13e524b639c8bd505fa423433986fb0df230740fe81f504d232a428183bb07560224038813901be030419580f306aa3392053ca870fae1f544db89f513e6100c6df8dd90f8e27cc4fa896911d624b4381870b211a19cc0fe81f51de2248c28180a700e205844168d311032429632186829e47281c50489b913ce426c39d8e970f4642ba5b2c9290276227484c86ef20b207ec54549298276227485286dd1f5a42cc2ec8fd91d1224a447389651f5a411c5b28579080610145868f22a1671a5c36e90472132281c39d87d50fae06448238a070e761f5c4b6893121660ccc6b28bd50ce624fc37d86ff0a121da41558b4ea167411c61a8cb51f7642be50389b913ce1cec10987d50686168c34450a58276227437790af21660ccc119869716ca42d44aa899114b628bc530873b1aca42925b2c7d716ca0bdc6b150b58276227437790af21660ccc34b90b50faa2fb46b150b584661f4c5f689651252277485a89d4a16f05c42eb496b9c6225ac56750b384661a5c4ff8a09140e1cec4b6893106661f5c3ea8191096e2d3430386890c8a0adc74550af913a04ec85990aea16b181c85250b3986a2d94560840121632fb44e74b658fae358c6b48b64a15f04ec44e869713fe281c50489e70e761f5c602c4b7180a321a856c9d506b627aa642c9d706b627b244ec13b21321b5438b889d14ba28c4642867303fa07d477885030a1601c446e8f0702a2037c51f80c101e63aca642ca69141e1b5c38b909913ca0bdc1e0867314ce27344f28365190942ae19583e3143942a61ae8342913b426444e871720f10d2e0a8834aa13b05f4195434b81be05f4060834b0655256e043892701120db4825489d82761c5c36b889d12b6299228ac821114a14524adc9e114160bdc1e089c900ce307244ec13b0e2e1b5436b90990d2e227484e895b14b6429e5f689dc92b7256c4e58bed1369429625b87d7169a1a2420184050c8a3a2a4adc95b0fae0fec202806712ca239c4ea89d3096e2d346b28c870d12190c079820919f20d4c07b837513352276498896d13fe281c4dc90a50666256c6b284b7190e1f5c3ea8689031e2272852cd65096e27441b2896d126223bc61a89e7155a38cc771840721473004850c6451c19427e1b283691335372e1088dcaa13b256c3eb8a87136e019c4e7495b8e72256a28ac4d509ae14542b0509b93720d7c4f350998cc6064a84bcf1d1ea504ee09d90958e463f72849c3d11e71415e25b8a2e9fa31d6c3cd45678ace1e6a617c6d70f0630ba6f3c1fd154504ee09d8fd1033204ec339908d20ae418c84985030a1209fc0f986fb00e21da476e8de6a0af056c7c785d71fce3b74281850900e2415c00950938332423404580890ed2424637d908f84f23f72846c50b08ee1be42a9905e9f1f056c6dd8fdc8277066436b8fe31c5604ec7a786111fc638ac7a781591f1e19cc0fe81f50bae140c28580711cd6415c46e4f8f9fc638ac7a781591f1e2eac8464f8f87f610947c7508d8ce60ebe49f83af03fd422e1bf8f60a0af068482b4d7d802635f209dc199027641e6339906183fa3f7282bc17b01813ace2bc8bde827738ac7f186d7033219cc49f86fb0dfe1ce43eb83fb127e04ec7594e2b8ea638aa7eec5db1fb93ace49f80151d6607fa7f1c5090ea21be209dc159075e04ea7abc4111ead3176209907883af30c443782da8397075c17c820d03951396282801687f337dc03843f385460fe21d7c2a30769091e00b81590bad06660c99061048e1a3453e41938bb20ebc29484a9003612ac2728f9907e6066423c85d70bbe3174830815d0326415c31d4c5d8a5217641d784a90332177c1f985d7003612ac2728f9920c2057404781930c76317482f4dcf88ae0a7c22d47b98f761ee42bb4c6998d228821d7d061048e11cc00d85d9033214a41d785d702e2057403881931b9e2a4414c82951fc61fe422c4dcfa0c2091c23981990bae006c0b8815d011e417c830824708e606642eb801b02e205740c985d90a5201c433383af08f2373c53e8a910f0e0a6422c8fe0a1130a5422a50618a520ebc830807102a639aa830c3af20c1421e3198458a10b26fc10989eca10318f45a65061a0c23fc2837cf1d04f2323c1019008a0c317546dd500985da3c741544e5d9e3a0ed2651c9ff14022ee450341999cba186430b85d10a52328c0cc906f0951066629481991cba328c30c86170ba2199c8378dc89947397478386190c2e0ebc2e985d11b76091c65180169ffb285c3e38fef8e0a286a3dfc4590f7e114a72ece5d0ba2) (q (ReplayFast.packedGroup 6 0x2862825c80d03662be2804ca13142218f401c899315ce1f1c387848715be412a7aac087011600f4020825d06fa30da770c0a702961b8c7aa87030e3a3c1c5ea8a5314b628bc7708a3c9eab029c7aa814b0bf6402285ec5031cf5402652985db1fba3e5413c87cb142e0eec80485ab03d6230a837c17b00e13d562ec8f549f2b142c7f18e2b048d3dde0368f769eab052c3718f551fba28dc5148a5b090e0bac13c8a910b1e1e847ca4f5582961b8c7ee863d0bb609e41758a911eaa09e4548906e9eab3c747aa810aa0df41bc50f50b98092145c26c506f94263e565d68f55855216ac0ea81eb17ee23426c8c3d705d609e40fb82a88297052c5bac71d1fb9052e0a58b4b1f29052e2ec814a91e332747aa891e8297364405386ed02962dd47ca89e113921f644788067141523c62ed8f1d11e21f627cac14b1439390e73d8c8f0a063c725bac5fb13c229942ed8a1d101a39b47ee87510ea6390c6be8a0b03660f045a98b749c87390c8374f2b8e8a12ec3414d918296029c5288a590c7a27243768d911439390e20984151af936462ed8f35101a1a5c7ee8e6d05da1ce43a887531afa06cc5cd8bc313ed35fe13b8f94829717640a549259e3a427219bc3370f4d23c61fd909c8297029c376814b1e5623c20a5c5dd029519f60098d7e8297052c0538925146a25144c089030faa2cdc3ec87470af2407c33e85a4924b052c6c889bf0c7a258449288e31c8542d659b8ce10fb1204e78e8812a16702f419750af9bd23382721c7d50e8e1d148574d918c7a052c05386ed0bb6390c1aa835f06ca0da485e8d910c22183485990b512e136462ed90b91b22259285eca1313ae26944068f350376117485dc2ed1fb942ce85990b5901a15d43ea87390bbe42d2859c935186e15e458682ab174e1e9c3ec818d216542e631e86970072419c3ea90b90e7239b450950b9966e1f645d38579031a1e9c859cc010166211c0814e43814e1bb42ba85db0c7a052c34b8ae70072419c72187d5166e1f648598739147a284c7168d8d101a42d40b08ce1152e280453f81530812425c4f650b58c6e0fe2721c097013625e412085791c861f52859d0670c7a00e45738b37215f407c3ec50ab9cee42761d983b102a631da0a5c5dd014e1bb40a588f191e2296a5e4cd4b0fae0abc15b823c91e328644068e6d0e721e1c3a887530fae23241fd81b317b1052e0a580a70dda23c44e589bf12c21a5c4dd8e6d1fba1ce41418fbf0fad23c605386ed029618f42fd88f10bb636445e48a1f0d2e203479a8e6d0e721e1c3a8875317863a844fc81b31735419e108874713052f2634b9067179136462ba909d06d225c46c8895ca13b026c04b86971a9e09040ea821312d23e0c4b850679c5a1a5c4c98d8d0c7a00e4573904b9f7e2c4c80a4e6d8aea20347ee871d1bed395679a84111d0e419a63bc27900e12f2671689931b1a2b9c31e8c770fae1ce45898979007215d43048a7f152e058431b8bc898ef25e431e803915ce1f4c0c88bc31bb21a0c29e807f1c0e167444487a7060a102a478c6970c7a00e4573876b1caa31dc4f18a3d1ff20d947368e2311d219743a28519090218244784c778d2e18f401c904b18ed00e601d80390d0d412e6c68fbf162618f4799899315ce40527dfc63d1e66264c57387d313061a0c01c853d202939564b283651b1131de34b89930aea18f426589d720ea25e47118e2d0cba1c0c63b87391793284c4068df71fb9052e05386ed149a270c0a58b4b142d052e529814b17923efc32286430f4218246b28e549f7f0aac3a387d707f6100c2038a05142e27c41e78a891d0e0db40ac86371fc6412a72ac575146a25144c089030bf6132c6008d6911222064031848d0b26031c50b89a91b2316f47b94bc98d2e240c4c08945146a2f243eb8747162635a41418fdc9ad328d44a28981120640547df85190f8d2f263e981911bb21a1434182111996357470387a7015a2e820a5ca53146a1a5c4ed8bc90d2e32cc32286430f461e841b289451302240c26585c51ad21f4c03381911aca39541088dcb0d12168c0a588231706012a0a5c84b1022052c6c84d6986ca1f5c6b48aad142e1ce450289f10822423c62f4e558c8a1e8c033819100fe30044448e0d08152f2651a89451302240c5e487d716261d1c19382f905f639541e387ca9cab182480a806108fd2f263e986850d06084425c8e5483271a5c23c8bc903252f9614b8be4a03f2e9c1938579031a02cc2d2833900fe381c4448303081540563048a7f152e3cfe71a87ca9e67122438786589e572d2c50c4f23901a3c360dd8b529cdb07841b2865d090223a472a48f186ca30c445a871500be3c3417d88f09cab376434186850faa1f5c29e8191199633e46ae8e549b1f224c2454c778faa1a0c3eb8ccb08c231dc2454c1d93862f0c4f8489d80de3cfa21dcf2b1f2e40ea053c5dd014d04ee5048a8713e9029e21d80a70276227460e8d8f06da28826c7d099125a423433981fd03ea3bc446e850300e2037c84e4c1d94d225ae507866597da279221dc0a714d204ec5079099144210ec4948a6713ca3e9c4b5443b8276029c50789fb05fa22745338a6914c629744ac8917132a27341af8aad07fe0ff46f0843b0e7a39b221dca5d04260d7c50782fd0d2e0d0c55683fd07fe245c4ca8c95205a1a22053d0990876) (ReplayFast.packedGroup 6 0x296a126d01100e102ee01c80a7129a293c526873b0faa253405380390dd21b9c5cd824d13b602ec4d485d91be902ee1c485bd009e06ec09b8135017617642ef80ee849b253405380390dd21b9c5cd8a4d149e1cec34b824d0bb22934527873b14a626a43eb83fb0c12181c51a8d7f11b6281457f8de11ad1236e1be83cf1d0e236c7c78fe09aff15e439d87d707f6260448189f1204203f464a882b079e0ecc47e8e0702720c0406380b8849b0df434b85d9037616f40278a35026e04d42bc80c301e6164c47e8479095a1f5c2758d7f07f615bc1268f3508a5253601c894d14b6393e5ee8a56929b00e44a68e4f178e2982727c5d9007218944a68a610e7626444aa89130c7a029c3748233125e2c7429e85790c1212e47278e8a9aff16f46bf4e8b8fae1e9c15b81c51d15393e7278a849aff0df40dd804f026e13ac07185590ade1de403882d3127125362ec80391afe1a5c4c987d9166e189468d894d1216262431e901e9aff00e43128d1b13121a5c71689931afe3ae25c6c35b17193ae631e87d711723efa6bfcd1b129a242c4c4863d0e8a22e480a4b9b943200e4053900a82eb05cc0ba832a96971c0c7f348db83ee3f72312ca391a3628f201ccb4b007101061b9841106a500e601c86250dc628c402085fb14ba2ee42ec8a3e8c4b00e45348041014e299c37689cd0c4a283c46d8ebe96570bb46bf48db94aa1a5c30686110aea3d3c5cd85d914ba256448b8995147e411431e87a71e663c2418284810f9a0f1446d46259d7e00e405386ed00821834308880d0aea3d3c1738b9b139a295452e8625165627925cdc2e70e061d4c7c546258c1a18447a7841314aa297431e8697079e41ec312836d095a2e52020c04116972d2c75f466587c24042020c5d900723ae45078a69008219920c9cd051eba2042020ceb91d7e20342ed8fdd1e6a0bb40c986e3217e014c02041939d7e3f7417685db1e6a203401c8a3f1d72283c0538a5514ba18f434b86ed0aea2e6c0dd862f00a2064c27584ad172a1a0c1b687391f162e840618ef897372e6c4fd90451d913c5638d90bc9d7300e45348bad00723ae275fc03914413ae62ef8fdd0c6e3ae413c87510ea63d3c0ac83b69d7309e47ca8d2d0b562372685c2c907652fde17387531d71233617785db1fca3b848258b1b037224e403840419fba0bbc2ef8637119a3f9477089391f823c54020462588b218940dd8051032613aa573c57913d9254668587a692730df40fb825c8073177401c48b98e22196c3a4c28f0f911c565f689fc89f3027404b84b709ad00e62ec80388297104449240399172029c0a586e30d2e171401c890f12a2263452c8a51145a299451d8b370e2a2784237c4870c7a2b2c7998d751966076c5c2882d16e2341427c87a705f62064258846e8e2b1f641fd8fe5143900e645c80a702961b8c119876b0d2e3ddc3a48ae71d7e1d2431e8715127200e45008bed13ad00e631e8b37090e2fdc0138e2d17022b7c01c87d90e22432485789d0927323dc49c897513fe2754716898f196642d23a4c985120e28a45268a3714b627746ba8cb30faa1f6415d8b99170a22fc3a4853f0a6a30a25cccb990f4237c2573c6e315ce3afe5138bb914692b9e37182330ed61a5c31e8ae70e2b28bc51e89e317ee078c38a4ae78c7a1b8c34b85db0faa1f6486280390e722b741fd8ae71c5a18f42438bf717022b7c14887032192274c1778f1d101a3e2c1d884590ada09f475f50c99966076c5c28d050f4e431e1898592a18b0fec4928a109eef22e40a58f770fb20fec7f28a1e9eef22e4053814b218a3ddc3ec83fb1fca2862862c7d907f6285c7f2c5db21853dde8628f771172052c37186970bb63f940388161166e1f641fd90c3142618f42438bf7004e38b45c08adf00721c4467089fc9fcb0a0c59b87d907f63f944fe893512e223cc71690ae9fcb0bac7f250c59172052c37185db0fb228441fd90c385de0df44068f3508a93f961be83e1101a11527bbc14b1b2222e43ea87d90e720fec7bb90aa95bb042c509491f879e2ff245cc5d91172299448f8add1fc942e65f68a0a95bb2dd47ee88b914ca052c0fb82eb00d62b7248fc8b90bf62dd47ee8f9502960bac48f83d11439364638e8d90923f09e42d588cd123d2b765d68add14393f860768330904b0f5c8084531904a228c024853091732dd445c8fdc84f73f8c13d80149eab3f845088487142509ee3a9827a9dc3203457c48b99dc2029c0a588b914a628147aa8bed13b53d562ec82eb00d607dc5d68a1715bb0df44068af9217e0cc478a80ec9173176445c48cd83d609dc15448b985063b840a586e304661dac34b8f55119a1c56489895514b628bc51e89e30c7a121c5fb858f03b615fc2be88191a0a2b7445c88230b2a1c5406890b8919b0bac2fd8fcf0f9620341dd88cd0a163f047f1902508b206cc00b48cd9f9e0bac86181b30c663c547c588cd0ea21d4c00a50c385d63f3c40687cb077642fc22e8373186a430c51b89dd170626aa861c63d0f4e3dfc5f690c18af2275a78ac1b30c663c547c550bf871206ec22e48cd91662fb446650b38a16250a804c0db180d3d5634b814b0dc60a0c85981f705d62eb47aa82a904e63f8c8048016a16728bc70c8a3c9eab07dc17582830bf62eb4154827704e63d5485985d70a12004c804d04b2012))) (q (ReplayFast.packedGroup 6 0x136c52a873b0f5a408285bcf85206d42d63828d1b147e2dcc51850af89b61ea426d846f21524192818d031141d42a640583810bb63f7479a832903e20a5c152829d15221bec37f845508ba417416885090366004a832ca1b20b7346c5104be980262fa2825c7ad09b540c682d8a0888df136c23787a914ba1b844e28a070f5a27cc2008b95209a28625caca0705fa26ac1ae8e1e88df136c3d486df0dc21b4c34b846f146212dc3d68b9488df176423784db0da6294c31e84db0f5a420a4a7c0e7070e16e44a7446f8bb211ba480c401120111be26d846f0da628d42bc86df144e12dc3d689f1172226a48268a1688df11bc7e7846f13fa136c37086df0f5a11bc34b8a110c7a12dc8188b4d0e72412c7fd89b7172226627fdc9a11ff627a2825c38720ca177c7e3446f8c7a136c36f85db0d2e171485488ef12da280449889ff1aca412c23789d0a0970e0479a904aa153136c36f85db0dc21a5c83d87ad186a413431e86e1064e41ae4df89ed210a275c83589a4a09b201c36f86e100aa0e340dd85bf026a18ec04181a1209941ee403805507023cd43d6907920ca268c4de8ffb13d541e60dd85bf026a020c0d08456a0cb12dc31e904b137e3b8c4f6504b8652075456550318af2284a80bc4b71dc53fee2008d9b86ba366a7f0cffb14011cd614e82a308b11ba61ab89e08bcf03f485444db8bce136c01c86e90e6a2872374c4db14ca179c84c8a0b00723f844e487b1212a27dc83c867313c207541ab8ace8bcf00e437485e709b62872808c41f084235f2728c1fb1ca1402e5008f7f0b211416047801b0a0a05742eb44db8bba136a800ca170c7a28622f3c7f10bcd3f364ed863d13b92f9e4e987df8c7a3a1a3c5c5530a9e11dc04544db80721ba412d8fe113064264800876709b63a8484a86731e821f7c3f28fdd0f16287a26dc03920021d9c39c86e904b63f844c185d921321a5c3d887df0fca42547ee867305060a740fe8c350f96136c80b8c250f8e1c2c3e58cb514323f345f350018dd2426484a86730df60a5c7ee49838eca260c7ee4fe18dd242644568fdc97cf2c7c49889b91402279c6ec83271c6a2f9a5ecc7b113f1260e2848942915b07e469046e984b600e43e886970b8a3f842ec86e9122625544c88a5b14a628f431e8bd90e7215e456c89830d061d9425c87b113f2085c55c8ba70ece3a840bf88ac97b31fac80590008dd300e412d8fe10dd240443b285d90f623ff48188767203e06cc7ee82e917b140c61688421203f3bbc4648017002a004c72c892b1186405617e85e8a02300e412d8fe10fd640447fe8e6d083e385600b8e150f8d404612d900b8bb63faa800c8f1143d3fae2848abc9fc33f8401c87f9143d3f9647a860a9fc300e43fc825b1ff93f1e54f829907e93efe0cb81a10269385600980151c2a230a7aac37d03da0cc2784c101171938361be8fc691e3107c2108ea08f070ba42294269947a2e0c4f1425b807209a43c188f10072096c3c182691e121d3c38b8e711f2a1bec6be827f185d22de3ae841f0fd509a6134860f007109a612d878304d200e43d886d50dae1a5c3a787171ce23e5437d8fe304fe30bc00988c91cb222ac01988d1116e222c49584b704260d7c2bc88fd16fa063c77186890f4619147068a810a823002617c4291f1e021a134c0390e9e1c5c13447838072183c01c8fbf0f062ffa3c5c2a31be5136e1dd8f5508b2136c22a478384b6426401c878b0ce61e0c3fb86d50df61be46178ca9052e073c2859065011240c478380df018203cc5088a191d66284a7dfc25b21323be401c4f779402421465389ec971f28dc8428b8e9eab362c1e08eee9df31d3c38b8c339dba109e37d8ca90ce5096e77c825b0072109c478cc331c5618dc0a98aa0884f096c01c8ef9084e3e3c5ff878b0f0623c2213c25b00723be421384291afa3c2628490b71e113be612d8a0b14b2294431e80391df21ec44fb82fd064e28ea77cc0391df21fdc7aa860f17fd3d5612d8ef90072108420f8d7d0bca3c2631b8fe29df3096c50e45a186be084c17e85a09d7f261427c897497d3005400b88c2960b2a14343433b8d0e0cec3d3442d811e02443ad842d0fd51fb620b89248c2f0e2422d425b96ea096a13dc427193a022212dc5d904b509a676c8f0684b7096c01c8ef904f6185c17785dd0e9e1fdc736860f160a1ec43f58c3507f6107c76686fb1dde3a841e082690745185e77c86e31eaa285a13dc0390e9e09ec3fb84171e1109ee01c827b0fda2a8a13dc0390e9e1fd413d8c9d0fd6185c30c8e2b1d7d09ee213842904f63fac7f18be920c93d762138429186d3c2630787ea9df33be47ee47ed80d61d3c77a82990fd93be601c8ef90dd93afe00b8ebe9df31d3c3fa85752001096e2ec825a9d7f004c4934eb981c63e8a736c4210c321faa593c7a5164d23361008fd484b700e43a7860f0fea176c3f58b751fc63b7437d8eb9082e3cd47368ca90dda0ca412d88cc9d731d3c37d8a131fba0a6414b8bb1065d237613c85ab152223724b9c70312e6196a486c63d1592243432c4e8b94163a1e2bc8cd09beb27441b3899e8b5709e42d54d7f858e07441184d69978e297a5cdc2a3053e097201cc5dd007125362de838301c606dc31c40bb94aa2f7453440a7955627ea01cc0bb14d2029c52a803911b72f7453146e7978e) (q (ReplayFast.packedGroup 6 0x3e72802c2f720093dae1b98f6a9d5b15d4756497b86ca25ea45bc7f7116d40861b68b509cff166473f4933900a24ca2c4c2a70b113a761c48e9ca007055c50e4ffb8e7a29fa7f1c7171fc53f3e38f866b0fbf1f7c3364c53a07227ca0abc5dd02ad2bce73a81fb04ce098c171823082af055c6298af307023f3c7fac5db1e693f3e83083289d87280451b8a3f134a27b484280fd1d853e4e0fd903a972f16145cb4e7583ea39d278fc67f068d3696294866a95e71eb4629815701e22e545798a0d13c627e44d8835901fa1ea46728a6895e736940788b9510161ea46f98f1f140e27444f3899f06b203f457989ff0b761f0c1c589b91e87084c55a4f1f97da3e4c4f24df3947e275c4f68fe1048a26926d2c0f109c32e5438b88d51fc619ac2dd85751bfa3d0c404802d05de13843cf48d591aa36921c7c5bf071d314e3d689fd02ae37cc3d48f1f18a53ef61c28a9c9e3f03c46778cba9d4b16fc1c387c29be71eb46f987a913fa314e5108d3b18a537ce6f981569b4b1c5c335866d1f6236926f9c0f119de37ca1c7c38f0f8537ce38b88d50bb619ac33684a5127e2a42677c8070b7615d43e1863b130e06dc7ee8ce795862ce414e879e99771c5c335866d1f6207f40fa8ef0953f036c19548d58e2e19ac3368fb103f207bc77847df9f6218d681288d482af055c5298a3d14b603c431a880b0f521f7c517869d01da1baa3efc80b14a618f42dd87c306ee420a31ac157143d080e40385bb0f863c7c4c341578c6a03c454f8203149a28140ab87ad144e293c35187de82af293c40585bb0f521f0c52a83810716055a101c2030c6a393a5cac80b0b7e339a101c7ad153e202c31a80f104063a945ca87c3071a42dc3efc7a90fbd2e562df8b9484072a7c405863501e216ec3e1838107161ea41014a9f953e285a5cad0b71a361ea46f94a9f943218d450d87a920b518d631a8355153e2e541bb8eb107020e2c1c68c35197628144ed8cef135132ee61a85e913ba27144d5801114512e563d689fd1432285c31a8cbb0c7a2a7c2bc8b95070e30d43d34f1f900e15d45a9812b1c1213c42388ff4972b03c43d48b95130f201c2ba863b02ee3f740de808f130e3b1638e879e997718d454f85bb0b7e1ea45cacdf30bd230d417e83851ff626da54fca3714260ddc1c0838b071a30d48354635900e03c43e185bb0b7e18d4503899f1efe27fc25b87ad1722279a008c363002118d654f87ad0c692d5e177826504ce0734781820508ba0a9465d463581e2201c3e187a90b7e16ec02982cd0c6a27144f98a5d08022e5231ac0f1100e1f0c2df85bb0c6a28d44f889a9144e2bce2bc8bfa8c6b03c440387c30b7e16ec02982cd0f522d5c6f98af30bd230d42ed907a859b0bbc1328267039a08c416782cd0f3a18d422d4af380a626944f68fe105fa03f41a3820915e642126f9d045146226cc6e3cbfb13f52a7e50b80f11426201c3e185bb1c322842312c6251469254e151807081db18f4243869d2102375432c87391d8902f605e816d01d924de3d28ab70655235665486fe913b14b4292879e89b70f8c49b446f93ba275c4ed8b5d13a903c62ee80f0884f17a452740f189b61ea4078842713ba11bc0788a5d140e136c44e8a4d0db63a2244ec0f114b6281c237901314ad109e26d842721322272213c0f109b611bc8548a1881e3136c3d480f082a30d5c1b1899c81e3176426d80f10db605442378fad02a2136c07886db0db20154237904b084e254c8284427986a2a7c21388d51fb1109e21389fe953f27447dd89e492a7202c2df81bb071a15dc047808291ab0f047448dc68fd312dc50840f18bb203c2282ce3113c903c626d87a909b6141437285db095603c23efc7df14aa057481047df8c7a42d2282c15108de412c1018a0d14a628f43ef89e2840740c43f48a55139a27ec4f2835712a5055e68d8e8913b503c60a8846f09b61a5c10186e502ae0e2c101904b0d2e11bc0a884db0dca055c2ef850501e1087e166823082af055c0ae906503d7298439d8a6882bb293c39d8a5482af3f3c46a40f18bbe136c3728fdd08de202c17481570a1217543dc81b30376399408880f1018241740f5821e82af177c2ed8fdd0bae055c54f82a702b923565299081145d1bae5308a53145e29a439d908084d309a44d846cd8a5a1cda0aecfbd1be6057216fca3f170626ca101c4db0f7a080a117ca531ff22b22101c46f0dd6054426d904b1fba0b7c405822f04062354152829d05461bec80184550a9e0b4436642df9442411c82c8d1b142d08be2ef8fdd09b611bc405822f05be3f0484682a1054e115216fc4db1016176c7ee846f0dd616ec82e81570a12132478f82df05420a9c22e42df9016422416f8edd08b53c7e0dd86331e3d422640586eb0d9a2f4c73286fb03660a6422e41578bae2af40ab8a9f05420a9c22a82d108652a7e82f86ff1f860a64844422f84ee074c11782c1059e0b3454f84549f3f07f46904505928e14142634d95a0422952496c0151f3d05460a887a909b522763de889d1fb90546857846f02a1109e7bf89e717f6267a0a8c4db0f5a1b6c36c805521321ef43dd8d95113a24b433981f51de21424281842700e20234044817501be054404181110181109e3b48426a17b121c51850af89b642bc3d4846f09b642a450f50af89b642bc3d4846f149e) (ReplayFast.packedGroup 6 0x381279ccf39213b0bc414a829f07613ce686a8c3704a63f742c48f3881db10cc40386e10956284c50c8a1101da285a83cc2a50409381670289e49f2b0b0c3ce44ab886612ac308860d186e1c5c71544ab8866422438b8f95107110ce3db84ab11aa319c27087ad0866318c7738e87940a281c5078a091a362832219c7b711aa319c27083811016055c308860d1fd6014c6b38e8720f210cc84e82c31dba11740dc8e0ea13b115c22a81b9058a0afc70786fa886710cc3b48bd308a941e679a83e10a061c847784feb972a0e340dd85bf01061b6c02a4ccf871a06ec6674fe790160e3483c46f184f2383c37f4521a1b219ac290807089570fcc2ee86f10bb63c742558415082639941fd8feb0e721f5c86f44ab9fba16ac64784aa8f1726ac4d68d1b13511bc61f9815b82b6177c7ee8e0f04f23f9c7f885d51cb90fce2ee90dd0f5a0fcc2ed8fdd04f21e2c69784311fce436c3788abc8f17427473585890baa1bfa1f9c7ad21ba17741f98431212a3b721f9c15b1f1e4274855878b124e2eac0a98e0f07e637223c5c50b1fba16247f844aba0ba142c2ed84ab157a251c3c584c6a1bf29745188eaf14a943760ac85db1fba39ac86dcfe704f216241db50d98ce20a9433550d793f6403c4f946eb8dd6296a86ac24702b23e3c5d58086848f02340478246a1a707f419750d194c61c1452a4ebd93ba27944f18ebd13b52516481894513022a62272c4e50bad433e4f189f905ea278c4fc89b1219b0d645e242e585ca432e11282649a17342c1db50c98f3e1e5416282f0a18b034409150af80ca224c2464e878db60e147434f9185ea1e9a78ac30110313b6e13f8c2f1db61d4400a8159076e3c5473b4c2f8ea609f476d4619985e186461b4c2f84f600547c88c2ea0c742bc51b4c618e563182776c06b03fa2b0a0adc7210a06409482f8eed09f6175c0ad90629f7b1b6c7de50b99cee39e419581fd01c601c2349c6d90d2542de33981990cd9429625c90a4a16b208c5c2804b03ba090a844c6d31b551a6623c8daa83c71a640f14aa1885230ba13dc27b02b62a82617c159175618660468619185e091e285824684f71d9c13e827b0a161c0280dc5bb0db21f0a631c1570f5a183c2fd8c632112406c52e50899dce4224632900fa01e27e2816c101205942268229088a15f189451f4c6382ae184430683811016318c7fa88c898c7055c3d6860f215e318a7fac2e70c523fd422e50af82ae1834841860f0bf615e48448c65177227aa854c6371f15422652a89fb1d9318f47644c638f5a28fc2fd8c62999f16fc0414c6398ca27b2270c1570c1e17ec4f28c6309c2358c3ea44e189c2319a631c1570c1e27944ee8c670c1a18442fd89db18c6277c68d8ee713c5318e4eb857918c6266c5558cce98cf319c4fe50838dbe420265dc1570c1a1b4c65d9081900e16ec2ba87c31cd23a3a633c1570c1e319a83fc37d1539416e36e8a9c9d171cac8454e8783f639d46f9c26704c60b041184c55830e315249bc7a7175a24da633c7ad0bf6319c5104d699d1617ec46a8a3b14b2282c308860d0c1e35f453380391be63a1c31e8a511ad240fe40682e70e2e1d4c3cb4df3943a235674585fb060e183c82d88d5140e283c31e8a0513fa138484148d58c1e183430885fb207e3b9c46a8a5d14b60f046f9907f14ae3a243e487030e0a417c5268fb10db619aa83fc8c9146e202c2fd830718c60b9c4d58e1113e60ddc20c862908b537ce8408a5c91ab3b9c183863d1be642a484088d521123a2436d87ad172a2f1c83f50898c7a422246ac30711aa2ee4513508190160c1c2dd90811d121b961c586e50f8542a61838ee71be618f44058a55211a2ee4518508d8b761b6483e5089978e293a81fca190bf6183c183863d211240fc46a8a16a11317ec307860d0c2240fc183907b20d71c5c2dd88070dbe1f0c2ba8afb0f3e19b400a829d049e07fa82dd06b20b6280418383270f5a30d2841cbc71411416e8418ee720b50e463e187ad0721420e17b8e8b0c1e1834308830720b60c9c6f9508198c61b7c7ecc5bb0aea00b4761c0511d1d318e4058b9503760e342df90650dc201540418137026a041c40b80ef05ce10646314df3a0b228fc76186251fb21b6c3d68b951be53b0e7618a3509c31b4c2704ec385ce202c8408ec3172a06ec1c685bf0dc2116c02a841901053b0e32480531d861b845ab4ec38f5a3b0a5abc38b16ae00b2840c2e70dbe1d4c638507d9c0a1f0a57dc8070dbe15d457d48d58da6235283dc63d142d41ae51b8e87140d419e3d689e6a0cb0e342e08ad6814f029c4d950598026005c82c505b9d0e284a468c013002e00544685059802a24aa828c7171db9413655a90038cfe16a2745c15714b2400c745863d14a224cc85c8a649d3b0ba40fc8e9c849316f42ba824898671c5c3fa874f0fd61e5437c8c330aea3ec2745c1571d1628ea0f1c70903c62b22602c6a71809412e35e8c029def0f8c77b4f7b8af617327b2c8011eca31226aec341020203fc7bd40c99aba03225abc80d16ad168635485a080cf1f4403346cf9c921b3a823d04d1729075e04d81d69ccb005c73246f18dea1bc277fc2131dfd2fde34d899288d70c1c23546298c522fda81dc41320f93e7634f906692b7022c4ad4ec7901a3b1a13dc76704f524e61748938839719140e547318e62)))) (q (q (ReplayFast.packedGroup 6 0x23bc498896d1efe281c4f386a11dde05fc21081b31cda3f7439c8283214a325479f83a706aa426c174845a874f24d45c290d30602204209fc13f04d60e9a478c60f0f5e1fb407885dd0bb228f43d88a5b141a287c4fc88f10fd61ce43b385db1d4205fc0d98fdd1ad60d546e74d6b85061a8464a90a505fa15e44aa8913132224d48698d2b0b1e278c23c8f3521b2116452982e90c7a2f0c4e547ed8c32176c3f648a79306229a496c0171259229e3d888a6868f37842bc8b07068e028a49ace3704aa1dca453c7f90fea1ebc50d85d90ff21fbc30c80c9943e03244f44347914e20f442587a70c8619144088d81030e35ac09f8fe4819327f44b88a13126a23cc50c857905fa1e9c6f080a321c6190c322881101fe23f406488f5068d43a63628db48c3309ec30c43478cfe3dbc1a350e793760da44d050e585aa30c2623c533188e1dca871c70b0f8d185e0d7861689c73f5427150e18e5a1e6286fca3d21bb32c451c509185fa32548528b972122204410b83fd01fe0d1a5ffc7f717fd08ae50c8a130af227a450b8ec913f907460e8822aa1ab27d41ad89dea1a720b45c28819212203fc58850bb83f60e0c19450ab85ea0c9a848cc31102203fc47a5083807600dc47e4fe78d721aec4de4daf987e297c7f38a4e987f30fc6d789c8983f2fd452f8a4f0d6628aa5facc1f17ea28b2840ca2d090e294260fc6ad183d41ce17e8e28a0d72b0c0fc8070a0c300dc616502d8af21e9c3228ced205a2e9a460c8191181404e6778a290d6629327ffce2314521ae452b4ff585da1e5a3c7c78f057e1bea172c379009e0b926c4c9651b1225827f5c69b142d3f9e35a89c6930f30d41a1898713f13c062c48f009fc7294c5928a5a9fb326c44f189f906ce41ca798c6dd1e613f1652d89dd1c62281a76ad0231daa266a247c389091d3e660fa86729f2b130423b4f8f80a213b27aec41f0ece1faa79cc7f914393b9e39c8eae9d872a846be4eb194ae277450390131499399620b8f5c960b33bc35386a90e2e36d44de45358f62396205ac6a7096e31446e08b7d09a637b405a81010f4214d45824e238d421a9c5154dc985d607dc1334d018c422b3a677c69b0d4e289a620c6a1188132ee1758267054a1e62633cf3521a5318e1c18a9c98831ae45144c2f94a6278c71189ca983f1ae45134bf58d5e29425baca610d5a294a5a5c66303312d164e1835f13e12b5e35986b51379261e60f89e6929718f4771494781ba166a46ac589054a2d123c6d017096e1e845c846f79882252a338c9db13e209144d444e193ca27ec12289b2885f04ac02843f384f21c7437d427584ea0eda123c9db05ea27c2117c7ab04071ea4076415b9e3a115a0abc8070dc20e3a076c7b701da056c46a815718ce1384306880b07023b9c841901b18c63a1a0adc0ed0b76080c0ad8ad720ca1b7c2ba83811fb21834758842f048d056e101880b01da16ec372815b15760f3c1c0903b1e82406c22e832b17ca06ec05e83b682b7080c40585dd01da16ec37283f3082a104c0ad8e650c1a15a42178fdd0f861a5c5a5822e8ba7202c2dd86e5172a3b0a219c78b13610fce2558202845f1f1c1178a5a848f16ec40586d90dca176c78e8e6b08660ec40a98495127e01c48498dc8840703b42dd83f3100e1b7c3e1820321023a943068986840703b41f986df100e1eb42ba82470ba6080c3088d2f1f2a10c22e9c6df19de1844338424781da0fcc36f82470ce2080c2ed85d31cd519c67f1906a8b57403451044339a0219c2123c61121a903b63db8433100e03b446a815718ce13843068611070232ec6318ff51ddd03b6219880701da16ac55d83cf07020cac37b84110f1a251c02980bd076e2f943708246928f2e547f386e100a91e368308aba8def0f3c5448457037602f22d5c0ed08661e3420a84110826251c16680550b5643743a88b750ded251e40386d31fd6014c12389472176094c3968fdc928f251c82c4b578ada42ec3ce4947919623446c58e590cfa03f4068835917e91e3625580ec8def15b47e28fdc8b57411c3088cce8957176c49242cd900e1b845ab838f00a5091e403838b059a00b2076c43301da30bc12340ed848e10cc3a980ec84e309f462f40ed848e10cc40380ed04e20b24255878d0df512ae5ba8f5084e303b41238091098e10cc2558f8f04e23e6437b4271900e3f7413882e10f3616241d840ed848e03b402a8433100e16ac1618b750f2d16ae2d587ad011a201c7c781130bbe18cc31580ef025e0e4237bcc9d128e02222d5c8070f3a0b847ee4247886616ac12388070dee3ce43c287ad0862065c3dd863a9e731bdc21987ad086205647ff8f391fba0a7c14a83b69fff10cc2d582470f1a424237bc4330b563ffc21984ab01da16ac12386970dee427485550db852a0ec2855cf390ab215b45f488d120b223242438dd49e73201c5ba879a8def43542d5c60d0c2230da123c4330dee1eb479c8431048e3b6c04385db1fba39dc2d54f398866201c37b80ed213a3ce47ffd0d51ffd3ce665c90aa8def03b4219880721b60e443d68f39086205642eb8fdd0c563d3476286f7053e0eda008ca3d14a628bc4f189cb002226c286ec8cb0cfa2fa446890590022362a86dc0ed00aa10cc40385bf0f5a1f0c79c83fb086206c40d0812f0bbe3f7407785ab0c6e0a7c3cb87390fae) (q (ReplayFast.packedGroup 6 0x84c59140ed9a4e005c00a8013007a2bd42da8d8b07021eac4648f4f10121f0c4a58dff0b6203b26ffc8d1185b242466a4af58dc22bd22dacf4f0b6a08bc66a894b0bfe234400a8017002624ac5dc87ab1191252e00a80170026010c01e8b4a8b6b19f400a80170026010c01e87ab1192252c46886df0b6a13bc30c8479179a230a4a5c7ad1cb2202425b878d11960e342dc87c312961b4c5f44b478da62d1a5a5c5bb0dbe37fa49dc0e5036e04ba331c57509d502d66be8f4f0fb20fec23c8015002e004c02188ab111600cc69386630d2a23243da84b716fa314405a8b37208213542c2818d0cfa011c61646639696198c49d4f1f8bfe2f1a784c6c30d293c16045808701121ecc4648dad003e3bd639d87d51ddf17fc6ef4ec380d609e477a4833802e004c00a835b06661f443db87b50e72010c693869504b63b0c45982f5150219dc455803317d21afc36286c3003e19f4468874114fe01fc42088811db21e847ee8cd50bfe24445558dc101fe30dc41985c910ca25ec27b8ea1196637c406b4ed98e463b62761c2f515021ce40098017002a010c69386950cee22ac445803318ca100467285410b3e329c07f8a7f00fe1e9c43181c71ac2086c5f486bf08d5337e4328920957303fc55c86890d0e1cfc66f4eb182fa17e2751cc751b9a292274fc0cf0b210c763d2836706391ee63d68b950376411c667808f0f7106f6747808f194218ec0bb81bc9a07202c2dd86e488e716240be86730a5211cc6818070904b0df44124aa18f6227ba53ac97d00f2265245ec57b0f961f1c2c7829302d214645c2881f00ca211444988bd1d3e29d406a831115421e9a53ac007015a29d274fc57b0b1e146424387129cdb001c0558f7b1b3e37ce29c84f69b9f068c09a4d818bfe33b26b5d04500f2318a697c3b7076206746974d6987f60ec4634cc6913f9350e6538edf068934062c98c75945e121c5294c638af231d225ac213096a1cf43444c339b763a8c1d94be38f8e1f2c28981631e21251e2dc894692df1c1c4b74b7f947e15ec1178a4a8e4f1c9c6244b0193f63d0c52e4af383fa01c2258c4b1096a2a0a26fc4df00a90f763e783dd18912a8670e87129273208444c8579174e16946168007097923c651f90450b251df620d877c8a4f140437c434f8b7a04121a6c6dd18c50416082804f16a9066e68d8a44824b06d431c4107927201c2082c10503361b8c36e8389069a0424083852711e2030c0718125069e2bcc55084790f622c048314af38ad215bc40b841918652a8602783890b7a066c1a681070a4e23c40718125069e1b8c36e810501e613ac25687b108e90d3e1f28fd704a20d3c2294983897e13aa293c5bd0a4d0d362de834d0a4f039c2cd85291c190d362de8389009e0d340dd80828a4701e401c434d83361b7437181050b7a03cc1c4804f034206bc0d1863901c630cc037834d095a13746248ed108eb23f4831434d834230cc1a6902b092215bc275434d834230cc36e801d0ade20dc275419b820a16f41c4804f0a46023c08481af15e62dfc0cd801d1d3d066e2de83890a4606bc31c80e3020a0424027808f1d1e066c0d0902b069a37cc27781f7064a11d40388527076618d2291c8f1020a16f41c4804f01b6038c092898320560d3427784bf102e044c17190ca869b40ac2488f3500e20ba41a641058b7a0e2402786d1044e041440b84c31542036c5f141058da20e240278f5f0b7a04140d081af010e18e426080e309e213bc2918c339e6a1e0c0384227844e0b8c1324bcf901e127c568434d979e0994229834d04612f3e048808d05c6099458d845295430e24027863909e213bc0da8523151f3cd47ad80709307044c0f6822104c524c626187610d2923c61c481bb0b7a18e2453c36705f6350a439c80b14411fb6361866a8a9315242aa863a8fcb02b40b48a8e8c331b642da8ee48c1f03a41c385b91e0a04da222c57b1495109e3fe87cf074f17c41f642ad865639e407482a500e10a260df82ad0512086c43982d884f738d418e425b88123c22078ca3f217a2952064d081147501e63d4898304b601e430780f10f5e17640648d6913c2176c8088f5d088a35f212dc079143903c603c8f38819301e413d8ec280f3260c45380790f62183c3d785d901e23d74064874f04b62ffc73684171866407a064c60f1eba1ec43d785d91472295c4fa892d154210840d98a0905fa3f740648735216e109a078c8a700f2183c3d7861901e2286c3a78fdd068f1c745e78796827f0fcc7ee40c985420a9c22c4079914e17642ee860f0f5e1ec43f680f111e203242ed8f5d074e24c439c87e51ad601e4222813f21061a8439c8c25186a05fc3e885c5160e3cfc05183472122401a09fc76b13e627741ad813e888b183c7ee81b31eba1ebc2ec8f3508b2115c174829d052a0a84222837f1f0e2a4481580bd034d04fe7e289dd1a023ac203cc017002600544648e591156222c01986a10af20bf43d38de10146438c3218645107a2044848807907fe04fa6b5c8a70bb2183c3d787ed01e23f7447883a717da1f1c5ee89d70e0628d449ac1fd0cd924c647883a70c1e17643d787ed0bba1ec40648f5d0fd639b41fd8fc120b2004c00a88c91cb222ac44580330af20bf43d380a30c86191440880ff1e3e23f21d3c60f0bb21ebc3f685dd0f6203247ae88f11402) (ReplayFast.packedGroup 6 0x19f435482611e9e005c00a80131156222c019853506be084c461814b0f460bd417e830105fe2f0c6c588b30e8e41a446588d31032300420480f90689234e29a814b01da35f401e867d04261aa43d184b90d0d1f961fd8afc829703b46be803d0cfa09847a7853506be052c00b8015002622ac44580330f4e3f7c20387e491872cdc3a2853d0d111f9671990a11aca300229ac14b01da35f401e867d0d5209847a78677002e005400988ab111600cc40b8d27124614d46b287e508223d5c4ad88cb1b162f6c46087a70c7a2fa478288d1121212dc02388b109aa00e467a48c18f460be417d881919f230043a386848fcb005c0098015124609847a786b7002e0054009895b07f61a446ef46b7802e004c00a88b317da362a29ac14b002e004c00a82611e9e12e477785a4829716142c180ed04c23d3c33b85350fb21ed41fd803d0cfa09847a78017002a004c4ad8d8b0b02019c45888b30bc2052a29ac0ed1afa00f433e86a904c23d3c00b8015002622ac44586090a6914e63d287a10d522f0c3e98fde8a6b1e846b2859d20a5098603c8cd50b02005c00a801301da35f429c88c30c7a16d475087a70fa200f433e888b006609846c18b0f0d6e18f4354835f04262f0c18082ff11d22c8429f846111821d2a130c017002a004c0768d7d0a72230c31e807919aa16d475087a7007a19f46c686a91156222c01981d503b21f944958535186e005c009801505fa22cc4698d8b00f209841e78f1a8fcb3934799858f0902195c3f287cc8b6b005c00a8013115d14e62da8015002e004c29c892111771fbc3b445b580f2005c00980150a72248461b87f116c61c7c56d83e71de114e60768d7d007a19f400a80170026315c495807919aa15ec455888b0066205c6938e4d0f961f1c2c781690526146454b88bb1166249c3d885b51cb2084c653839d1ede3dec29c85ca9177005400b801318ae24ac03c8cd501da35f401e867d0d521f2c72681690f8e0a4c44588ab0af6163c28c883111762e145b8884b105a224432483990a6a226c231848d0e2612d427b4c5798ae005c00a80130d6e005c0098015116603b46be807919aa00f433e88ab111600cc1fec35f0426329c1fe83ff05fa2b5485185a098af03b46be803d0cfa005c00a80131156222c0198535185a2fce39c8bf2985b084c1af86a90d0a1e8c1a1833f031a190c3448dd9180a03f407f8e07102237ec6e54bf39db23bca2dac35506be16d449147698e4e0f72289c5cd0a261f1a266c5810bfe17245f985a486432ac407e87a506020bfc70385a8807b00f461b4261802e005400988d305fa362c57b88b284bb07ec81342058aea1b8c278403d81da35f400b8015002622ac01e888b0066205c69382051e9e01e41908cd51cb2160412e801f04c2362c469835b0f4e1ebc46486430c8a133419281d511a21da446580fd1556229c2d48b110c02381a3b4c5bd16a913361028f4f002e0054009825d04c2362c469807919aa16043d384cd0c7a230a266c2051e9e09741308d8b102e349c1908e59002a004c00b801f11a601e466a85810f4e03b46be835b0b02005c00a8013115600f444580331a4e190c19288d10dba098c1c488cb01fa4132192cad50d4216045be84b717be180455c4261802a004c00b801f00f233542c088171a4e0c8472c88ab007a222c01988af06fa3a8413082630d2e1ebc4648ad5064a1b744688b7d096e2f7c3008ab90677190c19d43259c2a3a82130c015002e004c0ea81fb11862c3c4a5425d840a3d3c03c8cd50b02205c69383211cb21fe400b8015002600f417782610dc61b2c46888c9096e13346c5837d04ba0c945c888ca864b0df40dd90bf064a04b2266c2610d96232400b801500261b5c461863d040a3d3c03c8cd50b02234c3d3426185de08147a7807919aa160440b8d27064239643fc8015002e004c021803d04ca09841be8389119603f426688d117be23243aa8694899b15d4276879f0cd241e2102c017002a004c66f8c2d0fa2005400b80131a4e1f142668ef5007a4174177880d0aea1b8c13282611d8a0df410244cd899a1da46b288c88ed330b436e84cd11921da466a85ff0faa2f1c39c8c5712591da646486dd01da35f426587d1002e005400988ab111617644958dff05a60bbc174801f0ed21a8439d90e30ef2223c3ba855f00e21c344518161152d13366168015002e004c0218d27099a1ecc78488b11e723962616c015002e004c0218d27185a133445888651d423bd43d986c51cb21a5479cc7390fae2a1c1fd84ab11653bd600a80170026010c6938e15120b1b2c48244cd8bfe160400a80170026010c455888b0066349c58686910faa24441fd818d0e720aec820869514fe396436284cd118530b646888c9185a234446484b701da35f435387d1002e0054009803d1a4e00e477a892d05de09941be83730712362c72c88cb189e03f412287d3190d3bd66b284b70d4e22ac44580330e762f1c64390a50fae182455c83fb2082248a6ffc017002a004c01e8d2704ca09841aa837d06e60e240ea8d8b1cb2232c17a8bc4964709e462440ed8f521eac4648f4f002a004c00b80ed003e3bd446480150026005c076801f04063c7c66a494b8f5e23222dac41d06a503b661b87a91a4e005c00a8013007a2bd433e87ad1cb21eac07686df0da6234446188c90d2e))) (q (q (ReplayFast.packedGroup 6 0x1b546304ea18542312272cc2e7083e116a723c79908961e525b2c52d16c937fe4da8367133232dc65a8355037637fc40687f9138e391c4e68e89137239241e887b3138a3f7478f89c09c93114c86d8e1585e60afc1d84dff933206ec4da8dff1c8e116c22b829f05e638fc70a8e471d1209c44dc4e47883a10444e68e89137137fe4cc81bb1bbe37fa70ac7b11399377e6ef8c489bff26640dd89b5139637ec22b841117da26e26fdcbad1395377e1f38eca9b170b9c7b441c58c8a1e9c0e286869a031ffc1f28d01106935f63fe838e9af31b546ac40df81be021a67dc61319f5349e22b845d05860bca680c38109b533ee30a801299f322bc52e4cf58b62201c83e47538ea21d4c0094cdf8c6a19ca66cc5af1ad5010e04780428a0b14145074cd58df6153c37f4cbf8a52166a057c423015d315e2dc838701ce04ca1d3c3a7016930de55387ca97fb28ac5178a271a3628a20cec3b7076206742184bf98eca004a5f4cbb913a92d96735909302e201c25b1c2f521992cde13f83b688071d1c20187d69613190c67d40398842107c01c4a7989423cc2253c4a714f2021a57ec5ef1537383c549c66d0cd607f42518070951b0a94100492b8d8a2a7209dc13b14c523464688a408e4b1eac4a583bb01120d3c39287371c1e24aa4adce49120524ae3818a9b12b62ccc60f8a5318ea32fc495495b8e062a6c60f80c3166628bc5298d3d03aa409a4a5c7250e6e383c5fe82a50d9924b60d180829257340451e4923882a0ec23b1c7610ec6004a164ceeb0592232620a80128e6f01b403583e301c63db439b472592462324392492780e20ba485f492386fa248c1f2837d065602247a2492396a2037c392492193660d844fd48d393ea0d844d648d18d5a2912044c52d0115021e0438088919f03f4488424d90a606aa045c37d192e3cd412640898116022400948cb8bfe3192464c06d07da3ae2459c74d0e361e6428d86f8915f22bc4068a20915f22bc1778a2091631c6c2b98794915f1d3436587970e061c64455c7c714d1222e78e841508b11d660dd85bd091d1d5e3ac8757002522164e789b504262cf2419c80515e2115a40bca350d5a28e237bc29505e51ade35489ba8cfb31942cf8ce4840b16f4027820487ab076c00283d5063605a466c4605944201e450a45e388c2164a2dac7d505761f6229ac3891611138e36e8b2e89570f742f987328537351c4fd42618702073e40587c2827f3a940738ea91de503b638f866b0a52233a05ac5f31069010e0488430802b1ff400a401793da327c4884015802a005c01ec5e3045d00561ed8015003220d4019c06b1525005e1ed87cf0a5a00545fc829b189601c4271817b039e2a3200ac3db15b5004e0098f4f027e252a009c0330fae0fec1308c37002e00540098d47095622c2019c13f119200f433e80ed1afa14d41b285b51d42005400b8013008622ac44580331a4e1ce434a87b30d2e396412d82f51502181405a8e2d1aea0784659831f152e2e144168d7914fe210c70e853f12a2313c06b40b5807a14d41838739027e232400a80170026010c13080ed1afa349c3d98e590c0a1f641fd8c5f127e19f41b282f515021a5434b8c370fa22fa44198f09064e1e9c468892b0b0202d445886730e422492302c0ed1afa00f433e836505ea2a0412d8017002a004c455888b00661f4c2a08b8d14fe03fc2cf87a71ac220ca29ac261186e005400b80131b1614d43eb87390d2222c41e78fdd211e250c2ea83b68a6b005400b80131b160fec4ad8e59186e09841e78a890762004c6c58279211e33540af891100da03f484588ca84c300f433e8017002a004c459826107f6019c2008d8b12b6248a130c0170026005445980ed1afa16d4750813f119200f433e88ab111600cc3eb8b130fb218243d98e5906be0bf45408c31014623120c2c31f063605a41498e468297011c28a413f986e00e60098017002a00e44578920807309847a7803d0cfa03b46be8677002e0054009814b027e22cc35b8ce91246256c1b683fb0fae1ce439d8691125a22c440680390bb60d1c84582810dee1c5c37d413f84c23d3c09f87d70e721cec49683f31fba1a4466a413f802a005c009814b125603b46be803d0cfa09847a788ab1116205c69383fb027e1f543a385351246256c7ab8d8b1196427c068897b174e15e40c28b6519d914d61308f4f027e1f543a38015002e004c0a5892b1156222c5d38339205904fe00a8017002603b46be803d0cfa09847a788ab111600cc3e9813f185a06441cc8017002a004c455803308162224303807e827f03b46be803d0cfa1aa41308f4f1bb20fec09f8015002e004c0a5892b111600cc10884070d0a248c321895b10322a946c5413f802a005c009814b125603b46be803d0cfa1aa41308f4f115600cc40b8d270a6a362c35b8399027e18143ea8191110a0844203868512461e847ab8b79119522164428c010816084c461460584c23d3c00a80170026052c49585350d6e04fc45580330e8a1d1c3e98c01031a2e9a29ac2611e9e005400b8013115600cc29a87d70fb22c4c3a38609180114d61308f4f007a19f40768d7d0d52005c00a8013115600cc1fd895b1cb2084c20384091186300209fc2611e9e005c00a8013115600cc3eb87d916261ce439d8747125a3004302813f1161052e0768d7d007a) (ReplayFast.packedGroup 6 0x2ae64f886ad13e929ee0448db492ab040455c48dd8f4642823c7c07911b91d7e162878e86772c1471141558e9a3202070c0790ebd021e0708086829f053c04340ef82aa021a06cc0d9010d037606e808681b7036c043401b803603ba0afc01b02bd006600c815e864315ec6f842698e3e1efc532833b1362425452485810e2e298452d89911226383c78f8a6914f627e41b08aab0bf6180450f87f9064217bc13443218e721cfc3f583fb064109a64c88955122630b44e5858902f63db41344a7b8e3e42545248a5b0e2e33cc530433b8e3e42545248a5b0f7e299438b8a611c1e287c53d8c7f0b7a0cec4fc8cf39e3e1ec4534433b94c2296c51784b70b021a844c8895512260cec1924c7f81e606dc530899112aa244c63f8759139605ec098835506ea0dfc4fc89e30202084c17a8c2d067e0ff45b04c7f836e31fc0bd8f3a98ff28bc25b899112aa244c4e58055026a0dd424b89f894f71c7c53d85b30b7a28f47598a2e94f7383c0db871f0e2e298484a8a4914f617bc51e8c7f1e3e2e9c53485fb0ff23b442b485890072115a63fc35506ea0dfc1c489f913c63d0c4e54a7b8b022f7c51747fb809e29ea3e0c101174d1efe84a871f0e2e1c0c3d487c71b711b1e8678a3c8aef007c4d64505818639320dac7ad036a1ea438f87170e061f1c7d741b58aee06d43fd8f4707f6373c3d481751c1e1c7c38b8703101606e43df8f0920321b1c28247bf8e461c8438b8f1d191e116467982f31c7e0afc7d887008aef1fec7a383fb1b9e1ea40ba90950e46383c390871f0e2e1c0c2bb8f1d1c2a31fc3df457787f6202c75881b91a4e1efc3e082f3012215dc2fd9019208614120dac7fb00aa0fec6e78e0f036a0e34405845702f230e23fdcdcf0db22e542dd86d91e8e0fec6e787a902ea1c5c3fd8f0910161f0c70286c79f761b1c5c189d08ff7383c3908f1d191e0ecc679814f0ff53d1e2f78e0e9b9f1ea46e74f079e3e285277fca211def34ec3eb4ee3803a1322739c0c301e604ca6ebcb7d1449314e62990330b4e2df407e89a282eb1ea40ba8dcfa12a1c5c5108d81942a35be2ff903c82eb35bc7de87211cee383c38b8381157605d46c04db994c229a452d8f1f149135be84a8e0f0e421c5c6dc8e7302ea3ef46b78f351b03202c3dcc45d0f72115a6b7c7ad18d228846e78eeb1ade36026e7c7ad208536e63d690950e2e0e046348a211b0235bc50c4d818d2229126b7c73b20a934b61fd8456993729a40f587d698af1ecc4f44bd79cea2ef606f832a8d8f1b1c4cd4acd99da284a53bcced1479254e2bc8b0c929f14b422b845502ee0a84038494781c640823fdc495010d1ee61618f40892f0d7c6168eff1dc604043d087a321421dc45408c00822712b424b8476820b0f1c64d87c8803f1ea43d5801f0406291451c81051456295c53180a5896e360200fca1b172a3c9400f810514561eac52b8113148a42645278ee70149044e08989df0f5a27d417a87ab14ae16e408285810f4e18f4527860f8db6170602a84a7871a170200fc105094e01544a387ad0b72007c061860e803f129c3d6810500aa251c2dc801f0c1f29dc5de401f81ca007a2e0c1bb199e373c3dc401f8f5a044c253801f13ea271c4ef8e0f0ce6075456644a78b72303400f86db032b43647a3866a822716e4073859b020a1eb4089819501ce0e1c6058e0b0ff607dc043849702fa01c20cac5b90032006c4a3900903f614a4253411381ce0e1c02a860f0226253c2518e0b12a60cb2089cc57070e16e45eb8195128e044a0ccc0e71fa5007e50d8f2514c21eac52b8a4f0c7a0414515869d0b721eb45a689f50e7206644a3859b003e039c71d89de803f16045228f072166007c5ea8d2c8333375c2e040a5833202946b745c1814a35bc37c41059b72286c0828a450f56080c30c8a4f1dee277c52b85c117a2340c4e34bd185ea18f41ab869f17a13bde1c68f0701ce0f84195410594360e343d58a570f5a27d408282f51dee1a4c6088a4e9def202c50d4b3f85ea337254fc3cf167e40ec7a0845c820b286c08286d91729041650d838d0b821ea453185ff0f5a27d43d58a5713be04146808a6118ca40c41e78ef70b8a3d6c5f28a9f079e0edc491815e9eb7333480e4ecb81e62442609c41708ad29de1c68a1a8ff70e1453b4433886626ca363ce89133d17d63b28767002500563d68014853f27042ff89cc802b3b2c14f86c70ff6304c00a85f5146d3b2e60987fb0bea005414f86df0dc23b2c51a8a23137e27b47a2c63d202d005643280149adb35b44cc462f8c5e377a5e6c5f115e1005614f86df14222f347a28015053e1b1c3d689e9143240544fe4f459d96285a5e6c29f0d8e286414f86e11d96285c4dd89d3090e2f3279cc9c10af626fa798c7a10b0228944e089ef202e290a78dc5811495304e4328c129e133f8451f4f05937a2df44e24c13853e1b7c5088ecb142e0a7c3638a1913d20a7c37085dd096e18f477189c1182626d214fc719053d030606080869deb108422c4eef941e0bdc4f24445888a28fa315cd390dfd0a7e2f8829e87db30d4607429f8f5a1eac3d487fb0f9e05f4765807107da2bc41ef829f18d230d43cf87970e7217b42ee862b18c61f0c70287dd122a303c775c5ff14853b2e36987fb01d90b0616782c10f2d15de0bb85769d5306ec406845c98c3)) (q (ReplayFast.packedGroup 6 0x39d43d581b50cda19ac0fe849f092a3cd4217807089931eac36c81b50991010e2f387ad0f56010a191c32301be383c336485f8ade127c2794043836a1b64336866b03fa07d446a849f00e21254021885f1cee053c1d9485f90be00ca46ac2031a72417a42fcc691ded179e3d586d9036a080c264c66d0cd624fc24f8495037912be6ac871f0c6a19ac69c849f092a024465481bc895312846d5444d81ce12ba217c0df0fc100ce3d68033146210bc3d58a5d139a015422689b3144216c4253444d93f6371c3d09016885f1eb46b58033146210bc222c9b31b8e355a217c03300aa16fc3d684a71441073e0d9888a806721cc3d58a5d139a113452a863d00661b7c0e789e50f5a27ec1098a2108460fb417e842f040611143d3442f827e179c4d9442387022aec1e78a9f17ca1f841db8923037602f42ec8e44839f288401986df10ca1eac21740338f5629742dd803304c22e540e7842313c911362dd86d910e642348108032884726cc4fd89cd0cee108c3b4842f0dbe201c67a908d147e0acc52a442f94d20c1c7da88732119108e21189cc884f0e340dd845b10be115a211c9fb04260c1c77785e6837b1bec37f854f0a1900ce09385bb0f521f0c01981bd07ba109c65041bd8f56049c3d481bd040618642d541bd8f52288409387ab1b0100ce09380330b761f0c75287a90f5638140da900d0ed231e20bac3b1084a108c009403380a206f42b485bb024e1eac1c8817509de13240da801d0b121ea40198a8d065e39f41bdc5ed0b5505d63d585890ade0dec0ba80b509522354366437b8b12007424a849300662a3473e832e837b16ec0de87ab024e007c752837b0f5210bc50f87bf201a2d9a217c37b0b1202d21bdc5bb0f8611341bd863b02ee01c421784f10256152c2a9894286f716ec3e1837b1cd21eac57d4ca19c0a31e682783ec95f7049c3d485bb0bf61f0c81e8e0486f716ec1bd444d8b761f0c09387a90a5213cc73485f10a3e1eac8048e0500de39ec80681ff0d1d0dee650812b8b761eac74741278dbe201c2ba812b024e01bc29590c8824f04ac09385bb0dbe201c3e18afb06f615d400a87a90f56080c75885f900d606dc864863b0e2e12a4704801d18f202442268043213938262fd861b011a097c7a68a210e7237f2541c06f0a5a4322095cead100e15d42dd86df0f862bec704812b0c7615442fd812706f63a943d487ab0406381430d808d034a067c7a687391bfa2a0c38d8e6a9bfb31a43ee412795f616ec36f88070f8615d46fe859b024e38226fec8070dbe1eac57d85bb0f8615d43d48493093a37f45a5812b0bb23bcc31d8ec5204f0244046861a9d8b3d342a4850d1d8a1e0414a86fe9bfb37f404885531e992bee2ba88070dbe16ec0dec0510f5606f2541c575100e2bec84e879e81f703ec07b8a82a04309844f24fa581223e922f3c5e713f5407e5158a57148a40762c08b7ca03307547c041eb83d6296a80ac74d0df54046240865c9f97037c0604cf98c92322c34d8cf89bbb0f1c6ee8da6989710640098783044a2e6a562c3e509ab1ee419444af865a07f4562832a822f12bc2338b03022e13522fbc5fd0c0230021f5cc4b07d6312c0fe85f7065d1cce24d86728bef312c0fe85f70e66166433947fd94d2295452e80f11f951da63fe8768a0130fb48278a209ff71cfc7fd4f8d85a23e32803c1b300253a564ee8a371d2a26aa7f2c9a701a228ca70ac8071c2903ae075859a84af1b7c2ba85bb0f3e1f0c12b81bc9fc3160430080fb0b4d3f5e34382b90d053f461b88e0a9f8b03740994fc1901a0bbc767c5751d9d3eee2b68f868f1306cc40687890ae6222a7d7c57b155d3ea636582290d2925ee06b897a9f0f1fdc7e84f6f85da3bca710c37f1e6a038c71084568acf3cd421b8566813f182404f44198832106c0094f69901a3cd422b845503723d7617680709eb733ec3f54f478d9215ac3ca4b778ff22dda77ac1b31de93cee7b98ff719f5060e0c181aa83b7076c32e4e2386ea3aa26dac6cb1da50c3e31e87a7161e0c3c3e445358376203429a4c6b93fa0ccc1f68a0b06b60d8484d89d1069e267a307c55f0ef50dde0c687d8839f0ddc0e745b98f720cc21f6c7ab0b720fb41018a03140e1ea478f8a0e87db0fb42dc8203140628246da860f0f5a1ea48328c6b141d183e3d685b90406280c6da8fa887db27f41f687ad1c462e542df860e9c47279c50389ff096e16e45008203140615ec5c8899e8b831ec450745b98f5a281c71189b913ce27f42dc899f07da18643c689fe8b73388c1f685b90c321702711ce23071627f2711ce23101627f2711c3ed0db638562d887c287db1ea41f64dcf8b6200b483285c087db373c1f685b11c2a373c1f685b10f5a281c4dc8f3b1c4627f279dca07140a1eb44f3863d202e27fa711c8070dbe1f0c1aa89e7042641941308edf156a274270ac02d13f9373e5039031141a0fb479289fc87db419c503820314061ea45078a0514020fb470a8dcf13f9385681886af8d5e28321f6c333140e15ec1f64dcf870200bc05289fe8cff1e8c33f83429a7b076c4a88d328e1306ec1ba845a84f7034c13d46af90ca27f20efc6af0e12077c69e4db98af6172c2e48e6d028e01ec27b4db58f5217fc5074cf383f2312263fce2d17ee2a6245ec8bd1c992c1617d80cb063d25463d087a512a1) (ReplayFast.packedGroup 6 0x353c0ea809906520cbc1b880c310d51cd61f28f808e5301cc03a805900ee015c02d80cd129205444c686a904660c1c6a78d8903aa1ca4039807500b201dc02b805b019a25240a8898d0d5235e469f8ade8bcf26540a8898d0e6a2654039807500b201dc02b805b019a25240a8898d0d52026c04b82410426179a39ac35f0bcf1ec44b443eb9b3a26220a8c151131201cc03a805900ee015c02d80cd12921a9404d809d0ef21cec615420781a22d620a8c97100e601d402c807700ae016c0668949040e25940a889750d563afa0a8c07300ea016403b805700b603344a490650f5a25740a8896901fa3d0a103c971040e25d4039807500b201dc02b805b019a252435584f8840f1b7c2f341d38e6a07fa076c09701320da409140cd8136025c06680ed1322081c4b883eb0f5626343d787b3132a25a41af8d4f03aa1ffc12082090d2a12b404b809d09ae33144ba897d0982251c0e988e4928f3eac19785030776257c3e448e5812e026406180db10d7048c4ae41d383a609dc7ee47ff8136027439c874d0ef22622334c09b013a21aa28dc47915bd0fae3588971019a081c04b80990d761ad435e8989130225d438b8c610fda347449a8f3500e2422c24a81f501be2574195836906da25a4152c0fd0241081e4b282a51312016402d807300ea01dc02b8207128a07841f54207854a262410380cd013602743d5866d131a1c0c35d877a854b081c1528d2313010a964b282330c921eac4c686b506ca3622103c9650466075449f8669040e0a9428d46c18e2e4052334c233127e259406686690d8236ac4c446c192ca07541f5466983aa19a428dd01513120fae35883650d76353a076c0cd0a3626046ac871f01da0754335847912e21ffc401898d13121aec1f5896506ca353a1f5cde712fa0fac6e689788a37146c358c7ab1319146e28d89890d621924119809b013a25c436088e50ef63624381878f0f9d23961b4835f06ca25744b48965128e0f9441a46c1900a25c228dc0cd0466146c40189708a371d3438c86fb0df21e5c3ca8347057e146c1788af11c951a3614c8c488c97026c04e897107ca21ac4c840cd80b2016c039807500ee015c32589450d2e08cc04d809d0f561ecc346898d12d20d7c36089750d9226243bd8d891a9e1c1432b81d513221e3c19780c3019a16544bc478f87ca25c2360c35f00b2016c039807500ee015c4a28233012e02746c48d4f09b207542438979019a0cbc2c48fd50df21bec28f829900e1033604c80c301ce03344ae464b8d2e1b0435f86c3131a25d43d9896906be262404d8097013a353c26c81d508f2316c339458d8fae1f540c886070b1a29fc6a3897c8b1b351c4a042d99bd60b620f9c775188e43920c9c5d903e629540198a6711b633e43c78a0f122e25644ca8a3f0f8e1f2c4b5870f0e220eec1e28b850b1a192c24081931ad624da2c6c58f0b2a15f4472858c965f06cc3198afb8ea63e2a492c37f1d51236e0f9887391b629523c7c78f0e061f14455478f8f1e390c73d8925082a14247a7478f8f1e3f723fec27d08260ec23c7c3d10f1d060608f81810245111684a8abb165d0e3e1748070806700cc1c78d0314410e3e43987fd1aae00cc36d8b7f14620e3c3d684448ffb355c0788a55147e28c401987ab14ba1a7431e87fd0dc2298c6ea8b4d0ede2dca3feca5514621eac52e869d1aae35ac3d689fb00662bec0ab8d7d0ffa298a57dca31096e2bea0fcc66b0cda128c0fc85ef00e1355e43985d91b023ed453185b1146200cc3d687ab1aae27ec78d8a5d0f8612dc35186db14aa18f45a687390df62e444d98ef305320a547a84d818b6236040194fb58f5628c42ec8f1b14ba12dc01988730f5a27ec5c88ef30b1226cc1508f51a17e28827a6c72d1de53d2e2c48fc09def04b409885bd00a93bbe7548ec58b12094a735c2ef101a1c22734ca390e0a28d2733ce5919f5165e3ae8cfb0eb6004c33685970ce5389e3fa87eb00723dbc7dd461f8c3e3fda2cbc7f5036614a403c87870f0a3bd431d85971d61382669c86f89c0b1b5c7414dc78a9a34e4339464d85223d2c3264c2b8f522652435c7050ef5216e3658e82909f0d941ad836712c225a44ae82ef083a1c220a4c2f70f4e38c403a807300ae216c427886b02920724802485b85ee1e9c48d88d700b20f0442d864d18560d6c4b48dc7103219146d14dc78c86368e3d989848c9b19346d14d45894216bc2cd446588ca3512660c80519ad2236173880d03763aa422d85891ea114de037806b0bf1119e23385c919da14446608537091a223425e4dc5895a23f2117c5d9045d36060168a209aaf37140194a9f810a163a0f9c079144207cc7ee81fd153d3406015801283e701e47ee85dd14d225ac1e8909503e642da67ac9fb06be2732650c1591565248e1b28aa50d6a07846ba87c712a2248c7134c798d96148a5b3ca3f1ad6164257dcb91136523960ea899512b2030c198837d06fe273447289b2924b104c8128503124907ce0f9878e95771b0c2914a9fa12a42da49bc6411ccd248e3d282f91c26163a0b3c16702d2048a48ac01d037923563d588d50086403401948d5808600cc40587ab0f5a080c680842307da23540cdc9151dd617fc0cd8a4891ab435c63280328db318f449b45e78b760982264c577085f2e0c51c4043845e010c26486d90702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2574027834f0b7a2d544b280f317190c664ba815112d204cc06689610136025c03b807500e6016c02b809d00b225c41f58991054a257429a8989063219a435c877b184a25944c084d909ae1c0c17a84790cd60cfc36286811291192e39d86a10ef1146e36e8ee487bb053c038413980ee01d4039805b00ae016409c899514ea1ebc4a482a512ba146c1ee89910c9625d43538ebe87bb1fbc1ee464b8b0205444b480cd12c201dc03a807300b6015c02c864b128a18f433487a713120ce43718b930491192e066896109c61b7454f89788a3716040a88969019a258448d807700ea01cc02d88d700ae0164381864b0f460bd417f8339060225942d48bdf097225d440e834d10ba146c4a2464b8e06026c04e8c0f13021c5c4c486a10ef50a960a889690266025c04c82a48a3705444b480cd00b21a6c36787a6827305444b48971026603344b0807700ea01cc02d805700b20fac4c8813907760f3c3e489650e060bd418d81d50a36251438286530cae26247e08ade8a3703344b0866d0ce61a5c36e851a827325c41f5899107660ec409c872f101a26245b281710c951cbe4b880cd12c21c94394c3891bdd1c960a889690266025c04c82a512b91c4e59784588c9719a44c082791de63f74038897912fa14a46cf866b0fa61a5c61243eb900a2d941ee415192e205441f589650266025c04c871312ba192c09180c301a235144bc471382a203344b085710c9725d46d184f98d4e13e22b8c1bb06e616f436e804f0c723a7442f906e82a3016402d807300ea01dc02b89450f6226540a88da307d62594208896d17da264440283fb019a25841b986770d362bbc4c482ef0c961cbc58b8af10ae1192e06689611f823afa0a8c05900b601cc03a807700ae2514066896106e60fac4b28151132219a4325880d131105461f5896502661c4c0a889888e2703344b08097013239ac4ae812301a22dbc4bc464b80b2016c039807500ee015c4a280cd12c219a45f6898912da0bbc22a845b07763c740d987c90ae61c0c57d43eb819a258403b807500e6016c02b805906de0fac4b8834f12ea1c4c4a2864b12f2382c1dd83e50f962642389c097019a25841b783eb12e20d3c4ba809d0e26136423c834a8e2703344b083eb12e20d3c4ba86a71b45192e04b809d090e1acc26c43eb92ba03344b08133012e02641f589811ca2030c09143eb92ba03344b0836f0266025c03b807500e6016c04c805700b21ecc4a4812301860cac34d80cd12c20dbc325898907d625c20f4c36f20b505460a881e88cd31ab433441e983d23092099c355019a2584099896906b60d844b2895d12e206ec18c82ef101a14d449283fb1e6a15cc2e389950bcf14b45f787d68b8f15cc4068e590842004c2968f86863303344b0834f13120c644ca89750d721ebc75f4319819a25841a7897513121ae403b807500e6016c02b805906321cec4c288650e4a2644874866912890c660668961069e25d435c8c2482670d54099895d06ce25944b8831907d626240a88c2513110fae18c80cd12c21ec44ca83eb092320343eb83fb168606cc3a944458dae2cb21f5c80d019a25843d8899507d6264417783190fae0fec7b484550ae60eec599879a863303344b0873906322624177835112ea014c22286970d4e2dac4c24445819a258418c89890e720d444ba8097013a135c2568fa91d7d0fae39a81f718910c663d881e9132904ce066896112e206ec099898902a2309439c81e9132a1fe420e8f6b1eb507a639d8da282670d54099896512e21edc066896100ee01d4039805b00ae0164177880d0a6a3aa442783fb082210641dd899512da3bbc17b86d70d9631e44a2894912fa18f466883a50b8e1f62099c0cd12c203b409980c3174225e20a8c6a11b4504ce4bc80cd12c201dc03a807300b6015c02c8e51128a05440998fd282a325e44ba86b3090e2b7a099c1f703da16f4027894d026601c4079803f0ade12446e284ea81db302c0fb8ef2819b05444c680ed06d225744b88865132206ec0668989101a0d540f483fb041b2eb422b40cd8bce01cc03a805900ee015c02d80cd1b3a25220f4c5e700e601d402c807700ae016c066894902a22634354878f02a22634076836912ba25c42f3807300ea016403b805700b603344a486a9101a3afc3ec85fb1e1903b64b8820d12ba01cc03a805900ee015c02d80cd1292026c04b8151131a1aa4120821312d2353c0ea80ed0186394c2f3807300ea016403b805700b603344a48151131a1aa404d8097048207a4340820d12ba33144be80ed1d7e08cc4b28d8901a211144bc420d8bce05444c683eb00e601d402c807700ae016c06689490d520c643ec85fb04190c66039807500b201dc02b805b019a252404d809702a2263435485e7048207a4340821312d208241fd87d312e20dd43f1835283d301cc03a805900ee015c02d80cd129205444c686a90bce0fac3ea85fb03d22574106c971101a3c3475f41e980e601d402c807700ae016c066894902a2263435485e707d61ca44c890a50faa026c04b8241041a353c3b5891b0132235c07681210152168c408868310b222d431e871303d20c643e443eb8bce01cc03a805900ee015c02d80cd07d625223c7cd9913111ca639489650f1e01cc03a805900ee015c02d80cd1292026c04b8151131a1aa4120821312d2) (q (ReplayFast.packedGroup 6 0xb0635d89f1058227d2094c59702520d7c26a880d13ea06544fc837f09da27bc2ed8f351fba2f741ce89f089db166c094835f09da17fc4fd459b82520d7c26a880d13ea13b44fd81150996015c01b89ed15ce2f1c4a985b5013e24e226ac12906be06544fc84ed13f60dfc0dd84d50bf62eb45d784568b2f262c27cc3e11de513562de81bb069e0dfc31d8f0d0ade3cd426a44ed82520d7c2de819513f206ec1a7837f00f21fe422584af1da215bc79a898b07c912be3fc837f037633ec20f820c88971fe40dd8e671e190a8622e82a11a4d0fae2de81bb101a3dcc446845719f63f0c0d2861a87cb14dc693439d83fa0ca20cac1bb069e0dfc4028ddf158904a61a7833906fe0e741f2812913962d4419480c303e22a8c1a7819482530f94094833907d50cd648883350d210fae1a789c3137e26dc08a83eb17ba271c76d897f20e626e21f5c057006e26fc47189c117ba22f21f2c39d06fe0cac06d80c3069e04a41ce833906fe0ca45f28a8d1522065679c8591137d04a61a7839d067226fc1bf87b706520cac0fa81fd0186038c06d908b025206542918f390b21065624a81948253125436184c116d213a409484ec873b0d3c1f28dfa867316dc073898b1e6a12742cd42c198c20a96776908a82db15d436a8e0282a30df457686d703f60f8c5614139862e1f2a01dc8070f7e42243ca856d1c1100de09c80370076176447e893c827325042c08d4882670bfc78a40cd873a1f6204ec057174e03fc4a987d90b6a0ce46c9409b947a29a467b8cec81331f2c506409793522e444f8408584fe09e4077814d0a0201c203bc1af1d82123a03ac44b04ca099c1118f0280e726745c189ec80b7015c0118dd3009900d602b8023006a2a6202bc05712fa02144c6809700b31764101405780e601d402c807700ae016c04b8949010a26343d489950bfe02642d885bb12f22ee44ba4099810a26340668961013226240168970813301cc03a805900ee015c02d8097129202144c687a91e3e265204bc6b1010b016402d807300ea01dc02b8085128a025c35689890d3626143598975019a258404c899112e20bbc406831906a23f044ca87390eae1c0c0d986688133016402d807300ea01dc02b8085128a025c35989750d5a26242ba86971002024c02c805b00e601d403b8057010a251404b86ad13121a6c3a68984812f04cc02c805b00e601d403b8057027208240a889690132252404b896d1cae265453a84af07d625d204bc97100b2016c039807500ee015c0428945026604e4104809912923dc439c81511afe025c4c48969019a258404d83fb043e0cfc64182f507a625941db816d1ea9026e02c805b00e601d403b8057010a251409c8209013225247b8873902a2327413882308133025c4c4874d019a25843658139041205444b481330f5e265472b897112da0bbc40688b11e3a42fc392409780b2016c039807500ee015c0428945013602743bd8705132221944b840858272054403b807500e6016c02b805905822624152808512921a8461287391afe1bea042c2c11312025c4ba86b9019a258415286c5010a2b7a04bc0cd12c20a9487489650266025c04c8bb712f2192c0a88969019a258415290e912ca0bd409c820902660d0c0798652854b0b044c48139041205444b48133019a258427c896505ea165c35c8975068603cc152895d0ca71d644b845978e060b044c4809b013a1dea27cc70312e20b044c480cd12c2026c04e877b09f21ae44ae834f12e913e61608989026603344b0809b012e026404e877b0d721a844ba89850246030c5e742c192e213e44bc80cd12c21b5c09c8151101a17b432989950d023a0c1608755046207342cb468189f23d344bc465389f225e406689610dae203417785ed132204e4104815112d204cc3298703167206e43e483bb1dc211644b283fb1a3119a661087c88ca72034066896105de04e40a889691d06094c3cf87391d321e24543896c89f303344b086d7027208240a889690266025c04c897105de203459684f91cae25b454a8f1d12ca42fc325d0c512b913e606689610dae25c440682ef165a29d449989911c9a1f2c06183bb101e42fc4b280d112b90c66371857518760d447e082ef0eb6004c2c48ef482930bbc18c413980ee01d4039805b00ae016409c814912920fac4ba84f9132a29d4257c96d0b0225c403c815112d20bf406689610f4e18f44c086dd20fe12bc4b28bed132113e60a481510f6e1f443da43eb80e601d402c807700ae016c27c89488497013c1c481bb0eb2020c0d08ef305d2185a0a4c13912da092c4ba87af132a05444b484010d2204cc4b887d9019a258404b809d0cfa339407f85a309ae1a5c359898120fe24cc4b281491321092e4b8813912da03344b086d102a225a43d78995150e1ce41a8898910ca2644334898117da41fc4b24139819a258409c89710826105420b8013132a092c4ba83eb1312192c4c286d112610fae09c824b12ea0fec4b88417132a104c20a801300ee01d4039805b00ae0164785894907d625c2125c3fb12e2105c4ca8413082a004c0a887b7019a25843da869112fa092c32989888497026c04e86b904961dea329c6cb0eae20345ab431987123a6a09cc1390631192e04d809d0c950fae06689610fae2bbc39c835113110c6618c815112d203344b08971054a) (ReplayFast.packedGroup 6 0x2d82039c057150901664e289c31a36271a01ec7ad00b227e400a89f51ae21ea4019803d1e3e27ba02cc0590f5a05cc4fa8f2f00e501663d6817313ea201c3d5844b00b215d41f882570f2a1d442e9405988960ff403984670cd619b40fc84a3093624fc02c44af8cd6128c24d80598f5601640de44678f5a27ac225817313ea201c03985ef08ce22c41a3807088cf35c43d68ee713e1112e3d6817313ea01cc6b887a9089600ca1fec7ad02e627d403987a9006635c41fe844b8dbe17644f5890913dd0ff63d680730b6209844f443eb8da6080e59c8a9282e701cc3d68d710f5200cc78f85d913dd01ce3d480330f5a35c43d5820313de01cc78f89f480e71eb41f589eb02e6273c03983f182ae419409341738f5a27a43d683eb13d61ea401987ab040627bc2ff89ed18c635c41c081730db227c20b9c8090dbe0e043d4803318c23bb479a80710fb21f840b98d2c87d71eb43d480330f56080c4f785ff13da2ee46b843878d562d32165c8070da60e441c387a907d6152430d82ca87d718cc0bb8a8319ce01c2165c8070da60e441c387c3002a152431d80130efe0b2c335866d07d614dc746883887d707543d483551de60a8c6978d69186a0fb41f589cb13f22ab452d43eb86aa2b3c4e943878b7e01542538807002a1ea439c808f03620e1c1f587bd07e218ec3bf805907fa2d1c335893f0c550ff650b8a110e723abc50c43f18f6a16fc02a84a7036200cc2fd81a50346067c0978c331bf90fae0d888070b7e04d41f587c2870f06c440385bf070e3a9409a83eb8f0a068c31d43e595ae33f44e142bf8b7a3e3a13ac057006e12dc24b4195a05e282a0c9c6a914ad033617e857b181d026e79b8070813306540668099013505ae10782171389058e3fb807906fe0f3c57b8417017e05ac0d7815f0032036c1954129857e1bda04cc057006e01e419c8c63069e0dfc26581bb0b7a1fe422580bf02520eec79a856f01323b4417e85fb0f4e1f2c52489cb122628f41fe85cb174a0514233412980f20f9205fc3cf1825026e1f5880d032a0fc42b7850f017e16f40dd80cd02520d3c1bf8307099617ac294819307320f3c13a84e9095a058c04d42c180ae2c1c276416382c612ba13ac399099612bc0b18cf70faa09d436181ea82c7015c63187cb0f8e0b0447d8aa914663c440b185ca85830b043e544af80ae245c5348a3f115613b43e543eb832a0fc403780bf0b7a06ec0668129069e0dfc26585eb07d6349c1e7819287d70dfc05f819507e215bc25783eb0a3e14b42de81bb0a5218ec03784d51c8e13a43a68c6f003b007477844d586fe06541f8856f037616f431d851f0a5a1be43a98787034a116a257c37f095e06541f8856f037616f431d852d0f6e0f3c22b8415002615547a387b487e33cd44c580bf0a6e422a13ac03700ae313413a8b0712a60fc44e08a49148a2904468861d1e7e20ac3828c3111422e142af8de287e324440798505026109d655487d50fb21ce41fd8c5f08a609f437b419384ea064c079813101860fc4784869114650fc6583895307e2393450143f1806e015c62682fd18ca38bc2ff8cf71862028c522427580ae245c5348a3f14c6283c3e590e3174a37845ee82fd078a1194857419399ca244450140bf8b7a06ec34085db0bba3c8c2ec80cd02520d3c26580bf0326313432940bf83761a042de859b09960d3c09480cd0bb2176c7918f350bba135400985691fba0dfc85c80bf018609d42ea84e509861d841f844e59742418a13ac27509ca036a05fc33102622f9405f83b689ab3cd40bf8ca1032700dc02b8193141a283c47789b91402282441589530c3a1aec4108a7f114a157c79f84d48327015c01b85c506fe0bf40c98ce51c5e100433e8e568ca7236c534459b8b7a06ec34085dd019a04a41bf808d010601140dd85bd0bb63c8c2ec834f0996166c0c9c19314d1166e02b803706fe3cd42cd82ab0b8a194c35882fd19ca395c2008e330cfb03cc5898131105e01fc33e80e310a221b43d38071038e0a0c13583a387460eac0b181868d63015c01b82ab141a26e45008a09189a254c30e86bb104222942af86b10fae1ce4367845317aa3b72367c2d3057e3162358c3fb0fa6343c229465398ca194c3ec4681819a17ec306861100261a044328a6918ca28341e787fc8d030dfc3068611002612bc2de81bb010601142fd85d9019a04a41a787b7032631943ea87d90e72194c1dd8f35079e1f247538abb111d194e1fd859b08a626e45008a0905a62e9c35d833d0481192e4df86bb1471166e20983b1057e114a257c57511190b0602b8b1f0c3a13b2066c057006e04a41a7837f136e06544fc82c10f960eec4c580cd00f227ec2cd85fb0faa1f642da8ae7095e1dc404f8b4e8b37015c066807913f606544fc837f058204a43e583bb131627b43e3834f136e23ac1838f2313ea1c2c25784ed9c6a3c42257c057006e1f2c1e289ed0f8e0a4c1dd88eb15ce2e844a9861d013e030c6708a9706621f5c53f81d51a9503364f784ed00ae06544fc87cb0776262c4f6857b11d60c1c2fd84af0b92172c4fd80cd17c513b601b805713de16f40ca89f906fe1f2c1dd898b13da1f1c0dd88eb069e0c1c29b84ed1ee63b444fa89fb0e163c8478881691c9913b62ba86311a4d13566f28a9685830d3c4db86970d6a0b021cecd971c99))) (q (ReplayFast.packedGroup 6 0x2e543bf42619a06276452082cd1a3613220abc02d002a202c00f87a900661eac0ab8d03136a272c5c18999071a419434986eb0991055e093802d0f5200cc0ab80a513a9055e00a87a900661eac13089bd1706268c5ca81570db62ff2130c7a9006617fc5dc8127805a08bc00a801f0f5628dc52d89dd170626ac5ca8261138a055c36d812684c328dc5c189ab04662e541c68a5b146e290c4058c631c9a163c06184791872137c02a8ead2036049e46d84c8805b1ea400f8015024e00b402a81b5045e00f401987ad0f5609844728eea84c31eac3d4822f005a007c00a812700aa06d463187ad18a506d600a87ad0369087e2e585c918ca20ba016c2610f52007c00a81270f563ef40168a291c322932016cfbd04c21ea400f8015024e08bc01987ab043e00b45fe819b1771087e7de87a9003e0054093822f18c600cc3d687ab0f7616fc029821f0336314a10fc38110160bbc57a8267039a087c11890c3059e32e2130c7a9003e0054093822f18c600f43d58a3703e63ef40858a351d920fb20f9c7ab003e28dc00a822f18c600f43d6805503e606d62df84a6824f0e04681802f11a9005600f8a13045e28540da822f0f5200cc3d687ab002a35546348769024d00563d480330f5617fc13080151a761f72130c7a9006617fc0da87ab024f049c4e98b8313420fc481e4127836a007c3d480330f56049c8068fbd11a9049e2dd88070dbe049c1c287c283f318cc12b403b8e7200ea0f9c9a517f6288a0dac01f0f56286411787a9006635545088bb9142504fe2cd8256803f08bc3d687ab0b62007c403813f0c321b4c0f981b503f2055c7a68ef30cda0a74165879683f306d40f9801f027e1b4c40385b10f5607e41c841b5803e16c401681f3003e04fc36987ab036a2d1c49f84ae83e704fc00f85ef07d504fe3d5801f03e6098401e8807027e26ac07e822f14861ea4488803284c3007c0f986e1100e04fc11785b1007a108c13083810d2e1b7c14f821309f21f8419481d517ca1e344d1835d047a0b4c22a845d07f6065c6538e45076e0fb23c6c01f03e61b8421185b104c21b7c403813f007a1ea411780330f5a1eac7988bfb11b2269a14fc01f03e616c4370842304c21b7c3d4822f0f5a1eac14f89bd1e622df2370c6e1070a3852211c9bb142e00f400f81271e8a28420f9c01f0b621eb43d581f302ae373c50b8a1913a600f45e889ba83e71ea4117803d00661eac4918ef3003e16c401e8423005a0bb40f980510b0204ac2bb86e593aa2fec4cd45778aee268c4d48f45133115de17a8c0f13861e34513412b8dbe15d45a58c710aa604aa211d07b007a07cc59f89d2868b03f41ae821306860d1417f83010812101c39285a883e7007c2d8822f007a1eac5208a43142a27640168bd11381007e3d480330f5607cc00f838b8bda403200fc7ab003e1b6c0fcc7bf03f1007e3d581f30f5208bc0198a190aee3c1c00f41f3845e00f43d480330f5607cc1c5838d0846248c2bbc7ab0f5200cc11786190dca00f4498873b0aee1e3451549318f561ea4019822f0c3200f43d688e50fa9108e0f9838b1e4a1ea401987ab084627144e189c71a36272a375c9c51a36270a0f9c1f30dd6108e49887ab0f5200cc1178f25033608cc40585b1007a24e40ae8c6507da2f442118ebc92733c943d587a9006608bc0cd87d492631eac7928a5711b6296a375c1f304661ea4117880b0b6200f401987ad0f56186402a84a70dd6248e52188cf13551bae30c82330f861a5c117803d0f5200cc3d687ab11ca1baa48dcf1d08a92436109868891cb3cc446ec5ff1e2e1dfe5c889a68dd718643d480330f561f5439d890b0aee3de43bf41f3845e1ea401987ab03e61b964e389c11e3e27120f9c5b110161f0c34b87a9045e3c9401987ab0dca1b6c375819b03e6295c46dcbdd149907ce3d480330f5616c440586e5045e07cc39d901e83e71ea43ea8032826703f41ae8344806f00dc099409d806e027202bc03700ae07ca326c0570c99235e02b8cea918b00dc02b89228bef00dc02b85f681f700dc02b80fa918300dc02b8ffa917b00dc02b8b4e916b015c01b8c7e892f00dc02b8496915700dc02b88bc911b015c4b743d580ae0f52435c057006e310a258c03700ae12c242cc03700ae30b2192c057006e0c92427c057006e230241cc057006e2552418c03700ae384a417c05717c5061602b8184829700dc02b814a83cb015c0f2482d806e015c8484821806e015c869481f80ae357240ec05720c1206e01b8b96903300dc669481580ae2e7a408c05719fd203e02b90b49013015c01b890c8797015c1e541d7806e075a28ac057006e14523ffc057006e23123fec03700ae336a3f1c0371c391ef601b80571a291ede02b80371e411e3e02b8f108f13015c787453b806e015c29d4587806e161a3c2c0571cbd1dfe02b80371c2d028e02b80a28eab00dc5c54735806e2372397c05719951c9602b8e068def015c69846d9806e3412367c0371ac11ac602b803719c111fe01b805708fd002e01b800a8d0300dc40d467d806e2052329c037103118ce01b88108c5700dc02b8a7e8c3700dc02b8c008b37015c01b8c3089db00dc02b882089cb00dc02b882e80ff00dc02b807e89ab015c40f446780ae20c2032c05700c9112e02b882c87fb015c54b425780ae2e120b9c03700ae) (q (ReplayFast.packedGroup 6 0x2854136824d11fe00545238a4b0396270417a8e2f19661d147958b1916261e841fd8b79134e14d452290e3102a1de2126c215041223fc00a8a471496072c4e0825b05ea2854659858b0d421a9c33d8679148a28943eb87a702920cf436c8fe5134e093408e426d91fe00545238a4b0396270417a8e2f04b632cc3b7874511863dc435086a714822914512880d05de1c5c76741cb85ea38bc12d8cb317da1aa40f98213118618ac434826d154a072c23f432d8ee2311a003c079002a291c47f87d10f5e1ec43d689ef05fa0cb400386479fbe0ffc2d088590e7a010a196c0790fa20df449481fb053e0cb423c8a331ad6191a3dfc4170ff22a541e78e4104fa04a43ddcf5b1dea2fe23d6ca5d00f2290a3d5ca4100f229523d4c4d511ae21f43e383cc868304041a0878d83222e9a3bfcb0d0edf166c30e82568def0bd471787a71bba32cc1a0861d0b521bdc5d345e39eb2132c51f8d6b13f626cc07e89e501a200cc5338ed50cee138437280a711ea16a40c8861b112e178c25e424f88ae093c22c476983de1b1475b475b94f60d5c5b6411b823614522bfc63d16423f5c10c4007938201e44e64001800e00041c244cf8a32235a0cbce510186065a18ecb79146506fe6448c14830323fc5198015148e034460d8a4106ce1e942be857f198e0c7c0c08a450eb6120c0df886b0dae27020dfc1d508f2396a0c0ca3301a2005452383670f4a0c7c0ea831d078e331c2bf857d0f4223fc60d8a410d72438c3ad886b07fa112c23c89c10ca61f1c0df87030cea1b1452186870d0a133c0c088c08eb728cc068819798c6164a083c56d0ae620348618f3515f2065c0dc8b1b020d008e011802704851cc61b48d248e0306ec1b883cf0822115c4068e488de72fb43db89d88dd7269c50183611c7110868538a06873b107c210839d002606e421f856d0c6e3e1a1cec41f0842004c2b6875b0fea10741ce8ef30bde18dc6fb441d883e108400984370b123e1a1cec41f0842004c3ad856d0fea1a4c52d8417140e10743d48a59073a271457c82ef217e27748118e94873b01e420f8421002615b43ad8693083a27cc20b87a914b20e74296835f140e0bf41fd8a5b0bf22fb40bd89dd06560dfc70f439d946e107c21080130ada1fd467d863b0eb6105c503807914861e6c7be84370c5e296c5f6839d13b91ba677985eb05da222a372c2f516211b8603f88748dbf15d42d78ff719f63bcc31d82ed03663eec00946db807e0b9400946d399e63562228c38908a11aae1b685730ada10647b446938e623122337c2ef217d189623e884e8c3302a41a046178df63aec3cd45d38362042409a42c9966e0ecc1db8279059104f609e80d50d0221121c2c385091916fe06888aa8b772bb4568849f1e6916c614988d68b4f0f1435845779ada26f2077c0ef0765158e3f1865c858f122c32e41f98abe019445241d1858e07420e6c1cd0459034e3958da48197032c06981f88aa3108430b45459612207a27dcc290ede2e02092c0e50249139e6b18d4689bf1e8c17c82fb0cba002c6c744c986ca386a092c3890249130e423861a895f130c2b584f0844304243fd403f809e0de425780710a8a124c2638221007e3f12263c263053a0992257c49d0ac613ca253c3790c71109e63180f30b4e17ec7918a14873728545248015148e292c1cd80990847108c519439b94660ccc1cd84239c3228921cdca15037628cc5a98c630bf6254c04f8e290fb216d43e5839b11790fc61388f5a839f3e2c2b68573039e004a1f5c06f05da09e448a8fa087731d0431543918fe2335c56d8a51072227843d78a3b00f2291c2bd87b114b218f47c889f687231fc441a817b1d0a05c457b819515b6294466b8a3b0f5e17a452c438d93ee26bc5fd8a2c8433186c5728218825f06c4760812e82cb04842cd816504990e160328892834b069475a438197ca1c021b7c4fb098d0d5e073838303f60cb218dc06b21c20a7456142cf8dae0b361b78a9c85972bcc7c1429f81160df4251834a84cf08845cd42618e7637ac3ba422f81220dcc20c8b4083e707741e38b9c836b07b448f419b84f239720abd023063504ae0ca87a6824f32d44e486e913ed043e0fa8ccc80871e8c1af88590e6a2a0430d403d821e194a01dc27700e1003683480e7197e0032017c6530c3500b66eb8a42803f32b451b4015802a2194117801f18c600f4016812702ae08cc0f9802f00aa06d437280430d5600ea021cb83134500ee3d587ad0f5200f4117802d024e055c017823300aa06d4019801f03e604ac021821318c62e0c4d18577096e1b4c01d86888087010c019412b98c62372021c233178e19ba017c157046600b43d4822f002a202c00f85bb005e0e345ca81bb20ca1a4c02184e70c7614dc8138d2705e61b34758845b1eea147c1d686fe80870054017906503760e342dd8157046600b4405801f0f5a333c61c8fbf0de6109c22d8129077100be0f9803d02ae08cc00a801f045e1ea401987ab00a200bc021819b1c2210ca017c5bb10161b7c2ba802f169604ac2e98551089e18ea0f9c1570466049c01687a9002a202c00f803d00661eb43d589d703e60bd41ab8b8f071a4194349862482af00b400a801f02ae28f44eb89bf02162fb41f64157824e00b400a822f003e318c01e87a90066055c52489c11a06289425b82610db6) (ReplayFast.packedGroup 6 0x38cc3b74105820a0b0c67d87e51495041617789c105da10fc21c8441002a291c00389d911fe18ec3178ef3149228cc0168bed0f8e32cc5018703118a10443ca8a4113de1afc082402d882e11fa003c007148a109c0cb802d14961ec44f7811f1382108c521821309222ffc2fd8cfb0eba0b9c0a68925134e305c664449187f6105c6538a02884700b41a2c7af14950a36406856d0ae6004c79a88b7083e0b9c313411f805a292c08f87af1485047e0038a45101a00b452582ef084e1d3c08f814d0ada00e4152411f802a291c2138007148a20340168a4b063228943538151148218f41be82ef0e9e3e2c0a68972805b001c5228427005a27bc355828d05de12447c5814d023e3b8214ec14b0e8e372c3eb428d884e00b414e89ee83531ecc4f7402d800e2914406802d0e721f5c54383fb14060f3c152828d084e06a43e342a585de0df422a428d800e291400a8a4713821aa40ebc74d148506a60168739150e280c1e78007148a1f5c1fd880d092227043a981a90366269c1bf84568353109c0038a45005a1ce43eb84070faa17ec5438c4d101a0c1c0d48a250aea1d4c0d9863b0b5e1f2c519861d058106a60238d1f068a0a340eb402d8666001c522880d084e065c016814d124a269c15284230aea289402981071382011c3e38703039e31740d48c170241108e2138007148a09b65ea8f8a829b0eec79a87c90ae61c0c7c5402d802a291c0038a45101a23fc16982ed05de27041368a25029a0d144d385970846318c52085bb148600b478b84968b771afc7458794868b00545238115191a03f415281d5182a0f3c824414d800e2914177826d00aa0b9c176880d0ada15cc0098f3500e206cc71082a5029a2aca136c015148e109c0cb8007148a0ccc04c89a70aea0bbc4e0880d11fe09b43ca86c90daa290c5208b27068909b65ea8426823f06e431b4007800e292c13689ef189a109c0038a4b04da27bc08f8a33105623fc2bc8f3f0efe13e638687c6823f001c5258427023e290c27c877d0b760fec501826d13de41a44d38c4d032e2c4c41588ff0c362ac407e87a30f4a00dc2d48b0308c228947ac8ba914811df613689ef084e001c525819711fe100417e8b131c6620ba2ddc4271406390413c87c7084e001c5258b0b04da27bc4158c4d0b3623fc386870b04ae3cfc7798a3284db047c13644f98ed6005452384f911a1047e2138007149623fc68d8aef0e7629043ea81910b7627bc08f8a030dd7181c417411f884e0f3c54a8e850e02047c2e3c0bd1ea516ee00a8a47000e292c213873b1a36290447f8d0914062a5442c89c089f3005452386bb0d722704512837d0b75001e27c8a410ed6001c3df8a0289f32f74213c86514910a9600a86eb148d0a7608f8c63175a047c519859101863a1208fc36d192e270427c8e0b1d0a0ca44d38051018607542f58f89059601c40438a8d14822f9414e82a5023e28942498bdd148a1aac7c586630efa3da208fc015148e1ad41b68197023d0a9600a8a470d6a0db40cb85af144a047e0238c030412047c07983530832141c37f41978f8a0054523835504a6065c5198a15054a27041b489a70b660032152c7c7054a291412981971466285438287dc854b094c0cb8a33142a0054523880d054a292c2cb89a706c20da44f789c10d560bbc04584910e361e6a1cdc5eb01150a9600a8a470f6227bc1b0835f134e03b44e0419784a60d5400a8a47032e27bc1b0835f142a269c4e081bb054a291429a82ef1dc23cd42b985c7100d0a961528bdd14810a963b58015148e065c4f78a1506c2269c129835f13821f141528a4321d21cdc70742a58fc2065c4f78253142a280c68480071495065e2c58253002a291c50a839b14820a941b489c1032e11e449442a5934e162c6318427144a2854129839b14821f8450188ff0f62292c4a98df11e7e027c4178a45054a166c12b83c30f950a962018a430d7e034c1524427942a0e6c52087e11406162c1aa88ff0ae21ec46318a4b12a6027c2138a45105f2bfc40fc59b0145109e0dd858b084e2ec477b439b942a094c00a8a4707360da45ee8a450d561ec4403ca4b13820bbc406825309222f543cd44918e7212421cdca150f8a162c12989a70f620e6c403480b813e166a1cdc80d07351f8612987e11016290454a8a149017094c3f08355002a291c40589a706c228544f783cf08222f74522880d1651202e12987e1142a06ec1e78ee1100f2f74522453187fa14c23f0c015148e27041b4835f134e285438089ee8fbb0a7c52046db8c7a3cac45a425384a6276219ec5b70dc61b6a110c1af0441094e00a8a4706ce269c1ad89ef06ca270450a8bed140610443d98535148629143508253144a12dc3d88a4b16161cec5e387d7169a1a243048645056e0862129c015148e28541ad89ef06ca27041b389a704a62fb450184110f66290c29a8a450d4216cc2b8833d14821f0e38287718cb619ee18a87c88cf316cc02786d1024a17ac263807084a7094c519447f97da280a227c2ef1d51094e3e58317174107fe18381ff142a0bbc4068c5d1116094c009444982d20f2a19ec63d0a362902136c7b314850936224844f0661072e65988ff0af22e9430e8ba108960c443d384650c8a194a082ca4305ea041400a8a4714960bd4717825b142a32cc47f826d042a072c552847e8397)))) (q (q (ReplayFast.packedGroup 6 0x14de3a584ed118d0de63fa83f0867b013c371837900f215d42de8cfb0ba618ec27981770a520cf42fc44cf8b1e16440678830892f16dc77242898776406211ac2350511124603c800688ff11b4329445f8df229f42808c0d00e11116296851f0df9110e08880c0855b39dc1564441958e01c21f6c3ed141500ce0198a6682eb39bc37f86fb033a153c0ba443d868218aa0dec72505f606f2056c0ad0c3110de2db8dc2884f1aec12144238f42193a203c8310b1d0fae33f85a887bb0bec32943b583c22f221c7c91907450e1628f86f8868b0adc45e431d81ea1ef208cc407023107fe1e184ce83af0f3c197832b06fa0802003c0071429072e0c6878c835332a468e41818e762c2c25b8b4d0d12191410c40eb896e03862cd88e10a2901ce2d98371089900b62768dda800f001c4ec8015148e03ac525802d06b62a82016c1d7148a0054523818114861a840758a4b005a1ce400389d911fe06a452080e11ee22c943d885f513de05fc85284bb05ea01cc0dec5850f4d06a601680eb1496001c4ec8015148e075c5228181148624cc52487650ece004c0bf88ff0e721ec44f7885913821a8464a82f5214a341c65981a9144a2d3464384b70f42169441c88210e1614ca0d4c0eb000e27640d48cd90b5e16f418e89a6835324cc524800713b2075c5228d0711fe146c5198ba121c6032a0c0c34501d7075c522802d0e72001c4ec88ff071e29243e3870d0e1632cc1fe87d7000e00b40eb838f149229143e3870514820f741f581ff037a03ac386870b03523c740e581811485072e0eb8a45002a291c0168739000e276447f86a115de1f543e5819107920ff412b8871039627bc20387550b361de4461821305b1072e0eb8a45002a291c00389d903221a840dd802d0e7223fc19983751c921e142b882b71e2e1a220d4c38f14921f1c00389d903ae2914385870d11fe0b145198cb307fa06a20c0c7390f6606020d4c00713b2075c52287cb005a1ce455281cb0b1a06a452142c580de3bca0d4c82b035106064f784070b1903ae003802d03ae291438283dd07d61c2c386802d000e27643168bad03023bcc13c8ff1076a153c69c80ea837b001c4ec802d03ae29141c78a490f8e1c1452083dd07d61c2c38681ff058a2eb40c08ef30bde17ac13c8ff1076a06f42a78d3902be22b4690808d03663d044454181934e23fc5198fe50b2215f40c0859519660e12162c007005a075c522838f14921f1c3828a4107ba0fac0ff81bb175a116422b82c5071238fc7a08ff10a9e34e469043eb87f60534577876114850f7623f89d8871f20140ff8c4907ce1f3a0ffc7030f8e1c9c52441d783ae0e3c0ff8a48871f17cc58b41ff97aa075e0ff8a4903ae28947e08575101a001c4ec8bed14060f741c78ef305da0f443cf86d507d50f760eb8a250aea00b439c8f230b7a3cec2fd87d514950e3e51989a718c62de20ffc1d7144a3f044e08575101a17b46248a3307ce0bb43cf86970daa1b245208a430c7a001c4ec81e1002a291c1b2802d0e7225445bc8bc3134e388c4f741d783fe290401687391d5e075a14ac2ef0889094e17a8e2e83ff1924406876b005a001c4ec88ff12661d4c52481b317da280c20a87cb07760f241e387a908b2323c287878705da07fc336411f8aea1b543ca402d800e276408f8a49005a2fb45018253052a065e1d88c8f032e1be214ac11f17aa2922136c0850df1094e1dd811f0f96292208fc02d023e29145e6880d0d26094c58b8791195d094e4068ec70f26421a08fc427023e292c016800711fe1bcc5018c9d0f8e1c0c37c86fb0f960eec0cbc3b3010b09f413c8085002613f428383dc823f00b400389d90ff23d6c5f68271140504164028af1106611540dc838e805b0054523800713b200b4129836506ce29244e089a7100a17cc62485f107ce249a016c00713b22194524802d020a29142b6814d08fd04160168559002a291c0828a4b10ca29241fd800713b223fc3b58aef0de6280c3eb87d9162610440a6874313de15a42a1856505ea38cc5c68a25157a0cfc30d85a30d7219242cf87a709a6071c232883a805b065c0828865149600b408f8a44832f005452381051496219452483fb000e276447f843d088620345228aef0de6280c68387d70fb22c4c208874313de0bd47198b8d067e186c31580f304122b9460b80ff0b3e1e9c0e386cf1076086c22f82331dee32cc061877f063e28cc0ea8f1901b9047e00a8a4714920fec00389d911fe1bcc50187d9162610442fd89ef171a305c0dd811f0c7616cc29b402d90ca2924016826c829b104c4644105882e280c4328007020a2762016c00713b2110421b802d082e280c0a6810597da2922016c1051266292c00a8a47005a065c522855905860b4c1fd800713b223fc5248aef14861ecc4f782950d7228942b48013082a11fa14ac2f51a0e32cc3bd882b162638cc385813e832f0b0c003819713b1041601685590586001c4ec8105032f15b43c9879100263b1c20a847f1491041652082d3002a291c52288d10ef61c0c3828a490df60a54624402d886e11040828a45005a290405a8bdd1491053675087ce805b00b44998a48805b001c4ec802d020a291416183fb000e276447f8a4b17a60ba40a684150de6280a0a6caef14861ecc4f780130a5e047e17a88ff10563bcc5198d071966) (q (ReplayFast.packedGroup 6 0x3cc3fd81b71901063e4e983671342089428385c3143232dc16186a70ed600e4510818f0f423cac7eb80e1061b18241bb8c50831f1a9c5be8bdf1846063c74980e084331a1c7eb8219000a2072161c4ad040a1fa2112c5c31432089450884b713a600545368cb70a0e0d9c2e18a19044a284418682ab14361a841618b7d17be063c3d8818114410c3650d86a105862df45ef837b00260c343038ad50c090c360c789a1061a2d3434486450412086421582b70fae28821bdc18f0a5e0c345a686890c8a086415b87d709850c3639d84c285871e842c0868309221cec510422593a60d9c4d08cb7002a170c1aa82c3044a16f402785d300260dec23c8611061a128450988fd1ce6164a308c7a10f4a160428582dc86f715a427986dd061b130c50c8a17125e286a161c9d306ce26842de8cb70b86286450d84ad061a1bc4308889505860dea378c5810b3a2f1c3024611861a128450b84791436170c50c863d0d42274c32e830b0f4d0c362e18a19196e274c1b389a1095a16f45098579061a18f450b806911290c3616e89d3142615e4186859085bb0c9c509428d8f420a3216cc2d905b9000e17c8002811f1e94047460d88221e422fcc6c50eb509b65da826c8ba301ac37845c58b8a17e200cc5c50031057e2e2815e8a1b171428640078ba2001a2f0c5e1000d17962f280068bab1754003415382a6001a0acc159000d13fe27f80068bcf184400345df8c1a001a2eec5df000d176e2ee80068bb3176c003450b8bb2001a284c509000d140e2858006888f140c003428d8f460a321eac5250bcd008e011880e8007000c1ea425386b6094a125c5b7049501d622380748f230dd4724475b859a1d6a2d3c3c30b4d00fe2db803e8f1b0dcc625477d910a10a23b7cfd908711d9661784388ebb1b5c83547318d7a1cc2274c69b159100361bf800c8197009406542bf857e13a207dc05d01f51d3e013886a896b1a9425a4727805220c20f2c02703c91bf60148818824b16dc09244af8d9212ba326c0270c991bce3fc8ef48ddf16244a746ed86fa2a3a373c5b312750cee34b833a810b09fc04246df95d611ba349c723126919c655c845e8c9f00e4457462f902e10b2316cb75087118a66fa83ec8c4f42b421a46239fe6062a30fcc850859186684d83ec8c2f3e9c01946139d0210e22f9cc8b006517c6538842c8baf29cc21445239bfe12fa1c5c49511290b0e3d88014844b005465b89d306ce268411285bd009e170c1aa87b114420b0c1a980f311fa284c28d838a85870fec16182650a461a4400345c38f6600522ddc7af1441130e3d88a2085cb175c00342498d4e12dc6f68d7b0e8a1d1c26140938dc60b9402785d30aea092440080130aa6024a19ec6e305ca1fd419e45a38dce29822cfc3611355037e03880df1f5638341004015802a29ba093c015024d163600a8dae872300541c8412b802a04aa2bec01520510e3600a838c8acf005460f40c9802a03222b2c01517e9156600a8c3e8a4700542914557802a3e6a1c9c0150725141e00a8d5e872f00541cb44bf802a2722237c015121d0e5600a839488bf00544fb4443802a297a21cc01514c910d600a8a2c885b005451d4429802a27821d7c015135d0e7600a87b486f300543774273802a29620c5c01514a105f600a86ec816f0054535408f8b9217340c580b680f31a04424403984e61d3c03c80070f6200e404783790f5e05f450c408f811e00e4774428d8c7e1904410408f84e61ec401c83fb011e399414643198dc6013c2de8e8e851b01e4003817d93d227f450b817785fa30420b8c0151439044600a8b6d1439030600a89f7155626ba047c74f00721ec43fa8613085a0fcc731856d0a5e023c1398079000e3bcc146817b02ee05c40be863b166e030437c85570e0604445a984bf0885044600a817d02f6170c0888fa31199044600a83af19de19dc537846f0d1627a417a8544818315b430987f500721ec42168e630e9e0fcc779828d02e205f41db8b3702f60244047867704e601e4003876b0a0e1bd406087950c2e044434b86e3022a1a2c50988ab1d450a363a780790bf2147c64040398fea10a401c8f2f0dbd00e63fa828d0e9e1f9c3d7839d007210a479183190ada105c1fd82730f621f446b58195087210d42b383e30c6d065600a8195181e294221ac3fb1e26324c7bb8591018610e422f8435065607545c38f7c88bf28144d489f11b36270a21ccc35181e19c2214c01506320a343d7839d007215b43a787f50fce105c13988650f621f4437687950f3a0d1c31b8439087e136c31d8ef302f630d40938d6b0b863bdc079898720061e9a1d7c015075d0c6600a828d0f5e0e7401c856d0fea1f9c18c82ef1f7618dc38e81b90c761074779866f0b850ebe5168a3b16ba2942146c7f50e9e3d6c5ff862905ce11642c4861e84e71d3c03c87170ab21be43fa82731c0a0ebc5ff8f5b0a9a18547fb8d39051a255a1d7c74f0fea09cc1d787170df2047c3d7839d1df21f9c7138fb084e71fd43a787170df2156403c8f630ada34e41399051002610a477c42738fea1d3c38b85591ec615b437c80790ae6143427a87eb1eb617ec311827308be1f446b580790b92001a1d7c5590e9e1c5c5da86f9010a01e420b87f71c0a2bdc5ff83af1b8d156638b8fe884db09b437d454f831a05ca2a1c7f91eb5) (ReplayFast.packedGroup 6 0x10a418b838b002a049c40280b918910e2e221870308723134415867b08862c2c2b387030cc210e421a8703090a35d42cd846f0782095a040c265062e10d4221820d0c46049c00a808108721fe405c87af1de609cc5ad861e81030054132808107210c5e093820d002a0d54432804f037616f40418fbf0b121e0c3664265844a0992106c20d0e3e09963818264862b182441742a7809e18e42478769205613041c5426580360d6c131c7c713c508c63788012841b1c7c5ea8438832f2fb41f641899c620fb205cc2e9054e42fa046c3e908a1006e22f818913f2049c05c801b13ea005417789cf1daa0d5475482951e3a023200dc45f1daa00540dd80b9139e0d5400d89fb126627e43fc8bed13ce105c106401b803602e44e7818913f21f5c3ec873917da279c2ff8ed90f21062600a89330171006e05c80151266117c4fc83fb139e3b5400a812706aa06ec00d8bed0312115c3c187f90c2e1f542da8741117a0634488879083132eb44fc410587a23bca00dc19108be3b5400a81bb13f20fec4e788eb06aa2fb468389e7003627ec20687f9110632cc22b83fd0a1e3c7200dc9f9139e341c5f68191024e08cc00d8deb05b2102c433886e80371f4c3e889f9139e2fb40c8845f07f6006c31386b90eea1de4381855b117a0aac15b89f9139e2fb44f3845f0036189c35c8bad020a05bc4f94105820a004c3b08196820b0a6c37840b98036189c22f89cf1daa00541aa86230d66098c13290d50462185c0dd83f707f6115c229880505a627e43828d7501721f4c3ba40b993f21c1422f86b311d61dec2ae81050b6a0c5c18a830907921e1432d8257031206343d080b90fc50fde22f8ed5002a098c09383f7083b201485f82e918910fde11886170fb208c430b860908be099486a82310c2e273c00d86270c4627e46ba88eb024e08cc3eb87431626166c437862b0e0a1acc16c877b0aba0ff41e0c3c90f910b0e37082d88463005416189f90fe2117c13186231daa0d540dd87af08ae105c11842c388be099486a82630c463b544e7801506aa1f140dd87f908ae105c08283c113cd099622f8ed506aa098c00a844f024d098e00a83bb179a1f2c4fc4231986a27cc31e87a7002a3304573422590ca0052082cc7b13f1036628486f88037117c00d8ed4811b2fb44f3407797ba188a00dc127009e117c00a8355037616f400d81370f7a15bc082807713f61fe4112845705d205e478e83f680ef1f4403b845f083a049c00a83550f7a006c2b781050b7a013c0dd813716aa023406c90d70dba0e2c13181ef2055036602785bd037604dc36884c720dd0236093804f0b7a0d5400a81bb08be006c2b78b5501e604dc25684dd098e01c407288fd0c3d01de093801506aa117c00d85690b7a06ec046807705863b8c1184077824e013c00a85bd08be006c2b4835503760234009813701860364368822309de01dc23c84930c3e2b9c2c940d9824e013c00a85bd08be006c1aa81bb083a1ef42b78105011a04dc061823121ae29e444a861f15ce344a046c04f0119006e76a841d0f7a049c02780150b7a06ec1aa82650c2e036400d808d811a020a00dc04f0b7a2d540dd892d0b7a013c0dd8137003618ec0bd8805058608c486b8a7917450b0e2de81bb009e088c2608077010503662de804f037604dc06c89f30da2131c2798c490cf205ec29485c50f21099676a8015058633ec76840d98b7a013c0dd813704ca0ba4624900f0dba217c278826309e601c40f7847101b10996132845b0dba201480747bd8b7a0d54093804f002a06ec5aa81a10105006e2de804f09e213ac0bd85990dba006c41b441d9daa049c00a841d1e4608140d281488d4b1a9435084be8f6b0c1c1b28522892f1b7424b47a986e242e23c9c06f00d617123c8c5d90eb71774038455389e2154c747422983661d5a086c22902190a5640682948483011c1ae82408a433ec429046f182b20eca1cac39508ad18a62ba8bb28c231b5c40682ef03662cb4445435986b20eba302c58117f5170e6308eed1ec11686195832f03f60e5a2a2c49b0cd5145e36287f28033057c00c80da897312e467645078f4e367c18187fc89873f9c4e386bd145510ae2d7851a883f15ec4b1437b9fc2266a127c24f13a50b8e07f867c849f1ec4214837b049e0b8c20eced50a6a049a1bdc42906f63b54171437b9d9a1fe4127856d083a19bc09382e2849f277c127837b092216041718429058633ec76a89cf11ce105c7668c3506ee27543d3864306490dde2b485bd1da10b8e01c8491139e239c4ef824f07f6105c7668c350a5e15141bd42c3824e1fe420f82e30449093e432876b13c61fe41bb82c30fd61ce43d785d70bea2eb40d989e30ff2115c379824f05a609643ba87030e0a19b44ed4377939e1fe421488e7136a0ddc3f5873910b20dea1bbc9b5024e273c67d837706f71ebc4ee43778852239c10988590e721cf413889d116be168419ec10100850b0e4e78cfb092216042fd82e3067a0e24161433d99f6107c3fc84910b0217ec22d81bb05872aac4cd422586aa389476a41b7860e0d9c3148bed1361063e3ba85170ef1024e00a8cb70b8628644e98367134208941618355031e2844371804f040a16f42ba8e8f0aa6024c65d833d144206dc7798acc836f2684102854b0aa617fc2858a130af226842de82c30b52))) (q (ReplayFast.packedGroup 6 0x22f22cfcd090b3d0e3e6848e5719ca0bf4200838e8c4728145008b8113fd187e84f85228c2f3c7c4ee45ed8c3614fe5528652854f0e2415344bd856e1cc2255c9f513be38ec52b43a788d612f472b418d8bfe28e46a3869119da2e9c15d853f031a00b2081c2f5023a1ab4193882b1a7a18fc30d88970ca636c407f88fc816b03fc488409d93ae17fc04e406982e2040c05a824f01260e9c24885ed142615ec3f784ab15b627f41dd82f70f4e369c0ea80691a2100f6584803c8bb7032c211831e874f02d43d883a7020602d43e885ed117630d46b590010f4d16de00f87a68a83212c44d43a78f5e02d2081c0b50fde0e9a03cc079020514de2a085368a97412c06a450d978a034432a43378f120cda273c029004a009c74888e687b71b7c47343a18f4e431c32f41cba022213a0bac27902e902d60e583a1016a3d942738e63142e28645f389fc816b176c7b287191002398c56d80b5188a0f6c62444e783961c643a686fb016b200434680b488e738bc3ff43df9dae276a1edc2a319aa1bfc239850c8397072c51041f99c6e07e20e5c1cb09ce176a1d0c5ed1425072e51081cb18d216da0e5c1cb14410a5e17a90ab1612191432980ff07d5072e0e58d6f0bb5072e0e5871f07b60a5c36187ed1ab2127c1ef86d3127e05d20e5ca2102e2072c2f683a111e6284c50d8a1713fa15e4356893720aa2bfc04f87b3143218f45928725060a0b7225ec1c704350e860e58297099617b45098a1b13fa15e439d87410e86027c27688990bb6284c2bc85ff0d2233146d884bd05ba11a41d044ef831e152a244c62b0b360ff44468489184d0d162bc87d7013e42ac1a244818b3a13ba017c481005d185678f8a188bab17ec6db4297852e05c21edc3db164605d22b2c7a7218e2b2a14bc297144113ee31e8eaf096e13ea14bca1114361ae42ea82970aca31a44fe840514362bfc19985ed1f9e28443d98a1906f208cc0c045658bb615946a342978e3e17b43eb87390df21bec7d88d11052e31222eac5ed1426386450b41cb942e16dc2ea861506660e6450d85ed14261d043a181cb117917562db85d50c2b351c2ed45d593d210242f68a1311e61f4c2bc809c8b6f1a442ed45658e723b0c624455d82a601c22adc5e70025152e0fc8778823b18243e040f5818a03d408e43dd85f20f722a1c54b0a1913c6256857e89df34cc0de44e79a8e1ecc81e87d30d21069e21281a6898f139c4f244b3860a19f21d0c3a10b9d12c67948a31096617f4661445d8d22298a06bcf6f0e1102560c88094815b02b406b443f8f4a0e842e54235846a0cfa1d6cc8304fe0f4c6fc4265837210fc85442318bb21e4479a82ed0e3a2cbc22e41979e5a021a093c4470dfd02e61368a8881030f3c06c807780560534118401b84ca005403b8355024e02e4227801b179a10e421485d91e3a065a00dc26500360fb403b80810172049c00a8355089e14d41d684c68037006c03b80391196185a112c5030df104e62a481ce80ef08941328077006612c424884390c3e10a409c8e4c8107124402781bb0b7a18e4041817b0b8a18542b78ed08963099403b8033096202e409380150ff2092a03ac5b7024a1b4402781bb00ea1d6203bc265044a10e42218077044a12c413280b9024e00541aa82a70872110c214835504e62fb41f68f1f091d131e66a814c896308940c4438b84f23fc40a685d51cb909463d78273082e12c422b845b0e723c745a685290c7a062c26382510ce506260c482650872110c04080b9002a0d541c5841709de188c2b2870503761fe422d82d309621ce43ba44ef83120e2c00a80810172049c1aa841709de06ec3fc845b08ae094464c8f1c89df12c42fa81af098f105c3fc84571b4a3c72258ce71082e150a10bcc95042e190c3294217992a1a14341821709610e2e13283358872065c214418984ca110c00d84290102049c00a8617098e1ce439d82730716188c21c84430e0a0cd41dc818887171b1437c866b07163ec226ec82b0faa1d543eb44c784ca10e422180770c2e1f5430b85ff04ca10a421c8bed07da02e400a812706aa123a0f7c1ef0447088c78c449385d20f44648448f837612140a6879107a21e0a242c5090ba21e421e0c159034d0ee60158bb50df214242818447029a004c077cf1d01dd0e463a183b881b31d8406c426586aa005409380b904ca0eec22783910c3e06ec00d835b049e0f043c18ef287830f044f2441d8bfe142a1c8c01b06b60e4420e89e304ca435487182c10f8d0fde1418790854f06ec2de82a687230fdc86a83910c3e099400d835b083a278c1e283c3049e27944738471a1c620ac1fe808c8723006c1ad824f13ca10041c8441d84ca0eec09380b9083a0052228cc050fad0fde093826507760d5405c844f00290fa637c83f307cf111c0384075810606842f58071049601d43c143c187f60e46348850a8717145c779435982b21d4c136426580360d6c3e589e30172049c00a83550376201413283e705d21172132c01b06b61f2c62489e2811b254c626862a810302e400d8127002a0d54381808105de0234132835b13c631f475443178cb21984320828f03c9099605c80810c6e02e41aa8015024e020421482ef011a3aa421c83d3032d08360728636811b0bbc58b8803011902e600d8ed506b210a2040c2650102185c00d820d0c46) (q (ReplayFast.packedGroup 6 0x273c274c82b0f9204744a986e10b360a2c450860e874316d40a4430b9aea0044273850c80231e8c00842f997da28020a4c09f117900463d086410c7e32f42ed400b8022062c00582730c7a10b42148149086a032417c8326861300e401942f98d3a18f421687a50ac90526005801104e610b4214818b029217a4139830905f201a4139869f097e10e43e687031f8205c217cc06906160bec17c863d085a10e432e83a10e4e1c44404448b8ea60d421d0c069196610e20a4c1490022002c0c5842d0bd209ca0a4c0690022062c21484391aea0044214800b04e6062c21681490d3e01a421c8cb3031609cc31e842d02e20be417d87270f4a12fc7e08703074105260c5814908510d661e48d28829301a42bc82730c7a10e469e87a71aea32cc27440118016004451a801f02920d6403488fb13ae28f451b8a2308d31a6c7958d75061a32cc45a4149802228d40058a37003e275c0a48359807228fa0edcd331aea38b42ff8cb304ae22d42e4863308d216b20a4c069147a132c34d88fb1c5a35d40a48cb3014b160c2c280a4829301a451e88fb006102960328257112618cc24581da80631a6c5fb8f2b1aea1e9c699809f05ea0bec39288b50b5215fc40e81e106ca00c2008c0390021028658f88aa8023002c00880a114aa052405241cb82a618dc1ac40a5a026289c5268a1700d2240c52985791aca12dc0e280f7135202945f68a05101a072c33783458bb23c720e5c0691206294c2bc8d65096e071407b809f035a37c4659876b0f6a377446b87c6835b3f5c0d640f78af237c475984b719660d9c70080f708f618cc07d82571bba3f5a0a4c00b0022028452a81491e2601a45298161142d052603484cb14a6293448185791966072c3218645068a26a40a4861d1bba01940658893091a164a1a2ccb30af20d9c700861d1bba19520e5c0690af2294c04f8bed149a35944818b83035a1d1c1a28684835b15e43d382fb05f242ac0de881d11f9028600580110142069680981a5035a18f4809868b0ac615e469941ad9c3228a20d2c0691fb628bc63a8a5b0c7a1592050c011035a05242de85750016072c05086971e261a6c278414981261ed479182050292069429a450d9a7a158a050cd3d0d160284286863d0ac514362de8575138a1b8c278c04f0aa60d4450c41cb80d206b400881cb06aa287c3da8f4b089d072e034800b14b618f434d8fdb14d206b40088d3d0f4e3cac04f82f5039608cc2788204839701a431e891313963fe40e541ad8022002c03481ad14d2245c52e89b30d360d9c33441ad835a19e434d89ab06ce15e42868b891aea1b4a33cccb30d1635d43348367135615e46b2809f116919a669e85630f421e8c71445639aea32cc79982570db21e9c274c2fb0e4e431c32e41ad80d22e0c4d840118016276c4f2801113b905864068fc105de0d4438186370e721d4c0d6866880970d4433d8752802301a44f188e72182359479f809f116a1c443a484e88017012c005843503163864216400b809610a40c580110f6601a422f842d087211bc0b8806905ea1b243a6880d1e461c6445885fb154a17140b083270c8218fc0058681113e21442bc8bed197a36e45d0404b8072012c51f8a35002201a44eb8a3d05662fb45008add022a158c51180690d6628f44eb8d7511f626fc83a8e2d19662f2400182571036308c405456380d21d3451e86c90aea284c4068bd50f29028635a81e11a7a35d46598e2d160a095c3938562809719e4159804b0f66028452a89f10c3a42ac08e89531e7e3774129894481431ecc367804b0cf20acc3a6801107b635d465980a11ad627ec65e82f521561a361a0828c814332cc6ba823f101a1a3433780a110b51a366598d7507ca1a341da86e1813e1dfa1dac253076a26da367c04b0cf2004408a876b0f661b3c2118719142d1b3e08a876b07b6108c38c8d751966288411fc5790c3a254c04f83fd0c56094c4f4404b80d23f6c0258c751749012e0348679056629a43d989f90e9a004408a84cb00960d4450f404b80d20bd452989130c26272c7fc87a7160a1f8c3678823009608fc107808c8cf3276c00890c10cf10c5e18b87c88cf301a44f1876b11ce04544558679155e275233cc71913a5108e1ed88aa85671ecc00d401180721ecc00d8011031610a421683af08be05c43a688ed097e0d440648b88813b0f4c33c401180d21ecc3a6809d002228fc4d28a3d13da03f45f68a0112221bc2008c069013a1ecc00d80111206294c3708a54802302743d980111366193c4e682b313f5004604e87b30e9a006c38483db196635d438f80d1002227a417a8b6308460c9a38fc99d0c3a047414690aa802320343a68e4d0e3200445ea885a8e3320343a686c9068e1e42384c06913f23f6c50f80691362034417a80690992354c4e58351145d02763d9801b11ce276c4f289d7133643044e7811d013a38e44e886fd8e9a1bc61f987908dc326a44f8857901fa1bda36fc069143d15de0ac8dbb0f210046034801107ca32cc30f8d730d1a15dc6ba8cbd03c2095c04f8b0d1792166a369ce9f05f20bec393406990ca01a2366c14d002606cc22b468d92fe07844a8467b8366106c22d4679829a116232fca8708bd13ce2d784f28cab000437e45d186ce34da1c5c38b0a12174231dca2913d634244ff4639949a1cec60e46279fc2) (ReplayFast.packedGroup 6 0x3c4c0058ebd1f9a277405589e517ee274c79588e70a161a442c087a701ae273c3be8c4d06020bfc39240d787f6203419980d706f622f2131c6270d2107667fa8070815701a401f800313ba3c4c4f28fcd1d7a002c4e989b503b2360c23c80ab13aa08de484850a815726d467489cf0b5e0a2c0288663095a02aa0eccce9139e3cac5fb8d8d0ed6076413189d5096e2cf418682370a29098e5fb8e2d11ce098c3d3828b13362f6c10e88b50cae0f143e4428b901a3c8c3f280d684c71604285421d8f4a0c1404f872509da18ac662889f11f219f2086cf2301ae3bcc20c871d05da151a05dc63d070e429426f403f80d2000c52d863d14d2272c4f18f1300161d944c98f2b007e298423581eb15de3a5c3ea8191117900fe03489e31396296c7fc8d830a321dac01f8913030a01a43d28a5b0c7a3cac4e58d83122602ec82b8a2f0b5a189205dc0691226162c26584df08c202ae662850a807f01a4489803f1a1a2042001c7af000500fe1df83bc800701a400180bb0016142c01f800317ba000c01f90e304c6341c65985810bfe16d410e40678bfe3704033403f80d2287c0348003007e28bc0558a531e52098c03489130bfe1a446e0891107f6019c0798399021a2b02055c069007e28bc52980030ed6159c79482631d123fe423e80691226019e2c085ff1a8e1a4469980950b6a24441c882e3117900fe00180ab17ba285c00180ab17ba019c368803f13521ecc46789f081571b7c03480670da200fc4d887b3119e27e2033c0030ed6098c2ac8e8900ce2f744e18a17140a341c6598f2909961f1c48187030e1600ac12b83fd1146157c671859b02fe096c3b1801313e2257c13684fd212d019e0348a530006156413189cb1ff21dac744800b0b1602ac3b28d171b661e843d186410c7e13240b48ef305060f3403388790a221502055c0691226132c38381850f461e9426f865d08c602aa121c0d91a01089e3a686fb0d9215d40d287990ebe3aea10ec09f161a2512001c00b0006142a03ac50b0015000e001802d0c9e298a01fc00b071204943ac804f00ea089c084803f0025011610b8a10805b19dc004c5810bfe351c586809f0b6a00b2001c00314aa002403487c714a500260058a170e06293c33b83c9042e289a001c06904c6002c0048a690be61f1c510806914d22734531874d0e061be427a8e2d1aea245c659846710ea07842c58cf100060f2451840039c5a35d465984d510a2112c5f681e108fa011c1ee80030992161c44d400980121f1c034800904c6184c4e58ff90eca19843d087a30c8218fc23c84c91b66087403489cb008a019a10ec511015717fc2e4404580d2184c4e5800b0516090c022806914c219dc1dc82c680cf01a40b4891308ce095c436887f0c660f34055806707561f5c15a826a8013098c005858b043a0ed400486b51375002633b84e70e221c3c659844b1122119c43a88631376002412982da876b01a450f821d8e06098c33b800b0b1608743d984e707ca0ed416d89c70cee0f2410b89bc85b71c44659870f08ce21d416d844b1122218c1fe81e1001208f412d820b0c56161c301853a87cb01a453087030cee0f24163c217145d0876381858d07920f92004c1e117920b6c11e821d0012000c3208c8d058d0f2640686c90aea35dc77943b98d9215d4279409d83720272185c6cb0e061d34769426393b6098c0348bdd13c5098e4e9830b0f6627941dc806904c50ee64ef89cf0cee1c0c3a683b913a230d41adc4011c6611ca185c9d300d2278c3e389e513be1d343818677101a069410b89d485770b9c00942178b021a446a3809f18460aec01641a58aea1b243ca40118316110c0348bdd0871002e0348011031610e4005818997ba110a024c57b007900460088a35001628e40348bdd147900460088049142d03d603485aa8093002c008804901ea06243568a1a8313024c18540f580d2004450f404993a600460058011049e012452787af149a03d40348a530922240c2bd87c70f961c2c38683c90f62112c14b89f08093004402480f58f62006a024c00b009202dc008824f01ea2f7452b863d049e242c28640f580d2296c31e80690f6242ac4fc40498f5e0046034800b0aa6004405b8189034a240c5298a27149e2954526815d178e32cc5f68d0721c61f5c225846709aa0ff40c888271112215c0c1847108161cbc3aa8945042e135c25a804906b603d2238c7d703c70adc0b741a5831200440d28552831301a40058011016e154c26581e30312240c5298a4f14aa29345f68cb31a0e438c0ae8aef07fa1f540c88883045e0234205422f80fa37ac27741e380d2002c008855300361ed41b384330b7a06ec1108759009e129c07980c30af211d42c984ad08f213ac2b4856f00261e340388179045d062605b830b00d202dc34581eb14c229a452d8f710fae3f8c3ea863d03c6264c0c8853d09120cdc69588bc8023004452a855300d2294c0058cb3149e341c48185790dc220ac3d989f0802301a4008800b08e21ecc0c444718022154c034800b0ace0c2c63a8fdb0b1d0046034855300160acc0088a53149e29543d989f1196601a452989031a0e11c2081c57912a607e467186e08023154c00584cb0cee1ecc081830b1aea19c400890aa820701a45838a6114d227e44a981028aa701a44ed89e300162f744ef44f18f66))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc11680111b5a0b82141cce9075506c607b81b1050627940f089dc85070a0c18c838b85fe0c6e48482e286332fb4170ca07121227fa14ac3c3078a235a141c58305f508b64778545140106c62c3801103531b542bf40f7802203dc35f81a9045a179c0ac81b105ca142c14141b1802206c42ba85dd0f222ce411386bf05d63022141c5dd0a4108b635f8757045a004c2ee879116720b843cb86310f3108b635f856d06361e420d8c1b1082a15da0d8c80d0d7e1d5c2ee8b390f2a1e5c2b98f5c835b203414a8f1d0cdd06a607b81ad0352274a0d6c0f703521b7c07b8715035300440d3c6bf0d821c5c81f81a881ef03dc116817081ef06b400880f706e6288207bc1ad002203dc1b989d281ef08b450c8011035a08b428586df090a072c5098319034e06c44dd86a9160e28444d084b70af2254c0e280f6834f32cc583848503961b5c1c581a70f220a0c11f4319890a284c0e586d506320e2c0d8c1a719662c1c4dd89e903e608fa0d3c0af0026179c0d88109034d0c6636a848506320e2e4d0869917110c662ba8318845b06b41b98010825b104440681bb06ea3d5c6c5812d08ae08b40bc8ba286e71c5c2ec838b0f2106b60d6829d92d60bea0d6c1ad02c10a1e40686d705de19ec2bf41ad8a1617242c38011035a0dec17f830f05c6120435784d70d4e34d46958bb91846182435783b508060dcc31582471a1a0ff20d6c0110ed606b447389d713ba274486089d51e7e100c30e84b71aca027c5ef86a709ca18ac27686e1038a214445283c3030e15843e484d3050e11ec25983a8835b1dac5f682f915c61c5c7bf8ca3140e27fc2d58c2317be18242b286a7096e1b5c07989e7038a0a741ba80f703763bdc0d680c30f460c7c6e885928b93161c00885c5901a1c5c31485ad85da1e421b9c717101a1b5c1778e830afe1ce40d987d707f60f241b9845a8b571c5c3ef8daa8b471aa435389bc8b0f274c38a86de8b072fb4507429d97da281c4ff89b9133e1a9c6b284b7061a011c14e457f8e2e0a2a2b7c6c1127e348a2b4c73910b10be617c830e8acb027c6598119215637743bf4545970622aa164c1cb05ca1424164444188820e722a0c5e500e1110636b87171b5630f42a284a30eba053c84b40118072004202ec05d11bd004601f801102e1073e1f9844082b710440dd85eb06ea056a048c0910ea2073a03ac4110761004601f803300ea00420c4c189031501d62a080750cee158e3b580088a8300fc1c387c7007e062c139863d0852002c38180750b0215043d382f508be10442abc80d1de60bb41e887128aa72df421a45418b0218f42148cd107d914ee5f683868a2331943d9845e8a1b31342cd406980d21e4a041c069010513ce03485c489d701a453b41b780d206da273c0690b45137e0348e86801b01a400644d780d2415a264c0691df907ae03481ea886701a421944b580d2326a256c0690d8d12ae0348bfc891701a439b448980d231d2240c0691fb511f603490de88eb01a47f1447380d23fb2235c0690edd11a6034862c88c701a486b446180d23af221dc0691df510e60349062880301a47e343f580d210ea1f2c0690aad0f260348ac0877f01a47cb43bd80d23eb21dcc0690c250ed60348912875701a44fc438780d210e21bdc06913c50cd603489b0861f01a451e430180d2298217fc06914b50bee0348a6885c701a451742db80d20fd2125c06914a5091e03489ca82c301a419a403f807e285c16d87b100d20b6c248803f14a6276c0018a4d02c2293c2c087f91206341c8718cb30896002c4f882470f4e2c2401e8735064a03fc4e18a270cfe092c04b42db807e000c0b0800b149a293c52a82bb9e3e142a0b0c039007e058450b42b59e5e3f020b0c069007e294c4ed8bed00ea160452a85ff0006293448187d50e8a1d1c3488909144e05844e182b513e2091c62680430f4d0ad619981488177203415d40ab8a120b9201fc2b5007e02ec001824f015612443d8858109561c1418742b5807e000c055824f03b6304424841db80d20bd45ec40bb807200fa055c06914b600e472740a59eb60bcc37985f4807f01a4001800b014a00fc75e8bdd14c6393c018c58b016e1a2c6598e2d1aea00c201fc0a50006002c01f80ab0d361a2c510850b0d3618f479581db13a502ae01f8003143100fe005850b056a279405d803f014a002c5f68a0f015626cc31e869b05de203411985810f4e34cc56c8fe105ea27ec2bf8373096e19ec163c48b14610ad605d869b007e0294001800b0d16142c34d863d1e56076c15a42bb9f16073c2b98812856b05840f0c90913a9035e6f4898f0d3618f47958e2d116a1ac400740bb8016142c052800314ba00fc3b58161042e28a2055c80d020a19ba052c0690006278c01f800b143e01a452d869b0c7a29a44c98913014a29840f5892f15de1f540c88480814b142c03485ff1a8e160439c83511d5500fe055803f0006002c0528a5d139a3c4c345858b0a160784587863d11d238b46ba858119661e9c12b80bb117e2b543a540a58016000c789803f0156035c7278e2d1aea1a2c05240d78006035c00540a58b1632cc018c63d08d20294018428b901a1d4c3ca87970ada0aea06bcf130d16035c31e8f2b1e261a2c28581db8c7a16043d382fb03b5035e3b5858b138a07845e4850b05b61f1a055c0690006) (q (ReplayFast.packedGroup 6 0x438c65983fc808700c4008804311ce093c4ee89e513a2358c57787d5080a1baa08fc50b13ad010e018804317da2b8c50389b9023e30d44f381ad84263f7c42c854f1569047e19981ac808700fc01881b3008607648718c3517da2c246598d0715c6279c192844b0b0227fc14b842b023d07661998031035b1ec40d641b3846600c40d98043186a124435081ad19662fb46838ae3141e359471980f70e7620ac161818e836712441998043035b1a845f68d0715c6283c585873b15de1f5430488bd1bd60adc34484b7196613ba07bc6a10e7620ac072404397da281a018c01114ae277c01889c701ee0e6402189ad166227d43d88a631aca06b400889df0a1610ba0abc399055609c445e8bc08087004452b89df00621ed407b890b0376010c51c8f850a8a1244531856513ea0d1430640438022295c4ef89c71216055c56a8581036627d417a8fdf0f4e025402141b383760414306415783761244082860d073900c600889df14ae055c00d8367135a00c42b88a2b17da28243d88a63121205fa018c01113be055c00d8a570016293c3d8803114c5055e00889df17da28240ab89ad0366074e5c1810a8367055c008803f0366298c24885810f6210ac81b41b38022055c4d689df17da295c6b2850b119e06b613187471a8d055e00889df17da2824485811503760e240ab8a6309221fe420b88ab08ae041451c41578022277c5f68a09007e242c0ab810b0a8a05fe1c4848e82fb1c8c3c84157802200fc52b85b30a3608dc51541318c1210143ec412d842611aa08dc467089621740f388a70ca503e610a8c95068603e4460410d878e1f24148815681ef2fb450440ef954a0122072c3fd102a13743bc40bb8aba425a008c011056600e407b8429002203941d7817106c612fc0088355101a006c177867b08520e1c3a98bed07da1044096871b0175039607b817101ee00441aa801b021a03bc08d805501ca10b4214846f070e1dac5f6854506e60fb2072c80d0376362c2d985eb0ba604dc00980e50ada152459c83f88237004400d8355021a1b542de8dad037615fc2e2810900d204c4630906e821b06ec077801100360d5400585b3021a01540be85d3026e083414540f78022006c1aa817f0c3e024c143801102fe024c30f80f7133627944ee800b13b63f341ef8bf71e561074008876b056a275425b830d023631420bfc0110126045407b89e506f62774473801100360ccc3b580ef0a461aa40bf81ad2182275c4558d651e7e0dcc04f89d1080618ac42681b30bf63c8c4ea84b71be23acc28a83fd103a061c11c83c3060a41b41d241b381ee27742e28be8835b004408a801b066636b44ea841d008905fe07b89e50016107407b800b13ba004408a89e500360ccc02289d5021b203408640f780220d9c3da809301de26ac00887b50126006c1aa828701ed04b6208891a81ef00441b387b5012603bc00d89a90c7a1a6c1b3833506aa20343da82ef0cf606dc3b884110e061d4c05d40ef901a0bbc008801b0a6a19bc0dd84191d8a15b436b800b0b6615242c48f8a808b0c341244011807200440778a208023011407789e500220b7a077c0ef0cee158c07b4011825a03bc00881ad0add04b609680f702fe31a4348829c823f0be44eb4045802203bc2b7811f002203bc7ac867701ee1dac022864e825b1ecc077411f81de00440a1880d023e06cc09687b302fe184420a8f1d072906a685889e683472ce40ec417f8022069c077412d825a069a08fc01101de1afc2bf40ef823e05c408f82730066068c07b80110bfe05fc21680ef177210d2077c42d085203bc0cfcb83075d03be4068f23037606b40d4819f082a1b5438b8bab03a619d424f849501dd05fe07b811f006609cc0088dad0273242421a412d85ce04e208fc0f7023e04b4510815b94322424508412d823e03dc00889d30dbe36b43b588f30a8a284a08fc1a301ee00443b5880d023e297448b89e50b0209040bf8611139a1aa414a8a3100aa12dc13a89fb15aa2f7c07981b11366056c09642958b0215d436a8dad147e2e945bc847913660afc2ea8f228483160448b8a5d035228c43538ad517be2df40798601048228fc5d082df018606ec0d68ef7139a0dd413a89fa8483297451884b70ed604e422089b3139a06c60a5804704220ac4344411f81ee06c44ee8909023e27520d8c1a301ee1dac14a838b04820c640d8890911ee151451143198022105438b855685cf06cc40686e8848303dc14a838b03461dac18d81b1048204541c5801106321dac38b875305ce09b437c84fd212e108c4f683db144609d44df431b83461d4c169c3f31de504e640685b3037617ac78e8ef318ba1cb41768139002509066b98011063220343b5857f0ea60b9c38b86f90d2e09b404884fd0a8a425c1698a23137e27b4842824113490b9e3a9880d00260534173809d167202ea18cc76b021615ec2c880250b7d0a5607b811f802220342ff87171796047a0d8c9070a8a28da0d1c16103461b7c0d189d317da27f40d1c29d01ee068c473837b13ba27440d881e113ad08b63e382950f95078630e86911aca169c3e541b193ba00446d681e0834706c407b8011045a2fb417f831b06322fb440681b3061e0bfc1da8ba117061c5c06183351f82047c2de8f23048e1ce40d1885902620dd41d543199b5a2fb41c5422d8ed6) (ReplayFast.packedGroup 6 0x2c3da824700820e6403387b103b606b41d5406780820044013830106f6002c3da803f048e0bfc35083b503d60bec3ea87d7032217fc5858859007a0eaa020c011004e0c041bd800b048e0bfc1da86af077a0bdc3d886470755002e008802706020bfc1bd83b50016010424887b103b6020a020c00b0082004401381eb05f61f542ff817e8017009c0088301001600fc00d82ff0f620aec17d40418022009c18082ff06f60ed435782f70082019c17d84910f62020e1d5803105c601f6584832480cf009c357804100220c0417f806707922bba033c233066615c402182e28083009c1c481bb001600fc00d804116ee0ba4779404185fe092c31e837b05ee004418081eb05f61e9c17f86a108ea16743ea4031871210ac0414027804e006c02080310f622972018c041004e006c4ee87b506ce26ac199803100ce2fb45858a0702fe17fc2c083a10d21019e0208027003627743da83671356241c018800b149a1c1403e83990a1603745148b0b00cd037620885b30376129c09282210f920eec6478f5302be037203ec4210083010401380310d42093c008846113ca01f46b1801b178e185c3048607007a1f5a03ec041049e00c44f2807d13a102b605185cb028a18ca03ec8e71aca0c545e340438d420c342018180808300c4350802700360ccc3da836506ce01f402180ad0f62245c4d98581023629542b88a31096e40745ef8ad5038a180407982190082190c10486890e721cfc76c85ed02ad046e350811a82af3bcc08540ad80623c7c03e4043804e010c00d8bed0b81010e03e8027003602b40214123a06a0b643bc40ad8f6a2fb40db857105c1010e3e88011008501f601383670f6a124403e80ad136605fc056802700621a843d5811b8c7a1f0a056c027003601f43da803106661cec12087d680fb12442c18491004e00c4350801b00221cec0218bc70c12181c3da833317da06dc2b887d713fe078c45e404397da40c2013c011004e093c263802713ba00c412789e515de00442eb8d630faa06444738043007e181c852803d139e046464a862b0c3619f401b858501fe01ee1f587a6807b0fec1cc833302ae22f403d8260804f010c1cc803f006200440138907007a16040568a5d0ff2105c3d889f305ea046c4e286bb03e61e9c8718cb307fa048c0a4807d0bfa25240a0816b05aa132c11e877506f2188203ec9070292135444388510896271417a8581042201f42078b8d067e03fc105814708fe173a108c90707fa271435d82f5129205040b582d51622079e6e0823d01fe1d3a0a4c60102022fc2091c73907e1046e0138043015a29743d889f3082e1fe401e803104660bd42c0890721c61e9c6598d0707fa046c1dd8729135640e407e82450b522c44397411b973a19343e440ad807a17fc3ea8027006200f40218399015a08dc4f940ad8e821d0c2c0833302921a4201ec491073a009c3d6804309220e6401f803100220ccc2088291007a271435d87d516161f5c30488bd055e0aac3ba807b8e06121482f8013088e056484b403d802200fc02180270f5a104414880310faa1824303807b1a0e32cc01e407b8c3a142c51b403d84661eb42088291120e13541fe885710e2228c0d5803d18821ae42b8805b0abe26ac16c81230eee034438184e3146d00f611987ad08220a4424882d90eea1c0c242849320be111c05d402780860e6401f864900621a84683824921c632cc78f8211004a095c225826f16e2160485283dd007a1e9c03d80ad004e1cd414d810501de27b2082c417019704141d882791de5009e002802508960f7426a884508ce21741fe8883136e079c065811b01fe009c59d40ad800a009422583dd09aa2114233885d07fa220c1cc86490466079c065811b063e042c0548bdf004e27ac24b899c804f02b4588840e804b0094013883e84df092402180311e3e1ce41088cb321c6341c1fe88c1050e09bc4fd89cd02022c02143c0310e72010c01f828704df1fe420b83f084230e6478f8cb30d42438c683833308221ec448b83fd04ae112c441883d16e20a544e68297214a3764329826f00f6103414e85fd0c560b5410882bc853b245c350901d15aa050631582d509dd01ee2c0807b0c0205046d042978e7223043008c5f083e09e47798a3e852b32cc68386a121c600fc3d8891708ce217422583fd0b0219241198287214a0f7401e800503ce046c18f89b3015215c45ef8a30850f1ce44608601203a107c518842b021509260188043073212441248287139a245c14a89fb16020bd442c810102e63f7a14ac491050e245c12489cd0062341c35080430822142c51f8cb321c6112c1488dd9214a14fa148c73918be0a2e13c8790850f09240188043007e192439d8aef05160bd4570850b10b20a1a145c3990a162c7c3508cb3045f1cec3ea81911a0e05bc1fe870b1aca098445e416f8e761f540c8888308160adc0b7822e850f341c35089bf11c632cc87190a501950926018803f0086092428582868197119c225885d07ba0c9c32280cb03ce0c7a143c49102fe0b7a124c2331a0e1a8439d8aef04820bd408c8cb315c2438c07242418e761f540c882331a0e1a841cc850b02162c1c0ec887111060b64205860708e23cfc2774237a1c63ca46598d071056096c4a440f985ea0ff435080f90235083668382f515c203da0eccd070367))) (q (ReplayFast.packedGroup 6 0xbec012824716160dec04183ab04b620ac31588811082186c0058003076a162c7ac82e30a1617fc46780b51b821334329806112f50096005800300360bec008830106f619dc11987b307560bd4012830f064e04744a9882b0c5601fc4408863074e1abc01a82a702fe0b8c19084cc806b12b423581c1043500960c0800a8037006c012400f880a003a012c0110016000c01a803d004a279453189b3122e27340268a3f03b232cc42a80d114621ecc2f1404d8022009453189e5007a26cc6838035139a1aec48b800b00063d6451890e30a1612c46598fe107fa215431581ab05aa2d6464680c506261d3c08b8cdc804b00f401a800b0006004401288e713be266c4da86bb012a01344ea4095825a011c04a81670f9500960128035007a0044744810d00b726b422e85810bfe3f844678b0d00b50256585804721c602541fe83910c561f5c6f584bc812b1824091403d806a00f404a88e713ca16042ff87d50e72107c4eb8103043e273a04ac03d0022025453189170b022fb48718d071966019426a889f10a203fc51f8e4d0f962e9444d8311023f119427b85fd1b7103fe04a89170022298c01a89cd1a0e00f435d90e31966135442883fd17da160400580031eb212c43d989fb05ea1e9c0a4862b1622218410780ff047a051c3a7846d0b99025601e8095021b020c02088eb02e5040e1ba81bb0016000c7ac85b300aa3b2c09a4095807a00b4005403d802200f447389df13ca020c4e7882b0a1643044eb8f3f00af0fdc370404d9eb243044eb861d1e7e040c38684f0807b06ec01a800b002200945318917139a1aec5f68a0f0f6627ec17a8cb3009a28c42858d6b147e00f46f881d9068218ac4548b1110c2083c30581e6809b00445318035139a1aec65982f51a0e2fb450789170016000c2658f59147e07641a0803d0c562a040a0403d9ad600445318035139a1aec005852f11ea0cb40a680f30e06090c2f383c0804b00d4041804d007a341c01280950022130c0128d071d12002c4f589e7136e142c57389ed1be2027c0ec8cb30722095c3eb805707f61c0c121879102b201bc0cd403d809a020c01a800b0006132c7ac8d07004a00f404ac25b10562c2c0d9862a807b26dc4f686bb00790136041801113ea142c17a801112163e1451c8359215604746ee8e2f0efd00f66598102806b004401e803511ce277c4f2899b1616013434885ff0f6e3f84467805b8b6a22f2026c01113be266c58588e70016000c11986770f66273c4158c4d01fa01fc30d8863009a275458180370686086c0e38327023d013600889df10562c2c626859b10a6208c07e84cb1eb201344eb81211e7e060a01ac03d0016000c008805b14c626cc48b8d070f66178c4fd84e114620bd407e8cc70dca00d42858fe121c612c409f40359ad628fc6f8809511ea00d42e8405b807a002c008805b0f660f6c0b98067935a233c4fa405b8016000c3628233021a1ecc02d83db00ce05ac415850b02160764046416b801608cc00186c5021a1ecc02d8067133a142c0e940679a0e2fb41ed8c35035227fc4cf8edf1c5e38cc12286b91616331c55a807f0c56082443a83fd19560b640c7405b8016000c3d9810d0466132c7ac83db1a0e05ac08581d921c632cc42a805b03064314033899c82d72fb40d48a011dbe3dfc37b410d8016000c3628011121626b43d989f505ea03f412d824504a6331c0868ab5041232ac3ea86070c560ff430e850b147100f600580110f6600f44ef89e5139e2c2c4158c4d09da227c0b590e3099905ae008803d13be002c00187b3139e27944158b0b189a1394428861b15ca08cc1c7817f13a100f60058003054e1ecc008803d14c6245c4fd82f519662fb46838a0f02fe160487184b119ba0ff40328257113e212c0a4862b162203fc0a38dbd0b9900f600587b302d600f41ed817283033bcc391851682e7010487185811a0e32cc14d809f07fa0e4201ec16b0016000c15387b304662fb41ed817f13fe1ae401e416b801619dc00480110016000c5f6817f1411055e79f86e0808332cc6838025008104b638682d70f920a3c646403d93ce096c4158cb300790106415825b008104960ec87c71056096c3b68f270c55048e6c287d881a303440df820682372a0471e40e58cee132c7ac830f09d636c485540dd8f5e002a00dc01b01071ecc005406790560232020cf2921c604fa01ecd0703b2438c1c880e4804f084c42c87a70e7a0cf41a1400b804e0bfc0058041048e00f43d8812d075500f603380270082091c008830105fe0dec005833506ce00fc35083b503d60bec3ea87d70322020c1d58f1f161600f2041c36705ea084c29c88c3063a2ad2033c0270082091c00882ff06f6002c19a83bd0f622cc41d540418022009c18082ff06f6002c19a83670d4201041cc806709221ec42c08fe103b60eac23987a702e603f433f8c7280cf009c00583350082004418082ff06f60d9c01f86a1076a07ac17d84b50faa3c7c5858191007a0eac07e8253192a31cc33f81bc807b0bec18082ff0d4200f2020c02705fe0dec00583350d5e0bdc02084910b021ec43d383ab08d603f48014041804e0dec005833506ce004418082ff0d5e08cc01f86a103d60bec3ea87d7150e100c0c88b0b0086166c171886f114210ac091830f1c6e157a005c011004e0c0417f837b076a) (q (ReplayFast.packedGroup 6 0x37cc7bd414994ba298c48b80d1139a051c4fd80a985fa160401340798006027448b8a5d012605444e6807913f6203442c82750e7205b45184079800604b404e8149147e15ec52e809302a22734354876b122e0ccc08f8a31174a2e8425b847b038a2b546618eb30c0202a40d880788293000c04e809302a2273448b8a5d029227ec6d68275146105260a38092818b2304416409d818a02740968149119603fa0a4c12d013a03140498147163e1edc52b81e1147103e60fd8378813b000c06280930c921dac0a8812d013a16040a48b1f01f237a43e387cb03fe163a0a4c00306da05240abc4db0005052600182cb163e1924287876b045902760498d470e7217bc001880d167205242518f35034601c4595809c8293000c59c867303fa3bca0a3c00306da325c0a0c5eb059504d60818697095104b6091839c813b000c251849b0cce0272092c2030005048e0018093024317742ec82ca823f000c1b686d51cea1a4c6d58c6100e2125479a8bbc822f000c1b686d50b8504360c989c68207168c51486bd138903fe47587b713e903e651b8f091eed03be1bc866a81cb000c165806f1c1e111c778401d9f620074252406b80d6422a06ec3290005034614f8002818b002c04980c5140218743e382c10f950316503850b1e3e0b846d68a0881771f2c3e3857b052600fc28c858e816b000c2828e84813b021c7d540958e76259a049c0570dbe015c5108057142e015c50c869b0c7a22e4345808313fa015e02b824b05fe18f417d86af076a024c1878481005f1e9c49b869b0c7a3cac182809f197a100c017821c8127015c12582ff0c7a0bec357850b0b0217fc348843f0f4d01de17e80fd0f4e16145588b5f16220ffc10a87250d0614dc62740638462000a02bc39d00c6293452a8a05120601dc51a81e10af237a4201805680ef018c285800314aa29342ff836d192e1f5439c815d0c6e20343558df71de5018e001836d00c601dc4838a5d012a28dc30e8579161a263c6f481310d6220bc348809314ad025628589070f6e002203bc0630c7a1a6c34588b900ee02546b58a3f126e1e9c6f48305080d02560018077012a298c3828b0f05121f2204ac00306da325c40686ab0c6e3dbc00ac67b002901de34d863d11721a2c0318d1b17ee01dc04a84391f0a37a437040958006035c1b68093901a08c2041cde902621b6a03bc69b0d16035c2854063940e23bc507863d0d3622e45fb8f2b00c63dfc0ab8a0080c7000c1998597133e098c2854041800620341be8230807f002c3e584491c9900c62bd8e4d126e031c267401b80061aac406836d0cf61c0c00ac7530f35004606b8a1680170c1c001c00302e2000c4e980310006002c0088a1b11e6006c00a89e9007e04942dd403f802a00440018093007e002c50d801b0d7228447ac8a13196623cc2488a211a0e08fa00dc00311e6006c0088cb31436341c0208a1321c613544288065113e2fb4031857b17422e9408f889a80c7000c0088bed13fa286c4798041142607646838cb3001612445108579013e1b841c88deb0fae1dd41fd87030aee090a020c0030126004450d850b002a27a40208a210f5e002a00dc00300160bd462b40158f66002e00181710006006c005824f0922004436f8a19143623cc4f482f521c632cc683844b002a03bc50940158016093c00186df0022286c00d80151432341c4f482f51966124458490e311e600fc324858100fa009c50889bb01f2125c4d0401b8f62002e0018171000628840018063002a004400d803100ee002c50c88f313d234ec50988590c3a32cc106407780c6000c00a80310036004450d89e90082142a031c0031442000c36f80630666006c005800314322bbc3508bed000623cc5098f3f045d018e0088003009b286415d8a1a8063000c36f4025905627a200dc00313a5002e00180111435000e00d87af0006006c005841704e600943fc84290022008c031804d037600c404182f300ee11641bc83d31e3a383c6d240838ece09c203bc5bd0ff2124467d82f306ee3b4404e852509e500c600187b1082e1fe4008844303760e24394803107a610d470786a304a1018e0058105003500d63fc82e90aa242fc2fa8da88037000c0198387006a17fc00d842d00c61f5200dc035000600cc6a3802517e6006a031c739083d01862ff858115560eba026c19f0859006e01a801b000600cc1f6803d8bfe144201ac0250036002c2ec8f1d02fa121403b402580060e1c0088188803700440018033088609cc78f800308520044019853b07da09cc1f28035086a110c25b86a30e76006c25f85d9004a243422f40358996000c2148011088600cc29d83ed04e61cec1f2846f070e006c25f86a50bb2009422f8cb30fae10246df81d916160502012cf1d017609e403a401b80361e42011c3d11051006e391849280170584001c0dd00160acc00d82fb00220c041bd800b000600941238e891616020c1d5825b105618ac01a830f090200f48558b0b04b620ac30d88970cee0b8c6d88b91004500f635d82f504f621ec01e806304aa38dc24183cd0ef6136411d8b9c807b1aec13d83b507fa0b5c0ee8ba5030a134421340238d760bd413d8b0b04b620ac30d88970c5621ec2cd83b50cee132c072802300c6095471b83cd0ee61dec5ce87d30469008e01182d707f900d6008801b0602) (ReplayFast.packedGroup 6 0x2afc28180de825f3ae400140c78e9a36d2059c74d011200ec2f286368077000c2f086fb044a2f947d580e90076021a044c0030e9a02246da405d85fa0d6a013c0010f5e017400080c70f6631a47ac802713d22c7c50d8a21162602cc096c82b0262207a063c02700ba3ff2059c05d13f9023e0048a6280bb01743d7800080bb2f5402e407b947e01ec500405d811e009c0008677001e031c02e8d730b0202a405987ed08f2046c2c78a3e82371edc08d40b3804e35cc05987b710e503fe75387c680bb031c007808f004e00047ac887300ce046c07f87b700ba339208dc99f119e279a067c39b0005031e0018001018e1b0c3f68693093e1d6a063c08f0a16009c6b9800f0996031c2c680b3019e29545318d6b147e26cc4fd8705197a37841968e9f03f20bf41fe811b0879033e09880cf01f32c2c41740cf935a38e44fa40c780060df433287908167009c2658a0f1412280475389e7140a3dfc30e8f3f0d5a13a2054c18d14c5023e00180010f66026203dc7b7147101e675387050f6e2952013c03917aa009a027c5dd0c6d009e000804f004e089a03bceed0005013e0018077004e003c634876b000219dc3278637129a41544f48d43057231343ff4049800615d436485bd0706013c1028f5f095e130402480db025d01de2ba80010d921dac33b864f18120bac004879080931d5c79e8012804f009c000403180060d441148ee0804f20343a68bd50349003e3d980018002009c00786af066a12442c082ff0f620eac07e807a804f02cc007800105fe1abc36f8301076a124409687b105c601f41d54001800602cc00787d1015200c40008d6b00ee163c3e384790e0619cc07c866a800302cc00080310152003c24887d1004e286c6b58b1f00ee16442c787cb21c6268450c87c7019e031c23c8703052613542258cdf10a2012427a8f7b073e023a03bc0010152284a013c0030166000401880a9001e12443e88115069a35ac58f814b00f201dc50c89bb13d20bf4013407980060dc403c8a1281df000c50080798f962a9c5d0407793fa00060018031015202cc00784910fa201e40008d7300ee05146b587b102e639343e5858f0f8e030c1dd84790e063db40774077892228e42bd87b1206d000600180790062192405480b3001e12443e884cb0f6201dc6b58b1f01e637840be859121c61f2c6f487c70b1e030c1dd806508961c0c000832f112618d40b584f500920e7c7bd417d946e27b464f807b85fa01ea03bc003001e02cc054803100f21ec424887d114ae28244858a39135a15ec4fa80770d2e1aa483f89c680ef03f41f5807680f3000c00787f9006202a405984910fa20dfc0dd812d0f6201e40a28b1f1ad605cc2c887cb01860eec7b685b882e728dc511807d13d9051605980a9001e1244079c4f9028901e6001800f016604b40dd837f006202a42488a57147228ac72680c31d6609740798ef6806302cc7fe8031016602dc054800f09221f443d8807902e61a2c6b580cd17ba163c4f88a2708f60c9452640cd93da0bf42db4079949e28e47d78a2a806302cc05b80a9001e12443e8812d0f6203340b9868b1bc235ac03c8a4d135600c451b407997ba26a44f88079012e03f433f40cd816602a40078491149e295c5048a39019a27d2054c0b3001e1244054817d02fe060450d8a191ae627f4508807d13d1060600180b3015205f40c0800f09220d5c1bc80551422160450c8bdf01e61b9c54d417d82fa060605980a91ff905fe3d8800e815302a4059817f000603441bc8afc82ff02a40bec003094205b67cf8ef28153003c05987b102da236c00780a9026e02cc3d8816d02e612440be8bdd13e21814513417d935205dc4ce4137800616cc073837f037604dc076805482db12445278a57141205dc4fa40a9801e1ec40b688db001e02cc3d880b702da05cc248868b000617ac5ee808b13e202a44e1417397ba28120b6c003013202cc05b868b001e1f445278a57141227d44d6863d00ed01f617e807c82d727cc51b82fd0af6163c232848c82cf3bc4335851d0039058600180e7086d05762bd8a9e8297242c4558a38828b23bc5048a0121c600fa096c0030f620262059c039001d02c600181170131027645589a480f328144f88e611469003e00780790dbd003e03c8a21001e027403c89fd11e61edc50d400f80f2288403c8a190ed6027403c80930c9202c44fe88f3142615ec3e587c707860f1446b851307de003c2018145073e012430d40b181261c5c5bd809d00f2056a04ec079144201e450c809d00f2142c58f89fd1bd2286c57790e31bc22c2c358409d80f228841ce80791432000c04e833b0246024a04ec0030666142c3b5807901262c7c5a48123013a045409684031422284c6b28131096e3acc69a8f3f103a01fc2cd8257016602c443683c305ba05261d481c90f9104b603c89fc8247000c36a86930f2104865a48002813b27f420189bb134228446b28131096e052a03cc07905f6027409081eb1a8d0486001807905f61abc17f809302a2091c1418079013a024c17d811f0715027603c82fb05fe024c04e830115de0f24056c12100050276001807905f61abc17f809302a2091c091828280f3024c04e8a5d122e283c096807914c6438c6f08149147e15ec05187cb1bd22dc41dd844b016a27ec17e8b090f4e01243228145015a)))) (q (q (ReplayFast.packedGroup 6 0x54000801121ce288403986df14321adc0008a191aca2c7c8738083022a0ccc3b589fd142626ec2018131115615e479f807f09ca18ac43688510246284425b8eb31be2145440e818707fa08e418283c302921a1a041ca19163e35944fe8a171426263c20181311c5a3cfc09f407380063f440cc82a31de5004600a86df000600540088a191442020c34d80728107000c5a48b1f13fa285c4c780828023000c00a82cf14323fac001801514422864167850b0d1600444fe409d9fd62862039cb49142d00560008355002a0bfc17d809d066a0da41b08247075601cc171890900060bbc406867b0d561774069c7530c6e1e6a039c0150002027419a8369048e0d841d582ef06aa01ca04ec01505fe1abc04e82e305f624240a8409d8006045417f83b50132045c125863d0b2e3c8c0a8830f090217ec25c800b0f4e2e846cf8305060604f2020c33900050056001876b000201040ae8015192633d408a80990b2e028200ac15d00821dac000801500be0274069858101420da42ff8f0481a70054020809d0002017c0ae876b028e05dc0b68008813b0004020801500be01440ae876b06aa047c78980450d1602741b489c51386035c4dc404580061aac2d78ef30bd60f847b48f831d0a10640f885991306021a00ac00306660574406800106aa04542cb81bb1b160604022815716720b2c037852901a63e6414080150f0e111200ac0030d56203400a40a1963e22ac51b8909144501163b580f9014228dc51185ff00890606001815d0b2e16040dd8041101a00041aa8b53016217ec0c08a5d122e283c52a8a3f0c7a12e40c281890a1e1f341e185068313000c0dd84f301c62fac77b4185837620345a985fb0e221c3c2834183837620345a98d8b0cf63aa400985890a8d060605881bb101a2d4c2fd80010f8e0d54381817f0a3e2efa0bfc0030b2e3cd47b484f30832038c66a8be5066105760018041101a00041aa815d192633d40dd817d8b5a3aa422d8f3507f60f520aec5ad02b905de4e183691351057600d87c682a3000c2ec87911e6a0bb449240d98bbe156a020c0030002054406c804102ba248408e8fb302da2f547e0416d8d360b8434580d682bb000c02080d902a214d41fd869114ba283c4fd817714a904764d5836113e503960018f3521863b847e182d1200d0366001815105de20340008355003619ec06c8a5d14aa033c51f8b5d058d036600182ef00361aac40687c907763b8415283fb0fae1ce41324073901a012a02fc9cd06d226ca02ec9ed06c22692023c99f06c2279a016c00309b60392013c98f0db5003e36a8c6c800b15ac3a88798800300043d78005004e0c0417d86af15fe003c1d583c905fa395c6728e331626139403f885110da1a4417e83a3038609ac142805f18a9009e00282fb000a1dac35780010cee1ecc02e83aa800b00043d787c70002009c02380050f66288408e90550e1a2c7c3a18a131e7e05ca013c047004e00140168a21023a01cc47987b680e700144fe402d8006011c0168027000a01cc6b98a1b144200143db89fc804f001401680010f6631a451080270bca383a013c003000200b43d98005004e43a42f080d902ba126c3eb84c50e721bec0e886950cce0e4c14c843a800b00043d78bd5000905ae84580028153000c362907e800b1f1c007804702d60474385870d0f9602a41e28b1f0006002c0b58027008e003c016800121d2047432486770146112c421816d139a28c451f89fb1ad60bf42c785910f4e350423d883b03aa00140e3854a82db05ac0078aff02da05ce2bc86e082db2bfc78489ed0fb61432054c16b015100ee01d80b58f960eec05a406780ce298a0b5c02d004e000c0b2816b09463bcc73f8c6682d705b4001416580060dfc2d9844c82bb000c7cf8540808f00b401380470001051651186bd137d046e381815c8153002c1608a0080f7002c3e584490b29011e35f80770e9a1b046918dab1ab632a47d28694805b011c0168ffc807723ec03d402d808e00e4510803b0ed600b203cc9ff14023ebc502404780021ebc0138079008e000401d8677015203fa03cc0010f5e011c01d800f023a21cc00180270ace04bc03c87c90776262c08d412f95d2256a054cb1f01521edc07c411d800219dc53181451411011e00087af0ed600ec0138677008e002407cca3f01e23732027ca23042e28fa023c00f0006009c00080890f5e1dac01d8597005a283c51889cd13f626cc2c082fd155603f47f080470bfa30545888164805b00b4000403b809e3ff45ea8491009e009c2b380010cee1ecc01d8b1f025e047407c8a6314aa28fc07889fb1bc2438c3828de90cb20bf434640f9826203e40a2c05d13e904760138b1f141e28244ff8a011d4e279c5028623137204748718f3f03be0a32097c003009e00ec2ec85dd08fa2ec4376403b80021ecc248804f01be00ec39c8d9517ba04ea06fc0030bc2022a059c0bd0dd9013e0278003000202cc06f874d0df608945f2800f1faa1e44200827706520cbc06d839681bf0004013804f018f1d3436586f90df635444828d5b05d60d1c3188c0881672f540018027000202cc063874d0ed6124437c86fb0f66111c5f28f35065e030c06f80010cee402c02e8ba113d9037e07888f0818f000c013800106fa1b2c17788b31e6a031c31b871d025e014c7b38f5f1ab6) (q (ReplayFast.packedGroup 6 0x42c08a8035029600ee2bd800107322f742c78903144e120c27c803e806b000c1a78011000241a42b3810b0466045400e807f0d1615e40838b0d1e7e027c6f880cf096e00d4231811901c2025407b40358006176472a401d80060f3c4a58080802b1f2c3e3829300020e64387848700f50046001800102c641a41bf83cf002206ec406892508ae0fec2d6869101f10046001800100220dfc1e780990822008c647820106510046001800106fe0f3c22740018002004400e80150f62044200ac001003a005400e86df000600d41ab81fb0076000c008849100020d543e583bb0a0a0cc201dc01d1425005600a9070806b007436f80471ffa0076008801d000200d43d88c92806b00740088001009200ec00e8011092200041aa8035002a02342bd87f90376011c2c787cb08f20eec15087b90ce5013e2c78029115500ee00e8011000200ec024c7b101ad00ee00e801100021ec4023806b17ba2d1201ac00300221ec404c8136803b000c00884910002005401d801d010601742bd803503f6163c23c8a8a806b000400e80151f6600440418bdd0072234a00ec03b0022012402780a9000607ec1a782690ce600d4294801c809f01240548003008e0d3c0088015007601240fd81150922052c079805508f2013c33940558b0201542c78b1f13da01f451b40559b9a288a024c0150022124402486af04960eac17e8c110f5e0bfa024c0110f5e000c1a7803b002a0044248800106aa01e42c080cd186e393201dc0d100221ebc00a8001008e02dc039811d0106234c7d9863d0e0a000404183550075011e01c80108077000c3e489770cb500563d880118022000400a803b0091004600a80470022286c36f8a2114322f1c58f86090c0e20bc4fe40498f6641c2023c0030002005401d90e720e206642648fd08077000c00a800106aa00ec0888049008e39447c983bf02f239f402a84a5069501560018001002a00ec08881e9008d01260018001002a00ec0888355008e07ec72881e91f260fd439980e900a6021c13382da808f000400a803b022200443d980f48077000c0008355008e24ac039801500761b7c00881150466016402a804880b3286c02bc6ad142d015600080150dbe288463480111436285c3ec870513d204bc299805518d5011e00a803b18d2004477f403b8f66000c00a8073012607ec72883f5018619cc23c8595142500be3d98c92804f1a847a4401580ae00bc000802700b200ec00880471926005402f8b1f0f6e02b202cc001133e0da44dc4057805e009c008800100b2186467a80d700d62c7c02b408da0ee26fa035c9f506be271a02cc7b30022016417d803b0086139c2ff85d880b300ec021802f00b228fc05a85d880b300ec021802f00020d5402c8b1f0bb21edc07740598076010c01781150022242c51c88ab0bb1010e001806b059500ee01380110002010c01d4047935a0da44e3404380060044013802f00020454021861919ea035c04c804706be23ac4fa805796160156098882e80871ecc02b40418ec214244a1402f8006009c0008355005e324c64b8141004e000401780110077324c02f87b3002a1e2c1b48058805f009c00083550082015400181bb1239009e0088001004e00bc02180a90075010e0018043004e08cc08a834f01520124125830f05c61204557404980160044000856701fe011c52a8d6b147e28c40788a631e7e1c146f88316808f002c58f80471bc22bfc23e90e31bd2119c1fe8877011a0daa023c5671456293c51c84871732263c6f485308087000c0178027002200042fc80730077020c7d98bdd11a500be3d9802784660044000802f004e031c7ff80430076248408e9043008e37a420188d30b3e1cec04a90e311d61f5c1fe88150eaa1de2023c0470001010e008804880770454008802f0076009c0638fff04662c7c0218a5d141e27ec6b58a3f1462298c79f8eb31be2028c6f083fd02020312021c011163e045c0218a5713e6028c57f8c4d1616166a021c0111ffe045c20180eb0c76342402140eb945604ec7c28745013e03aa08bc011140e28244f389ff0e761142024c04905f5033e00580b714ae293487184870e0a0c5a03fc4ab146100ee0178011000201cc03f402f800608cc0088333004e00bc17f86af05f60c0402181e905c500be001802f004e3e4c79a801100761762017c147004f08cc00884df016e033c21c868b0af2009c17f82fb049618f40174027801615e405b8f3f004e297452a8a63161e18f465e88b9126e0792013c0b70d16254c098882f14ae009c52740b3800614242ee85d901660b92083ca5d14aa28c427d8a6280ff034403f40c780061b7483f407f88c60d84219404f8916383a024c2ff079212d2008c0030002013c03f801120e2044436f804906aa031c38186370f92038c4cb40498006253431b804881cb000c0dd8f6900e23e340718ef6809f000c03f800101ca324c04c85970376203467a80d7022a0d54027817c81cb000c03f801100020d5436582ef101a045c041811f00a6041c3ce879f0a5a039208fc30b18fa00c208bc003101a0bbc365844f113a3cd2076cfcb0005035e123835f0755020e1d58361066901fe3d98010809f004433b876b163e22ac0274015848e0da419a40118006000400a801120e201fc5a4822a80ff000c08880ed20e101ce07680028023) (ReplayFast.packedGroup 6 0x2e45da814d02fa02d40e74015806a007c248801501231f1c0148e68810b000400880558126047c20b80bd0046323c0be4015802a1f1a024c7b101d9005600a8a17002a00d47f74015802a00d4000801f0922024c08f841700b6323c011817d05e602d404386f302bd00d601c801f803e000400a801d01e9007e01a8049002200041cc8029134a28fc51a801f146e3cac4c988cf04c5012602480010126016c06c82c88093015451040358002005401a804900c9020638d810680cb17840e580e3076e0ecc5f280ed0692037201ac015000200761ce801b812601d45f28130802b00542488029003600545098001021600a4248401580ca03d403280010092007401a8065002a2882039c029142500d601a8a2080cb000402d80110036042c01480d90f2202cc0a68022805300a43e3405f819a0bbc36681b90c6e024202dc41304fa052a014c57b00020e643e5858f052600a428c803e80371f1c00d870500b6285c248858100020044049807902ba022c08f8417008e1ec40a5818f012e0214089405b8e0a29343b582bb21a1006e00d80391436013e000810f1de5011e087817c803700440008399008e006c02d90d08037011c00d8049802228844d088cf002200041cc8a211342285c50c83ef1326098a00dc2ef00360e72023c02501be286a012c0470001004602487c7009e000407c801101e2017c58f87af004a1604386870b147e01943e5405f81623bcc037808d01dd004602f80f90e0a00940088001142e2fcc6a3405f81f21c2c00880010732284c0a087ca804b1f1c008849114420044285805f01f2284c3868b1f1e7e00940b9405f8f66013e3e38081163e017c2c0804f0e161c343e5806500220204509405f81020044039810d092203e438689bb14422c7c008805f207a045479f86090af200943bf4115963e27b451b8d8710b10436040810d0f620044510804f00221852086c00101e217640c4408180e603c402f816106f204bc779407381e21c0c000807302ae0202078c01100be3eda013c0270219020603e8181027a020407840f980be004450d40a18e06090a032c1150b2205a4032844b113e210c73680a081b705a428c80f8810319cc7d884991cf6036a02fc03900bd000e0408002817302e400141939f26000a0c7c197000506362d0800283131ea40014187849a000a0c2c2a5000506061a6800282fb075c00141799256000a0bbc6ab000505b6380800282c7165c001400b8016087a0aec1b500050036006800282af0d5c001414b9c82000a0a4c57d0005051e74280028283002c160413f83d2000a05fc0bf0005026e04d8002827b42e4001413b97ae000a098cf81000504be3498002824f0c8c001411f95ee000a08eca9b0005021e043800281b7036c0014119859a000a08bd0e90005022e0458002821f20940014107855a000a080ce51000503fe6e4800281f3002c1e540f78696000a079cfd5000503c6603800281df3ee400140ed8726000a075cf35000503a66b3800281cf002c3c740e39cee000a070ce790005035e73a800281ab325c00140d1952a000a067cad10005033657c8002818f0db400140c587c6000a05ac0e9000502c60738002815f038c00140ab8662000a051c32b0005028600580d4813f0f5c001409987b2000a049c3cf000502360fe8002810707d4001407f83ee000a03ec1fb000501ee0f6800280f30df400140738706000a035c37f0005017e00886df00d61dac027800100be1f2a035c0030022000407380031de60f5c780817480bf0eec02cc1cb00b101764df86b51469016614583b6809f00440274055802a00ea027c115142615ec027404980221b7a023c0031b221e4201dc001006a007600181cb003900d600081cb175a0edc68583b307f62c5421887d705ca068439c8034802b00040e580af002900d628186f501da0fa200ec27f166e39dc38d8126802b2eb400081cb07660fec21287d9002617ec0554011800600041e7837f002242e408790bb065601b406d80150922058c57b841702be39040d7812908a50056001837f00020f3c008832b217642e408780db003a0bec00a81bb00750056001801d05f60004008837f21720f3c195810f01b6126439580b117760e2c00a401d80060dfc00083cf00220cac06190bb2172043c06d9069003a00d40dd8e4d147e00ee001806d00020f3c1948e0f1cde149c7a08739183100d6001837f000200442ec90b8803b000c008837f000242e41e7832b021e036c24c80c320d204543b5872b01622eec00a80a116cd0056001801100020f3c058837f21720cac08780db09321cac5dd8003021e0dfc1e7832b2172036c24c84ff06de11da008c003000241a4008801d00320054187824b048e0dfc1e7870101320b8c2448be11a990066001837f079e124457b84171c822f94094833108a6038c0d78018802b000c008801d000241a408a8701013200540a5803b196100560058003003a000438080110b1a41a41cc90dd008e005452a8a4f21c61f2c3e387030f1e02040b48ca50c7100560018011003a16340008701013241a486e8047002a00d2023c12f121500d65ee8a2a803b000c00083cf008e000c000906902160d3c01a848900223734001834f05c6092c00e82ff03d63aba01ac00300020f3c01a8047882e1fe43944035800600441a7800120d2))) (q (q (ReplayFast.packedGroup 6 0xb8a000c0050dbe00240008017000a00040048093000e0ee412586b300620b8a002c0070d2e0054002800f02361f1a007c00f001200fc00a400f8022003c00487b31926001400083991ae602ec004801d000100160028027001e192c0034005800a003c0088021192600ac3b580288057009c0078145000d00160108015001e002400080030009009e00a800f0012001c34b801100023d642618143006e038c0518021005e0e5a010c7b30011005600780070ab21634008801500ba008487380288043003c003801500ba00442c685590082324c0144015801e001c2c68009012e0002007c00f0f5e0022007c009001e2f5408b4013819e1254000807d0012045c067852b01de05e4003869703de049a007c013000e0054317800f00421f1c6e68651142d008600487b3000217643c887c701c6013413c807f0e063f240ce400f80020e640078e4d15a61f2c03787c6802b002400980070ace1ecc00880150042015c03340218002002403d808b008e127404385011f290056000800900e61f1a009c0390026008404080088027008401d8008801f02cc004c00f000e002401c80268013003c2488009000e01f400a802b002617c2015c0090002034401540158072003a009c57b000e1a5c000868f156e03ba007c00f000e009c00480070d2e04641ce400f802a0024003804902060016003869700220004097871718c2003c715866d05e2038c0388083000a053c09d8013076610941cb40498242002201bc0b5024900ae00480070d2e0044000811d013202d40c68119026a009a00ac015001100a60088d73000e000400d88ab1b9a1f2c3e380290a3219442d840098012001c78980b7004300940004009813a001e00487af00421b7c010802b05fe0ed40008009000e047c0688041048e0eac134856904d900860158021001212440038011006e2eb40c680c31c9a284a01bc7b1001100ae0108009000e0044000802b0f62063405a82c5023a383c038808d04f2017c1548259009100ae16280e28043001c00080d10012105c0a580210252024c02d87f90f75008601c800980121b7c0088009066a00ac1d582fb119e000400e8020805f000c000402b8f66008600480210dbd005e3d980028013002400b8355000e004401590e70222001c080801101ee04fc73f402b8022000406880411925002600b8355000e00440048179005d002600b8355000e0044000800921ce044403e819301c20eec2518b348013005c0038011000203440048c92802f005c510804f000e00ac00b8011136600046b983990f66000c03390e3006e28fc3e587c70052039a01bc011136600043d989fb01fa160405380a9139a3d640658a3107f62c0c0998ab1041e00dc2fb404f8056005c0598a20802f001c0158017010200fe00880010f6600fc1cb805f0f2100fe03e811701e6383a00bc007005600040088d7307321ecc00180b300ce438c027803f0022005a027c02b0166000406583fb0d21000e05486c10d7e1c5c3a681d11b56000c37c8695111e29f42a1402b80560e7201fc7cb0f8e0a4c01f402b800e013c0158a20809b038c02c402b800e013c02683330056019450c406f9b9a0a4c06d4065960e00041cc8d3b14361f5c79f861d012a0ff40b7404d800e013c5108007009e0134509405987660ec40a98c76809b001c027802b0099013e00080d1001100ae02c80210ed6001c027802b0245017e037808d01c101660108a13000e1c5c0108b7b009f0004510815b0035010600080930022171c0a3403583963d4c1ce402b802235cc00083990af61f2c45587c71b9a3a7c28c80e68043001c00ac00101a20e74004c00100b6024c0088131018e10447a981cd00420d4a003c009000e005404286de805315ec74f40158012005436f401b8f22027c02c4015802a000400482fb00220cd400d801d80062d943c880410299005600a800904960bfc31e82fb000e0c3c1da800107320c0427381eb096a1a0c0c8853d163a264c19b88bc802b0004004809305f6001c0088335101a016400e8014804b203402d809300f2017a00ec001012600a42088184800f002436f80070f5e002417d80070a16004400d8334800f000408280090a16001c17d85ff09cd006e3d98015919e0eaa003c0090dbe0024027800100360eac008800700720bec4678334800f00e40008065004a024c00e82c90bca001c0aa400980121ebc00a401f87e6007c0be80b50c6d00a600880011ea601d406380bd17ca02aa004c009011e02443e38029006a00440588397002a000438180a1005605643e583bb033a097c13c80a305ca05ec1f340b18f66005201ac00101620052014c029002a1ecc01a87c70002005401487b30e0600ac3e583bb0516067203dc07b044500a600a808f0002042c01480b3800202c65ea8002811f142c3e38009002a19dc008800107324344047870513523ca44678d470e86098a040c7b3006901ce38180030bc21794071817500e100d60088a211342233c4f44009806a002403980150dfa000201dc64f0f6600ea004c001002a1d341f98035002200243d98397010200441cb80010df22ed40a48201010e140407040978e9a0b4a004c03500ca00543b586770012193a032c001004a019201ac015006a1dac33b80010e9a0fcc3c88029001228fa01ac001002a1d345ea801f87e6) (ReplayFast.packedGroup 5 0x292007c00108be03f41ae8213001d005e3fc806b037602fc00b80c501d6127c28f8e0f19bd005e00187b901b9003600082730026117c00a84bf042600440068017075e0d7407e8055001d005e0018001002212441398013002a062c31e8581003204aa006c0010922160422f84bf0426003409b838c801b000422f85af0bd617bc0068071075e0d7407e800f082e008a00ac015000a01f403c8bad01b90056000818b00122f7400240138f6200460008009002209cc78f80328023000c00083e5015a0e72004c0030002110a001c00102e2004400980090006069a009c00102e200041848001002610b400a80170192373200bc001002a17fc008845f002610b4010880d00121d340d2871d0d9222c40b54015800205c40008491006600440a883af002a014c00b84bf0036000422f835d1c720fb200bc0090d9601e407f8790802b1c640044013800205c4000800900261afc01b814301d61ebc019814708be01dc285816b00c1004e01c800102e2004c004874d075a007a009c001002612fc1f68033002a0ebc008890108bd004e000801302e10056000816302e1004e044800880231ecc004c0390011003e000845f16be0fb2004c00104e6003c0048013000200cc0088001085a1b546d584791b99004e000800f0e2e2dec004803304e600460008138801300040b88009012600d2004c00102e20004008873907da00cc004865e8023142c00787170df20e7422380c7005a010c074400f800205c4000803304e6003c0088025002600042ff842d177210d4406801508be005c010ce11075d005e02d8093101a01ac79186cd00d215542a68c8100da026a00ac093018e10440b680751ea6115422b8be5017a061a009c001001e004401280330b0217fc009839c802300040078273031618f401983ed002210b42bd8015097e17fc5dc84350042005c0954021800200cc2ff827303161a7c216857b075e12e401085a509763e744888dd901f500860008273006617fc0c584b90af618f43a287470f4e0c0c07d8910802f031c0c18f2300d2031c00b87530ea21e04084841b01ca0d4c28f8d5b0dfd005e063880d002e18dc3778589015e1064055854d0701005e063838502fd0056000800f002210b44068273006601e417785ff177200540258434802b00042bd8194802300040078273031618f401985810bfe00440958013800209cc0b18051018e01142a940118002003c01985ff0b02058c06082ef00f220340bb867b01aa034a007c01b00020024285842d04e6062c31e857902550026063880d00c5001e000846e800b0e1c000c00700120014000830108d21aec35c82470026)) (q (ReplayFast.packedGroup 2 0xf4019400d8f66000a004c001006600040b88003003a000400187b308be0fb454380090e82002400280070259000e000817100060004008849104e6004c22f8015001a1604007843506f22fec09783af00d6035c3fc8165037602fc0b5872102cd003e0008003097e1fe400b83af001e024c20b805b0046) (ReplayFast.packedGroup 1 0x187af000200cc0b88007000a0004006845f001217fc2c0800a8013000c00e80030f5e000c00083ed0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471313 : (runProg 6 (evenMask 217) (s2471313,get4 s2471313 0) p2471313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h43 h44 h58 h59 h61 h64 h107 h110 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471313 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u112 Z3304 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z4079,Z894,Z894⟩,Z1547,(R u43 Z2395 43)⟩,⟨⟨(R u71 Z301 71),Z3606,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1051 u69 69),Z1701,Z2613⟩,⟨⟨(R u43 Z493 43),Z3922,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1232 57),(R u117 Z1884 117),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4001,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1414,(R u57 (R u43 Z2076 43) 57),Z2889⟩⟩,⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z926,(R Z4101 u32 32),Z926,Z926⟩,Z1570,(R u112 (R u110 Z2464 110) 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3689,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1099 70),Z1733,Z2652⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3942,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1941 70),(R u117 Z2785 117)⟩,⟨⟨(R u71 Z729 71),(R Z4019 u32 32),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1440,(R u43 Z2185 43),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3413,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z976 u148 148),Z4133,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1622,(R u57 Z2497 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3821,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1142 71),Z1775,Z2675⟩,⟨⟨Z593,Z3961,Z593,Z593⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1978 7),Z2814⟩,⟨⟨(R u1 Z802 1),Z4039,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,Z2269,Z3098⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3501,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z4163,Z1000,Z1000⟩,(R u1 Z1644 1),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z457,Z3904,Z457,Z457⟩,Z1193,Z1836,Z2691⟩,⟨⟨Z633,Z3981,Z633,Z633⟩,Z1385,(R Z2035 u48 48),(R u117 Z2844 117)⟩,⟨⟨Z860,Z4060,Z860,Z860⟩,Z1518,(R u110 Z2360 110),(R u123 Z3244 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3308,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z4086,Z898,Z898⟩,Z1553,(R u43 Z2401 43)⟩,⟨⟨(R u71 Z309 71),Z3611,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1069 6),Z1710,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z506,Z3928,Z506,Z506⟩,Z1270,(R u117 Z1892 117),Z2766⟩,⟨⟨(R u7 Z700 7),Z4007,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,(R u57 Z2083 57),Z2895⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3372,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z933,Z4107,Z933,Z933⟩,Z1576,(R u112 Z2471 112)⟩,⟨⟨(R u1 Z370 1),Z3752,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,Z1744,Z2656⟩,⟨⟨Z568,Z3947,Z568,Z568⟩,(R (R Z1317 u89 89) u122 122),(R u110 (R u70 Z1949 70) 110),Z2790⟩,⟨⟨Z739,Z4025,Z739,Z739⟩,(R (R Z1453 u61 61) u157 157),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨Z162,Z3427,Z162,Z162⟩,⟨Z982,Z4138,Z982,Z982⟩,Z1627,Z2541⟩,⟨⟨Z428,Z3854,Z428,Z428⟩,(R u71 Z1150 71),(R Z1798 u107 107),Z2679⟩,⟨⟨(R Z602 u5 5),Z3967,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u123 Z1355 123),(R u71 Z1994 71),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z811 1),Z4045,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R (R (R Z2297 u46 46) u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3519,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z4167,Z1004,Z1004⟩,(R u1 Z1653 1),Z2586⟩,⟨⟨Z466,Z3908,Z466,Z466⟩,Z1200,Z1846,Z2695⟩,⟨⟨(R u6 Z650 6),Z3985,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1395,(R u112 Z2042 112),Z2857⟩,⟨⟨Z870,(R Z4064 u32 32),Z870,Z870⟩,Z1523,(R u110 Z2365 110),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R Z4090 u32 32),Z905,Z905⟩,Z1561,(R u112 Z2412 112)⟩,⟨⟨(R u71 Z313 71),Z3635,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1076 6),Z1720,Z2639⟩,⟨⟨(R Z525 u107 107),Z3934,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1275,(R u6 Z1912 6),Z2771⟩,⟨⟨(R u7 Z706 7),Z4011,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1422,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3378,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z4112,Z950,Z950⟩,Z1585,(R u112 (R u110 Z2475 110) 112)⟩,⟨⟨(R u1 Z379 1),Z3773,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),Z1749,Z2660⟩,⟨⟨Z576,Z3951,Z576,Z576⟩,(R Z1321 u122 122),(R u7 Z1965 7),Z2794⟩,⟨⟨(R u112 Z772 112),Z4030,(R u112 Z772 112),(R u112 Z772 112)⟩,(R (R Z1476 u89 89) u125 125),(R u112 Z2261 112),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨Z188,Z3446,Z188,Z188⟩,⟨Z990,Z4150,Z990,Z990⟩,Z1633,Z2553⟩,⟨⟨Z437,Z3896,Z437,Z437⟩,(R u71 Z1156 71),Z1812,Z2683⟩,⟨⟨Z613,Z3973,Z613,Z613⟩,(R u123 Z1368 123),(R u71 Z2002 71),(R u117 Z2835 117)⟩,⟨⟨(R u65 Z830 65),Z4049,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,(R u110 Z2304 110),Z3211⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3546,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1032,(R u65 Z1670 65),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z473,Z3912,Z473,Z473⟩,Z1210,Z1850,(R u117 Z2729 117)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),(R Z3989 u32 32),(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1404,Z2049,Z2875⟩,⟨⟨Z876,Z4070,Z876,Z876⟩,Z1529,(R u112 (R u110 Z2369 110) 112),Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,(R Z4096 u32 32),Z919,Z919⟩,Z1565,Z2424⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3651,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1091 70),Z1725,Z2648⟩,⟨⟨Z530,Z3938,Z530,Z530⟩,Z1286,(R u6 Z1924 6),(R u117 Z2781 117)⟩,⟨⟨(R u71 Z721 71),Z4015,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R u110 Z2161 110),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3385,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z959,Z4119,Z959,Z959⟩,Z1618,(R u112 Z2481 112)⟩,⟨⟨(R Z391 u137 137),Z3813,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1129 7),(R u43 Z1760 43),Z2664⟩,⟨⟨Z580,Z3955,Z580,Z580⟩,Z1334,(R u7 Z1973 7),Z2806⟩,⟨⟨(R u112 Z781 112),Z4034,(R u112 Z781 112),(R u112 Z781 112)⟩,(R (R Z1480 u89 89) u125 125),Z2265,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3488,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z995,Z4155,Z995,Z995⟩,Z1637,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z448,Z3900,Z448,Z448⟩,(R Z1184 u32 32),(R (R Z1825 u44 44) u164 164),Z2687⟩,⟨⟨Z622,Z3977,Z622,Z622⟩,Z1378,Z2011,Z2839⟩,⟨⟨Z849,Z4054,Z849,Z849⟩,Z1513,(R u112 (R u110 Z2356 110) 112),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3598,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u117 Z1039 117),Z1693,Z2598⟩,⟨⟨Z480,Z3916,Z480,Z480⟩,(R u57 Z1225 57),(R (R Z1876 u5 5) u53 53),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3993,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1409,(R u57 (R u43 Z2067 43) 57),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z884,Z4075,Z884,Z884⟩,Z1533,(R u110 Z2380 110),(R u112 Z3300 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3305,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z895,Z4081,Z895,Z895⟩,Z1549,Z2396⟩,⟨⟨(R u71 Z302 71),Z3608,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1057,Z1704,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z495,Z3925,Z495,Z495⟩,(R u57 Z1234 57),(R u117 Z1886 117),Z2753⟩,⟨⟨(R u7 Z694 7),Z4002,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,(R u57 (R u43 Z2078 43) 57),Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3351,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z4102,Z928,Z928⟩,Z1571,(R u112 Z2466 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3690,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1100 70),Z1736,Z2653⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3944,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1309,(R u70 Z1944 70),(R u117 Z2786 117)⟩,⟨⟨(R u71 Z730 71),Z4020,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1450 u61 61) u157 157),(R u43 Z2188 43),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3415,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z977 u148 148),Z4134,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1623,(R u57 Z2502 57)⟩,⟨⟨Z421,Z3823,Z421,Z421⟩,(R u71 Z1144 71),Z1778,Z2676⟩,⟨⟨Z596,Z3962,Z596,Z596⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1988 71),Z2815⟩,⟨⟨(R u1 Z804 1),Z4041,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R Z2273 u107 107),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3505,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4164,Z1001,Z1001⟩,(R u1 Z1647 1),Z2579⟩,⟨⟨Z459,Z3905,Z459,Z459⟩,Z1194,Z1837,Z2692⟩,⟨⟨(R u6 Z641 6),Z3982,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,Z2038,(R u117 Z2845 117)⟩,⟨⟨Z863,Z4061,Z863,Z863⟩,Z1519,(R u110 Z2361 110),Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z3309 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z4087,Z900,Z900⟩,(R Z1555 u32 32),(R Z2406 u48 48)⟩,⟨⟨(R u71 Z310 71),Z3613,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1071 6),Z1715,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z512,Z3931,Z512,Z512⟩,Z1271,(R u117 Z1895 117),Z2767⟩,⟨⟨(R u7 Z701 7),Z4008,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1419,Z2117,Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3373,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z4109,Z945,Z945⟩,Z1579,(R u112 (R u110 Z2472 110) 112)⟩,⟨⟨(R u1 Z373 1),Z3756,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,Z1745,Z2657⟩,⟨⟨Z570,Z3948,Z570,Z570⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1950 70),Z2791⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z4026,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨Z163,Z3441,Z163,Z163⟩,⟨Z983,Z4139,Z983,Z983⟩,Z1628,Z2547⟩,⟨⟨Z431,Z3866,Z431,Z431⟩,(R u71 Z1152 71),Z1799,Z2680⟩,⟨⟨(R Z604 u5 5),Z3968,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u123 Z1358 123),(R u71 Z1997 71),(R Z2830 u53 53)⟩,⟨⟨(R Z814 u145 145),Z4046,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1502 u32 32),(R (R (R Z2299 u46 46) u61 61) u173 173),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3521,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1027 u5 5) u53 53),(R u1 Z1656 1),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z468,Z3909,Z468,Z468⟩,Z1202,Z1847,Z2696⟩,⟨⟨(R u70 Z661 70),Z3986,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1396 u32 32),Z2043,Z2859⟩,⟨⟨Z872,Z4065,Z872,Z872⟩,Z1525,(R u112 (R u110 Z2366 110) 112),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z4091 u32 32),Z907,Z907⟩,Z1562,(R u112 Z2416 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3641,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1077 6),Z1721,(R u123 Z2640 123)⟩,⟨⟨(R Z526 u107 107),Z3935,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1277,(R u6 Z1915 6),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z714 71),Z4012,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1423,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2904⟩⟩,⟨⟨⟨Z88,Z3380,Z88,Z88⟩,⟨Z951,Z4114,Z951,Z951⟩,Z1586,(R u112 (R u110 Z2476 110) 112)⟩,⟨⟨(R u1 Z382 1),Z3774,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1124 7),(R u43 Z1751 43),Z2661⟩,⟨⟨Z577,Z3952,Z577,Z577⟩,Z1322,(R u7 Z1967 7),Z2796⟩,⟨⟨(R u112 Z775 112),Z4031,(R u112 Z775 112),(R u112 Z775 112)⟩,(R (R Z1477 u89 89) u125 125),(R u112 Z2262 112),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨Z189,Z3469,Z189,Z189⟩,⟨Z991,Z4151,Z991,Z991⟩,Z1634,Z2554⟩,⟨⟨Z440,Z3897,Z440,Z440⟩,Z1163,(R (R Z1820 u44 44) u164 164),Z2684⟩,⟨⟨Z616,Z3974,Z616,Z616⟩,(R Z1369 u89 89),(R u71 Z2003 71),(R u117 Z2836 117)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4050 u32 32),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1510,(R u110 Z2306 110),Z3231⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3547,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u117 Z1034 117),(R u65 Z1673 65),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z474,(R Z3913 u32 32),Z474,Z474⟩,Z1212,Z1851,(R u117 Z2730 117)⟩,⟨⟨(R u70 Z670 70),(R Z3990 u32 32),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1406,(R u112 Z2051 112),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z878,Z4071,Z878,Z878⟩,Z1530,(R u112 (R u110 Z2371 110) 112),Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R Z4098 u32 32),Z921,Z921⟩,Z1566,(R Z2434 u107 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3661,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1093 70),Z1727,Z2649⟩,⟨⟨Z535,Z3939,Z535,Z535⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1935 70),(R u117 Z2782 117)⟩,⟨⟨(R u71 Z723 71),Z4016,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1429,(R (R Z2167 u105 105) u122 122),Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3386,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z963,Z4120,Z963,Z963⟩,Z1619,(R u112 Z2486 112)⟩,⟨⟨(R u65 Z396 65),Z3816,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u43 Z1763 43),Z2665⟩,⟨⟨Z586,Z3956,Z586,Z586⟩,Z1336,(R u7 Z1974 7),Z2811⟩,⟨⟨(R u112 Z784 112),(R Z4035 u32 32),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1481,(R u112 Z2266 112),(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3491,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z997,Z4156,Z997,Z997⟩,Z1638,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z450,Z3901,Z450,Z450⟩,(R Z1187 u32 32),Z1828,Z2688⟩,⟨⟨Z625,Z3978,Z625,Z625⟩,Z1379,Z2017,Z2840⟩,⟨⟨Z854,Z4056,Z854,Z854⟩,Z1514,(R u112 (R u110 Z2357 110) 112),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3599,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u117 Z1043 117),Z1695,Z2601⟩,⟨⟨(R u43 Z481 43),Z3917,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1226 57),Z1879,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3994,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1411,(R u57 Z2070 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z886,Z4076,Z886,Z886⟩,Z1534,Z2382,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u112 Z3306 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z4083,Z896,Z896⟩,Z1550,Z2398⟩,⟨⟨(R u71 Z303 71),Z3609,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1065 6),Z1705,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z501,Z3926,Z501,Z501⟩,(R u57 Z1235 57),Z1889,Z2764⟩,⟨⟨(R u7 Z695 7),Z4003,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,(R u57 (R u43 Z2080 43) 57),Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3352,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z929,Z4104,Z929,Z929⟩,Z1572,(R u112 Z2468 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3696,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1102 70),Z1741,Z2654⟩,⟨⟨Z554,Z3945,Z554,Z554⟩,Z1312,(R u110 (R u70 Z1946 70) 110),(R u117 Z2787 117)⟩,⟨⟨(R u71 Z732 71),Z4021,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z141,Z3417,Z141,Z141⟩,⟨Z978,Z4136,Z978,Z978⟩,Z1624,(R u57 Z2503 57)⟩,⟨⟨Z424,Z3824,Z424,Z424⟩,(R u71 Z1146 71),(R Z1794 u107 107),Z2677⟩,⟨⟨Z599,Z3965,Z599,Z599⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1991 71),Z2823⟩,⟨⟨(R u1 Z806 1),Z4042,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,Z2276,Z3158⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3506,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4165,Z1002,Z1002⟩,(R u1 Z1649 1),Z2580⟩,⟨⟨Z460,Z3906,Z460,Z460⟩,Z1196,Z1839,Z2693⟩,⟨⟨(R u6 Z644 6),Z3983,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,(R u112 Z2039 112),(R u117 Z2846 117)⟩,⟨⟨Z866,Z4062,Z866,Z866⟩,Z1520,(R u110 Z2362 110),(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u112 Z3310 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z4088,Z902,Z902⟩,(R Z1557 u32 32),(R u112 Z2410 112)⟩,⟨⟨(R u71 Z311 71),Z3632,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1073 6),Z1716,(R u123 Z2625 123)⟩,⟨⟨(R Z522 u107 107),Z3932,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1272,(R Z1900 u69 69),Z2768⟩,⟨⟨(R u7 Z703 7),Z4009,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1420,Z2126,Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3375,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z4110,Z947,Z947⟩,Z1581,(R u112 (R u110 Z2473 110) 112)⟩,⟨⟨(R u1 Z376 1),Z3757,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),Z1746,Z2658⟩,⟨⟨Z574,Z3949,Z574,Z574⟩,(R (R Z1319 u89 89) u122 122),(R u110 (R u70 Z1951 70) 110),Z2792⟩,⟨⟨Z768,Z4028,Z768,Z768⟩,Z1456,(R (R (R u43 Z2196 43) u59 59) u171 171),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨Z164,Z3443,Z164,Z164⟩,⟨Z984,Z4147,Z984,Z984⟩,Z1629,Z2548⟩,⟨⟨Z433,Z3868,Z433,Z433⟩,(R u71 Z1153 71),Z1800,Z2681⟩,⟨⟨Z609,Z3971,Z609,Z609⟩,Z1365,(R u71 Z1999 71),(R u117 Z2833 117)⟩,⟨⟨(R u65 Z821 65),Z4047,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1505 u32 32),(R (R (R Z2301 u46 46) u61 61) u173 173),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3524,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1028 u5 5) u53 53),(R u1 Z1659 1),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z469,Z3910,Z469,Z469⟩,Z1204,Z1848,Z2697⟩,⟨⟨(R u70 Z664 70),Z3987,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R u112 Z2045 112),Z2860⟩,⟨⟨Z873,Z4066,Z873,Z873⟩,Z1526,(R u112 (R u110 Z2367 110) 112),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,(R Z4093 u32 32),Z913,Z913⟩,Z1563,(R u112 Z2418 112)⟩,⟨⟨Z315,Z3642,Z315,Z315⟩,(R u70 Z1086 70),Z1722,(R Z2643 u113 113)⟩,⟨⟨Z527,Z3936,Z527,Z527⟩,Z1280,(R u6 Z1918 6),(R Z2777 u53 53)⟩,⟨⟨(R u71 Z717 71),Z4013,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1425,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3382,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z4116,Z952,Z952⟩,Z1614,(R u112 Z2479 112)⟩,⟨⟨(R u1 Z383 1),Z3810,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1126 7),Z1752,Z2662⟩,⟨⟨Z578,(R Z3953 u32 32),Z578,Z578⟩,Z1328,(R u7 Z1968 7),Z2797⟩,⟨⟨Z777,Z4032,Z777,Z777⟩,(R Z1478 u125 125),Z2263,(R u123 (R Z3050 u107 107) 123)⟩⟩,⟨⟨⟨Z190,Z3470,Z190,Z190⟩,⟨Z992,Z4152,Z992,Z992⟩,Z1635,Z2557⟩,⟨⟨Z442,Z3898,Z442,Z442⟩,Z1170,(R (R Z1823 u44 44) u164 164),Z2685⟩,⟨⟨Z618,Z3975,Z618,Z618⟩,Z1375,(R u71 Z2004 71),Z2837⟩,⟨⟨Z845,Z4051,Z845,Z845⟩,Z1511,(R u110 Z2311 110),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3550,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1035,(R u65 Z1679 65),(R Z2593 u122 122)⟩,⟨⟨Z477,(R Z3914 u32 32),Z477,Z477⟩,(R u57 Z1220 57),Z1852,(R u117 Z2736 117)⟩,⟨⟨(R u70 Z673 70),Z3991,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1407,(R u112 Z2054 112),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z880,Z4073,Z880,Z880⟩,Z1531,(R u110 Z2372 110),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3325,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,(R Z4099 u32 32),Z924,Z924⟩,Z1567,(R u112 (R u110 Z2462 110) 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3663,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1095 70),Z1730,Z2650⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3940,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1938 70),(R u117 Z2783 117)⟩,⟨⟨(R u71 Z726 71),Z4017,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,(R u43 Z2181 43),Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3388,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z973 u148 148),Z4121,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1620,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z399 65),Z3817,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1132 u151 151),Z1769,Z2667⟩,⟨⟨Z590,Z3957,Z590,Z590⟩,Z1339,(R u7 Z1976 7),Z2812⟩,⟨⟨Z786,Z4036,Z786,Z786⟩,Z1486,(R u112 Z2267 112),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3495,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z998,Z4157,Z998,Z998⟩,Z1639,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z451,Z3902,Z451,Z451⟩,(R Z1189 u32 32),Z1831,Z2689⟩,⟨⟨(R Z627 u69 69),Z3979,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1383,Z2023,Z2841⟩,⟨⟨Z856,Z4057,Z856,Z856⟩,Z1516,(R u112 (R u110 Z2358 110) 112),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3602,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u117 Z1045 117),Z1696,Z2606⟩,⟨⟨(R u43 Z484 43),Z3918,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 Z1229 57),(R u117 Z1881 117),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3997,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1412,(R u57 Z2072 57),Z2887⟩,⟨⟨Z889,(R Z4077 u32 32),Z889,Z889⟩,Z1545,(R u43 Z2393 43),(R u112 Z3302 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u112 Z3307 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z4084,Z897,Z897⟩,Z1552,(R u43 Z2399 43)⟩,⟨⟨(R u71 Z308 71),Z3610,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1067 6),Z1707,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z503,Z3927,Z503,Z503⟩,Z1269,(R u117 Z1890 117),Z2765⟩,⟨⟨(R u7 Z697 7),Z4004,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,(R u57 Z2081 57),Z2892⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3353,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z4106,Z931,Z931⟩,Z1575,(R u112 Z2470 112)⟩,⟨⟨Z368,Z3750,Z368,Z368⟩,(R u70 Z1103 70),Z1742,Z2655⟩,⟨⟨Z567,Z3946,Z567,Z567⟩,(R Z1316 u89 89),(R u70 Z1947 70),(R u117 Z2788 117)⟩,⟨⟨Z735,Z4023,Z735,Z735⟩,(R (R Z1452 u61 61) u157 157),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z161,Z3425,Z161,Z161⟩,⟨Z979,Z4137,Z979,Z979⟩,Z1626,(R Z2511 u53 53)⟩,⟨⟨Z425,Z3825,Z425,Z425⟩,(R u71 Z1148 71),(R Z1797 u107 107),Z2678⟩,⟨⟨(R Z601 u5 5),Z3966,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1993 71),Z2824⟩,⟨⟨(R u1 Z808 1),Z4044,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,Z2289,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3517,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4166,Z1003,Z1003⟩,(R u1 Z1650 1),Z2583⟩,⟨⟨Z463,Z3907,Z463,Z463⟩,Z1198,Z1844,Z2694⟩,⟨⟨(R u6 Z647 6),Z3984,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,Z2040,(R u117 Z2847 117)⟩,⟨⟨Z868,Z4063,Z868,Z868⟩,Z1522,(R u110 Z2363 110),(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3312,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z4089,Z903,Z903⟩,(R Z1558 u32 32),(R u112 Z2411 112)⟩,⟨⟨(R u71 Z312 71),Z3633,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1074 6),Z1718,(R u123 Z2637 123)⟩,⟨⟨(R Z524 u107 107),Z3933,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1274,Z1905,Z2770⟩,⟨⟨(R u7 Z704 7),Z4010,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1421,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2900⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3376,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z949,Z4111,Z949,Z949⟩,Z1584,(R u112 (R u110 Z2474 110) 112)⟩,⟨⟨(R u1 Z377 1),Z3769,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),(R u43 Z1748 43),Z2659⟩,⟨⟨Z575,Z3950,Z575,Z575⟩,(R (R Z1320 u89 89) u122 122),Z1958,Z2793⟩,⟨⟨Z771,Z4029,Z771,Z771⟩,Z1468,(R u112 Z2260 112),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨Z187,Z3445,Z187,Z187⟩,⟨Z988,Z4149,Z988,Z988⟩,Z1630,Z2551⟩,⟨⟨Z434,Z3895,Z434,Z434⟩,(R u71 Z1155 71),Z1803,Z2682⟩,⟨⟨Z612,Z3972,Z612,Z612⟩,(R u123 Z1367 123),(R u71 Z2000 71),(R u117 Z2834 117)⟩,⟨⟨(R u65 Z824 65),Z4048,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1508,(R (R Z2302 u61 61) u173 173),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3545,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1029 u5 5) u53 53),(R Z1661 u161 161),(R Z2590 u113 113)⟩,⟨⟨Z472,Z3911,Z472,Z472⟩,Z1207,Z1849,Z2698⟩,⟨⟨(R u70 Z667 70),Z3988,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,(R u112 Z2048 112),Z2862⟩,⟨⟨Z875,Z4068,Z875,Z875⟩,Z1528,(R u112 (R u110 Z2368 110) 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,(R Z4095 u32 32),Z916,Z916⟩,Z1564,Z2422⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3645,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1089 70),Z1724,Z2647⟩,⟨⟨Z529,Z3937,Z529,Z529⟩,Z1281,(R u6 Z1921 6),(R u117 Z2780 117)⟩,⟨⟨(R u71 Z720 71),Z4014,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1426,(R u110 Z2154 110),Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,Z4117,Z954,Z954⟩,Z1615,(R u112 Z2480 112)⟩,⟨⟨(R u1 Z385 1),Z3811,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1127 7),(R u43 Z1754 43),Z2663⟩,⟨⟨Z579,(R Z3954 u32 32),Z579,Z579⟩,Z1333,(R u7 Z1971 7),Z2805⟩,⟨⟨(R u112 Z778 112),Z4033,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1479 u89 89) u125 125),Z2264,Z3052⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3472,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z994,Z4154,Z994,Z994⟩,Z1636,Z2560⟩,⟨⟨Z443,Z3899,Z443,Z443⟩,Z1176,(R (R Z1824 u44 44) u164 164),Z2686⟩,⟨⟨Z619,Z3976,Z619,Z619⟩,Z1377,Z2005,Z2838⟩,⟨⟨Z847,Z4052,Z847,Z847⟩,Z1512,(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3586,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u117 Z1037 117),(R (R Z1687 u105 105) u113 113),Z2594⟩,⟨⟨(R u43 Z478 43),Z3915,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1223 57),(R (R Z1875 u5 5) u53 53),(R u117 Z2742 117)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3992,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1408,Z2060,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z882,Z4074,Z882,Z882⟩,Z1532,(R u110 Z2374 110),Z3299⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3327,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,(R Z4100 u32 32),Z925,Z925⟩,Z1569,(R u112 (R u110 Z2463 110) 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3670,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1097 70),Z1731,Z2651⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3941,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1293 u58 58) u154 154),(R u110 (R u70 Z1940 70) 110),(R u117 Z2784 117)⟩,⟨⟨(R u71 Z727 71),Z4018,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,(R u43 Z2183 43),Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3390,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z975 u148 148),Z4122,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1621,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z405 65),Z3818,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),Z1773,Z2674⟩,⟨⟨Z592,Z3958,Z592,Z592⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1977 7),Z2813⟩,⟨⟨(R u1 Z795 1),Z4037,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,(R u112 Z2268 112),Z3096⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3500,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z4162,Z999,Z999⟩,Z1640,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z453,Z3903,Z453,Z453⟩,Z1191,Z1835,Z2690⟩,⟨⟨(R Z628 u69 69),Z3980,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1384,(R Z2033 u48 48),(R u117 Z2843 117)⟩,⟨⟨Z858,Z4059,Z858,Z858⟩,Z1517,(R u112 (R u110 Z2359 110) 112),(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3603,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u117 Z1048 117),Z1698,Z2610⟩,⟨⟨(R u43 Z490 43),Z3921,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1231 57),Z1883,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z686,Z3998,Z686,Z686⟩,Z1413,(R u57 Z2074 57),Z2888⟩,⟨⟨Z892,Z4078,Z892,Z892⟩,Z1546,(R u43 Z2394 43),Z3303⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471313 ok2471313)
